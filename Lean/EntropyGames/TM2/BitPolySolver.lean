import EntropyGames.TM2.BitPolyGreedyBits
import EntropyGames.TM2.BitStackToFinTM2

/-!
# Stage E5: Complete Unconditional `Turing.FinTM2` Solver for Entropy Games

This module completes the end-to-end machine-level formalization of *Entropy Games in Polynomial Time*
inside `BitPoly` and compiles it unconditionally to a concrete finite-alphabet Turing machine
`M : FiniteAlphabetMachine` (`Turing.FinTM2`) via Cobham's machine theorem
(`BitStackTM.bitPoly_soundness_unconditional`):

1. `reachMaskBits`: `n`-step BFS reachability mask over the optimal round matrix `M = G.roundMatrix s* t*`.
2. `reachCountBits` & `kthReachVertBits`: cardinality and sorted index enumeration of `reachableFinsetComp M i`.
3. `subMatBits` & `stateCharpolyBits`: signed reachable principal submatrix + Faddeev-LeVerrier
   characteristic polynomial `faddeevCharpolyBits` producing `encodeList encodeInt (stateValuePolyFaddeev M i)`.
4. `entropyGameSolverBits`: complete bit-level solver outputting `encodeExactSolution (solveIntGameFast inp.game inp.oracleVec)`.
5. `entropy_games_finTM2_unconditional`: **unconditional** theorem (zero realization assumptions, fully machine-checked,
   standard axioms only) establishing a concrete `FiniteAlphabetMachine` and fixed constants `C, D : ℕ`
   such that for every valid `BundledOracleInput`, the machine halts in `≤ C * (|x| + 1)^D` steps
   and outputs the exact optimal positional strategies (optimal against ALL history-dependent opponents)
   and exact monic integer characteristic polynomials for all states.
-/

namespace EntropyGames
namespace TM2
namespace BitPolySolver

set_option autoImplicit false

open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyDyadicBits
open EntropyGames.TM2.BitPolyInputParse
open EntropyGames.TM2.BitPolyGreedyBits

private lemma bitIf_nil (t e : List Bool) : bitIf [] t e = e := rfl
private lemma bitIf_cons_true (tl t e : List Bool) : bitIf (true :: tl) t e = t := rfl
private lemma bitIf_cons_false (tl t e : List Bool) : bitIf (false :: tl) t e = e := rfl

private lemma fixedLoop_congr (step1 step2 : List Bool → List Bool → List Bool)
    (init c : List Bool) (h : ∀ u acc, step1 u acc = step2 u acc) :
    fixedLoop step1 init c = fixedLoop step2 init c := by
  induction c with
  | nil => rfl
  | cons _ cs ih => simp only [fixedLoop, ih, h]

/-! ## 0. Helper Lemmas on `buildRow`, `uEq`, and `BitPoly` -/

private lemma buildRow_eq_flatMap_finRange {n : ℕ} (f : List Bool → List Bool)
    (g : Fin n → List Bool)
    (hfg : ∀ (u : List Bool) (hu : u.length < n), f u = g ⟨u.length, hu⟩)
    (c : List Bool) (hc : c.length = n) :
    buildRow f c = (List.finRange n).flatMap g := by
  have hgen : ∀ (d : List Bool) (hd : d.length ≤ n),
      buildRow f d = ((List.finRange n).take d.length).flatMap g := by
    intro d
    induction d with
    | nil => intro _; simp [buildRow]
    | cons _ ds ih =>
      intro hd
      simp only [List.length_cons] at hd ⊢
      have hlt : ds.length < n := by omega
      have htake : (List.finRange n).take (ds.length + 1) =
          (List.finRange n).take ds.length ++ [⟨ds.length, hlt⟩] := by
        have hlen : ds.length < (List.finRange n).length := by simp [hlt]
        rw [List.take_succ_eq_append_getElem hlen]
        simp [List.getElem_finRange]
      rw [buildRow, htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih (by omega), hfg ds hlt]
  have h := hgen c (le_of_eq hc)
  rw [hc, List.take_of_length_le (by simp)] at h
  exact h

private lemma bitIf_dropUnary_eq (mask v_u : List Bool) (hv : v_u.length < mask.length)
    (x y : List Bool) :
    bitIf (dropUnary v_u mask) x y = if mask[v_u.length]'hv then x else y := by
  rw [dropUnary_eq]
  have hdrop : mask.drop v_u.length = mask[v_u.length]'hv :: mask.drop (v_u.length + 1) :=
    List.drop_eq_getElem_cons hv
  rw [hdrop]
  cases mask[v_u.length]'hv <;> simp [bitIf]

private lemma buildRow_single_bit_getElem {n : ℕ} (f : List Bool → Bool) (c : List Bool)
    (hc : c.length = n) (i : ℕ) (hi : i < n) :
    (buildRow (fun u => [f u]) c).length = n ∧
    ∀ hlen : i < (buildRow (fun u => [f u]) c).length,
      (buildRow (fun u => [f u]) c)[i]'hlen = f (List.replicate i true) ∨
      ∃ u : List Bool, u.length = i ∧ (buildRow (fun u => [f u]) c)[i]'hlen = f u := by
  have hlen_eq : (buildRow (fun u => [f u]) c).length = n := by
    rw [buildRow_length _ 1 (fun _ => rfl) c, hc, mul_one]
  refine ⟨hlen_eq, fun hlen => Or.inr ?_⟩
  have hgen : ∀ (d : List Bool) (j : ℕ) (hj : j < d.length),
      ∃ u : List Bool, u.length = j ∧
        (buildRow (fun u => [f u]) d)[j]'(by rw [buildRow_length _ 1 (fun _ => rfl), mul_one]; exact hj) = f u := by
    intro d
    induction d with
    | nil => intro j hj; simp at hj
    | cons _ ds ih =>
      intro j hj
      simp only [List.length_cons] at hj
      have hblen : (buildRow (fun u => [f u]) ds).length = ds.length := by
        rw [buildRow_length _ 1 (fun _ => rfl), mul_one]
      by_cases hlt : j < ds.length
      · obtain ⟨u, hu, hget⟩ := ih j hlt
        refine ⟨u, hu, ?_⟩
        simp only [buildRow]
        rw [List.getElem_append_left (by omega)]
        exact hget
      · have heq : j = ds.length := by omega
        refine ⟨ds, heq.symm, ?_⟩
        simp only [buildRow]
        rw [List.getElem_append_right (by omega)]
        simp [hblen, heq]
  exact hgen c i (by omega)

private lemma buildRow_single_bit_getElem_cong {n : ℕ} (f : List Bool → Bool)
    (hf : ∀ u1 u2, u1.length = u2.length → f u1 = f u2)
    (c : List Bool) (hc : c.length = n) (i : ℕ) (hi : i < n) :
    ∀ hlen : i < (buildRow (fun u => [f u]) c).length,
      (buildRow (fun u => [f u]) c)[i]'hlen = f (List.replicate i true) := by
  intro hlen
  obtain ⟨_, h⟩ := buildRow_single_bit_getElem f c hc i hi
  rcases h hlen with heq | ⟨u, hu, heq⟩
  · exact heq
  · rw [heq]; exact hf u (List.replicate i true) (by simp [hu])

/-! ## 1. `n`-Step BFS Reachability in `BitPoly` -/

/-- Initial reachability bitmask of length `n`: bit `v` is `true` iff `v = i`. -/
def reachMaskInitBits (n_u i_u : List Bool) : List Bool :=
  buildRow (fun v_u => bitIf (uEq v_u i_u) [true] [false]) n_u

theorem reachMaskInitBits_length (n_u i_u : List Bool) :
    (reachMaskInitBits n_u i_u).length = n_u.length := by
  unfold reachMaskInitBits
  rw [buildRow_length _ 1 (fun u => by
    rw [uEq_spec]; split_ifs <;> simp [bitIf]), mul_one]

theorem reachMaskInitBits_bitPoly {m : ℕ} {n_u i_u : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hi : BitPoly i_u) :
    BitPoly (fun v => reachMaskInitBits (n_u v) (i_u v)) := by
  unfold reachMaskInitBits
  exact BitPoly.buildRow 1 0 hn
    (BitPoly.bitIf (BitPoly.uEq (BitPoly.proj 0) (BitPoly.comp hi (fun k => BitPoly.proj k.succ)))
      (BitPoly.const [true]) (BitPoly.const [false]))
    (fun u v => by
      simp only [Fin.cons_zero, Fin.cons_succ, pow_zero, mul_one]
      rw [uEq_spec]; split_ifs <;> simp [bitIf])

/-- Check if there exists `u < n` with `mask[u] = true` and `M u v > 0`. -/
def hasReachablePredBits (xs mask v_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let n_u := parseN_u xs
  fixedLoop (fun u_u acc =>
    bitIf acc [true]
      (bitIf (dropUnary u_u mask) (isPosBits w (roundMatrixEntryBits xs u_u v_u)) [])) [] n_u

private lemma hasReachablePredBits_len_le (xs mask v_u : List Bool) :
    (hasReachablePredBits xs mask v_u).length ≤ 1 := by
  unfold hasReachablePredBits; dsimp only
  generalize parseN_u xs = c
  induction c with
  | nil => simp [fixedLoop]
  | cons _ cs ih =>
    simp only [fixedLoop]
    cases h : fixedLoop _ [] cs with
    | nil =>
      rw [bitIf_nil]
      cases dropUnary cs mask with
      | nil => simp [bitIf_nil]
      | cons b _ =>
        cases b
        · simp [bitIf_cons_false]
        · rw [bitIf_cons_true]; unfold isPosBits; rw [ltBits_eq]; split_ifs <;> simp
    | cons b _ =>
      cases b
      · rw [bitIf_cons_false]
        cases dropUnary cs mask with
        | nil => simp [bitIf_nil]
        | cons b2 _ =>
          cases b2
          · simp [bitIf_cons_false]
          · rw [bitIf_cons_true]; unfold isPosBits; rw [ltBits_eq]; split_ifs <;> simp
      · simp [bitIf_cons_true]

theorem hasReachablePredBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => hasReachablePredBits (v 0) (v 1) (v 2)) := by
  unfold hasReachablePredBits; dsimp only
  have hxs := BitPoly.proj (m := 5) 2
  have hmask := BitPoly.proj (m := 5) 3
  have hv := BitPoly.proj (m := 5) 4
  have hu := BitPoly.proj (m := 5) 0
  have hacc := BitPoly.proj (m := 5) 1
  have hw := parseW_u_bitPoly hxs
  have hstep : BitPoly (fun s : Fin 5 → List Bool =>
      bitIf (s 1) [true]
        (bitIf (dropUnary (s 0) (s 3))
          (isPosBits (parseW_u (s 2)) (roundMatrixEntryBits (s 2) (s 0) (s 4))) [])) :=
    BitPoly.bitIf hacc (BitPoly.const [true])
      (BitPoly.bitIf (dropUnary_bitPoly hu hmask)
        (BitPoly.ltBits hw (BitPoly.const []) (roundMatrixEntryBits_bitPoly hxs hu hv))
        (BitPoly.const []))
  exact BitPoly.fixedLoop 1 0 (parseN_u_bitPoly (BitPoly.proj 0)) (BitPoly.const []) hstep
    (fun c v => by
      change (fixedLoop (fun u_u acc =>
        bitIf acc [true]
          (bitIf (dropUnary u_u (v 1))
            (isPosBits (parseW_u (v 0)) (roundMatrixEntryBits (v 0) u_u (v 2))) [])) [] c).length ≤ _
      have hlen : ∀ d, (fixedLoop (fun u_u acc =>
        bitIf acc [true]
          (bitIf (dropUnary u_u (v 1))
            (isPosBits (parseW_u (v 0)) (roundMatrixEntryBits (v 0) u_u (v 2))) [])) [] d).length ≤ 1 := by
        intro d; induction d with
        | nil => simp [fixedLoop]
        | cons _ ds ih =>
          simp only [fixedLoop]
          cases fixedLoop _ [] ds with
          | nil =>
            rw [bitIf_nil]
            cases dropUnary ds (v 1) with
            | nil => simp [bitIf_nil]
            | cons b _ =>
              cases b
              · simp [bitIf_cons_false]
              · rw [bitIf_cons_true]; unfold isPosBits; rw [ltBits_eq]; split_ifs <;> simp
          | cons b _ =>
            cases b
            · rw [bitIf_cons_false]
              cases dropUnary ds (v 1) with
              | nil => simp [bitIf_nil]
              | cons b2 _ =>
                cases b2
                · simp [bitIf_cons_false]
                · rw [bitIf_cons_true]; unfold isPosBits; rw [ltBits_eq]; split_ifs <;> simp
            · simp [bitIf_cons_true]
      simpa using hlen c)

theorem hasReachablePredBits_bitPoly {m : ℕ} {xs mask v_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hmask : BitPoly mask) (hv : BitPoly v_u) :
    BitPoly (fun s => hasReachablePredBits (xs s) (mask s) (v_u s)) :=
  BitPoly.comp3 hasReachablePredBits_bitPoly3 hxs hmask hv

/-- One BFS step on the reachability bitmask `mask` (length `n`). -/
def reachMaskStepBits (xs mask : List Bool) : List Bool :=
  buildRow (fun v_u =>
    bitIf (dropUnary v_u mask) [true] (bitIf (hasReachablePredBits xs mask v_u) [true] [false]))
    (parseN_u xs)

theorem reachMaskStepBits_length (xs mask : List Bool) :
    (reachMaskStepBits xs mask).length = (parseN_u xs).length := by
  unfold reachMaskStepBits
  rw [buildRow_length _ 1 (fun u => by
    cases dropUnary u mask with
    | nil =>
      rw [bitIf_nil]
      cases hasReachablePredBits xs mask u with
      | nil => simp [bitIf_nil]
      | cons b _ => cases b <;> simp [bitIf_cons_false, bitIf_cons_true]
    | cons b _ =>
      cases b
      · rw [bitIf_cons_false]
        cases hasReachablePredBits xs mask u with
        | nil => simp [bitIf_nil]
        | cons b2 _ => cases b2 <;> simp [bitIf_cons_false, bitIf_cons_true]
      · simp [bitIf_cons_true]), mul_one]

theorem reachMaskStepBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => reachMaskStepBits (v 0) (v 1)) := by
  unfold reachMaskStepBits
  have hxs := BitPoly.proj (m := 3) 1
  have hmask := BitPoly.proj (m := 3) 2
  have hv := BitPoly.proj (m := 3) 0
  exact BitPoly.buildRow 1 0 (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.bitIf (dropUnary_bitPoly hv hmask) (BitPoly.const [true])
      (BitPoly.bitIf (hasReachablePredBits_bitPoly hxs hmask hv)
        (BitPoly.const [true]) (BitPoly.const [false])))
    (fun u v => by
      change (bitIf (dropUnary u (v 1)) [true]
        (bitIf (hasReachablePredBits (v 0) (v 1) u) [true] [false])).length ≤ 1 * (tupleLen v + u.length + 1) ^ 0
      simp only [pow_zero, mul_one]
      cases dropUnary u (v 1) with
      | nil =>
        rw [bitIf_nil]
        cases hasReachablePredBits (v 0) (v 1) u with
        | nil => simp [bitIf_nil]
        | cons b _ => cases b <;> simp [bitIf_cons_false, bitIf_cons_true]
      | cons b _ =>
        cases b
        · rw [bitIf_cons_false]
          cases hasReachablePredBits (v 0) (v 1) u with
          | nil => simp [bitIf_nil]
          | cons b2 _ => cases b2 <;> simp [bitIf_cons_false, bitIf_cons_true]
        · simp [bitIf_cons_true])

/-- `n`-step BFS reachability bitmask from state `i_u`: bit `v` is `true` iff `v ∈ reachableFinsetComp M i`. -/
def reachMaskBits (xs i_u : List Bool) : List Bool :=
  fixedLoop (fun _ mask => reachMaskStepBits xs mask)
    (reachMaskInitBits (parseN_u xs) i_u) (parseN_u xs)

theorem reachMaskBits_length (xs i_u : List Bool) :
    (reachMaskBits xs i_u).length = (parseN_u xs).length := by
  unfold reachMaskBits
  cases h : parseN_u xs with
  | nil => simp only [fixedLoop, reachMaskInitBits_length]
  | cons _ _ => simp only [fixedLoop, reachMaskStepBits_length, h]

theorem reachMaskBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => reachMaskBits (v 0) (v 1)) := by
  unfold reachMaskBits
  have hstep : BitPoly (fun s : Fin 4 → List Bool => reachMaskStepBits (s 2) (s 1)) :=
    BitPoly.comp2 reachMaskStepBits_bitPoly2 (BitPoly.proj 2) (BitPoly.proj 1)
  obtain ⟨Cn, Dn, hCn⟩ := BitPoly.length_poly (parseN_u_bitPoly (BitPoly.proj (m := 2) 0))
  exact BitPoly.fixedLoop Cn Dn (parseN_u_bitPoly (BitPoly.proj 0))
    (reachMaskInitBits_bitPoly (parseN_u_bitPoly (BitPoly.proj 0)) (BitPoly.proj 1))
    hstep (fun c v => by
      change (fixedLoop (fun _ mask => reachMaskStepBits (v 0) mask)
        (reachMaskInitBits (parseN_u (v 0)) (v 1)) c).length ≤ _
      have hlen : ∀ d, (fixedLoop (fun _ mask => reachMaskStepBits (v 0) mask)
          (reachMaskInitBits (parseN_u (v 0)) (v 1)) d).length = (parseN_u (v 0)).length := by
        intro d; cases d with
        | nil => exact reachMaskInitBits_length _ _
        | cons _ _ => exact reachMaskStepBits_length _ _
      rw [hlen c]
      exact le_trans (hCn v) (Nat.mul_le_mul_left Cn (Nat.pow_le_pow_left (by omega) Dn)))

theorem reachMaskBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => reachMaskBits (xs v) (i_u v)) :=
  BitPoly.comp2 reachMaskBits_bitPoly2 hxs hi

/-! ### Exact Correctness of `reachMaskBits` -/

private lemma roundMatrixEntryBits_len_le_W (inp : BundledOracleInput) (u_u v_u : List Bool) :
    (roundMatrixEntryBits (encodeBundledOracleInput inp) u_u v_u).length ≤
      (parseW_u (encodeBundledOracleInput inp)).length := by
  unfold roundMatrixEntryBits; dsimp only
  set xs := encodeBundledOracleInput inp
  have h1 : ∀ p_u, (nthEntryInMatrix (parseWeightStream xs) p_u v_u).length ≤ (parseWeightStream xs).length := by
    intro p_u; unfold nthEntryInMatrix nthNatInList nthNatListStream
    exact le_trans (decodePrefixNatVal_length_le _)
      (le_trans (skipNats_length_le _ _)
        (le_trans (decodePrefixNatRest_length_le _)
          (le_trans (skipNatLists_length_le _ _) (decodePrefixNatRest_length_le _))))
  have h2 : (parseWeightStream xs).length ≤ xs.length := by
    unfold parseWeightStream parseNextPStream parseNextTStream parseR2 parseR1
    exact le_trans (skipNatLists_length_le _ _)
      (le_trans (decodePrefixNatRest_length_le _)
        (le_trans (skipNatLists_length_le _ _)
          (le_trans (decodePrefixNatRest_length_le _)
            (le_trans (decodePrefixNatRest_length_le _)
              (le_trans (decodePrefixNatRest_length_le _) (decodePrefixNatRest_length_le _))))))
  have h3 : xs.length ≤ (parseW_u xs).length := by
    unfold parseW_u; simp only [List.length_append]; omega
  exact le_trans (h1 _) (le_trans h2 h3)

private lemma hasReachablePredBits_spec (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (mask : List Bool) (hmask_len : mask.length = inp.n)
    (S : Finset (Fin inp.n))
    (hmask_spec : ∀ (u : Fin inp.n), mask[u.val]'(by omega) = decide (u ∈ S))
    (v_u : List Bool) (hv : v_u.length < inp.n) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    hasReachablePredBits (encodeBundledOracleInput inp) mask v_u =
      if ∃ u ∈ S, 0 < M u ⟨v_u.length, hv⟩ then [true] else [] := by
  intro sol M
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseBundled_streams inp
  have hentry : ∀ (u_u : List Bool) (hu : u_u.length < inp.n),
      roundMatrixEntryBits (encodeBundledOracleInput inp) u_u v_u =
        natToBin (M ⟨u_u.length, hu⟩ ⟨v_u.length, hv⟩) :=
    fun u_u hu => roundMatrixEntryBits_eq inp hval u_u v_u hu hv
  have hlenW : ∀ (u_u : List Bool),
      (roundMatrixEntryBits (encodeBundledOracleInput inp) u_u v_u).length ≤
        (parseW_u (encodeBundledOracleInput inp)).length :=
    fun u_u => roundMatrixEntryBits_len_le_W inp u_u v_u
  generalize hxs : encodeBundledOracleInput inp = xs at hn hentry hlenW ⊢
  unfold hasReachablePredBits; dsimp only
  have hloop := fixedLoop_foldl_finRange_inv
    (fun s => s = [] ∨ s = [true])
    (fun s => s = [true])
    (fun u_u acc => bitIf acc [true]
      (bitIf (dropUnary u_u mask) (isPosBits (parseW_u xs) (roundMatrixEntryBits xs u_u v_u)) []))
    []
    (fun acc (u : Fin inp.n) => acc ∨ (u ∈ S ∧ 0 < M u ⟨v_u.length, hv⟩))
    False
    (Or.inl rfl)
    (by simp)
    (fun u_u acc hu hinv => by
      rcases hinv with rfl | rfl
      · rw [bitIf_false, bitIf_dropUnary_eq mask u_u (by omega)]
        split_ifs
        · rw [isPosBits_eq (hlenW u_u)]; split_ifs <;> simp
        · exact Or.inl rfl
      · rw [bitIf_true]; exact Or.inr rfl)
    (fun u_u acc hu hinv => by
      rcases hinv with rfl | rfl
      · rw [bitIf_false, bitIf_dropUnary_eq mask u_u (by omega)]
        have hm := hmask_spec ⟨u_u.length, hu⟩
        dsimp only at hm
        rw [hm, isPosBits_eq (hlenW u_u), hentry u_u hu, binVal_natToBin]
        by_cases huS : (⟨u_u.length, hu⟩ : Fin inp.n) ∈ S
        · simp only [huS, decide_true, ↓reduceIte, true_and]
          by_cases hpos : 0 < M ⟨u_u.length, hu⟩ ⟨v_u.length, hv⟩ <;> simp [hpos]
        · simp [huS]
      · rw [bitIf_true]; simp)
    (parseN_u xs) hn
  have hfold_or : ∀ (l : List (Fin inp.n)) (init : Prop),
      l.foldl (fun acc u => acc ∨ (u ∈ S ∧ 0 < M u ⟨v_u.length, hv⟩)) init ↔
      init ∨ ∃ u ∈ l, u ∈ S ∧ 0 < M u ⟨v_u.length, hv⟩ := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs' ih =>
      intro init
      simp only [List.foldl_cons, ih, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨u, hu, hS, hM⟩)
        · exact Or.inl h
        · exact Or.inr ⟨x, Or.inl rfl, h⟩
        · exact Or.inr ⟨u, Or.inr hu, hS, hM⟩
      · rintro (h | ⟨u, rfl | hu, hS, hM⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨hS, hM⟩)
        · exact Or.inr ⟨u, hu, hS, hM⟩
  set res := fixedLoop (fun u_u acc =>
    bitIf acc [true]
      (bitIf (dropUnary u_u mask) (isPosBits (parseW_u xs) (roundMatrixEntryBits xs u_u v_u)) [])) [] (parseN_u xs)
  have hdec : (res = [true]) ↔ ∃ u ∈ S, 0 < M u ⟨v_u.length, hv⟩ := by
    rw [hloop.2, hfold_or, false_or]
    constructor
    · rintro ⟨u, _, hS, hM⟩; exact ⟨u, hS, hM⟩
    · rintro ⟨u, hS, hM⟩; exact ⟨u, List.mem_finRange u, hS, hM⟩
  rcases hloop.1 with hnil | htrue
  · rw [hnil]
    have hnot : ¬ ∃ u ∈ S, 0 < M u ⟨v_u.length, hv⟩ := by
      rw [← hdec, hnil]; simp
    simp [hnot]
  · rw [htrue]
    have hyes : ∃ u ∈ S, 0 < M u ⟨v_u.length, hv⟩ := hdec.mp htrue
    simp [hyes]

private lemma reachMaskBits_spec_aux {n : ℕ} (M : Fin n → Fin n → ℕ) (xs : List Bool)
    (hn : (parseN_u xs).length = n)
    (hhp_all : ∀ (m : List Bool) (hm : m.length = n) (S : Finset (Fin n))
      (_ : ∀ u : Fin n, m[u.val]'(by omega) = decide (u ∈ S))
      (u : List Bool) (hu : u.length < n),
      hasReachablePredBits xs m u = if ∃ w ∈ S, 0 < M w ⟨u.length, hu⟩ then [true] else [])
    (i_u : List Bool) (hi : i_u.length < n) :
    (reachMaskBits xs i_u).length = n ∧
    ∀ (v : Fin n) (hv : v.val < (reachMaskBits xs i_u).length),
      (reachMaskBits xs i_u)[v.val]'hv = decide (v ∈ reachableFinsetComp M ⟨i_u.length, hi⟩) := by
  have hlen_mask : (reachMaskBits xs i_u).length = n := by
    rw [reachMaskBits_length, hn]
  refine ⟨hlen_mask, ?_⟩
  have hstep_ind : ∀ (d : List Bool),
      let m_d := fixedLoop (fun _ m => reachMaskStepBits xs m) (reachMaskInitBits (parseN_u xs) i_u) d
      m_d.length = n ∧
      ∀ (v : Fin n) (hv : v.val < m_d.length),
        m_d[v.val]'hv = decide (v ∈ (stepReach M)^[d.length] ({⟨i_u.length, hi⟩} : Finset (Fin n))) := by
    intro d
    induction d with
    | nil =>
      dsimp only [fixedLoop, List.length_nil, Function.iterate_zero, id_eq]
      have hlen0 : (reachMaskInitBits (parseN_u xs) i_u).length = n := by
        rw [reachMaskInitBits_length, hn]
      refine ⟨hlen0, fun v hv => ?_⟩
      unfold reachMaskInitBits
      have hcong : ∀ u1 u2 : List Bool, u1.length = u2.length →
          decide (u1.length = i_u.length) = decide (u2.length = i_u.length) := fun _ _ h => by rw [h]
      have hfn : (fun v_u => bitIf (uEq v_u i_u) [true] [false]) =
          (fun v_u => [decide (v_u.length = i_u.length)]) := by
        funext v_u; rw [uEq_spec]; by_cases h : v_u.length = i_u.length <;> simp [h, bitIf_true, bitIf_false]
      simp only [hfn]
      rw [buildRow_single_bit_getElem_cong _ hcong _ hn v.val v.isLt]
      simp [Fin.ext_iff]
    | cons hd ds ih =>
      obtain ⟨hlen_prev, hspec_prev⟩ := ih
      set prev := fixedLoop (fun _ m => reachMaskStepBits xs m) (reachMaskInitBits (parseN_u xs) i_u) ds
      set S_prev := (stepReach M)^[ds.length] ({⟨i_u.length, hi⟩} : Finset (Fin n))
      have hlen_next : (reachMaskStepBits xs prev).length = n := by
        rw [reachMaskStepBits_length, hn]
      have hpred : ∀ (u : List Bool) (hu : u.length < n),
          bitIf (dropUnary u prev) [true] (bitIf (hasReachablePredBits xs prev u) [true] [false]) =
            [decide (⟨u.length, hu⟩ ∈ stepReach M S_prev)] := by
        intro u hu
        rw [bitIf_dropUnary_eq prev u (by omega)]
        have hprev_u := hspec_prev ⟨u.length, hu⟩ (by omega)
        dsimp only at hprev_u
        rw [hprev_u]
        have hhp := hhp_all prev hlen_prev S_prev (fun w => hspec_prev w (by omega)) u hu
        rw [hhp]
        have hmem_step : (⟨u.length, hu⟩ : Fin n) ∈ stepReach M S_prev ↔
            (⟨u.length, hu⟩ : Fin n) ∈ S_prev ∨ ∃ w ∈ S_prev, 0 < M w ⟨u.length, hu⟩ := by
          unfold stepReach
          simp [Finset.mem_union, Finset.mem_filter]
        by_cases h1 : (⟨u.length, hu⟩ : Fin n) ∈ S_prev
        · have h2 : (⟨u.length, hu⟩ : Fin n) ∈ stepReach M S_prev := hmem_step.mpr (Or.inl h1)
          simp [h1, h2]
        · by_cases h2 : ∃ w ∈ S_prev, 0 < M w ⟨u.length, hu⟩
          · have h3 : (⟨u.length, hu⟩ : Fin n) ∈ stepReach M S_prev := hmem_step.mpr (Or.inr h2)
            simp [h1, h2, h3, bitIf_true]
          · have h3 : ¬ (⟨u.length, hu⟩ : Fin n) ∈ stepReach M S_prev := by
              rw [hmem_step]; exact fun h => h.elim h1 h2
            simp [h1, h2, h3, bitIf_false]
      have hbuild_eq : ∀ (c : List Bool) (hc : c.length ≤ n),
          buildRow (fun u => bitIf (dropUnary u prev) [true]
            (bitIf (hasReachablePredBits xs prev u) [true] [false])) c =
          buildRow (fun u => [if hu : u.length < n then decide (⟨u.length, hu⟩ ∈ stepReach M S_prev) else false]) c := by
        intro c
        induction c with
        | nil => intro _; simp [buildRow]
        | cons _ cs ihc =>
          intro hc
          simp only [List.length_cons] at hc
          simp only [buildRow, ihc (by omega)]
          have hcs : cs.length < n := by omega
          rw [hpred cs hcs]; simp [hcs]
      have hstep_eq : fixedLoop (fun _ m => reachMaskStepBits xs m) (reachMaskInitBits (parseN_u xs) i_u) (hd :: ds) =
          buildRow (fun u => [if hu : u.length < n then decide (⟨u.length, hu⟩ ∈ stepReach M S_prev) else false])
            (parseN_u xs) := by
        simp only [fixedLoop]
        exact hbuild_eq (parseN_u xs) (le_of_eq hn)
      refine ⟨hlen_next, fun v hv => ?_⟩
      simp only [List.length_cons, Function.iterate_succ_apply']
      have hcong : ∀ u1 u2 : List Bool, u1.length = u2.length →
          (if hu : u1.length < n then decide (⟨u1.length, hu⟩ ∈ stepReach M S_prev) else false) =
          (if hu : u2.length < n then decide (⟨u2.length, hu⟩ ∈ stepReach M S_prev) else false) := by
        intro u1 u2 h; simp [h]
      have hget : (fixedLoop (fun _ m => reachMaskStepBits xs m)
          (reachMaskInitBits (parseN_u xs) i_u) (hd :: ds))[v.val]'hv =
          (buildRow (fun u => [if hu : u.length < n then decide (⟨u.length, hu⟩ ∈ stepReach M S_prev) else false])
            (parseN_u xs))[v.val]'(by rw [← hstep_eq]; exact hv) :=
        by simp only [hstep_eq]
      rw [hget, buildRow_single_bit_getElem_cong _ hcong _ hn v.val v.isLt]
      simp [v.isLt, S_prev]
  intro v hv
  have h := (hstep_ind (parseN_u xs)).2 v hv
  rw [hn] at h
  exact h

theorem reachMaskBits_spec (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    let mask := reachMaskBits (encodeBundledOracleInput inp) i_u
    mask.length = inp.n ∧
    ∀ (v : Fin inp.n) (hv : v.val < mask.length), mask[v.val]'hv =
      decide (v ∈ reachableFinsetComp M ⟨i_u.length, hi⟩) := by
  intro sol M mask
  exact reachMaskBits_spec_aux M (encodeBundledOracleInput inp) (parseBundled_streams inp).1
    (fun m hm S hspec u hu => hasReachablePredBits_spec inp hval m hm S hspec u hu) i_u hi

/-! ## 2. Reachable Vertex Count & `r`-th Reachable Vertex in `BitPoly` -/

/-- Count the number of `true` bits in `mask` at indices `0, ..., bound.length - 1` (in unary). -/
def prefixTrueCount (mask bound : List Bool) : List Bool :=
  fixedLoop (fun j_u acc => bitIf (dropUnary j_u mask) (true :: acc) acc) [] bound

theorem prefixTrueCount_length_le (mask bound : List Bool) :
    (prefixTrueCount mask bound).length ≤ bound.length := by
  unfold prefixTrueCount
  induction bound with
  | nil => simp [fixedLoop]
  | cons _ bs ih =>
    simp only [fixedLoop, List.length_cons]
    cases dropUnary bs mask with
    | nil => rw [bitIf_nil]; omega
    | cons b _ =>
      cases b
      · rw [bitIf_cons_false]; omega
      · rw [bitIf_cons_true, List.length_cons]; omega

theorem prefixTrueCount_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => prefixTrueCount (v 0) (v 1)) := by
  unfold prefixTrueCount
  have hstep : BitPoly (fun s : Fin 4 → List Bool =>
      bitIf (dropUnary (s 0) (s 2)) (true :: s 1) (s 1)) :=
    BitPoly.bitIf (dropUnary_bitPoly (BitPoly.proj 0) (BitPoly.proj 2))
      (BitPoly.cons true (BitPoly.proj 1)) (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 1) (BitPoly.const []) hstep (fun c v => by
    change (prefixTrueCount (v 0) c).length ≤ _
    have h := prefixTrueCount_length_le (v 0) c
    simp only [pow_one, one_mul]; omega)

theorem prefixTrueCount_bitPoly {m : ℕ} {mask bound : (Fin m → List Bool) → List Bool}
    (hm : BitPoly mask) (hb : BitPoly bound) :
    BitPoly (fun v => prefixTrueCount (mask v) (bound v)) :=
  BitPoly.comp2 prefixTrueCount_bitPoly2 hm hb

private lemma prefixTrueCount_eq_countP {n : ℕ} (mask : List Bool) (hmask : mask.length = n)
    (S : Finset (Fin n)) (hspec : ∀ v : Fin n, mask[v.val]'(by omega) = decide (v ∈ S))
    (bound : List Bool) (hb : bound.length ≤ n) :
    (prefixTrueCount mask bound).length =
      ((List.finRange n).take bound.length).countP (fun v => decide (v ∈ S)) := by
  unfold prefixTrueCount
  induction bound with
  | nil => simp [fixedLoop]
  | cons _ bs ih =>
    simp only [List.length_cons] at hb ⊢
    have hlt : bs.length < n := by omega
    have htake : (List.finRange n).take (bs.length + 1) =
        (List.finRange n).take bs.length ++ [⟨bs.length, hlt⟩] := by
      have hlen : bs.length < (List.finRange n).length := by simp [hlt]
      rw [List.take_succ_eq_append_getElem hlen]
      simp [List.getElem_finRange]
    rw [htake, List.countP_append, List.countP_cons, List.countP_nil]
    simp only [fixedLoop]
    rw [bitIf_dropUnary_eq mask bs (by omega)]
    have hbs := hspec ⟨bs.length, hlt⟩
    dsimp only at hbs
    rw [hbs]
    by_cases hmem : (⟨bs.length, hlt⟩ : Fin n) ∈ S
    · simp [hmem, ih (by omega)]
    · simp [hmem, ih (by omega)]

/-- Unary count `k = |reachableFinsetComp M i|` of reachable vertices. -/
def reachCountBits (xs i_u : List Bool) : List Bool :=
  prefixTrueCount (reachMaskBits xs i_u) (parseN_u xs)

theorem reachCountBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => reachCountBits (xs v) (i_u v)) :=
  prefixTrueCount_bitPoly (reachMaskBits_bitPoly hxs hi) (parseN_u_bitPoly hxs)

/-- Unary index of the `r`-th reachable vertex in ascending order (`(reachableListComp M i)[r].val`). -/
def kthReachVertBits (xs i_u r_u : List Bool) : List Bool :=
  let mask := reachMaskBits xs i_u
  fixedLoop (fun v_u acc =>
    bitIf (dropUnary v_u mask)
      (bitIf (uEq (prefixTrueCount mask v_u) r_u) v_u acc) acc) [] (parseN_u xs)

theorem kthReachVertBits_length_le (xs i_u r_u : List Bool) :
    (kthReachVertBits xs i_u r_u).length ≤ (parseN_u xs).length := by
  unfold kthReachVertBits; dsimp only
  generalize parseN_u xs = c
  induction c with
  | nil => simp [fixedLoop]
  | cons _ cs ih =>
    simp only [fixedLoop, List.length_cons]
    cases dropUnary cs (reachMaskBits xs i_u) with
    | nil => rw [bitIf_nil]; omega
    | cons b _ =>
      cases b
      · rw [bitIf_cons_false]; omega
      · rw [bitIf_cons_true, uEq_spec]
        split_ifs
        · rw [bitIf_true]; omega
        · rw [bitIf_false]; omega

theorem kthReachVertBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => kthReachVertBits (v 0) (v 1) (v 2)) := by
  unfold kthReachVertBits; dsimp only
  have hxs := BitPoly.proj (m := 5) 2
  have hi := BitPoly.proj (m := 5) 3
  have hr := BitPoly.proj (m := 5) 4
  have hv := BitPoly.proj (m := 5) 0
  have hacc := BitPoly.proj (m := 5) 1
  have hmask := reachMaskBits_bitPoly hxs hi
  have hstep : BitPoly (fun s : Fin 5 → List Bool =>
      bitIf (dropUnary (s 0) (reachMaskBits (s 2) (s 3)))
        (bitIf (uEq (prefixTrueCount (reachMaskBits (s 2) (s 3)) (s 0)) (s 4)) (s 0) (s 1)) (s 1)) :=
    BitPoly.bitIf (dropUnary_bitPoly hv hmask)
      (BitPoly.bitIf (BitPoly.uEq (prefixTrueCount_bitPoly hmask hv) hr) hv hacc) hacc
  exact BitPoly.fixedLoop 1 1 (parseN_u_bitPoly (BitPoly.proj 0)) (BitPoly.const []) hstep (fun c v => by
    change (fixedLoop (fun v_u acc =>
      bitIf (dropUnary v_u (reachMaskBits (v 0) (v 1)))
        (bitIf (uEq (prefixTrueCount (reachMaskBits (v 0) (v 1)) v_u) (v 2)) v_u acc) acc) [] c).length ≤ _
    have hlen : ∀ d, (fixedLoop (fun v_u acc =>
      bitIf (dropUnary v_u (reachMaskBits (v 0) (v 1)))
        (bitIf (uEq (prefixTrueCount (reachMaskBits (v 0) (v 1)) v_u) (v 2)) v_u acc) acc) [] d).length ≤ d.length := by
      intro d; induction d with
      | nil => simp [fixedLoop]
      | cons _ ds ih =>
        simp only [fixedLoop, List.length_cons]
        cases dropUnary ds (reachMaskBits (v 0) (v 1)) with
        | nil => rw [bitIf_nil]; omega
        | cons b _ =>
          cases b
          · rw [bitIf_cons_false]; omega
          · rw [bitIf_cons_true, uEq_spec]
            split_ifs
            · rw [bitIf_true]; omega
            · rw [bitIf_false]; omega
    have := hlen c
    simp only [pow_one, one_mul]; omega)

theorem kthReachVertBits_bitPoly {m : ℕ} {xs i_u r_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) (hr : BitPoly r_u) :
    BitPoly (fun v => kthReachVertBits (xs v) (i_u v) (r_u v)) :=
  BitPoly.comp3 kthReachVertBits_bitPoly3 hxs hi hr

private lemma kthReachVertBits_cong (xs i_u r1 r2 : List Bool) (h : r1.length = r2.length) :
    kthReachVertBits xs i_u r1 = kthReachVertBits xs i_u r2 := by
  unfold kthReachVertBits; dsimp only
  apply fixedLoop_congr
  intro v_u acc
  rw [uEq_spec, uEq_spec, h]

/-- Sorted `Finset (Fin n)` equals `(List.finRange n).filter (fun v => decide (v ∈ S))`. -/
private lemma finset_sort_eq_filter_finRange {n : ℕ} (S : Finset (Fin n)) :
    S.sort (· ≤ ·) = (List.finRange n).filter (fun v => decide (v ∈ S)) := by
  have hsorted1 : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)
  have hsorted2 : ((List.finRange n).filter (fun v => decide (v ∈ S))).Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hmem : ∀ x : Fin n, x ∈ S.sort (· ≤ ·) ↔ x ∈ (List.finRange n).filter (fun v => decide (v ∈ S)) := by
    intro x
    simp [Finset.mem_sort, List.mem_filter, List.mem_finRange]
  -- Two strictly increasing lists with the same elements are equal
  have huniq : ∀ (l1 l2 : List (Fin n)), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ _ h
      cases l2 with
      | nil => rfl
      | cons y _ => exact absurd ((h y).mpr List.mem_cons_self) (by simp)
    | cons x xs ih =>
      intro l2 h1 h2 h
      cases l2 with
      | nil => exact absurd ((h x).mp List.mem_cons_self) (by simp)
      | cons y ys =>
        rw [List.pairwise_cons] at h1 h2
        have hxy : x = y := by
          have hx : x ∈ y :: ys := (h x).mp List.mem_cons_self
          have hy : y ∈ x :: xs := (h y).mpr List.mem_cons_self
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact absurd (lt_trans (h1.1 y hy') (h2.1 x hx')) (lt_irrefl x)
        subst hxy
        congr 1
        apply ih ys h1.2 h2.2
        intro z
        constructor
        · intro hz
          have hmem2 := (h z).mp (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hmem2 with rfl | hz2
          · exact absurd (h1.1 z hz) (lt_irrefl z)
          · exact hz2
        · intro hz
          have hmem1 := (h z).mpr (List.mem_cons_of_mem x hz)
          rcases List.mem_cons.mp hmem1 with rfl | hz1
          · exact absurd (h2.1 z hz) (lt_irrefl z)
          · exact hz1
  exact huniq _ _ hsorted1 hsorted2 hmem

private lemma countP_take_lt_getElem_filter {n : ℕ} (S : Finset (Fin n)) (r : ℕ)
    (hr : r < ((List.finRange n).filter (fun v => decide (v ∈ S))).length) :
    let v0 := ((List.finRange n).filter (fun v => decide (v ∈ S)))[r]'hr
    v0 ∈ S ∧
    ((List.finRange n).take v0.val).countP (fun v => decide (v ∈ S)) = r ∧
    ∀ (u : Fin n), u ∈ S → ((List.finRange n).take u.val).countP (fun v => decide (v ∈ S)) = r → u = v0 := by
  intro v0
  have hv0_mem : v0 ∈ S := by
    have hmem := List.getElem_mem hr
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2
  have hcount_lt : ∀ (u : Fin n),
      ((List.finRange n).take u.val).countP (fun v => decide (v ∈ S)) =
      (((List.finRange n).filter (fun v => decide (v ∈ S))).filter (fun v => decide (v < u))).length := by
    intro u
    rw [List.countP_eq_length_filter]
    have hfilt : ((List.finRange n).take u.val).filter (fun v => decide (v ∈ S)) =
        ((List.finRange n).filter (fun v => decide (v ∈ S))).filter (fun v => decide (v < u)) := by
      rw [List.filter_filter]
      have htake_eq : (List.finRange n).take u.val = (List.finRange n).filter (fun v => decide (v < u)) := by
        have h1 : ∀ k (hk : k ≤ n), (List.finRange n).take k = (List.finRange n).filter (fun v => decide (v.val < k)) := by
          intro k hk
          have hgen : ∀ (m : ℕ), m ≤ n →
              (List.finRange n).take m = ((List.finRange n).take m).filter (fun v => decide (v.val < m)) := by
            intro m hm
            symm; rw [List.filter_eq_self]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            have hidx' : idx < m := by have := List.length_take_le m (List.finRange n); omega
            simp [List.getElem_take, List.getElem_finRange, hidx']
          have hdrop : ((List.finRange n).drop k).filter (fun v => decide (v.val < k)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
            simp [List.getElem_drop, List.getElem_finRange]
          conv_rhs => rw [← List.take_append_drop k (List.finRange n)]
          rw [List.filter_append, hdrop, List.append_nil, ← hgen k hk]
        exact h1 u.val (le_of_lt u.isLt)
      rw [htake_eq, List.filter_filter]
      congr 1; funext x; rw [Bool.and_comm]
    rw [hfilt]
  have hsorted : ((List.finRange n).filter (fun v => decide (v ∈ S))).Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact hij
  have hprefix : ∀ (j : ℕ) (hj : j < ((List.finRange n).filter (fun v => decide (v ∈ S))).length),
      (((List.finRange n).filter (fun v => decide (v ∈ S))).filter
        (fun v => decide (v < ((List.finRange n).filter (fun v => decide (v ∈ S)))[j]'hj))).length = j := by
    intro j hj
    set fl := (List.finRange n).filter (fun v => decide (v ∈ S))
    have h1 : fl.filter (fun v => decide (v < fl[j]'hj)) = fl.take j := by
      conv_lhs => arg 2; rw [← List.take_append_drop j fl]
      rw [List.filter_append]
      have hleft : (fl.take j).filter (fun v => decide (v < fl[j]'hj)) = fl.take j := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        have hidx' : idx < j := by have := List.length_take_le j fl; omega
        rw [List.getElem_take, decide_eq_true_eq]
        exact List.pairwise_iff_getElem.mp hsorted idx j (by omega) hj hidx'
      have hright : (fl.drop j).filter (fun v => decide (v < fl[j]'hj)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop, decide_eq_true_eq]
        by_cases hz : idx = 0
        · subst hz; simp
        · exact not_lt_of_gt (List.pairwise_iff_getElem.mp hsorted j (j + idx) hj
            (by rw [List.length_drop] at hidx; omega) (by omega))
      rw [hleft, hright, List.append_nil]
    rw [h1, List.length_take_of_le (le_of_lt hj)]
  refine ⟨hv0_mem, by rw [hcount_lt v0]; exact hprefix r hr, ?_⟩
  intro u hu hcnt
  have hu_mem : u ∈ (List.finRange n).filter (fun v => decide (v ∈ S)) := by
    simp [List.mem_filter, List.mem_finRange, hu]
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu_mem
  rw [hcount_lt, hprefix j hj] at hcnt
  subst hcnt; rfl

/-- Count the vertices of any mask, including a strongly connected component. -/
theorem countMask_length {n : ℕ} (S : Finset (Fin n)) (bits clock : List Bool)
    (hn : clock.length = n) (hmlen : bits.length = n)
    (hmspec : ∀ v : Fin n, ∀ hv : v.val < bits.length, bits[v.val]'hv = decide (v ∈ S)) :
    (prefixTrueCount bits clock).length = (S.sort (· ≤ ·)).length := by
  rw [prefixTrueCount_eq_countP _ hmlen _ (fun v => hmspec v (by omega)) _ (le_of_eq hn), hn,
    List.take_of_length_le (by simp), List.countP_eq_length_filter,
    finset_sort_eq_filter_finRange]

/-- Select the r-th member of a nonempty mask in increasing vertex order. -/
def selectVertex (clock bits r_u : List Bool) :=
  fixedLoop (fun v_u acc =>
    bitIf (dropUnary v_u bits)
      (bitIf (uEq (prefixTrueCount bits v_u) r_u) v_u acc) acc) [] clock

theorem selectVertex_length {n : ℕ} (S : Finset (Fin n)) (bits clock r_u : List Bool)
    (hn : clock.length = n) (hmlen : bits.length = n)
    (hmspec : ∀ v : Fin n, ∀ hv : v.val < bits.length, bits[v.val]'hv = decide (v ∈ S))
    (hr : r_u.length < (S.sort (· ≤ ·)).length) :
    (selectVertex clock bits r_u).length = ((S.sort (· ≤ ·))[r_u.length]'hr).val := by
  let verts := S.sort (· ≤ ·)
  have hverts_eq : verts = (List.finRange n).filter (fun v => decide (v ∈ S)) :=
    finset_sort_eq_filter_finRange S
  have hr' : r_u.length < ((List.finRange n).filter (fun v => decide (v ∈ S))).length := by
    rwa [← hverts_eq]
  obtain ⟨hv0_S, hv0_cnt, hv0_uniq⟩ := countP_take_lt_getElem_filter S r_u.length hr'
  set v0 := ((List.finRange n).filter (fun v => decide (v ∈ S)))[r_u.length]'hr'
  have hv0_eq : v0 = verts[r_u.length]'hr := by simp only [v0, hverts_eq]
  rw [← hv0_eq]
  unfold selectVertex
  have hgen : ∀ (d : List Bool) (hd : d.length ≤ n),
      (v0.val < d.length → (fixedLoop (fun v_u acc =>
        bitIf (dropUnary v_u bits)
          (bitIf (uEq (prefixTrueCount bits v_u) r_u) v_u acc) acc)
        [] d).length = v0.val) := by
    intro d
    induction d with
    | nil => intro _ hlt; simp at hlt
    | cons _ ds ih =>
      intro hd hlt
      simp only [List.length_cons] at hd hlt
      have hds_lt : ds.length < n := by omega
      simp only [fixedLoop]
      rw [bitIf_dropUnary_eq _ ds (by omega)]
      have hds_spec := hmspec ⟨ds.length, hds_lt⟩ (by omega)
      dsimp only at hds_spec
      rw [hds_spec]
      by_cases hmem : (⟨ds.length, hds_lt⟩ : Fin n) ∈ S
      · simp only [hmem, decide_true, ↓reduceIte]
        rw [uEq_spec, prefixTrueCount_eq_countP _ hmlen S (fun v => hmspec v (by omega)) ds (le_of_lt hds_lt)]
        by_cases hcnt : ((List.finRange n).take ds.length).countP (fun v => decide (v ∈ S)) = r_u.length
        · simp only [hcnt, ↓reduceIte, bitIf_true]
          have heq := hv0_uniq ⟨ds.length, hds_lt⟩ hmem hcnt
          exact congrArg Fin.val heq
        · simp only [hcnt, ↓reduceIte, bitIf_false]
          have hne : ds.length ≠ v0.val := by
            intro heq; rw [heq] at hcnt; exact hcnt hv0_cnt
          exact ih (by omega) (by omega)
      · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hne : ds.length ≠ v0.val := by
          intro heq
          have : (⟨ds.length, hds_lt⟩ : Fin n) = v0 := Fin.ext heq
          rw [this] at hmem; exact hmem hv0_S
        exact ih (by omega) (by omega)
  exact hgen clock (le_of_eq hn) (by rw [hn]; exact v0.isLt)

theorem reachCountBits_length (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    (reachCountBits (encodeBundledOracleInput inp) i_u).length =
      ((reachableFinsetComp M ⟨i_u.length, hi⟩).sort (· ≤ ·)).length := by
  intro sol M
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseBundled_streams inp
  obtain ⟨hmlen, hmspec⟩ := reachMaskBits_spec inp hval i_u hi
  exact countMask_length _ _ _ hn hmlen hmspec

theorem kthReachVertBits_length (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u r_u : List Bool) (hi : i_u.length < inp.n)
    (hr : r_u.length < ((reachableFinsetComp
      (inp.game.roundMatrix (solveIntGameFast inp.game inp.oracleVec).despotPolicy
        (solveIntGameFast inp.game inp.oracleVec).tribunePolicy) ⟨i_u.length, hi⟩).sort (· ≤ ·)).length) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    let verts := (reachableFinsetComp M ⟨i_u.length, hi⟩).sort (· ≤ ·)
    (kthReachVertBits (encodeBundledOracleInput inp) i_u r_u).length = (verts[r_u.length]'hr).val := by
  intro sol M verts
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseBundled_streams inp
  obtain ⟨hmlen, hmspec⟩ := reachMaskBits_spec inp hval i_u hi
  exact selectVertex_length _ _ _ r_u hn hmlen hmspec hr

/-! ## 3. Reachable Submatrix & Faddeev-LeVerrier Characteristic Polynomial in `BitPoly` -/

/-- Single signed cell of the `k × k` reachable submatrix. -/
def subMatCellBits (xs i_u r_u c_u : List Bool) : List Bool :=
  false :: padFalse (parseWFad_u xs)
    (roundMatrixEntryBits xs (kthReachVertBits xs i_u r_u) (kthReachVertBits xs i_u c_u))

private lemma subMatCellBits_length (xs i_u r_u c_u : List Bool) :
    (subMatCellBits xs i_u r_u c_u).length = (parseWFad_u xs).length + 1 := by
  unfold subMatCellBits; simp [padFalse_length]

theorem subMatCellBits_bitPoly4 :
    BitPoly (fun s : Fin 4 → List Bool => subMatCellBits (s 2) (s 3) (s 1) (s 0)) := by
  unfold subMatCellBits
  have hxs4 := BitPoly.proj (m := 4) 2
  have hi4 := BitPoly.proj (m := 4) 3
  have hr4 := BitPoly.proj (m := 4) 1
  have hc4 := BitPoly.proj (m := 4) 0
  exact BitPoly.cons false (BitPoly.padFalse (parseWFad_u_bitPoly hxs4)
    (roundMatrixEntryBits_bitPoly hxs4
      (kthReachVertBits_bitPoly hxs4 hi4 hr4)
      (kthReachVertBits_bitPoly hxs4 hi4 hc4)))

/-- One row of the `k × k` signed reachable submatrix. -/
def subMatRowBits (xs i_u r_u : List Bool) : List Bool :=
  buildRow (fun c_u => subMatCellBits xs i_u r_u c_u) (reachCountBits xs i_u)

private lemma subMatRowBits_length (xs i_u r_u : List Bool) :
    (subMatRowBits xs i_u r_u).length = (reachCountBits xs i_u).length * ((parseWFad_u xs).length + 1) := by
  unfold subMatRowBits
  exact buildRow_length _ ((parseWFad_u xs).length + 1) (fun c_u => subMatCellBits_length xs i_u r_u c_u)
    (reachCountBits xs i_u)

private lemma fin4_cons_0 (a : List Bool) (f : Fin 3 → List Bool) :
    (Fin.cons a f : Fin 4 → List Bool) 0 = a := rfl
private lemma fin4_cons_1 (a : List Bool) (f : Fin 3 → List Bool) :
    (Fin.cons a f : Fin 4 → List Bool) 1 = f 0 := rfl
private lemma fin4_cons_2 (a : List Bool) (f : Fin 3 → List Bool) :
    (Fin.cons a f : Fin 4 → List Bool) 2 = f 1 := rfl
private lemma fin4_cons_3 (a : List Bool) (f : Fin 3 → List Bool) :
    (Fin.cons a f : Fin 4 → List Bool) 3 = f 2 := rfl

private lemma bitPoly_buildRow_3_aux {clock : (Fin 3 → List Bool) → List Bool}
    {cell : (Fin 4 → List Bool) → List Bool} {C D : ℕ}
    (hclk : BitPoly clock) (hcell : BitPoly cell)
    (hbound : ∀ u v, (cell (Fin.cons u v)).length ≤ C * (tupleLen v + u.length + 1) ^ D)
    {target : (Fin 3 → List Bool) → List Bool}
    (heq : ∀ v, buildRow (fun u => cell (Fin.cons u v)) (clock v) = target v) :
    BitPoly target := by
  have h := BitPoly.buildRow C D hclk hcell hbound
  have hfun : (fun v => buildRow (fun u => cell (Fin.cons u v)) (clock v)) = target := funext heq
  exact hfun ▸ h

theorem subMatRowBits_bitPoly3 :
    BitPoly (fun s : Fin 3 → List Bool => subMatRowBits (s 1) (s 2) (s 0)) := by
  have hxs3 := BitPoly.proj (m := 3) 1
  have hi3 := BitPoly.proj (m := 3) 2
  obtain ⟨Cw, Dw, hCw⟩ := BitPoly.length_poly (parseWFad_u_bitPoly hxs3)
  refine bitPoly_buildRow_3_aux (C := Cw + 1) (D := Dw)
    (reachCountBits_bitPoly hxs3 hi3) subMatCellBits_bitPoly4 ?_ ?_
  · intro u s
    rw [subMatCellBits_length, fin4_cons_2]
    have h1 := hCw s
    have h2 : (tupleLen s + 1) ^ Dw ≤ (tupleLen s + u.length + 1) ^ Dw :=
      Nat.pow_le_pow_left (by omega) Dw
    have h3 : 1 ≤ (tupleLen s + u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
    calc (parseWFad_u (s 1)).length + 1
        ≤ Cw * (tupleLen s + 1) ^ Dw + 1 := Nat.add_le_add_right h1 1
      _ ≤ Cw * (tupleLen s + u.length + 1) ^ Dw + 1 * (tupleLen s + u.length + 1) ^ Dw :=
          Nat.add_le_add (Nat.mul_le_mul_left Cw h2) (by omega)
      _ = (Cw + 1) * (tupleLen s + u.length + 1) ^ Dw := by ring
  · intro s
    unfold subMatRowBits
    apply congrArg (fun f => buildRow f (reachCountBits (s 1) (s 2)))
    funext c_u
    rw [fin4_cons_0, fin4_cons_1, fin4_cons_2, fin4_cons_3]

/-- Build the `k × k` signed reachable submatrix for initial state `i_u`, at width `wFad`. -/
def subMatBits (xs i_u : List Bool) : List Bool :=
  let k_u := reachCountBits xs i_u
  let wFad := parseWFad_u xs
  buildMat k_u (fun r_u c_u =>
    false :: padFalse wFad (roundMatrixEntryBits xs (kthReachVertBits xs i_u r_u) (kthReachVertBits xs i_u c_u)))

theorem subMatBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => subMatBits (v 0) (v 1)) := by
  have heq : (fun v : Fin 2 → List Bool => subMatBits (v 0) (v 1)) =
      (fun v : Fin 2 → List Bool => buildRow (fun r_u => subMatRowBits (v 0) (v 1) r_u) (reachCountBits (v 0) (v 1))) := rfl
  rw [heq]
  obtain ⟨Ck, Dk, hCk⟩ := BitPoly.length_poly (reachCountBits_bitPoly (BitPoly.proj (m := 2) 0) (BitPoly.proj 1))
  obtain ⟨Cw2, Dw2, hCw2⟩ := BitPoly.length_poly (parseWFad_u_bitPoly (BitPoly.proj (m := 2) 0))
  exact BitPoly.buildRow (Ck * (Cw2 + 1)) (Dk + Dw2)
    (reachCountBits_bitPoly (BitPoly.proj 0) (BitPoly.proj 1)) subMatRowBits_bitPoly3 (fun u v => by
      change (subMatRowBits (v 0) (v 1) u).length ≤ _
      rw [subMatRowBits_length]
      have hk := hCk v
      have hw := hCw2 v
      have h1 : (tupleLen v + 1) ^ Dk ≤ (tupleLen v + u.length + 1) ^ Dk := Nat.pow_le_pow_left (by omega) Dk
      have h2 : (tupleLen v + 1) ^ Dw2 ≤ (tupleLen v + u.length + 1) ^ Dw2 := Nat.pow_le_pow_left (by omega) Dw2
      have h3 : 1 ≤ (tupleLen v + u.length + 1) ^ Dw2 := Nat.one_le_pow _ _ (by omega)
      have h4 : (parseWFad_u (v 0)).length + 1 ≤ (Cw2 + 1) * (tupleLen v + u.length + 1) ^ Dw2 := by
        calc (parseWFad_u (v 0)).length + 1
            ≤ Cw2 * (tupleLen v + 1) ^ Dw2 + 1 := Nat.add_le_add_right hw 1
          _ ≤ Cw2 * (tupleLen v + u.length + 1) ^ Dw2 + 1 * (tupleLen v + u.length + 1) ^ Dw2 :=
              Nat.add_le_add (Nat.mul_le_mul_left Cw2 h2) (by omega)
          _ = (Cw2 + 1) * (tupleLen v + u.length + 1) ^ Dw2 := by ring
      calc (reachCountBits (v 0) (v 1)).length * ((parseWFad_u (v 0)).length + 1)
          ≤ (Ck * (tupleLen v + u.length + 1) ^ Dk) * ((Cw2 + 1) * (tupleLen v + u.length + 1) ^ Dw2) :=
            Nat.mul_le_mul (le_trans hk (Nat.mul_le_mul_left Ck h1)) h4
        _ = Ck * (Cw2 + 1) * (tupleLen v + u.length + 1) ^ (Dk + Dw2) := by rw [pow_add]; ring)

theorem subMatBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => subMatBits (xs v) (i_u v)) :=
  BitPoly.comp2 subMatBits_bitPoly2 hxs hi

/-- Bit-level Faddeev-LeVerrier characteristic polynomial for state `i_u`. -/
def stateCharpolyBits (xs i_u : List Bool) : List Bool :=
  faddeevCharpolyBits (reachCountBits xs i_u) (parseWFad_u xs) (subMatBits xs i_u)

theorem stateCharpolyBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => stateCharpolyBits (xs v) (i_u v)) :=
  BitPolyFaddeev.BitPoly.faddeevCharpolyBits (reachCountBits_bitPoly hxs hi)
    (parseWFad_u_bitPoly hxs) (subMatBits_bitPoly hxs hi)

private lemma nat_le_two_pow_self (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; have := Nat.one_le_pow a 2 (by norm_num); omega

private lemma explicitIntGameSize_ge_add_one (inp : BundledOracleInput) :
    inp.n + 1 ≤ explicitIntGameSize inp.game := by
  unfold explicitIntGameSize encodeIntGame
  simp only [List.length_append]
  have h1 : (encodeNat inp.n).length ≥ 2 := by
    unfold encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have h2 : (encodeList (encodeList encodeNat)
      ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val)).length ≥ inp.n := by
    have hfm : ∀ (ls : List (List ℕ)), (ls.flatMap (encodeList encodeNat)).length ≥ ls.length := by
      intro ls; induction ls with
      | nil => simp
      | cons l ls' ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have hlen : (encodeList encodeNat l).length ≥ 2 := by
          unfold encodeList encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega
        omega
    have hge := hfm ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val)
    simp only [List.length_map, List.length_finRange] at hge
    change (encodeNat _ ++ _).length ≥ inp.n
    rw [List.length_append]; omega
  omega

theorem stateCharpolyBits_eq (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    stateCharpolyBits (encodeBundledOracleInput inp) i_u =
      EntropyGames.encodeList EntropyGames.encodeInt (stateValuePolyFaddeev M ⟨i_u.length, hi⟩) := by
  intro sol M
  set b := canonicalBitWidth inp.game
  set L := explicitIntGameSize inp.game
  set verts := (reachableFinsetComp M ⟨i_u.length, hi⟩).sort (· ≤ ·)
  set k := verts.length
  set A_fin : Matrix (Fin k) (Fin k) ℤ :=
    Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseBundled_streams inp
  obtain ⟨hL, hb, _, _, _, _, _, _⟩ := parseBundled_params inp
  have hk_eq : (reachCountBits (encodeBundledOracleInput inp) i_u).length = k := reachCountBits_length inp hval i_u hi
  have hkth_len : ∀ (r_u : List Bool) (hr : r_u.length < k),
      (kthReachVertBits (encodeBundledOracleInput inp) i_u r_u).length = (verts[r_u.length]'hr).val :=
    fun r_u hr => kthReachVertBits_length inp hval i_u r_u hi hr
  have hentry_eq : ∀ (u_u v_u : List Bool) (hu : u_u.length < inp.n) (hv : v_u.length < inp.n),
      roundMatrixEntryBits (encodeBundledOracleInput inp) u_u v_u = natToBin (M ⟨u_u.length, hu⟩ ⟨v_u.length, hv⟩) :=
    fun u_u v_u hu hv => roundMatrixEntryBits_eq inp hval u_u v_u hu hv
  generalize hxs : encodeBundledOracleInput inp = xs at hn hL hb hk_eq hkth_len hentry_eq ⊢
  have hk_le_n : k ≤ inp.n := by
    dsimp only [k, verts]
    rw [Finset.length_sort]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hwFad_len : (parseWFad_u xs).length = inp.n * (2 * L + b + 1) + 2 := by
    unfold parseWFad_u; dsimp only
    simp only [List.length_append, List.length_cons, List.length_nil, unaryMul_length, hn, hL, hb]
    ring
  have hrow_M : ∀ u v : Fin inp.n, M u v ≤ 2 ^ b := fun u v => by
    have h1 : M u v ≤ ∑ j : Fin inp.n, M u j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    exact le_trans h1 (rowSum_le_two_pow_explicitSize inp.game (sol.tribunePolicy.val (sol.despotPolicy.val u)))
  have hA_bound : ∀ r c : Fin k, (A_fin r c).natAbs ≤ 2 ^ b := fun r c => by
    simpa [A_fin] using hrow_M (verts.get r) (verts.get c)
  have hW_bound : ((k + 1) ^ 2 * (2 ^ b + 1)) ^ k < 2 ^ (parseWFad_u xs).length := by
    rw [hwFad_len]
    have hL_ge : inp.n + 1 ≤ L := explicitIntGameSize_ge_add_one inp
    have hk1_le : k + 1 ≤ 2 ^ L := le_trans (by omega) (nat_le_two_pow_self L)
    have hsq : (k + 1) ^ 2 ≤ 2 ^ (2 * L) := by
      rw [sq, show 2 * L = L + L by omega, pow_add]
      exact Nat.mul_le_mul hk1_le hk1_le
    have h2b1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
      rw [pow_succ]; have := Nat.one_le_pow b 2 (by norm_num); omega
    have hbase : (k + 1) ^ 2 * (2 ^ b + 1) ≤ 2 ^ (2 * L + b + 1) := by
      rw [show 2 * L + b + 1 = 2 * L + (b + 1) by omega, pow_add]
      exact Nat.mul_le_mul hsq h2b1
    have hpow : ((k + 1) ^ 2 * (2 ^ b + 1)) ^ k ≤ 2 ^ (k * (2 * L + b + 1)) := by
      calc ((k + 1) ^ 2 * (2 ^ b + 1)) ^ k
          ≤ (2 ^ (2 * L + b + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ = 2 ^ (k * (2 * L + b + 1)) := by rw [← pow_mul, mul_comm]
    have hexp : k * (2 * L + b + 1) < inp.n * (2 * L + b + 1) + 2 := by
      have := Nat.mul_le_mul_right (2 * L + b + 1) hk_le_n; omega
    exact lt_of_le_of_lt hpow (Nat.pow_lt_pow_right (by norm_num) hexp)
  have hsubMat_enc : MatEncodes (reachCountBits xs i_u) (parseWFad_u xs) (subMatBits xs i_u) A_fin := by
    unfold subMatBits
    dsimp only
    apply buildMat_encodes (reachCountBits xs i_u) (parseWFad_u xs) hk_eq _ A_fin
    · intro r_u c_u; simp [padFalse_length]
    · intro r c r_u c_u hr hc
      have hru : (kthReachVertBits xs i_u r_u).length = (verts[r.val]'r.isLt).val := by
        have h := hkth_len r_u (by rw [hr]; exact r.isLt)
        simp only [hr] at h; exact h
      have hcu : (kthReachVertBits xs i_u c_u).length = (verts[c.val]'c.isLt).val := by
        have h := hkth_len c_u (by rw [hc]; exact c.isLt)
        simp only [hc] at h; exact h
      have hru_lt : (kthReachVertBits xs i_u r_u).length < inp.n := by
        rw [hru]; exact (verts[r.val]'r.isLt).isLt
      have hcu_lt : (kthReachVertBits xs i_u c_u).length < inp.n := by
        rw [hcu]; exact (verts[c.val]'c.isLt).isLt
      have hentry := hentry_eq (kthReachVertBits xs i_u r_u) (kthReachVertBits xs i_u c_u) hru_lt hcu_lt
      rw [hentry]
      have hfin_r : (⟨(kthReachVertBits xs i_u r_u).length, hru_lt⟩ : Fin inp.n) = verts.get r := by
        ext; exact hru
      have hfin_c : (⟨(kthReachVertBits xs i_u c_u).length, hcu_lt⟩ : Fin inp.n) = verts.get c := by
        ext; exact hcu
      rw [hfin_r, hfin_c]
      have hlt_w : M (verts.get r) (verts.get c) < 2 ^ (parseWFad_u xs).length := by
        have h1 := hrow_M (verts.get r) (verts.get c)
        have h2 : b < (parseWFad_u xs).length := by
          rw [hwFad_len]
          have hn1 : 1 ≤ inp.n := by omega
          have := Nat.mul_le_mul_right (2 * L + b + 1) hn1
          omega
        exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)
      simp only [sVal]
      rw [padFalse_val_of_lt (by rw [binVal_natToBin]; exact hlt_w), binVal_natToBin]
      rfl
    · intro r1 r2 c1 c2 hr hc
      rw [kthReachVertBits_cong xs i_u r1 r2 hr, kthReachVertBits_cong xs i_u c1 c2 hc]
  unfold stateCharpolyBits stateValuePolyFaddeev
  dsimp only
  exact faddeevCharpolyBits_eq_encodeList (reachCountBits xs i_u) (parseWFad_u xs) (subMatBits xs i_u)
    A_fin hsubMat_enc hA_bound hW_bound (by rw [hwFad_len]; omega)

/-! ## 4. Complete Solver `entropyGameSolverBits` & Unconditional `Turing.FinTM2` Theorem -/

/-- Complete bit-level exact entropy-game solver in `BitPoly`:
given `xs = encodeBundledOracleInput inp`, outputs `encodeExactSolution (solveIntGameFast inp.game inp.oracleVec)`. -/
def entropyGameSolverBits (xs : List Bool) : List Bool :=
  let n_u := parseN_u xs
  let m_u := parseM_u xs
  let sListBits := encodeNatFromBin (unaryToBinLoop n_u) ++
    buildRow (fun i_u => encodeNatFromBin (unaryToBinLoop (argminNextTBits xs i_u))) n_u
  let tListBits := encodeNatFromBin (unaryToBinLoop m_u) ++
    buildRow (fun a_u => encodeNatFromBin (unaryToBinLoop (argmaxNextPBits xs a_u))) m_u
  let pListsBits := encodeNatFromBin (unaryToBinLoop n_u) ++
    buildRow (fun i_u => stateCharpolyBits xs i_u) n_u
  sListBits ++ tListBits ++ pListsBits

theorem entropyGameSolverBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => entropyGameSolverBits (v 0)) := by
  unfold entropyGameSolverBits; dsimp only
  have hxs1 := BitPoly.proj (m := 1) 0
  have hn1 := parseN_u_bitPoly hxs1
  have hm1 := parseM_u_bitPoly hxs1
  have hxs2 := BitPoly.proj (m := 2) 1
  have hi2 := BitPoly.proj (m := 2) 0
  have hsCell : BitPoly (fun s : Fin 2 → List Bool =>
      encodeNatFromBin (unaryToBinLoop (argminNextTBits (s 1) (s 0)))) :=
    BitPoly.encodeNatFromBin (BitPoly.unaryToBin (argminNextTBits_bitPoly hxs2 hi2))
  obtain ⟨Cs, Ds, hCs⟩ := BitPoly.length_poly hsCell
  have hsRow : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun i_u => encodeNatFromBin (unaryToBinLoop (argminNextTBits (v 0) i_u))) (parseN_u (v 0))) :=
    BitPoly.buildRow Cs Ds hn1 hsCell (fun u v => by
      have h := hCs (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  have htCell : BitPoly (fun s : Fin 2 → List Bool =>
      encodeNatFromBin (unaryToBinLoop (argmaxNextPBits (s 1) (s 0)))) :=
    BitPoly.encodeNatFromBin (BitPoly.unaryToBin (argmaxNextPBits_bitPoly hxs2 hi2))
  obtain ⟨Ct, Dt, hCt⟩ := BitPoly.length_poly htCell
  have htRow : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun a_u => encodeNatFromBin (unaryToBinLoop (argmaxNextPBits (v 0) a_u))) (parseM_u (v 0))) :=
    BitPoly.buildRow Ct Dt hm1 htCell (fun u v => by
      have h := hCt (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  have hpCell : BitPoly (fun s : Fin 2 → List Bool => stateCharpolyBits (s 1) (s 0)) :=
    stateCharpolyBits_bitPoly hxs2 hi2
  obtain ⟨Cp, Dp, hCp⟩ := BitPoly.length_poly hpCell
  have hpRow : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun i_u => stateCharpolyBits (v 0) i_u) (parseN_u (v 0))) :=
    BitPoly.buildRow Cp Dp hn1 hpCell (fun u v => by
      have h := hCp (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  exact BitPoly.append
    (BitPoly.append
      (BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin hn1)) hsRow)
      (BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin hm1)) htRow))
    (BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin hn1)) hpRow)

/-- Bit-for-bit correctness of `entropyGameSolverBits` on every valid `BundledOracleInput`. -/
theorem entropyGameSolverBits_correct (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec) :
    entropyGameSolverBits (encodeBundledOracleInput inp) =
      encodeExactSolution (solveIntGameFast inp.game inp.oracleVec) := by
  obtain ⟨hn, hm, _, _, _, _, _⟩ := parseBundled_streams inp
  have hs_eq : ∀ (i_u : List Bool) (hi : i_u.length < inp.n),
      encodeNatFromBin (unaryToBinLoop (argminNextTBits (encodeBundledOracleInput inp) i_u)) =
        encodeNat ((solveIntGameFast inp.game inp.oracleVec).despotPolicy.val ⟨i_u.length, hi⟩).val := by
    intro i_u hi
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val]
    exact congrArg encodeNat (argminNextTBits_length inp hval i_u hi)
  have ht_eq : ∀ (a_u : List Bool) (ha : a_u.length < inp.m),
      encodeNatFromBin (unaryToBinLoop (argmaxNextPBits (encodeBundledOracleInput inp) a_u)) =
        encodeNat ((solveIntGameFast inp.game inp.oracleVec).tribunePolicy.val ⟨a_u.length, ha⟩).val := by
    intro a_u ha
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val]
    exact congrArg encodeNat (argmaxNextPBits_length inp hval a_u ha)
  have hp_eq : ∀ (i_u : List Bool) (hi : i_u.length < inp.n),
      stateCharpolyBits (encodeBundledOracleInput inp) i_u =
        encodeList encodeInt ((solveIntGameFast inp.game inp.oracleVec).valuePolyCoeffs ⟨i_u.length, hi⟩) := by
    intro i_u hi
    exact stateCharpolyBits_eq inp hval i_u hi
  generalize hxs : encodeBundledOracleInput inp = xs at hn hm hs_eq ht_eq hp_eq ⊢
  unfold entropyGameSolverBits encodeExactSolution
  dsimp only
  have h1 : encodeNatFromBin (unaryToBinLoop (parseN_u xs)) ++
      buildRow (fun i_u => encodeNatFromBin (unaryToBinLoop (argminNextTBits xs i_u))) (parseN_u xs) =
      encodeList encodeNat ((List.finRange inp.n).map fun i => ((solveIntGameFast inp.game inp.oracleVec).despotPolicy.val i).val) := by
    unfold encodeList
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hn, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange _ (fun i => encodeNat ((solveIntGameFast inp.game inp.oracleVec).despotPolicy.val i).val) hs_eq (parseN_u xs) hn]
  have h2 : encodeNatFromBin (unaryToBinLoop (parseM_u xs)) ++
      buildRow (fun a_u => encodeNatFromBin (unaryToBinLoop (argmaxNextPBits xs a_u))) (parseM_u xs) =
      encodeList encodeNat ((List.finRange inp.m).map fun a => ((solveIntGameFast inp.game inp.oracleVec).tribunePolicy.val a).val) := by
    unfold encodeList
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hm, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange _ (fun a => encodeNat ((solveIntGameFast inp.game inp.oracleVec).tribunePolicy.val a).val) ht_eq (parseM_u xs) hm]
  have h3 : encodeNatFromBin (unaryToBinLoop (parseN_u xs)) ++
      buildRow (fun i_u => stateCharpolyBits xs i_u) (parseN_u xs) =
      encodeList (encodeList encodeInt) ((List.finRange inp.n).map fun i => (solveIntGameFast inp.game inp.oracleVec).valuePolyCoeffs i) := by
    unfold encodeList
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hn, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange _ (fun i => encodeList encodeInt ((solveIntGameFast inp.game inp.oracleVec).valuePolyCoeffs i)) hp_eq (parseN_u xs) hn]
    rfl
  rw [h1, h2, h3]

/-- **UNCONDITIONAL END-TO-END MACHINE-LEVEL THEOREM**:
There exists a concrete finite-alphabet Turing machine `M : FiniteAlphabetMachine` (`Turing.FinTM2`)
and fixed universal polynomial-time constants `C, D : ℕ` (independent of all games and dimensions)
such that for EVERY `inp : BundledOracleInput` with `ValidContractionAnswer inp.game inp.oracleVec`,
running `M` on `encodeBundledOracleInput inp` halts within `C * ((encodeBundledOracleInput inp).length + 1) ^ D`
`Turing.TM2OutputsInTime` steps and outputs `encodeExactSolution (solveIntGameFast inp.game inp.oracleVec)`,
where:
1. The decoded positional policies `(s*, t*)` are simultaneously optimal against ALL history-dependent
   opponents from every initial state `i`;
2. The decoded integer polynomials `p_i(x)` are monic of degree `≤ n` and have the exact growth-rate
   value `stateRadius M i` as their maximum real root for every initial state `i`. -/
theorem entropy_games_finTM2_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledOracleInput),
        ValidContractionAnswer inp.game inp.oracleVec →
        let x := encodeBundledOracleInput inp
        let sol := solveIntGameFast inp.game inp.oracleVec
        let Mmat := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game) (i : Fin inp.n),
            historyPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
         (∀ (σ : DespotHistoryStrategy inp.game) (i : Fin inp.n),
            stateRadius Mmat i ≤ historyPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_unconditional entropyGameSolverBits_bitPoly
  refine ⟨M, C, D, fun inp hval => ?_⟩
  dsimp only
  have hrun := hTM (encodeBundledOracleInput inp) (C * ((encodeBundledOracleInput inp).length + 1) ^ D) (le_refl _)
  have heq : entropyGameSolverBits (![encodeBundledOracleInput inp] 0) =
      encodeExactSolution (solveIntGameFast inp.game inp.oracleVec) :=
    entropyGameSolverBits_correct inp hval
  rw [heq] at hrun
  exact ⟨hrun, solveIntGameFast_correct inp.game inp.oracleVec hval⟩

end BitPolySolver
end TM2
end EntropyGames
