import EntropyGames.TM2.BitPolyInputParse

/-!
# Stage E4b: Action Scores & Greedy Strategy Recovery in `BitPoly`

This module implements the fixed-point action score evaluator and greedy strategy recovery
from `EntropyGames.TM2.BitPolyDyadicMath` inside `BitPoly`:
- `evalYBits`: quantized oracle coordinate `Y_j = quantizeY k P (x j)`
- `evalActionScoreBits`: unsigned fixed-point action score `evalActionScoreFP G Y k b p`
- `argmaxNextPBits`: Tribune's optimal action `(argmaxNatFin (G.nextP a) _ scoreFP).val`
- `argminNextTBits`: Despot's optimal action `(argminNatFin (G.nextT i) _ _).val`
- `roundMatrixEntryBits`: entry `M i j = G.weight (t (s i)) j` of the optimal round matrix

Every function is proved both to lie in `BitPoly` and to agree bit-for-bit with
`EntropyGames.TM2.BitPolyDyadic` on any valid `BundledOracleInput`.
-/

namespace EntropyGames
namespace TM2
namespace BitPolyGreedyBits

set_option autoImplicit false

open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyDyadicBits
open EntropyGames.TM2.BitPolyInputParse

/-- General bridge between `fixedLoop` (which feeds `cs` of lengths `0, 1, ..., c.length - 1`)
and `List.foldl` over `List.finRange n`, carrying a state invariant `inv`. -/
theorem fixedLoop_foldl_finRange_inv {α : Type*} {n : ℕ}
    (inv : List Bool → Prop) (dec : List Bool → α)
    (step : List Bool → List Bool → List Bool)
    (init : List Bool) (g : α → Fin n → α) (a0 : α)
    (hinit_inv : inv init)
    (hinit : dec init = a0)
    (hstep_inv : ∀ (cs acc : List Bool), cs.length < n → inv acc → inv (step cs acc))
    (hstep : ∀ (cs acc : List Bool) (h : cs.length < n),
      inv acc → dec (step cs acc) = g (dec acc) ⟨cs.length, h⟩)
    (c : List Bool) (hc : c.length = n) :
    inv (fixedLoop step init c) ∧
    dec (fixedLoop step init c) = (List.finRange n).foldl g a0 := by
  have hgen : ∀ (d : List Bool) (hd : d.length ≤ n),
      inv (fixedLoop step init d) ∧
      dec (fixedLoop step init d) = ((List.finRange n).take d.length).foldl g a0 := by
    intro d
    induction d with
    | nil => intro _; exact ⟨hinit_inv, by simp [fixedLoop, hinit]⟩
    | cons _ ds ih =>
      intro hd
      simp only [List.length_cons] at hd ⊢
      have hlt : ds.length < n := by omega
      obtain ⟨hinv_prev, hdec_prev⟩ := ih (by omega)
      have htake : (List.finRange n).take (ds.length + 1) =
          (List.finRange n).take ds.length ++ [⟨ds.length, hlt⟩] := by
        have hlen : ds.length < (List.finRange n).length := by simp [hlt]
        rw [List.take_succ_eq_append_getElem hlen]
        simp [List.getElem_finRange]
      refine ⟨?_, ?_⟩
      · simp only [fixedLoop]; exact hstep_inv ds _ hlt hinv_prev
      · rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp only [fixedLoop]
        rw [hstep ds _ hlt hinv_prev, hdec_prev]
  have h := hgen c (le_of_eq hc)
  rw [hc, show (List.finRange n).take n = List.finRange n by
    rw [List.take_of_length_le]; simp] at h
  exact h

/-! ## 1. Quantized Oracle Coordinate `Y_j` -/

/-- Compute `quantizeY k P (inp.oracleVec j)` as a `w_u.length`-bit unsigned binary word. -/
def evalYBits (xs j_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let k_u := parseK_u xs
  let p_u := parseP_u xs
  let oStream := parseOracleStream xs
  let num := nthRatNumInList oStream j_u
  let den := nthRatDenInList oStream j_u
  quantizeYBits w k_u p_u num den

theorem evalYBits_length (xs j_u : List Bool) :
    (evalYBits xs j_u).length = (parseW_u xs).length :=
  quantizeYBits_length _ _ _ _ _

theorem evalYBits_bitPoly {m : ℕ} {xs j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hj : BitPoly j_u) :
    BitPoly (fun v => evalYBits (xs v) (j_u v)) := by
  unfold evalYBits; dsimp only
  exact quantizeYBits_bitPoly (parseW_u_bitPoly hxs) (parseK_u_bitPoly hxs)
    (parseP_u_bitPoly hxs)
    (nthRatNumInList_bitPoly (parseOracleStream_bitPoly hxs) hj)
    (nthRatDenInList_bitPoly (parseOracleStream_bitPoly hxs) hj)

private lemma nat_le_two_pow_self (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; have := Nat.one_le_pow a 2 (by norm_num); omega

private lemma rat_num_toNat_eq_natAbs {q : ℚ} (hq : 0 ≤ (q : ℝ)) :
    q.num.toNat = q.num.natAbs := by
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast hq
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  omega

private lemma quantizeY_le_bound (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec) (j : Fin inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let P := fpPrec k b
    quantizeY k P (inp.oracleVec j) < 2 ^ (P + k + b + 4) := by
  dsimp only
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set P := fpPrec k b
  have hbox := hval.1 j
  have hq_le : (inp.oracleVec j : ℚ) ≤ (b + 1 : ℕ) := by exact_mod_cast hbox.2
  have hnum_le : (inp.oracleVec j).num.toNat ≤ (b + 1) * (inp.oracleVec j).den := by
    have hq0 : (0 : ℚ) ≤ inp.oracleVec j := by exact_mod_cast hbox.1
    have hnum0 : 0 ≤ (inp.oracleVec j).num := Rat.num_nonneg.mpr hq0
    have hden_pos : (0 : ℚ) < ((inp.oracleVec j).den : ℚ) := by exact_mod_cast (inp.oracleVec j).pos
    have hmul : (inp.oracleVec j).num ≤ ((b + 1 : ℕ) : ℤ) * ((inp.oracleVec j).den : ℤ) := by
      have hq_div : ((inp.oracleVec j).num : ℚ) / ((inp.oracleVec j).den : ℚ) ≤ (b + 1 : ℕ) := by
        rw [Rat.num_div_den]; exact hq_le
      have h1 := (div_le_iff₀ hden_pos).mp hq_div
      exact_mod_cast h1
    omega
  have hY_le : quantizeY k P (inp.oracleVec j) ≤ (2 ^ k - 1) * (b + 1) * 2 ^ P := by
    unfold quantizeY
    apply Nat.div_le_of_le_mul
    calc (2 ^ k - 1) * (inp.oracleVec j).num.toNat * 2 ^ P
        ≤ (2 ^ k - 1) * ((b + 1) * (inp.oracleVec j).den) * 2 ^ P := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; exact hnum_le
      _ = (inp.oracleVec j).den * ((2 ^ k - 1) * (b + 1) * 2 ^ P) := by ring
  have hb1_le : b + 1 ≤ 2 ^ (b + 1) := nat_le_two_pow_self (b + 1)
  have h1 : (2 ^ k - 1) * (b + 1) * 2 ^ P ≤ 2 ^ k * 2 ^ (b + 1) * 2 ^ P := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul (Nat.sub_le _ _) hb1_le
  have h2 : 2 ^ k * 2 ^ (b + 1) * 2 ^ P = 2 ^ (P + k + b + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3 : 2 ^ (P + k + b + 1) < 2 ^ (P + k + b + 4) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

private lemma parseW_u_len_eq (inp : BundledOracleInput) :
    let xs := encodeBundledOracleInput inp
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let P := fpPrec k b
    (parseW_u xs).length = xs.length + 2 * P + 2 * k + 2 * b + 64 := by
  dsimp only
  obtain ⟨_, hb, hk, _, _, _, _, hP⟩ := parseBundled_params inp
  unfold parseW_u
  simp only [List.length_append, List.length_replicate]
  rw [hP, hk, hb]; omega

private lemma quantizeY_lt_two_pow_W (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec) (j : Fin inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let P := fpPrec k b
    quantizeY k P (inp.oracleVec j) < 2 ^ (parseW_u (encodeBundledOracleInput inp)).length := by
  dsimp only
  have hW := parseW_u_len_eq inp
  dsimp only at hW
  exact lt_of_lt_of_le (quantizeY_le_bound inp hval j)
    (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem evalYBits_val (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (j_u : List Bool) (hj : j_u.length < inp.n) :
    binVal (evalYBits (encodeBundledOracleInput inp) j_u) =
      quantizeY (canonicalDyadicK inp.game) (fpPrec (canonicalDyadicK inp.game) (canonicalBitWidth inp.game))
        (inp.oracleVec ⟨j_u.length, hj⟩) := by
  set xs := encodeBundledOracleInput inp
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set P := fpPrec k b
  obtain ⟨_, _, _, _, _, _, hO⟩ := parseBundled_streams inp
  obtain ⟨_, hb, hk, _, _, _, _, hP⟩ := parseBundled_params inp
  unfold evalYBits
  dsimp only
  have hlen_o : j_u.length < ((List.finRange inp.n).map inp.oracleVec).length := by simp [hj]
  have hget_o : ((List.finRange inp.n).map inp.oracleVec)[j_u.length]'hlen_o = inp.oracleVec ⟨j_u.length, hj⟩ := by
    simp [List.getElem_finRange]
  have hnum : nthRatNumInList (parseOracleStream xs) j_u = natToBin (inp.oracleVec ⟨j_u.length, hj⟩).num.natAbs := by
    rw [hO]
    have h := nthRatNumInList_encodeList ((List.finRange inp.n).map inp.oracleVec) [] j_u hlen_o
    rw [List.append_nil, hget_o] at h; exact h
  have hden : nthRatDenInList (parseOracleStream xs) j_u = natToBin (inp.oracleVec ⟨j_u.length, hj⟩).den := by
    rw [hO]
    have h := nthRatDenInList_encodeList ((List.finRange inp.n).map inp.oracleVec) [] j_u hlen_o
    rw [List.append_nil, hget_o] at h; exact h
  have hnum_len : (nthRatNumInList (parseOracleStream xs) j_u).length ≤ (parseW_u xs).length := by
    have h1 : (nthRatNumInList (parseOracleStream xs) j_u).length ≤ (parseOracleStream xs).length := by
      unfold nthRatNumInList
      exact le_trans (decodePrefixNatVal_length_le _)
        (le_trans (by rw [List.length_tail]; exact Nat.sub_le _ _)
          (le_trans (skipRats_length_le _ _) (decodePrefixNatRest_length_le _)))
    have h2 : (parseOracleStream xs).length ≤ xs.length := by
      rw [hO]; simp only [xs, encodeBundledOracleInput, List.length_append]; exact Nat.le_add_left _ _
    have h3 : xs.length ≤ (parseW_u xs).length := by
      unfold parseW_u; simp only [List.length_append]; omega
    omega
  have hden_len : (nthRatDenInList (parseOracleStream xs) j_u).length ≤ (parseW_u xs ++ parseW_u xs ++ parseW_u xs).length := by
    have h1 : (nthRatDenInList (parseOracleStream xs) j_u).length ≤ (parseOracleStream xs).length := by
      unfold nthRatDenInList
      exact le_trans (decodePrefixNatVal_length_le _)
        (le_trans (decodePrefixNatRest_length_le _)
          (le_trans (by rw [List.length_tail]; exact Nat.sub_le _ _)
            (le_trans (skipRats_length_le _ _) (decodePrefixNatRest_length_le _))))
    have h2 : (parseOracleStream xs).length ≤ xs.length := by
      rw [hO]; simp only [xs, encodeBundledOracleInput, List.length_append]; exact Nat.le_add_left _ _
    have h3 : xs.length ≤ (parseW_u xs).length := by
      unfold parseW_u; simp only [List.length_append]; omega
    simp only [List.length_append]; omega
  have hw_k : (parseK_u xs).length + 1 ≤ (parseW_u xs).length := by
    unfold parseW_u; simp only [List.length_append, List.length_replicate]; omega
  have hw_p : (parseP_u xs).length ≤ (parseW_u xs).length := by
    unfold parseW_u; simp only [List.length_append]; omega
  have hq_nat := rat_num_toNat_eq_natAbs (hval.1 ⟨j_u.length, hj⟩).1
  have hout := quantizeY_lt_two_pow_W inp hval ⟨j_u.length, hj⟩
  rw [quantizeYBits_val (parseW_u xs) (parseK_u xs) (parseP_u xs) _ _ hnum_len hden_len
    (by rw [hden, binVal_natToBin]; exact (inp.oracleVec ⟨j_u.length, hj⟩).pos) hw_k hw_p
    (by rw [hnum, hden, binVal_natToBin, binVal_natToBin, hk, hP, ← hq_nat]; exact hout)]
  rw [hnum, hden, binVal_natToBin, binVal_natToBin, hk, hP, ← hq_nat]; rfl

/-! ## 2. Action Score Evaluation `evalActionScoreFP` in `BitPoly` -/

/-- Check if a binary word `x` is strictly positive (`0 < binVal x`) at width `w`. -/
def isPosBits (w x : List Bool) : List Bool :=
  ltBits w [] x

theorem isPosBits_eq {w x : List Bool} (hx : x.length ≤ w.length) :
    isPosBits w x = if 0 < binVal x then [true] else [] := by
  unfold isPosBits
  rw [ltBits_eq, List.take_nil, binVal_nil, List.take_of_length_le hx]

/-- Compute `aFP = max_{j : w(p, j) > 0} Y_j` in `BitPoly`. -/
def evalAFPBits (xs p_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let n_u := parseN_u xs
  let wStream := parseWeightStream xs
  fixedLoop (fun j_u acc =>
    let wij := nthEntryInMatrix wStream p_u j_u
    let yj := evalYBits xs j_u
    bitIf (isPosBits w wij) (maxBits w acc yj) acc) (replicateFalse w) n_u

theorem evalAFPBits_length (xs p_u : List Bool) :
    (evalAFPBits xs p_u).length = (parseW_u xs).length := by
  unfold evalAFPBits; dsimp only
  generalize parseN_u xs = c
  induction c with
  | nil => simp [fixedLoop, replicateFalse]
  | cons _ cs ih =>
    simp only [fixedLoop, isPosBits]
    rw [ltBits_eq]
    split_ifs
    · rw [bitIf_true, maxBits_length]
    · rw [bitIf_false]; exact ih

theorem evalAFPBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => evalAFPBits (v 0) (v 1)) := by
  unfold evalAFPBits; dsimp only
  have hxs := BitPoly.proj (m := 4) 2
  have hp := BitPoly.proj (m := 4) 3
  have hj := BitPoly.proj (m := 4) 0
  have hacc := BitPoly.proj (m := 4) 1
  have hw := parseW_u_bitPoly hxs
  have hwij := nthEntryInMatrix_bitPoly (parseWeightStream_bitPoly hxs) hp hj
  have hyj := evalYBits_bitPoly hxs hj
  have hstep : BitPoly (fun s : Fin 4 → List Bool =>
      bitIf (isPosBits (parseW_u (s 2)) (nthEntryInMatrix (parseWeightStream (s 2)) (s 3) (s 0)))
        (maxBits (parseW_u (s 2)) (s 1) (evalYBits (s 2) (s 0))) (s 1)) :=
    BitPoly.bitIf (BitPoly.ltBits hw (BitPoly.const []) hwij) (maxBits_bitPoly hw hacc hyj) hacc
  obtain ⟨Cw, Dw, hCw⟩ := BitPoly.length_poly (parseW_u_bitPoly (BitPoly.proj (m := 2) 0))
  exact BitPoly.fixedLoop Cw Dw (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.replicateFalse (parseW_u_bitPoly (BitPoly.proj 0))) hstep (fun c v => by
      change (fixedLoop (fun j_u acc =>
        bitIf (isPosBits (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
          (maxBits (parseW_u (v 0)) acc (evalYBits (v 0) j_u)) acc)
        (replicateFalse (parseW_u (v 0))) c).length ≤ _
      have hlen : ∀ d, (fixedLoop (fun j_u acc =>
        bitIf (isPosBits (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
          (maxBits (parseW_u (v 0)) acc (evalYBits (v 0) j_u)) acc)
        (replicateFalse (parseW_u (v 0))) d).length = (parseW_u (v 0)).length := by
        intro d; induction d with
        | nil => simp [fixedLoop, replicateFalse]
        | cons _ ds ih =>
          simp only [fixedLoop, isPosBits]; rw [ltBits_eq]
          split_ifs
          · rw [bitIf_true, maxBits_length]
          · rw [bitIf_false]; exact ih
      rw [hlen c]
      exact le_trans (hCw v) (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw)))

theorem evalAFPBits_bitPoly {m : ℕ} {xs p_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) :
    BitPoly (fun v => evalAFPBits (xs v) (p_u v)) :=
  BitPoly.comp2 evalAFPBits_bitPoly2 hxs hp

/-- Compute `sApprox` in `BitPoly`. -/
def evalSApproxBits (xs p_u aFP : List Bool) : List Bool :=
  let w := parseW_u xs
  let n_u := parseN_u xs
  let p_prec := parseP_u xs
  let h_u := parseH_u xs
  let mShift_u := parseMShift_u xs
  let nExp_u := parseNExp_u xs
  let wStream := parseWeightStream xs
  let hCut := padFalse w (replicateFalse p_prec ++ unaryToBinLoop h_u)
  fixedLoop (fun j_u acc =>
    let wij := nthEntryInMatrix wStream p_u j_u
    let yj := evalYBits xs j_u
    let U := subBits w aFP yj
    let cond := bitIf (isPosBits w wij) (leBits w U hCut) []
    let term := padFalse w (mulBits w (padFalse w wij) (expNegFPBits w p_prec U mShift_u nExp_u))
    bitIf cond (padFalse w (addBits w acc term)) acc) (replicateFalse w) n_u

theorem evalSApproxBits_length (xs p_u aFP : List Bool) :
    (evalSApproxBits xs p_u aFP).length = (parseW_u xs).length := by
  unfold evalSApproxBits; dsimp only
  generalize parseN_u xs = c
  induction c with
  | nil => simp [fixedLoop, replicateFalse]
  | cons _ cs ih =>
    simp only [fixedLoop, isPosBits]
    rw [ltBits_eq]
    split_ifs
    · rw [bitIf_true, leBits_eq]
      split_ifs
      · rw [bitIf_true, padFalse_length]
      · rw [bitIf_false]; exact ih
    · rw [bitIf_false, bitIf_false]; exact ih

theorem evalSApproxBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => evalSApproxBits (v 0) (v 1) (v 2)) := by
  unfold evalSApproxBits; dsimp only
  have hxs := BitPoly.proj (m := 5) 2
  have hp := BitPoly.proj (m := 5) 3
  have haFP := BitPoly.proj (m := 5) 4
  have hj := BitPoly.proj (m := 5) 0
  have hacc := BitPoly.proj (m := 5) 1
  have hw := parseW_u_bitPoly hxs
  have hP := parseP_u_bitPoly hxs
  have hH := parseH_u_bitPoly hxs
  have hM := parseMShift_u_bitPoly hxs
  have hNE := parseNExp_u_bitPoly hxs
  have hwij := nthEntryInMatrix_bitPoly (parseWeightStream_bitPoly hxs) hp hj
  have hyj := evalYBits_bitPoly hxs hj
  have hU := BitPoly.subBits hw haFP hyj
  have hhCut := BitPoly.padFalse hw (BitPoly.append (BitPoly.replicateFalse hP) (BitPoly.unaryToBin hH))
  have hcond := BitPoly.bitIf (BitPoly.ltBits hw (BitPoly.const []) hwij) (BitPoly.leBits hw hU hhCut) (BitPoly.const [])
  have hterm := BitPoly.padFalse hw (BitPoly.mulBits hw (BitPoly.padFalse hw hwij)
    (expNegFPBits_bitPoly hw hP hU hM hNE))
  have hstep := BitPoly.bitIf hcond (BitPoly.padFalse hw (BitPoly.addBits hw hacc hterm)) hacc
  obtain ⟨Cw, Dw, hCw⟩ := BitPoly.length_poly (parseW_u_bitPoly (BitPoly.proj (m := 3) 0))
  exact BitPoly.fixedLoop Cw Dw (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.replicateFalse (parseW_u_bitPoly (BitPoly.proj 0))) hstep (fun c v => by
      change (fixedLoop (fun j_u acc =>
        bitIf (bitIf (isPosBits (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
          (leBits (parseW_u (v 0)) (subBits (parseW_u (v 0)) (v 2) (evalYBits (v 0) j_u))
            (padFalse (parseW_u (v 0)) (replicateFalse (parseP_u (v 0)) ++ unaryToBinLoop (parseH_u (v 0))))) [])
          (padFalse (parseW_u (v 0)) (addBits (parseW_u (v 0)) acc
            (padFalse (parseW_u (v 0)) (mulBits (parseW_u (v 0))
              (padFalse (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
              (expNegFPBits (parseW_u (v 0)) (parseP_u (v 0))
                (subBits (parseW_u (v 0)) (v 2) (evalYBits (v 0) j_u))
                (parseMShift_u (v 0)) (parseNExp_u (v 0))))))) acc)
        (replicateFalse (parseW_u (v 0))) c).length ≤ _
      have hlen : ∀ d, (fixedLoop (fun j_u acc =>
        bitIf (bitIf (isPosBits (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
          (leBits (parseW_u (v 0)) (subBits (parseW_u (v 0)) (v 2) (evalYBits (v 0) j_u))
            (padFalse (parseW_u (v 0)) (replicateFalse (parseP_u (v 0)) ++ unaryToBinLoop (parseH_u (v 0))))) [])
          (padFalse (parseW_u (v 0)) (addBits (parseW_u (v 0)) acc
            (padFalse (parseW_u (v 0)) (mulBits (parseW_u (v 0))
              (padFalse (parseW_u (v 0)) (nthEntryInMatrix (parseWeightStream (v 0)) (v 1) j_u))
              (expNegFPBits (parseW_u (v 0)) (parseP_u (v 0))
                (subBits (parseW_u (v 0)) (v 2) (evalYBits (v 0) j_u))
                (parseMShift_u (v 0)) (parseNExp_u (v 0))))))) acc)
        (replicateFalse (parseW_u (v 0))) d).length = (parseW_u (v 0)).length := by
        intro d; induction d with
        | nil => simp [fixedLoop, replicateFalse]
        | cons _ ds ih =>
          simp only [fixedLoop, isPosBits]; rw [ltBits_eq]
          split_ifs
          · rw [bitIf_true, leBits_eq]
            split_ifs
            · rw [bitIf_true, padFalse_length]
            · rw [bitIf_false]; exact ih
          · rw [bitIf_false, bitIf_false]; exact ih
      rw [hlen c]
      exact le_trans (hCw v) (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw)))

theorem evalSApproxBits_bitPoly {m : ℕ} {xs p_u aFP : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) (ha : BitPoly aFP) :
    BitPoly (fun v => evalSApproxBits (xs v) (p_u v) (aFP v)) :=
  BitPoly.comp3 evalSApproxBits_bitPoly3 hxs hp ha

/-- Full `evalActionScoreFP` in `BitPoly`. -/
def evalActionScoreBits (xs p_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let p_prec := parseP_u xs
  let b_u := parseB_u xs
  let mLog_u := parseMLog_u xs
  let aFP := evalAFPBits xs p_u
  let sApprox := evalSApproxBits xs p_u aFP
  let sClip := maxBits w (padFalse w (pow2Bits p_prec))
    (minBits w (padFalse w (pow2Bits (p_prec ++ b_u))) sApprox)
  padFalse w (addBits w aFP (logFPBits w p_prec sClip b_u mLog_u))

theorem evalActionScoreBits_length (xs p_u : List Bool) :
    (evalActionScoreBits xs p_u).length = (parseW_u xs).length :=
  padFalse_length _ _

theorem evalActionScoreBits_bitPoly {m : ℕ} {xs p_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) :
    BitPoly (fun v => evalActionScoreBits (xs v) (p_u v)) := by
  unfold evalActionScoreBits; dsimp only
  have hw := parseW_u_bitPoly hxs
  have hP := parseP_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  have hML := parseMLog_u_bitPoly hxs
  have haFP := evalAFPBits_bitPoly hxs hp
  have hsApprox := evalSApproxBits_bitPoly hxs hp haFP
  have hsClip := maxBits_bitPoly hw (BitPoly.padFalse hw (pow2Bits_bitPoly hP))
    (minBits_bitPoly hw (BitPoly.padFalse hw (pow2Bits_bitPoly (BitPoly.append hP hb))) hsApprox)
  exact BitPoly.padFalse hw (BitPoly.addBits hw haFP (logFPBits_bitPoly hw hP hsClip hb hML))

/-! ### Exact Value Equality for `evalActionScoreBits` -/

private lemma weight_entry_bits (inp : BundledOracleInput) (p_u j_u : List Bool)
    (hp : p_u.length < inp.r) (hj : j_u.length < inp.n) :
    nthEntryInMatrix (parseWeightStream (encodeBundledOracleInput inp)) p_u j_u =
      natToBin (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩) := by
  obtain ⟨_, _, _, _, _, hW, _⟩ := parseBundled_streams inp
  rw [hW]
  have hp' : p_u.length < ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j).length := by
    simp [hp]
  have hj' : j_u.length < (((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)[p_u.length]'hp').length := by
    simp [hj]
  rw [nthEntryInMatrix_encodeList _ _ p_u j_u hp' hj']
  simp [List.getElem_finRange]

private lemma weight_entry_len_le_W (inp : BundledOracleInput) (p_u j_u : List Bool) :
    (nthEntryInMatrix (parseWeightStream (encodeBundledOracleInput inp)) p_u j_u).length ≤
      (parseW_u (encodeBundledOracleInput inp)).length := by
  set xs := encodeBundledOracleInput inp
  have h1 : (nthEntryInMatrix (parseWeightStream xs) p_u j_u).length ≤ (parseWeightStream xs).length := by
    unfold nthEntryInMatrix nthNatInList nthNatListStream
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
  omega

private lemma sqLoopFP_le_two_pow (y P m : ℕ) (hy : y ≤ 2 ^ P) :
    sqLoopFP y P m ≤ 2 ^ P := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    simp only [sqLoopFP]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih ih)

private lemma expNegFP_le_two_pow (U m N P : ℕ) :
    expNegFP U m N P ≤ 2 ^ P := by
  unfold expNegFP
  exact sqLoopFP_le_two_pow _ P m (Nat.min_le_left _ _)

private lemma logSmallFP_le_bound (T M P : ℕ) (_hT1 : 2 ^ P ≤ T) :
    logSmallFP T M P ≤ 2 * M * 2 ^ P := by
  unfold logSmallFP
  dsimp only
  set v := ((T - 2 ^ P) * 2 ^ P) / (T + 2 ^ P)
  set v2 := (v * v) / 2 ^ P
  have hv_le : v ≤ 2 ^ P := by
    apply Nat.div_le_of_le_mul
    have h1 : T - 2 ^ P ≤ T + 2 ^ P := le_trans (Nat.sub_le T (2 ^ P)) (Nat.le_add_right T (2 ^ P))
    exact Nat.mul_le_mul_right _ h1
  have hv2_le : v2 ≤ 2 ^ P :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul hv_le hv_le)
  have hloop : ∀ j, (logSmallFPLoop v v2 P j).1 ≤ 2 * j * 2 ^ P ∧ (logSmallFPLoop v v2 P j).2 ≤ 2 ^ P := by
    intro j
    induction j with
    | zero => exact ⟨Nat.zero_le _, hv_le⟩
    | succ j ih =>
      obtain ⟨hacc, hpow⟩ := ih
      simp only [logSmallFPLoop]
      refine ⟨?_, Nat.div_le_of_le_mul (Nat.mul_le_mul hpow hv2_le)⟩
      have hterm : 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1) ≤ 2 * 2 ^ P :=
        le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left 2 hpow)
      calc (logSmallFPLoop v v2 P j).1 + 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1)
          ≤ 2 * j * 2 ^ P + 2 * 2 ^ P := Nat.add_le_add hacc hterm
        _ = 2 * (j + 1) * 2 ^ P := by ring
  exact (hloop M).1

private lemma logReduceLoop_bounds (S P b : ℕ) (hS1 : 2 ^ P ≤ S) (_hSb : S ≤ 2 ^ (P + b)) :
    2 ^ P ≤ (logReduceLoop S P b).1 ∧ (logReduceLoop S P b).2 ≤ b := by
  have hinv : ∀ s, s ≤ b → 2 ^ P ≤ (logReduceLoop S P s).1 ∧ (logReduceLoop S P s).2 ≤ s := by
    intro s
    induction s with
    | zero => intro _; exact ⟨hS1, le_refl 0⟩
    | succ s ih =>
      intro hs
      obtain ⟨hT1, he⟩ := ih (by omega)
      simp only [logReduceLoop]
      split_ifs with hge
      · refine ⟨?_, by omega⟩
        have h2 : 2 ^ (P + 1) = 2 * 2 ^ P := by rw [pow_succ]; ring
        omega
      · exact ⟨hT1, by omega⟩
  exact hinv b (le_refl b)

private lemma logFP_le_bound (S b M P : ℕ) (hS1 : 2 ^ P ≤ S) (hSb : S ≤ 2 ^ (P + b)) :
    logFP S b M P ≤ 2 * (b + 1) * M * 2 ^ P := by
  unfold logFP
  obtain ⟨hT1, he_le⟩ := logReduceLoop_bounds S P b hS1 hSb
  have hlog2 := logSmallFP_le_bound (2 ^ (P + 1)) M P
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogT := logSmallFP_le_bound (logReduceLoop S P b).1 M P hT1
  calc (logReduceLoop S P b).2 * logSmallFP (2 ^ (P + 1)) M P +
        logSmallFP (logReduceLoop S P b).1 M P
      ≤ b * (2 * M * 2 ^ P) + 2 * M * 2 ^ P :=
        Nat.add_le_add (Nat.mul_le_mul he_le hlog2) hlogT
    _ = 2 * (b + 1) * M * 2 ^ P := by ring

private lemma binVal_append_replicateFalse (p_u a : List Bool) :
    binVal (replicateFalse p_u ++ a) = binVal a * 2 ^ p_u.length := by
  rw [binVal_append, replicateFalse, binVal_replicate_false, List.length_replicate, zero_add, mul_comm]

theorem evalActionScoreBits_val (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (p_u : List Bool) (hp : p_u.length < inp.r) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k b) (inp.oracleVec j)
    binVal (evalActionScoreBits (encodeBundledOracleInput inp) p_u) =
      evalActionScoreFP inp.game Y k b ⟨p_u.length, hp⟩ := by
  dsimp only
  set xs := encodeBundledOracleInput inp
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set P := fpPrec k b
  set H := fpH k b
  set mShift := fpShift k b
  set Nexp := fpExpPairs k b
  set Mlog := fpLogTerms k b
  set p : Fin inp.r := ⟨p_u.length, hp⟩
  set Y : Fin inp.n → ℕ := fun j => quantizeY k P (inp.oracleVec j)
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseBundled_streams inp
  obtain ⟨hL, hb, hk, hH, hM, hNE, hML, hP⟩ := parseBundled_params inp
  have hW_len : (parseW_u xs).length = xs.length + 2 * P + 2 * k + 2 * b + 64 :=
    parseW_u_len_eq inp
  -- 1. `evalAFPBits` equals `aFP`
  set aFP := (List.finRange inp.n).foldl (fun acc j => if 0 < inp.game.weight p j then max acc (Y j) else acc) 0
  have haFP_eq : binVal (evalAFPBits xs p_u) = aFP := by
    unfold evalAFPBits; dsimp only
    refine (fixedLoop_foldl_finRange_inv (fun s => s.length = (parseW_u xs).length) binVal _ _ _ 0
      (by simp [replicateFalse])
      (by simp [replicateFalse, binVal_replicate_false])
      (fun j_u acc _ hlen => by
        simp only [isPosBits]; rw [ltBits_eq]
        split_ifs
        · rw [bitIf_true, maxBits_length]
        · rw [bitIf_false]; exact hlen)
      (fun j_u acc hj hlen => by
        have hwij := weight_entry_bits inp p_u j_u hp hj
        have hwij_len := weight_entry_len_le_W inp p_u j_u
        have hyj := evalYBits_val inp hval j_u hj
        have hyj_len := evalYBits_length xs j_u
        rw [isPosBits_eq hwij_len, hwij, binVal_natToBin]
        change binVal (bitIf (if 0 < inp.game.weight p ⟨j_u.length, hj⟩ then [true] else []) _ _) = _
        by_cases hpos : 0 < inp.game.weight p ⟨j_u.length, hj⟩
        · simp only [hpos, ↓reduceIte, bitIf_true]
          rw [maxBits_val (le_of_eq hlen) (le_of_eq hyj_len), hyj]
        · simp only [hpos, ↓reduceIte, bitIf_false])
      (parseN_u xs) hn).2
  -- Bound on `aFP`
  have haFP_lt : aFP < 2 ^ (P + k + b + 4) := by
    have hfold : ∀ (l : List (Fin inp.n)) (init : ℕ), init < 2 ^ (P + k + b + 4) →
        l.foldl (fun acc j => if 0 < inp.game.weight p j then max acc (Y j) else acc) init < 2 ^ (P + k + b + 4) := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons j js ih =>
        intro init h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · exact max_lt h (quantizeY_le_bound inp hval j)
        · exact h
    exact hfold (List.finRange inp.n) 0 (by positivity)
  -- Useful parameter bounds for `expNegFPBits_val` and `logFPBits_val`
  have hH_lt : H * 2 ^ P < 2 ^ (parseW_u xs).length := by
    have h1 : H ≤ 2 ^ H := nat_le_two_pow_self H
    have h2 : H * 2 ^ P ≤ 2 ^ (H + P) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    have h3 : H + P < (parseW_u xs).length := by
      change (k + b + 6) + P < _; omega
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)
  have h2m_ge : 2 * H ≤ 2 ^ mShift := by
    change 2 * H ≤ 2 ^ (Nat.log 2 (2 * H) + 1)
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * H))
  have hw_p : (parseP_u xs).length + 2 ≤ (parseW_u xs).length := by
    change (parseP_u (encodeBundledOracleInput inp)).length + 2 ≤ _; rw [hP]; change P + 2 ≤ _; omega
  have hw_acc_exp : (parseNExp_u xs).length * 2 ^ (parseP_u xs).length < 2 ^ (parseW_u xs).length := by
    change (parseNExp_u (encodeBundledOracleInput inp)).length *
      2 ^ (parseP_u (encodeBundledOracleInput inp)).length < _
    rw [hNE, hP]
    have h1 : Nexp ≤ 2 ^ Nexp := nat_le_two_pow_self Nexp
    have h2 : Nexp * 2 ^ P ≤ 2 ^ (Nexp + P) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    have h3 : Nexp + P < (parseW_u xs).length := by change (k + b + 16) + P < _; omega
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)
  have hw_idx_exp : 2 * (parseNExp_u xs).length + 2 < 2 ^ (parseW_u xs).length := by
    change 2 * (parseNExp_u (encodeBundledOracleInput inp)).length + 2 < _
    rw [hNE]
    have h1 : 2 * Nexp + 2 ≤ 2 ^ (2 * Nexp + 2) := nat_le_two_pow_self (2 * Nexp + 2)
    have h2 : 2 * Nexp + 2 < (parseW_u xs).length := by change 2 * (k + b + 16) + 2 < _; omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)
  have hrow_sum : ∑ j : Fin inp.n, inp.game.weight p j ≤ 2 ^ b :=
    rowSum_le_two_pow_explicitSize inp.game p
  -- 2. `evalSApproxBits` equals `sApprox`
  set sApprox := (List.finRange inp.n).foldl (fun acc j =>
    let w := inp.game.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
    else acc) 0
  have hsApprox_eq : binVal (evalSApproxBits xs p_u (evalAFPBits xs p_u)) = sApprox := by
    unfold evalSApproxBits; dsimp only
    set hCut := padFalse (parseW_u xs) (replicateFalse (parseP_u xs) ++ unaryToBinLoop (parseH_u xs))
    have hhCut_val : binVal hCut = H * 2 ^ P := by
      have hraw : binVal (replicateFalse (parseP_u xs) ++ unaryToBinLoop (parseH_u xs)) = H * 2 ^ P := by
        rw [binVal_append_replicateFalse, BitPolyFaddeev.unaryToBinLoop_val, hH, hP]
      rw [padFalse_val_of_lt (by rw [hraw]; exact hH_lt), hraw]
    have hs_inv : ∀ (d : List Bool) (hd : d.length ≤ inp.n),
        let st := fixedLoop (fun j_u acc =>
          let wij := nthEntryInMatrix (parseWeightStream xs) p_u j_u
          let yj := evalYBits xs j_u
          let U := subBits (parseW_u xs) (evalAFPBits xs p_u) yj
          let cond := bitIf (isPosBits (parseW_u xs) wij) (leBits (parseW_u xs) U hCut) []
          let term := padFalse (parseW_u xs) (mulBits (parseW_u xs) (padFalse (parseW_u xs) wij)
            (expNegFPBits (parseW_u xs) (parseP_u xs) U (parseMShift_u xs) (parseNExp_u xs)))
          bitIf cond (padFalse (parseW_u xs) (addBits (parseW_u xs) acc term)) acc)
          (replicateFalse (parseW_u xs)) d
        st.length = (parseW_u xs).length ∧
        binVal st = ((List.finRange inp.n).take d.length).foldl (fun acc j =>
          let w := inp.game.weight p j
          if 0 < w then
            let U := aFP - Y j
            if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
          else acc) 0 ∧
        binVal st ≤ (((List.finRange inp.n).take d.length).map (fun j => inp.game.weight p j)).sum * 2 ^ P := by
      intro d
      induction d with
      | nil =>
        intro _
        simp [fixedLoop, replicateFalse, binVal_replicate_false]
      | cons b0 ds ih =>
        intro hd
        simp only [List.length_cons] at hd ⊢
        have hlt : ds.length < inp.n := by omega
        obtain ⟨hlen_prev, hval_prev, hsum_prev⟩ := ih (by omega)
        set acc := fixedLoop (fun j_u acc =>
          let wij := nthEntryInMatrix (parseWeightStream xs) p_u j_u
          let yj := evalYBits xs j_u
          let U := subBits (parseW_u xs) (evalAFPBits xs p_u) yj
          let cond := bitIf (isPosBits (parseW_u xs) wij) (leBits (parseW_u xs) U hCut) []
          let term := padFalse (parseW_u xs) (mulBits (parseW_u xs) (padFalse (parseW_u xs) wij)
            (expNegFPBits (parseW_u xs) (parseP_u xs) U (parseMShift_u xs) (parseNExp_u xs)))
          bitIf cond (padFalse (parseW_u xs) (addBits (parseW_u xs) acc term)) acc)
          (replicateFalse (parseW_u xs)) ds
        have hstep_eq : fixedLoop (fun j_u acc =>
          let wij := nthEntryInMatrix (parseWeightStream xs) p_u j_u
          let yj := evalYBits xs j_u
          let U := subBits (parseW_u xs) (evalAFPBits xs p_u) yj
          let cond := bitIf (isPosBits (parseW_u xs) wij) (leBits (parseW_u xs) U hCut) []
          let term := padFalse (parseW_u xs) (mulBits (parseW_u xs) (padFalse (parseW_u xs) wij)
            (expNegFPBits (parseW_u xs) (parseP_u xs) U (parseMShift_u xs) (parseNExp_u xs)))
          bitIf cond (padFalse (parseW_u xs) (addBits (parseW_u xs) acc term)) acc)
          (replicateFalse (parseW_u xs)) (b0 :: ds) =
          (let wij := nthEntryInMatrix (parseWeightStream xs) p_u ds
           let yj := evalYBits xs ds
           let U := subBits (parseW_u xs) (evalAFPBits xs p_u) yj
           let cond := bitIf (isPosBits (parseW_u xs) wij) (leBits (parseW_u xs) U hCut) []
           let term := padFalse (parseW_u xs) (mulBits (parseW_u xs) (padFalse (parseW_u xs) wij)
             (expNegFPBits (parseW_u xs) (parseP_u xs) U (parseMShift_u xs) (parseNExp_u xs)))
           bitIf cond (padFalse (parseW_u xs) (addBits (parseW_u xs) acc term)) acc) := rfl
        have htake : (List.finRange inp.n).take (ds.length + 1) =
            (List.finRange inp.n).take ds.length ++ [⟨ds.length, hlt⟩] := by
          have hlen' : ds.length < (List.finRange inp.n).length := by simp [hlt]
          rw [List.take_succ_eq_append_getElem hlen']
          simp [List.getElem_finRange]
        rw [hstep_eq, htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        dsimp only
        have hwij : nthEntryInMatrix (parseWeightStream xs) p_u ds =
            natToBin (inp.game.weight p ⟨ds.length, hlt⟩) := weight_entry_bits inp p_u ds hp hlt
        have hwij_len := weight_entry_len_le_W inp p_u ds
        have hyj := evalYBits_val inp hval ds hlt
        have hyj_len := evalYBits_length xs ds
        have haFP_len := evalAFPBits_length xs p_u
        have hU_val : binVal (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds)) =
            aFP - Y ⟨ds.length, hlt⟩ := by
          rw [subBits_val, List.take_of_length_le (le_of_eq haFP_len),
            List.take_of_length_le (le_of_eq hyj_len), haFP_eq, hyj]
        have hU_len : (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds)).length = (parseW_u xs).length :=
          subBits_length _ _ _
        rw [isPosBits_eq hwij_len, hwij, binVal_natToBin]
        by_cases hpos : 0 < inp.game.weight p ⟨ds.length, hlt⟩
        · simp only [hpos, ↓reduceIte, bitIf_true]
          rw [leBits_eq, List.take_of_length_le (le_of_eq hU_len),
            List.take_of_length_le (le_of_eq (padFalse_length _ _)), hU_val, hhCut_val]
          by_cases hcut : aFP - Y ⟨ds.length, hlt⟩ ≤ H * 2 ^ P
          · simp only [hcut, ↓reduceIte, bitIf_true]
            have hU_div : binVal (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds)) /
                2 ^ (parseMShift_u xs).length ≤ 2 ^ (parseP_u xs).length := by
              rw [hU_val, hM, hP]
              apply Nat.div_le_of_le_mul
              calc aFP - Y ⟨ds.length, hlt⟩ ≤ H * 2 ^ P := hcut
                _ ≤ (2 * H) * 2 ^ P := Nat.mul_le_mul_right _ (by omega)
                _ ≤ 2 ^ mShift * 2 ^ P := Nat.mul_le_mul_right _ h2m_ge
            have hexp_val : binVal (expNegFPBits (parseW_u xs) (parseP_u xs)
                (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds))
                (parseMShift_u xs) (parseNExp_u xs)) =
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
              rw [expNegFPBits_val _ _ _ _ _ hU_div hw_p hw_acc_exp hw_idx_exp, hU_val, hM, hNE, hP]
            have hsum_le_row : (((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                inp.game.weight p ⟨ds.length, hlt⟩ ≤ 2 ^ b := by
              have h1 : (((List.finRange inp.n).take (ds.length + 1)).map (fun j => inp.game.weight p j)).sum ≤
                  ((List.finRange inp.n).map (fun j => inp.game.weight p j)).sum := by
                have hsplit := List.take_append_drop (ds.length + 1) (List.finRange inp.n)
                conv_rhs => rw [← hsplit]
                rw [List.map_append, List.sum_append]
                exact Nat.le_add_right _ _
              have h2 : ((List.finRange inp.n).map (fun j => inp.game.weight p j)).sum =
                  ∑ j : Fin inp.n, inp.game.weight p j := by
                rw [← Fin.sum_univ_def]
              rw [htake, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil, add_zero] at h1
              exact le_trans h1 (by rw [h2]; exact hrow_sum)
            have hw_le_2b : inp.game.weight p ⟨ds.length, hlt⟩ ≤ 2 ^ b := by omega
            have hterm_le : inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P ≤
                inp.game.weight p ⟨ds.length, hlt⟩ * 2 ^ P :=
              Nat.mul_le_mul_left _ (expNegFP_le_two_pow _ _ _ _)
            have hterm_lt_W : inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P <
                2 ^ (parseW_u xs).length := by
              have h1 : inp.game.weight p ⟨ds.length, hlt⟩ * 2 ^ P ≤ 2 ^ (b + P) := by
                rw [pow_add]; exact Nat.mul_le_mul_right _ hw_le_2b
              exact lt_of_le_of_lt (le_trans hterm_le h1)
                (Nat.pow_lt_pow_right (by norm_num) (by omega))
            have hwij_pad : binVal (padFalse (parseW_u xs) (natToBin (inp.game.weight p ⟨ds.length, hlt⟩))) =
                inp.game.weight p ⟨ds.length, hlt⟩ := by
              rw [padFalse_val_of_lt (by
                rw [binVal_natToBin]
                exact lt_of_le_of_lt hw_le_2b (Nat.pow_lt_pow_right (by norm_num) (by omega))), binVal_natToBin]
            have hterm_val : binVal (padFalse (parseW_u xs) (mulBits (parseW_u xs)
                (padFalse (parseW_u xs) (natToBin (inp.game.weight p ⟨ds.length, hlt⟩)))
                (expNegFPBits (parseW_u xs) (parseP_u xs)
                  (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds))
                  (parseMShift_u xs) (parseNExp_u xs)))) =
                inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
              rw [padFalse_val_of_lt, mulBits_val (le_of_eq (padFalse_length _ _))
                (le_of_eq (expNegFPBits_length _ _ _ _ _)), hwij_pad, hexp_val]
              rw [mulBits_val (le_of_eq (padFalse_length _ _))
                (le_of_eq (expNegFPBits_length _ _ _ _ _)), hwij_pad, hexp_val]
              exact hterm_lt_W
            have hnew_sum : binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ *
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P ≤
                ((((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                  inp.game.weight p ⟨ds.length, hlt⟩) * 2 ^ P := by
              rw [Nat.add_mul]
              exact Nat.add_le_add hsum_prev hterm_le
            have hnew_lt_W : binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ *
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P < 2 ^ (parseW_u xs).length := by
              have h1 : ((((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                  inp.game.weight p ⟨ds.length, hlt⟩) * 2 ^ P ≤ 2 ^ (b + P) := by
                rw [pow_add]; exact Nat.mul_le_mul_right _ hsum_le_row
              exact lt_of_le_of_lt (le_trans hnew_sum h1)
                (Nat.pow_lt_pow_right (by norm_num) (by omega))
            refine ⟨padFalse_length _ _, ?_, ?_⟩
            · have hadd : binVal (addBits (parseW_u xs) acc (padFalse (parseW_u xs) (mulBits (parseW_u xs)
                  (padFalse (parseW_u xs) (natToBin (inp.game.weight p ⟨ds.length, hlt⟩)))
                  (expNegFPBits (parseW_u xs) (parseP_u xs)
                    (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds))
                    (parseMShift_u xs) (parseNExp_u xs))))) =
                  binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
                rw [addBits_val, List.take_of_length_le (le_of_eq hlen_prev),
                  List.take_of_length_le (le_of_eq (padFalse_length _ _)), hterm_val]
              rw [padFalse_val_of_lt (by rw [hadd]; exact hnew_lt_W), hadd, hval_prev]
            · have hadd : binVal (addBits (parseW_u xs) acc (padFalse (parseW_u xs) (mulBits (parseW_u xs)
                  (padFalse (parseW_u xs) (natToBin (inp.game.weight p ⟨ds.length, hlt⟩)))
                  (expNegFPBits (parseW_u xs) (parseP_u xs)
                    (subBits (parseW_u xs) (evalAFPBits xs p_u) (evalYBits xs ds))
                    (parseMShift_u xs) (parseNExp_u xs))))) =
                  binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
                rw [addBits_val, List.take_of_length_le (le_of_eq hlen_prev),
                  List.take_of_length_le (le_of_eq (padFalse_length _ _)), hterm_val]
              rw [padFalse_val_of_lt (by rw [hadd]; exact hnew_lt_W), hadd]; exact hnew_sum
          · simp only [hcut, ↓reduceIte, bitIf_false]
            refine ⟨hlen_prev, hval_prev, le_trans hsum_prev (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
        · simp only [hpos, ↓reduceIte, bitIf_false]
          refine ⟨hlen_prev, hval_prev, le_trans hsum_prev (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
    have h := (hs_inv (parseN_u xs) (le_of_eq hn)).2.1
    rw [hn, show (List.finRange inp.n).take inp.n = List.finRange inp.n by
      rw [List.take_of_length_le]; simp] at h
    exact h
  -- 3. `sClip`, `logFPBits`, and final addition
  unfold evalActionScoreBits evalActionScoreFP
  dsimp only
  set sClipBits := maxBits (parseW_u xs) (padFalse (parseW_u xs) (pow2Bits (parseP_u xs)))
    (minBits (parseW_u xs) (padFalse (parseW_u xs) (pow2Bits (parseP_u xs ++ parseB_u xs)))
      (evalSApproxBits xs p_u (evalAFPBits xs p_u)))
  set sClip := max (2 ^ P) (min (2 ^ (P + b)) sApprox)
  have h2P_lt : 2 ^ P < 2 ^ (parseW_u xs).length := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2Pb_lt : 2 ^ (P + b) < 2 ^ (parseW_u xs).length := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsClip_val : binVal sClipBits = sClip := by
    dsimp only [sClipBits, sClip]
    rw [maxBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (minBits_length _ _ _)),
      minBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (evalSApproxBits_length _ _ _)),
      padFalse_val_of_lt (by rw [pow2Bits_val, hP]; exact h2P_lt), pow2Bits_val, hP,
      padFalse_val_of_lt (by rw [pow2Bits_val, List.length_append, hP, hb]; exact h2Pb_lt),
      pow2Bits_val, List.length_append, hP, hb, hsApprox_eq]
  have hsClip_ge : 2 ^ P ≤ sClip := le_max_left _ _
  have hsClip_le : sClip ≤ 2 ^ (P + b) :=
    max_le (Nat.pow_le_pow_right (by norm_num) (by omega)) (min_le_left _ _)
  have hw_b : (parseB_u xs).length + 1 < 2 ^ (parseW_u xs).length := by
    change (parseB_u (encodeBundledOracleInput inp)).length + 1 < _
    rw [hb]
    exact lt_of_le_of_lt (nat_le_two_pow_self (b + 1)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hw_acc_log : 2 * ((parseB_u xs).length + 1) * (parseMLog_u xs).length * 2 ^ (parseP_u xs).length <
      2 ^ (parseW_u xs).length := by
    change 2 * ((parseB_u (encodeBundledOracleInput inp)).length + 1) *
      (parseMLog_u (encodeBundledOracleInput inp)).length *
      2 ^ (parseP_u (encodeBundledOracleInput inp)).length < _
    rw [hb, hML, hP]
    have h1 : 2 * (b + 1) ≤ 2 ^ (b + 2) := by
      have := nat_le_two_pow_self (b + 1)
      rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]; omega
    have h2 : Mlog ≤ 2 ^ Mlog := nat_le_two_pow_self Mlog
    have h3 : 2 * (b + 1) * Mlog * 2 ^ P ≤ 2 ^ (b + 2 + Mlog + P) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    have h4 : b + 2 + Mlog + P < (parseW_u xs).length := by
      change b + 2 + (k + b + 10) + P < _; omega
    exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) h4)
  have hw_idx_log : 2 * (parseMLog_u xs).length + 2 < 2 ^ (parseW_u xs).length := by
    change 2 * (parseMLog_u (encodeBundledOracleInput inp)).length + 2 < _
    rw [hML]
    have h1 : 2 * Mlog + 2 ≤ 2 ^ (2 * Mlog + 2) := nat_le_two_pow_self (2 * Mlog + 2)
    have h2 : 2 * Mlog + 2 < (parseW_u xs).length := by change 2 * (k + b + 10) + 2 < _; omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)
  have hlog_val : binVal (logFPBits (parseW_u xs) (parseP_u xs) sClipBits (parseB_u xs) (parseMLog_u xs)) =
      logFP sClip b Mlog P := by
    rw [logFPBits_val _ _ _ _ _ (le_of_eq (maxBits_length _ _ _))
      (by rw [hsClip_val, hP]; exact hsClip_ge)
      (by rw [hsClip_val, hP, hb]; exact hsClip_le)
      hw_p hw_b hw_acc_log hw_idx_log, hsClip_val, hb, hML, hP]
  have hlog_le : logFP sClip b Mlog P ≤ 2 * (b + 1) * Mlog * 2 ^ P :=
    logFP_le_bound sClip b Mlog P hsClip_ge hsClip_le
  have hlog_lt_half : logFP sClip b Mlog P < 2 ^ (P + k + 2 * b + 16) := by
    have h1 : 2 * (b + 1) ≤ 2 ^ (b + 2) := by
      have := nat_le_two_pow_self (b + 1)
      rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]; omega
    have h2 : Mlog ≤ 2 ^ Mlog := nat_le_two_pow_self Mlog
    have h3 : 2 * (b + 1) * Mlog * 2 ^ P ≤ 2 ^ (b + 2 + Mlog + P) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    have h4 : b + 2 + Mlog + P < P + k + 2 * b + 16 := by
      change b + 2 + (k + b + 10) + P < _; omega
    exact lt_of_le_of_lt (le_trans hlog_le h3) (Nat.pow_lt_pow_right (by norm_num) h4)
  have hsum_lt_W : aFP + logFP sClip b Mlog P < 2 ^ (parseW_u xs).length := by
    have h1 : aFP < 2 ^ (P + k + 2 * b + 16) :=
      lt_of_lt_of_le haFP_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 2 ^ (P + k + 2 * b + 16) + 2 ^ (P + k + 2 * b + 16) = 2 ^ (P + k + 2 * b + 17) := by
      rw [pow_succ]; ring
    have h3 : 2 ^ (P + k + 2 * b + 17) ≤ 2 ^ (parseW_u xs).length :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hadd_final : binVal (addBits (parseW_u xs) (evalAFPBits xs p_u)
      (logFPBits (parseW_u xs) (parseP_u xs) sClipBits (parseB_u xs) (parseMLog_u xs))) =
      aFP + logFP sClip b Mlog P := by
    rw [addBits_val, List.take_of_length_le (le_of_eq (evalAFPBits_length xs p_u)),
      List.take_of_length_le (le_of_eq (logFPBits_length _ _ _ _ _)), haFP_eq, hlog_val]
  rw [padFalse_val_of_lt (by rw [hadd_final]; exact hsum_lt_W), hadd_final]

/-! ## 3. Greedy Strategy Recovery (`argmaxNextPBits`, `argminNextTBits`, `roundMatrixEntryBits`) -/

private lemma finset_sort_pairwise_lt {N : ℕ} (s : Finset (Fin N)) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup s (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

/-- Generic strict-update left-to-right scan over a sorted `Finset (Fin N)` list:
reproduces `argmaxNatFin` exactly. -/
private lemma foldl_strict_argmax_eq {N : ℕ} (s : Finset (Fin N)) (hs : s.Nonempty) (f : Fin N → ℕ) :
    let l := s.sort (· ≤ ·)
    ((List.finRange l.length).foldl (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
      let p := l[idx.val]
      let sc := f p
      if idx.val = 0 ∨ st.1 < sc then (sc, p.val) else st) (0, 0)).2 =
      (argmaxNatFin s hs f).val.val := by
  intro l
  have hl_ne : 0 < l.length := by
    obtain ⟨x, hx⟩ := hs
    exact List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
  have hl_sorted : l.Pairwise (· < ·) := finset_sort_pairwise_lt s
  have hinv : ∀ k (hk1 : 1 ≤ k) (hk : k ≤ l.length),
      ∃ p : Fin N, p ∈ l.take k ∧
        ((List.finRange l.length).take k).foldl (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
          let q := l[idx.val]
          let sc := f q
          if idx.val = 0 ∨ st.1 < sc then (sc, q.val) else st) (0, 0) = (f p, p.val) ∧
        (∀ q ∈ l.take k, f q ≤ f p) ∧
        (∀ q ∈ l.take k, f q = f p → p ≤ q) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have hk_lt : k < l.length := by omega
      have htake_fin : (List.finRange l.length).take (k + 1) =
          (List.finRange l.length).take k ++ [⟨k, hk_lt⟩] := by
        have hlen : k < (List.finRange l.length).length := by simp [hk_lt]
        rw [List.take_succ_eq_append_getElem hlen]
        simp [List.getElem_finRange]
      have htake_l : l.take (k + 1) = l.take k ++ [l[k]'hk_lt] := List.take_succ_eq_append_getElem hk_lt
      rw [htake_fin, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases k with
      | zero =>
        refine ⟨l[0]'hk_lt, ?_, ?_, ?_, ?_⟩
        · rw [htake_l]; simp
        · simp
        · intro q hq; rw [htake_l] at hq; simp at hq; rw [hq]
        · intro q hq _; rw [htake_l] at hq; simp at hq; rw [hq]
      | succ k' =>
        obtain ⟨p, hp_mem, hp_eq, hp_max, hp_min⟩ := ih (by omega) (by omega)
        rw [hp_eq]
        dsimp only
        have hne0 : ¬ (k' + 1 = 0) := by omega
        have hp_lt_cur : p < l[k' + 1]'hk_lt := by
          obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hp_mem
          have hi_lt' : i < k' + 1 := by
            have := List.length_take_le (k' + 1) l; omega
          have hi_l : l[i]'(by omega) = p := by
            rw [← hi_eq, List.getElem_take]
          rw [← hi_l]
          exact List.pairwise_iff_getElem.mp hl_sorted i (k' + 1) (by omega) hk_lt hi_lt'
        by_cases hgt : f p < f (l[k' + 1]'hk_lt)
        · simp only [hne0, hgt, or_true, ↓reduceIte]
          refine ⟨l[k' + 1]'hk_lt, ?_, rfl, ?_, ?_⟩
          · rw [htake_l, List.mem_append, List.mem_singleton]; exact Or.inr rfl
          · intro q hq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact le_trans (hp_max q hq) (le_of_lt hgt)
            · exact le_refl _
          · intro q hq hfq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact absurd hfq (ne_of_lt (lt_of_le_of_lt (hp_max q hq) hgt))
            · exact le_refl _
        · simp only [hne0, hgt, or_self, ↓reduceIte]
          refine ⟨p, ?_, rfl, ?_, ?_⟩
          · rw [htake_l]; exact List.mem_append_left _ hp_mem
          · intro q hq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hp_max q hq
            · omega
          · intro q hq hfq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact hp_min q hq hfq
            · exact le_of_lt hp_lt_cur
  obtain ⟨p, hp_mem, hp_eq, hp_max, hp_min⟩ := hinv l.length hl_ne (le_refl _)
  rw [List.take_of_length_le (by simp)] at hp_eq
  rw [List.take_of_length_le (le_refl _)] at hp_mem hp_max hp_min
  rw [hp_eq]
  dsimp only
  suffices h : p = (argmaxNatFin s hs f).val by exact congrArg Fin.val h
  unfold argmaxNatFin
  dsimp only
  have hp_s : p ∈ s := (Finset.mem_sort (· ≤ ·)).mp hp_mem
  have hm_eq : (s.image f).max' (hs.image f) = f p := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        exact hp_max q ((Finset.mem_sort (· ≤ ·)).mpr hq))
    · exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨p, hp_s, rfl⟩)
  apply le_antisymm
  · have hne_best : (s.filter (fun q => f q = (s.image f).max' (hs.image f))).Nonempty :=
      ⟨p, Finset.mem_filter.mpr ⟨hp_s, hm_eq.symm⟩⟩
    have hmem_best := Finset.min'_mem _ hne_best
    obtain ⟨hq_s, hq_f⟩ := Finset.mem_filter.mp hmem_best
    exact hp_min _ ((Finset.mem_sort (· ≤ ·)).mpr hq_s) (hq_f.trans hm_eq)
  · exact Finset.min'_le _ p (Finset.mem_filter.mpr ⟨hp_s, hm_eq.symm⟩)

/-- Generic strict-update left-to-right scan over a sorted `Finset (Fin N)` list:
reproduces `argminNatFin` exactly. -/
private lemma foldl_strict_argmin_eq {N : ℕ} (s : Finset (Fin N)) (hs : s.Nonempty) (f : Fin N → ℕ) :
    let l := s.sort (· ≤ ·)
    ((List.finRange l.length).foldl (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
      let a := l[idx.val]
      let sc := f a
      if idx.val = 0 ∨ sc < st.1 then (sc, a.val) else st) (0, 0)).2 =
      (argminNatFin s hs f).val.val := by
  intro l
  have hl_ne : 0 < l.length := by
    obtain ⟨x, hx⟩ := hs
    exact List.length_pos_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
  have hl_sorted : l.Pairwise (· < ·) := finset_sort_pairwise_lt s
  have hinv : ∀ k (hk1 : 1 ≤ k) (hk : k ≤ l.length),
      ∃ a : Fin N, a ∈ l.take k ∧
        ((List.finRange l.length).take k).foldl (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
          let q := l[idx.val]
          let sc := f q
          if idx.val = 0 ∨ sc < st.1 then (sc, q.val) else st) (0, 0) = (f a, a.val) ∧
        (∀ q ∈ l.take k, f a ≤ f q) ∧
        (∀ q ∈ l.take k, f q = f a → a ≤ q) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _ hk
      have hk_lt : k < l.length := by omega
      have htake_fin : (List.finRange l.length).take (k + 1) =
          (List.finRange l.length).take k ++ [⟨k, hk_lt⟩] := by
        have hlen : k < (List.finRange l.length).length := by simp [hk_lt]
        rw [List.take_succ_eq_append_getElem hlen]
        simp [List.getElem_finRange]
      have htake_l : l.take (k + 1) = l.take k ++ [l[k]'hk_lt] := List.take_succ_eq_append_getElem hk_lt
      rw [htake_fin, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases k with
      | zero =>
        refine ⟨l[0]'hk_lt, ?_, ?_, ?_, ?_⟩
        · rw [htake_l]; simp
        · simp
        · intro q hq; rw [htake_l] at hq; simp at hq; rw [hq]
        · intro q hq _; rw [htake_l] at hq; simp at hq; rw [hq]
      | succ k' =>
        obtain ⟨a, ha_mem, ha_eq, ha_min, ha_tie⟩ := ih (by omega) (by omega)
        rw [ha_eq]
        dsimp only
        have hne0 : ¬ (k' + 1 = 0) := by omega
        have ha_lt_cur : a < l[k' + 1]'hk_lt := by
          obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem ha_mem
          have hi_lt' : i < k' + 1 := by
            have := List.length_take_le (k' + 1) l; omega
          have hi_l : l[i]'(by omega) = a := by
            rw [← hi_eq, List.getElem_take]
          rw [← hi_l]
          exact List.pairwise_iff_getElem.mp hl_sorted i (k' + 1) (by omega) hk_lt hi_lt'
        by_cases hlt : f (l[k' + 1]'hk_lt) < f a
        · simp only [hne0, hlt, or_true, ↓reduceIte]
          refine ⟨l[k' + 1]'hk_lt, ?_, rfl, ?_, ?_⟩
          · rw [htake_l, List.mem_append, List.mem_singleton]; exact Or.inr rfl
          · intro q hq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact le_trans (le_of_lt hlt) (ha_min q hq)
            · exact le_refl _
          · intro q hq hfq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact absurd hfq (ne_of_gt (lt_of_lt_of_le hlt (ha_min q hq)))
            · exact le_refl _
        · simp only [hne0, hlt, or_self, ↓reduceIte]
          refine ⟨a, ?_, rfl, ?_, ?_⟩
          · rw [htake_l]; exact List.mem_append_left _ ha_mem
          · intro q hq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact ha_min q hq
            · omega
          · intro q hq hfq
            rw [htake_l, List.mem_append, List.mem_singleton] at hq
            rcases hq with hq | rfl
            · exact ha_tie q hq hfq
            · exact le_of_lt ha_lt_cur
  obtain ⟨a, ha_mem, ha_eq, ha_min, ha_tie⟩ := hinv l.length hl_ne (le_refl _)
  rw [List.take_of_length_le (by simp)] at ha_eq
  rw [List.take_of_length_le (le_refl _)] at ha_mem ha_min ha_tie
  rw [ha_eq]
  dsimp only
  suffices h : a = (argminNatFin s hs f).val by exact congrArg Fin.val h
  unfold argminNatFin
  dsimp only
  have ha_s : a ∈ s := (Finset.mem_sort (· ≤ ·)).mp ha_mem
  have hm_eq : (s.image f).min' (hs.image f) = f a := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha_s, rfl⟩)
    · exact Finset.le_min' _ _ _ (fun y hy => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
        exact ha_min q ((Finset.mem_sort (· ≤ ·)).mpr hq))
  apply le_antisymm
  · have hne_best : (s.filter (fun q => f q = (s.image f).min' (hs.image f))).Nonempty :=
      ⟨a, Finset.mem_filter.mpr ⟨ha_s, hm_eq.symm⟩⟩
    have hmem_best := Finset.min'_mem _ hne_best
    obtain ⟨hq_s, hq_f⟩ := Finset.mem_filter.mp hmem_best
    exact ha_tie _ ((Finset.mem_sort (· ≤ ·)).mpr hq_s) (hq_f.trans hm_eq)
  · exact Finset.min'_le _ a (Finset.mem_filter.mpr ⟨ha_s, hm_eq.symm⟩)

/-- Step function for `argmaxNextPBits` (separated to keep kernel unification fast). -/
def argmaxStepBits (xs a_u idx_u acc : List Bool) : List Bool :=
  let w := parseW_u xs
  let r_u := parseR_u xs
  let pList := nthNatListStream (parseNextPStream xs) a_u
  let bestVal := padFalse w acc
  let pBin := nthNatInList pList idx_u
  let p_u := binToUnaryCapped r_u pBin
  let sc := evalActionScoreBits xs p_u
  let isFirst := bitIf (isNonEmpty idx_u) [] [true]
  let better := ltBits w bestVal sc
  let upd := bitIf isFirst [true] better
  bitIf upd (sc ++ padFalse w pBin) acc

private lemma argmaxStepBits_length (xs a_u idx_u acc : List Bool)
    (hacc : acc.length = 2 * (parseW_u xs).length) :
    (argmaxStepBits xs a_u idx_u acc).length = 2 * (parseW_u xs).length := by
  unfold argmaxStepBits; dsimp only
  have hcond : ∀ b x y, (bitIf b x y).length = x.length ∨ (bitIf b x y).length = y.length := by
    intro b x y; cases b with
    | nil => exact Or.inr rfl
    | cons b0 _ => cases b0 <;> simp [bitIf]
  rcases hcond _ _ _ with h | h
  · rw [h, List.length_append, evalActionScoreBits_length, padFalse_length]; omega
  · rw [h]; exact hacc

/-- Tribune's optimal action `(argmaxNatFin (G.nextP a) _ scoreFP).val` in unary, inside `BitPoly`.
State layout: `bestVal (W bits) ++ bestIdxBin (W bits)`. -/
def argmaxNextPBits (xs a_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let r_u := parseR_u xs
  let pList := nthNatListStream (parseNextPStream xs) a_u
  let len_u := decodeListLenUnary pList
  let st := fixedLoop (argmaxStepBits xs a_u) (replicateFalse (w ++ w)) len_u
  binToUnaryCapped r_u (dropUnary w st)

theorem argmaxNextPBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => argmaxNextPBits (v 0) (v 1)) := by
  unfold argmaxNextPBits; dsimp only
  have hxs := BitPoly.proj (m := 4) 2
  have ha := BitPoly.proj (m := 4) 3
  have hidx := BitPoly.proj (m := 4) 0
  have hacc := BitPoly.proj (m := 4) 1
  have hw := parseW_u_bitPoly hxs
  have hr := parseR_u_bitPoly hxs
  have hpList := nthNatListStream_bitPoly (parseNextPStream_bitPoly hxs) ha
  have hbestVal := BitPoly.padFalse hw hacc
  have hpBin := nthNatInList_bitPoly hpList hidx
  have hp_u := binToUnaryCapped_bitPoly hr hpBin
  have hsc := evalActionScoreBits_bitPoly hxs hp_u
  have hisFirst := BitPoly.bitIf (BitPoly.isNonEmpty hidx) (BitPoly.const []) (BitPoly.const [true])
  have hbetter := BitPoly.ltBits hw hbestVal hsc
  have hupd := BitPoly.bitIf hisFirst (BitPoly.const [true]) hbetter
  have hstep : BitPoly (fun s : Fin 4 → List Bool => argmaxStepBits (s 2) (s 3) (s 0) (s 1)) :=
    BitPoly.bitIf hupd (BitPoly.append hsc (BitPoly.padFalse hw hpBin)) hacc
  have hw2 := BitPoly.append (parseW_u_bitPoly (BitPoly.proj (m := 2) 0))
    (parseW_u_bitPoly (BitPoly.proj (m := 2) 0))
  obtain ⟨Cw, Dw, hCw⟩ := BitPoly.length_poly hw2
  have hloop : BitPoly (fun v : Fin 2 → List Bool =>
      fixedLoop (argmaxStepBits (v 0) (v 1))
        (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0)))
        (decodeListLenUnary (nthNatListStream (parseNextPStream (v 0)) (v 1)))) :=
    BitPoly.fixedLoop Cw Dw
      (decodeListLenUnary_bitPoly (nthNatListStream_bitPoly
        (parseNextPStream_bitPoly (BitPoly.proj 0)) (BitPoly.proj 1)))
      (BitPoly.replicateFalse hw2) hstep (fun c v => by
        change (fixedLoop (argmaxStepBits (v 0) (v 1))
          (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0))) c).length ≤ _
        have hlen : ∀ d, (fixedLoop (argmaxStepBits (v 0) (v 1))
            (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0))) d).length =
            2 * (parseW_u (v 0)).length := by
          intro d; induction d with
          | nil => simp [fixedLoop, replicateFalse]; omega
          | cons _ ds ih => exact argmaxStepBits_length (v 0) (v 1) ds _ ih
        rw [hlen c, show 2 * (parseW_u (v 0)).length = (parseW_u (v 0) ++ parseW_u (v 0)).length by
          simp; omega]
        exact le_trans (hCw v) (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw)))
  exact binToUnaryCapped_bitPoly (parseR_u_bitPoly (BitPoly.proj 0))
    (dropUnary_bitPoly (parseW_u_bitPoly (BitPoly.proj 0)) hloop)

theorem argmaxNextPBits_bitPoly {m : ℕ} {xs a_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (ha : BitPoly a_u) :
    BitPoly (fun v => argmaxNextPBits (xs v) (a_u v)) :=
  BitPoly.comp2 argmaxNextPBits_bitPoly2 hxs ha

theorem argmaxNextPBits_length (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (a_u : List Bool) (ha : a_u.length < inp.m) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k b) (inp.oracleVec j)
    let scoreFP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k b p
    (argmaxNextPBits (encodeBundledOracleInput inp) a_u).length =
      (argmaxNatFin (inp.game.nextP ⟨a_u.length, ha⟩) (inp.game.nextP_nonempty _) scoreFP).val.val := by
  intro b k Y scoreFP
  obtain ⟨_, _, hr, _, hNP, _, _⟩ := parseBundled_streams inp
  have hscore_eval : ∀ (p_u : List Bool) (hp : p_u.length < inp.r),
      binVal (evalActionScoreBits (encodeBundledOracleInput inp) p_u) = scoreFP ⟨p_u.length, hp⟩ :=
    fun p_u hp => evalActionScoreBits_val inp hval p_u hp
  generalize hxs : encodeBundledOracleInput inp = xs at hr hNP hscore_eval ⊢
  let a : Fin inp.m := ⟨a_u.length, ha⟩
  let l := (inp.game.nextP a).sort (· ≤ ·)
  unfold argmaxNextPBits; dsimp only
  have ha' : a_u.length < ((List.finRange inp.m).map fun c => ((inp.game.nextP c).sort (· ≤ ·)).map Fin.val).length := by
    simp [ha]
  let tailP := encodeList (encodeList encodeNat) ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
    encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec)
  have hpList_ex : ∃ restP, nthNatListStream (parseNextPStream xs) a_u = encodeList encodeNat (l.map Fin.val) ++ restP := by
    rw [hNP]
    obtain ⟨restP, h⟩ := nthNatListStream_encodeList
      ((List.finRange inp.m).map fun c => ((inp.game.nextP c).sort (· ≤ ·)).map Fin.val) tailP a_u ha'
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at h
    exact ⟨restP, by simpa only [l, a, tailP, List.append_assoc] using h⟩
  obtain ⟨restP, hpList_eq'⟩ := hpList_ex
  have hlen_u : (decodeListLenUnary (nthNatListStream (parseNextPStream xs) a_u)).length = l.length := by
    rw [hpList_eq']
    have h := decodeListLenUnary_encodeList (enc := encodeNat) (fun x => by
      unfold encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (l.map Fin.val) restP
    simpa only [List.length_map] using h
  have hW_ge_xs : xs.length ≤ (parseW_u xs).length := by
    unfold parseW_u; simp only [List.length_append]; omega
  have hr_lt_W : inp.r < 2 ^ (parseW_u xs).length := by
    have h1 : inp.r ≤ xs.length := by
      have := binToUnaryCapped_length_le xs (decodePrefixNatVal (parseR2 xs))
      change (parseR_u xs).length ≤ xs.length at this; omega
    have hlt : ∀ n, n < 2 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; omega
    exact lt_of_le_of_lt (le_trans h1 hW_ge_xs) (hlt _)
  have hloop := fixedLoop_foldl_finRange_inv
    (fun s => s.length = 2 * (parseW_u xs).length)
    (fun s => (binVal (padFalse (parseW_u xs) s), binVal (dropUnary (parseW_u xs) s)))
    (argmaxStepBits xs a_u)
    (replicateFalse (parseW_u xs ++ parseW_u xs))
    (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
      let p := l[idx.val]
      let sc := scoreFP p
      if idx.val = 0 ∨ st.1 < sc then (sc, p.val) else st)
    (0, 0)
    (by simp [replicateFalse]; omega)
    (by
      rw [Prod.mk.injEq]
      constructor
      · rw [padFalse, replicateFalse, ← List.replicate_add, List.take_replicate, binVal_replicate_false]
      · rw [dropUnary_eq, replicateFalse, List.drop_replicate, binVal_replicate_false])
    (fun idx_u acc _ hlen => argmaxStepBits_length xs a_u idx_u acc hlen)
    (fun idx_u acc hidx _hlen => by
      unfold argmaxStepBits; dsimp only
      have hidx' : idx_u.length < (l.map Fin.val).length := by simp [hidx]
      have hpBin : nthNatInList (nthNatListStream (parseNextPStream xs) a_u) idx_u =
          natToBin (l[idx_u.length]'hidx).val := by
        rw [hpList_eq', nthNatInList_encodeList (l.map Fin.val) restP idx_u hidx']
        simp
      have hp_u_len : (binToUnaryCapped (parseR_u xs) (natToBin (l[idx_u.length]'hidx).val)).length =
          (l[idx_u.length]'hidx).val := by
        rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin, hr]; exact le_of_lt (l[idx_u.length]'hidx).isLt),
          binVal_natToBin]
      have hsc_val : binVal (evalActionScoreBits xs (binToUnaryCapped (parseR_u xs) (natToBin (l[idx_u.length]'hidx).val))) =
          scoreFP (l[idx_u.length]'hidx) := by
        have h := hscore_eval
          (binToUnaryCapped (parseR_u xs) (natToBin (l[idx_u.length]'hidx).val))
          (by rw [hp_u_len]; exact (l[idx_u.length]'hidx).isLt)
        have hfin : (⟨(binToUnaryCapped (parseR_u xs) (natToBin (l[idx_u.length]'hidx).val)).length,
            by rw [hp_u_len]; exact (l[idx_u.length]'hidx).isLt⟩ : Fin inp.r) = l[idx_u.length]'hidx := by
          ext; exact hp_u_len
        rw [hfin] at h; exact h
      have hpad_p : binVal (padFalse (parseW_u xs) (natToBin (l[idx_u.length]'hidx).val)) =
          (l[idx_u.length]'hidx).val := by
        rw [padFalse_val_of_lt (by rw [binVal_natToBin]; exact lt_trans (l[idx_u.length]'hidx).isLt hr_lt_W),
          binVal_natToBin]
      rw [hpBin]
      have hisFirst : bitIf (isNonEmpty idx_u) [] [true] = if idx_u.length = 0 then [true] else [] := by
        cases idx_u <;> simp [isNonEmpty, bitIf]
      have hbetter : ltBits (parseW_u xs) (padFalse (parseW_u xs) acc)
          (evalActionScoreBits xs (binToUnaryCapped (parseR_u xs) (natToBin (l[idx_u.length]'hidx).val))) =
          if binVal (padFalse (parseW_u xs) acc) < scoreFP (l[idx_u.length]'hidx) then [true] else [] := by
        rw [ltBits_eq, List.take_of_length_le (le_of_eq (padFalse_length _ _)),
          List.take_of_length_le (le_of_eq (evalActionScoreBits_length _ _)), hsc_val]
      rw [hisFirst, hbetter]
      by_cases h0 : idx_u.length = 0
      · simp only [h0, ↓reduceIte, bitIf_true, true_or]
        simp only [h0] at hsc_val hpad_p
        rw [padFalse_append_left (evalActionScoreBits_length _ _),
          dropUnary_append_left (evalActionScoreBits_length _ _), hsc_val, hpad_p]
      · simp only [h0, ↓reduceIte, bitIf_false, false_or]
        by_cases hlt : binVal (padFalse (parseW_u xs) acc) < scoreFP (l[idx_u.length]'hidx)
        · simp only [hlt, ↓reduceIte, bitIf_true]
          rw [padFalse_append_left (evalActionScoreBits_length _ _),
            dropUnary_append_left (evalActionScoreBits_length _ _), hsc_val, hpad_p]
        · simp only [hlt, ↓reduceIte, bitIf_false])
    (decodeListLenUnary (nthNatListStream (parseNextPStream xs) a_u)) hlen_u
  have hst_snd : binVal (dropUnary (parseW_u xs) (fixedLoop (argmaxStepBits xs a_u)
      (replicateFalse (parseW_u xs ++ parseW_u xs))
      (decodeListLenUnary (nthNatListStream (parseNextPStream xs) a_u)))) =
      (argmaxNatFin (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreFP).val.val := by
    have h1 := congrArg Prod.snd hloop.2
    dsimp only at h1
    rw [h1]
    exact foldl_strict_argmax_eq (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreFP
  rw [binToUnaryCapped_eq_val (by
    rw [hst_snd, hr]
    exact le_of_lt (argmaxNatFin (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreFP).val.isLt),
    hst_snd]

/-- Step function for `argminNextTBits` (separated to keep kernel unification fast). -/
def argminStepBits (xs i_u idx_u acc : List Bool) : List Bool :=
  let w := parseW_u xs
  let m_u := parseM_u xs
  let tList := nthNatListStream (parseNextTStream xs) i_u
  let bestVal := padFalse w acc
  let aBin := nthNatInList tList idx_u
  let a_u := binToUnaryCapped m_u aBin
  let p_u := argmaxNextPBits xs a_u
  let sc := evalActionScoreBits xs p_u
  let isFirst := bitIf (isNonEmpty idx_u) [] [true]
  let better := ltBits w sc bestVal
  let upd := bitIf isFirst [true] better
  bitIf upd (sc ++ padFalse w aBin) acc

private lemma argminStepBits_length (xs i_u idx_u acc : List Bool)
    (hacc : acc.length = 2 * (parseW_u xs).length) :
    (argminStepBits xs i_u idx_u acc).length = 2 * (parseW_u xs).length := by
  unfold argminStepBits; dsimp only
  have hcond : ∀ b x y, (bitIf b x y).length = x.length ∨ (bitIf b x y).length = y.length := by
    intro b x y; cases b with
    | nil => exact Or.inr rfl
    | cons b0 _ => cases b0 <;> simp [bitIf]
  rcases hcond _ _ _ with h | h
  · rw [h, List.length_append, evalActionScoreBits_length, padFalse_length]; omega
  · rw [h]; exact hacc

/-- Despot's optimal action `(argminNatFin (G.nextT i) _ (scoreFP ∘ tFun)).val` in unary, inside `BitPoly`.
State layout: `bestVal (W bits) ++ bestIdxBin (W bits)`. -/
def argminNextTBits (xs i_u : List Bool) : List Bool :=
  let w := parseW_u xs
  let m_u := parseM_u xs
  let tList := nthNatListStream (parseNextTStream xs) i_u
  let len_u := decodeListLenUnary tList
  let st := fixedLoop (argminStepBits xs i_u) (replicateFalse (w ++ w)) len_u
  binToUnaryCapped m_u (dropUnary w st)

theorem argminNextTBits_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => argminNextTBits (v 0) (v 1)) := by
  unfold argminNextTBits; dsimp only
  have hxs := BitPoly.proj (m := 4) 2
  have hi := BitPoly.proj (m := 4) 3
  have hidx := BitPoly.proj (m := 4) 0
  have hacc := BitPoly.proj (m := 4) 1
  have hw := parseW_u_bitPoly hxs
  have hm := parseM_u_bitPoly hxs
  have htList := nthNatListStream_bitPoly (parseNextTStream_bitPoly hxs) hi
  have hbestVal := BitPoly.padFalse hw hacc
  have haBin := nthNatInList_bitPoly htList hidx
  have ha_u := binToUnaryCapped_bitPoly hm haBin
  have hp_u := argmaxNextPBits_bitPoly hxs ha_u
  have hsc := evalActionScoreBits_bitPoly hxs hp_u
  have hisFirst := BitPoly.bitIf (BitPoly.isNonEmpty hidx) (BitPoly.const []) (BitPoly.const [true])
  have hbetter := BitPoly.ltBits hw hsc hbestVal
  have hupd := BitPoly.bitIf hisFirst (BitPoly.const [true]) hbetter
  have hstep : BitPoly (fun s : Fin 4 → List Bool => argminStepBits (s 2) (s 3) (s 0) (s 1)) :=
    BitPoly.bitIf hupd (BitPoly.append hsc (BitPoly.padFalse hw haBin)) hacc
  have hw2 := BitPoly.append (parseW_u_bitPoly (BitPoly.proj (m := 2) 0))
    (parseW_u_bitPoly (BitPoly.proj (m := 2) 0))
  obtain ⟨Cw, Dw, hCw⟩ := BitPoly.length_poly hw2
  have hloop : BitPoly (fun v : Fin 2 → List Bool =>
      fixedLoop (argminStepBits (v 0) (v 1))
        (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0)))
        (decodeListLenUnary (nthNatListStream (parseNextTStream (v 0)) (v 1)))) :=
    BitPoly.fixedLoop Cw Dw
      (decodeListLenUnary_bitPoly (nthNatListStream_bitPoly
        (parseNextTStream_bitPoly (BitPoly.proj 0)) (BitPoly.proj 1)))
      (BitPoly.replicateFalse hw2) hstep (fun c v => by
        change (fixedLoop (argminStepBits (v 0) (v 1))
          (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0))) c).length ≤ _
        have hlen : ∀ d, (fixedLoop (argminStepBits (v 0) (v 1))
            (replicateFalse (parseW_u (v 0) ++ parseW_u (v 0))) d).length =
            2 * (parseW_u (v 0)).length := by
          intro d; induction d with
          | nil => simp [fixedLoop, replicateFalse]; omega
          | cons _ ds ih => exact argminStepBits_length (v 0) (v 1) ds _ ih
        rw [hlen c, show 2 * (parseW_u (v 0)).length = (parseW_u (v 0) ++ parseW_u (v 0)).length by
          simp; omega]
        exact le_trans (hCw v) (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw)))
  exact binToUnaryCapped_bitPoly (parseM_u_bitPoly (BitPoly.proj 0))
    (dropUnary_bitPoly (parseW_u_bitPoly (BitPoly.proj 0)) hloop)

theorem argminNextTBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => argminNextTBits (xs v) (i_u v)) :=
  BitPoly.comp2 argminNextTBits_bitPoly2 hxs hi

theorem argminNextTBits_length (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k b) (inp.oracleVec j)
    let scoreFP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k b p
    let tFun : Fin inp.m → Fin inp.r := fun a => (argmaxNatFin (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreFP).val
    (argminNextTBits (encodeBundledOracleInput inp) i_u).length =
      (argminNatFin (inp.game.nextT ⟨i_u.length, hi⟩) (inp.game.nextT_nonempty _) (fun a => scoreFP (tFun a))).val.val := by
  intro b k Y scoreFP tFun
  obtain ⟨_, hm, _, hNT, _, _, _⟩ := parseBundled_streams inp
  have hscore_eval : ∀ (p_u : List Bool) (hp : p_u.length < inp.r),
      binVal (evalActionScoreBits (encodeBundledOracleInput inp) p_u) = scoreFP ⟨p_u.length, hp⟩ :=
    fun p_u hp => evalActionScoreBits_val inp hval p_u hp
  have hargmax_eval : ∀ (a_u : List Bool) (ha : a_u.length < inp.m),
      (argmaxNextPBits (encodeBundledOracleInput inp) a_u).length = (tFun ⟨a_u.length, ha⟩).val :=
    fun a_u ha => argmaxNextPBits_length inp hval a_u ha
  generalize hxs : encodeBundledOracleInput inp = xs at hm hNT hscore_eval hargmax_eval ⊢
  let i : Fin inp.n := ⟨i_u.length, hi⟩
  let l := (inp.game.nextT i).sort (· ≤ ·)
  unfold argminNextTBits; dsimp only
  have hi' : i_u.length < ((List.finRange inp.n).map fun c => ((inp.game.nextT c).sort (· ≤ ·)).map Fin.val).length := by
    simp [hi]
  let tailT := encodeList (encodeList encodeNat) ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
    encodeList (encodeList encodeNat) ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
    encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec)
  have htList_ex : ∃ restT, nthNatListStream (parseNextTStream xs) i_u = encodeList encodeNat (l.map Fin.val) ++ restT := by
    rw [hNT]
    obtain ⟨restT, h⟩ := nthNatListStream_encodeList
      ((List.finRange inp.n).map fun c => ((inp.game.nextT c).sort (· ≤ ·)).map Fin.val) tailT i_u hi'
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk] at h
    exact ⟨restT, by simpa only [l, i, tailT, List.append_assoc] using h⟩
  obtain ⟨restT, htList_eq'⟩ := htList_ex
  have hlen_u : (decodeListLenUnary (nthNatListStream (parseNextTStream xs) i_u)).length = l.length := by
    rw [htList_eq']
    have h := decodeListLenUnary_encodeList (enc := encodeNat) (fun x => by
      unfold encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (l.map Fin.val) restT
    simpa only [List.length_map] using h
  have hW_ge_xs : xs.length ≤ (parseW_u xs).length := by
    unfold parseW_u; simp only [List.length_append]; omega
  have hm_lt_W : inp.m < 2 ^ (parseW_u xs).length := by
    have h1 : inp.m ≤ xs.length := by
      have := binToUnaryCapped_length_le xs (decodePrefixNatVal (parseR1 xs))
      change (parseM_u xs).length ≤ xs.length at this; omega
    have hlt : ∀ n, n < 2 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; omega
    exact lt_of_le_of_lt (le_trans h1 hW_ge_xs) (hlt _)
  have hloop := fixedLoop_foldl_finRange_inv
    (fun s => s.length = 2 * (parseW_u xs).length)
    (fun s => (binVal (padFalse (parseW_u xs) s), binVal (dropUnary (parseW_u xs) s)))
    (argminStepBits xs i_u)
    (replicateFalse (parseW_u xs ++ parseW_u xs))
    (fun (st : ℕ × ℕ) (idx : Fin l.length) =>
      let a := l[idx.val]
      let sc := scoreFP (tFun a)
      if idx.val = 0 ∨ sc < st.1 then (sc, a.val) else st)
    (0, 0)
    (by simp [replicateFalse]; omega)
    (by
      rw [Prod.mk.injEq]
      constructor
      · rw [padFalse, replicateFalse, ← List.replicate_add, List.take_replicate, binVal_replicate_false]
      · rw [dropUnary_eq, replicateFalse, List.drop_replicate, binVal_replicate_false])
    (fun idx_u acc _ hlen => argminStepBits_length xs i_u idx_u acc hlen)
    (fun idx_u acc hidx _hlen => by
      unfold argminStepBits; dsimp only
      have hidx' : idx_u.length < (l.map Fin.val).length := by simp [hidx]
      have haBin : nthNatInList (nthNatListStream (parseNextTStream xs) i_u) idx_u =
          natToBin (l[idx_u.length]'hidx).val := by
        rw [htList_eq', nthNatInList_encodeList (l.map Fin.val) restT idx_u hidx']
        simp
      have ha_u_len : (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val)).length =
          (l[idx_u.length]'hidx).val := by
        rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin, hm]; exact le_of_lt (l[idx_u.length]'hidx).isLt),
          binVal_natToBin]
      have hp_u_len : (argmaxNextPBits xs (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val))).length =
          (tFun (l[idx_u.length]'hidx)).val := by
        have h := hargmax_eval
          (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val))
          (by rw [ha_u_len]; exact (l[idx_u.length]'hidx).isLt)
        have hfin : (⟨(binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val)).length,
            by rw [ha_u_len]; exact (l[idx_u.length]'hidx).isLt⟩ : Fin inp.m) = l[idx_u.length]'hidx := by
          ext; exact ha_u_len
        rw [hfin] at h; exact h
      have hsc_val : binVal (evalActionScoreBits xs (argmaxNextPBits xs
          (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val)))) =
          scoreFP (tFun (l[idx_u.length]'hidx)) := by
        have h := hscore_eval
          (argmaxNextPBits xs (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val)))
          (by rw [hp_u_len]; exact (tFun (l[idx_u.length]'hidx)).isLt)
        have hfin : (⟨(argmaxNextPBits xs (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val))).length,
            by rw [hp_u_len]; exact (tFun (l[idx_u.length]'hidx)).isLt⟩ : Fin inp.r) = tFun (l[idx_u.length]'hidx) := by
          ext; exact hp_u_len
        rw [hfin] at h; exact h
      have hpad_a : binVal (padFalse (parseW_u xs) (natToBin (l[idx_u.length]'hidx).val)) =
          (l[idx_u.length]'hidx).val := by
        rw [padFalse_val_of_lt (by rw [binVal_natToBin]; exact lt_trans (l[idx_u.length]'hidx).isLt hm_lt_W),
          binVal_natToBin]
      rw [haBin]
      have hisFirst : bitIf (isNonEmpty idx_u) [] [true] = if idx_u.length = 0 then [true] else [] := by
        cases idx_u <;> simp [isNonEmpty, bitIf]
      have hbetter : ltBits (parseW_u xs)
          (evalActionScoreBits xs (argmaxNextPBits xs (binToUnaryCapped (parseM_u xs) (natToBin (l[idx_u.length]'hidx).val))))
          (padFalse (parseW_u xs) acc) =
          if scoreFP (tFun (l[idx_u.length]'hidx)) < binVal (padFalse (parseW_u xs) acc) then [true] else [] := by
        rw [ltBits_eq, List.take_of_length_le (le_of_eq (evalActionScoreBits_length _ _)),
          List.take_of_length_le (le_of_eq (padFalse_length _ _)), hsc_val]
      rw [hisFirst, hbetter]
      by_cases h0 : idx_u.length = 0
      · simp only [h0, ↓reduceIte, bitIf_true, true_or]
        simp only [h0] at hsc_val hpad_a
        rw [padFalse_append_left (evalActionScoreBits_length _ _),
          dropUnary_append_left (evalActionScoreBits_length _ _), hsc_val, hpad_a]
      · simp only [h0, ↓reduceIte, bitIf_false, false_or]
        by_cases hlt : scoreFP (tFun (l[idx_u.length]'hidx)) < binVal (padFalse (parseW_u xs) acc)
        · simp only [hlt, ↓reduceIte, bitIf_true]
          rw [padFalse_append_left (evalActionScoreBits_length _ _),
            dropUnary_append_left (evalActionScoreBits_length _ _), hsc_val, hpad_a]
        · simp only [hlt, ↓reduceIte, bitIf_false])
    (decodeListLenUnary (nthNatListStream (parseNextTStream xs) i_u)) hlen_u
  have hst_snd : binVal (dropUnary (parseW_u xs) (fixedLoop (argminStepBits xs i_u)
      (replicateFalse (parseW_u xs ++ parseW_u xs))
      (decodeListLenUnary (nthNatListStream (parseNextTStream xs) i_u)))) =
      (argminNatFin (inp.game.nextT i) (inp.game.nextT_nonempty i) (fun a => scoreFP (tFun a))).val.val := by
    have h1 := congrArg Prod.snd hloop.2
    dsimp only at h1
    rw [h1]
    exact foldl_strict_argmin_eq (inp.game.nextT i) (inp.game.nextT_nonempty i) (fun a => scoreFP (tFun a))
  rw [binToUnaryCapped_eq_val (by
    rw [hst_snd, hm]
    exact le_of_lt (argminNatFin (inp.game.nextT i) (inp.game.nextT_nonempty i) (fun a => scoreFP (tFun a))).val.isLt),
    hst_snd]

/-- Entry `(i, j)` of the optimal round matrix `M = G.roundMatrix s* t*` as `natToBin (M i j)`. -/
def roundMatrixEntryBits (xs i_u j_u : List Bool) : List Bool :=
  let a_u := argminNextTBits xs i_u
  let p_u := argmaxNextPBits xs a_u
  nthEntryInMatrix (parseWeightStream xs) p_u j_u

theorem roundMatrixEntryBits_bitPoly {m : ℕ} {xs i_u j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) (hj : BitPoly j_u) :
    BitPoly (fun v => roundMatrixEntryBits (xs v) (i_u v) (j_u v)) := by
  unfold roundMatrixEntryBits; dsimp only
  have ha := argminNextTBits_bitPoly hxs hi
  have hp := argmaxNextPBits_bitPoly hxs ha
  exact nthEntryInMatrix_bitPoly (parseWeightStream_bitPoly hxs) hp hj

theorem roundMatrixEntryBits_eq (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u j_u : List Bool) (hi : i_u.length < inp.n) (hj : j_u.length < inp.n) :
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    roundMatrixEntryBits (encodeBundledOracleInput inp) i_u j_u =
      natToBin (M ⟨i_u.length, hi⟩ ⟨j_u.length, hj⟩) := by
  intro sol M
  dsimp only [roundMatrixEntryBits]
  set xs := encodeBundledOracleInput inp
  let b := canonicalBitWidth inp.game
  let k := canonicalDyadicK inp.game
  let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k b) (inp.oracleVec j)
  let scoreFP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k b p
  let tFun : Fin inp.m → Fin inp.r := fun a => (argmaxNatFin (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreFP).val
  have ha_len : (argminNextTBits xs i_u).length =
      (argminNatFin (inp.game.nextT ⟨i_u.length, hi⟩) (inp.game.nextT_nonempty _) (fun a => scoreFP (tFun a))).val.val :=
    argminNextTBits_length inp hval i_u hi
  set a_u := argminNextTBits xs i_u
  have ha_lt : a_u.length < inp.m := by
    rw [ha_len]; exact (argminNatFin _ _ _).val.isLt
  have hp_len : (argmaxNextPBits xs a_u).length =
      (argmaxNatFin (inp.game.nextP ⟨a_u.length, ha_lt⟩) (inp.game.nextP_nonempty _) scoreFP).val.val :=
    argmaxNextPBits_length inp hval a_u ha_lt
  set p_u := argmaxNextPBits xs a_u
  have hp_lt : p_u.length < inp.r := by
    rw [hp_len]; exact (argmaxNatFin _ _ _).val.isLt
  rw [weight_entry_bits inp p_u j_u hp_lt hj]
  congr 1
  have ha_fin : (⟨a_u.length, ha_lt⟩ : Fin inp.m) =
      (argminNatFin (inp.game.nextT ⟨i_u.length, hi⟩) (inp.game.nextT_nonempty _) (fun a => scoreFP (tFun a))).val := by
    ext; exact ha_len
  have hp_fin : (⟨p_u.length, hp_lt⟩ : Fin inp.r) =
      (argmaxNatFin (inp.game.nextP ⟨a_u.length, ha_lt⟩) (inp.game.nextP_nonempty _) scoreFP).val := by
    ext; exact hp_len
  rw [hp_fin, ha_fin]; rfl

end BitPolyGreedyBits
end TM2
end EntropyGames
