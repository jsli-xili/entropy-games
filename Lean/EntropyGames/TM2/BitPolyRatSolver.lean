import EntropyGames.TM2.BitStackSpace
import EntropyGames.TM2.BitPolyThreshold
import EntropyGames.TM2.BitPolySolver
import EntropyGames.RatGame

/-!
# End-to-End Rational-Weight Entropy-Game Solver with Threshold Decision in `TM2OutputsInTimeSpace`

This file closes the final machine-level gap to Theorem 1 of *Entropy Games in Polynomial Time*
by building a **single** concrete `FiniteAlphabetMachine` (`Turing.FinTM2`) with simultaneous
polynomial bit-time AND polynomial peak total stack space (`TM2OutputsInTimeSpace`) that:

1. Accepts a self-delimiting binary encoding of an arbitrary **rational-weight** entropy game
   `R : RatGame (Fin n) (Fin m) (Fin r)`, a contraction-oracle vector `oracleVec : Fin n → ℚ`
   for `R.toIntGame`, and an arbitrary rational threshold `q : ℚ`;
2. Computes the exact common denominator `K = R.commonDenom` and scales `R` to `R.toIntGame`
   entirely at the bit level in `BitPoly`;
3. Runs `entropyGameSolverBits` to recover optimal positional strategies `(s*, t*)` (optimal
   against ALL history-dependent opponents in the rational-weight game `R`) and exact monic
   integer characteristic polynomials `p_i(x)` of degree `≤ n` for `K * v_i`;
4. Runs `compareStateRadiusRatBits` for every state `i : Fin n` to decide `< / = / >` between
   the true rational-game value `v_i = stateRadius M i / K` and the rational threshold `q`.
-/

namespace EntropyGames
namespace TM2
namespace BitPolyRatSolver

open scoped BigOperators
open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.TM2.BitPolyInputParse
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadicBits
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyGreedyBits
open EntropyGames.TM2.BitPolyThreshold
open EntropyGames.TM2.BitPolySolver
open EntropyGames.TM2.BitStackTM

set_option autoImplicit false

/-! ## 1. Bundled Rational-Game Input & Full Solution Encodings -/

/-- Bundled binary-encoded rational-weight entropy-game instance paired with a contraction-oracle
answer for its cleared-denominator integer game `game.toIntGame` and a rational threshold `q`. -/
structure BundledRatOracleInput where
  n : ℕ
  m : ℕ
  r : ℕ
  game : RatGame (Fin n) (Fin m) (Fin r)
  oracleVec : Fin n → ℚ
  threshold : ℚ

/-- Corresponding integer-weight bundled input obtained by clearing denominators via `commonDenom`. -/
def BundledRatOracleInput.toIntInput (inp : BundledRatOracleInput) : BundledOracleInput :=
  ⟨inp.n, inp.m, inp.r, inp.game.toIntGame, inp.oracleVec⟩

/-- Explicit self-delimiting binary encoding of a `BundledRatOracleInput` over `Bool`. -/
def encodeBundledRatOracleInput (inp : BundledRatOracleInput) : List Bool :=
  encodeRatGame inp.game ++
  encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec) ++
  encodeRat inp.threshold

/-- Explicit self-delimiting binary encoding of the complete rational-game solution:
optimal positional policies `(s*, t*)`, exact monic integer characteristic polynomials for
`K * v_i`, and exact `< / = / >` threshold comparison outcomes for every initial state `i`. -/
def encodeRatFullSolution {n m r : ℕ} {G : Game (Fin n) (Fin m) (Fin r)}
    (sol : ExactGameSolution G) (ord : Fin n → Ordering) : List Bool :=
  encodeExactSolution sol ++
  encodeList BitPolyThreshold.encodeOrdering ((List.finRange n).map ord)

/-! ## 2. Bit-Level Stream Parsers for `encodeBundledRatOracleInput` -/

/-- Skip a prefix-encoded `List ℚ` from `xs`. -/
def skipRatList (xs : List Bool) : List Bool :=
  skipRats (decodeListLenUnary xs) (decodePrefixNatRest xs)

theorem skipRatList_length_le (xs : List Bool) : (skipRatList xs).length ≤ xs.length := by
  unfold skipRatList
  exact le_trans (skipRats_length_le _ _) (decodePrefixNatRest_length_le xs)

theorem skipRatList_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => skipRatList (xs v)) :=
  skipRats_bitPoly (decodeListLenUnary_bitPoly hxs) (BitPoly.decodePrefixNatRest hxs)

theorem skipRatList_encodeList (qs : List ℚ) (rest : List Bool) :
    skipRatList (EntropyGames.encodeList EntropyGames.encodeRat qs ++ rest) = rest := by
  unfold skipRatList
  have hlen := decodeListLenUnary_encodeList (enc := EntropyGames.encodeRat)
    (fun q => by unfold encodeRat encodeInt; simp) qs rest
  have hrest : decodePrefixNatRest (EntropyGames.encodeList EntropyGames.encodeRat qs ++ rest) =
      qs.flatMap EntropyGames.encodeRat ++ rest := by
    unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]
  rw [hrest, skipRats_flatMap_encodeRat qs rest _ (le_of_eq hlen), hlen,
    List.drop_length, List.flatMap_nil, List.nil_append]

/-- Skip `k_u.length` prefix-encoded `List ℚ` streams. -/
def skipRatLists (k_u xs : List Bool) : List Bool :=
  fixedLoop (fun _ acc => skipRatList acc) xs k_u

theorem skipRatLists_length_le (k_u xs : List Bool) : (skipRatLists k_u xs).length ≤ xs.length := by
  induction k_u with
  | nil => simp [skipRatLists, fixedLoop]
  | cons _ ks ih =>
    simp only [skipRatLists, fixedLoop] at ih ⊢
    exact le_trans (skipRatList_length_le _) ih

theorem skipRatLists_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => skipRatLists (v 0) (v 1)) := by
  refine (BitPoly.fixedLoop 1 1
    (clock := fun v : Fin 2 → List Bool => v 0)
    (init := fun v : Fin 2 → List Bool => v 1)
    (step := fun u : Fin 4 → List Bool => skipRatList (u 1))
    (BitPoly.proj 0) (BitPoly.proj 1)
    (skipRatList_bitPoly (BitPoly.proj 1))
    (fun c v => by
      change (skipRatLists c (v 1)).length ≤ _
      have h1 := skipRatLists_length_le c (v 1)
      have h2 := length_le_tupleLen v 1
      simp; omega)).of_eq fun _ => rfl

theorem skipRatLists_bitPoly {m : ℕ} {k_u xs : (Fin m → List Bool) → List Bool}
    (hk : BitPoly k_u) (hxs : BitPoly xs) :
    BitPoly (fun v => skipRatLists (k_u v) (xs v)) :=
  BitPoly.comp2 skipRatLists_bitPoly2 hk hxs

theorem skipRatLists_flatMap_encodeList (ls : List (List ℚ)) (rest : List Bool) (k_u : List Bool)
    (hk : k_u.length ≤ ls.length) :
    skipRatLists k_u (ls.flatMap (EntropyGames.encodeList EntropyGames.encodeRat) ++ rest) =
      (ls.drop k_u.length).flatMap (EntropyGames.encodeList EntropyGames.encodeRat) ++ rest := by
  induction k_u with
  | nil => simp [skipRatLists, fixedLoop]
  | cons _ ks ih =>
    simp only [List.length_cons] at hk ⊢
    simp only [skipRatLists, fixedLoop] at ih ⊢
    rw [ih (Nat.le_of_succ_le hk)]
    have hne : ls.drop ks.length ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    obtain ⟨row, tl, hdrop⟩ : ∃ row tl, ls.drop ks.length = row :: tl := List.exists_cons_of_ne_nil hne
    have hdrop1 : ls.drop (ks.length + 1) = tl := by rw [← List.tail_drop, hdrop]; rfl
    rw [hdrop, hdrop1, List.flatMap_cons, List.append_assoc, skipRatList_encodeList]

/-- Skip a prefix-encoded `List (List ℚ)` stream. -/
def skipRatListList (xs : List Bool) : List Bool :=
  skipRatLists (decodeListLenUnary xs) (decodePrefixNatRest xs)

theorem skipRatListList_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => skipRatListList (xs v)) :=
  skipRatLists_bitPoly (decodeListLenUnary_bitPoly hxs) (BitPoly.decodePrefixNatRest hxs)

theorem skipRatListList_encodeList (ls : List (List ℚ)) (rest : List Bool) :
    skipRatListList (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) = rest := by
  unfold skipRatListList
  have hlen := decodeListLenUnary_encodeList (enc := EntropyGames.encodeList EntropyGames.encodeRat)
    (fun l => by unfold encodeList; simp; have := encodeNat_length_ge_two l.length; omega) ls rest
  have hrest : decodePrefixNatRest (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) =
      ls.flatMap (EntropyGames.encodeList EntropyGames.encodeRat) ++ rest := by
    conv_lhs => unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]; rfl
  rw [hrest, skipRatLists_flatMap_encodeList ls rest _ (le_of_eq hlen), hlen,
    List.drop_length, List.flatMap_nil, List.nil_append]

/-- Extract the `p_u.length`-th row stream from an encoded `List (List ℚ)`. -/
def nthRatListStream (xs p_u : List Bool) : List Bool :=
  skipRatLists p_u (decodePrefixNatRest xs)

theorem nthRatListStream_bitPoly {m : ℕ} {xs p_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) :
    BitPoly (fun v => nthRatListStream (xs v) (p_u v)) :=
  skipRatLists_bitPoly hp (BitPoly.decodePrefixNatRest hxs)

theorem nthRatListStream_encodeList (ls : List (List ℚ)) (rest : List Bool) (p_u : List Bool)
    (hp : p_u.length < ls.length) :
    nthRatListStream (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) p_u =
      EntropyGames.encodeList EntropyGames.encodeRat (ls[p_u.length]'hp) ++
        ((ls.drop (p_u.length + 1)).flatMap (EntropyGames.encodeList EntropyGames.encodeRat) ++ rest) := by
  unfold nthRatListStream
  have hrest : decodePrefixNatRest (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) =
      ls.flatMap (EntropyGames.encodeList EntropyGames.encodeRat) ++ rest := by
    conv_lhs => unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]; rfl
  rw [hrest, skipRatLists_flatMap_encodeList ls rest p_u (Nat.le_of_lt hp),
    List.drop_eq_getElem_cons hp, List.flatMap_cons, List.append_assoc]

/-- Numerator magnitude (little-endian binary) of entry `(p_u, j_u)` in an encoded `List (List ℚ)`. -/
def nthRatNumInMatrix (xs p_u j_u : List Bool) : List Bool :=
  nthRatNumInList (nthRatListStream xs p_u) j_u

/-- Denominator (little-endian binary) of entry `(p_u, j_u)` in an encoded `List (List ℚ)`. -/
def nthRatDenInMatrix (xs p_u j_u : List Bool) : List Bool :=
  nthRatDenInList (nthRatListStream xs p_u) j_u

theorem nthRatNumInMatrix_bitPoly {m : ℕ} {xs p_u j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) (hj : BitPoly j_u) :
    BitPoly (fun v => nthRatNumInMatrix (xs v) (p_u v) (j_u v)) :=
  nthRatNumInList_bitPoly (nthRatListStream_bitPoly hxs hp) hj

theorem nthRatDenInMatrix_bitPoly {m : ℕ} {xs p_u j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) (hj : BitPoly j_u) :
    BitPoly (fun v => nthRatDenInMatrix (xs v) (p_u v) (j_u v)) :=
  nthRatDenInList_bitPoly (nthRatListStream_bitPoly hxs hp) hj

theorem nthRatNumInMatrix_encodeList (ls : List (List ℚ)) (rest : List Bool) (p_u j_u : List Bool)
    (hp : p_u.length < ls.length) (hj : j_u.length < (ls[p_u.length]'hp).length) :
    nthRatNumInMatrix (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) p_u j_u =
      natToBin ((ls[p_u.length]'hp)[j_u.length]'hj).num.natAbs := by
  unfold nthRatNumInMatrix
  rw [nthRatListStream_encodeList ls rest p_u hp, nthRatNumInList_encodeList]

theorem nthRatDenInMatrix_encodeList (ls : List (List ℚ)) (rest : List Bool) (p_u j_u : List Bool)
    (hp : p_u.length < ls.length) (hj : j_u.length < (ls[p_u.length]'hp).length) :
    nthRatDenInMatrix (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat) ls ++ rest) p_u j_u =
      natToBin ((ls[p_u.length]'hp)[j_u.length]'hj).den := by
  unfold nthRatDenInMatrix
  rw [nthRatListStream_encodeList ls rest p_u hp, nthRatDenInList_encodeList]

/-- Stream starting at the oracle vector in `encodeBundledRatOracleInput`. -/
def parseRatOracleStream (xs : List Bool) : List Bool :=
  skipRatListList (parseWeightStream xs)

/-- Stream starting at the rational threshold `q` in `encodeBundledRatOracleInput`. -/
def parseRatThreshStream (xs : List Bool) : List Bool :=
  skipRatList (parseRatOracleStream xs)

/-- Prefix of `encodeRatGame` before the weight matrix (`n, m, r, nextTLists, nextPLists`). -/
def parseRatPrefixBits (xs : List Bool) : List Bool :=
  xs.take (dropUnary (parseWeightStream xs) xs).length

/-- Exact slice `encodeList encodeRat oracleVec` inside `encodeBundledRatOracleInput`. -/
def parseRatOracleBits (xs : List Bool) : List Bool :=
  let o := parseRatOracleStream xs
  o.take (dropUnary (parseRatThreshStream xs) o).length

/-- Sign bit of threshold `q`: `[true]` iff `q < 0`, else `[]`. -/
def parseThreshNeg (xs : List Bool) : List Bool :=
  bitIf (parseRatThreshStream xs) [true] []

/-- Little-endian binary numerator magnitude of threshold `q`. -/
def parseThreshNum (xs : List Bool) : List Bool :=
  decodePrefixNatVal (parseRatThreshStream xs).tail

/-- Little-endian binary denominator of threshold `q`. -/
def parseThreshDen (xs : List Bool) : List Bool :=
  decodePrefixNatVal (decodePrefixNatRest (parseRatThreshStream xs).tail)

theorem parseRatOracleStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseRatOracleStream (xs v)) :=
  skipRatListList_bitPoly (parseWeightStream_bitPoly hxs)

theorem parseRatThreshStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseRatThreshStream (xs v)) :=
  skipRatList_bitPoly (parseRatOracleStream_bitPoly hxs)

theorem parseRatPrefixBits_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseRatPrefixBits (xs v)) :=
  BitPoly.take (dropUnary_bitPoly (parseWeightStream_bitPoly hxs) hxs) hxs

theorem parseRatOracleBits_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseRatOracleBits (xs v)) :=
  BitPoly.take (dropUnary_bitPoly (parseRatThreshStream_bitPoly hxs) (parseRatOracleStream_bitPoly hxs))
    (parseRatOracleStream_bitPoly hxs)

theorem parseThreshNeg_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseThreshNeg (xs v)) :=
  BitPoly.bitIf (parseRatThreshStream_bitPoly hxs) (BitPoly.const [true]) (BitPoly.const [])

theorem parseThreshNum_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseThreshNum (xs v)) :=
  BitPoly.decodePrefixNatVal (BitPoly.tail (parseRatThreshStream_bitPoly hxs))

theorem parseThreshDen_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseThreshDen (xs v)) :=
  BitPoly.decodePrefixNatVal (BitPoly.decodePrefixNatRest (BitPoly.tail (parseRatThreshStream_bitPoly hxs)))

/-! ### Exact Parsing Correctness on `encodeBundledRatOracleInput` -/

private lemma list_len_le_encodeList_length {α : Type*} (enc : α → List Bool)
    (hge : ∀ x, 1 ≤ (enc x).length) (l : List α) :
    l.length ≤ (encodeList enc l).length := by
  have hflat : l.length ≤ (l.flatMap enc).length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have := hge a; omega
  unfold encodeList; simp only [List.length_append]; omega

private lemma ratGame_dims_le_size {n m r : ℕ} (G : RatGame (Fin n) (Fin m) (Fin r)) :
    n ≤ explicitRatGameSize G ∧ m ≤ explicitRatGameSize G ∧ r ≤ explicitRatGameSize G := by
  unfold explicitRatGameSize encodeRatGame
  simp only [List.length_append]
  have h1 := list_len_le_encodeList_length (encodeList encodeNat)
    (fun x => by unfold encodeList; simp; have := encodeNat_length_ge_two x.length; omega)
    ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val)
  have h2 := list_len_le_encodeList_length (encodeList encodeNat)
    (fun x => by unfold encodeList; simp; have := encodeNat_length_ge_two x.length; omega)
    ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val)
  have h3 := list_len_le_encodeList_length (encodeList encodeRat)
    (fun x => by unfold encodeList; simp; have := encodeNat_length_ge_two x.length; omega)
    ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j)
  simp only [List.length_map, List.length_finRange] at h1 h2 h3
  omega

theorem parseBundledRat_streams (inp : BundledRatOracleInput) :
    let xs := encodeBundledRatOracleInput inp
    let nextTLists := (List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val
    let nextPLists := (List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val
    let ratWeightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
    let oracleList := (List.finRange inp.n).map inp.oracleVec
    let prefixBits := encodeNat inp.n ++ encodeNat inp.m ++ encodeNat inp.r ++
      encodeList (encodeList encodeNat) nextTLists ++ encodeList (encodeList encodeNat) nextPLists
    (parseN_u xs).length = inp.n ∧
    (parseM_u xs).length = inp.m ∧
    (parseR_u xs).length = inp.r ∧
    parseWeightStream xs =
      encodeList (encodeList encodeRat) ratWeightRows ++
        encodeList encodeRat oracleList ++ encodeRat inp.threshold ∧
    parseRatOracleStream xs = encodeList encodeRat oracleList ++ encodeRat inp.threshold ∧
    parseRatThreshStream xs = encodeRat inp.threshold ∧
    parseRatPrefixBits xs = prefixBits ∧
    parseRatOracleBits xs = encodeList encodeRat oracleList ∧
    parseThreshNeg xs = (if inp.threshold < 0 then [true] else []) ∧
    binVal (parseThreshNum xs) = inp.threshold.num.natAbs ∧
    binVal (parseThreshDen xs) = inp.threshold.den := by
  set xs := encodeBundledRatOracleInput inp
  set nextTLists := (List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val
  set nextPLists := (List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val
  set ratWeightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
  set oracleList := (List.finRange inp.n).map inp.oracleVec
  set prefixBits := encodeNat inp.n ++ encodeNat inp.m ++ encodeNat inp.r ++
    encodeList (encodeList encodeNat) nextTLists ++ encodeList (encodeList encodeNat) nextPLists
  have hdims := ratGame_dims_le_size inp.game
  have hxs_ge : explicitRatGameSize inp.game ≤ xs.length := by
    simp only [xs, encodeBundledRatOracleInput, explicitRatGameSize, List.length_append]; omega
  have hxs_eq : xs = encodeNat inp.n ++ (encodeNat inp.m ++ (encodeNat inp.r ++
      (encodeList (encodeList encodeNat) nextTLists ++
        (encodeList (encodeList encodeNat) nextPLists ++
          (encodeList (encodeList encodeRat) ratWeightRows ++
            (encodeList encodeRat oracleList ++ encodeRat inp.threshold)))))) := by
    simp only [xs, encodeBundledRatOracleInput, encodeRatGame, List.append_assoc]; rfl
  have hr1 : parseR1 xs = encodeNat inp.m ++ (encodeNat inp.r ++
      (encodeList (encodeList encodeNat) nextTLists ++
        (encodeList (encodeList encodeNat) nextPLists ++
          (encodeList (encodeList encodeRat) ratWeightRows ++
            (encodeList encodeRat oracleList ++ encodeRat inp.threshold))))) := by
    unfold parseR1; rw [hxs_eq, decodePrefixNatRest_encodeNat_append]
  have hr2 : parseR2 xs = encodeNat inp.r ++
      (encodeList (encodeList encodeNat) nextTLists ++
        (encodeList (encodeList encodeNat) nextPLists ++
          (encodeList (encodeList encodeRat) ratWeightRows ++
            (encodeList encodeRat oracleList ++ encodeRat inp.threshold)))) := by
    unfold parseR2; rw [hr1, decodePrefixNatRest_encodeNat_append]
  have hn : (parseN_u xs).length = inp.n := by
    have hval : decodePrefixNatVal xs = natToBin inp.n := by
      rw [hxs_eq, decodePrefixNatVal_encodeNat_append]
    unfold parseN_u; rw [hval]
    rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  have hm : (parseM_u xs).length = inp.m := by
    unfold parseM_u; rw [hr1, decodePrefixNatVal_encodeNat_append]
    rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  have hr : (parseR_u xs).length = inp.r := by
    unfold parseR_u; rw [hr2, decodePrefixNatVal_encodeNat_append]
    rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  have hnextT : parseNextTStream xs =
      encodeList (encodeList encodeNat) nextTLists ++
        (encodeList (encodeList encodeNat) nextPLists ++
          (encodeList (encodeList encodeRat) ratWeightRows ++
            (encodeList encodeRat oracleList ++ encodeRat inp.threshold))) := by
    unfold parseNextTStream; rw [hr2, decodePrefixNatRest_encodeNat_append]
  have hnextP : parseNextPStream xs =
      encodeList (encodeList encodeNat) nextPLists ++
        (encodeList (encodeList encodeRat) ratWeightRows ++
          (encodeList encodeRat oracleList ++ encodeRat inp.threshold)) := by
    unfold parseNextPStream; rw [hnextT, skipNatListList_encodeList]
  have hW : parseWeightStream xs =
      encodeList (encodeList encodeRat) ratWeightRows ++
        encodeList encodeRat oracleList ++ encodeRat inp.threshold := by
    unfold parseWeightStream; rw [hnextP, skipNatListList_encodeList, List.append_assoc]
  have hO : parseRatOracleStream xs =
      encodeList encodeRat oracleList ++ encodeRat inp.threshold := by
    unfold parseRatOracleStream; rw [hW, List.append_assoc, skipRatListList_encodeList]
  have hQ : parseRatThreshStream xs = encodeRat inp.threshold := by
    unfold parseRatThreshStream; rw [hO, skipRatList_encodeList]
  have hPref : parseRatPrefixBits xs = prefixBits := by
    unfold parseRatPrefixBits
    have hsplit : xs = prefixBits ++ parseWeightStream xs := by
      rw [hW]; simp only [xs, prefixBits, encodeBundledRatOracleInput, encodeRatGame, List.append_assoc]; rfl
    have hlen_xs : xs.length = prefixBits.length + (parseWeightStream xs).length := by
      conv_lhs => rw [hsplit]
      exact List.length_append
    have hlen : (dropUnary (parseWeightStream xs) xs).length = prefixBits.length := by
      rw [dropUnary_eq, List.length_drop, hlen_xs]; omega
    rw [hlen, hsplit, List.take_left]
  have hOBits : parseRatOracleBits xs = encodeList encodeRat oracleList := by
    unfold parseRatOracleBits
    dsimp only
    rw [hO, hQ]
    have hlen : (dropUnary (encodeRat inp.threshold) (encodeList encodeRat oracleList ++ encodeRat inp.threshold)).length =
        (encodeList encodeRat oracleList).length := by
      rw [dropUnary_eq, List.length_drop, List.length_append]; omega
    rw [hlen, List.take_left]
  have hQneg : parseThreshNeg xs = (if inp.threshold < 0 then [true] else []) := by
    unfold parseThreshNeg
    rw [hQ]
    unfold encodeRat encodeInt
    have hlt_iff : inp.threshold.num < 0 ↔ inp.threshold < 0 := Rat.num_neg
    by_cases h : inp.threshold < 0
    · have hn' : inp.threshold.num < 0 := hlt_iff.mpr h
      simp [h, hn', bitIf]
    · have hn' : ¬(inp.threshold.num < 0) := fun hc => h (hlt_iff.mp hc)
      simp [h, hn', bitIf]
  have hQnum : binVal (parseThreshNum xs) = inp.threshold.num.natAbs := by
    unfold parseThreshNum; rw [hQ]
    unfold encodeRat encodeInt
    by_cases h : inp.threshold.num < 0 <;>
      simp [h, decodePrefixNatVal_encodeNat_append, binVal_natToBin]
  have hQden : binVal (parseThreshDen xs) = inp.threshold.den := by
    unfold parseThreshDen; rw [hQ]
    unfold encodeRat encodeInt
    by_cases h : inp.threshold.num < 0 <;>
      · simp only [h, List.cons_append, List.tail_cons, decodePrefixNatRest_encodeNat_append]
        rw [← List.append_nil (encodeNat inp.threshold.den), decodePrefixNatVal_encodeNat_append, binVal_natToBin]
  exact ⟨hn, hm, hr, hW, hO, hQ, hPref, hOBits, hQneg, hQnum, hQden⟩

/-! ## 3. Bit-Level Denominator Clearing (`RatGame → IntGame`) in `BitPoly` -/

/-- Working width `2 * xs.length + 1` large enough to hold `R.commonDenom` and every scaled
integer weight `R.toIntGame.weight p j`. -/
def wScale (xs : List Bool) : List Bool := xs ++ xs ++ [true]

theorem wScale_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => wScale (xs v)) :=
  BitPoly.append (BitPoly.append hxs hxs) (BitPoly.const [true])

/-- Multiply `acc` by the denominators of row `p_u` (`j = 0, ..., n - 1`) at width `w`. -/
def ratCommonDenomRowBits (ws w n_u p_u acc : List Bool) : List Bool :=
  fixedLoop (fun j_u a => padFalse w (mulBits w a (padFalse w (nthRatDenInMatrix ws p_u j_u)))) acc n_u

theorem ratCommonDenomRowBits_length (ws w n_u p_u acc : List Bool) (hacc : acc.length = w.length) :
    (ratCommonDenomRowBits ws w n_u p_u acc).length = w.length := by
  cases n_u with
  | nil => simpa [ratCommonDenomRowBits, fixedLoop] using hacc
  | cons _ _ => simp [ratCommonDenomRowBits, fixedLoop, padFalse_length]

theorem ratCommonDenomRowBits_bitPoly5 :
    BitPoly (fun v : Fin 5 → List Bool => ratCommonDenomRowBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hstep : BitPoly (fun u : Fin 7 → List Bool =>
      padFalse (u 3) (mulBits (u 3) (u 1) (padFalse (u 3) (nthRatDenInMatrix (u 2) (u 5) (u 0))))) :=
    BitPoly.padFalse (BitPoly.proj 3)
      (BitPoly.mulBits (BitPoly.proj 3) (BitPoly.proj 1)
        (BitPoly.padFalse (BitPoly.proj 3)
          (nthRatDenInMatrix_bitPoly (BitPoly.proj 2) (BitPoly.proj 5) (BitPoly.proj 0))))
  refine (BitPoly.fixedLoop 2 2
    (clock := fun v : Fin 5 → List Bool => v 2)
    (init := fun v : Fin 5 → List Bool => v 4)
    (step := fun u : Fin 7 → List Bool =>
      padFalse (u 3) (mulBits (u 3) (u 1) (padFalse (u 3) (nthRatDenInMatrix (u 2) (u 5) (u 0)))))
    (BitPoly.proj 2) (BitPoly.proj 4) hstep
    (fun c v => by
      cases c with
      | nil =>
        simp only [fixedLoop, List.length_nil]
        have h4 := length_le_tupleLen v 4
        set T := 0 + tupleLen v + 1
        have hT : T ≤ T ^ 2 := by nlinarith
        omega
      | cons _ cs =>
        simp only [fixedLoop, padFalse_length, List.length_cons]
        change (v 1).length ≤ _
        have h1 := length_le_tupleLen v 1
        set T := cs.length + 1 + tupleLen v + 1
        have hT : T ≤ T ^ 2 := by nlinarith
        omega)).of_eq fun _ => rfl

/-- Bit-level computation of `R.commonDenom = ∏ p, ∏ j, (R.weight p j).den` at width `wScale xs`. -/
def ratCommonDenomBits (xs : List Bool) : List Bool :=
  fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream xs) (wScale xs) (parseN_u xs) p_u acc)
    (padFalse (wScale xs) [true]) (parseR_u xs)

theorem ratCommonDenomBits_length (xs : List Bool) :
    (ratCommonDenomBits xs).length = (wScale xs).length := by
  unfold ratCommonDenomBits
  cases h : parseR_u xs with
  | nil => simp [fixedLoop, padFalse_length]
  | cons _ ps =>
    simp only [fixedLoop]
    exact ratCommonDenomRowBits_length _ _ _ _ _ (by
      clear h
      induction ps with
      | nil => simp [fixedLoop, padFalse_length]
      | cons _ ps' ih => simp only [fixedLoop]; exact ratCommonDenomRowBits_length _ _ _ _ _ ih)

theorem ratCommonDenomBits_bitPoly1 :
    BitPoly (fun v : Fin 1 → List Bool => ratCommonDenomBits (v 0)) := by
  have hstep : BitPoly (fun u : Fin 3 → List Bool =>
      ratCommonDenomRowBits (parseWeightStream (u 2)) (wScale (u 2)) (parseN_u (u 2)) (u 0) (u 1)) :=
    BitPoly.comp (hs := fun j : Fin 5 => match j with
        | 0 => fun u => parseWeightStream (u 2)
        | 1 => fun u => wScale (u 2)
        | 2 => fun u => parseN_u (u 2)
        | 3 => fun u => u 0
        | 4 => fun u => u 1)
      ratCommonDenomRowBits_bitPoly5
      (fun j => by
        fin_cases j
        · exact parseWeightStream_bitPoly (BitPoly.proj 2)
        · exact wScale_bitPoly (BitPoly.proj 2)
        · exact parseN_u_bitPoly (BitPoly.proj 2)
        · exact BitPoly.proj 0
        · exact BitPoly.proj 1)
  refine (BitPoly.fixedLoop 4 2
    (clock := fun v : Fin 1 → List Bool => parseR_u (v 0))
    (init := fun v : Fin 1 → List Bool => padFalse (wScale (v 0)) [true])
    (step := fun u : Fin 3 → List Bool =>
      ratCommonDenomRowBits (parseWeightStream (u 2)) (wScale (u 2)) (parseN_u (u 2)) (u 0) (u 1))
    (parseR_u_bitPoly (BitPoly.proj 0))
    (BitPoly.padFalse (wScale_bitPoly (BitPoly.proj 0)) (BitPoly.const [true]))
    hstep
    (fun c v => by
      have hlen : (fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream (v 0)) (wScale (v 0))
          (parseN_u (v 0)) p_u acc) (padFalse (wScale (v 0)) [true]) c).length = (wScale (v 0)).length := by
        induction c with
        | nil => simp [fixedLoop, padFalse_length]
        | cons _ cs ih => simp only [fixedLoop]; exact ratCommonDenomRowBits_length _ _ _ _ _ ih
      change (fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream (v 0)) (wScale (v 0))
          (parseN_u (v 0)) p_u acc) (padFalse (wScale (v 0)) [true]) c).length ≤ _
      rw [hlen]
      have h0 := length_le_tupleLen v 0
      have hw : (wScale (v 0)).length = 2 * (v 0).length + 1 := by simp [wScale]; omega
      rw [hw]
      set T := c.length + tupleLen v + 1
      have hT : T ≤ T ^ 2 := by nlinarith
      omega)).of_eq fun _ => rfl

theorem ratCommonDenomBits_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => ratCommonDenomBits (xs v)) :=
  BitPoly.comp1 ratCommonDenomBits_bitPoly1 hxs

private lemma nat_log_add_one_le_encodeNat_length (k : ℕ) :
    Nat.log 2 k + 1 ≤ (encodeNat k).length := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [encodeNat, encodeNatBits]
    | succ n =>
      by_cases hge2 : 2 ≤ n + 1
      · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
        have hih := ih ((n + 1) / 2) hlt
        have hlog : Nat.log 2 ((n + 1) / 2) + 1 = Nat.log 2 (n + 1) := by
          have hge1 : 1 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have := Nat.log_div_base 2 (n + 1)
          omega
        unfold encodeNat at hih ⊢
        rw [encodeNatBits]
        simp only [List.cons_append, List.length_cons, List.length_append] at hih ⊢
        omega
      · have h1 : n + 1 = 1 := by omega
        rw [h1]; simp [encodeNat, encodeNatBits]

private lemma lt_two_pow_encodeNat_length (k : ℕ) : k < 2 ^ (encodeNat k).length :=
  lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) k)
    (Nat.pow_le_pow_right (by norm_num) (nat_log_add_one_le_encodeNat_length k))


/-! ### Exact Value of `ratCommonDenomBits` and Bit-Level Scaling `RatGame → IntGame` -/

private lemma rat_num_lt_two_pow_encodeRat (q : ℚ) :
    q.num.natAbs < 2 ^ (encodeRat q).length := by
  have h1 := lt_two_pow_encodeNat_length q.num.natAbs
  have hlen : (encodeNat q.num.natAbs).length ≤ (encodeRat q).length := by
    unfold encodeRat encodeInt; simp; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)

private lemma rat_den_lt_two_pow_encodeRat (q : ℚ) :
    q.den < 2 ^ (encodeRat q).length := by
  have h1 := lt_two_pow_encodeNat_length q.den
  have hlen : (encodeNat q.den).length ≤ (encodeRat q).length := by
    unfold encodeRat encodeInt; simp; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)

private lemma list_prod_den_lt_two_pow_encodeList (qs : List ℚ) :
    (qs.map Rat.den).prod < 2 ^ (encodeList encodeRat qs).length := by
  have hflat : (qs.map Rat.den).prod ≤ 2 ^ (qs.flatMap encodeRat).length := by
    induction qs with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.length_append, pow_add]
      exact Nat.mul_le_mul (le_of_lt (rat_den_lt_two_pow_encodeRat q)) ih
  unfold encodeList
  simp only [List.length_append, pow_add]
  have h2 : 2 ≤ (encodeNat qs.length).length := encodeNat_length_ge_two qs.length
  have hlt : 1 < 2 ^ (encodeNat qs.length).length := Nat.one_lt_two_pow (by omega)
  have hpos : 0 < 2 ^ (qs.flatMap encodeRat).length := Nat.two_pow_pos _
  nlinarith

private lemma list_prod_rows_den_lt_two_pow_encodeList (ls : List (List ℚ)) :
    (ls.map fun row => (row.map Rat.den).prod).prod <
      2 ^ (encodeList (encodeList encodeRat) ls).length := by
  have hflat : (ls.map fun row => (row.map Rat.den).prod).prod ≤
      2 ^ (ls.flatMap (encodeList encodeRat)).length := by
    induction ls with
    | nil => simp
    | cons row t ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.length_append, pow_add]
      exact Nat.mul_le_mul (le_of_lt (list_prod_den_lt_two_pow_encodeList row)) ih
  have hel : (encodeList (encodeList encodeRat) ls).length =
      (encodeNat ls.length).length + (ls.flatMap (encodeList encodeRat)).length := by
    rw [show encodeList (encodeList encodeRat) ls = encodeNat ls.length ++ ls.flatMap (encodeList encodeRat) from rfl,
      List.length_append]
  rw [hel, pow_add]
  have h2 : 2 ≤ (encodeNat ls.length).length := encodeNat_length_ge_two ls.length
  have hlt : 1 < 2 ^ (encodeNat ls.length).length := Nat.one_lt_two_pow (by omega)
  have hpos : 0 < 2 ^ (ls.flatMap (encodeList encodeRat)).length := Nat.two_pow_pos _
  nlinarith

private lemma prod_fin_eq_list_prod {k : ℕ} (f : Fin k → ℕ) :
    (∏ i : Fin k, f i) = ((List.finRange k).map f).prod := by
  rw [Fin.prod_univ_def]

theorem ratGame_commonDenom_lt_two_pow (inp : BundledRatOracleInput) :
    inp.game.commonDenom < 2 ^ (encodeBundledRatOracleInput inp).length := by
  unfold RatGame.commonDenom
  have hprod_eq : (∏ p : Fin inp.r, ∏ j : Fin inp.n, (inp.game.weight p j).den) =
      (((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j).map
        fun row => (row.map Rat.den).prod).prod := by
    rw [prod_fin_eq_list_prod]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro p _
    dsimp only [Function.comp_def]
    rw [List.map_map, prod_fin_eq_list_prod]
    rfl
  rw [hprod_eq]
  have h1 := list_prod_rows_den_lt_two_pow_encodeList
    ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)
  have hlen : (encodeList (encodeList encodeRat)
      ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)).length ≤
      (encodeBundledRatOracleInput inp).length := by
    unfold encodeBundledRatOracleInput encodeRatGame
    simp only [List.length_append]; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)

private lemma ratCommonDenomRowBits_val (inp : BundledRatOracleInput)
    (p_u : List Bool) (hp : p_u.length < inp.r)
    (acc : List Bool) (hacc_len : acc.length = (wScale (encodeBundledRatOracleInput inp)).length)
    (hbound : binVal acc * (∏ j : Fin inp.n, (inp.game.weight ⟨p_u.length, hp⟩ j).den) <
      2 ^ (wScale (encodeBundledRatOracleInput inp)).length) :
    ∀ (k_u : List Bool), k_u.length ≤ inp.n →
      binVal (ratCommonDenomRowBits (parseWeightStream (encodeBundledRatOracleInput inp))
        (wScale (encodeBundledRatOracleInput inp)) k_u p_u acc) =
        binVal acc * (((List.finRange inp.n).take k_u.length).map
          fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den).prod := by
  set xs := encodeBundledRatOracleInput inp
  set w := wScale xs
  set ratWeightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
  have hstreams := parseBundledRat_streams inp
  have hW : parseWeightStream xs =
      encodeList (encodeList encodeRat) ratWeightRows ++
        (encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec) ++ encodeRat inp.threshold) := by
    simpa [List.append_assoc] using hstreams.2.2.2.1
  intro k_u hk
  induction k_u with
  | nil => simp [ratCommonDenomRowBits, fixedLoop]
  | cons _ ks ih =>
    simp only [List.length_cons] at hk ⊢
    have hks_lt : ks.length < inp.n := by omega
    have hih := ih (Nat.le_of_succ_le hk)
    simp only [ratCommonDenomRowBits, fixedLoop] at hih ⊢
    have hlen_prev : (ratCommonDenomRowBits (parseWeightStream xs) w ks p_u acc).length = w.length :=
      ratCommonDenomRowBits_length _ _ _ _ _ hacc_len
    have hden_eq : nthRatDenInMatrix (parseWeightStream xs) p_u ks =
        natToBin (inp.game.weight ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩).den := by
      rw [hW]
      have hp' : p_u.length < ratWeightRows.length := by simp [ratWeightRows, hp]
      have hj' : ks.length < (ratWeightRows[p_u.length]'hp').length := by simp [ratWeightRows, hks_lt]
      rw [nthRatDenInMatrix_encodeList ratWeightRows _ p_u ks hp' hj']
      simp [ratWeightRows]
    have hden_lt_w : (inp.game.weight ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩).den < 2 ^ w.length := by
      have h1 : (inp.game.weight ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩).den ≤ inp.game.commonDenom :=
        Nat.le_of_dvd (RatGame.commonDenom_pos inp.game)
          (RatGame.den_dvd_commonDenom inp.game ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩)
      have h2 := ratGame_commonDenom_lt_two_pow inp
      have hw : xs.length ≤ w.length := by simp [w, wScale]
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hw))
    have hpad_den : binVal (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u ks)) =
        (inp.game.weight ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩).den := by
      rw [hden_eq, padFalse_val_of_lt (by rw [binVal_natToBin]; exact hden_lt_w), binVal_natToBin]
    have htake_succ : ((List.finRange inp.n).take (ks.length + 1)).map
        (fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den) =
        (((List.finRange inp.n).take ks.length).map (fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den)) ++
          [(inp.game.weight ⟨p_u.length, hp⟩ ⟨ks.length, hks_lt⟩).den] := by
      rw [List.take_succ_eq_append_getElem (by simp [hks_lt]), List.map_append, List.map_singleton]
      simp
    have hprod_le : (((List.finRange inp.n).take (ks.length + 1)).map
        (fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den)).prod ≤
        ∏ j : Fin inp.n, (inp.game.weight ⟨p_u.length, hp⟩ j).den := by
      rw [prod_fin_eq_list_prod]
      have hsplit : (List.finRange inp.n) = (List.finRange inp.n).take (ks.length + 1) ++
          (List.finRange inp.n).drop (ks.length + 1) := (List.take_append_drop _ _).symm
      conv_rhs => rw [hsplit, List.map_append, List.prod_append]
      have hpos : 1 ≤ (((List.finRange inp.n).drop (ks.length + 1)).map
          (fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den)).prod := by
        apply List.one_le_prod
        intro x hx; simp only [List.mem_map] at hx; obtain ⟨j, _, rfl⟩ := hx; exact (inp.game.weight ⟨p_u.length, hp⟩ j).pos
      exact Nat.le_mul_of_pos_right _ hpos
    have hmul_val : binVal (mulBits w (ratCommonDenomRowBits (parseWeightStream xs) w ks p_u acc)
        (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u ks))) =
        binVal acc * (((List.finRange inp.n).take (ks.length + 1)).map
          fun j => (inp.game.weight ⟨p_u.length, hp⟩ j).den).prod := by
      rw [mulBits_val (le_of_eq hlen_prev) (le_of_eq (padFalse_length _ _))]
      unfold ratCommonDenomRowBits
      rw [hih, hpad_den, htake_succ, List.prod_append, List.prod_singleton, mul_assoc]
    have hmul_lt : binVal (mulBits w (ratCommonDenomRowBits (parseWeightStream xs) w ks p_u acc)
        (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u ks))) < 2 ^ w.length := by
      rw [hmul_val]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hprod_le) hbound
    change binVal (padFalse w (mulBits w (ratCommonDenomRowBits (parseWeightStream xs) w ks p_u acc)
        (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u ks)))) = _
    rw [padFalse_val_of_lt hmul_lt, hmul_val]

theorem ratCommonDenomBits_val (inp : BundledRatOracleInput) :
    binVal (ratCommonDenomBits (encodeBundledRatOracleInput inp)) = inp.game.commonDenom := by
  set xs := encodeBundledRatOracleInput inp
  set w := wScale xs
  have hstreams := parseBundledRat_streams inp
  have hn : (parseN_u xs).length = inp.n := hstreams.1
  have hr : (parseR_u xs).length = inp.r := hstreams.2.2.1
  have hK_lt : inp.game.commonDenom < 2 ^ w.length := by
    have h1 := ratGame_commonDenom_lt_two_pow inp
    have hw : xs.length ≤ w.length := by simp [w, wScale]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hw)
  have hloop : ∀ (k_u : List Bool) (hk : k_u.length ≤ inp.r),
      binVal (fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream xs) w (parseN_u xs) p_u acc)
        (padFalse w [true]) k_u) =
        (((List.finRange inp.r).take k_u.length).map fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den).prod ∧
      (fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream xs) w (parseN_u xs) p_u acc)
        (padFalse w [true]) k_u).length = w.length := by
    intro k_u hk
    induction k_u with
    | nil =>
      refine ⟨?_, by simp [fixedLoop, padFalse_length]⟩
      simp only [fixedLoop, List.length_nil, List.take_zero, List.map_nil, List.prod_nil]
      have hw1 : 1 ≤ w.length := by simp [w, wScale]; omega
      rw [padFalse_val_of_lt (by simp [binVal]; exact List.ne_nil_of_length_pos hw1)]
      simp [binVal]
    | cons _ ks ih =>
      simp only [List.length_cons] at hk ⊢
      have hks_lt : ks.length < inp.r := by omega
      obtain ⟨hih_val, hih_len⟩ := ih (Nat.le_of_succ_le hk)
      simp only [fixedLoop] at hih_val hih_len ⊢
      have htake_succ : ((List.finRange inp.r).take (ks.length + 1)).map
          (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den) =
          (((List.finRange inp.r).take ks.length).map (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den)) ++
            [∏ j : Fin inp.n, (inp.game.weight ⟨ks.length, hks_lt⟩ j).den] := by
        rw [List.take_succ_eq_append_getElem (by simp [hks_lt]), List.map_append, List.map_singleton]
        simp
      have hprod_le : (((List.finRange inp.r).take (ks.length + 1)).map
          (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den)).prod ≤ inp.game.commonDenom := by
        unfold RatGame.commonDenom
        rw [prod_fin_eq_list_prod]
        have hsplit : (List.finRange inp.r) = (List.finRange inp.r).take (ks.length + 1) ++
            (List.finRange inp.r).drop (ks.length + 1) := (List.take_append_drop _ _).symm
        conv_rhs => rw [hsplit, List.map_append, List.prod_append]
        have hpos : 1 ≤ (((List.finRange inp.r).drop (ks.length + 1)).map
            (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den)).prod := by
          apply List.one_le_prod
          intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx
          exact Finset.prod_pos (fun j _ => (inp.game.weight p j).pos)
        exact Nat.le_mul_of_pos_right _ hpos
      have hbound : binVal (fixedLoop (fun p_u acc => ratCommonDenomRowBits (parseWeightStream xs) w (parseN_u xs) p_u acc)
          (padFalse w [true]) ks) * (∏ j : Fin inp.n, (inp.game.weight ⟨ks.length, hks_lt⟩ j).den) < 2 ^ w.length := by
        rw [hih_val]
        have hmul_eq : (((List.finRange inp.r).take ks.length).map (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den)).prod *
            (∏ j : Fin inp.n, (inp.game.weight ⟨ks.length, hks_lt⟩ j).den) =
            (((List.finRange inp.r).take (ks.length + 1)).map (fun p => ∏ j : Fin inp.n, (inp.game.weight p j).den)).prod := by
          rw [htake_succ, List.prod_append, List.prod_singleton]
        rw [hmul_eq]
        exact lt_of_le_of_lt hprod_le hK_lt
      refine ⟨?_, ratCommonDenomRowBits_length _ _ _ _ _ hih_len⟩
      rw [ratCommonDenomRowBits_val inp ks hks_lt _ hih_len hbound (parseN_u xs) (le_of_eq hn)]
      have htake_n : (List.finRange inp.n).take inp.n = List.finRange inp.n :=
        List.take_of_length_le (by simp)
      rw [hih_val, hn, htake_n, ← prod_fin_eq_list_prod, htake_succ, List.prod_append, List.prod_singleton]
  unfold ratCommonDenomBits
  have hfin := (hloop (parseR_u xs) (le_of_eq hr)).1
  rw [hfin, hr, List.take_of_length_le (by simp), ← prod_fin_eq_list_prod]
  rfl

/-- Scale a single rational weight entry `(p_u, j_u)` to its `encodeNat` integer codeword
`encodeNat (num * (K / den))`. -/
def scaledWeightCellBits (xs K_bin p_u j_u : List Bool) : List Bool :=
  let w := wScale xs
  let ws := parseWeightStream xs
  let num_b := padFalse w (nthRatNumInMatrix ws p_u j_u)
  let den_b := padFalse w (nthRatDenInMatrix ws p_u j_u)
  let quot_b := padFalse w (divBits w (padFalse w K_bin) den_b)
  encodeNatFromBin (mulBits w num_b quot_b)

theorem scaledWeightCellBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => scaledWeightCellBits (v 0) (v 1) (v 2) (v 3)) := by
  have hw := wScale_bitPoly (BitPoly.proj (m := 4) 0)
  have hws := parseWeightStream_bitPoly (BitPoly.proj (m := 4) 0)
  have hnum := BitPoly.padFalse hw (nthRatNumInMatrix_bitPoly hws (BitPoly.proj 2) (BitPoly.proj 3))
  have hden := BitPoly.padFalse hw (nthRatDenInMatrix_bitPoly hws (BitPoly.proj 2) (BitPoly.proj 3))
  have hq := BitPoly.padFalse hw (BitPoly.divBits hw (BitPoly.padFalse hw (BitPoly.proj 1)) hden)
  exact BitPoly.encodeNatFromBin (BitPoly.mulBits hw hnum hq)

/-- Build the `encodeList encodeNat` row for outcome `p_u` of `R.toIntGame`. -/
def scaledWeightRowBits (xs K_bin p_u : List Bool) : List Bool :=
  let n_u := parseN_u xs
  encodeNatFromBin (unaryToBinLoop n_u) ++
    buildRow (fun j_u => scaledWeightCellBits xs K_bin p_u j_u) n_u

theorem scaledWeightRowBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => scaledWeightRowBits (v 0) (v 1) (v 2)) := by
  have hcell : BitPoly (fun u : Fin 4 → List Bool => scaledWeightCellBits (u 1) (u 2) (u 3) (u 0)) :=
    BitPoly.comp (hs := fun j : Fin 4 => match j with
        | 0 => fun u => u 1 | 1 => fun u => u 2 | 2 => fun u => u 3 | 3 => fun u => u 0)
      scaledWeightCellBits_bitPoly4
      (fun j => by fin_cases j <;> exact BitPoly.proj _)
  obtain ⟨Cc, Dc, hCc⟩ := BitPoly.length_poly hcell
  have hrow : BitPoly (fun v : Fin 3 → List Bool =>
      buildRow (fun j_u => scaledWeightCellBits (v 0) (v 1) (v 2) j_u) (parseN_u (v 0))) :=
    BitPoly.buildRow Cc Dc (parseN_u_bitPoly (BitPoly.proj 0)) hcell (fun u v => by
      have h := hCc (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  exact BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin (parseN_u_bitPoly (BitPoly.proj 0)))) hrow

/-- Wrapper for `scaledWeightRowBits` with `K_bin = ratCommonDenomBits xs` pre-applied. -/
def scaledWeightRowAtBits (xs p_u : List Bool) : List Bool :=
  scaledWeightRowBits xs (ratCommonDenomBits xs) p_u

theorem scaledWeightRowAtBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => scaledWeightRowAtBits (u 1) (u 0)) :=
  BitPoly.comp3 scaledWeightRowBits_bitPoly3 (BitPoly.proj 1)
    (ratCommonDenomBits_bitPoly (BitPoly.proj 1)) (BitPoly.proj 0)

def scaleRatToIntBundledBits (xs : List Bool) : List Bool :=
  let r_u := parseR_u xs
  let intWeightRowsBits := encodeNatFromBin (unaryToBinLoop r_u) ++
    buildRow (fun p_u => scaledWeightRowAtBits xs p_u) r_u
  parseRatPrefixBits xs ++ intWeightRowsBits ++ parseRatOracleBits xs

theorem scaleRatToIntBundledBits_bitPoly1 :
    BitPoly (fun v : Fin 1 → List Bool => scaleRatToIntBundledBits (v 0)) := by
  unfold scaleRatToIntBundledBits; dsimp only
  obtain ⟨Cr, Dr, hCr⟩ := BitPoly.length_poly scaledWeightRowAtBits_bitPoly2
  have hmat_raw := BitPoly.buildRow Cr Dr
    (clock := fun v : Fin 1 → List Bool => parseR_u (v 0))
    (cell := fun u : Fin 2 → List Bool => scaledWeightRowAtBits (u 1) (u 0))
    (parseR_u_bitPoly (BitPoly.proj 0)) scaledWeightRowAtBits_bitPoly2 (fun u v => by
      have h := hCr (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  have hmat : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun p_u => scaledWeightRowAtBits (v 0) p_u) (parseR_u (v 0))) :=
    hmat_raw.of_eq fun v => by
      congr 1
  exact BitPoly.append
    (BitPoly.append (parseRatPrefixBits_bitPoly (BitPoly.proj 0))
      (BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin (parseR_u_bitPoly (BitPoly.proj 0)))) hmat))
    (parseRatOracleBits_bitPoly (BitPoly.proj 0))

theorem scaleRatToIntBundledBits_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => scaleRatToIntBundledBits (xs v)) :=
  (BitPoly.comp (g := fun v : Fin 1 → List Bool => scaleRatToIntBundledBits (v 0))
    (hs := fun _ : Fin 1 => xs) scaleRatToIntBundledBits_bitPoly1 (fun _ => hxs)).of_eq fun _ => rfl

private lemma length_le_flatMap_of_mem {α : Type} (f : α → List Bool) {a : α} {l : List α}
    (hmem : a ∈ l) : (f a).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => cases hmem
  | cons x t ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp hmem with rfl | ht
    · omega
    · have := ih ht; omega

private lemma buildRow_eq_flatMap_finRange' {k : ℕ} (f : List Bool → List Bool) (g : Fin k → List Bool)
    (hfg : ∀ (u : List Bool) (hu : u.length < k), f u = g ⟨u.length, hu⟩)
    (k_u : List Bool) (hk : k_u.length = k) :
    buildRow f k_u = (List.finRange k).flatMap g := by
  have haux : ∀ (u : List Bool) (hu : u.length ≤ k),
      buildRow f u = ((List.finRange k).take u.length).flatMap g := by
    intro u hu
    induction u with
    | nil => simp [buildRow]
    | cons _ us ih =>
      simp only [List.length_cons] at hu ⊢
      have hus : us.length < k := by omega
      simp only [buildRow] at ih ⊢
      rw [ih (Nat.le_of_succ_le hu), hfg us hus, List.take_succ_eq_append_getElem (by simp [hus]),
        List.flatMap_append, List.flatMap_singleton]
      simp
  rw [haux k_u (le_of_eq hk), hk, List.take_of_length_le (by simp)]

theorem scaleRatToIntBundledBits_eq (inp : BundledRatOracleInput) :
    scaleRatToIntBundledBits (encodeBundledRatOracleInput inp) =
      encodeBundledOracleInput inp.toIntInput := by
  set xs := encodeBundledRatOracleInput inp
  set w := wScale xs
  set K_bin := ratCommonDenomBits xs
  have hstreams := parseBundledRat_streams inp
  have hn : (parseN_u xs).length = inp.n := hstreams.1
  have hr : (parseR_u xs).length = inp.r := hstreams.2.2.1
  have hW_stream := hstreams.2.2.2.1
  have hPref := hstreams.2.2.2.2.2.2.1
  have hOBits := hstreams.2.2.2.2.2.2.2.1
  have hK_val : binVal K_bin = inp.game.commonDenom := ratCommonDenomBits_val inp
  have hK_len : K_bin.length = w.length := ratCommonDenomBits_length xs
  have hK_lt : inp.game.commonDenom < 2 ^ w.length := by
    have h1 := ratGame_commonDenom_lt_two_pow inp
    have hw : xs.length ≤ w.length := by simp [w, wScale]
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hw)
  set ratWeightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
  have hcell_eq : ∀ (p_u : List Bool) (hp : p_u.length < inp.r) (j_u : List Bool) (hj : j_u.length < inp.n),
      scaledWeightCellBits xs K_bin p_u j_u =
        encodeNat (inp.game.toIntGame.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩) := by
    intro p_u hp j_u hj
    unfold scaledWeightCellBits
    dsimp only
    have hp' : p_u.length < ratWeightRows.length := by simp [ratWeightRows, hp]
    have hj' : j_u.length < (ratWeightRows[p_u.length]'hp').length := by simp [ratWeightRows, hj]
    have hnum_raw : nthRatNumInMatrix (parseWeightStream xs) p_u j_u =
        natToBin (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num.natAbs := by
      rw [show parseWeightStream xs = encodeList (encodeList encodeRat) ratWeightRows ++
          (encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec) ++ encodeRat inp.threshold) from by
        simpa [List.append_assoc] using hW_stream]
      rw [nthRatNumInMatrix_encodeList ratWeightRows _ p_u j_u hp' hj']
      simp [ratWeightRows]
    have hden_raw : nthRatDenInMatrix (parseWeightStream xs) p_u j_u =
        natToBin (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den := by
      rw [show parseWeightStream xs = encodeList (encodeList encodeRat) ratWeightRows ++
          (encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec) ++ encodeRat inp.threshold) from by
        simpa [List.append_assoc] using hW_stream]
      rw [nthRatDenInMatrix_encodeList ratWeightRows _ p_u j_u hp' hj']
      simp [ratWeightRows]
    have hnum_lt : (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num.natAbs < 2 ^ w.length := by
      have h1 := rat_num_lt_two_pow_encodeRat (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩)
      have hlen_entry : (encodeRat (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩)).length ≤ xs.length := by
        have hmem_row : inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩ ∈
            (List.finRange inp.n).map (fun j => inp.game.weight ⟨p_u.length, hp⟩ j) :=
          List.mem_map.mpr ⟨⟨j_u.length, hj⟩, List.mem_finRange _, rfl⟩
        have h1_le : (encodeRat (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩)).length ≤
            (encodeList encodeRat ((List.finRange inp.n).map (fun j => inp.game.weight ⟨p_u.length, hp⟩ j))).length := by
          unfold encodeList
          have := length_le_flatMap_of_mem encodeRat hmem_row
          simp only [List.length_append]; omega
        have h2_le : (encodeList encodeRat ((List.finRange inp.n).map (fun j => inp.game.weight ⟨p_u.length, hp⟩ j))).length ≤
            (encodeList (encodeList encodeRat) ratWeightRows).length := by
          have hmem_mat : (List.finRange inp.n).map (fun j => inp.game.weight ⟨p_u.length, hp⟩ j) ∈ ratWeightRows :=
            List.mem_map.mpr ⟨⟨p_u.length, hp⟩, List.mem_finRange _, rfl⟩
          have hel : (encodeList (encodeList encodeRat) ratWeightRows).length =
              (encodeNat ratWeightRows.length).length + (ratWeightRows.flatMap (encodeList encodeRat)).length := by
            rw [show encodeList (encodeList encodeRat) ratWeightRows =
                encodeNat ratWeightRows.length ++ ratWeightRows.flatMap (encodeList encodeRat) from rfl,
              List.length_append]
          have := length_le_flatMap_of_mem (encodeList encodeRat) hmem_mat
          omega
        have h3_le : (encodeList (encodeList encodeRat) ratWeightRows).length ≤ xs.length := by
          dsimp only [xs, ratWeightRows, encodeBundledRatOracleInput, encodeRatGame]
          simp only [List.length_append]; omega
        omega
      have hw : xs.length ≤ w.length := by simp [w, wScale]
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (le_trans hlen_entry hw))
    have hden_lt : (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den < 2 ^ w.length := by
      have h1 : (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den ≤ inp.game.commonDenom :=
        Nat.le_of_dvd (RatGame.commonDenom_pos inp.game)
          (RatGame.den_dvd_commonDenom inp.game ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩)
      exact lt_of_le_of_lt h1 hK_lt
    have hnum_val : binVal (padFalse w (nthRatNumInMatrix (parseWeightStream xs) p_u j_u)) =
        (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num.natAbs := by
      rw [hnum_raw, padFalse_val_of_lt (by rw [binVal_natToBin]; exact hnum_lt), binVal_natToBin]
    have hden_val : binVal (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u j_u)) =
        (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den := by
      rw [hden_raw, padFalse_val_of_lt (by rw [binVal_natToBin]; exact hden_lt), binVal_natToBin]
    have hK_pad : binVal (padFalse w K_bin) = inp.game.commonDenom := by
      rw [padFalse_val_of_le (le_of_eq hK_len), hK_val]
    have hdiv_val : binVal (divBits w (padFalse w K_bin) (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u j_u))) =
        inp.game.commonDenom / (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den := by
      rw [divBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
        (by rw [hden_val]; exact (inp.game.weight _ _).pos), hK_pad, hden_val]
    have hdiv_lt : inp.game.commonDenom / (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den < 2 ^ w.length :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hK_lt
    have hq_val : binVal (padFalse w (divBits w (padFalse w K_bin)
        (padFalse w (nthRatDenInMatrix (parseWeightStream xs) p_u j_u)))) =
        inp.game.commonDenom / (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).den := by
      rw [padFalse_val_of_lt (hdiv_val ▸ hdiv_lt), hdiv_val]
    rw [encodeNatFromBin_eq, mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)),
      hnum_val, hq_val]
    have hnn : 0 ≤ (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num :=
      Rat.num_nonneg.mpr (inp.game.weight_nonneg _ _)
    have htoNat : (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num.natAbs =
        (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩).num.toNat := by
      have := Int.toNat_of_nonneg hnn; omega
    rw [htoNat]
    rfl
  have hrow_eq : ∀ (p_u : List Bool) (hp : p_u.length < inp.r),
      scaledWeightRowAtBits xs p_u =
        encodeList encodeNat ((List.finRange inp.n).map fun j => inp.game.toIntGame.weight ⟨p_u.length, hp⟩ j) := by
    intro p_u hp
    unfold scaledWeightRowAtBits scaledWeightRowBits encodeList; dsimp only
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hn, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange' _ (fun j => encodeNat (inp.game.toIntGame.weight ⟨p_u.length, hp⟩ j))
      (fun j_u hj => hcell_eq p_u hp j_u hj) (parseN_u xs) hn]
  have hmat_eq : encodeNatFromBin (unaryToBinLoop (parseR_u xs)) ++
      buildRow (fun p_u => scaledWeightRowAtBits xs p_u) (parseR_u xs) =
      encodeList (encodeList encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.toIntGame.weight p j) := by
    rw [show encodeList (encodeList encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.toIntGame.weight p j) =
        encodeNat ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.toIntGame.weight p j).length ++
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.toIntGame.weight p j).flatMap
          (encodeList encodeNat) from rfl]
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hr, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange' _
      (fun p => encodeList encodeNat ((List.finRange inp.n).map fun j => inp.game.toIntGame.weight p j))
      hrow_eq (parseR_u xs) hr]
  unfold scaleRatToIntBundledBits
  dsimp only
  rw [hPref, hmat_eq, hOBits]
  unfold encodeBundledOracleInput encodeIntGame BundledRatOracleInput.toIntInput RatGame.toIntGame
  simp only [List.append_assoc]


/-! ## 4. Bit-Level Reachable Submatrix at Arbitrary Width & Unreduced Threshold Comparison -/

/-- Single signed entry `(r_u, c_u)` of the reachable submatrix for state `i_u`, padded to width `w`. -/
def subMatCellAtWidthBits (intXs w i_u r_u c_u : List Bool) : List Bool :=
  false :: padFalse w
    (roundMatrixEntryBits intXs (kthReachVertBits intXs i_u r_u) (kthReachVertBits intXs i_u c_u))

theorem subMatCellAtWidthBits_bitPoly5 :
    BitPoly (fun v : Fin 5 → List Bool => subMatCellAtWidthBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hxs := BitPoly.proj (m := 5) 0
  have hw := BitPoly.proj (m := 5) 1
  have hi := BitPoly.proj (m := 5) 2
  have hr := BitPoly.proj (m := 5) 3
  have hc := BitPoly.proj (m := 5) 4
  exact BitPoly.cons false (BitPoly.padFalse hw
    (roundMatrixEntryBits_bitPoly hxs
      (kthReachVertBits_bitPoly hxs hi hr)
      (kthReachVertBits_bitPoly hxs hi hc)))

/-- Row `r_u` of the reachable submatrix for state `i_u`, at width `w`. -/
def subMatRowAtWidthBits (intXs w i_u r_u : List Bool) : List Bool :=
  buildRow (fun c_u => subMatCellAtWidthBits intXs w i_u r_u c_u) (reachCountBits intXs i_u)

theorem subMatRowAtWidthBits_length (intXs w i_u r_u : List Bool) :
    (subMatRowAtWidthBits intXs w i_u r_u).length =
      (reachCountBits intXs i_u).length * (w.length + 1) := by
  unfold subMatRowAtWidthBits
  exact buildRow_length _ (w.length + 1)
    (fun _ => by simp [subMatCellAtWidthBits, padFalse_length]) _

theorem subMatRowAtWidthBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => subMatRowAtWidthBits (v 0) (v 1) (v 2) (v 3)) := by
  have hcell : BitPoly (fun u : Fin 5 → List Bool =>
      subMatCellAtWidthBits (u 1) (u 2) (u 3) (u 4) (u 0)) :=
    BitPoly.comp (hs := fun j : Fin 5 => match j with
        | 0 => fun u => u 1 | 1 => fun u => u 2 | 2 => fun u => u 3 | 3 => fun u => u 4 | 4 => fun u => u 0)
      subMatCellAtWidthBits_bitPoly5
      (fun j => by fin_cases j <;> exact BitPoly.proj _)
  have hrow := BitPoly.buildRow 2 2
    (clock := fun v : Fin 4 → List Bool => reachCountBits (v 0) (v 2))
    (cell := fun u : Fin 5 → List Bool => subMatCellAtWidthBits (u 1) (u 2) (u 3) (u 4) (u 0))
    (reachCountBits_bitPoly (BitPoly.proj 0) (BitPoly.proj 2)) hcell (fun u v => by
      change (subMatCellAtWidthBits (v 0) (v 1) (v 2) (v 3) u).length ≤ _
      simp only [subMatCellAtWidthBits, List.length_cons, padFalse_length]
      have h1 := length_le_tupleLen v 1
      set T := tupleLen v + u.length + 1
      have hT : T ≤ T ^ 2 := by nlinarith
      omega)
  exact hrow.of_eq fun _ => rfl

/-- Complete `k × k` signed reachable submatrix for state `i_u`, at arbitrary working width `w`. -/
def subMatAtWidthBits (intXs w i_u : List Bool) : List Bool :=
  buildRow (fun r_u => subMatRowAtWidthBits intXs w i_u r_u) (reachCountBits intXs i_u)

theorem subMatAtWidthBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => subMatAtWidthBits (v 0) (v 1) (v 2)) := by
  have hcell : BitPoly (fun u : Fin 4 → List Bool => subMatRowAtWidthBits (u 1) (u 2) (u 3) (u 0)) :=
    BitPoly.comp (hs := fun j : Fin 4 => match j with
        | 0 => fun u => u 1 | 1 => fun u => u 2 | 2 => fun u => u 3 | 3 => fun u => u 0)
      subMatRowAtWidthBits_bitPoly4
      (fun j => by fin_cases j <;> exact BitPoly.proj _)
  obtain ⟨Ck, Dk, hCk⟩ := BitPoly.length_poly (reachCountBits_bitPoly (BitPoly.proj (m := 3) 0) (BitPoly.proj 2))
  have hmat := BitPoly.buildRow (2 * Ck) (Dk + 1)
    (clock := fun v : Fin 3 → List Bool => reachCountBits (v 0) (v 2))
    (cell := fun u : Fin 4 → List Bool => subMatRowAtWidthBits (u 1) (u 2) (u 3) (u 0))
    (reachCountBits_bitPoly (BitPoly.proj 0) (BitPoly.proj 2)) hcell (fun u v => by
      change (subMatRowAtWidthBits (v 0) (v 1) (v 2) u).length ≤ _
      rw [subMatRowAtWidthBits_length]
      have hk := hCk v
      have h1 := length_le_tupleLen v 1
      set T := tupleLen v + u.length + 1
      have hT1 : (tupleLen v + 1) ^ Dk ≤ T ^ Dk := Nat.pow_le_pow_left (by omega) Dk
      have h1T : (v 1).length + 1 ≤ 2 * T := by omega
      calc (reachCountBits (v 0) (v 2)).length * ((v 1).length + 1)
          ≤ (Ck * T ^ Dk) * (2 * T) :=
            Nat.mul_le_mul (le_trans hk (Nat.mul_le_mul_left Ck hT1)) h1T
        _ = 2 * Ck * T ^ (Dk + 1) := by rw [pow_succ]; ring)
  exact hmat.of_eq fun _ => rfl

theorem subMatAtWidthBits_bitPoly {m : ℕ} {intXs w i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly intXs) (hw : BitPoly w) (hi : BitPoly i_u) :
    BitPoly (fun v => subMatAtWidthBits (intXs v) (w v) (i_u v)) :=
  BitPoly.comp3 subMatAtWidthBits_bitPoly3 hxs hw hi

/-- `subMatAtWidthBits` encodes the exact reachable submatrix of `M` at any width `w`
strictly dominating `canonicalRowBound inp.game`. -/
theorem subMatAtWidthBits_encodes (inp : BundledOracleInput)
    (hval : ValidContractionAnswer inp.game inp.oracleVec)
    (i_u w : List Bool) (hi : i_u.length < inp.n)
    (hw_big : canonicalRowBound inp.game < 2 ^ w.length) :
    let xs := encodeBundledOracleInput inp
    let sol := solveIntGameFast inp.game inp.oracleVec
    let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
    let i : Fin inp.n := ⟨i_u.length, hi⟩
    let verts := reachableListComp M i
    MatEncodes (reachCountBits xs i_u) w (subMatAtWidthBits xs w i_u)
      (Matrix.of fun r c : Fin verts.length => (M (verts.get r) (verts.get c) : ℤ)) := by
  intro xs sol M i verts
  have hk_len : (reachCountBits xs i_u).length = verts.length :=
    reachCountBits_length inp hval i_u hi
  have hcell_val : ∀ (r c : Fin verts.length) (r_u c_u : List Bool),
      r_u.length = r.val → c_u.length = c.val →
      (subMatCellAtWidthBits xs w i_u r_u c_u).length = w.length + 1 ∧
      sVal (subMatCellAtWidthBits xs w i_u r_u c_u) = (M (verts.get r) (verts.get c) : ℤ) := by
    intro r c r_u c_u hr hc
    refine ⟨by simp [subMatCellAtWidthBits, padFalse_length], ?_⟩
    have hr_lt : r_u.length < verts.length := hr ▸ r.isLt
    have hc_lt : c_u.length < verts.length := hc ▸ c.isLt
    have hkr := kthReachVertBits_length inp hval i_u r_u hi hr_lt
    have hkc := kthReachVertBits_length inp hval i_u c_u hi hc_lt
    have hkr_eq : (⟨(kthReachVertBits xs i_u r_u).length,
        by rw [hkr]; exact (verts.get ⟨r_u.length, hr_lt⟩).isLt⟩ : Fin inp.n) = verts.get r := by
      apply Fin.ext; dsimp only; rw [hkr]; simp [hr]; rfl
    have hkc_eq : (⟨(kthReachVertBits xs i_u c_u).length,
        by rw [hkc]; exact (verts.get ⟨c_u.length, hc_lt⟩).isLt⟩ : Fin inp.n) = verts.get c := by
      apply Fin.ext; dsimp only; rw [hkc]; simp [hc]; rfl
    have hM_eq := roundMatrixEntryBits_eq inp hval (kthReachVertBits xs i_u r_u)
      (kthReachVertBits xs i_u c_u)
      (by rw [hkr]; exact (verts.get ⟨r_u.length, hr_lt⟩).isLt)
      (by rw [hkc]; exact (verts.get ⟨c_u.length, hc_lt⟩).isLt)
    rw [hkr_eq, hkc_eq] at hM_eq
    have hM_le : M (verts.get r) (verts.get c) ≤ canonicalRowBound inp.game := by
      have h1 : M (verts.get r) (verts.get c) ≤ ∑ b, M (verts.get r) b :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact le_trans h1 (rowSum_le_two_pow_explicitSize inp.game _)
    have hM_lt : M (verts.get r) (verts.get c) < 2 ^ w.length := lt_of_le_of_lt hM_le hw_big
    unfold subMatCellAtWidthBits
    rw [hM_eq]
    dsimp only [sVal]
    rw [padFalse_val_of_lt (by rw [binVal_natToBin]; exact hM_lt), binVal_natToBin]
  have hcell_dep : ∀ r1 r2 c1 c2 : List Bool, r1.length = r2.length → c1.length = c2.length →
      subMatCellAtWidthBits xs w i_u r1 c1 = subMatCellAtWidthBits xs w i_u r2 c2 := by
    intro r1 r2 c1 c2 hr hc
    have hk_eq : ∀ u1 u2 : List Bool, u1.length = u2.length →
        kthReachVertBits xs i_u u1 = kthReachVertBits xs i_u u2 := by
      intro u1 u2 hu
      unfold kthReachVertBits; dsimp only
      congr 1; funext j_u; funext acc
      simp only [uEq_spec, hu]
    unfold subMatCellAtWidthBits
    rw [hk_eq r1 r2 hr, hk_eq c1 c2 hc]
  exact buildMat_encodes (reachCountBits xs i_u) w hk_len
    (fun r_u c_u => subMatCellAtWidthBits xs w i_u r_u c_u)
    (Matrix.of fun r c : Fin verts.length => (M (verts.get r) (verts.get c) : ℤ))
    (fun _ _ => by simp [subMatCellAtWidthBits, padFalse_length])
    (fun r c r_u c_u hr hc => (hcell_val r c r_u c_u hr hc).2)
    hcell_dep

/-- Unreduced-fraction version of `compareStateRadiusRatBits_eq`: works for ANY positive
denominator `b` and numerator magnitude `a` representing `q = ± a / b` without requiring `gcd a b = 1`. -/
theorem compareStateRadiusRatBits_eq_frac {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (W : ℕ)
    (q : ℚ) (a b : ℕ) (hb_pos : 0 < b)
    (hq_eq : q = if q < 0 then -((a : ℚ) / (b : ℚ)) else (a : ℚ) / (b : ℚ))
    (hW1 : 1 ≤ W) (hrow : ∀ u, (∑ v, M u v) ≤ W)
    (k_u w A_b n_u W_bin q_neg q_num_bin q_den_bin : List Bool)
    (hn : n_u.length = n)
    (hW_bin : binVal W_bin = W)
    (hq_neg : q_neg = if q < 0 then [true] else [])
    (hq_num : binVal q_num_bin = a)
    (hq_den : binVal q_den_bin = b)
    (hA_enc : MatEncodes k_u w A_b
      (Matrix.of fun r c : Fin (reachableListComp M i).length =>
        (M ((reachableListComp M i).get r) ((reachableListComp M i).get c) : ℤ)))
    (hw_big :
      let Dsep := 2 * (2 * W) ^ (2 * n ^ 2)
      let Mmax := (a * Dsep + b) + (b * Dsep) * W + 1
      ((n + 1) ^ 2 * (Mmax + 1)) ^ n < 2 ^ w.length ∧ 2 ≤ w.length) :
    compareStateRadiusRatBits k_u w A_b n_u W_bin q_neg q_num_bin q_den_bin =
      BitPolyThreshold.encodeOrdering (compareStateRadiusRat M i W q) := by
  unfold compareStateRadiusRatBits compareStateRadiusRat
  dsimp only
  have hle0_eq : boolOr q_neg (boolNot (isNonEmpty (stripTrailingFalse q_num_bin))) =
      if q ≤ 0 then [true] else [] := by
    rw [hq_neg, stripTrailingFalse_eq_natToBin, hq_num]
    by_cases hlt : q < 0
    · have hle : q ≤ 0 := le_of_lt hlt
      simp [hlt, hle, boolOr]
    · have hq_div : q = (a : ℚ) / (b : ℚ) := by simpa [hlt] using hq_eq
      by_cases ha0 : a = 0
      · have hq0 : q = 0 := by rw [hq_div, ha0]; simp
        subst hq0; subst ha0
        simp [natToBin, isNonEmpty, boolNot, boolOr]
      · have hpos : 0 < q := by
          rw [hq_div]
          exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha0)) (Nat.cast_pos.mpr hb_pos)
        have hnotle : ¬(q ≤ 0) := not_le.mpr hpos
        have hne : natToBin a ≠ [] := by
          intro hemp; have := binVal_natToBin a; rw [hemp, binVal_nil] at this; exact ha0 this.symm
        have hnon : isNonEmpty (natToBin a) = [true] := by
          cases h : natToBin a with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        simp [hlt, hnotle, hnon, boolNot, boolOr]
  rw [hle0_eq]
  by_cases hq0 : q ≤ 0
  · simp [hq0, bitIf]
  · simp only [hq0, ↓reduceIte, bitIf_false]
    have hq_pos : 0 < q := not_le.mp hq0
    have hq_not_lt : ¬(q < 0) := not_lt.mpr (le_of_lt hq_pos)
    have hq_eq_div : q = (a : ℚ) / (b : ℚ) := by simpa [hq_not_lt] using hq_eq
    have ha_pos : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      rw [hq_eq_div, ha0] at hq_pos; simp at hq_pos
    set verts := reachableListComp M i
    set k := verts.length
    have hk_le_n : k ≤ n := by
      have hcard : k = (reachableFinsetComp M i).card := Finset.length_sort _
      rw [hcard]; exact le_trans (Finset.card_le_univ _) (by simp)
    set A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
    have hA_le_W : ∀ r c : Fin k, (A r c).natAbs ≤ W := by
      intro r c
      have hle : M (verts.get r) (verts.get c) ≤ ∑ v, M (verts.get r) v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact le_trans (by simpa [A] using hle) (hrow _)
    set Dsep := 2 * (2 * W) ^ (2 * n ^ 2)
    set Mmax := (a * Dsep + b) + (b * Dsep) * W + 1
    have hDsep_pos : 1 ≤ Dsep := by
      dsimp [Dsep]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hMmax_lt_2w : Mmax < 2 ^ w.length := by
      cases hn0 : n with
      | zero => exact Fin.elim0 (hn0 ▸ i)
      | succ n' =>
        have h1 : Mmax < ((n + 1) ^ 2 * (Mmax + 1)) ^ n := by
          have hbase : Mmax + 1 ≤ (n + 1) ^ 2 * (Mmax + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
          calc Mmax < Mmax + 1 := Nat.lt_succ_self _
            _ ≤ (n + 1) ^ 2 * (Mmax + 1) := hbase
            _ = ((n + 1) ^ 2 * (Mmax + 1)) ^ 1 := (pow_one _).symm
            _ ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ n :=
              Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)) (by omega)
        exact lt_trans h1 hw_big.1
    have hW_fad : ((k + 1) ^ 2 * (Mmax + 1)) ^ k < 2 ^ w.length := by
      have hbase : (k + 1) ^ 2 * (Mmax + 1) ≤ (n + 1) ^ 2 * (Mmax + 1) := by gcongr
      have hpos : 1 ≤ (n + 1) ^ 2 * (Mmax + 1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
      calc ((k + 1) ^ 2 * (Mmax + 1)) ^ k
          ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ n := Nat.pow_le_pow_right hpos hk_le_n
        _ < 2 ^ w.length := hw_big.1
    have hw1 : 1 ≤ w.length := by omega
    set Qint : Matrix (Fin k) (Fin k) ℤ := (a : ℤ) • 1 - (b : ℤ) • A
    have hQint_bound : ∀ r c : Fin k, (Qint r c).natAbs ≤ Mmax := by
      intro r c
      have hAc := hA_le_W r c
      have hle_a : a ≤ a * Dsep := Nat.le_mul_of_pos_right _ hDsep_pos
      have hle_b : b * (A r c).natAbs ≤ (b * Dsep) * W := by
        calc b * (A r c).natAbs ≤ b * W := Nat.mul_le_mul_left _ hAc
          _ ≤ (b * Dsep) * W := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hDsep_pos)
      by_cases hrc : r = c
      · subst hrc
        simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        have htri : ((a : ℤ) - (b : ℤ) * A r r).natAbs ≤ a + b * (A r r).natAbs := by
          have := Int.natAbs_sub_le (a : ℤ) ((b : ℤ) * A r r)
          simpa [Int.natAbs_mul] using this
        dsimp [Mmax]; omega
      · simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte, smul_eq_mul,
          mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        dsimp [Mmax]; omega
    have hQ_enc : MatEncodes k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin) Qint := by
      apply shiftedIntMatBits_encodes k_u w A_b q_num_bin q_den_bin A a b hA_enc hq_num hq_den
      · have : a ≤ Mmax := by have := Nat.le_mul_of_pos_right a hDsep_pos; dsimp [Mmax]; omega
        exact lt_of_le_of_lt this hMmax_lt_2w
      · have : b ≤ Mmax := by dsimp [Mmax]; omega
        exact lt_of_le_of_lt this hMmax_lt_2w
      · intro r c
        have hle : b * (A r c).natAbs ≤ Mmax := by
          have h1 : b * (A r c).natAbs ≤ (b * Dsep) * W :=
            le_trans (Nat.mul_le_mul_left _ (hA_le_W r c))
              (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hDsep_pos))
          dsimp [Mmax]; omega
        simpa using lt_of_le_of_lt hle hMmax_lt_2w
      · intro r
        have := hQint_bound r r
        simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at this
        exact lt_of_le_of_lt this hMmax_lt_2w
    have hbr1 := shiftedRatMatrix_reindex_eq M i a b hb_pos
    rw [← hq_eq_div] at hbr1
    have hM1 : isMMatrixIntBits k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin) =
        if isMMatrixRat M i q = true then [true] else [] := by
      rw [isMMatrixIntBits_eq k_u w _ Qint hQ_enc hQint_bound hW_fad hw1]
      exact if_congr hbr1.2.symm rfl rfl
    rw [hM1]
    by_cases hlt1 : isMMatrixRat M i q = true
    · simp [hlt1, bitIf]
    · simp only [hlt1]
      have hdet1 : isNonEmpty (detSignBits k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin)) =
          if (shiftedRatMatrix M i q).det ≠ 0 then [true] else [] := by
        rw [detSignBits_eq k_u w _ Qint hQ_enc hQint_bound hW_fad hw1]
        by_cases hd : Qint.det = 0
        · have hdQ : ¬((shiftedRatMatrix M i q).det ≠ 0) := fun h => hbr1.1.mp h hd
          simp [hd, hdQ, signCode, isNonEmpty]
        · have hdQ : (shiftedRatMatrix M i q).det ≠ 0 := hbr1.1.mpr hd
          unfold signCode
          by_cases hp : 0 < Qint.det <;> simp [hd, hdQ, hp, isNonEmpty]
      rw [hdet1]
      by_cases hdQ : (shiftedRatMatrix M i q).det ≠ 0
      · simp [hdQ, bitIf]
      · simp only [hdQ, ↓reduceIte, bitIf_false]
        have hexp_len : (unaryMul [true, true] (unaryMul n_u n_u)).length = 2 * n ^ 2 := by
          simp [unaryMul_length, hn, sq]
        have htwoW_val : binVal (false :: W_bin) = 2 * W := by simp [binVal, hW_bin]
        have hDsep_lt : Dsep < 2 ^ w.length := by
          have : Dsep ≤ Mmax := by
            have h2 : Dsep ≤ a * Dsep := Nat.le_mul_of_pos_left _ ha_pos
            dsimp [Mmax]; omega
          exact lt_of_le_of_lt this hMmax_lt_2w
        have hpow_lt : (2 * W) ^ (2 * n ^ 2) < 2 ^ w.length :=
          lt_of_le_of_lt (by dsimp [Dsep]; omega) hDsep_lt
        have htwoW_lt : 2 * W < 2 ^ w.length := by
          have h1 : 2 * W ≤ (2 * W) ^ (2 * n ^ 2) := by
            cases hn0 : n with
            | zero => exact Fin.elim0 (hn0 ▸ i)
            | succ n' =>
              have h1e : 1 ≤ 2 * (n' + 1) ^ 2 := by nlinarith
              calc 2 * W = (2 * W) ^ 1 := (pow_one _).symm
                _ ≤ (2 * W) ^ (2 * (n' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) h1e
          exact lt_of_le_of_lt h1 hpow_lt
        have hDsep_raw : binVal (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))) = Dsep := by
          simp only [binVal]
          rw [powBinBits_val w (false :: W_bin) _ hw1 (by rw [htwoW_val, hexp_len]; exact hpow_lt) (by rw [htwoW_val]; exact htwoW_lt)]
          rw [htwoW_val, hexp_len]; dsimp [Dsep]; ring
        have hDsep_bin_val : binVal (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))) = Dsep := by
          rw [padFalse_val_of_lt (hDsep_raw ▸ hDsep_lt), hDsep_raw]
        set a'Nat := a * Dsep + b
        set b'Nat := b * Dsep
        have hb'_pos : 0 < b'Nat := Nat.mul_pos hb_pos hDsep_pos
        have ha'_lt : a'Nat < 2 ^ w.length := lt_of_le_of_lt (by dsimp [a'Nat, Mmax]; omega) hMmax_lt_2w
        have hb'_lt : b'Nat < 2 ^ w.length := by
          have : b'Nat ≤ Mmax := by
            have : b'Nat ≤ b'Nat * W := Nat.le_mul_of_pos_right _ hW1
            dsimp [b'Nat, Mmax] at this ⊢; omega
          exact lt_of_le_of_lt this hMmax_lt_2w
        have ha_lt : a < 2 ^ w.length := by
          have := Nat.le_mul_of_pos_right a hDsep_pos
          exact lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
        have hb_lt : b < 2 ^ w.length := lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
        have ha_p : binVal (padFalse w q_num_bin) = a := by rw [padFalse_val_of_lt (hq_num ▸ ha_lt), hq_num]
        have hb_p : binVal (padFalse w q_den_bin) = b := by rw [padFalse_val_of_lt (hq_den ▸ hb_lt), hq_den]
        have ha'_bin : binVal (addBits w (padFalse w (mulBits w (padFalse w q_num_bin)
            (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))))
            (padFalse w q_den_bin)) = a'Nat := by
          have hmul_val : binVal (mulBits w (padFalse w q_num_bin)
              (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))) =
              a * Dsep := by
            rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), ha_p, hDsep_bin_val]
          have hmul_lt : a * Dsep < 2 ^ w.length := lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
          have hmul_p : binVal (padFalse w (mulBits w (padFalse w q_num_bin)
              (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))))) =
              a * Dsep := by
            rw [padFalse_val_of_lt (hmul_val ▸ hmul_lt), hmul_val]
          rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hmul_p, hb_p]
        have hb'_bin : binVal (mulBits w (padFalse w q_den_bin)
            (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))) = b'Nat := by
          rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hb_p, hDsep_bin_val]
        set Q'int : Matrix (Fin k) (Fin k) ℤ := (a'Nat : ℤ) • 1 - (b'Nat : ℤ) • A
        have hQ'int_bound : ∀ r c : Fin k, (Q'int r c).natAbs ≤ Mmax := by
          intro r c
          have hle_b : b'Nat * (A r c).natAbs ≤ b'Nat * W := Nat.mul_le_mul_left _ (hA_le_W r c)
          by_cases hrc : r = c
          · subst hrc
            simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
            have htri : ((a'Nat : ℤ) - (b'Nat : ℤ) * A r r).natAbs ≤ a'Nat + b'Nat * (A r r).natAbs := by
              have := Int.natAbs_sub_le (a'Nat : ℤ) ((b'Nat : ℤ) * A r r)
              simpa [Int.natAbs_mul] using this
            dsimp [Mmax, a'Nat, b'Nat] at htri hle_b ⊢; omega
          · simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte, smul_eq_mul,
              mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
            dsimp [Mmax, b'Nat] at hle_b ⊢; omega
        have hQ'_enc : MatEncodes k_u w
            (shiftedIntMatBits k_u w A_b
              (addBits w (padFalse w (mulBits w (padFalse w q_num_bin)
                (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))))
                (padFalse w q_den_bin))
              (mulBits w (padFalse w q_den_bin)
                (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))))) Q'int := by
          apply shiftedIntMatBits_encodes k_u w A_b _ _ A a'Nat b'Nat hA_enc ha'_bin hb'_bin ha'_lt hb'_lt
          · intro r c
            have hle : b'Nat * (A r c).natAbs ≤ Mmax := by
              have h1 := Nat.mul_le_mul_left b'Nat (hA_le_W r c)
              dsimp [Mmax, b'Nat] at h1 ⊢; omega
            simpa using lt_of_le_of_lt hle hMmax_lt_2w
          · intro r
            have := hQ'int_bound r r
            simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at this
            exact lt_of_le_of_lt this hMmax_lt_2w
        have hq'_eq : q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) = (a'Nat : ℚ) / (b'Nat : ℚ) := by
          rw [hq_eq_div]
          have hDsepQ : (Dsep : ℚ) = 2 * (2 * (W : ℚ)) ^ (2 * n ^ 2) := by dsimp [Dsep]; push_cast; rfl
          have hD_ne : (Dsep : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← hDsepQ]; dsimp [a'Nat, b'Nat]; push_cast; field_simp [hD_ne, hb_ne]
        have hbr2 := shiftedRatMatrix_reindex_eq M i a'Nat b'Nat hb'_pos
        rw [← hq'_eq] at hbr2
        rw [isMMatrixIntBits_eq k_u w _ Q'int hQ'_enc hQ'int_bound hW_fad hw1]
        rw [if_congr hbr2.2.symm rfl rfl]
        by_cases heq2 : isMMatrixRat M i (q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2))) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd heq2 h), ite_eq_left_iff.mpr (fun h => absurd heq2 h)]; rfl
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq2), ite_eq_right_iff.mpr (fun h => absurd h heq2)]; rfl

/-! ## 5. Complete Rational-Game + Threshold Solver in `BitPoly` -/

/-- Unary threshold working bit-width `16 * (n + 1)^3 * (intXs.length + xs.length + 2)`. -/
def wThrBits (xs intXs : List Bool) : List Bool :=
  let n1 := true :: parseN_u xs
  let n2 := unaryMul n1 n1
  let n3 := unaryMul n2 n1
  unaryMul (List.replicate 16 true) (unaryMul n3 (intXs ++ xs ++ [true, true]))

theorem wThrBits_bitPoly {m : ℕ} {xs intXs : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hint : BitPoly intXs) :
    BitPoly (fun v => wThrBits (xs v) (intXs v)) := by
  have hn1 := BitPoly.cons true (parseN_u_bitPoly hxs)
  have hn2 := BitPolyFaddeev.BitPoly.unaryMul hn1 hn1
  have hn3 := BitPolyFaddeev.BitPoly.unaryMul hn2 hn1
  exact BitPolyFaddeev.BitPoly.unaryMul (BitPoly.const (List.replicate 16 true))
    (BitPolyFaddeev.BitPoly.unaryMul hn3
      (BitPoly.append (BitPoly.append hint hxs) (BitPoly.const [true, true])))

/-- Helper taking `intXs` explicitly so unification never unfolds `scaleRatToIntBundledBits`. -/
def stateThresholdOnIntBits (xs intXs i_u : List Bool) : List Bool :=
  let w := wThrBits xs intXs
  let W_bin := replicateFalse (parseB_u intXs) ++ [true]
  let wS := wScale xs
  let Kq_num := mulBits wS (padFalse wS (ratCommonDenomBits xs)) (padFalse wS (parseThreshNum xs))
  compareStateRadiusRatBits
    (reachCountBits intXs i_u) w (subMatAtWidthBits intXs w i_u)
    (parseN_u intXs) W_bin (parseThreshNeg xs) Kq_num (parseThreshDen xs)

theorem stateThresholdOnIntBits_bitPoly {m : ℕ} {xs intXs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hint : BitPoly intXs) (hi : BitPoly i_u) :
    BitPoly (fun v => stateThresholdOnIntBits (xs v) (intXs v) (i_u v)) := by
  unfold stateThresholdOnIntBits; dsimp only
  have hw := wThrBits_bitPoly hxs hint
  have hWbin := BitPoly.append (BitPoly.replicateFalse (parseB_u_bitPoly hint)) (BitPoly.const [true])
  have hwS := wScale_bitPoly hxs
  have hKqnum := BitPoly.mulBits hwS
    (BitPoly.padFalse hwS (ratCommonDenomBits_bitPoly hxs))
    (BitPoly.padFalse hwS (parseThreshNum_bitPoly hxs))
  exact BitPolyThreshold.BitPoly.compareStateRadiusRatBits
    (reachCountBits_bitPoly hint hi) hw (subMatAtWidthBits_bitPoly hint hw hi)
    (parseN_u_bitPoly hint) hWbin (parseThreshNeg_bitPoly hxs) hKqnum (parseThreshDen_bitPoly hxs)

/-- Bit-level exact rational threshold decision for state `i_u` of a rational-weight game `R`,
comparing `ratStateValue R i = stateRadius M i / K` against `q` via `stateRadius M i` vs `K * q`. -/
def stateThresholdBits (xs i_u : List Bool) : List Bool :=
  stateThresholdOnIntBits xs (scaleRatToIntBundledBits xs) i_u

theorem stateThresholdBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => stateThresholdBits (u 1) (u 0)) :=
  stateThresholdOnIntBits_bitPoly (BitPoly.proj (m := 2) 1)
    (scaleRatToIntBundledBits_bitPoly (BitPoly.proj (m := 2) 1))
    (BitPoly.proj (m := 2) 0)

/-- Complete bit-level solver for rational-weight entropy games with exact rational threshold
decision: outputs `encodeExactSolution sol ++ encodeList encodeOrdering thresholdOrderings`. -/
def ratEntropyGameSolverBits (xs : List Bool) : List Bool :=
  let intXs := scaleRatToIntBundledBits xs
  let n_u := parseN_u xs
  entropyGameSolverBits intXs ++
    (encodeNatFromBin (unaryToBinLoop n_u) ++
      buildRow (fun i_u => stateThresholdBits xs i_u) n_u)

theorem ratEntropyGameSolverBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => ratEntropyGameSolverBits (v 0)) := by
  unfold ratEntropyGameSolverBits; dsimp only
  have hxs1 := BitPoly.proj (m := 1) 0
  have hint1 := scaleRatToIntBundledBits_bitPoly hxs1
  have hsol : BitPoly (fun v : Fin 1 → List Bool => entropyGameSolverBits (scaleRatToIntBundledBits (v 0))) :=
    (BitPoly.comp (g := fun v : Fin 1 → List Bool => entropyGameSolverBits (v 0))
      (hs := fun _ : Fin 1 => fun v => scaleRatToIntBundledBits (v 0))
      entropyGameSolverBits_bitPoly (fun _ => hint1)).of_eq fun _ => rfl
  obtain ⟨Ct, Dt, hCt⟩ := BitPoly.length_poly stateThresholdBits_bitPoly2
  have hthr_raw := BitPoly.buildRow Ct Dt
    (clock := fun v : Fin 1 → List Bool => parseN_u (v 0))
    (cell := fun u : Fin 2 → List Bool => stateThresholdBits (u 1) (u 0))
    (parseN_u_bitPoly hxs1) stateThresholdBits_bitPoly2 (fun u v => by
      have h := hCt (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  have hthr : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun i_u => stateThresholdBits (v 0) i_u) (parseN_u (v 0))) :=
    hthr_raw.of_eq fun v => rfl
  exact BitPoly.append hsol
    (BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin (parseN_u_bitPoly hxs1))) hthr)

private lemma binVal_replicateFalse_append_true (u : List Bool) :
    binVal (replicateFalse u ++ [true]) = 2 ^ u.length := by
  induction u with
  | nil => simp [replicateFalse, binVal]
  | cons _ us ih =>
    unfold replicateFalse at ih ⊢
    simp only [List.length_cons, List.replicate_succ, List.cons_append, binVal, Bool.toNat_false, zero_add, pow_succ, ih]
    ring

private lemma stateThreshold_w_bound (n L_i L_r L_int K qnum qden wlen : ℕ)
    (hL_le : L_i ≤ L_int)
    (hK_lt : K < 2 ^ L_r) (hqnum_lt : qnum < 2 ^ L_r) (hqden_lt : qden < 2 ^ L_r)
    (hw_len : wlen = 16 * (n + 1) ^ 3 * (L_int + L_r + 2)) :
    let W := 2 ^ (2 * L_i + 1)
    let Dsep := 2 * (2 * W) ^ (2 * n ^ 2)
    let Mmax := (K * qnum * Dsep + qden) + (qden * Dsep) * W + 1
    ((n + 1) ^ 2 * (Mmax + 1)) ^ n < 2 ^ wlen ∧ 2 ≤ wlen := by
  intro W Dsep Mmax
  refine ⟨?_, by
    rw [hw_len]
    have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have h2 : 2 ≤ L_int + L_r + 2 := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 16 h1) h2
    omega⟩
  have hDsep_eq : Dsep = 2 ^ (1 + (2 * L_i + 2) * (2 * n ^ 2)) := by
    dsimp only [Dsep, W]
    have h2W : 2 * 2 ^ (2 * L_i + 1) = 2 ^ (2 * L_i + 2) := by rw [pow_succ]; ring
    rw [h2W, ← pow_mul, ← pow_succ', Nat.add_comm]
  have ha_lt : K * qnum < 2 ^ (2 * L_r) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' hK_lt hqnum_lt
  have h1 : K * qnum * Dsep < 2 ^ (2 * L_r + (1 + (2 * L_i + 2) * (2 * n ^ 2))) := by
    rw [hDsep_eq]
    rw [pow_add 2 (2 * L_r)]
    exact Nat.mul_lt_mul_of_pos_right ha_lt (Nat.two_pow_pos _)
  have h2 : qden * Dsep * W < 2 ^ (L_r + (1 + (2 * L_i + 2) * (2 * n ^ 2)) + (2 * L_i + 1)) := by
    rw [hDsep_eq]
    dsimp only [W]
    rw [pow_add 2 (L_r + (1 + (2 * L_i + 2) * (2 * n ^ 2))), pow_add 2 L_r]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hqden_lt (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  set E := 2 * L_r + (1 + (2 * L_i + 2) * (2 * n ^ 2)) + (2 * L_i + 1)
  have hMmax_lt : Mmax + 1 < 2 ^ (E + 3) := by
    have h1' : K * qnum * Dsep < 2 ^ E :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega))
    have h2' : qden * Dsep * W < 2 ^ E :=
      lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega))
    have h3' : qden < 2 ^ E :=
      lt_of_lt_of_le hqden_lt (Nat.pow_le_pow_right (by norm_num) (by dsimp [E]; omega))
    have h4' : 2 ≤ 2 ^ E := by
      have hE1 : 1 ≤ E := by dsimp [E]; omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE1
    have hpow3 : 2 ^ (E + 3) = 8 * 2 ^ E := by rw [pow_add]; ring
    dsimp only [Mmax]; omega
  have hn_lt : (n + 1) ^ 2 ≤ 2 ^ (2 * (n + 1)) := by
    have hlin : n + 1 ≤ 2 ^ (n + 1) := le_of_lt (Nat.lt_two_pow_self)
    calc (n + 1) ^ 2 ≤ (2 ^ (n + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
      _ = 2 ^ (2 * (n + 1)) := by rw [← pow_mul, mul_comm]
  have hbase_lt : (n + 1) ^ 2 * (Mmax + 1) < 2 ^ (2 * (n + 1) + (E + 3)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hn_lt hMmax_lt (Nat.two_pow_pos _)
  have hpow_lt : ((n + 1) ^ 2 * (Mmax + 1)) ^ n ≤ 2 ^ ((2 * (n + 1) + (E + 3)) * n) := by
    calc ((n + 1) ^ 2 * (Mmax + 1)) ^ n
        ≤ (2 ^ (2 * (n + 1) + (E + 3))) ^ n := Nat.pow_le_pow_left (le_of_lt hbase_lt) n
      _ = 2 ^ ((2 * (n + 1) + (E + 3)) * n) := by rw [← pow_mul]
  refine lt_of_le_of_lt hpow_lt (Nat.pow_lt_pow_right (by norm_num) ?_)
  rw [hw_len]
  have hstep1 : 2 * (n + 1) + (E + 3) ≤ 12 * (n + 1) ^ 2 * (L_int + L_r + 2) := by
    dsimp only [E]
    have hn2 : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    have h1_le : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hprod1 : (2 * L_i + 2) * (2 * n ^ 2) ≤ 4 * (n + 1) ^ 2 * (L_int + L_r + 2) := by
      have ha : 2 * L_i + 2 ≤ 2 * (L_int + L_r + 2) := by omega
      have hb : 2 * n ^ 2 ≤ 2 * (n + 1) ^ 2 := by omega
      calc (2 * L_i + 2) * (2 * n ^ 2)
          ≤ (2 * (L_int + L_r + 2)) * (2 * (n + 1) ^ 2) := Nat.mul_le_mul ha hb
        _ = 4 * (n + 1) ^ 2 * (L_int + L_r + 2) := by ring
    have hprod2 : 2 * (n + 1) + (2 * L_r + 1 + (2 * L_i + 1) + 3) ≤
        8 * (n + 1) ^ 2 * (L_int + L_r + 2) := by
      have hlin : n + 1 ≤ (n + 1) ^ 2 := by
        calc n + 1 = (n + 1) * 1 := (mul_one _).symm
          _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = (n + 1) ^ 2 := (sq _).symm
      have hsum : 2 * (n + 1) + (2 * L_r + 1 + (2 * L_i + 1) + 3) ≤
          2 * (n + 1) ^ 2 + 4 * (L_int + L_r + 2) := by omega
      have hA : 2 * (n + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 * (L_int + L_r + 2) := by
        have := Nat.mul_le_mul_left ((n + 1) ^ 2) (show 2 ≤ 4 * (L_int + L_r + 2) by omega)
        linarith
      have hB : 4 * (L_int + L_r + 2) ≤ 4 * (n + 1) ^ 2 * (L_int + L_r + 2) := by
        have := Nat.mul_le_mul_right (L_int + L_r + 2) (Nat.mul_le_mul_left 4 h1_le)
        simpa using this
      linarith
    linarith
  calc (2 * (n + 1) + (E + 3)) * n
      ≤ (12 * (n + 1) ^ 2 * (L_int + L_r + 2)) * (n + 1) :=
        Nat.mul_le_mul hstep1 (Nat.le_succ _)
    _ = 12 * (n + 1) ^ 3 * (L_int + L_r + 2) := by ring
    _ < 16 * (n + 1) ^ 3 * (L_int + L_r + 2) := by
        have hpos : 0 < (n + 1) ^ 3 * (L_int + L_r + 2) :=
          Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
        linarith

theorem stateThresholdBits_eq (inp : BundledRatOracleInput)
    (hval : ValidContractionAnswer inp.game.toIntGame inp.oracleVec)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
    let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
    stateThresholdBits (encodeBundledRatOracleInput inp) i_u =
      BitPolyThreshold.encodeOrdering
        (compareStateRadiusRat Mmat ⟨i_u.length, hi⟩ (canonicalRowBound inp.game.toIntGame)
          ((inp.game.commonDenom : ℚ) * inp.threshold)) := by
  intro sol Mmat
  set xs := encodeBundledRatOracleInput inp
  set intInp := inp.toIntInput
  set intXs := encodeBundledOracleInput intInp
  have hscale : scaleRatToIntBundledBits xs = intXs := scaleRatToIntBundledBits_eq inp
  have hstreams := parseBundledRat_streams inp
  have hint_streams := parseBundled_streams intInp
  have hint_params := parseBundled_params intInp
  have hn_rat : (parseN_u xs).length = inp.n := hstreams.1
  have hn_int : (parseN_u intXs).length = inp.n := hint_streams.1
  have hb_int : (parseB_u intXs).length = canonicalBitWidth inp.game.toIntGame := hint_params.2.1
  have hK_val : binVal (ratCommonDenomBits xs) = inp.game.commonDenom := ratCommonDenomBits_val inp
  have hK_len : (ratCommonDenomBits xs).length = (wScale xs).length := ratCommonDenomBits_length xs
  have hQneg : parseThreshNeg xs = if inp.threshold < 0 then [true] else [] := hstreams.2.2.2.2.2.2.2.2.1
  have hQnum : binVal (parseThreshNum xs) = inp.threshold.num.natAbs := hstreams.2.2.2.2.2.2.2.2.2.1
  have hQden : binVal (parseThreshDen xs) = inp.threshold.den := hstreams.2.2.2.2.2.2.2.2.2.2
  set K := inp.game.commonDenom
  have hK_pos : 0 < K := RatGame.commonDenom_pos inp.game
  have hK_posQ : (0 : ℚ) < (K : ℚ) := Nat.cast_pos.mpr hK_pos
  have hKq_neg_iff : ((K : ℚ) * inp.threshold < 0) ↔ (inp.threshold < 0) :=
    ⟨fun h => neg_of_mul_neg_right h (le_of_lt hK_posQ), fun h => mul_neg_of_pos_of_neg hK_posQ h⟩
  have hKq_neg : parseThreshNeg xs = if (K : ℚ) * inp.threshold < 0 then [true] else [] := by
    rw [hQneg]; exact if_congr hKq_neg_iff.symm rfl rfl
  have hqnum_lt_xs : inp.threshold.num.natAbs < 2 ^ xs.length := by
    have h1 := rat_num_lt_two_pow_encodeRat inp.threshold
    have hlen : (encodeRat inp.threshold).length ≤ xs.length := by
      unfold xs encodeBundledRatOracleInput; simp only [List.length_append]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)
  have hqden_lt_xs : inp.threshold.den < 2 ^ xs.length := by
    have h1 := rat_den_lt_two_pow_encodeRat inp.threshold
    have hlen : (encodeRat inp.threshold).length ≤ xs.length := by
      unfold xs encodeBundledRatOracleInput; simp only [List.length_append]; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hlen)
  have hK_lt_xs : K < 2 ^ xs.length := ratGame_commonDenom_lt_two_pow inp
  have hKq_num_val : binVal (mulBits (wScale xs) (padFalse (wScale xs) (ratCommonDenomBits xs))
      (padFalse (wScale xs) (parseThreshNum xs))) = K * inp.threshold.num.natAbs := by
    have hw_ge : xs.length ≤ (wScale xs).length := by simp [wScale]
    have hK_pad : binVal (padFalse (wScale xs) (ratCommonDenomBits xs)) = K := by
      rw [padFalse_val_of_le (le_of_eq hK_len), hK_val]
    have hq_pad : binVal (padFalse (wScale xs) (parseThreshNum xs)) = inp.threshold.num.natAbs := by
      rw [padFalse_val_of_lt (by rw [hQnum]; exact lt_of_lt_of_le hqnum_lt_xs (Nat.pow_le_pow_right (by norm_num) hw_ge)), hQnum]
    rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hK_pad, hq_pad]
  have hKq_eq : (K : ℚ) * inp.threshold =
      if (K : ℚ) * inp.threshold < 0 then
        -(((K * inp.threshold.num.natAbs : ℕ) : ℚ) / (inp.threshold.den : ℚ))
      else
        (((K * inp.threshold.num.natAbs : ℕ) : ℚ) / (inp.threshold.den : ℚ)) := by
    by_cases hneg : inp.threshold < 0
    · have hneg' : (K : ℚ) * inp.threshold < 0 := hKq_neg_iff.mpr hneg
      have hnum_neg : inp.threshold.num < 0 := Rat.num_neg.mpr hneg
      have habs : (inp.threshold.num.natAbs : ℤ) = -inp.threshold.num := Int.ofNat_natAbs_of_nonpos (le_of_lt hnum_neg)
      have habsQ : (inp.threshold.num.natAbs : ℚ) = -(inp.threshold.num : ℚ) := by
        rw [← Int.cast_natCast, habs]; push_cast; rfl
      simp only [hneg', ↓reduceIte]
      conv_lhs => rw [← Rat.num_div_den inp.threshold]
      push_cast; rw [habsQ]; ring
    · have hneg' : ¬((K : ℚ) * inp.threshold < 0) := fun hc => hneg (hKq_neg_iff.mp hc)
      have hnum_nn : 0 ≤ inp.threshold.num := Rat.num_nonneg.mpr (not_lt.mp hneg)
      have habs : (inp.threshold.num.natAbs : ℤ) = inp.threshold.num := Int.natAbs_of_nonneg hnum_nn
      have habsQ : (inp.threshold.num.natAbs : ℚ) = (inp.threshold.num : ℚ) := by
        rw [← Int.cast_natCast, habs]
      simp only [hneg', ↓reduceIte]
      conv_lhs => rw [← Rat.num_div_den inp.threshold]
      push_cast; rw [habsQ]; ring
  set w := wThrBits xs intXs
  have hw_len : w.length = 16 * (inp.n + 1) ^ 3 * (intXs.length + xs.length + 2) := by
    simp only [w, wThrBits, unaryMul_length, List.length_replicate, List.length_cons,
      List.length_append, List.length_nil, hn_rat]
    ring
  set W := canonicalRowBound inp.game.toIntGame
  have hL_le_intXs : explicitIntGameSize inp.game.toIntGame ≤ intXs.length := by
    change (encodeIntGame inp.game.toIntGame).length ≤
      (encodeIntGame inp.game.toIntGame ++ encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec)).length
    simp only [List.length_append]; omega
  have hb_eq : canonicalBitWidth inp.game.toIntGame = 2 * explicitIntGameSize inp.game.toIntGame + 1 := rfl
  have hW_eq : W = 2 ^ (2 * explicitIntGameSize inp.game.toIntGame + 1) := rfl
  have hW_lt_w : W < 2 ^ w.length := by
    rw [hW_eq]
    apply Nat.pow_lt_pow_right (by norm_num)
    rw [hw_len]
    have h1 : 1 ≤ (inp.n + 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have h2 : 16 * (intXs.length + xs.length + 2) ≤ 16 * (inp.n + 1) ^ 3 * (intXs.length + xs.length + 2) := by
      have := Nat.mul_le_mul_right (intXs.length + xs.length + 2) (Nat.mul_le_mul_left 16 h1)
      simpa using this
    omega
  have hw_big :
      let Dsep := 2 * (2 * W) ^ (2 * inp.n ^ 2)
      let Mmax := (K * inp.threshold.num.natAbs * Dsep + inp.threshold.den) + (inp.threshold.den * Dsep) * W + 1
      ((inp.n + 1) ^ 2 * (Mmax + 1)) ^ inp.n < 2 ^ w.length ∧ 2 ≤ w.length :=
    stateThreshold_w_bound inp.n (explicitIntGameSize inp.game.toIntGame) xs.length intXs.length
      K inp.threshold.num.natAbs inp.threshold.den w.length
      hL_le_intXs hK_lt_xs hqnum_lt_xs hqden_lt_xs hw_len
  have hA_enc := subMatAtWidthBits_encodes intInp hval i_u w hi hW_lt_w
  have hst : stateThresholdBits xs i_u =
      compareStateRadiusRatBits
        (reachCountBits intXs i_u) w (subMatAtWidthBits intXs w i_u)
        (parseN_u intXs) (replicateFalse (parseB_u intXs) ++ [true])
        (parseThreshNeg xs)
        (mulBits (wScale xs) (padFalse (wScale xs) (ratCommonDenomBits xs)) (padFalse (wScale xs) (parseThreshNum xs)))
        (parseThreshDen xs) := by
    rw [stateThresholdBits, hscale]
    rfl
  rw [hst]
  exact compareStateRadiusRatBits_eq_frac Mmat ⟨i_u.length, hi⟩ W ((K : ℚ) * inp.threshold)
    (K * inp.threshold.num.natAbs) inp.threshold.den inp.threshold.pos hKq_eq
    (Nat.one_le_pow _ 2 (by norm_num))
    (fun u => rowSum_le_two_pow_explicitSize inp.game.toIntGame _)
    (reachCountBits intXs i_u) w (subMatAtWidthBits intXs w i_u)
    (parseN_u intXs) (replicateFalse (parseB_u intXs) ++ [true])
    (parseThreshNeg xs)
    (mulBits (wScale xs) (padFalse (wScale xs) (ratCommonDenomBits xs)) (padFalse (wScale xs) (parseThreshNum xs)))
    (parseThreshDen xs)
    hn_int
    (by rw [binVal_replicateFalse_append_true, hb_int]; rfl)
    hKq_neg hKq_num_val hQden hA_enc hw_big

/-- Bit-for-bit correctness of `ratEntropyGameSolverBits` on every valid `BundledRatOracleInput`. -/
theorem ratEntropyGameSolverBits_correct (inp : BundledRatOracleInput)
    (hval : ValidContractionAnswer inp.game.toIntGame inp.oracleVec) :
    let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
    let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
    let ord : Fin inp.n → Ordering := fun i =>
      compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
        ((inp.game.commonDenom : ℚ) * inp.threshold)
    ratEntropyGameSolverBits (encodeBundledRatOracleInput inp) =
      encodeRatFullSolution sol ord := by
  intro sol Mmat ord
  set xs := encodeBundledRatOracleInput inp
  have hstreams := parseBundledRat_streams inp
  have hn : (parseN_u xs).length = inp.n := hstreams.1
  have hscale : scaleRatToIntBundledBits xs = encodeBundledOracleInput inp.toIntInput :=
    scaleRatToIntBundledBits_eq inp
  have hsol_eq : entropyGameSolverBits (scaleRatToIntBundledBits xs) = encodeExactSolution sol := by
    rw [hscale]
    exact entropyGameSolverBits_correct inp.toIntInput hval
  have hthr_eq : encodeNatFromBin (unaryToBinLoop (parseN_u xs)) ++
      buildRow (fun i_u => stateThresholdBits xs i_u) (parseN_u xs) =
      encodeList BitPolyThreshold.encodeOrdering ((List.finRange inp.n).map ord) := by
    unfold encodeList
    rw [encodeNatFromBin_eq, BitPolyFaddeev.unaryToBinLoop_val, hn, List.length_map, List.length_finRange, List.flatMap_map]
    rw [buildRow_eq_flatMap_finRange' _ (fun i => BitPolyThreshold.encodeOrdering (ord i))
      (fun i_u hi => stateThresholdBits_eq inp hval i_u hi) (parseN_u xs) hn]
  unfold ratEntropyGameSolverBits encodeRatFullSolution
  dsimp only
  rw [hsol_eq, hthr_eq]

/-! ## 6. Unconditional End-to-End `Turing.FinTM2` Time AND Space Theorems -/

/-- **UNCONDITIONAL TIME+SPACE MACHINE-LEVEL THEOREM (Integer Games)**:
Upgrades `entropy_games_finTM2_unconditional` from bit-time alone to simultaneous polynomial
bit-time AND polynomial peak total stack space (`TM2OutputsInTimeSpace`) on a single
`FiniteAlphabetMachine` (`Turing.FinTM2`). -/
theorem entropy_games_finTM2_time_space_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledOracleInput),
        ValidContractionAnswer inp.game inp.oracleVec →
        let x := encodeBundledOracleInput inp
        let sol := solveIntGameFast inp.game inp.oracleVec
        let Mmat := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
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
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space entropyGameSolverBits_bitPoly
  refine ⟨M, C, D, fun inp hval => ?_⟩
  dsimp only
  have hrun := hTM (encodeBundledOracleInput inp)
    (C * ((encodeBundledOracleInput inp).length + 1) ^ D)
    (C * ((encodeBundledOracleInput inp).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq : entropyGameSolverBits (![encodeBundledOracleInput inp] 0) =
      encodeExactSolution (solveIntGameFast inp.game inp.oracleVec) :=
    entropyGameSolverBits_correct inp hval
  rw [heq] at hrun
  exact ⟨hrun, solveIntGameFast_correct inp.game inp.oracleVec hval⟩

/-- **UNCONDITIONAL END-TO-END TIME+SPACE THEOREM 1 (Rational-Weight Games + Threshold Decision)**:
There exists a SINGLE concrete finite-alphabet Turing machine `M : FiniteAlphabetMachine`
(`Turing.FinTM2`) and universal constants `C, D : ℕ` (independent of all games, dimensions,
weights, and thresholds) such that for EVERY rational-weight entropy game
`R : RatGame (Fin n) (Fin m) (Fin r)`, valid contraction-oracle vector `oracleVec` for `R.toIntGame`,
and rational threshold `q : ℚ`:
1. **Simultaneous Polynomial Bit-Time and Peak Total Stack Space**: running `M` on
   `encodeBundledRatOracleInput ⟨n, m, r, R, oracleVec, q⟩` halts in at most
   `C * (|x| + 1)^D` bit-steps AND peak total stack space at most `C * (|x| + 1)^D`,
   outputting `encodeRatFullSolution sol ord`;
2. **Optimal Positional Strategies Against ALL History-Dependent Opponents (Rational Game)**:
   the decoded positional strategies `(s*, t*)` achieve the exact rational-game value
   `v_i = stateRadius Mmat i / R.commonDenom` against EVERY history-dependent opponent;
3. **Exact Algebraic Representation**: for every state `i`, the decoded monic integer
   polynomial `p_i(x)` of degree `≤ n` has `R.commonDenom * v_i` as its maximum real root;
4. **Exact Rational Threshold Decision**: for every state `i`, the decoded ordering `ord i`
   decides whether `v_i < q`, `v_i = q`, or `v_i > q` (equivalently `stateRadius Mmat i` vs
   `R.commonDenom * q`). -/
theorem entropy_games_rat_finTM2_time_space_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledRatOracleInput),
        ValidContractionAnswer inp.game.toIntGame inp.oracleVec →
        let x := encodeBundledRatOracleInput inp
        let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
        let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (inp.game.commonDenom : ℝ)
        let ord : Fin inp.n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold)
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            ratHistoryPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin inp.n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (inp.threshold : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (inp.threshold : ℝ)) ∧
          (ord i = Ordering.gt → (inp.threshold : ℝ) < stateRadius Mmat i / K)) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space ratEntropyGameSolverBits_bitPoly
  refine ⟨M, C, D, fun inp hval => ?_⟩
  dsimp only
  have hrun := hTM (encodeBundledRatOracleInput inp)
    (C * ((encodeBundledRatOracleInput inp).length + 1) ^ D)
    (C * ((encodeBundledRatOracleInput inp).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq := ratEntropyGameSolverBits_correct inp hval
  change ratEntropyGameSolverBits (encodeBundledRatOracleInput inp) = _ at heq
  rw [show (![encodeBundledRatOracleInput inp] 0) = encodeBundledRatOracleInput inp from rfl, heq] at hrun
  have hsol := solveIntGameFast_correct inp.game.toIntGame inp.oracleVec hval
  have hrat_opt :
      (∀ (τ : TribuneHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
        ratHistoryPayoff inp.game
          (DespotPolicy.toHistory (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy) τ i ≤
          stateRadius (inp.game.toIntGame.roundMatrix
            (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
            (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy) i /
            (inp.game.commonDenom : ℝ)) ∧
      (∀ (σ : DespotHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
        stateRadius (inp.game.toIntGame.roundMatrix
            (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
            (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy) i /
            (inp.game.commonDenom : ℝ) ≤
          ratHistoryPayoff inp.game σ
            (TribunePolicy.toHistory (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy) i) :=
    ⟨fun τ i => by
        rw [ratHistoryPayoff_eq_div]
        exact div_le_div_of_nonneg_right (hsol.1.1 τ i) (Nat.cast_nonneg _),
     fun σ i => by
        rw [ratHistoryPayoff_eq_div]
        exact div_le_div_of_nonneg_right (hsol.1.2 σ i) (Nat.cast_nonneg _)⟩
  refine ⟨hrun, hrat_opt, hsol.2, fun i => ?_⟩
  have hrow_pos : ∀ u : Fin inp.n, ∃ b : Fin inp.n,
      0 < inp.game.toIntGame.roundMatrix
        (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
        (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy u b := by
    intro u
    have hpos := inp.game.toIntGame.weight_pos
      ((solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy.val
        ((solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy.val u))
    have hne : ∑ b : Fin inp.n, inp.game.toIntGame.roundMatrix
        (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
        (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy u b ≠ 0 :=
      Nat.ne_of_gt hpos
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨b, Nat.pos_of_ne_zero hb⟩
  have hcmp := compareStateRadiusRat_correct
    (inp.game.toIntGame.roundMatrix
      (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
      (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy)
    i (canonicalRowBound inp.game.toIntGame)
    ((inp.game.commonDenom : ℚ) * inp.threshold)
    (Nat.one_le_pow _ 2 (by norm_num))
    hrow_pos
    (fun u => rowSum_le_two_pow_explicitSize inp.game.toIntGame _)
  have hK_pos : (0 : ℝ) < (inp.game.commonDenom : ℝ) :=
    Nat.cast_pos.mpr (RatGame.commonDenom_pos inp.game)
  have hK_cast : (((inp.game.commonDenom : ℚ) * inp.threshold : ℚ) : ℝ) =
      (inp.game.commonDenom : ℝ) * (inp.threshold : ℝ) := by push_cast; rfl
  refine ⟨fun hlt => ?_, fun heq' => ?_, fun hgt => ?_⟩
  · have h1 := hcmp.1.mp hlt
    rw [hK_cast] at h1
    exact (div_lt_iff₀ hK_pos).mpr (by linarith)
  · have h1 := hcmp.2.1.mp heq'
    rw [hK_cast] at h1
    exact (div_eq_iff (ne_of_gt hK_pos)).mpr (by linarith)
  · have h1 := hcmp.2.2.mp hgt
    rw [hK_cast] at h1
    exact (lt_div_iff₀ hK_pos).mpr (by linarith)

end BitPolyRatSolver
end TM2
end EntropyGames
