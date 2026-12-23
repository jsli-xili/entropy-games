import EntropyGames.TM2.BitPolyFearnleyState
import EntropyGames.TM2.BitPolyFearnleySum

/-!
# BitPoly Compilation of Fearnley Lemma 3.7 (`evalPhiAndSubgradZBits`)

This module compiles Fearnley's exact compressed-state potential and subgradient evaluator
(`evalPhiAndSubgrad` in `ImplicitBettors.lean`) into a pure-`ℤ` evaluator `evalPhiAndSubgradZ`
and its `BitPoly` bit-string implementation `evalPhiAndSubgradZBits`.

Given a `ZCompressedState N d D` (with scale denominator `Q_denom > 0`) and a rational query
point `u i = (uNum i : ℚ) / (Du : ℚ)` (`0 < Du`):
- `evalPhiAndSubgradZ zst uNum Du = (valNum, gradNum)` satisfies:
  - `(evalPhiAndSubgrad (zst.toCompressedState Q_denom) u).1 = (valNum : ℚ) / ((Q_denom : ℚ) * (Du : ℚ))`
  - `∀ i, (evalPhiAndSubgrad (zst.toCompressedState Q_denom) u).2 i = (gradNum i : ℚ) / (Q_denom : ℚ)`
- `evalPhiAndSubgradZBits (unaryConst d) (encodeZState zst) (encodeVecInt uNum) (natToBin Du)`
  computes `pack2 (encZ valNum) (encodeVecInt gradNum)` in `BitPoly`.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyEval

open BitPolyAlgebra BitPolyArith EntropyGames.BitPolyFaddeev
open EntropyGames.Fearnley
open EntropyGames.TM2.BitPolyFearnleyPrim
open EntropyGames.TM2.BitPolyFearnleyDBM
open EntropyGames.TM2.BitPolyFearnleySum
open EntropyGames.TM2.BitPolyFearnleyState

/-! ## 1. Pure-`ℤ` Half-Rounding and Exact Commutation -/

def strictHalfGtZ (a : ℤ) (Du : ℕ) : ℤ := a / (2 * (Du : ℤ)) + 1
def strictHalfLtZ (a : ℤ) (Du : ℕ) : ℤ := (a - 1) / (2 * (Du : ℤ))
def halfFloorZ (a : ℤ) (Du : ℕ) : ℤ := a / (2 * (Du : ℤ))

theorem strictHalfGtZ_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    strictHalfGtZ a Du = strictHalfGt ((a : ℚ) / (Du : ℚ)) := by
  have hDuQ : (0 : ℚ) < (Du : ℚ) := Nat.cast_pos.mpr hDu
  have hDuZ : (0 : ℤ) < 2 * (Du : ℤ) := by omega
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have hle : strictHalfGt ((a : ℚ) / (Du : ℚ)) ≤ a / (2 * (Du : ℤ)) := by
      unfold strictHalfGtZ at hlt; linarith
    have hgt : (a : ℚ) / (Du : ℚ) < 2 * (strictHalfGt ((a : ℚ) / (Du : ℚ)) : ℚ) :=
      (strictHalfGt_iff _ _).mpr (le_refl _)
    rw [div_lt_iff₀ hDuQ] at hgt
    have hgtZ : a < 2 * (Du : ℤ) * strictHalfGt ((a : ℚ) / (Du : ℚ)) := by
      have : (a : ℚ) < ((2 * (Du : ℤ) * strictHalfGt ((a : ℚ) / (Du : ℚ)) : ℤ) : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have hdiv := Int.emod_add_mul_ediv a (2 * (Du : ℤ))
    have hrem : 0 ≤ a % (2 * (Du : ℤ)) := Int.emod_nonneg a (by omega)
    have hmul : 2 * (Du : ℤ) * strictHalfGt ((a : ℚ) / (Du : ℚ)) ≤ 2 * (Du : ℤ) * (a / (2 * (Du : ℤ))) :=
      Int.mul_le_mul_of_nonneg_left hle (by omega)
    linarith
  · rw [← strictHalfGt_iff]
    have hdiv := Int.emod_add_mul_ediv a (2 * (Du : ℤ))
    have hrem : a % (2 * (Du : ℤ)) < 2 * (Du : ℤ) := Int.emod_lt_of_pos a hDuZ
    have hltZ : a < 2 * (Du : ℤ) * (strictHalfGtZ a Du) := by
      unfold strictHalfGtZ; linarith
    have hltQ : (a : ℚ) < 2 * (Du : ℚ) * (strictHalfGtZ a Du : ℚ) := by
      exact_mod_cast hltZ
    rw [div_lt_iff₀ hDuQ]; linarith

theorem strictHalfLtZ_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    strictHalfLtZ a Du = strictHalfLt ((a : ℚ) / (Du : ℚ)) := by
  have hDuQ : (0 : ℚ) < (Du : ℚ) := Nat.cast_pos.mpr hDu
  have hDuZ : (0 : ℤ) < 2 * (Du : ℤ) := by omega
  apply le_antisymm
  · rw [← strictHalfLt_iff]
    have hdiv := Int.emod_add_mul_ediv (a - 1) (2 * (Du : ℤ))
    have hrem : 0 ≤ (a - 1) % (2 * (Du : ℤ)) := Int.emod_nonneg _ (by omega)
    have hltZ : 2 * (Du : ℤ) * strictHalfLtZ a Du < a := by
      unfold strictHalfLtZ; linarith
    have hltQ : 2 * (Du : ℚ) * (strictHalfLtZ a Du : ℚ) < (a : ℚ) := by
      exact_mod_cast hltZ
    rw [lt_div_iff₀ hDuQ]; linarith
  · by_contra hlt
    push_neg at hlt
    have hge : (a - 1) / (2 * (Du : ℤ)) + 1 ≤ strictHalfLt ((a : ℚ) / (Du : ℚ)) := by
      unfold strictHalfLtZ at hlt; omega
    have hltQ : 2 * (strictHalfLt ((a : ℚ) / (Du : ℚ)) : ℚ) < (a : ℚ) / (Du : ℚ) :=
      (strictHalfLt_iff _ _).mpr (le_refl _)
    rw [lt_div_iff₀ hDuQ] at hltQ
    have hltZ : 2 * (Du : ℤ) * strictHalfLt ((a : ℚ) / (Du : ℚ)) < a := by
      have : ((2 * (Du : ℤ) * strictHalfLt ((a : ℚ) / (Du : ℚ)) : ℤ) : ℚ) < (a : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have hdiv := Int.emod_add_mul_ediv (a - 1) (2 * (Du : ℤ))
    have hrem : (a - 1) % (2 * (Du : ℤ)) < 2 * (Du : ℤ) := Int.emod_lt_of_pos _ hDuZ
    have hmul : 2 * (Du : ℤ) * ((a - 1) / (2 * (Du : ℤ)) + 1) ≤ 2 * (Du : ℤ) * strictHalfLt ((a : ℚ) / (Du : ℚ)) :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    linarith

theorem halfFloorZ_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    halfFloorZ a Du = halfFloor ((a : ℚ) / (Du : ℚ)) := by
  have hDuQ : (0 : ℚ) < (Du : ℚ) := Nat.cast_pos.mpr hDu
  have hDuZ : (0 : ℤ) < 2 * (Du : ℤ) := by omega
  apply le_antisymm
  · rw [← halfFloor_iff]
    have hdiv := Int.emod_add_mul_ediv a (2 * (Du : ℤ))
    have hrem : 0 ≤ a % (2 * (Du : ℤ)) := Int.emod_nonneg a (by omega)
    have hleZ : 2 * (Du : ℤ) * halfFloorZ a Du ≤ a := by
      unfold halfFloorZ; linarith
    have hleQ : 2 * (Du : ℚ) * (halfFloorZ a Du : ℚ) ≤ (a : ℚ) := by
      exact_mod_cast hleZ
    rw [le_div_iff₀ hDuQ]; linarith
  · by_contra hlt
    push_neg at hlt
    have hge : a / (2 * (Du : ℤ)) + 1 ≤ halfFloor ((a : ℚ) / (Du : ℚ)) := by
      unfold halfFloorZ at hlt; omega
    have hleQ : 2 * (halfFloor ((a : ℚ) / (Du : ℚ)) : ℚ) ≤ (a : ℚ) / (Du : ℚ) :=
      (halfFloor_iff _ _).mpr (le_refl _)
    rw [le_div_iff₀ hDuQ] at hleQ
    have hleZ : 2 * (Du : ℤ) * halfFloor ((a : ℚ) / (Du : ℚ)) ≤ a := by
      have : ((2 * (Du : ℤ) * halfFloor ((a : ℚ) / (Du : ℚ)) : ℤ) : ℚ) ≤ (a : ℚ) := by
        push_cast; linarith
      exact_mod_cast this
    have hdiv := Int.emod_add_mul_ediv a (2 * (Du : ℤ))
    have hrem : a % (2 * (Du : ℤ)) < 2 * (Du : ℤ) := Int.emod_lt_of_pos a hDuZ
    have hmul : 2 * (Du : ℤ) * (a / (2 * (Du : ℤ)) + 1) ≤ 2 * (Du : ℤ) * halfFloor ((a : ℚ) / (Du : ℚ)) :=
      Int.mul_le_mul_of_nonneg_left hge (by omega)
    linarith

/-! ## 2. Pure-`ℤ` Cell and State Evaluators -/

def restrictCellConst4Z {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 4) (m : Fin 4) : DBM 4 :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  let M1 := M.addLo m (strictHalfGtZ (off m + τ0 * (Du : ℤ)) Du)
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r m (strictHalfLtZ (off r - off m) Du)
    else if m.val < r.val then cur.addDiff r m (halfFloorZ (off r - off m) Du)
    else cur) M1

def restrictCellConst5Z {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 5) (m : Fin 4) : DBM 5 :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  let M1 := M.addLo m.castSucc (strictHalfGtZ (off m + τ0 * (Du : ℤ)) Du)
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLtZ (off r - off m) Du)
    else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloorZ (off r - off m) Du)
    else cur) M1

def restrictCellDyn5Z {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 5) (m : Fin 4) : DBM 5 :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  let M1 := M.addDiff (Fin.last 4) m.castSucc (strictHalfLtZ (zAnc * (Du : ℤ) - off m) Du)
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLtZ (off r - off m) Du)
    else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloorZ (off r - off m) Du)
    else cur) M1

private theorem signVal_mul_div {s : Sign} (x : ℤ) (Du : ℕ) :
    signVal s * ((x : ℚ) / (Du : ℚ)) = ((signValZ s * x : ℤ) : ℚ) / (Du : ℚ) := by
  cases s <;> simp [signVal, signValZ, neg_div]

theorem restrictCellConst4Z_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (M : DBM 4) (m : Fin 4) :
    restrictCellConst4Z dirs τ0 uNum Du M m =
      restrictCellConst4 dirs τ0 (fun i => (uNum i : ℚ) / (Du : ℚ)) M m := by
  unfold restrictCellConst4Z restrictCellConst4
  have hDuNe : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlo : strictHalfGtZ (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) Du =
      strictHalfGt (signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ)) + (τ0 : ℚ)) := by
    rw [strictHalfGtZ_eq _ hDu, signVal_mul_div]
    congr 1; push_cast; field_simp [hDuNe]
  have hlt : ∀ r : Fin 4, strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      strictHalfLt (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [strictHalfLtZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  have hfl : ∀ r : Fin 4, halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      halfFloor (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [halfFloorZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  simp only [hlo, hlt, hfl]

theorem restrictCellConst5Z_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (M : DBM 5) (m : Fin 4) :
    restrictCellConst5Z dirs τ0 uNum Du M m =
      restrictCellConst5 dirs τ0 (fun i => (uNum i : ℚ) / (Du : ℚ)) M m := by
  unfold restrictCellConst5Z restrictCellConst5
  have hDuNe : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlo : strictHalfGtZ (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) Du =
      strictHalfGt (signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ)) + (τ0 : ℚ)) := by
    rw [strictHalfGtZ_eq _ hDu, signVal_mul_div]
    congr 1; push_cast; field_simp [hDuNe]
  have hlt : ∀ r : Fin 4, strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      strictHalfLt (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [strictHalfLtZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  have hfl : ∀ r : Fin 4, halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      halfFloor (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [halfFloorZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  simp only [hlo, hlt, hfl]

theorem restrictCellDyn5Z_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (M : DBM 5) (m : Fin 4) :
    restrictCellDyn5Z dirs zAnc uNum Du M m =
      restrictCellDyn5 dirs zAnc (fun i => (uNum i : ℚ) / (Du : ℚ)) M m := by
  unfold restrictCellDyn5Z restrictCellDyn5
  have hDuNe : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlo : strictHalfLtZ (zAnc * (Du : ℤ) - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      strictHalfLt ((zAnc : ℚ) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    rw [strictHalfLtZ_eq _ hDu, signVal_mul_div]
    congr 1; push_cast; field_simp [hDuNe]
  have hlt : ∀ r : Fin 4, strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      strictHalfLt (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [strictHalfLtZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  have hfl : ∀ r : Fin 4, halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du =
      halfFloor (signVal (dirs r).2 * ((uNum (dirs r).1 : ℚ) / (Du : ℚ)) - signVal (dirs m).2 * ((uNum (dirs m).1 : ℚ) / (Du : ℚ))) := by
    intro r; rw [halfFloorZ_eq _ hDu, signVal_mul_div, signVal_mul_div]
    congr 1; push_cast; ring
  simp only [hlo, hlt, hfl]

def evalCellConst4ZVal {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 4) (uNum : Fin d → ℤ) (Du : ℕ) : ℤ :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  (List.finRange 4).foldl (fun acc m =>
    let Mm := restrictCellConst4Z dirs τ0 uNum Du M m
    let cnt : ℤ := (Mm.toFinset.card : ℤ)
    let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m
    acc + wInt * (2 * sumZ * (Du : ℤ) - (off m + τ0 * (Du : ℤ)) * cnt)) 0

def evalCellConst4ZGrad {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 4) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) : ℤ :=
  (List.finRange 4).foldl (fun acc m =>
    if i = (dirs m).1 then
      let Mm := restrictCellConst4Z dirs τ0 uNum Du M m
      let cnt : ℤ := (Mm.toFinset.card : ℤ)
      acc + wInt * cnt * (-signValZ (dirs m).2)
    else acc) 0

def evalCellConst5ZVal {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) : ℤ :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  (List.finRange 4).foldl (fun acc m =>
    let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
    let cnt : ℤ := (Mm.toFinset.card : ℤ)
    let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
    acc + wInt * (2 * sumZ * (Du : ℤ) - (off m + τ0 * (Du : ℤ)) * cnt)) 0

def evalCellConst5ZGrad {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) : ℤ :=
  (List.finRange 4).foldl (fun acc m =>
    if i = (dirs m).1 then
      let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
      let cnt : ℤ := (Mm.toFinset.card : ℤ)
      acc + wInt * cnt * (-signValZ (dirs m).2)
    else acc) 0

def evalCellDyn5ZVal {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) : ℤ :=
  let off := fun r : Fin 4 => signValZ (dirs r).2 * uNum (dirs r).1
  (List.finRange 4).foldl (fun acc m =>
    let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
    let cnt : ℤ := (Mm.toFinset.card : ℤ)
    let sumZm : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
    let sumZ4 : ℤ := ∑ z ∈ Mm.toFinset, z (Fin.last 4)
    acc + wInt * (2 * (sumZm - sumZ4) * (Du : ℤ) - (off m - zAnc * (Du : ℤ)) * cnt)) 0

def evalCellDyn5ZGrad {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) : ℤ :=
  (List.finRange 4).foldl (fun acc m =>
    if i = (dirs m).1 then
      let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
      let cnt : ℤ := (Mm.toFinset.card : ℤ)
      acc + wInt * cnt * (-signValZ (dirs m).2)
    else acc) 0

def evalCell5ZVal {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) : ℤ :=
  match reg with
  | .constTau τ0 => evalCellConst5ZVal dirs τ0 wInt M uNum Du
  | .dynTau zAnc => evalCellDyn5ZVal dirs zAnc wInt M uNum Du

def evalCell5ZGrad {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) : ℤ :=
  match reg with
  | .constTau τ0 => evalCellConst5ZGrad dirs τ0 wInt M uNum Du i
  | .dynTau zAnc => evalCellDyn5ZGrad dirs zAnc wInt M uNum Du i

def evalPhiZVal {N d D : ℕ} (zst : ZCompressedState N d D) (uNum : Fin d → ℤ) (Du : ℕ) : ℤ :=
  let defV := (allDirs4 d).foldl (fun acc dirs =>
    acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) 0) 0
  let dynV := (allDynKeys d D).foldl (fun acc k =>
    acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZVal k.2.1 c.regime c.wInt c.dbm uNum Du) 0) 0
  defV + dynV

def evalPhiZGrad {N d D : ℕ} (zst : ZCompressedState N d D) (uNum : Fin d → ℤ) (Du : ℕ) : Fin d → ℤ :=
  fun i =>
    let defG := (allDirs4 d).foldl (fun acc dirs =>
      acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0) 0
    let dynG := (allDynKeys d D).foldl (fun acc k =>
      acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZGrad k.2.1 c.regime c.wInt c.dbm uNum Du i) 0) 0
    defG + dynG

def evalPhiAndSubgradZ {N d D : ℕ} (zst : ZCompressedState N d D) (uNum : Fin d → ℤ) (Du : ℕ) :
    ℤ × (Fin d → ℤ) :=
  (evalPhiZVal zst uNum Du, evalPhiZGrad zst uNum Du)

/-! ### Exact Commutation of `evalPhiAndSubgradZ` with `evalPhiAndSubgrad` -/

private theorem foldl_add_eq_sum {α : Type*} (L : List α) (f : α → ℤ) (init : ℤ) :
    L.foldl (fun acc x => acc + f x) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem foldl_fin4_add_eq_sum (f : Fin 4 → ℤ) :
    (List.finRange 4).foldl (fun acc m => acc + f m) 0 = ∑ m : Fin 4, f m := by
  rw [foldl_add_eq_sum, zero_add]
  have : (List.finRange 4).map f = [f 0, f 1, f 2, f 3] := rfl
  rw [this, Fin.sum_univ_four]
  simp [add_assoc]

private theorem sumDBM_const_one_eq {k : ℕ} (hk : k ≤ 6) (M : DBM k) :
    sumDBM k M (Poly.const 1) = (M.toFinset.card : ℚ) := by
  have hdeg : Poly.DegLe (Poly.const (k := k) 1) 0 := by
    intro m hm; simp [Poly.const] at hm; subst hm; simp
  rw [sumDBM_eq_finset_sum k M (Poly.const 1) 0 hdeg (by omega)]
  simp [Poly.eval, Poly.const]

private theorem sumDBM_var_eq {k : ℕ} (hk : k ≤ 5) (M : DBM k) (i : Fin k) :
    sumDBM k M (Poly.var i) = ((∑ z ∈ M.toFinset, z i : ℤ) : ℚ) := by
  have hdeg : Poly.DegLe (Poly.var i) 1 := by
    intro m hm; simp [Poly.var] at hm; subst hm
    simp [Finset.sum_ite_eq']
  rw [sumDBM_eq_finset_sum k M (Poly.var i) 1 hdeg (by omega)]
  simp [Poly.eval, Poly.var, Finset.prod_ite_eq']

private theorem signVal_eq_cast (s : Sign) : signVal s = (signValZ s : ℚ) := by
  cases s <;> simp [signVal, signValZ]

theorem evalCellConst4ZVal_eq {d Q_denom : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 4) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    (evalCellConst4 dirs τ0 ((wInt : ℚ) / (Q_denom : ℚ)) M (fun i => (uNum i : ℚ) / (Du : ℚ))).1 =
      (evalCellConst4ZVal dirs τ0 wInt M uNum Du : ℚ) / ((Q_denom : ℚ) * (Du : ℚ)) := by
  unfold evalCellConst4 evalCellConst4ZVal
  rw [foldl_fin4_add_eq_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro m _
  rw [← restrictCellConst4Z_eq dirs τ0 uNum hDu M m]
  rw [sumDBM_const_one_eq (by norm_num), sumDBM_var_eq (by norm_num)]
  rw [signVal_mul_div]
  have hDuNe : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hDuNe]

theorem evalCellConst4ZGrad_eq {d Q_denom : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 wInt : ℤ)
    (M : DBM 4) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) :
    (evalCellConst4 dirs τ0 ((wInt : ℚ) / (Q_denom : ℚ)) M (fun i => (uNum i : ℚ) / (Du : ℚ))).2 i =
      (evalCellConst4ZGrad dirs τ0 wInt M uNum Du i : ℚ) / (Q_denom : ℚ) := by
  unfold evalCellConst4 evalCellConst4ZGrad
  have hstep : (List.finRange 4).foldl (fun acc m =>
      if i = (dirs m).1 then acc + wInt * ((restrictCellConst4Z dirs τ0 uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
      else acc) 0 =
      (List.finRange 4).foldl (fun acc m =>
        acc + if i = (dirs m).1 then wInt * ((restrictCellConst4Z dirs τ0 uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
    congr 1; funext acc m; split_ifs <;> ring
  rw [hstep, foldl_fin4_add_eq_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro m _
  by_cases hi : i = (dirs m).1
  · simp only [hi, ↓reduceIte]
    rw [← restrictCellConst4Z_eq dirs τ0 uNum hDu M m, sumDBM_const_one_eq (by norm_num), signVal_eq_cast]
    push_cast; ring
  · simp [hi]

theorem evalCell5ZVal_eq {d Q_denom : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    (evalCell5 dirs reg ((wInt : ℚ) / (Q_denom : ℚ)) M (fun i => (uNum i : ℚ) / (Du : ℚ))).1 =
      (evalCell5ZVal dirs reg wInt M uNum Du : ℚ) / ((Q_denom : ℚ) * (Du : ℚ)) := by
  have hDuNe : (Du : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  cases reg with
  | constTau τ0 =>
    unfold evalCell5 evalCell5ZVal evalCellConst5 evalCellConst5ZVal
    dsimp only
    rw [foldl_fin4_add_eq_sum]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    rw [← restrictCellConst5Z_eq dirs τ0 uNum hDu M m]
    rw [sumDBM_const_one_eq (by norm_num), sumDBM_var_eq (by norm_num), signVal_mul_div]
    push_cast; field_simp [hDuNe]
  | dynTau zAnc =>
    unfold evalCell5 evalCell5ZVal evalCellDyn5 evalCellDyn5ZVal
    dsimp only
    rw [foldl_fin4_add_eq_sum]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    rw [← restrictCellDyn5Z_eq dirs zAnc uNum hDu M m]
    rw [sumDBM_const_one_eq (by norm_num), sumDBM_var_eq (by norm_num), sumDBM_var_eq (by norm_num), signVal_mul_div]
    push_cast; field_simp [hDuNe]

theorem evalCell5ZGrad_eq {d Q_denom : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wInt : ℤ)
    (M : DBM 5) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) :
    (evalCell5 dirs reg ((wInt : ℚ) / (Q_denom : ℚ)) M (fun i => (uNum i : ℚ) / (Du : ℚ))).2 i =
      (evalCell5ZGrad dirs reg wInt M uNum Du i : ℚ) / (Q_denom : ℚ) := by
  cases reg with
  | constTau τ0 =>
    unfold evalCell5 evalCell5ZGrad evalCellConst5 evalCellConst5ZGrad
    dsimp only
    have hstep : (List.finRange 4).foldl (fun acc m =>
        if i = (dirs m).1 then acc + wInt * ((restrictCellConst5Z dirs τ0 uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
        else acc) 0 =
        (List.finRange 4).foldl (fun acc m =>
          acc + if i = (dirs m).1 then wInt * ((restrictCellConst5Z dirs τ0 uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
      congr 1; funext acc m; split_ifs <;> ring
    rw [hstep, foldl_fin4_add_eq_sum]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    by_cases hi : i = (dirs m).1
    · simp only [hi, ↓reduceIte]
      rw [← restrictCellConst5Z_eq dirs τ0 uNum hDu M m, sumDBM_const_one_eq (by norm_num), signVal_eq_cast]
      push_cast; ring
    · simp [hi]
  | dynTau zAnc =>
    unfold evalCell5 evalCell5ZGrad evalCellDyn5 evalCellDyn5ZGrad
    dsimp only
    have hstep : (List.finRange 4).foldl (fun acc m =>
        if i = (dirs m).1 then acc + wInt * ((restrictCellDyn5Z dirs zAnc uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
        else acc) 0 =
        (List.finRange 4).foldl (fun acc m =>
          acc + if i = (dirs m).1 then wInt * ((restrictCellDyn5Z dirs zAnc uNum Du M m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
      congr 1; funext acc m; split_ifs <;> ring
    rw [hstep, foldl_fin4_add_eq_sum]; push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    by_cases hi : i = (dirs m).1
    · simp only [hi, ↓reduceIte]
      rw [← restrictCellDyn5Z_eq dirs zAnc uNum hDu M m, sumDBM_const_one_eq (by norm_num), signVal_eq_cast]
      push_cast; ring
    · simp [hi]

private theorem allDirs4_nodup (d : ℕ) : (allDirs4 d).Nodup := by
  have hsc : (allSignedCoords d).Nodup := by
    unfold allSignedCoords
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, List.Pairwise.imp (fun {a b} hab x hx hy => ?_) (List.nodup_finRange d)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h1 | h1 <;> exact hab (congrArg Prod.fst h1)
  unfold allDirs4
  have h4 : ∀ (L : List (SignedCoord d)), L.Nodup →
      (L.flatMap fun d0 => L.flatMap fun d1 => L.flatMap fun d2 => L.map fun d3 =>
        ![d0, d1, d2, d3]).Nodup := by
    intro L hL
    rw [List.nodup_flatMap]
    refine ⟨fun d0 _ => ?_, List.Pairwise.imp (fun {a b} hab f hf1 hf2 => ?_) hL⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun d1 _ => ?_, List.Pairwise.imp (fun {a b} hab f hf1 hf2 => ?_) hL⟩
      · rw [List.nodup_flatMap]
        refine ⟨fun d2 _ => ?_, List.Pairwise.imp (fun {a b} hab f hf1 hf2 => ?_) hL⟩
        · exact hL.map (fun x y hxy => by have := congrFun hxy 3; simpa using this)
        · simp only [List.mem_map] at hf1 hf2
          rcases hf1 with ⟨x, _, rfl⟩; rcases hf2 with ⟨y, _, hy⟩
          have := congrFun hy 2; simp at this; exact hab this.symm
      · simp only [List.mem_flatMap, List.mem_map] at hf1 hf2
        rcases hf1 with ⟨_, _, _, _, rfl⟩; rcases hf2 with ⟨_, _, _, _, hy⟩
        have := congrFun hy 1; simp at this; exact hab this.symm
    · simp only [List.mem_flatMap, List.mem_map] at hf1 hf2
      rcases hf1 with ⟨_, _, _, _, _, _, rfl⟩; rcases hf2 with ⟨_, _, _, _, _, _, hy⟩
      have := congrFun hy 0; simp at this; exact hab this.symm
  exact h4 (allSignedCoords d) hsc

private theorem mem_allDirs4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) : dirs ∈ allDirs4 d := by
  have hsc : ∀ sc : SignedCoord d, sc ∈ allSignedCoords d := by
    intro ⟨i, b⟩; unfold allSignedCoords
    rw [List.mem_flatMap]
    refine ⟨i, List.mem_finRange i, ?_⟩
    cases b <;> simp
  unfold allDirs4
  rw [List.mem_flatMap]; refine ⟨dirs 0, hsc _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨dirs 1, hsc _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨dirs 2, hsc _, ?_⟩
  rw [List.mem_map]; refine ⟨dirs 3, hsc _, ?_⟩
  funext i; fin_cases i <;> rfl

private theorem allDynKeys_nodup (d D : ℕ) : (allDynKeys d D).Nodup := by
  have hsc : (allSignedCoords d).Nodup := by
    unfold allSignedCoords
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => by simp, List.Pairwise.imp (fun {a b} hab x hx hy => ?_) (List.nodup_finRange d)⟩
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h1 | h1 <;> exact hab (congrArg Prod.fst h1)
  unfold allDynKeys
  rw [List.nodup_flatMap]
  refine ⟨fun dep _ => ?_, List.Pairwise.imp (fun {a b} hab x hx hy => ?_) (List.nodup_finRange D)⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun dirs _ => ?_, List.Pairwise.imp (fun {a b} hab x hx hy => ?_) (allDirs4_nodup d)⟩
    · exact hsc.map (fun x y hxy => by injection hxy with _ h2; injection h2)
    · simp only [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩
      injection h with _ h2; injection h2 with h3 _; exact hab h3.symm
  · simp only [List.mem_flatMap, List.mem_map] at hx hy
    rcases hx with ⟨_, _, _, _, rfl⟩; rcases hy with ⟨_, _, _, _, h⟩
    injection h with h1 _; exact hab h1.symm

private theorem mem_allDynKeys {d D : ℕ} (k : Fin D × (Fin 4 → SignedCoord d) × SignedCoord d) :
    k ∈ allDynKeys d D := by
  have hsc : ∀ sc : SignedCoord d, sc ∈ allSignedCoords d := by
    intro ⟨i, b⟩; unfold allSignedCoords
    rw [List.mem_flatMap]; refine ⟨i, List.mem_finRange i, ?_⟩; cases b <;> simp
  rcases k with ⟨dep, dirs, dir5⟩
  unfold allDynKeys
  rw [List.mem_flatMap]; refine ⟨dep, List.mem_finRange dep, ?_⟩
  rw [List.mem_flatMap]; refine ⟨dirs, mem_allDirs4 dirs, ?_⟩
  rw [List.mem_map]; exact ⟨dir5, hsc dir5, rfl⟩

private theorem sum_allDirs4_eq_univ {d : ℕ} (f : (Fin 4 → SignedCoord d) → ℚ) :
    ((allDirs4 d).map f).sum = ∑ dirs : Fin 4 → SignedCoord d, f dirs := by
  rw [← List.sum_toFinset _ (allDirs4_nodup d)]
  have hto : (allDirs4 d).toFinset = Finset.univ := by
    ext x; simp [mem_allDirs4]
  rw [hto]

private theorem sum_allDynKeys_eq_univ {d D : ℕ} (f : Fin D → (Fin 4 → SignedCoord d) → SignedCoord d → ℚ) :
    ((allDynKeys d D).map fun k => f k.1 k.2.1 k.2.2).sum =
      ∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d, f dep dirs dir5 := by
  rw [← List.sum_toFinset _ (allDynKeys_nodup d D)]
  have hto : (allDynKeys d D).toFinset = Finset.univ := by
    ext x; simp [mem_allDynKeys]
  rw [hto, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro dep _
  rw [Fintype.sum_prod_type]

private theorem list_map_sum_div {α : Type*} (L : List α) (f : α → ℤ) (den : ℚ) :
    ((L.map f).sum : ℚ) / den = (L.map fun x => (f x : ℚ) / den).sum := by
  induction L with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, add_div, ih]

theorem evalPhiAndSubgradZ_eq {N d D Q_denom : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    (evalPhiAndSubgrad (zst.toCompressedState Q_denom) (fun i => (uNum i : ℚ) / (Du : ℚ))).1 =
      (evalPhiAndSubgradZ zst uNum Du).1 / ((Q_denom : ℚ) * (Du : ℚ)) ∧
    ∀ i : Fin d,
      (evalPhiAndSubgrad (zst.toCompressedState Q_denom) (fun i => (uNum i : ℚ) / (Du : ℚ))).2 i =
        (evalPhiAndSubgradZ zst uNum Du).2 i / (Q_denom : ℚ) := by
  constructor
  · unfold evalPhiAndSubgrad evalPhiAndSubgradZ evalPhiZVal ZCompressedState.toCompressedState
    dsimp only
    simp only [foldl_add_eq_sum, zero_add, Int.cast_add, add_div, list_map_sum_div]
    congr 1
    · rw [sum_allDirs4_eq_univ]
      apply Finset.sum_congr rfl; intro dirs _
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro c _
      exact evalCellConst4ZVal_eq dirs c.τ0 c.wInt c.dbm uNum hDu
    · rw [sum_allDynKeys_eq_univ (f := fun dep dirs dir5 =>
        ((zst.dynamicCells dep dirs dir5).map fun c => (evalCell5ZVal dirs c.regime c.wInt c.dbm uNum Du : ℚ) / ((Q_denom : ℚ) * (Du : ℚ))).sum)]
      apply Finset.sum_congr rfl; intro dep _
      apply Finset.sum_congr rfl; intro dirs _
      apply Finset.sum_congr rfl; intro dir5 _
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro c _
      exact evalCell5ZVal_eq dirs c.regime c.wInt c.dbm uNum hDu
  · intro i
    unfold evalPhiAndSubgrad evalPhiAndSubgradZ evalPhiZGrad ZCompressedState.toCompressedState
    dsimp only
    simp only [foldl_add_eq_sum, zero_add, Int.cast_add, add_div, list_map_sum_div]
    congr 1
    · rw [sum_allDirs4_eq_univ]
      apply Finset.sum_congr rfl; intro dirs _
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro c _
      exact evalCellConst4ZGrad_eq dirs c.τ0 c.wInt c.dbm uNum hDu i
    · rw [sum_allDynKeys_eq_univ (f := fun dep dirs dir5 =>
        ((zst.dynamicCells dep dirs dir5).map fun c => (evalCell5ZGrad dirs c.regime c.wInt c.dbm uNum Du i : ℚ) / (Q_denom : ℚ)).sum)]
      apply Finset.sum_congr rfl; intro dep _
      apply Finset.sum_congr rfl; intro dirs _
      apply Finset.sum_congr rfl; intro dir5 _
      rw [List.map_map]
      congr 1; apply List.map_congr_left; intro c _
      exact evalCell5ZGrad_eq dirs c.regime c.wInt c.dbm uNum hDu i

/-! ## 3. `BitPoly` Compilation of `evalPhiAndSubgradZ` -/

/-- Encode an integer vector `u : Fin d → ℤ` as a framed list of `encZ (u i)`. -/
def encodeVecInt {d : ℕ} (u : Fin d → ℤ) : List Bool :=
  encodeFramedList ((List.finRange d).map fun i => encZ (u i))

/-- Evaluate `signValZ dir.2 * uNum dir.1` from `encodeVecInt uNum` and `encodeSignedCoord dir`. -/
def signedCoordIntValBits (encU encDir : List Bool) : List Bool :=
  let v := framedNth encU (fstBits encDir)
  bitIf (sndBits encDir) v (intNegBits v)

theorem BitPoly.signedCoordIntValBits {m : ℕ} {encU encDir : (Fin m → List Bool) → List Bool}
    (hU : BitPoly encU) (hD : BitPoly encDir) :
    BitPoly (fun v => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (encDir v)) := by
  have hv := BitPoly.framedNth hU (BitPoly.fstBits hD)
  exact (BitPoly.bitIf (BitPoly.sndBits hD) hv (BitPoly.intNegBits hv)).of_eq fun _ => rfl

theorem signedCoordIntValBits_eq {d : ℕ} (u : Fin d → ℤ) (sc : SignedCoord d) :
    signedCoordIntValBits (encodeVecInt u) (encodeSignedCoord sc) =
      encZ (signValZ sc.2 * u sc.1) := by
  unfold signedCoordIntValBits encodeVecInt encodeSignedCoord
  simp only [fstBits_pack2, sndBits_pack2]
  rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length, sc.1.isLt])]
  have hget : (((List.finRange d).map fun i => encZ (u i))[sc.1.val]'(by simp [sc.1.isLt])) = encZ (u sc.1) := by
    simp
  simp only [unaryConst_length, hget]
  cases sc.2 <;> simp [signValZ, bitIf, intNegBits_eq]

/-- Binary `2 * Du` from `natToBin Du`: `(intMulBits (encZ 2) (false :: encDuBin)).tail`. -/
def twoMulBinBits (encDuBin : List Bool) : List Bool :=
  (intMulBits (encZ 2) (false :: encDuBin)).tail

theorem BitPoly.twoMulBinBits {m : ℕ} {encDu : (Fin m → List Bool) → List Bool}
    (hDu : BitPoly encDu) :
    BitPoly (fun v => BitPolyFearnleyEval.twoMulBinBits (encDu v)) :=
  BitPoly.tail (BitPoly.intMulBits (BitPoly.const (encZ 2))
    (BitPoly.append (BitPoly.const [false]) hDu))

theorem twoMulBinBits_eq (Du : ℕ) :
    twoMulBinBits (natToBin Du) = natToBin (2 * Du) := by
  unfold twoMulBinBits
  have h1 : false :: natToBin Du = encZ (Du : ℤ) := by
    unfold encZ BitPolyFearnleyPrim.encodeInt; simp
  rw [h1, intMulBits_eq]
  have h2 : (2 : ℤ) * (Du : ℤ) = ((2 * Du : ℕ) : ℤ) := by push_cast; ring
  rw [h2]
  rfl

/-- `BitPoly` `strictHalfGtZ`, `strictHalfLtZ`, `halfFloorZ` taking `encZ a` and `natToBin (2 * Du)`. -/
def strictHalfGtZBits (encA encTwoDuBin : List Bool) : List Bool :=
  intAddBits (intFloorDivPosBits encA encTwoDuBin) (encZ 1)

def strictHalfLtZBits (encA encTwoDuBin : List Bool) : List Bool :=
  intFloorDivPosBits (intSubBits encA (encZ 1)) encTwoDuBin

def halfFloorZBits (encA encTwoDuBin : List Bool) : List Bool :=
  intFloorDivPosBits encA encTwoDuBin

theorem BitPoly.strictHalfGtZBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.strictHalfGtZBits (a v) (b v)) :=
  BitPoly.intAddBits (BitPoly.intFloorDivPosBits ha hb) (BitPoly.const (encZ 1))

theorem BitPoly.strictHalfLtZBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.strictHalfLtZBits (a v) (b v)) :=
  BitPoly.intFloorDivPosBits (BitPoly.intSubBits ha (BitPoly.const (encZ 1))) hb

theorem BitPoly.halfFloorZBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.halfFloorZBits (a v) (b v)) :=
  BitPoly.intFloorDivPosBits ha hb

theorem strictHalfGtZBits_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    strictHalfGtZBits (encZ a) (natToBin (2 * Du)) = encZ (strictHalfGtZ a Du) := by
  unfold strictHalfGtZBits strictHalfGtZ
  rw [intFloorDivPosBits_eq a (2 * Du) (by omega), intAddBits_eq]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

theorem strictHalfLtZBits_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    strictHalfLtZBits (encZ a) (natToBin (2 * Du)) = encZ (strictHalfLtZ a Du) := by
  unfold strictHalfLtZBits strictHalfLtZ
  rw [intSubBits_eq, intFloorDivPosBits_eq (a - 1) (2 * Du) (by omega)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

theorem halfFloorZBits_eq (a : ℤ) {Du : ℕ} (hDu : 0 < Du) :
    halfFloorZBits (encZ a) (natToBin (2 * Du)) = encZ (halfFloorZ a Du) := by
  unfold halfFloorZBits halfFloorZ
  rw [intFloorDivPosBits_eq a (2 * Du) (by omega)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]

/-- Shared argmax-tie-breaking loop for restricting a `k`-dim DBM on `m : Fin 4`. -/
def restrictArgmaxTieBits {k : ℕ} (emb : Fin 4 → Fin k) (m : Fin 4)
    (offsBits : Fin 4 → List Bool) (encTwoDuBin encM : List Bool) : List Bool :=
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then
      dbmAddDiffBits k (emb r) (emb m) cur (strictHalfLtZBits (intSubBits (offsBits r) (offsBits m)) encTwoDuBin)
    else if m.val < r.val then
      dbmAddDiffBits k (emb r) (emb m) cur (halfFloorZBits (intSubBits (offsBits r) (offsBits m)) encTwoDuBin)
    else cur) encM

theorem BitPoly.restrictArgmaxTieBits {n k : ℕ} (emb : Fin 4 → Fin k) (m : Fin 4)
    {offsBits : Fin 4 → (Fin n → List Bool) → List Bool}
    {encTwoDu encM : (Fin n → List Bool) → List Bool}
    (hoffs : ∀ r, BitPoly (offsBits r)) (hDu : BitPoly encTwoDu) (hM : BitPoly encM) :
    BitPoly (fun v => BitPolyFearnleyEval.restrictArgmaxTieBits emb m (fun r => offsBits r v) (encTwoDu v) (encM v)) := by
  unfold BitPolyFearnleyEval.restrictArgmaxTieBits
  have hfold : ∀ (L : List (Fin 4)) (init : (Fin n → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun cur r =>
        if r.val < m.val then
          BitPolyFearnleyDBM.dbmAddDiffBits k (emb r) (emb m) cur (BitPolyFearnleyEval.strictHalfLtZBits (intSubBits (offsBits r v) (offsBits m v)) (encTwoDu v))
        else if m.val < r.val then
          BitPolyFearnleyDBM.dbmAddDiffBits k (emb r) (emb m) cur (BitPolyFearnleyEval.halfFloorZBits (intSubBits (offsBits r v) (offsBits m v)) (encTwoDu v))
        else cur) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      by_cases h1 : r.val < m.val
      · simp only [h1, ↓reduceIte]
        exact ih _ (BitPoly.dbmAddDiffBits k (emb r) (emb m) hinit
          (BitPoly.strictHalfLtZBits (BitPoly.intSubBits (hoffs r) (hoffs m)) hDu))
      · simp only [h1, ↓reduceIte]
        by_cases h2 : m.val < r.val
        · simp only [h2, ↓reduceIte]
          exact ih _ (BitPoly.dbmAddDiffBits k (emb r) (emb m) hinit
            (BitPoly.halfFloorZBits (BitPoly.intSubBits (hoffs r) (hoffs m)) hDu))
        · simp only [h2, ↓reduceIte]; exact ih _ hinit
  exact hfold (List.finRange 4) encM hM

private theorem restrictArgmaxTieBits_eq {k : ℕ} (emb : Fin 4 → Fin k) (m : Fin 4)
    (offs : Fin 4 → ℤ) {Du : ℕ} (hDu : 0 < Du) (M : DBM k) :
    restrictArgmaxTieBits emb m (fun r => encZ (offs r)) (natToBin (2 * Du)) (encodeDBM M) =
      encodeDBM ((List.finRange 4).foldl (fun cur r =>
        if r.val < m.val then cur.addDiff (emb r) (emb m) (strictHalfLtZ (offs r - offs m) Du)
        else if m.val < r.val then cur.addDiff (emb r) (emb m) (halfFloorZ (offs r - offs m) Du)
        else cur) M) := by
  unfold restrictArgmaxTieBits
  have hfold : ∀ (L : List (Fin 4)) (acc : DBM k),
      L.foldl (fun cur r =>
        if r.val < m.val then
          dbmAddDiffBits k (emb r) (emb m) cur (strictHalfLtZBits (intSubBits (encZ (offs r)) (encZ (offs m))) (natToBin (2 * Du)))
        else if m.val < r.val then
          dbmAddDiffBits k (emb r) (emb m) cur (halfFloorZBits (intSubBits (encZ (offs r)) (encZ (offs m))) (natToBin (2 * Du)))
        else cur) (encodeDBM acc) =
      encodeDBM (L.foldl (fun cur r =>
        if r.val < m.val then cur.addDiff (emb r) (emb m) (strictHalfLtZ (offs r - offs m) Du)
        else if m.val < r.val then cur.addDiff (emb r) (emb m) (halfFloorZ (offs r - offs m) Du)
        else cur) acc) := by
    intro L; induction L with
    | nil => intro acc; rfl
    | cons r rs ih =>
      intro acc; simp only [List.foldl_cons]
      by_cases h1 : r.val < m.val
      · simp only [h1, ↓reduceIte]
        rw [intSubBits_eq, strictHalfLtZBits_eq _ hDu, dbmAddDiffBits_eq]
        exact ih _
      · simp only [h1, ↓reduceIte]
        by_cases h2 : m.val < r.val
        · simp only [h2, ↓reduceIte]
          rw [intSubBits_eq, halfFloorZBits_eq _ hDu, dbmAddDiffBits_eq]
          exact ih _
        · simp only [h2, ↓reduceIte]; exact ih _
  exact hfold (List.finRange 4) M

/-- `BitPoly` `evalCellConst4ZVal`. -/
def evalCellConst4ZValBits (encDirs4 encUNum encDuBin encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits encUNum (framedNth encDirs4 (unaryConst r.val))
  let encDuZ := false :: encDuBin
  let encTwoDuBin := twoMulBinBits encDuBin
  let encM := p3_1 encCell
  let encW := p3_2 encCell
  let encTau := p3_3 encCell
  (List.finRange 4).foldl (fun acc m =>
    let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits encTau encDuZ)) encTwoDuBin
    let Mm := restrictArgmaxTieBits id m offs encTwoDuBin (dbmAddLoBits 4 m encM lo)
    let cnt := dbmCardBits 4 Mm
    let sumZ := dbmSumCoordBits 4 m Mm
    let term := intMulBits encW
      (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) encDuZ)
        (intMulBits (intAddBits (offs m) (intMulBits encTau encDuZ)) cnt))
    intAddBits acc term) (encZ 0)

theorem BitPoly.evalCellConst4ZValBits {m : ℕ}
    {encD encU encDu encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hU : BitPoly encU) (hDu : BitPoly encDu) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyEval.evalCellConst4ZValBits (encD v) (encU v) (encDu v) (encC v)) := by
  unfold BitPolyFearnleyEval.evalCellConst4ZValBits
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordIntValBits hU (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hDuZ : BitPoly (fun v => false :: encDu v) := BitPoly.append (BitPoly.const [false]) hDu
  have hTwoDu := BitPoly.twoMulBinBits hDu
  have hM := BitPoly.p3_1 hC
  have hW := BitPoly.p3_2 hC
  have hTau := BitPoly.p3_3 hC
  have hfold : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let lo := BitPolyFearnleyEval.strictHalfGtZBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
          (intMulBits (p3_3 (encC v)) (false :: encDu v))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits id r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddLoBits 4 r (p3_1 (encC v)) lo)
        let cnt := BitPolyFearnleySum.dbmCardBits 4 Mm
        let sumZ := BitPolyFearnleySum.dbmSumCoordBits 4 r Mm
        let term := intMulBits (p3_2 (encC v))
          (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: encDu v))
            (intMulBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
              (intMulBits (p3_3 (encC v)) (false :: encDu v))) cnt))
        intAddBits acc term) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hlo := BitPoly.strictHalfGtZBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hTau hDuZ)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits id r hoffs hTwoDu (BitPoly.dbmAddLoBits 4 r hM hlo)
      have hcnt := BitPoly.dbmCardBits 4 hMm
      have hsumZ := BitPoly.dbmSumCoordBits 4 r hMm
      have hterm := BitPoly.intMulBits hW
        (BitPoly.intSubBits (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 2)) hsumZ) hDuZ)
          (BitPoly.intMulBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hTau hDuZ)) hcnt))
      exact ih _ (BitPoly.intAddBits hinit hterm)
  exact hfold (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0))

theorem evalCellConst4ZValBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (c : ZDefaultCell) :
    evalCellConst4ZValBits (encodeDirs4 dirs) (encodeVecInt uNum) (natToBin Du) (encodeZDefaultCell c) =
      encZ (evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) := by
  unfold evalCellConst4ZValBits evalCellConst4ZVal
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hDuZ : false :: natToBin Du = encZ (Du : ℤ) := by
    unfold encZ BitPolyFearnleyPrim.encodeInt; simp
  have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
      L.foldl (fun a m =>
        let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
        let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
        let Mm := restrictArgmaxTieBits id m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 4 m (p3_1 (encodeZDefaultCell c)) lo)
        let cnt := dbmCardBits 4 Mm
        let sumZ := dbmSumCoordBits 4 m Mm
        let term := intMulBits (p3_2 (encodeZDefaultCell c))
          (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: natToBin Du))
            (intMulBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) cnt))
        intAddBits a term) (encZ acc) =
      encZ (L.foldl (fun a m =>
        let Mm := restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m
        let cnt : ℤ := (Mm.toFinset.card : ℤ)
        let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m
        a + c.wInt * (2 * sumZ * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) * cnt)) acc) := by
    intro L; induction L with
    | nil => intro acc; rfl
    | cons m ms ih =>
      intro acc; simp only [List.foldl_cons]
      have hstep_eq : (let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
        let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
        let Mm := restrictArgmaxTieBits id m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 4 m (p3_1 (encodeZDefaultCell c)) lo)
        let cnt := dbmCardBits 4 Mm
        let sumZ := dbmSumCoordBits 4 m Mm
        let term := intMulBits (p3_2 (encodeZDefaultCell c))
          (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: natToBin Du))
            (intMulBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) cnt))
        intAddBits (encZ acc) term) =
        encZ (let Mm := restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m
          let cnt : ℤ := (Mm.toFinset.card : ℤ)
          let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m
          acc + c.wInt * (2 * sumZ * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) * cnt)) := by
        dsimp only
        simp only [encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, hDuZ, twoMulBinBits_eq,
          hdir, signedCoordIntValBits_eq, intMulBits_eq, intAddBits_eq, strictHalfGtZBits_eq _ hDu, dbmAddLoBits_eq]
        rw [restrictArgmaxTieBits_eq id m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
        change intAddBits (encZ acc) (intMulBits (encZ c.wInt)
          (intSubBits (intMulBits (intMulBits (encZ 2) (dbmSumCoordBits 4 m (encodeDBM (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m)))) (encZ (Du : ℤ)))
            (intMulBits (encZ (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)))
              (dbmCardBits 4 (encodeDBM (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m)))))) = _
        rw [dbmCardBits_eq (by norm_num), dbmSumCoordBits_eq (by norm_num)]
        rw [intMulBits_eq, intMulBits_eq, intMulBits_eq, intSubBits_eq, intMulBits_eq, intAddBits_eq]
      rw [hstep_eq]; exact ih _
  exact hfold (List.finRange 4) 0

/-- `BitPoly` `evalCellConst4ZGrad` at unary coordinate index `encI = unaryConst i.val`. -/
def evalCellConst4ZGradBits (encDirs4 encUNum encDuBin encI encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits encUNum (framedNth encDirs4 (unaryConst r.val))
  let encDuZ := false :: encDuBin
  let encTwoDuBin := twoMulBinBits encDuBin
  let encM := p3_1 encCell
  let encW := p3_2 encCell
  let encTau := p3_3 encCell
  (List.finRange 4).foldl (fun acc m =>
    let dir := framedNth encDirs4 (unaryConst m.val)
    let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits encTau encDuZ)) encTwoDuBin
    let Mm := restrictArgmaxTieBits id m offs encTwoDuBin (dbmAddLoBits 4 m encM lo)
    let cnt := dbmCardBits 4 Mm
    let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
    let term := intMulBits (intMulBits encW cnt) negSgn
    bitIf (unaryEqBits encI (fstBits dir)) (intAddBits acc term) acc) (encZ 0)

theorem BitPoly.evalCellConst4ZGradBits {m : ℕ}
    {encD encU encDu encI encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hU : BitPoly encU) (hDu : BitPoly encDu)
    (hI : BitPoly encI) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyEval.evalCellConst4ZGradBits (encD v) (encU v) (encDu v) (encI v) (encC v)) := by
  unfold BitPolyFearnleyEval.evalCellConst4ZGradBits
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordIntValBits hU (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hDuZ : BitPoly (fun v => false :: encDu v) := BitPoly.append (BitPoly.const [false]) hDu
  have hTwoDu := BitPoly.twoMulBinBits hDu
  have hM := BitPoly.p3_1 hC
  have hW := BitPoly.p3_2 hC
  have hTau := BitPoly.p3_3 hC
  have hfold : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let dir := framedNth (encD v) (unaryConst r.val)
        let lo := BitPolyFearnleyEval.strictHalfGtZBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
          (intMulBits (p3_3 (encC v)) (false :: encDu v))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits id r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddLoBits 4 r (p3_1 (encC v)) lo)
        let cnt := BitPolyFearnleySum.dbmCardBits 4 Mm
        let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
        let term := intMulBits (intMulBits (p3_2 (encC v)) cnt) negSgn
        bitIf (unaryEqBits (encI v) (fstBits dir)) (intAddBits acc term) acc) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hdir := BitPoly.framedNth hD (BitPoly.const (unaryConst r.val))
      have hlo := BitPoly.strictHalfGtZBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hTau hDuZ)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits id r hoffs hTwoDu (BitPoly.dbmAddLoBits 4 r hM hlo)
      have hcnt := BitPoly.dbmCardBits 4 hMm
      have hneg := BitPoly.bitIf (BitPoly.sndBits hdir) (BitPoly.const (encZ (-1))) (BitPoly.const (encZ 1))
      have hterm := BitPoly.intMulBits (BitPoly.intMulBits hW hcnt) hneg
      exact ih _ (BitPoly.bitIf (BitPoly.unaryEqBits hI (BitPoly.fstBits hdir)) (BitPoly.intAddBits hinit hterm) hinit)
  exact hfold (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0))

theorem evalCellConst4ZGradBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) (c : ZDefaultCell) :
    evalCellConst4ZGradBits (encodeDirs4 dirs) (encodeVecInt uNum) (natToBin Du) (unaryConst i.val) (encodeZDefaultCell c) =
      encZ (evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) := by
  unfold evalCellConst4ZGradBits evalCellConst4ZGrad
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hDuZ : false :: natToBin Du = encZ (Du : ℤ) := by
    unfold encZ BitPolyFearnleyPrim.encodeInt; simp
  have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
      L.foldl (fun a m =>
        let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
        let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
        let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
        let Mm := restrictArgmaxTieBits id m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 4 m (p3_1 (encodeZDefaultCell c)) lo)
        let cnt := dbmCardBits 4 Mm
        let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
        let term := intMulBits (intMulBits (p3_2 (encodeZDefaultCell c)) cnt) negSgn
        bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits a term) a) (encZ acc) =
      encZ (L.foldl (fun a m =>
        if i = (dirs m).1 then
          let Mm := restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m
          let cnt : ℤ := (Mm.toFinset.card : ℤ)
          a + c.wInt * cnt * (-signValZ (dirs m).2)
        else a) acc) := by
    intro L; induction L with
    | nil => intro acc; rfl
    | cons m ms ih =>
      intro acc; simp only [List.foldl_cons]
      have hstep_eq : (let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
        let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
        let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (p3_3 (encodeZDefaultCell c)) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
        let Mm := restrictArgmaxTieBits id m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 4 m (p3_1 (encodeZDefaultCell c)) lo)
        let cnt := dbmCardBits 4 Mm
        let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
        let term := intMulBits (intMulBits (p3_2 (encodeZDefaultCell c)) cnt) negSgn
        bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits (encZ acc) term) (encZ acc)) =
        encZ (if i = (dirs m).1 then
          let Mm := restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m
          let cnt : ℤ := (Mm.toFinset.card : ℤ)
          acc + c.wInt * cnt * (-signValZ (dirs m).2)
        else acc) := by
        dsimp only
        have hcond : unaryEqBits (unaryConst i.val) (fstBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) =
            if i.val = (dirs m).1.val then [true] else [] := by
          rw [hdir m]; unfold encodeSignedCoord; simp [fstBits_pack2, unaryEqBits_eq, unaryConst_length]
        have hns : bitIf (sndBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) (encZ (-1)) (encZ 1) =
            encZ (-signValZ (dirs m).2) := by
          rw [hdir m]; unfold encodeSignedCoord; simp only [sndBits_pack2]; cases (dirs m).2 <;> rfl
        rw [hcond, hns]
        by_cases hi : i = (dirs m).1
        · have hiv : i.val = (dirs m).1.val := congrArg Fin.val hi
          simp only [hi, hiv, ↓reduceIte, bitIf]
          simp only [encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, hDuZ, twoMulBinBits_eq,
            hdir, signedCoordIntValBits_eq, intMulBits_eq, intAddBits_eq, strictHalfGtZBits_eq _ hDu, dbmAddLoBits_eq]
          rw [restrictArgmaxTieBits_eq id m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
          change intAddBits (encZ acc) (intMulBits (intMulBits (encZ c.wInt)
            (dbmCardBits 4 (encodeDBM (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m)))) (encZ (-signValZ (dirs m).2))) = _
          rw [dbmCardBits_eq (by norm_num), intMulBits_eq, intMulBits_eq, intAddBits_eq]
        · have hiv : ¬ (i.val = (dirs m).1.val) := fun h => hi (Fin.ext h)
          simp only [hi, hiv, ↓reduceIte, bitIf]
      rw [hstep_eq]; exact ih _
  exact hfold (List.finRange 4) 0

/-- `BitPoly` `evalCell5ZVal` (dispatches on `CellRegime` bit of `p3_3 encCell`). -/
def evalCell5ZValBits (encDirs4 encUNum encDuBin encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits encUNum (framedNth encDirs4 (unaryConst r.val))
  let encDuZ := false :: encDuBin
  let encTwoDuBin := twoMulBinBits encDuBin
  let encM := p3_1 encCell
  let encW := p3_2 encCell
  let encReg := p3_3 encCell
  let encVal := encReg.tail
  let valConst := (List.finRange 4).foldl (fun acc m =>
    let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits encVal encDuZ)) encTwoDuBin
    let Mm := restrictArgmaxTieBits Fin.castSucc m offs encTwoDuBin (dbmAddLoBits 5 m.castSucc encM lo)
    let cnt := dbmCardBits 5 Mm
    let sumZ := dbmSumCoordBits 5 m.castSucc Mm
    let term := intMulBits encW
      (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) encDuZ)
        (intMulBits (intAddBits (offs m) (intMulBits encVal encDuZ)) cnt))
    intAddBits acc term) (encZ 0)
  let valDyn := (List.finRange 4).foldl (fun acc m =>
    let bd := strictHalfLtZBits (intSubBits (intMulBits encVal encDuZ) (offs m)) encTwoDuBin
    let Mm := restrictArgmaxTieBits Fin.castSucc m offs encTwoDuBin (dbmAddDiffBits 5 (Fin.last 4) m.castSucc encM bd)
    let cnt := dbmCardBits 5 Mm
    let sumZm := dbmSumCoordBits 5 m.castSucc Mm
    let sumZ4 := dbmSumCoordBits 5 (Fin.last 4) Mm
    let term := intMulBits encW
      (intSubBits (intMulBits (intMulBits (encZ 2) (intSubBits sumZm sumZ4)) encDuZ)
        (intMulBits (intSubBits (offs m) (intMulBits encVal encDuZ)) cnt))
    intAddBits acc term) (encZ 0)
  bitIf encReg valDyn valConst

theorem BitPoly.evalCell5ZValBits {m : ℕ}
    {encD encU encDu encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hU : BitPoly encU) (hDu : BitPoly encDu) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyEval.evalCell5ZValBits (encD v) (encU v) (encDu v) (encC v)) := by
  unfold BitPolyFearnleyEval.evalCell5ZValBits
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordIntValBits hU (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hDuZ : BitPoly (fun v => false :: encDu v) := BitPoly.append (BitPoly.const [false]) hDu
  have hTwoDu := BitPoly.twoMulBinBits hDu
  have hM := BitPoly.p3_1 hC
  have hW := BitPoly.p3_2 hC
  have hReg := BitPoly.p3_3 hC
  have hVal := BitPoly.tail hReg
  have hfoldC : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let lo := BitPolyFearnleyEval.strictHalfGtZBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
          (intMulBits (p3_3 (encC v)).tail (false :: encDu v))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits Fin.castSucc r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddLoBits 5 r.castSucc (p3_1 (encC v)) lo)
        let cnt := BitPolyFearnleySum.dbmCardBits 5 Mm
        let sumZ := BitPolyFearnleySum.dbmSumCoordBits 5 r.castSucc Mm
        let term := intMulBits (p3_2 (encC v))
          (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: encDu v))
            (intMulBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
              (intMulBits (p3_3 (encC v)).tail (false :: encDu v))) cnt))
        intAddBits acc term) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hlo := BitPoly.strictHalfGtZBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hVal hDuZ)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits Fin.castSucc r hoffs hTwoDu (BitPoly.dbmAddLoBits 5 r.castSucc hM hlo)
      have hcnt := BitPoly.dbmCardBits 5 hMm
      have hsumZ := BitPoly.dbmSumCoordBits 5 r.castSucc hMm
      have hterm := BitPoly.intMulBits hW
        (BitPoly.intSubBits (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 2)) hsumZ) hDuZ)
          (BitPoly.intMulBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hVal hDuZ)) hcnt))
      exact ih _ (BitPoly.intAddBits hinit hterm)
  have hfoldD : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let bd := BitPolyFearnleyEval.strictHalfLtZBits (intSubBits (intMulBits (p3_3 (encC v)).tail (false :: encDu v))
          (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits Fin.castSucc r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddDiffBits 5 (Fin.last 4) r.castSucc (p3_1 (encC v)) bd)
        let cnt := BitPolyFearnleySum.dbmCardBits 5 Mm
        let sumZm := BitPolyFearnleySum.dbmSumCoordBits 5 r.castSucc Mm
        let sumZ4 := BitPolyFearnleySum.dbmSumCoordBits 5 (Fin.last 4) Mm
        let term := intMulBits (p3_2 (encC v))
          (intSubBits (intMulBits (intMulBits (encZ 2) (intSubBits sumZm sumZ4)) (false :: encDu v))
            (intMulBits (intSubBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
              (intMulBits (p3_3 (encC v)).tail (false :: encDu v))) cnt))
        intAddBits acc term) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hbd := BitPoly.strictHalfLtZBits (BitPoly.intSubBits (BitPoly.intMulBits hVal hDuZ) (hoffs r)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits Fin.castSucc r hoffs hTwoDu (BitPoly.dbmAddDiffBits 5 (Fin.last 4) r.castSucc hM hbd)
      have hcnt := BitPoly.dbmCardBits 5 hMm
      have hsumZm := BitPoly.dbmSumCoordBits 5 r.castSucc hMm
      have hsumZ4 := BitPoly.dbmSumCoordBits 5 (Fin.last 4) hMm
      have hterm := BitPoly.intMulBits hW
        (BitPoly.intSubBits (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 2)) (BitPoly.intSubBits hsumZm hsumZ4)) hDuZ)
          (BitPoly.intMulBits (BitPoly.intSubBits (hoffs r) (BitPoly.intMulBits hVal hDuZ)) hcnt))
      exact ih _ (BitPoly.intAddBits hinit hterm)
  exact BitPoly.bitIf hReg
    (hfoldD (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0)))
    (hfoldC (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0)))

theorem evalCell5ZValBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (c : ZDynamicCell) :
    evalCell5ZValBits (encodeDirs4 dirs) (encodeVecInt uNum) (natToBin Du) (encodeZDynamicCell c) =
      encZ (evalCell5ZVal dirs c.regime c.wInt c.dbm uNum Du) := by
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hDuZ : false :: natToBin Du = encZ (Du : ℤ) := by
    unfold encZ BitPolyFearnleyPrim.encodeInt; simp
  have hoffs : (fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))) =
      (fun r => encZ (signValZ (dirs r).2 * uNum (dirs r).1)) := by
    funext r; rw [hdir r, signedCoordIntValBits_eq]
  rcases c with ⟨M, wInt, reg⟩
  cases reg with
  | constTau τ0 =>
    unfold evalCell5ZValBits evalCell5ZVal evalCellConst5ZVal
    dsimp only
    simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeRegime, List.tail_cons, bitIf]
    have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
        L.foldl (fun a m =>
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 5 m.castSucc (encodeDBM M) lo)
          let cnt := dbmCardBits 5 Mm
          let sumZ := dbmSumCoordBits 5 m.castSucc Mm
          let term := intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: natToBin Du))
              (intMulBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) cnt))
          intAddBits a term) (encZ acc) =
        encZ (L.foldl (fun a m =>
          let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
          let cnt : ℤ := (Mm.toFinset.card : ℤ)
          let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
          a + wInt * (2 * sumZ * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) * cnt)) acc) := by
      intro L; induction L with
      | nil => intro acc; rfl
      | cons m ms ih =>
        intro acc; simp only [List.foldl_cons]
        have hstep_eq : (let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 5 m.castSucc (encodeDBM M) lo)
          let cnt := dbmCardBits 5 Mm
          let sumZ := dbmSumCoordBits 5 m.castSucc Mm
          let term := intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) sumZ) (false :: natToBin Du))
              (intMulBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) cnt))
          intAddBits (encZ acc) term) =
          encZ (let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            let sumZ : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
            acc + wInt * (2 * sumZ * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) * cnt)) := by
          dsimp only
          simp only [hDuZ, twoMulBinBits_eq, hdir, signedCoordIntValBits_eq, intMulBits_eq, intAddBits_eq,
            strictHalfGtZBits_eq _ hDu, dbmAddLoBits_eq]
          rw [restrictArgmaxTieBits_eq Fin.castSucc m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
          change intAddBits (encZ acc) (intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) (dbmSumCoordBits 5 m.castSucc (encodeDBM (restrictCellConst5Z dirs τ0 uNum Du M m)))) (encZ (Du : ℤ)))
              (intMulBits (encZ (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)))
                (dbmCardBits 5 (encodeDBM (restrictCellConst5Z dirs τ0 uNum Du M m)))))) = _
          rw [dbmCardBits_eq (by norm_num), dbmSumCoordBits_eq (by norm_num)]
          rw [intMulBits_eq, intMulBits_eq, intMulBits_eq, intSubBits_eq, intMulBits_eq, intAddBits_eq]
        rw [hstep_eq]; exact ih _
    exact hfold (List.finRange 4) 0
  | dynTau zAnc =>
    unfold evalCell5ZValBits evalCell5ZVal evalCellDyn5ZVal
    dsimp only
    simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeRegime, List.tail_cons, bitIf]
    have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
        L.foldl (fun a m =>
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let bd := strictHalfLtZBits (intSubBits (intMulBits (encZ zAnc) (false :: natToBin Du)) (offs m)) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddDiffBits 5 (Fin.last 4) m.castSucc (encodeDBM M) bd)
          let cnt := dbmCardBits 5 Mm
          let sumZm := dbmSumCoordBits 5 m.castSucc Mm
          let sumZ4 := dbmSumCoordBits 5 (Fin.last 4) Mm
          let term := intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) (intSubBits sumZm sumZ4)) (false :: natToBin Du))
              (intMulBits (intSubBits (offs m) (intMulBits (encZ zAnc) (false :: natToBin Du))) cnt))
          intAddBits a term) (encZ acc) =
        encZ (L.foldl (fun a m =>
          let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
          let cnt : ℤ := (Mm.toFinset.card : ℤ)
          let sumZm : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
          let sumZ4 : ℤ := ∑ z ∈ Mm.toFinset, z (Fin.last 4)
          a + wInt * (2 * (sumZm - sumZ4) * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)) * cnt)) acc) := by
      intro L; induction L with
      | nil => intro acc; rfl
      | cons m ms ih =>
        intro acc; simp only [List.foldl_cons]
        have hstep_eq : (let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let bd := strictHalfLtZBits (intSubBits (intMulBits (encZ zAnc) (false :: natToBin Du)) (offs m)) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddDiffBits 5 (Fin.last 4) m.castSucc (encodeDBM M) bd)
          let cnt := dbmCardBits 5 Mm
          let sumZm := dbmSumCoordBits 5 m.castSucc Mm
          let sumZ4 := dbmSumCoordBits 5 (Fin.last 4) Mm
          let term := intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) (intSubBits sumZm sumZ4)) (false :: natToBin Du))
              (intMulBits (intSubBits (offs m) (intMulBits (encZ zAnc) (false :: natToBin Du))) cnt))
          intAddBits (encZ acc) term) =
          encZ (let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            let sumZm : ℤ := ∑ z ∈ Mm.toFinset, z m.castSucc
            let sumZ4 : ℤ := ∑ z ∈ Mm.toFinset, z (Fin.last 4)
            acc + wInt * (2 * (sumZm - sumZ4) * (Du : ℤ) - (signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)) * cnt)) := by
          dsimp only
          simp only [hDuZ, twoMulBinBits_eq, hdir, signedCoordIntValBits_eq, intMulBits_eq, intSubBits_eq,
            strictHalfLtZBits_eq _ hDu, dbmAddDiffBits_eq]
          rw [restrictArgmaxTieBits_eq Fin.castSucc m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
          change intAddBits (encZ acc) (intMulBits (encZ wInt)
            (intSubBits (intMulBits (intMulBits (encZ 2) (intSubBits
                (dbmSumCoordBits 5 m.castSucc (encodeDBM (restrictCellDyn5Z dirs zAnc uNum Du M m)))
                (dbmSumCoordBits 5 (Fin.last 4) (encodeDBM (restrictCellDyn5Z dirs zAnc uNum Du M m))))) (encZ (Du : ℤ)))
              (intMulBits (encZ (signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)))
                (dbmCardBits 5 (encodeDBM (restrictCellDyn5Z dirs zAnc uNum Du M m)))))) = _
          rw [dbmCardBits_eq (by norm_num), dbmSumCoordBits_eq (by norm_num), dbmSumCoordBits_eq (by norm_num)]
          rw [intSubBits_eq, intMulBits_eq, intMulBits_eq, intMulBits_eq, intSubBits_eq, intMulBits_eq, intAddBits_eq]
        rw [hstep_eq]; exact ih _
    exact hfold (List.finRange 4) 0

/-- `BitPoly` `evalCell5ZGrad` at unary coordinate index `encI = unaryConst i.val`. -/
def evalCell5ZGradBits (encDirs4 encUNum encDuBin encI encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits encUNum (framedNth encDirs4 (unaryConst r.val))
  let encDuZ := false :: encDuBin
  let encTwoDuBin := twoMulBinBits encDuBin
  let encM := p3_1 encCell
  let encW := p3_2 encCell
  let encReg := p3_3 encCell
  let encVal := encReg.tail
  let gConst := (List.finRange 4).foldl (fun acc m =>
    let dir := framedNth encDirs4 (unaryConst m.val)
    let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits encVal encDuZ)) encTwoDuBin
    let Mm := restrictArgmaxTieBits Fin.castSucc m offs encTwoDuBin (dbmAddLoBits 5 m.castSucc encM lo)
    let cnt := dbmCardBits 5 Mm
    let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
    let term := intMulBits (intMulBits encW cnt) negSgn
    bitIf (unaryEqBits encI (fstBits dir)) (intAddBits acc term) acc) (encZ 0)
  let gDyn := (List.finRange 4).foldl (fun acc m =>
    let dir := framedNth encDirs4 (unaryConst m.val)
    let bd := strictHalfLtZBits (intSubBits (intMulBits encVal encDuZ) (offs m)) encTwoDuBin
    let Mm := restrictArgmaxTieBits Fin.castSucc m offs encTwoDuBin (dbmAddDiffBits 5 (Fin.last 4) m.castSucc encM bd)
    let cnt := dbmCardBits 5 Mm
    let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
    let term := intMulBits (intMulBits encW cnt) negSgn
    bitIf (unaryEqBits encI (fstBits dir)) (intAddBits acc term) acc) (encZ 0)
  bitIf encReg gDyn gConst

theorem BitPoly.evalCell5ZGradBits {m : ℕ}
    {encD encU encDu encI encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hU : BitPoly encU) (hDu : BitPoly encDu)
    (hI : BitPoly encI) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyEval.evalCell5ZGradBits (encD v) (encU v) (encDu v) (encI v) (encC v)) := by
  unfold BitPolyFearnleyEval.evalCell5ZGradBits
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordIntValBits hU (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hDuZ : BitPoly (fun v => false :: encDu v) := BitPoly.append (BitPoly.const [false]) hDu
  have hTwoDu := BitPoly.twoMulBinBits hDu
  have hM := BitPoly.p3_1 hC
  have hW := BitPoly.p3_2 hC
  have hReg := BitPoly.p3_3 hC
  have hVal := BitPoly.tail hReg
  have hfoldC : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let dir := framedNth (encD v) (unaryConst r.val)
        let lo := BitPolyFearnleyEval.strictHalfGtZBits (intAddBits (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))
          (intMulBits (p3_3 (encC v)).tail (false :: encDu v))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits Fin.castSucc r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddLoBits 5 r.castSucc (p3_1 (encC v)) lo)
        let cnt := BitPolyFearnleySum.dbmCardBits 5 Mm
        let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
        let term := intMulBits (intMulBits (p3_2 (encC v)) cnt) negSgn
        bitIf (unaryEqBits (encI v) (fstBits dir)) (intAddBits acc term) acc) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hdir := BitPoly.framedNth hD (BitPoly.const (unaryConst r.val))
      have hlo := BitPoly.strictHalfGtZBits (BitPoly.intAddBits (hoffs r) (BitPoly.intMulBits hVal hDuZ)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits Fin.castSucc r hoffs hTwoDu (BitPoly.dbmAddLoBits 5 r.castSucc hM hlo)
      have hcnt := BitPoly.dbmCardBits 5 hMm
      have hneg := BitPoly.bitIf (BitPoly.sndBits hdir) (BitPoly.const (encZ (-1))) (BitPoly.const (encZ 1))
      have hterm := BitPoly.intMulBits (BitPoly.intMulBits hW hcnt) hneg
      exact ih _ (BitPoly.bitIf (BitPoly.unaryEqBits hI (BitPoly.fstBits hdir)) (BitPoly.intAddBits hinit hterm) hinit)
  have hfoldD : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        let dir := framedNth (encD v) (unaryConst r.val)
        let bd := BitPolyFearnleyEval.strictHalfLtZBits (intSubBits (intMulBits (p3_3 (encC v)).tail (false :: encDu v))
          (BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst r.val)))) (BitPolyFearnleyEval.twoMulBinBits (encDu v))
        let Mm := BitPolyFearnleyEval.restrictArgmaxTieBits Fin.castSucc r
          (fun j => BitPolyFearnleyEval.signedCoordIntValBits (encU v) (framedNth (encD v) (unaryConst j.val)))
          (BitPolyFearnleyEval.twoMulBinBits (encDu v)) (BitPolyFearnleyDBM.dbmAddDiffBits 5 (Fin.last 4) r.castSucc (p3_1 (encC v)) bd)
        let cnt := BitPolyFearnleySum.dbmCardBits 5 Mm
        let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
        let term := intMulBits (intMulBits (p3_2 (encC v)) cnt) negSgn
        bitIf (unaryEqBits (encI v) (fstBits dir)) (intAddBits acc term) acc) (init v)) := by
    intro L; induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit; simp only [List.foldl_cons]
      have hdir := BitPoly.framedNth hD (BitPoly.const (unaryConst r.val))
      have hbd := BitPoly.strictHalfLtZBits (BitPoly.intSubBits (BitPoly.intMulBits hVal hDuZ) (hoffs r)) hTwoDu
      have hMm := BitPoly.restrictArgmaxTieBits Fin.castSucc r hoffs hTwoDu (BitPoly.dbmAddDiffBits 5 (Fin.last 4) r.castSucc hM hbd)
      have hcnt := BitPoly.dbmCardBits 5 hMm
      have hneg := BitPoly.bitIf (BitPoly.sndBits hdir) (BitPoly.const (encZ (-1))) (BitPoly.const (encZ 1))
      have hterm := BitPoly.intMulBits (BitPoly.intMulBits hW hcnt) hneg
      exact ih _ (BitPoly.bitIf (BitPoly.unaryEqBits hI (BitPoly.fstBits hdir)) (BitPoly.intAddBits hinit hterm) hinit)
  exact BitPoly.bitIf hReg
    (hfoldD (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0)))
    (hfoldC (List.finRange 4) (fun _ => encZ 0) (BitPoly.const (encZ 0)))

theorem evalCell5ZGradBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) (c : ZDynamicCell) :
    evalCell5ZGradBits (encodeDirs4 dirs) (encodeVecInt uNum) (natToBin Du) (unaryConst i.val) (encodeZDynamicCell c) =
      encZ (evalCell5ZGrad dirs c.regime c.wInt c.dbm uNum Du i) := by
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hDuZ : false :: natToBin Du = encZ (Du : ℤ) := by
    unfold encZ BitPolyFearnleyPrim.encodeInt; simp
  have hoffs : (fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))) =
      (fun r => encZ (signValZ (dirs r).2 * uNum (dirs r).1)) := by
    funext r; rw [hdir r, signedCoordIntValBits_eq]
  rcases c with ⟨M, wInt, reg⟩
  cases reg with
  | constTau τ0 =>
    unfold evalCell5ZGradBits evalCell5ZGrad evalCellConst5ZGrad
    dsimp only
    simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeRegime, List.tail_cons, bitIf]
    have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
        L.foldl (fun a m =>
          let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 5 m.castSucc (encodeDBM M) lo)
          let cnt := dbmCardBits 5 Mm
          let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
          let term := intMulBits (intMulBits (encZ wInt) cnt) negSgn
          bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits a term) a) (encZ acc) =
        encZ (L.foldl (fun a m =>
          if i = (dirs m).1 then
            let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            a + wInt * cnt * (-signValZ (dirs m).2)
          else a) acc) := by
      intro L; induction L with
      | nil => intro acc; rfl
      | cons m ms ih =>
        intro acc; simp only [List.foldl_cons]
        have hstep_eq : (let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let lo := strictHalfGtZBits (intAddBits (offs m) (intMulBits (encZ τ0) (false :: natToBin Du))) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddLoBits 5 m.castSucc (encodeDBM M) lo)
          let cnt := dbmCardBits 5 Mm
          let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
          let term := intMulBits (intMulBits (encZ wInt) cnt) negSgn
          bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits (encZ acc) term) (encZ acc)) =
          encZ (if i = (dirs m).1 then
            let Mm := restrictCellConst5Z dirs τ0 uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            acc + wInt * cnt * (-signValZ (dirs m).2)
          else acc) := by
          dsimp only
          have hcond : unaryEqBits (unaryConst i.val) (fstBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) =
              if i.val = (dirs m).1.val then [true] else [] := by
            rw [hdir m]; unfold encodeSignedCoord; simp [fstBits_pack2, unaryEqBits_eq, unaryConst_length]
          have hns : bitIf (sndBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) (encZ (-1)) (encZ 1) =
              encZ (-signValZ (dirs m).2) := by
            rw [hdir m]; unfold encodeSignedCoord; simp only [sndBits_pack2]; cases (dirs m).2 <;> rfl
          rw [hcond, hns]
          by_cases hi : i = (dirs m).1
          · have hiv : i.val = (dirs m).1.val := congrArg Fin.val hi
            simp only [hi, hiv, ↓reduceIte, bitIf]
            simp only [hDuZ, twoMulBinBits_eq, hdir, signedCoordIntValBits_eq, intMulBits_eq, intAddBits_eq,
              strictHalfGtZBits_eq _ hDu, dbmAddLoBits_eq]
            rw [restrictArgmaxTieBits_eq Fin.castSucc m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
            change intAddBits (encZ acc) (intMulBits (intMulBits (encZ wInt)
              (dbmCardBits 5 (encodeDBM (restrictCellConst5Z dirs τ0 uNum Du M m)))) (encZ (-signValZ (dirs m).2))) = _
            rw [dbmCardBits_eq (by norm_num), intMulBits_eq, intMulBits_eq, intAddBits_eq]
          · have hiv : ¬ (i.val = (dirs m).1.val) := fun h => hi (Fin.ext h)
            simp only [hi, hiv, ↓reduceIte, bitIf]
        rw [hstep_eq]; exact ih _
    exact hfold (List.finRange 4) 0
  | dynTau zAnc =>
    unfold evalCell5ZGradBits evalCell5ZGrad evalCellDyn5ZGrad
    dsimp only
    simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeRegime, List.tail_cons, bitIf]
    have hfold : ∀ (L : List (Fin 4)) (acc : ℤ),
        L.foldl (fun a m =>
          let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let bd := strictHalfLtZBits (intSubBits (intMulBits (encZ zAnc) (false :: natToBin Du)) (offs m)) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddDiffBits 5 (Fin.last 4) m.castSucc (encodeDBM M) bd)
          let cnt := dbmCardBits 5 Mm
          let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
          let term := intMulBits (intMulBits (encZ wInt) cnt) negSgn
          bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits a term) a) (encZ acc) =
        encZ (L.foldl (fun a m =>
          if i = (dirs m).1 then
            let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            a + wInt * cnt * (-signValZ (dirs m).2)
          else a) acc) := by
      intro L; induction L with
      | nil => intro acc; rfl
      | cons m ms ih =>
        intro acc; simp only [List.foldl_cons]
        have hstep_eq : (let dir := framedNth (encodeDirs4 dirs) (unaryConst m.val)
          let offs : Fin 4 → List Bool := fun r => signedCoordIntValBits (encodeVecInt uNum) (framedNth (encodeDirs4 dirs) (unaryConst r.val))
          let bd := strictHalfLtZBits (intSubBits (intMulBits (encZ zAnc) (false :: natToBin Du)) (offs m)) (twoMulBinBits (natToBin Du))
          let Mm := restrictArgmaxTieBits Fin.castSucc m offs (twoMulBinBits (natToBin Du)) (dbmAddDiffBits 5 (Fin.last 4) m.castSucc (encodeDBM M) bd)
          let cnt := dbmCardBits 5 Mm
          let negSgn := bitIf (sndBits dir) (encZ (-1)) (encZ 1)
          let term := intMulBits (intMulBits (encZ wInt) cnt) negSgn
          bitIf (unaryEqBits (unaryConst i.val) (fstBits dir)) (intAddBits (encZ acc) term) (encZ acc)) =
          encZ (if i = (dirs m).1 then
            let Mm := restrictCellDyn5Z dirs zAnc uNum Du M m
            let cnt : ℤ := (Mm.toFinset.card : ℤ)
            acc + wInt * cnt * (-signValZ (dirs m).2)
          else acc) := by
          dsimp only
          have hcond : unaryEqBits (unaryConst i.val) (fstBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) =
              if i.val = (dirs m).1.val then [true] else [] := by
            rw [hdir m]; unfold encodeSignedCoord; simp [fstBits_pack2, unaryEqBits_eq, unaryConst_length]
          have hns : bitIf (sndBits (framedNth (encodeDirs4 dirs) (unaryConst m.val))) (encZ (-1)) (encZ 1) =
              encZ (-signValZ (dirs m).2) := by
            rw [hdir m]; unfold encodeSignedCoord; simp only [sndBits_pack2]; cases (dirs m).2 <;> rfl
          rw [hcond, hns]
          by_cases hi : i = (dirs m).1
          · have hiv : i.val = (dirs m).1.val := congrArg Fin.val hi
            simp only [hi, hiv, ↓reduceIte, bitIf]
            simp only [hDuZ, twoMulBinBits_eq, hdir, signedCoordIntValBits_eq, intMulBits_eq, intSubBits_eq,
              strictHalfLtZBits_eq _ hDu, dbmAddDiffBits_eq]
            rw [restrictArgmaxTieBits_eq Fin.castSucc m (fun r => signValZ (dirs r).2 * uNum (dirs r).1) hDu]
            change intAddBits (encZ acc) (intMulBits (intMulBits (encZ wInt)
              (dbmCardBits 5 (encodeDBM (restrictCellDyn5Z dirs zAnc uNum Du M m)))) (encZ (-signValZ (dirs m).2))) = _
            rw [dbmCardBits_eq (by norm_num), intMulBits_eq, intMulBits_eq, intAddBits_eq]
          · have hiv : ¬ (i.val = (dirs m).1.val) := fun h => hi (Fin.ext h)
            simp only [hi, hiv, ↓reduceIte, bitIf]
        rw [hstep_eq]; exact ih _
    exact hfold (List.finRange 4) 0

/-! ## 4. Full State `BitPoly` Evaluator `evalPhiAndSubgradZBits` -/

/-- Sum `evalCellConst4ZValBits` over one default bucket. -/
def evalDefBucketValBits (encUNum encDuBin b : List Bool) : List Bool :=
  let dirs := fstBits b
  let cells := sndBits b
  let bd := pad1024 (cells ++ encUNum ++ encDuBin)
  framedFoldBits bd (fun acc c => intAddBits acc (evalCellConst4ZValBits dirs encUNum encDuBin c)) (encZ 0) cells

theorem BitPoly.evalDefBucketValBits {m : ℕ}
    {encU encDu b : (Fin m → List Bool) → List Bool}
    (hU : BitPoly encU) (hDu : BitPoly encDu) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.evalDefBucketValBits (encU v) (encDu v) (b v)) := by
  have hdirs := BitPoly.fstBits hb
  have hcells := BitPoly.sndBits hb
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hcells hU) hDu)
  have hdirs2 : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (b (Fin.tail (Fin.tail w)))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ.succ)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hstep := BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2)))
    (BitPoly.evalCellConst4ZValBits hdirs2 hU2 hDu2 (BitPoly.proj (1 : Fin (m + 2))))
  refine (BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hcells hstep).of_eq fun v => ?_
  unfold BitPolyFearnleyEval.evalDefBucketValBits; dsimp only; congr 1

/-- Sum `evalCell5ZValBits` over one dynamic bucket. -/
def evalDynBucketValBits (encUNum encDuBin b : List Bool) : List Bool :=
  let dirs := fstBits (p3_2 b)
  let cells := p3_3 b
  let bd := pad1024 (cells ++ encUNum ++ encDuBin)
  framedFoldBits bd (fun acc c => intAddBits acc (evalCell5ZValBits dirs encUNum encDuBin c)) (encZ 0) cells

theorem BitPoly.evalDynBucketValBits {m : ℕ}
    {encU encDu b : (Fin m → List Bool) → List Bool}
    (hU : BitPoly encU) (hDu : BitPoly encDu) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.evalDynBucketValBits (encU v) (encDu v) (b v)) := by
  have hdirs := BitPoly.fstBits (BitPoly.p3_2 hb)
  have hcells := BitPoly.p3_3 hb
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hcells hU) hDu)
  have hdirs2 : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (p3_2 (b (Fin.tail (Fin.tail w))))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ.succ)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hstep := BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2)))
    (BitPoly.evalCell5ZValBits hdirs2 hU2 hDu2 (BitPoly.proj (1 : Fin (m + 2))))
  refine (BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hcells hstep).of_eq fun v => ?_
  unfold BitPolyFearnleyEval.evalDynBucketValBits; dsimp only; congr 1

/-- Sum `evalCellConst4ZGradBits` over one default bucket at coordinate `encI`. -/
def evalDefBucketGradBits (encUNum encDuBin encI b : List Bool) : List Bool :=
  let dirs := fstBits b
  let cells := sndBits b
  let bd := pad1024 (cells ++ encUNum ++ encDuBin)
  framedFoldBits bd (fun acc c => intAddBits acc (evalCellConst4ZGradBits dirs encUNum encDuBin encI c)) (encZ 0) cells

theorem BitPoly.evalDefBucketGradBits {m : ℕ}
    {encU encDu encI b : (Fin m → List Bool) → List Bool}
    (hU : BitPoly encU) (hDu : BitPoly encDu) (hI : BitPoly encI) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.evalDefBucketGradBits (encU v) (encDu v) (encI v) (b v)) := by
  have hdirs := BitPoly.fstBits hb
  have hcells := BitPoly.sndBits hb
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hcells hU) hDu)
  have hdirs2 : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (b (Fin.tail (Fin.tail w)))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ.succ)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hI2 : BitPoly (fun w : Fin (m + 2) → List Bool => encI (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hI (fun i => BitPoly.proj i.succ.succ)
  have hstep := BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2)))
    (BitPoly.evalCellConst4ZGradBits hdirs2 hU2 hDu2 hI2 (BitPoly.proj (1 : Fin (m + 2))))
  refine (BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hcells hstep).of_eq fun v => ?_
  unfold BitPolyFearnleyEval.evalDefBucketGradBits; dsimp only; congr 1

/-- Sum `evalCell5ZGradBits` over one dynamic bucket at coordinate `encI`. -/
def evalDynBucketGradBits (encUNum encDuBin encI b : List Bool) : List Bool :=
  let dirs := fstBits (p3_2 b)
  let cells := p3_3 b
  let bd := pad1024 (cells ++ encUNum ++ encDuBin)
  framedFoldBits bd (fun acc c => intAddBits acc (evalCell5ZGradBits dirs encUNum encDuBin encI c)) (encZ 0) cells

theorem BitPoly.evalDynBucketGradBits {m : ℕ}
    {encU encDu encI b : (Fin m → List Bool) → List Bool}
    (hU : BitPoly encU) (hDu : BitPoly encDu) (hI : BitPoly encI) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEval.evalDynBucketGradBits (encU v) (encDu v) (encI v) (b v)) := by
  have hdirs := BitPoly.fstBits (BitPoly.p3_2 hb)
  have hcells := BitPoly.p3_3 hb
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hcells hU) hDu)
  have hdirs2 : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (p3_2 (b (Fin.tail (Fin.tail w))))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ.succ)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hI2 : BitPoly (fun w : Fin (m + 2) → List Bool => encI (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hI (fun i => BitPoly.proj i.succ.succ)
  have hstep := BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2)))
    (BitPoly.evalCell5ZGradBits hdirs2 hU2 hDu2 hI2 (BitPoly.proj (1 : Fin (m + 2))))
  refine (BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hcells hstep).of_eq fun v => ?_
  unfold BitPolyFearnleyEval.evalDynBucketGradBits; dsimp only; congr 1

/-- Evaluate `evalPhiZVal` in `BitPoly`. -/
def evalPhiZValBits (encSt encUNum encDuBin : List Bool) : List Bool :=
  let defB := fstBits encSt
  let dynB := sndBits encSt
  let bd := pad1024 (encSt ++ encUNum ++ encDuBin)
  let defV := framedFoldBits bd (fun acc b => intAddBits acc (evalDefBucketValBits encUNum encDuBin b)) (encZ 0) defB
  let dynV := framedFoldBits bd (fun acc b => intAddBits acc (evalDynBucketValBits encUNum encDuBin b)) (encZ 0) dynB
  intAddBits defV dynV

theorem BitPoly.evalPhiZValBits {m : ℕ}
    {encSt encU encDu : (Fin m → List Bool) → List Bool}
    (hSt : BitPoly encSt) (hU : BitPoly encU) (hDu : BitPoly encDu) :
    BitPoly (fun v => BitPolyFearnleyEval.evalPhiZValBits (encSt v) (encU v) (encDu v)) := by
  have hdefB := BitPoly.fstBits hSt
  have hdynB := BitPoly.sndBits hSt
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hSt hU) hDu)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hdefV := BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hdefB
    (BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2))) (BitPoly.evalDefBucketValBits hU2 hDu2 (BitPoly.proj (1 : Fin (m + 2)))))
  have hdynV := BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hdynB
    (BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2))) (BitPoly.evalDynBucketValBits hU2 hDu2 (BitPoly.proj (1 : Fin (m + 2)))))
  unfold BitPolyFearnleyEval.evalPhiZValBits
  exact BitPoly.intAddBits hdefV hdynV

/-- Evaluate one coordinate `evalPhiZGrad zst uNum Du i` in `BitPoly`. -/
def evalPhiZGradCoordBits (encSt encUNum encDuBin encI : List Bool) : List Bool :=
  let defB := fstBits encSt
  let dynB := sndBits encSt
  let bd := pad1024 (encSt ++ encUNum ++ encDuBin)
  let defG := framedFoldBits bd (fun acc b => intAddBits acc (evalDefBucketGradBits encUNum encDuBin encI b)) (encZ 0) defB
  let dynG := framedFoldBits bd (fun acc b => intAddBits acc (evalDynBucketGradBits encUNum encDuBin encI b)) (encZ 0) dynB
  intAddBits defG dynG

theorem BitPoly.evalPhiZGradCoordBits {m : ℕ}
    {encSt encU encDu encI : (Fin m → List Bool) → List Bool}
    (hSt : BitPoly encSt) (hU : BitPoly encU) (hDu : BitPoly encDu) (hI : BitPoly encI) :
    BitPoly (fun v => BitPolyFearnleyEval.evalPhiZGradCoordBits (encSt v) (encU v) (encDu v) (encI v)) := by
  have hdefB := BitPoly.fstBits hSt
  have hdynB := BitPoly.sndBits hSt
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hSt hU) hDu)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hDu2 : BitPoly (fun w : Fin (m + 2) → List Bool => encDu (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ.succ)
  have hI2 : BitPoly (fun w : Fin (m + 2) → List Bool => encI (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hI (fun i => BitPoly.proj i.succ.succ)
  have hdefG := BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hdefB
    (BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2))) (BitPoly.evalDefBucketGradBits hU2 hDu2 hI2 (BitPoly.proj (1 : Fin (m + 2)))))
  have hdynG := BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hdynB
    (BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2))) (BitPoly.evalDynBucketGradBits hU2 hDu2 hI2 (BitPoly.proj (1 : Fin (m + 2)))))
  unfold BitPolyFearnleyEval.evalPhiZGradCoordBits
  exact BitPoly.intAddBits hdefG hdynG

/-- Complete `BitPoly` `evalPhiAndSubgradZ`: returns `pack2 (encZ valNum) (encodeVecInt gradNum)`. -/
def evalPhiAndSubgradZBits (encD encSt encUNum encDuBin : List Bool) : List Bool :=
  let valB := evalPhiZValBits encSt encUNum encDuBin
  let bdG := padGiga2 encD (encSt ++ encUNum ++ encDuBin)
  let gradB := framedMapBits bdG (fun encI => evalPhiZGradCoordBits encSt encUNum encDuBin encI) (unaryRangeBits encD)
  pack2 valB gradB

theorem BitPoly.evalPhiAndSubgradZBits {m : ℕ}
    {encD encSt encU encDu : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hSt : BitPoly encSt) (hU : BitPoly encU) (hDu : BitPoly encDu) :
    BitPoly (fun v => BitPolyFearnleyEval.evalPhiAndSubgradZBits (encD v) (encSt v) (encU v) (encDu v)) := by
  have hval := BitPoly.evalPhiZValBits hSt hU hDu
  have hbdG := BitPoly.padGiga2 hD (BitPoly.append (BitPoly.append hSt hU) hDu)
  have hSt1 : BitPoly (fun w : Fin (m + 1) → List Bool => encSt (Fin.tail w)) :=
    BitPoly.comp hSt (fun i => BitPoly.proj i.succ)
  have hU1 : BitPoly (fun w : Fin (m + 1) → List Bool => encU (Fin.tail w)) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ)
  have hDu1 : BitPoly (fun w : Fin (m + 1) → List Bool => encDu (Fin.tail w)) :=
    BitPoly.comp hDu (fun i => BitPoly.proj i.succ)
  have hgrad := BitPoly.framedMapBits hbdG
    (BitPoly.evalPhiZGradCoordBits hSt1 hU1 hDu1 (BitPoly.proj (0 : Fin (m + 1))))
    (BitPoly.unaryRangeBits hD)
  unfold BitPolyFearnleyEval.evalPhiAndSubgradZBits
  exact BitPoly.pack2 hval hgrad

/-! ## 5. Exactness of `evalPhiAndSubgradZBits` -/

private theorem frame_length_ge_add_one (x : List Bool) : x.length + 1 ≤ (frame x).length := by
  rw [frame_eq, List.length_append]
  have h : 1 ≤ (EntropyGames.encodeNat x.length).length := by
    unfold EntropyGames.encodeNat; simp
  omega

private theorem encodeFramedList_mem_length_le {L : List (List Bool)} {a : List Bool} (ha : a ∈ L) :
    a.length ≤ (encodeFramedList L).length := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encodeFramedList_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hx
    · have := frame_length_ge_add_one a; omega
    · have := ih hx; omega

private theorem dbm_coord_natAbs_lt_two_pow {k : ℕ} (M : DBM k) (z : Fin k → ℤ)
    (hz : z ∈ M.toFinset) (j : Fin k) :
    (z j).natAbs < 2 ^ (encodeDBM M).length := by
  rw [DBM.mem_toFinset] at hz
  have ⟨hlo, hhi⟩ := hz.1 j
  have hlo_len : (encZ (M.lo j)).length ≤ (encodeDBM M).length := by
    have hmem : encZ (M.lo j) ∈ (List.finRange k).map (fun r => encZ (M.lo r)) :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have h1 := encodeFramedList_mem_length_le hmem
    unfold encodeDBM pack3 pack2; simp only [List.length_append]
    have h2 := frame_length_ge_add_one (encodeFramedList ((List.finRange k).map fun r => encZ (M.lo r)))
    omega
  have hhi_len : (encZ (M.hi j)).length ≤ (encodeDBM M).length := by
    have hmem : encZ (M.hi j) ∈ (List.finRange k).map (fun r => encZ (M.hi r)) :=
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
    have h1 := encodeFramedList_mem_length_le hmem
    unfold encodeDBM pack3 pack2; simp only [List.length_append]
    have h2 := frame_length_ge_add_one (encodeFramedList ((List.finRange k).map fun r => encZ (M.hi r)))
    omega
  have hlo_lt : (M.lo j).natAbs < 2 ^ (encodeDBM M).length := by
    have h1 := nat_lt_two_pow_natToBin_length (M.lo j).natAbs
    have h2 : (natToBin (M.lo j).natAbs).length ≤ (encodeDBM M).length := by
      unfold encZ BitPolyFearnleyPrim.encodeInt at hlo_len; simp at hlo_len; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hhi_lt : (M.hi j).natAbs < 2 ^ (encodeDBM M).length := by
    have h1 := nat_lt_two_pow_natToBin_length (M.hi j).natAbs
    have h2 : (natToBin (M.hi j).natAbs).length ≤ (encodeDBM M).length := by
      unfold encZ BitPolyFearnleyPrim.encodeInt at hhi_len; simp at hhi_len; omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
  rcases Int.natAbs_eq (z j) with h | h <;>
  rcases Int.natAbs_eq (M.lo j) with h1 | h1 <;>
  rcases Int.natAbs_eq (M.hi j) with h2 | h2 <;> omega

private theorem dbm_card_lt_two_pow {k : ℕ} (hk : 0 < k) (M : DBM k) :
    M.toFinset.card < 2 ^ (k * ((encodeDBM M).length + 2)) := by
  set B : ℕ := 2 ^ (encodeDBM M).length
  have hsub : M.toFinset ⊆ Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) (B : ℤ)) := by
    intro z hz
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hlt := dbm_coord_natAbs_lt_two_pow M z hz j
    rcases Int.natAbs_eq (z j) with h | h <;> omega
  have hcard : M.toFinset.card ≤ (2 * B + 1) ^ k := by
    calc M.toFinset.card
        ≤ (Fintype.piFinset (fun _ : Fin k => Finset.Icc (-(B : ℤ)) (B : ℤ))).card := Finset.card_le_card hsub
      _ = ∏ _ : Fin k, (Finset.Icc (-(B : ℤ)) (B : ℤ)).card := Fintype.card_piFinset _
      _ = (2 * B + 1) ^ k := by
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
  have h2B : 2 * B + 1 < 2 ^ ((encodeDBM M).length + 2) := by
    have : 2 ^ ((encodeDBM M).length + 2) = 4 * B := by rw [pow_add]; ring
    have hB1 : 1 ≤ B := Nat.one_le_pow _ 2 (by norm_num)
    omega
  have hpow : (2 * B + 1) ^ k ≤ (2 ^ ((encodeDBM M).length + 2)) ^ k :=
    Nat.pow_le_pow_left (le_of_lt h2B) k
  rw [← pow_mul, mul_comm] at hpow
  have hstrict : (2 * B + 1) ^ k < (2 ^ ((encodeDBM M).length + 2)) ^ k :=
    Nat.pow_lt_pow_left h2B (Nat.ne_of_gt hk)
  rw [← pow_mul, mul_comm ((encodeDBM M).length + 2) k] at hstrict
  exact lt_of_le_of_lt hcard hstrict

private theorem dbm_addLo_toFinset_subset {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) :
    (M.addLo i c).toFinset ⊆ M.toFinset := by
  intro z hz
  rw [DBM.mem_toFinset] at hz ⊢
  refine ⟨fun j => ?_, hz.2⟩
  have hj := hz.1 j
  unfold DBM.addLo at hj
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, max_le_iff] at hj; exact ⟨hj.1.1, hj.2⟩
  · simp only [hji, ↓reduceIte] at hj; exact hj

private theorem dbm_addDiff_toFinset_subset {k : ℕ} (M : DBM k) (i j : Fin k) (c : ℤ) :
    (M.addDiff i j c).toFinset ⊆ M.toFinset := by
  intro z hz
  rw [DBM.mem_toFinset] at hz ⊢
  refine ⟨hz.1, fun a b => ?_⟩
  have hab := hz.2 a b
  unfold DBM.addDiff at hab; dsimp only at hab
  split_ifs at hab
  · exact le_trans hab (min_le_left _ _)
  · exact hab

private theorem restrictCellConst4Z_subset {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 4) (m : Fin 4) :
    (restrictCellConst4Z dirs τ0 uNum Du M m).toFinset ⊆ M.toFinset := by
  unfold restrictCellConst4Z
  have hfold : ∀ (L : List (Fin 4)) (acc : DBM 4), acc.toFinset ⊆ M.toFinset →
      (L.foldl (fun cur r =>
        if r.val < m.val then cur.addDiff r m (strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else if m.val < r.val then cur.addDiff r m (halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else cur) acc).toFinset ⊆ M.toFinset := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons r rs ih =>
      intro acc h; simp only [List.foldl_cons]
      split_ifs
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ h
  exact hfold (List.finRange 4) _ (dbm_addLo_toFinset_subset ..)

private theorem restrictCellConst5Z_subset {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 5) (m : Fin 4) :
    (restrictCellConst5Z dirs τ0 uNum Du M m).toFinset ⊆ M.toFinset := by
  unfold restrictCellConst5Z
  have hfold : ∀ (L : List (Fin 4)) (acc : DBM 5), acc.toFinset ⊆ M.toFinset →
      (L.foldl (fun cur r =>
        if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else cur) acc).toFinset ⊆ M.toFinset := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons r rs ih =>
      intro acc h; simp only [List.foldl_cons]
      split_ifs
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ h
  exact hfold (List.finRange 4) _ (dbm_addLo_toFinset_subset ..)

private theorem restrictCellDyn5Z_subset {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ)
    (uNum : Fin d → ℤ) (Du : ℕ) (M : DBM 5) (m : Fin 4) :
    (restrictCellDyn5Z dirs zAnc uNum Du M m).toFinset ⊆ M.toFinset := by
  unfold restrictCellDyn5Z
  have hfold : ∀ (L : List (Fin 4)) (acc : DBM 5), acc.toFinset ⊆ M.toFinset →
      (L.foldl (fun cur r =>
        if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLtZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloorZ (signValZ (dirs r).2 * uNum (dirs r).1 - signValZ (dirs m).2 * uNum (dirs m).1) Du)
        else cur) acc).toFinset ⊆ M.toFinset := by
    intro L; induction L with
    | nil => intro acc h; exact h
    | cons r rs ih =>
      intro acc h; simp only [List.foldl_cons]
      split_ifs
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ (Finset.Subset.trans (dbm_addDiff_toFinset_subset ..) h)
      · exact ih _ h
  exact hfold (List.finRange 4) _ (dbm_addDiff_toFinset_subset ..)

private theorem dbm_subset_sum_natAbs_lt {k : ℕ} (M Mm : DBM k) (hsub : Mm.toFinset ⊆ M.toFinset)
    (j : Fin k) :
    (∑ z ∈ Mm.toFinset, z j).natAbs < 2 ^ ((k + 1) * ((encodeDBM M).length + 2)) := by
  have h1 : (∑ z ∈ Mm.toFinset, z j).natAbs ≤ ∑ z ∈ Mm.toFinset, (z j).natAbs := by
    induction Mm.toFinset using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have h2 : ∑ z ∈ Mm.toFinset, (z j).natAbs ≤ Mm.toFinset.card * 2 ^ (encodeDBM M).length := by
    calc ∑ z ∈ Mm.toFinset, (z j).natAbs
        ≤ ∑ _ ∈ Mm.toFinset, 2 ^ (encodeDBM M).length :=
          Finset.sum_le_sum fun z hz => le_of_lt (dbm_coord_natAbs_lt_two_pow M z (hsub hz) j)
      _ = Mm.toFinset.card * 2 ^ (encodeDBM M).length := by simp
  have hcard : Mm.toFinset.card < 2 ^ (k * ((encodeDBM M).length + 2)) :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (Fin.pos j) M)
  have hmul : Mm.toFinset.card * 2 ^ (encodeDBM M).length <
      2 ^ (k * ((encodeDBM M).length + 2)) * 2 ^ ((encodeDBM M).length + 2) :=
    Nat.mul_lt_mul_of_lt_of_lt hcard (Nat.pow_lt_pow_right (by norm_num) (by omega))
  rw [← pow_add, show k * ((encodeDBM M).length + 2) + ((encodeDBM M).length + 2) =
    (k + 1) * ((encodeDBM M).length + 2) by ring] at hmul
  exact lt_of_le_of_lt (le_trans h1 h2) hmul

private theorem natAbs_lt_two_pow_of_encZ_length {z : ℤ} {B : ℕ} (h : (encZ z).length ≤ B) :
    z.natAbs < 2 ^ B := by
  have h1 := nat_lt_two_pow_natToBin_length z.natAbs
  have h2 : (natToBin z.natAbs).length ≤ B := by
    unfold encZ BitPolyFearnleyPrim.encodeInt at h; simp at h; omega
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)

private theorem evalCellConst4ZVal_natAbs_lt {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (c : ZDefaultCell) (uNum : Fin d → ℤ) (Du : ℕ) :
    (evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du).natAbs <
      2 ^ (10 * (encodeZDefaultCell c).length + 2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30) := by
  have hc_parts : (encodeDBM c.dbm).length ≤ (encodeZDefaultCell c).length ∧
      (encZ c.wInt).length ≤ (encodeZDefaultCell c).length ∧
      (encZ c.τ0).length ≤ (encodeZDefaultCell c).length := by
    unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
    have a1 := frame_length_ge_add_one (encodeDBM c.dbm)
    have a2 := frame_length_ge_add_one (encZ c.wInt)
    omega
  set Lc := (encodeZDefaultCell c).length
  set Lu := (encodeVecInt uNum).length
  set Ld := (natToBin Du).length
  have hw : c.wInt.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hc_parts.2.1
  have htau : c.τ0.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hc_parts.2.2
  have hDu : Du < 2 ^ Ld := nat_lt_two_pow_natToBin_length Du
  have hoff : ∀ m : Fin 4, (signValZ (dirs m).2 * uNum (dirs m).1).natAbs < 2 ^ Lu := by
    intro m
    have hmem : encZ (uNum (dirs m).1) ∈ (List.finRange d).map (fun i => encZ (uNum i)) :=
      List.mem_map.mpr ⟨(dirs m).1, List.mem_finRange _, rfl⟩
    have hle : (encZ (uNum (dirs m).1)).length ≤ Lu := encodeFramedList_mem_length_le hmem
    have hsgn : (signValZ (dirs m).2 * uNum (dirs m).1).natAbs = (uNum (dirs m).1).natAbs := by
      cases (dirs m).2 <;> simp [signValZ]
    rw [hsgn]; exact natAbs_lt_two_pow_of_encZ_length hle
  have hterm : ∀ m : Fin 4,
      (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset, z m) * (Du : ℤ) -
        (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset.card : ℤ))).natAbs <
      2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 28) := by
    intro m
    set Mm := restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m
    have hsub := restrictCellConst4Z_subset dirs c.τ0 uNum Du c.dbm m
    have hcnt : Mm.toFinset.card < 2 ^ (4 * (Lc + 2)) :=
      lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsum : (∑ z ∈ Mm.toFinset, z m).natAbs < 2 ^ (5 * (Lc + 2)) :=
      lt_of_lt_of_le (dbm_subset_sum_natAbs_lt c.dbm Mm hsub m)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 : (2 * (∑ z ∈ Mm.toFinset, z m) * (Du : ℤ)).natAbs < 2 ^ (5 * Lc + Ld + 12) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; simp only [show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast]
      have := Nat.mul_lt_mul_of_lt_of_lt hsum hDu
      have : 2 * ((∑ z ∈ Mm.toFinset, z m).natAbs * Du) < 2 * (2 ^ (5 * (Lc + 2)) * 2 ^ Ld) := by omega
      have hpw : 2 * (2 ^ (5 * (Lc + 2)) * 2 ^ Ld) ≤ 2 ^ (5 * Lc + Ld + 12) := by
        rw [← pow_add, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h2 : ((signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (5 * Lc + Lu + Ld + 12) := by
      rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
      have ha1 : (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)).natAbs < 2 ^ (Lc + Lu + Ld + 2) := by
        have hadd := Int.natAbs_add_le (signValZ (dirs m).2 * uNum (dirs m).1) (c.τ0 * (Du : ℤ))
        have htd : (c.τ0 * (Du : ℤ)).natAbs < 2 ^ (Lc + Ld) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt htau hDu
        have ho := hoff m
        have p1 : 2 ^ Lu ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p2 : 2 ^ (Lc + Ld) ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p3 : 2 ^ (Lc + Lu + Ld + 2) = 4 * 2 ^ (Lc + Lu + Ld) := by rw [pow_add]; ring
        omega
      have hm := Nat.mul_lt_mul_of_lt_of_lt ha1 hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdiff : (2 * (∑ z ∈ Mm.toFinset, z m) * (Du : ℤ) -
        (signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (5 * Lc + Lu + Ld + 14) := by
      have hsub_le := Int.natAbs_sub_le (2 * (∑ z ∈ Mm.toFinset, z m) * (Du : ℤ))
        ((signValZ (dirs m).2 * uNum (dirs m).1 + c.τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ))
      have p1 : 2 ^ (5 * Lc + Ld + 12) ≤ 2 ^ (5 * Lc + Lu + Ld + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ (5 * Lc + Lu + Ld + 14) = 4 * 2 ^ (5 * Lc + Lu + Ld + 12) := by rw [pow_add]; ring
      omega
    rw [Int.natAbs_mul]
    have hm := Nat.mul_lt_mul_of_lt_of_lt hw hdiff
    rw [← pow_add] at hm
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold evalCellConst4ZVal
  rw [foldl_fin4_add_eq_sum, Fin.sum_univ_four]
  have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3
  have hadd1 := Int.natAbs_add_le
    ((c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset, z 0) * (Du : ℤ) -
        (signValZ (dirs 0).2 * uNum (dirs 0).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ))) +
      (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset, z 1) * (Du : ℤ) -
        (signValZ (dirs 1).2 * uNum (dirs 1).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ))) +
      (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset, z 2) * (Du : ℤ) -
        (signValZ (dirs 2).2 * uNum (dirs 2).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset.card : ℤ))))
    (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 3).toFinset, z 3) * (Du : ℤ) -
        (signValZ (dirs 3).2 * uNum (dirs 3).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 3).toFinset.card : ℤ)))
  have hadd2 := Int.natAbs_add_le
    ((c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset, z 0) * (Du : ℤ) -
        (signValZ (dirs 0).2 * uNum (dirs 0).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ))) +
      (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset, z 1) * (Du : ℤ) -
        (signValZ (dirs 1).2 * uNum (dirs 1).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ))))
    (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset, z 2) * (Du : ℤ) -
        (signValZ (dirs 2).2 * uNum (dirs 2).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset.card : ℤ)))
  have hadd3 := Int.natAbs_add_le
    (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset, z 0) * (Du : ℤ) -
        (signValZ (dirs 0).2 * uNum (dirs 0).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ)))
    (c.wInt * (2 * (∑ z ∈ (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset, z 1) * (Du : ℤ) -
        (signValZ (dirs 1).2 * uNum (dirs 1).1 + c.τ0 * (Du : ℤ)) *
          ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ)))
  have hp : 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 30) = 4 * 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 28) := by
    rw [show 10 * Lc + 2 * Lu + 2 * Ld + 30 = (10 * Lc + 2 * Lu + 2 * Ld + 28) + 2 by omega, pow_add]; ring
  linarith

private theorem evalCell5ZVal_natAbs_lt {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (c : ZDynamicCell) (uNum : Fin d → ℤ) (Du : ℕ) :
    (evalCell5ZVal dirs c.regime c.wInt c.dbm uNum Du).natAbs <
      2 ^ (10 * (encodeZDynamicCell c).length + 2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30) := by
  have hc_parts : (encodeDBM c.dbm).length ≤ (encodeZDynamicCell c).length ∧
      (encZ c.wInt).length ≤ (encodeZDynamicCell c).length ∧
      (encodeRegime c.regime).length ≤ (encodeZDynamicCell c).length := by
    unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
    have a1 := frame_length_ge_add_one (encodeDBM c.dbm)
    have a2 := frame_length_ge_add_one (encZ c.wInt)
    omega
  set Lc := (encodeZDynamicCell c).length
  set Lu := (encodeVecInt uNum).length
  set Ld := (natToBin Du).length
  have hw : c.wInt.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hc_parts.2.1
  have hDu : Du < 2 ^ Ld := nat_lt_two_pow_natToBin_length Du
  have hoff : ∀ m : Fin 4, (signValZ (dirs m).2 * uNum (dirs m).1).natAbs < 2 ^ Lu := by
    intro m
    have hmem : encZ (uNum (dirs m).1) ∈ (List.finRange d).map (fun i => encZ (uNum i)) :=
      List.mem_map.mpr ⟨(dirs m).1, List.mem_finRange _, rfl⟩
    have hle : (encZ (uNum (dirs m).1)).length ≤ Lu := encodeFramedList_mem_length_le hmem
    have hsgn : (signValZ (dirs m).2 * uNum (dirs m).1).natAbs = (uNum (dirs m).1).natAbs := by
      cases (dirs m).2 <;> simp [signValZ]
    rw [hsgn]; exact natAbs_lt_two_pow_of_encZ_length hle
  have hsum4 : ∀ f : Fin 4 → ℤ, (∀ m, (f m).natAbs < 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 28)) →
      (∑ m : Fin 4, f m).natAbs < 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 30) := by
    intro f hf; rw [Fin.sum_univ_four]
    have h1 := Int.natAbs_add_le (f 0 + f 1 + f 2) (f 3)
    have h2 := Int.natAbs_add_le (f 0 + f 1) (f 2)
    have h3 := Int.natAbs_add_le (f 0) (f 1)
    have t0 := hf 0; have t1 := hf 1; have t2 := hf 2; have t3 := hf 3
    have hp : 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 30) = 4 * 2 ^ (10 * Lc + 2 * Lu + 2 * Ld + 28) := by
      rw [show 10 * Lc + 2 * Lu + 2 * Ld + 30 = (10 * Lc + 2 * Lu + 2 * Ld + 28) + 2 by omega, pow_add]; ring
    omega
  cases hreg : c.regime with
  | constTau τ0 =>
    unfold evalCell5ZVal evalCellConst5ZVal
    dsimp only
    rw [foldl_fin4_add_eq_sum]; apply hsum4; intro m
    have htau_len : (encZ τ0).length ≤ Lc := by
      have h3 := hc_parts.2.2; rw [hreg] at h3; unfold encodeRegime at h3; simp at h3; omega
    have htau : τ0.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length htau_len
    set Mm := restrictCellConst5Z dirs τ0 uNum Du c.dbm m
    have hsub := restrictCellConst5Z_subset dirs τ0 uNum Du c.dbm m
    have hcnt : Mm.toFinset.card < 2 ^ (5 * (Lc + 2)) :=
      lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsum : (∑ z ∈ Mm.toFinset, z m.castSucc).natAbs < 2 ^ (6 * (Lc + 2)) :=
      lt_of_lt_of_le (dbm_subset_sum_natAbs_lt c.dbm Mm hsub m.castSucc)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h1 : (2 * (∑ z ∈ Mm.toFinset, z m.castSucc) * (Du : ℤ)).natAbs < 2 ^ (6 * Lc + Ld + 14) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; simp only [show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast]
      have := Nat.mul_lt_mul_of_lt_of_lt hsum hDu
      have : 2 * ((∑ z ∈ Mm.toFinset, z m.castSucc).natAbs * Du) < 2 * (2 ^ (6 * (Lc + 2)) * 2 ^ Ld) := by omega
      have hpw : 2 * (2 ^ (6 * (Lc + 2)) * 2 ^ Ld) ≤ 2 ^ (6 * Lc + Ld + 14) := by
        rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h2 : ((signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (6 * Lc + Lu + Ld + 14) := by
      rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
      have ha1 : (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)).natAbs < 2 ^ (Lc + Lu + Ld + 2) := by
        have hadd := Int.natAbs_add_le (signValZ (dirs m).2 * uNum (dirs m).1) (τ0 * (Du : ℤ))
        have htd : (τ0 * (Du : ℤ)).natAbs < 2 ^ (Lc + Ld) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt htau hDu
        have ho := hoff m
        have p1 : 2 ^ Lu ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p2 : 2 ^ (Lc + Ld) ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p3 : 2 ^ (Lc + Lu + Ld + 2) = 4 * 2 ^ (Lc + Lu + Ld) := by rw [pow_add]; ring
        omega
      have hm := Nat.mul_lt_mul_of_lt_of_lt ha1 hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdiff : (2 * (∑ z ∈ Mm.toFinset, z m.castSucc) * (Du : ℤ) -
        (signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (6 * Lc + Lu + Ld + 16) := by
      have hsub_le := Int.natAbs_sub_le (2 * (∑ z ∈ Mm.toFinset, z m.castSucc) * (Du : ℤ))
        ((signValZ (dirs m).2 * uNum (dirs m).1 + τ0 * (Du : ℤ)) * (Mm.toFinset.card : ℤ))
      have p1 : 2 ^ (6 * Lc + Ld + 14) ≤ 2 ^ (6 * Lc + Lu + Ld + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ (6 * Lc + Lu + Ld + 16) = 4 * 2 ^ (6 * Lc + Lu + Ld + 14) := by rw [pow_add]; ring
      omega
    rw [Int.natAbs_mul]
    have hm := Nat.mul_lt_mul_of_lt_of_lt hw hdiff
    rw [← pow_add] at hm
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
  | dynTau zAnc =>
    unfold evalCell5ZVal evalCellDyn5ZVal
    dsimp only
    rw [foldl_fin4_add_eq_sum]; apply hsum4; intro m
    have hz_len : (encZ zAnc).length ≤ Lc := by
      have h3 := hc_parts.2.2; rw [hreg] at h3; unfold encodeRegime at h3; simp at h3; omega
    have hzA : zAnc.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hz_len
    set Mm := restrictCellDyn5Z dirs zAnc uNum Du c.dbm m
    have hsub := restrictCellDyn5Z_subset dirs zAnc uNum Du c.dbm m
    have hcnt : Mm.toFinset.card < 2 ^ (5 * (Lc + 2)) :=
      lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsum1 : (∑ z ∈ Mm.toFinset, z m.castSucc).natAbs < 2 ^ (6 * (Lc + 2)) :=
      lt_of_lt_of_le (dbm_subset_sum_natAbs_lt c.dbm Mm hsub m.castSucc)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsum2 : (∑ z ∈ Mm.toFinset, z (Fin.last 4)).natAbs < 2 ^ (6 * (Lc + 2)) :=
      lt_of_lt_of_le (dbm_subset_sum_natAbs_lt c.dbm Mm hsub (Fin.last 4))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsumd : ((∑ z ∈ Mm.toFinset, z m.castSucc) - (∑ z ∈ Mm.toFinset, z (Fin.last 4))).natAbs <
        2 ^ (6 * (Lc + 2) + 1) := by
      have := Int.natAbs_sub_le (∑ z ∈ Mm.toFinset, z m.castSucc) (∑ z ∈ Mm.toFinset, z (Fin.last 4))
      rw [pow_succ]; omega
    have h1 : (2 * ((∑ z ∈ Mm.toFinset, z m.castSucc) - (∑ z ∈ Mm.toFinset, z (Fin.last 4))) * (Du : ℤ)).natAbs <
        2 ^ (6 * Lc + Ld + 15) := by
      rw [Int.natAbs_mul, Int.natAbs_mul]; simp only [show (2 : ℤ).natAbs = 2 by rfl, Int.natAbs_natCast]
      have := Nat.mul_lt_mul_of_lt_of_lt hsumd hDu
      have : 2 * (((∑ z ∈ Mm.toFinset, z m.castSucc) - (∑ z ∈ Mm.toFinset, z (Fin.last 4))).natAbs * Du) <
          2 * (2 ^ (6 * (Lc + 2) + 1) * 2 ^ Ld) := by omega
      have hpw : 2 * (2 ^ (6 * (Lc + 2) + 1) * 2 ^ Ld) ≤ 2 ^ (6 * Lc + Ld + 15) := by
        rw [← pow_add, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    have h2 : ((signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (6 * Lc + Lu + Ld + 15) := by
      rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
      have ha1 : (signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)).natAbs < 2 ^ (Lc + Lu + Ld + 2) := by
        have hsub' := Int.natAbs_sub_le (signValZ (dirs m).2 * uNum (dirs m).1) (zAnc * (Du : ℤ))
        have htd : (zAnc * (Du : ℤ)).natAbs < 2 ^ (Lc + Ld) := by
          rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hzA hDu
        have ho := hoff m
        have p1 : 2 ^ Lu ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p2 : 2 ^ (Lc + Ld) ≤ 2 ^ (Lc + Lu + Ld) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p3 : 2 ^ (Lc + Lu + Ld + 2) = 4 * 2 ^ (Lc + Lu + Ld) := by rw [pow_add]; ring
        omega
      have hm := Nat.mul_lt_mul_of_lt_of_lt ha1 hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdiff : (2 * ((∑ z ∈ Mm.toFinset, z m.castSucc) - (∑ z ∈ Mm.toFinset, z (Fin.last 4))) * (Du : ℤ) -
        (signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)) * (Mm.toFinset.card : ℤ)).natAbs <
        2 ^ (6 * Lc + Lu + Ld + 17) := by
      have hsub_le := Int.natAbs_sub_le (2 * ((∑ z ∈ Mm.toFinset, z m.castSucc) - (∑ z ∈ Mm.toFinset, z (Fin.last 4))) * (Du : ℤ))
        ((signValZ (dirs m).2 * uNum (dirs m).1 - zAnc * (Du : ℤ)) * (Mm.toFinset.card : ℤ))
      have p1 : 2 ^ (6 * Lc + Ld + 15) ≤ 2 ^ (6 * Lc + Lu + Ld + 15) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have p2 : 2 ^ (6 * Lc + Lu + Ld + 17) = 4 * 2 ^ (6 * Lc + Lu + Ld + 15) := by rw [pow_add]; ring
      omega
    rw [Int.natAbs_mul]
    have hm := Nat.mul_lt_mul_of_lt_of_lt hw hdiff
    rw [← pow_add] at hm
    exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem evalCellConst4ZGrad_natAbs_lt {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (c : ZDefaultCell) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) :
    (evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i).natAbs <
      2 ^ (10 * (encodeZDefaultCell c).length + 30) := by
  have hc_parts : (encodeDBM c.dbm).length ≤ (encodeZDefaultCell c).length ∧
      (encZ c.wInt).length ≤ (encodeZDefaultCell c).length := by
    unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
    have a1 := frame_length_ge_add_one (encodeDBM c.dbm)
    have a2 := frame_length_ge_add_one (encZ c.wInt)
    omega
  set Lc := (encodeZDefaultCell c).length
  have hw : c.wInt.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hc_parts.2
  have hterm : ∀ m : Fin 4,
      (if i = (dirs m).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0).natAbs <
      2 ^ (10 * Lc + 28) := by
    intro m
    split_ifs
    · have hsub := restrictCellConst4Z_subset dirs c.τ0 uNum Du c.dbm m
      have hcnt : (restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset.card < 2 ^ (4 * (Lc + 2)) :=
        lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      have hs : (signValZ (dirs m).2).natAbs = 1 := by cases (dirs m).2 <;> decide
      rw [hs, mul_one]
      have hm := Nat.mul_lt_mul_of_lt_of_lt hw hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp
  unfold evalCellConst4ZGrad
  have hstep : (List.finRange 4).foldl (fun acc m =>
      if i = (dirs m).1 then acc + c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
      else acc) 0 =
      (List.finRange 4).foldl (fun acc m =>
        acc + if i = (dirs m).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
    congr 1; funext acc m; split_ifs <;> ring
  rw [hstep, foldl_fin4_add_eq_sum, Fin.sum_univ_four]
  have h1 := Int.natAbs_add_le
    ((if i = (dirs 0).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ) * (-signValZ (dirs 0).2) else 0) +
     (if i = (dirs 1).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ) * (-signValZ (dirs 1).2) else 0) +
     (if i = (dirs 2).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset.card : ℤ) * (-signValZ (dirs 2).2) else 0))
    (if i = (dirs 3).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 3).toFinset.card : ℤ) * (-signValZ (dirs 3).2) else 0)
  have h2 := Int.natAbs_add_le
    ((if i = (dirs 0).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ) * (-signValZ (dirs 0).2) else 0) +
     (if i = (dirs 1).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ) * (-signValZ (dirs 1).2) else 0))
    (if i = (dirs 2).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 2).toFinset.card : ℤ) * (-signValZ (dirs 2).2) else 0)
  have h3 := Int.natAbs_add_le
    (if i = (dirs 0).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 0).toFinset.card : ℤ) * (-signValZ (dirs 0).2) else 0)
    (if i = (dirs 1).1 then c.wInt * ((restrictCellConst4Z dirs c.τ0 uNum Du c.dbm 1).toFinset.card : ℤ) * (-signValZ (dirs 1).2) else 0)
  have t0 := hterm 0; have t1 := hterm 1; have t2 := hterm 2; have t3 := hterm 3
  have hp : 2 ^ (10 * Lc + 30) = 4 * 2 ^ (10 * Lc + 28) := by
    rw [show 10 * Lc + 30 = (10 * Lc + 28) + 2 by omega, pow_add]; ring
  omega

private theorem evalCell5ZGrad_natAbs_lt {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (c : ZDynamicCell) (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) :
    (evalCell5ZGrad dirs c.regime c.wInt c.dbm uNum Du i).natAbs <
      2 ^ (10 * (encodeZDynamicCell c).length + 30) := by
  have hc_parts : (encodeDBM c.dbm).length ≤ (encodeZDynamicCell c).length ∧
      (encZ c.wInt).length ≤ (encodeZDynamicCell c).length := by
    unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
    have a1 := frame_length_ge_add_one (encodeDBM c.dbm)
    have a2 := frame_length_ge_add_one (encZ c.wInt)
    omega
  set Lc := (encodeZDynamicCell c).length
  have hw : c.wInt.natAbs < 2 ^ Lc := natAbs_lt_two_pow_of_encZ_length hc_parts.2
  have hsum4 : ∀ f : Fin 4 → ℤ, (∀ m, (f m).natAbs < 2 ^ (10 * Lc + 28)) →
      (∑ m : Fin 4, f m).natAbs < 2 ^ (10 * Lc + 30) := by
    intro f hf; rw [Fin.sum_univ_four]
    have h1 := Int.natAbs_add_le (f 0 + f 1 + f 2) (f 3)
    have h2 := Int.natAbs_add_le (f 0 + f 1) (f 2)
    have h3 := Int.natAbs_add_le (f 0) (f 1)
    have t0 := hf 0; have t1 := hf 1; have t2 := hf 2; have t3 := hf 3
    have hp : 2 ^ (10 * Lc + 30) = 4 * 2 ^ (10 * Lc + 28) := by
      rw [show 10 * Lc + 30 = (10 * Lc + 28) + 2 by omega, pow_add]; ring
    omega
  cases c.regime with
  | constTau τ0 =>
    unfold evalCell5ZGrad evalCellConst5ZGrad
    dsimp only
    have hstep : (List.finRange 4).foldl (fun acc m =>
        if i = (dirs m).1 then acc + c.wInt * ((restrictCellConst5Z dirs τ0 uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
        else acc) 0 =
        (List.finRange 4).foldl (fun acc m =>
          acc + if i = (dirs m).1 then c.wInt * ((restrictCellConst5Z dirs τ0 uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
      congr 1; funext acc m; split_ifs <;> ring
    rw [hstep, foldl_fin4_add_eq_sum]; apply hsum4; intro m
    split_ifs
    · have hsub := restrictCellConst5Z_subset dirs τ0 uNum Du c.dbm m
      have hcnt : (restrictCellConst5Z dirs τ0 uNum Du c.dbm m).toFinset.card < 2 ^ (5 * (Lc + 2)) :=
        lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      have hs : (signValZ (dirs m).2).natAbs = 1 := by cases (dirs m).2 <;> decide
      rw [hs, mul_one]
      have hm := Nat.mul_lt_mul_of_lt_of_lt hw hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp
  | dynTau zAnc =>
    unfold evalCell5ZGrad evalCellDyn5ZGrad
    dsimp only
    have hstep : (List.finRange 4).foldl (fun acc m =>
        if i = (dirs m).1 then acc + c.wInt * ((restrictCellDyn5Z dirs zAnc uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2)
        else acc) 0 =
        (List.finRange 4).foldl (fun acc m =>
          acc + if i = (dirs m).1 then c.wInt * ((restrictCellDyn5Z dirs zAnc uNum Du c.dbm m).toFinset.card : ℤ) * (-signValZ (dirs m).2) else 0) 0 := by
      congr 1; funext acc m; split_ifs <;> ring
    rw [hstep, foldl_fin4_add_eq_sum]; apply hsum4; intro m
    split_ifs
    · have hsub := restrictCellDyn5Z_subset dirs zAnc uNum Du c.dbm m
      have hcnt : (restrictCellDyn5Z dirs zAnc uNum Du c.dbm m).toFinset.card < 2 ^ (5 * (Lc + 2)) :=
        lt_of_lt_of_le (lt_of_le_of_lt (Finset.card_le_card hsub) (dbm_card_lt_two_pow (by omega) c.dbm))
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
      have hs : (signValZ (dirs m).2).natAbs = 1 := by cases (dirs m).2 <;> decide
      rw [hs, mul_one]
      have hm := Nat.mul_lt_mul_of_lt_of_lt hw hcnt
      rw [← pow_add] at hm
      exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega))
    · simp

private theorem list_sum_natAbs_lt {α : Type*} (L : List α) (f : α → ℤ) (enc : α → List Bool) (C : ℕ)
    (hf : ∀ x ∈ L, (f x).natAbs < 2 ^ (10 * (enc x).length + C)) :
    (L.map f).sum.natAbs < 2 ^ (12 * (encodeFramedList (L.map enc)).length + C + 1) := by
  have hsum : (L.map f).sum.natAbs ≤ (L.map fun x => (f x).natAbs).sum := by
    clear hf
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hle : (L.map fun x => (f x).natAbs).sum ≤ L.length * 2 ^ (10 * (encodeFramedList (L.map enc)).length + C) := by
    clear hsum
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, encodeFramedList_cons, List.length_append]
      have ha : (f a).natAbs < 2 ^ (10 * (enc a).length + C) := hf a (List.mem_cons_self ..)
      have ha_le : (enc a).length ≤ (frame (enc a)).length + (encodeFramedList (as.map enc)).length := by
        have := frame_length_ge_add_one (enc a); omega
      have ha2 : (f a).natAbs ≤ 2 ^ (10 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
        le_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have has := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      have has2 : as.length * 2 ^ (10 * (encodeFramedList (as.map enc)).length + C) ≤
          as.length * 2 ^ (10 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (f a).natAbs + (as.map fun x => (f x).natAbs).sum
          ≤ 2 ^ (10 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) +
            as.length * 2 ^ (10 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
            Nat.add_le_add ha2 (le_trans has has2)
        _ = (as.length + 1) * 2 ^ (10 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) := by
            ring
  have hlen : L.length ≤ (encodeFramedList (L.map enc)).length := by
    clear hf hsum hle
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, encodeFramedList_cons, List.length_append]
      have := frame_length_ge_add_one (enc a); omega
  have hpow_len : L.length < 2 ^ (encodeFramedList (L.map enc)).length :=
    lt_of_le_of_lt hlen Nat.lt_two_pow_self
  have hmul : L.length * 2 ^ (10 * (encodeFramedList (L.map enc)).length + C) <
      2 ^ (encodeFramedList (L.map enc)).length * 2 ^ (10 * (encodeFramedList (L.map enc)).length + C) :=
    Nat.mul_lt_mul_of_pos_right hpow_len (by positivity)
  rw [← pow_add] at hmul
  exact lt_of_le_of_lt (le_trans hsum hle) (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by norm_num) (by omega)))

private theorem encodeFramedList_length_mono_sublist {L1 L2 : List (List Bool)}
    (h : L1.Sublist L2) :
    (encodeFramedList L1).length ≤ (encodeFramedList L2).length := by
  induction h with
  | slnil => exact le_refl _
  | cons a _ ih =>
    simp only [encodeFramedList_cons, List.length_append]; omega
  | cons_cons a _ ih =>
    simp only [encodeFramedList_cons, List.length_append]; omega

private theorem framedFold_intAdd_eq {α : Type*} (enc : α → List Bool)
    {bound : List Bool} (fBits : List Bool → List Bool) (fZ : α → ℤ) (L : List α)
    (hf : ∀ a ∈ L, fBits (enc a) = encZ (fZ a))
    (hlen : ∀ k ≤ L.length,
      (encZ (((L.take k).map fZ).sum)).length + 3 * (encodeFramedList (L.map enc)).length + 8 ≤ bound.length) :
    framedFoldBits bound (fun acc c => intAddBits acc (fBits c)) (encZ 0) (encodeFramedList (L.map enc)) =
      encZ (L.foldl (fun acc a => acc + fZ a) 0) := by
  have hfold_eq : ∀ (M : List α), (∀ a ∈ M, fBits (enc a) = encZ (fZ a)) →
      (M.map enc).foldl (fun acc c => intAddBits acc (fBits c)) (encZ 0) =
        encZ (M.foldl (fun acc a => acc + fZ a) 0) := by
    intro M hM
    have haux : ∀ (init : ℤ),
        (M.map enc).foldl (fun acc c => intAddBits acc (fBits c)) (encZ init) =
          encZ (M.foldl (fun acc a => acc + fZ a) init) := by
      induction M with
      | nil => intro init; rfl
      | cons x xs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, hM x (List.mem_cons_self ..), intAddBits_eq]
        exact ih (fun y hy => hM y (List.mem_cons_of_mem x hy)) (init + fZ x)
    exact haux 0
  rw [framedFoldBits_eq]
  · exact hfold_eq L hf
  · intro k hk
    rw [List.length_map] at hk
    have htk : ((L.map enc).take k).foldl (fun acc c => intAddBits acc (fBits c)) (encZ 0) =
        encZ (((L.take k).map fZ).sum) := by
      rw [← List.map_take, hfold_eq (L.take k) (fun a ha => hf a (List.mem_of_mem_take ha)),
        foldl_add_eq_sum, zero_add]
    rw [htk]
    have hp := pack2_length_le (encodeFramedList ((L.map enc).drop k)) (encZ (((L.take k).map fZ).sum))
    have hd : (encodeFramedList ((L.map enc).drop k)).length ≤ (encodeFramedList (L.map enc)).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k (L.map enc))
    have hb := hlen k hk
    omega

private theorem evalDefBucketValBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (cs : List ZDefaultCell) :
    evalDefBucketValBits (encodeVecInt uNum) (natToBin Du)
      (pack2 (encodeDirs4 dirs) (encodeFramedList (cs.map encodeZDefaultCell))) =
    encZ (cs.foldl (fun a c => a + evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) 0) := by
  unfold evalDefBucketValBits; dsimp only; simp only [fstBits_pack2, sndBits_pack2]
  apply framedFold_intAdd_eq encodeZDefaultCell _ _ cs
  · intro c _; exact evalCellConst4ZValBits_eq dirs uNum hDu c
  · intro k _
    have hnat := list_sum_natAbs_lt (cs.take k) (fun c => evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du)
      encodeZDefaultCell (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30)
      (fun c _ => by simpa [add_assoc] using evalCellConst4ZVal_natAbs_lt dirs c uNum Du)
    have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
    have hsub : (encodeFramedList ((cs.take k).map encodeZDefaultCell)).length ≤
        (encodeFramedList (cs.map encodeZDefaultCell)).length :=
      encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k cs))
    rw [pad1024_length, List.length_append, List.length_append]
    omega

private theorem evalDynBucketValBits_eq {d : ℕ} (dep : ℕ) (dirs : Fin 4 → SignedCoord d)
    (dir5 : SignedCoord d) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (cs : List ZDynamicCell) :
    evalDynBucketValBits (encodeVecInt uNum) (natToBin Du)
      (pack3 (unaryConst dep) (encodeDirs5 dirs dir5) (encodeFramedList (cs.map encodeZDynamicCell))) =
    encZ (cs.foldl (fun a c => a + evalCell5ZVal dirs c.regime c.wInt c.dbm uNum Du) 0) := by
  unfold evalDynBucketValBits; dsimp only; simp only [p3_2_pack3, p3_3_pack3, encodeDirs5, fstBits_pack2]
  apply framedFold_intAdd_eq encodeZDynamicCell _ _ cs
  · intro c _; exact evalCell5ZValBits_eq dirs uNum hDu c
  · intro k _
    have hnat := list_sum_natAbs_lt (cs.take k) (fun c => evalCell5ZVal dirs c.regime c.wInt c.dbm uNum Du)
      encodeZDynamicCell (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30)
      (fun c _ => by simpa [add_assoc] using evalCell5ZVal_natAbs_lt dirs c uNum Du)
    have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
    have hsub : (encodeFramedList ((cs.take k).map encodeZDynamicCell)).length ≤
        (encodeFramedList (cs.map encodeZDynamicCell)).length :=
      encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k cs))
    rw [pad1024_length, List.length_append, List.length_append]
    omega

private theorem evalDefBucketGradBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) (cs : List ZDefaultCell) :
    evalDefBucketGradBits (encodeVecInt uNum) (natToBin Du) (unaryConst i.val)
      (pack2 (encodeDirs4 dirs) (encodeFramedList (cs.map encodeZDefaultCell))) =
    encZ (cs.foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0) := by
  unfold evalDefBucketGradBits; dsimp only; simp only [fstBits_pack2, sndBits_pack2]
  apply framedFold_intAdd_eq encodeZDefaultCell _ _ cs
  · intro c _; exact evalCellConst4ZGradBits_eq dirs uNum hDu i c
  · intro k _
    have hnat := list_sum_natAbs_lt (cs.take k) (fun c => evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i)
      encodeZDefaultCell 30 (fun c _ => evalCellConst4ZGrad_natAbs_lt dirs c uNum Du i)
    have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
    have hsub : (encodeFramedList ((cs.take k).map encodeZDefaultCell)).length ≤
        (encodeFramedList (cs.map encodeZDefaultCell)).length :=
      encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k cs))
    rw [pad1024_length, List.length_append, List.length_append]
    omega

private theorem evalDynBucketGradBits_eq {d : ℕ} (dep : ℕ) (dirs : Fin 4 → SignedCoord d)
    (dir5 : SignedCoord d) (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) (cs : List ZDynamicCell) :
    evalDynBucketGradBits (encodeVecInt uNum) (natToBin Du) (unaryConst i.val)
      (pack3 (unaryConst dep) (encodeDirs5 dirs dir5) (encodeFramedList (cs.map encodeZDynamicCell))) =
    encZ (cs.foldl (fun a c => a + evalCell5ZGrad dirs c.regime c.wInt c.dbm uNum Du i) 0) := by
  unfold evalDynBucketGradBits; dsimp only; simp only [p3_2_pack3, p3_3_pack3, encodeDirs5, fstBits_pack2]
  apply framedFold_intAdd_eq encodeZDynamicCell _ _ cs
  · intro c _; exact evalCell5ZGradBits_eq dirs uNum hDu i c
  · intro k _
    have hnat := list_sum_natAbs_lt (cs.take k) (fun c => evalCell5ZGrad dirs c.regime c.wInt c.dbm uNum Du i)
      encodeZDynamicCell 30 (fun c _ => evalCell5ZGrad_natAbs_lt dirs c uNum Du i)
    have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
    have hsub : (encodeFramedList ((cs.take k).map encodeZDynamicCell)).length ≤
        (encodeFramedList (cs.map encodeZDynamicCell)).length :=
      encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k cs))
    rw [pad1024_length, List.length_append, List.length_append]
    omega

private theorem bucket_sum_natAbs_lt {α : Type*} (L : List α) (f : α → ℤ) (enc : α → List Bool) (C : ℕ)
    (hf : ∀ x ∈ L, (f x).natAbs < 2 ^ (14 * (enc x).length + C)) :
    (L.map f).sum.natAbs < 2 ^ (16 * (encodeFramedList (L.map enc)).length + C + 1) := by
  have hsum : (L.map f).sum.natAbs ≤ (L.map fun x => (f x).natAbs).sum := by
    clear hf
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hle : (L.map fun x => (f x).natAbs).sum ≤ L.length * 2 ^ (14 * (encodeFramedList (L.map enc)).length + C) := by
    clear hsum
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, encodeFramedList_cons, List.length_append]
      have ha : (f a).natAbs < 2 ^ (14 * (enc a).length + C) := hf a (List.mem_cons_self ..)
      have ha_le : (enc a).length ≤ (frame (enc a)).length + (encodeFramedList (as.map enc)).length := by
        have := frame_length_ge_add_one (enc a); omega
      have ha2 : (f a).natAbs ≤ 2 ^ (14 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
        le_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have has := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
      have has2 : as.length * 2 ^ (14 * (encodeFramedList (as.map enc)).length + C) ≤
          as.length * 2 ^ (14 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (f a).natAbs + (as.map fun x => (f x).natAbs).sum
          ≤ 2 ^ (14 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) +
            as.length * 2 ^ (14 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) :=
            Nat.add_le_add ha2 (le_trans has has2)
        _ = (as.length + 1) * 2 ^ (14 * ((frame (enc a)).length + (encodeFramedList (as.map enc)).length) + C) := by
            ring
  have hlen : L.length ≤ (encodeFramedList (L.map enc)).length := by
    clear hf hsum hle
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, encodeFramedList_cons, List.length_append]
      have := frame_length_ge_add_one (enc a); omega
  have hpow_len : L.length < 2 ^ (encodeFramedList (L.map enc)).length :=
    lt_of_le_of_lt hlen Nat.lt_two_pow_self
  have hmul : L.length * 2 ^ (14 * (encodeFramedList (L.map enc)).length + C) <
      2 ^ (encodeFramedList (L.map enc)).length * 2 ^ (14 * (encodeFramedList (L.map enc)).length + C) :=
    Nat.mul_lt_mul_of_pos_right hpow_len (by positivity)
  rw [← pow_add] at hmul
  exact lt_of_le_of_lt (le_trans hsum hle) (lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem evalPhiZValBits_eq {N d D : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    evalPhiZValBits (encodeZState zst) (encodeVecInt uNum) (natToBin Du) =
      encZ (evalPhiZVal zst uNum Du) := by
  unfold evalPhiZValBits evalPhiZVal encodeZState
  dsimp only; simp only [fstBits_pack2, sndBits_pack2]
  set encDef := encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
  set encDyn := encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
  have hst_def : encDef.length ≤ (pack2 encDef encDyn).length := by
    unfold pack2; simp only [List.length_append]; have := frame_length_ge_add_one encDef; omega
  have hst_dyn : encDyn.length ≤ (pack2 encDef encDyn).length := by
    unfold pack2; simp only [List.length_append]; omega
  have hdef : framedFoldBits (pad1024 (pack2 encDef encDyn ++ encodeVecInt uNum ++ natToBin Du))
      (fun acc b => intAddBits acc (evalDefBucketValBits (encodeVecInt uNum) (natToBin Du) b))
      (encZ 0) encDef =
      encZ ((allDirs4 d).foldl (fun acc dirs =>
        acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) 0) 0) := by
    apply framedFold_intAdd_eq (fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))) _ _ (allDirs4 d)
    · intro dirs _; exact evalDefBucketValBits_eq dirs uNum hDu (zst.defaultCells dirs)
    · intro k _
      have hnat := bucket_sum_natAbs_lt ((allDirs4 d).take k)
        (fun dirs => (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) 0)
        (fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
        (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 31)
        (fun dirs _ => by
          rw [foldl_add_eq_sum, zero_add]
          have h1 := list_sum_natAbs_lt (zst.defaultCells dirs)
            (fun c => evalCellConst4ZVal dirs c.τ0 c.wInt c.dbm uNum Du) encodeZDefaultCell
            (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30)
            (fun c _ => by simpa [add_assoc] using evalCellConst4ZVal_natAbs_lt dirs c uNum Du)
          have h2 : (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length ≤
              (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))).length := by
            unfold pack2; simp only [List.length_append]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
      have hsub : (encodeFramedList (((allDirs4 d).take k).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length ≤ encDef.length :=
        encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k (allDirs4 d)))
      rw [pad1024_length, List.length_append, List.length_append]; linarith
  have hdyn : framedFoldBits (pad1024 (pack2 encDef encDyn ++ encodeVecInt uNum ++ natToBin Du))
      (fun acc b => intAddBits acc (evalDynBucketValBits (encodeVecInt uNum) (natToBin Du) b))
      (encZ 0) encDyn =
      encZ ((allDynKeys d D).foldl (fun acc k =>
        acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZVal k.2.1 c.regime c.wInt c.dbm uNum Du) 0) 0) := by
    apply framedFold_intAdd_eq (fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) _ _ (allDynKeys d D)
    · intro k _; exact evalDynBucketValBits_eq k.1.val k.2.1 k.2.2 uNum hDu (zst.dynamicCells k.1 k.2.1 k.2.2)
    · intro k _
      have hnat := bucket_sum_natAbs_lt ((allDynKeys d D).take k)
        (fun key => (zst.dynamicCells key.1 key.2.1 key.2.2).foldl (fun a c => a + evalCell5ZVal key.2.1 c.regime c.wInt c.dbm uNum Du) 0)
        (fun key => pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)))
        (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 31)
        (fun key _ => by
          rw [foldl_add_eq_sum, zero_add]
          have h1 := list_sum_natAbs_lt (zst.dynamicCells key.1 key.2.1 key.2.2)
            (fun c => evalCell5ZVal key.2.1 c.regime c.wInt c.dbm uNum Du) encodeZDynamicCell
            (2 * (encodeVecInt uNum).length + 2 * (natToBin Du).length + 30)
            (fun c _ => by simpa [add_assoc] using evalCell5ZVal_natAbs_lt key.2.1 c uNum Du)
          have h2 : (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)).length ≤
              (pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell))).length := by
            unfold pack3 pack2; simp only [List.length_append]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
      have hsub : (encodeFramedList (((allDynKeys d D).take k).map fun key => pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)))).length ≤ encDyn.length :=
        encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k (allDynKeys d D)))
      rw [pad1024_length, List.length_append, List.length_append]; linarith
  rw [hdef, hdyn, intAddBits_eq]

theorem evalPhiZGradCoordBits_eq {N d D : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) (i : Fin d) :
    evalPhiZGradCoordBits (encodeZState zst) (encodeVecInt uNum) (natToBin Du) (unaryConst i.val) =
      encZ (evalPhiZGrad zst uNum Du i) := by
  unfold evalPhiZGradCoordBits evalPhiZGrad encodeZState
  dsimp only; simp only [fstBits_pack2, sndBits_pack2]
  set encDef := encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
  set encDyn := encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
  have hst_def : encDef.length ≤ (pack2 encDef encDyn).length := by
    unfold pack2; simp only [List.length_append]; have := frame_length_ge_add_one encDef; omega
  have hst_dyn : encDyn.length ≤ (pack2 encDef encDyn).length := by
    unfold pack2; simp only [List.length_append]; omega
  have hdef : framedFoldBits (pad1024 (pack2 encDef encDyn ++ encodeVecInt uNum ++ natToBin Du))
      (fun acc b => intAddBits acc (evalDefBucketGradBits (encodeVecInt uNum) (natToBin Du) (unaryConst i.val) b))
      (encZ 0) encDef =
      encZ ((allDirs4 d).foldl (fun acc dirs =>
        acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0) 0) := by
    apply framedFold_intAdd_eq (fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))) _ _ (allDirs4 d)
    · intro dirs _; exact evalDefBucketGradBits_eq dirs uNum hDu i (zst.defaultCells dirs)
    · intro k _
      have hnat := bucket_sum_natAbs_lt ((allDirs4 d).take k)
        (fun dirs => (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0)
        (fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))) 31
        (fun dirs _ => by
          rw [foldl_add_eq_sum, zero_add]
          have h1 := list_sum_natAbs_lt (zst.defaultCells dirs)
            (fun c => evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) encodeZDefaultCell 30
            (fun c _ => evalCellConst4ZGrad_natAbs_lt dirs c uNum Du i)
          have h2 : (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length ≤
              (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))).length := by
            unfold pack2; simp only [List.length_append]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
      have hsub : (encodeFramedList (((allDirs4 d).take k).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length ≤ encDef.length :=
        encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k (allDirs4 d)))
      rw [pad1024_length, List.length_append, List.length_append]; linarith
  have hdyn : framedFoldBits (pad1024 (pack2 encDef encDyn ++ encodeVecInt uNum ++ natToBin Du))
      (fun acc b => intAddBits acc (evalDynBucketGradBits (encodeVecInt uNum) (natToBin Du) (unaryConst i.val) b))
      (encZ 0) encDyn =
      encZ ((allDynKeys d D).foldl (fun acc k =>
        acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZGrad k.2.1 c.regime c.wInt c.dbm uNum Du i) 0) 0) := by
    apply framedFold_intAdd_eq (fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) _ _ (allDynKeys d D)
    · intro k _; exact evalDynBucketGradBits_eq k.1.val k.2.1 k.2.2 uNum hDu i (zst.dynamicCells k.1 k.2.1 k.2.2)
    · intro k _
      have hnat := bucket_sum_natAbs_lt ((allDynKeys d D).take k)
        (fun key => (zst.dynamicCells key.1 key.2.1 key.2.2).foldl (fun a c => a + evalCell5ZGrad key.2.1 c.regime c.wInt c.dbm uNum Du i) 0)
        (fun key => pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell))) 31
        (fun key _ => by
          rw [foldl_add_eq_sum, zero_add]
          have h1 := list_sum_natAbs_lt (zst.dynamicCells key.1 key.2.1 key.2.2)
            (fun c => evalCell5ZGrad key.2.1 c.regime c.wInt c.dbm uNum Du i) encodeZDynamicCell 30
            (fun c _ => evalCell5ZGrad_natAbs_lt key.2.1 c uNum Du i)
          have h2 : (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)).length ≤
              (pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell))).length := by
            unfold pack3 pack2; simp only [List.length_append]; omega
          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hlen := encZ_length_le_of_natAbs_lt_two_pow hnat
      have hsub : (encodeFramedList (((allDynKeys d D).take k).map fun key => pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)))).length ≤ encDyn.length :=
        encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.take_sublist k (allDynKeys d D)))
      rw [pad1024_length, List.length_append, List.length_append]; linarith
  rw [hdef, hdyn, intAddBits_eq]

private theorem evalPhiZGrad_coord_length_le {N d D : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) (Du : ℕ) (i : Fin d) :
    (encZ (evalPhiZGrad zst uNum Du i)).length ≤ 40 * (encodeZState zst).length + 80 := by
  unfold evalPhiZGrad; dsimp only
  set encDef := encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
  set encDyn := encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
  have hst_def : encDef.length ≤ (encodeZState zst).length := by
    change encDef.length ≤ (pack2 encDef encDyn).length
    unfold pack2; simp only [List.length_append]; have := frame_length_ge_add_one encDef; omega
  have hst_dyn : encDyn.length ≤ (encodeZState zst).length := by
    change encDyn.length ≤ (pack2 encDef encDyn).length
    unfold pack2; simp only [List.length_append]; omega
  have hdef_nat : ((allDirs4 d).foldl (fun acc dirs =>
      acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0) 0).natAbs <
      2 ^ (16 * encDef.length + 32) := by
    rw [foldl_add_eq_sum, zero_add]
    exact bucket_sum_natAbs_lt (allDirs4 d) _ _ 31 fun dirs _ => by
      rw [foldl_add_eq_sum, zero_add]
      have h1 := list_sum_natAbs_lt (zst.defaultCells dirs)
        (fun c => evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) encodeZDefaultCell 30
        (fun c _ => evalCellConst4ZGrad_natAbs_lt dirs c uNum Du i)
      have h2 : (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length ≤
          (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))).length := by
        unfold pack2; simp only [List.length_append]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdyn_nat : ((allDynKeys d D).foldl (fun acc k =>
      acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZGrad k.2.1 c.regime c.wInt c.dbm uNum Du i) 0) 0).natAbs <
      2 ^ (16 * encDyn.length + 32) := by
    rw [foldl_add_eq_sum, zero_add]
    exact bucket_sum_natAbs_lt (allDynKeys d D) _ _ 31 fun key _ => by
      rw [foldl_add_eq_sum, zero_add]
      have h1 := list_sum_natAbs_lt (zst.dynamicCells key.1 key.2.1 key.2.2)
        (fun c => evalCell5ZGrad key.2.1 c.regime c.wInt c.dbm uNum Du i) encodeZDynamicCell 30
        (fun c _ => evalCell5ZGrad_natAbs_lt key.2.1 c uNum Du i)
      have h2 : (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell)).length ≤
          (pack3 (unaryConst key.1.val) (encodeDirs5 key.2.1 key.2.2) (encodeFramedList ((zst.dynamicCells key.1 key.2.1 key.2.2).map encodeZDynamicCell))).length := by
        unfold pack3 pack2; simp only [List.length_append]; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h1 := encZ_length_le_of_natAbs_lt_two_pow hdef_nat
  have h2 := encZ_length_le_of_natAbs_lt_two_pow hdyn_nat
  have hadd := encZ_length_add_le
    ((allDirs4 d).foldl (fun acc dirs => acc + (zst.defaultCells dirs).foldl (fun a c => a + evalCellConst4ZGrad dirs c.τ0 c.wInt c.dbm uNum Du i) 0) 0)
    ((allDynKeys d D).foldl (fun acc k => acc + (zst.dynamicCells k.1 k.2.1 k.2.2).foldl (fun a c => a + evalCell5ZGrad k.2.1 c.regime c.wInt c.dbm uNum Du i) 0) 0)
  omega

/-- **Main Exactness Theorem for `evalPhiAndSubgradZBits`**:
Computes `pack2 (encZ valNum) (encodeVecInt gradNum)` in `BitPoly`, matching `evalPhiAndSubgradZ`
(and hence `evalPhiAndSubgrad` by `evalPhiAndSubgradZ_eq`). -/
theorem evalPhiAndSubgradZBits_eq {N d D : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    evalPhiAndSubgradZBits (unaryConst d) (encodeZState zst) (encodeVecInt uNum) (natToBin Du) =
      pack2 (encZ (evalPhiAndSubgradZ zst uNum Du).1)
        (encodeVecInt (evalPhiAndSubgradZ zst uNum Du).2) := by
  unfold evalPhiAndSubgradZBits evalPhiAndSubgradZ
  dsimp only
  rw [evalPhiZValBits_eq zst uNum hDu, unaryRangeBits_eq d]
  congr 1
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map
      (fun encI => evalPhiZGradCoordBits (encodeZState zst) (encodeVecInt uNum) (natToBin Du) encI) =
      (List.finRange d).map fun i => encZ (evalPhiZGrad zst uNum Du i) := by
    rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    exact evalPhiZGradCoordBits_eq zst uNum hDu i
  rw [framedMapBits_eq]
  · exact congrArg encodeFramedList hmap_eq
  · rw [hmap_eq]
    have hrange_len : (encodeFramedList ((List.finRange d).map fun i => unaryConst i.val)).length ≤
        3 * d * (d + 2) := by
      have haux : ∀ (L : List (Fin d)),
          (encodeFramedList (L.map fun i => unaryConst i.val)).length ≤ L.length * (3 * d + 4) := by
        intro L; induction L with
        | nil => simp [encodeFramedList]
        | cons i is ih =>
          simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
          have hf := frame_length_le (unaryConst i.val)
          rw [unaryConst_length] at hf
          have hi := i.isLt
          rw [Nat.succ_mul]; omega
      have h1 := haux (List.finRange d)
      rw [List.length_finRange] at h1
      nlinarith
    have hgrad_len : (encodeFramedList ((List.finRange d).map fun i => encZ (evalPhiZGrad zst uNum Du i))).length ≤
        d * (120 * (encodeZState zst).length + 250) := by
      have haux : ∀ (L : List (Fin d)),
          (encodeFramedList (L.map fun i => encZ (evalPhiZGrad zst uNum Du i))).length ≤
            L.length * (120 * (encodeZState zst).length + 250) := by
        intro L; induction L with
        | nil => simp [encodeFramedList]
        | cons i is ih =>
          simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
          have hf := frame_length_le (encZ (evalPhiZGrad zst uNum Du i))
          have hg := evalPhiZGrad_coord_length_le zst uNum Du i
          rw [Nat.succ_mul]; omega
      have h1 := haux (List.finRange d)
      rwa [List.length_finRange] at h1
    have hpad := padGiga2_length_ge (unaryConst d) (encodeZState zst ++ encodeVecInt uNum ++ natToBin Du)
    simp only [unaryConst_length, List.length_append] at hpad
    have hd_st : d ≤ (encodeZState zst).length + 1 := by
      -- Even without this, d <= d + 1 and padGiga2 has 10^12 * (d + 1) * (st + u + Du + 1),
      -- wait: hrange_len has 3 * d * (d + 2), which needs d <= st + 1? Let's check!
      -- Actually, if d = 0 it's 0; if d >= 1, allDirs4 d has (2*d)^4 >= d buckets, so d <= (encodeZState zst).length!
      by_cases hd0 : d = 0
      · omega
      · have hne : 0 < (allDirs4 d).length := by
          unfold allDirs4
          have hsc : 0 < (allSignedCoords d).length := by
            unfold allSignedCoords; simp; omega
          simp [List.length_flatMap, hsc]
        -- Even simpler: (allDirs4 d).length = (2*d)^4 >= d, and each bucket contributes >= 1 bit!
        have hlen_dirs : d ≤ (allDirs4 d).length := by
          have hsc : d ≤ (allSignedCoords d).length := by
            unfold allSignedCoords
            have : ∀ (L : List (Fin d)), L.length ≤ (L.flatMap fun i => [(i, false), (i, true)]).length := by
              intro L; induction L with | nil => simp | cons _ _ ih => simp; omega
            have := this (List.finRange d); rwa [List.length_finRange] at this
          have hfm_ge : ∀ {α β : Type} (L : List α) (g : α → List β),
              (∀ a ∈ L, 1 ≤ (g a).length) → L.length ≤ (L.flatMap g).length := by
            intro _ _ L g hg; induction L with
            | nil => simp
            | cons a as ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons]
              have h1 := hg a (List.mem_cons_self ..)
              have h2 := ih (fun x hx => hg x (List.mem_cons_of_mem a hx))
              omega
          unfold allDirs4
          refine le_trans hsc (hfm_ge (allSignedCoords d) _ fun s0 _ => le_trans (by omega : 1 ≤ (allSignedCoords d).length) ?_)
          refine hfm_ge (allSignedCoords d) _ fun s1 _ => le_trans (by omega : 1 ≤ (allSignedCoords d).length) ?_
          refine hfm_ge (allSignedCoords d) _ fun s2 _ => ?_
          rw [List.length_map]; omega
        have hlen_st : (allDirs4 d).length ≤ (encodeZState zst).length := by
          have h2 : ∀ (L : List (Fin 4 → SignedCoord d)), L.length ≤
              (encodeFramedList (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length := by
            intro L; induction L with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
              have := frame_length_ge_add_one (pack2 (encodeDirs4 x) (encodeFramedList ((zst.defaultCells x).map encodeZDefaultCell)))
              omega
          have h2d := h2 (allDirs4 d)
          have h1 := frame_length_ge_add_one (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))))
          unfold encodeZState
          rw [pack2, List.length_append]
          omega
        omega
    nlinarith

end BitPolyFearnleyEval
end EntropyGames.TM2
