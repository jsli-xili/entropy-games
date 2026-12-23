import EntropyGames.Fearnley.PolyCellPruning
import EntropyGames.Fearnley.ContractionSolver
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Fixed-Precision Dyadic Rounded Ellipsoid & Polynomial-Size Zero-Oracle Solver (`RoundedEllipsoid`)

Upgrades `ellipsoidStep` / `ellipsoidMinimize` / `recSolveCompressed` to strictly
polynomial bit-width and strictly polynomial cell count:
1. **Pure-`ℚ` Loewner Order Lemmas**:
   - `SymPosDef.det_pos`, `SymPosDef.inv_spec`: every `SymPosDef` matrix over `ℚ` is invertible
     with symmetric positive definite inverse.
   - `spd_inv_loewner_anti`: `0 ≺ B ⪯ C → C⁻¹ ⪯ B⁻¹`.
   - `spd_det_le_of_loewner`: `0 ≺ B ⪯ C → B.det ≤ C.det` (pure `ℚ` Schur-complement induction).
2. **Fixed-Precision Dyadic Rounded Ellipsoid (`ellipsoidStepRounded`)**:
   Every step rounds `(c', ellipInflate d • A')` to the dyadic grid `2^(-p)` with diagonal
   shift `(d / 2^p) • I`, preserving:
   - exact dyadic denominator `2^p` for all entries of `c_tilde` and `A_tilde`;
   - `SymPosDef A_tilde` with inverse spectral bound `Λ' = 4 * Λ`;
   - exact containment `(y - c_tilde)^T A_tilde⁻¹ (y - c_tilde) ≤ 1`;
   - exponential volume shrinkage `A_tilde.det ≤ exp(-1 / (8 * (d + 1))) * A.det`.
3. **Complete Polynomial-Bit-Size & Polynomial-Cell-Count Zero-Oracle Solver**:
   `ellipsoidBalOracleRounded`, `recSolveCompressedPoly`, and `fearnleyContractionAnswerPoly`
   with `fearnleyContractionAnswerPoly_valid : ValidContractionAnswer G (fearnleyContractionAnswerPoly G)`.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators
open EntropyGames.TM2.BitPolyOracleEval

set_option autoImplicit false

/-! ## 1. Pure-`ℚ` SPD Invertibility & Loewner Order Lemmas -/

/-- Convert `SymPosDef A` to Mathlib's `Matrix.PosDef A` over `ℚ`. -/
theorem SymPosDef.toPosDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) :
    A.PosDef := by
  refine ⟨?_, fun v hv => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have := congrFun (congrFun hA.symm i) j
    simpa [Matrix.transpose_apply] using this
  · have hv' : (v : Fin d → ℚ) ≠ 0 := fun h => hv (by ext i; exact congrFun h i)
    have hsum : (v.sum fun i xi => v.sum fun j xj => xi * A i j * xj) =
        dotProduct (v : Fin d → ℚ) (A.mulVec (v : Fin d → ℚ)) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      apply Finset.sum_congr rfl; intro j _; ring
    simpa [star_trivial, hsum] using hA.pos (v : Fin d → ℚ) hv'

theorem SymPosDef.det_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) :
    0 < A.det :=
  hA.toPosDef.det_pos

theorem SymPosDef.mul_inv_eq_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos))

theorem SymPosDef.inv_transpose {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) :
    A⁻¹.transpose = A⁻¹ := by
  have h1 : A⁻¹.transpose * A.transpose = (A * A⁻¹).transpose := (Matrix.transpose_mul A A⁻¹).symm
  rw [hA.mul_inv_eq_one, Matrix.transpose_one, hA.symm] at h1
  calc A⁻¹.transpose = A⁻¹.transpose * (A * A⁻¹) := by rw [hA.mul_inv_eq_one, Matrix.mul_one]
    _ = (A⁻¹.transpose * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * A⁻¹ := by rw [h1]
    _ = A⁻¹ := Matrix.one_mul _

theorem SymPosDef.inv_spd {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) :
    SymPosDef A⁻¹ := by
  refine ⟨hA.inv_transpose, fun v hv => ?_⟩
  let u := A⁻¹.mulVec v
  have hu : u ≠ 0 := by
    intro h0; apply hv
    have := congrArg A.mulVec h0
    rw [Matrix.mulVec_zero] at this
    dsimp only [u] at this
    rw [Matrix.mulVec_mulVec, hA.mul_inv_eq_one, Matrix.one_mulVec] at this
    exact this
  have heq : dotProduct v (A⁻¹.mulVec v) = dotProduct u (A.mulVec u) := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, hA.mul_inv_eq_one, Matrix.one_mulVec, dotProduct_comm]
  rw [heq]; exact hA.pos u hu

/-- Inverse Loewner anti-monotonicity over `ℚ`:
if `B, C` are SPD and `∀ v, v^T B v ≤ v^T C v`, then `∀ v, v^T C⁻¹ v ≤ v^T B⁻¹ v`. -/
theorem spd_inv_loewner_anti {d : ℕ}
    {B C : Matrix (Fin d) (Fin d) ℚ}
    (hB : SymPosDef B) (hC : SymPosDef C)
    (hle : ∀ v : Fin d → ℚ, dotProduct v (B.mulVec v) ≤ dotProduct v (C.mulVec v)) :
    ∀ v : Fin d → ℚ, dotProduct v (C⁻¹.mulVec v) ≤ dotProduct v (B⁻¹.mulVec v) := by
  intro v
  set u := C⁻¹.mulVec v
  set w := B⁻¹.mulVec v
  have hCu : C.mulVec u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hC.mul_inv_eq_one, Matrix.one_mulVec]
  have hBw : B.mulVec w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hB.mul_inv_eq_one, Matrix.one_mulVec]
  have hnn : 0 ≤ dotProduct (u - w) (B.mulVec (u - w)) := hB.nonneg (u - w)
  have hsymB : dotProduct w (B.mulVec u) = dotProduct u (B.mulVec w) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB.symm, dotProduct_comm]
  have hexp : dotProduct (u - w) (B.mulVec (u - w)) =
      dotProduct u (B.mulVec u) - 2 * dotProduct u (B.mulVec w) + dotProduct w (B.mulVec w) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymB]; ring
  have hBu_le : dotProduct u (B.mulVec u) ≤ dotProduct u (C.mulVec u) := hle u
  have huC : dotProduct u (C.mulVec u) = dotProduct v (C⁻¹.mulVec v) := by
    rw [hCu, dotProduct_comm]
  have huBw : dotProduct u (B.mulVec w) = dotProduct v (C⁻¹.mulVec v) := by
    rw [hBw, dotProduct_comm]
  have hwBw : dotProduct w (B.mulVec w) = dotProduct v (B⁻¹.mulVec v) := by
    rw [hBw, dotProduct_comm]
  linarith

/-- Helper: Schur-complement quadratic form identity for a symmetric `(d + 1) × (d + 1)` matrix. -/
private theorem schur_quad_eq {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ)
    (hMsym : M.transpose = M) (ha : M 0 0 ≠ 0) (t : ℚ) (y : Fin d → ℚ) :
    let a := M 0 0
    let w : Fin d → ℚ := fun i => M i.succ 0
    let S : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => M i.succ j.succ - (w i * w j) / a
    dotProduct (Fin.cons t y) (M.mulVec (Fin.cons t y)) =
      a * (t + dotProduct w y / a) ^ 2 + dotProduct y (S.mulVec y) := by
  dsimp only
  have hM0 : ∀ i : Fin d, M 0 i.succ = M i.succ 0 := fun i => by
    have := congrFun (congrFun hMsym i.succ) 0
    simpa [Matrix.transpose_apply] using this
  have hdot : dotProduct (Fin.cons t y) (M.mulVec (Fin.cons t y)) =
      M 0 0 * t * t + 2 * t * dotProduct (fun i => M i.succ 0) y +
      dotProduct y ((Matrix.of fun i j => M i.succ j.succ).mulVec y) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hM0]
    have h1 : ∑ i : Fin d, y i * (M i.succ 0 * t + ∑ j : Fin d, M i.succ j.succ * y j) =
        t * (∑ i : Fin d, M i.succ 0 * y i) + ∑ i : Fin d, y i * (∑ j : Fin d, M i.succ j.succ * y j) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro i _; ring
    have h2 : t * (M 0 0 * t + ∑ i : Fin d, M i.succ 0 * y i) =
        M 0 0 * t * t + t * ∑ i : Fin d, M i.succ 0 * y i := by ring
    simp only [Matrix.of_apply]; rw [h1, h2]; ring
  have hS : dotProduct y ((Matrix.of fun i j => M i.succ j.succ - (M i.succ 0 * M j.succ 0) / M 0 0).mulVec y) =
      dotProduct y ((Matrix.of fun i j => M i.succ j.succ).mulVec y) -
      (dotProduct (fun i => M i.succ 0) y) ^ 2 / M 0 0 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hsub : ∀ i : Fin d,
        ∑ j : Fin d, (M i.succ j.succ - M i.succ 0 * M j.succ 0 / M 0 0) * y j =
        (∑ j : Fin d, M i.succ j.succ * y j) - (M i.succ 0 / M 0 0) * (∑ j : Fin d, M j.succ 0 * y j) := by
      intro i
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [hsub, mul_sub, Finset.sum_sub_distrib]
    congr 1
    have hpull : ∑ i : Fin d, y i * (M i.succ 0 / M 0 0 * ∑ j : Fin d, M j.succ 0 * y j) =
        (∑ i : Fin d, M i.succ 0 * y i) * (∑ j : Fin d, M j.succ 0 * y j) / M 0 0 := by
      have hre : ∀ i : Fin d, y i * (M i.succ 0 / M 0 0 * ∑ j : Fin d, M j.succ 0 * y j) =
          (M i.succ 0 * y i) * ((∑ j : Fin d, M j.succ 0 * y j) / M 0 0) := fun i => by ring
      simp_rw [hre, ← Finset.sum_mul]
      ring
    rw [hpull, sq]
  rw [hdot, hS]
  field_simp [ha]
  ring

/-- Helper: Schur-complement determinant factorization `M.det = M 0 0 * S.det`. -/
private theorem schur_det_eq {d : ℕ} (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ) (ha : M 0 0 ≠ 0) :
    let a := M 0 0
    let w : Fin d → ℚ := fun i => M i.succ 0
    let S : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => M i.succ j.succ - (w i * M 0 j.succ) / a
    M.det = a * S.det := by
  dsimp only
  let L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun i j =>
      if i = j then 1
      else if j = 0 then -(M i 0 / M 0 0)
      else 0
  have hL_det : L.det = 1 := by
    have hLT : L.IsLowerTriangular := by
      intro i j hij
      simp only [L, Matrix.of_apply]
      have hne : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero _ hij
      simp [hne, hj0]
    rw [Matrix.det_of_isLowerTriangular L hLT]
    apply Finset.prod_eq_one
    intro i _; simp [L]
  let P := L * M
  have hP_det : P.det = M.det := by
    dsimp only [P]; rw [Matrix.det_mul, hL_det, one_mul]
  have hP00 : P 0 0 = M 0 0 := by
    simp only [P, Matrix.mul_apply, L, Matrix.of_apply, Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero, eq_comm]
  have hPi0 : ∀ i : Fin d, P i.succ 0 = 0 := by
    intro i
    simp only [P, Matrix.mul_apply, L, Matrix.of_apply, Fin.sum_univ_succ, Fin.succ_ne_zero,
      ↓reduceIte, Fin.succ_inj]
    have hsum : ∑ j : Fin d, (if i = j then (1 : ℚ) else 0) * M j.succ 0 = M i.succ 0 := by
      have : ∀ j : Fin d, (if i = j then (1 : ℚ) else 0) * M j.succ 0 =
          if j = i then M i.succ 0 else 0 := fun j => by
        by_cases h : j = i
        · subst h; simp
        · have : i ≠ j := Ne.symm h; simp [h, this]
      simp_rw [this, Finset.sum_ite_eq']; simp
    rw [hsum]; field_simp [ha]; ring
  have hPsub : P.submatrix Fin.succ Fin.succ =
      Matrix.of (fun i j => M i.succ j.succ - (M i.succ 0 * M 0 j.succ) / M 0 0) := by
    ext i j
    simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, L, Matrix.of_apply,
      Fin.sum_univ_succ, Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
    have hsum : ∑ k : Fin d, (if i = k then (1 : ℚ) else 0) * M k.succ j.succ = M i.succ j.succ := by
      have : ∀ k : Fin d, (if i = k then (1 : ℚ) else 0) * M k.succ j.succ =
          if k = i then M i.succ j.succ else 0 := fun k => by
        by_cases h : k = i
        · subst h; simp
        · have : i ≠ k := Ne.symm h; simp [h, this]
      simp_rw [this, Finset.sum_ite_eq']; simp
    rw [hsum]; ring
  rw [← hP_det, Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, hP00, Fin.succAbove_zero,
    hPi0, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, hPsub]

/-- **Determinant Loewner Monotonicity over `ℚ`**:
If `B, C` are SPD and `∀ v, v^T B v ≤ v^T C v`, then `B.det ≤ C.det`. -/
theorem spd_det_le_of_loewner :
    ∀ {d : ℕ} {B C : Matrix (Fin d) (Fin d) ℚ},
      SymPosDef B → SymPosDef C →
      (∀ v : Fin d → ℚ, dotProduct v (B.mulVec v) ≤ dotProduct v (C.mulVec v)) →
      B.det ≤ C.det
  | 0, B, C, _, _, _ => by simp
  | d + 1, B, C, hB, hC, hle => by
    have hb_pos : 0 < B 0 0 := hB.diag_pos 0
    have hc_pos : 0 < C 0 0 := hC.diag_pos 0
    have hb_ne : B 0 0 ≠ 0 := ne_of_gt hb_pos
    have hc_ne : C 0 0 ≠ 0 := ne_of_gt hc_pos
    have hb_le_c : B 0 0 ≤ C 0 0 := by
      have h := hle (Pi.single 0 1)
      simpa [Matrix.mulVec_single, dotProduct_single] using h
    let SB : Matrix (Fin d) (Fin d) ℚ :=
      Matrix.of fun i j => B i.succ j.succ - (B i.succ 0 * B j.succ 0) / B 0 0
    let SC : Matrix (Fin d) (Fin d) ℚ :=
      Matrix.of fun i j => C i.succ j.succ - (C i.succ 0 * C j.succ 0) / C 0 0
    have hSB_spd : SymPosDef SB := by
      refine ⟨?_, fun y hy => ?_⟩
      · ext i j; simp only [Matrix.transpose_apply, SB, Matrix.of_apply]
        have := congrFun (congrFun hB.symm i.succ) j.succ
        simp only [Matrix.transpose_apply] at this
        rw [this]; ring
      · set t := -dotProduct (fun i => B i.succ 0) y / B 0 0
        have hq := schur_quad_eq B hB.symm hb_ne t y; dsimp only at hq
        have ht0 : t + dotProduct (fun i => B i.succ 0) y / B 0 0 = 0 := by dsimp only [t]; ring
        rw [ht0] at hq
        have hne : Fin.cons (α := fun _ => ℚ) t y ≠ 0 := by
          intro h0
          apply hy
          funext i
          exact congrFun h0 i.succ
        have hpos := hB.pos (Fin.cons t y) hne
        dsimp only [SB]; linarith
    have hSC_spd : SymPosDef SC := by
      refine ⟨?_, fun y hy => ?_⟩
      · ext i j; simp only [Matrix.transpose_apply, SC, Matrix.of_apply]
        have := congrFun (congrFun hC.symm i.succ) j.succ
        simp only [Matrix.transpose_apply] at this
        rw [this]; ring
      · set t := -dotProduct (fun i => C i.succ 0) y / C 0 0
        have hq := schur_quad_eq C hC.symm hc_ne t y; dsimp only at hq
        have ht0 : t + dotProduct (fun i => C i.succ 0) y / C 0 0 = 0 := by dsimp only [t]; ring
        rw [ht0] at hq
        have hne : Fin.cons (α := fun _ => ℚ) t y ≠ 0 := by
          intro h0
          apply hy
          funext i
          exact congrFun h0 i.succ
        have hpos := hC.pos (Fin.cons t y) hne
        dsimp only [SC]; linarith
    have hS_le : ∀ y : Fin d → ℚ, dotProduct y (SB.mulVec y) ≤ dotProduct y (SC.mulVec y) := by
      intro y
      set tC := -dotProduct (fun i => C i.succ 0) y / C 0 0
      have hqB := schur_quad_eq B hB.symm hb_ne tC y; dsimp only at hqB
      have hqC := schur_quad_eq C hC.symm hc_ne tC y; dsimp only at hqC
      have htC0 : tC + dotProduct (fun i => C i.succ 0) y / C 0 0 = 0 := by dsimp only [tC]; ring
      rw [htC0] at hqC
      have hsq_nn : 0 ≤ B 0 0 * (tC + dotProduct (fun i => B i.succ 0) y / B 0 0) ^ 2 :=
        mul_nonneg (le_of_lt hb_pos) (sq_nonneg _)
      have hBC := hle (Fin.cons tC y)
      dsimp only [SB, SC]
      linarith
    have hSB_det_le : SB.det ≤ SC.det := spd_det_le_of_loewner hSB_spd hSC_spd hS_le
    have hB_det : B.det = B 0 0 * SB.det := by
      have h := schur_det_eq B hb_ne
      have hsym : ∀ j : Fin d, B 0 j.succ = B j.succ 0 := fun j => by
        have := congrFun (congrFun hB.symm j.succ) 0
        simpa [Matrix.transpose_apply] using this
      simpa [SB, hsym] using h
    have hC_det : C.det = C 0 0 * SC.det := by
      have h := schur_det_eq C hc_ne
      have hsym : ∀ j : Fin d, C 0 j.succ = C j.succ 0 := fun j => by
        have := congrFun (congrFun hC.symm j.succ) 0
        simpa [Matrix.transpose_apply] using this
      simpa [SC, hsym] using h
    rw [hB_det, hC_det]
    exact mul_le_mul hb_le_c hSB_det_le (le_of_lt hSB_spd.det_pos) (le_of_lt hc_pos)

/-! ## 2. Fixed-Precision Dyadic Rounding & Rounded Ellipsoid Step -/

/-- Round `x : ℚ` down to the dyadic grid `2^(-p) * ℤ`. -/
def roundDyadic (p : ℕ) (x : ℚ) : ℚ :=
  (⌊x * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p

theorem roundDyadic_err (p : ℕ) (x : ℚ) :
    |roundDyadic p x - x| ≤ 1 / (2 : ℚ) ^ p := by
  unfold roundDyadic
  have h2 : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  have hfl1 : (⌊x * (2 : ℚ) ^ p⌋ : ℚ) ≤ x * (2 : ℚ) ^ p := Int.floor_le _
  have hfl2 : x * (2 : ℚ) ^ p - 1 < (⌊x * (2 : ℚ) ^ p⌋ : ℚ) := Int.sub_one_lt_floor _
  rw [abs_le]
  constructor
  · have h1 : (x * (2 : ℚ) ^ p - 1) / (2 : ℚ) ^ p ≤ (⌊x * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p :=
      div_le_div_of_nonneg_right (le_of_lt hfl2) (le_of_lt h2)
    have hsub : (x * (2 : ℚ) ^ p - 1) / (2 : ℚ) ^ p = x - 1 / (2 : ℚ) ^ p := by
      field_simp [ne_of_gt h2]
    linarith
  · have : (⌊x * (2 : ℚ) ^ p⌋ : ℚ) / (2 : ℚ) ^ p ≤ x := by
      rw [div_le_iff₀ h2]; exact hfl1
    have hnn : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ p := by positivity
    linarith

theorem roundDyadic_dyadic (p : ℕ) (x : ℚ) :
    ∃ k : ℤ, roundDyadic p x = (k : ℚ) / (2 : ℚ) ^ p :=
  ⟨⌊x * (2 : ℚ) ^ p⌋, rfl⟩

/-- Small multiplicative inflation factor `1 + 1 / (16 * d * (d + 1))` to absorb dyadic rounding. -/
def ellipInflate (d : ℕ) : ℚ :=
  1 + 1 / (16 * (d : ℚ) * ((d : ℚ) + 1))

/-- **Fixed-Precision Dyadic Rounded Ellipsoid Step (`ellipsoidStepRounded`)**:
Computes `(c', A') = ellipsoidStep c A g`, inflates `A'' = ellipInflate d • A'`, rounds
`c'` and `A''` to the dyadic grid `2^(-p)`, and shifts the diagonal by `(d / 2^p) • I`.
Every output entry has exact dyadic denominator `2^p`! -/
def ellipsoidStepRounded {d : ℕ} (p : ℕ) (c : Fin d → ℚ)
    (A : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ) :
    (Fin d → ℚ) × Matrix (Fin d) (Fin d) ℚ :=
  let (c', A') := ellipsoidStep c A g
  let A'' := ellipInflate d • A'
  let cTilde : Fin d → ℚ := fun i => roundDyadic p (c' i)
  let A_sym : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.of fun i j => roundDyadic p (A'' (min i j) (max i j))
  let δ : ℚ := 1 / (2 : ℚ) ^ p
  let ATilde : Matrix (Fin d) (Fin d) ℚ :=
    A_sym + ((d : ℚ) * δ) • (1 : Matrix (Fin d) (Fin d) ℚ)
  (cTilde, ATilde)

/-- Helper: quadratic form bound for entrywise bounded perturbation `|E i j| ≤ δ`:
`|v^T E v| ≤ d * δ * (v^T v)`. -/
private theorem quad_abs_le_of_entry_le {d : ℕ} (E : Matrix (Fin d) (Fin d) ℚ) (δ : ℚ)
    (hδ : 0 ≤ δ) (hE : ∀ i j, |E i j| ≤ δ) (v : Fin d → ℚ) :
    |dotProduct v (E.mulVec v)| ≤ (d : ℚ) * δ * dotProduct v v := by
  have h1 : |dotProduct v (E.mulVec v)| ≤ ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| := by
    calc |dotProduct v (E.mulVec v)|
        = |∑ i : Fin d, ∑ j : Fin d, v i * E i j * v j| := by
          congr 1
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ ∑ i : Fin d, |∑ j : Fin d, v i * E i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i * E i j * v j| :=
          Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [abs_mul, abs_mul]
  have h2 : ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| ≤
      δ * (∑ i : Fin d, |v i|) ^ 2 := by
    have hle : ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| ≤
        ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have hij := hE i j
      have hab : 0 ≤ |v i| * |v j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hij hab
      linarith
    have hfac : ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|) = δ * (∑ i : Fin d, |v i|) ^ 2 := by
      calc ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|)
          = δ * ∑ i : Fin d, ∑ j : Fin d, |v i| * |v j| := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
        _ = δ * (∑ i : Fin d, |v i|) ^ 2 := by
              congr 1; rw [sq, Finset.sum_mul_sum]
    linarith
  have hcs : (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℚ) * dotProduct v v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ => (1 : ℚ)) (fun i => |v i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    simpa [dotProduct, sq] using h
  have h3 : δ * (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℚ) * δ * dotProduct v v := by
    have := mul_le_mul_of_nonneg_left hcs hδ
    linarith
  linarith

set_option maxHeartbeats 800000 in
/-- **Rounded Ellipsoid Step Specification (`ellipsoidStepRounded_spec`)**:
For `d ≥ 2`, SPD `A` with `A⁻¹ ⪯ Λ • I` (`1 ≤ Λ`), `g ≠ 0`, and dyadic precision `p` satisfying
`64 * d^3 * (d + 1)^2 * Λ ≤ 2^p`:
1. `ATilde` is `SymPosDef` with exact dyadic denominator `2^p` for all entries of `cTilde` and `ATilde`;
2. `ATilde⁻¹ ⪯ (4 * Λ) • I`;
3. **Exact Containment**: every `y` with `(y - c)^T A⁻¹ (y - c) ≤ 1` and `g^T (y - c) ≤ 0`
   satisfies `(y - cTilde)^T ATilde⁻¹ (y - cTilde) ≤ 1`;
4. **Exponential Volume Shrinkage**: `(ATilde.det : ℝ) ≤ Real.exp (- 1 / (8 * (d + 1))) * (A.det : ℝ)`. -/
theorem ellipsoidStepRounded_spec {d : ℕ} (hd : 2 ≤ d) (p : ℕ)
    (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (hA : SymPosDef A)
    (Λ : ℚ) (hΛ1 : 1 ≤ Λ)
    (hΛ : ∀ v : Fin d → ℚ, dotProduct v (A⁻¹.mulVec v) ≤ Λ * dotProduct v v)
    (g : Fin d → ℚ) (hg : g ≠ 0)
    (hp : 64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ ≤ (2 : ℚ) ^ p) :
    let res := ellipsoidStepRounded p c A g
    SymPosDef res.2 ∧
    (∀ i, ∃ k : ℤ, res.1 i = (k : ℚ) / (2 : ℚ) ^ p) ∧
    (∀ i j, ∃ k : ℤ, res.2 i j = (k : ℚ) / (2 : ℚ) ^ p) ∧
    (∀ v : Fin d → ℚ, dotProduct v (res.2⁻¹.mulVec v) ≤ (4 * Λ) * dotProduct v v) ∧
    (∀ y : Fin d → ℚ,
      dotProduct (y - c) (A⁻¹.mulVec (y - c)) ≤ 1 →
      dotProduct g (y - c) ≤ 0 →
      dotProduct (y - res.1) (res.2⁻¹.mulVec (y - res.1)) ≤ 1) ∧
    ((res.2.det : ℝ) ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) * (A.det : ℝ)) := by
  dsimp only
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
  have hdR : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  have h2p_pos : (0 : ℚ) < (2 : ℚ) ^ p := by positivity
  set δ : ℚ := 1 / (2 : ℚ) ^ p
  have hδ_pos : 0 < δ := by positivity
  -- Exact unrounded step
  have hExact := ellipsoidStep_spec hd c A A⁻¹ hA hA.inv_transpose hA.mul_inv_eq_one g hg
  set c' := (ellipsoidStep c A g).1
  set A' := (ellipsoidStep c A g).2
  set Ag := A.mulVec g
  set q := dotProduct g Ag
  set Ainv' := ellipsoidStepInv A⁻¹ g q
  have hA'_inv : A'⁻¹ = Ainv' := by
    calc A'⁻¹ = A'⁻¹ * (A' * Ainv') := by rw [hExact.1, Matrix.mul_one]
      _ = (A'⁻¹ * A') * Ainv' := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * Ainv' := by
        rw [Matrix.nonsing_inv_mul A' (isUnit_iff_ne_zero.mpr (ne_of_gt hExact.2.2.1.det_pos))]
      _ = Ainv' := Matrix.one_mul _
  have hq_pos : 0 < q := hA.pos g hg
  -- Bound Ainv' ⪯ (4 * Λ) • I
  have hAinv'_le : ∀ v : Fin d → ℚ, dotProduct v (Ainv'.mulVec v) ≤ (4 * Λ) * dotProduct v v := by
    intro v
    have hcs : (dotProduct g v) ^ 2 ≤ q * dotProduct v (A⁻¹.mulVec v) := by
      have h := hA.cauchy_schwarz g (A⁻¹.mulVec v)
      have hAg : A.mulVec (A⁻¹.mulVec v) = v := by
        rw [Matrix.mulVec_mulVec, hA.mul_inv_eq_one, Matrix.one_mulVec]
      have hdot1 : dotProduct g (A.mulVec (A⁻¹.mulVec v)) = dotProduct g v := by rw [hAg]
      have hdot2 : dotProduct (A⁻¹.mulVec v) (A.mulVec (A⁻¹.mulVec v)) = dotProduct v (A⁻¹.mulVec v) := by
        rw [hAg, dotProduct_comm]
      rw [hdot1, hdot2] at h
      exact h
    have hexp : dotProduct v (Ainv'.mulVec v) =
        (1 / ellipGamma d) * (dotProduct v (A⁻¹.mulVec v) + (2 / (((d : ℚ) - 1) * q)) * (dotProduct g v) ^ 2) := by
      unfold Ainv' ellipsoidStepInv
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 2
      have houter : dotProduct v ((Matrix.of fun i j => g i * g j).mulVec v) = (dotProduct g v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [houter]
    rw [hexp]
    have hgam_ge1 : (1 : ℚ) ≤ ellipGamma d := by
      unfold ellipGamma
      rw [one_le_div (by nlinarith)]
      nlinarith
    have hdm1 : (1 : ℚ) ≤ (d : ℚ) - 1 := by linarith
    have hterm : (2 / (((d : ℚ) - 1) * q)) * (dotProduct g v) ^ 2 ≤ 2 * dotProduct v (A⁻¹.mulVec v) := by
      have h1 : (2 / (((d : ℚ) - 1) * q)) * (dotProduct g v) ^ 2 ≤
          (2 / (((d : ℚ) - 1) * q)) * (q * dotProduct v (A⁻¹.mulVec v)) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have h2 : (2 / (((d : ℚ) - 1) * q)) * (q * dotProduct v (A⁻¹.mulVec v)) =
          (2 / ((d : ℚ) - 1)) * dotProduct v (A⁻¹.mulVec v) := by
        field_simp [ne_of_gt hq_pos, (by linarith : (d : ℚ) - 1 ≠ 0)]
      have h3 : (2 / ((d : ℚ) - 1)) ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hnn : 0 ≤ dotProduct v (A⁻¹.mulVec v) := hA.inv_spd.nonneg v
      nlinarith
    have h1g : 1 / ellipGamma d ≤ 1 := by rw [div_le_one (by linarith)]; exact hgam_ge1
    have hnnA : 0 ≤ dotProduct v (A⁻¹.mulVec v) := hA.inv_spd.nonneg v
    have hstep1 : (1 / ellipGamma d) * (dotProduct v (A⁻¹.mulVec v) + (2 / (((d : ℚ) - 1) * q)) * (dotProduct g v) ^ 2) ≤
        3 * dotProduct v (A⁻¹.mulVec v) := by
      have hsum : dotProduct v (A⁻¹.mulVec v) + (2 / (((d : ℚ) - 1) * q)) * (dotProduct g v) ^ 2 ≤
          3 * dotProduct v (A⁻¹.mulVec v) := by linarith
      have hpos1g : 0 ≤ 1 / ellipGamma d := by positivity
      nlinarith
    have hvΛ := hΛ v
    have hvv : 0 ≤ dotProduct v v := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    nlinarith
  -- Perturbation bounds for ATilde
  set A'' := ellipInflate d • A'
  set A_sym : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => roundDyadic p (A'' (min i j) (max i j))
  set ATilde : Matrix (Fin d) (Fin d) ℚ := A_sym + ((d : ℚ) * δ) • (1 : Matrix (Fin d) (Fin d) ℚ)
  have hA'_sym : A'.transpose = A' := hExact.2.2.1.symm
  have hA''_sym : A''.transpose = A'' := by
    simp only [A'', Matrix.transpose_smul, hA'_sym]
  have hA_sym_sym : A_sym.transpose = A_sym := by
    ext i j; simp only [Matrix.transpose_apply, A_sym, Matrix.of_apply, min_comm, max_comm]
  have hATilde_sym : ATilde.transpose = ATilde := by
    simp only [ATilde, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hA_sym_sym]
  have hE_bound : ∀ i j, |(A_sym - A'') i j| ≤ δ := by
    intro i j
    simp only [Matrix.sub_apply, A_sym, Matrix.of_apply]
    have hsym_eq : A'' (min i j) (max i j) = A'' i j := by
      rcases le_total i j with hij | hij
      · rw [min_eq_left hij, max_eq_right hij]
      · rw [min_eq_right hij, max_eq_left hij]
        have := congrFun (congrFun hA''_sym i) j
        simpa [Matrix.transpose_apply] using this
    rw [hsym_eq]
    exact roundDyadic_err p (A'' i j)
  have hATilde_ge : ∀ v : Fin d → ℚ, dotProduct v (A''.mulVec v) ≤ dotProduct v (ATilde.mulVec v) := by
    intro v
    have hdiff : dotProduct v (ATilde.mulVec v) - dotProduct v (A''.mulVec v) =
        dotProduct v ((A_sym - A'').mulVec v) + (d : ℚ) * δ * dotProduct v v := by
      simp only [ATilde, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have habs := quad_abs_le_of_entry_le (A_sym - A'') δ (le_of_lt hδ_pos) hE_bound v
    have hlb := (abs_le.mp habs).1
    linarith
  have hATilde_le : ∀ v : Fin d → ℚ,
      dotProduct v (ATilde.mulVec v) ≤ dotProduct v (A''.mulVec v) + 2 * (d : ℚ) * δ * dotProduct v v := by
    intro v
    have hdiff : dotProduct v (ATilde.mulVec v) - dotProduct v (A''.mulVec v) =
        dotProduct v ((A_sym - A'').mulVec v) + (d : ℚ) * δ * dotProduct v v := by
      simp only [ATilde, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have habs := quad_abs_le_of_entry_le (A_sym - A'') δ (le_of_lt hδ_pos) hE_bound v
    have hub := (abs_le.mp habs).2
    linarith
  have hinf_pos : 0 < ellipInflate d := by unfold ellipInflate; positivity
  have hA''_spd : SymPosDef A'' := by
    refine ⟨hA''_sym, fun v hv => ?_⟩
    simp only [A'', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hinf_pos (hExact.2.2.1.pos v hv)
  have hATilde_spd : SymPosDef ATilde :=
    ⟨hATilde_sym, fun v hv => lt_of_lt_of_le (hA''_spd.pos v hv) (hATilde_ge v)⟩
  -- Inverse comparison: ATilde⁻¹ ⪯ A''⁻¹ = (1 / ellipInflate d) • Ainv'
  have hATilde_inv_le_A'' : ∀ v : Fin d → ℚ,
      dotProduct v (ATilde⁻¹.mulVec v) ≤ (1 / ellipInflate d) * dotProduct v (Ainv'.mulVec v) := by
    intro v
    have h1 := spd_inv_loewner_anti hA''_spd hATilde_spd hATilde_ge v
    have hA''_inv : A''⁻¹ = (1 / ellipInflate d) • Ainv' := by
      have hmul : A'' * ((1 / ellipInflate d) • Ainv') = 1 := by
        dsimp only [A'']
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one_div_cancel (ne_of_gt hinf_pos),
          one_smul, hExact.1]
      calc A''⁻¹ = A''⁻¹ * (A'' * ((1 / ellipInflate d) • Ainv')) := by rw [hmul, Matrix.mul_one]
        _ = (A''⁻¹ * A'') * ((1 / ellipInflate d) • Ainv') := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((1 / ellipInflate d) • Ainv') := by
          rw [Matrix.nonsing_inv_mul A'' (isUnit_iff_ne_zero.mpr (ne_of_gt hA''_spd.det_pos))]
        _ = (1 / ellipInflate d) • Ainv' := Matrix.one_mul _
    rw [hA''_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  -- Dyadic denominators
  have hc_dyad : ∀ i, ∃ k : ℤ, (ellipsoidStepRounded p c A g).1 i = (k : ℚ) / (2 : ℚ) ^ p :=
    fun i => roundDyadic_dyadic p (c' i)
  have hA_dyad : ∀ i j, ∃ k : ℤ, (ellipsoidStepRounded p c A g).2 i j = (k : ℚ) / (2 : ℚ) ^ p := by
    intro i j
    obtain ⟨k, hk⟩ := roundDyadic_dyadic p (A'' (min i j) (max i j))
    have hval : (ellipsoidStepRounded p c A g).2 i j =
        A_sym i j + (((d : ℚ) * δ) • (1 : Matrix (Fin d) (Fin d) ℚ)) i j := rfl
    rw [hval]
    simp only [A_sym, Matrix.of_apply, hk, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, δ]
    by_cases hij : i = j
    · subst hij; refine ⟨k + (d : ℤ), ?_⟩; simp only [↓reduceIte, mul_one, Int.cast_add, Int.cast_natCast]; ring
    · refine ⟨k, ?_⟩; simp [hij]
  -- Inverse spectral bound: ATilde⁻¹ ⪯ (4 * Λ) • I
  have hATilde_inv_spec : ∀ v : Fin d → ℚ,
      dotProduct v (ATilde⁻¹.mulVec v) ≤ (4 * Λ) * dotProduct v v := by
    intro v
    have h1 := hATilde_inv_le_A'' v
    have h1inf : 1 / ellipInflate d ≤ 1 := by
      rw [div_le_one hinf_pos]; unfold ellipInflate; have : (0 : ℚ) ≤ 1 / (16 * (d : ℚ) * ((d : ℚ) + 1)) := by positivity
      linarith
    have hnn : 0 ≤ dotProduct v (Ainv'.mulVec v) := hExact.2.2.2.1.nonneg v
    have h2 := hAinv'_le v
    nlinarith
  -- Containment: (y - cTilde)^T ATilde⁻¹ (y - cTilde) ≤ 1
  have hContain : ∀ y : Fin d → ℚ,
      dotProduct (y - c) (A⁻¹.mulVec (y - c)) ≤ 1 →
      dotProduct g (y - c) ≤ 0 →
      dotProduct (y - (ellipsoidStepRounded p c A g).1)
        (ATilde⁻¹.mulVec (y - (ellipsoidStepRounded p c A g).1)) ≤ 1 := by
    intro y hy hgy
    have hu_le : dotProduct (y - c') (Ainv'.mulVec (y - c')) ≤ 1 := hExact.2.2.2.2.2 y hy hgy
    set u := y - c'
    set dc := (ellipsoidStepRounded p c A g).1 - c'
    have hsub : y - (ellipsoidStepRounded p c A g).1 = u - dc := by ext i; simp [u, dc]
    rw [hsub]
    set α : ℚ := 1 / (32 * (d : ℚ) * ((d : ℚ) + 1))
    have hα_pos : 0 < α := by positivity
    -- Cauchy-Schwarz style quadratic split:
    -- (u - dc)^T M (u - dc) ≤ (1 + α) u^T M u + (1 + α⁻¹) dc^T M dc
    have hsplit : dotProduct (u - dc) (ATilde⁻¹.mulVec (u - dc)) ≤
        (1 + α) * dotProduct u (ATilde⁻¹.mulVec u) +
        (1 + α⁻¹) * dotProduct dc (ATilde⁻¹.mulVec dc) := by
      have hnn : 0 ≤ dotProduct (α • u + dc) (ATilde⁻¹.mulVec (α • u + dc)) :=
        hATilde_spd.inv_spd.nonneg _
      have hsym : dotProduct dc (ATilde⁻¹.mulVec u) = dotProduct u (ATilde⁻¹.mulVec dc) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hATilde_spd.inv_transpose, dotProduct_comm]
      have hexp1 : dotProduct (u - dc) (ATilde⁻¹.mulVec (u - dc)) =
          dotProduct u (ATilde⁻¹.mulVec u) - 2 * dotProduct u (ATilde⁻¹.mulVec dc) +
          dotProduct dc (ATilde⁻¹.mulVec dc) := by
        rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym]; ring
      have hexp2 : dotProduct (α • u + dc) (ATilde⁻¹.mulVec (α • u + dc)) =
          α ^ 2 * dotProduct u (ATilde⁻¹.mulVec u) + 2 * α * dotProduct u (ATilde⁻¹.mulVec dc) +
          dotProduct dc (ATilde⁻¹.mulVec dc) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
          add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hsym]
        simp only [smul_eq_mul]; ring
      have hdiv : 0 ≤ α⁻¹ * dotProduct (α • u + dc) (ATilde⁻¹.mulVec (α • u + dc)) :=
        mul_nonneg (le_of_lt (inv_pos.mpr hα_pos)) hnn
      rw [hexp2] at hdiv
      have halg : α⁻¹ * (α ^ 2 * dotProduct u (ATilde⁻¹.mulVec u) +
          2 * α * dotProduct u (ATilde⁻¹.mulVec dc) + dotProduct dc (ATilde⁻¹.mulVec dc)) =
          α * dotProduct u (ATilde⁻¹.mulVec u) + 2 * dotProduct u (ATilde⁻¹.mulVec dc) +
          α⁻¹ * dotProduct dc (ATilde⁻¹.mulVec dc) := by
        field_simp [ne_of_gt hα_pos]
      rw [halg] at hdiv
      linarith
    have hinf_eq : ellipInflate d = 1 + 2 * α := by
      unfold ellipInflate; dsimp only [α]
      have : (d : ℚ) ≠ 0 := by linarith
      have : (d : ℚ) + 1 ≠ 0 := by linarith
      field_simp; ring
    have hterm1 : (1 + α) * dotProduct u (ATilde⁻¹.mulVec u) ≤ (1 + α) / (1 + 2 * α) := by
      have h1 := hATilde_inv_le_A'' u
      rw [hinf_eq] at h1
      have h2 : dotProduct u (ATilde⁻¹.mulVec u) ≤ 1 / (1 + 2 * α) := by
        have : (1 / (1 + 2 * α)) * dotProduct u (Ainv'.mulVec u) ≤ (1 / (1 + 2 * α)) * 1 :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℚ) ≤ 1 + α)
      rw [mul_one_div] at h3; exact h3
    have hdc_norm : dotProduct dc dc ≤ (d : ℚ) * δ ^ 2 := by
      simp only [dotProduct]
      calc ∑ i : Fin d, dc i * dc i
          ≤ ∑ _i : Fin d, δ ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have hi : |dc i| ≤ δ := roundDyadic_err p (c' i)
            have : dc i * dc i = |dc i| ^ 2 := by rw [sq_abs, sq]
            rw [this]
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
        _ = (d : ℚ) * δ ^ 2 := by simp
    have hterm2 : (1 + α⁻¹) * dotProduct dc (ATilde⁻¹.mulVec dc) ≤ α / (1 + 2 * α) := by
      have h1 : dotProduct dc (ATilde⁻¹.mulVec dc) ≤ (4 * Λ) * ((d : ℚ) * δ ^ 2) :=
        le_trans (hATilde_inv_spec dc) (mul_le_mul_of_nonneg_left hdc_norm (by linarith))
      have hα_inv : 1 + α⁻¹ = 1 + 32 * (d : ℚ) * ((d : ℚ) + 1) := by
        dsimp only [α]; field_simp [(by linarith : (d : ℚ) ≠ 0), (by linarith : (d : ℚ) + 1 ≠ 0)]
      have hα_inv_le : 1 + α⁻¹ ≤ 33 * (d : ℚ) * ((d : ℚ) + 1) := by rw [hα_inv]; nlinarith
      have h12α_le : 1 + 2 * α ≤ 2 := by
        dsimp only [α]
        have : 2 * (1 / (32 * (d : ℚ) * ((d : ℚ) + 1))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]; nlinarith
        linarith
      have hrhs_ge : 1 / (64 * (d : ℚ) * ((d : ℚ) + 1)) ≤ α / (1 + 2 * α) := by
        dsimp only [α]
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
        nlinarith
      have hprod : (1 + α⁻¹) * ((4 * Λ) * ((d : ℚ) * δ ^ 2)) ≤ 1 / (64 * (d : ℚ) * ((d : ℚ) + 1)) := by
        have hstepA : (1 + α⁻¹) * ((4 * Λ) * ((d : ℚ) * δ ^ 2)) ≤
            (33 * (d : ℚ) * ((d : ℚ) + 1)) * (4 * Λ * (d : ℚ) * δ ^ 2) := by
          have hnn : 0 ≤ (4 * Λ) * ((d : ℚ) * δ ^ 2) := by positivity
          have := mul_le_mul_of_nonneg_right hα_inv_le hnn
          linarith
        have hstepB : (33 * (d : ℚ) * ((d : ℚ) + 1)) * (4 * Λ * (d : ℚ) * δ ^ 2) ≤
            1 / (64 * (d : ℚ) * ((d : ℚ) + 1)) := by
          dsimp only [δ]
          rw [one_div_pow, mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ) ^ 2 ≤ ((2 : ℚ) ^ p) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hp 2
          have hbig : 132 * 64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ ≤
              (64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ) ^ 2 := by
            have hd3 : (8 : ℚ) ≤ (d : ℚ) ^ 3 := by nlinarith
            have hd12 : (9 : ℚ) ≤ ((d : ℚ) + 1) ^ 2 := by nlinarith
            have hdprod : (72 : ℚ) ≤ (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 := by nlinarith
            have h64 : (132 : ℚ) ≤ 64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ := by nlinarith
            have hpos : (0 : ℚ) ≤ 64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ := by positivity
            nlinarith
          nlinarith
        linarith
      have hstep0 : (1 + α⁻¹) * dotProduct dc (ATilde⁻¹.mulVec dc) ≤
          (1 + α⁻¹) * ((4 * Λ) * ((d : ℚ) * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hsum1 : (1 + α) / (1 + 2 * α) + α / (1 + 2 * α) = 1 := by
      have : (1 : ℚ) + 2 * α ≠ 0 := by linarith
      field_simp; ring
    linarith
  -- Determinant bound: ATilde ⪯ (1 + 1 / (8 * d * (d + 1))) • A'
  have hdet_bound : (ATilde.det : ℝ) ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
    set β : ℚ := 1 + 1 / (8 * (d : ℚ) * ((d : ℚ) + 1))
    have hβ_pos : 0 < β := by positivity
    have hATilde_le_β : ∀ v : Fin d → ℚ, dotProduct v (ATilde.mulVec v) ≤ dotProduct v ((β • A').mulVec v) := by
      intro v
      have h1 := hATilde_le v
      -- Need 2 * d * δ * (v^T v) ≤ (1 / (16 * d * (d + 1))) * (v^T A' v)
      -- First prove v^T v ≤ (4 * Λ) * (v^T A' v)!
      have hvv_le : dotProduct v v ≤ (4 * Λ) * dotProduct v (A'.mulVec v) := by
        have hI_spd : SymPosDef ((1 / (4 * Λ)) • (1 : Matrix (Fin d) (Fin d) ℚ)) := by
          refine ⟨by simp, fun w hw => ?_⟩
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have hww : 0 < dotProduct w w := by
            have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            have hterm : 0 < w i * w i := mul_self_pos.mpr hi
            have hle := Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
            simpa [dotProduct] using lt_of_lt_of_le hterm hle
          exact mul_pos (by positivity) hww
        have hI_inv : ((1 / (4 * Λ)) • (1 : Matrix (Fin d) (Fin d) ℚ))⁻¹ = (4 * Λ) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
          have hmul : ((1 / (4 * Λ)) • (1 : Matrix (Fin d) (Fin d) ℚ)) * ((4 * Λ) • 1) = 1 := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_div_mul_cancel (by linarith), one_smul, Matrix.mul_one]
          calc ((1 / (4 * Λ)) • (1 : Matrix (Fin d) (Fin d) ℚ))⁻¹
              = _ * (((1 / (4 * Λ)) • 1) * ((4 * Λ) • 1)) := by rw [hmul, Matrix.mul_one]
            _ = (_ * ((1 / (4 * Λ)) • 1)) * ((4 * Λ) • 1) := (Matrix.mul_assoc _ _ _).symm
            _ = 1 * ((4 * Λ) • 1) := by
              rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ne_of_gt hI_spd.det_pos))]
            _ = (4 * Λ) • 1 := Matrix.one_mul _
        have h4L_spd : SymPosDef ((4 * Λ) • (1 : Matrix (Fin d) (Fin d) ℚ)) := by
          refine ⟨by simp, fun w hw => ?_⟩
          simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have hww : 0 < dotProduct w w := by
            have ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            have hterm : 0 < w i * w i := mul_self_pos.mpr hi
            have hle := Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
            simpa [dotProduct] using lt_of_lt_of_le hterm hle
          exact mul_pos (by linarith) hww
        have hanti := spd_inv_loewner_anti hExact.2.2.2.1 h4L_spd (fun w => by
            simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
            exact hAinv'_le w) v
        have hinv_Ainv' : Ainv'⁻¹ = A' := by
          rw [← hA'_inv, Matrix.nonsing_inv_nonsing_inv A' (isUnit_iff_ne_zero.mpr (ne_of_gt hExact.2.2.1.det_pos))]
        have hinv_4L : ((4 * Λ) • (1 : Matrix (Fin d) (Fin d) ℚ))⁻¹ = (1 / (4 * Λ)) • 1 := by
          rw [← hI_inv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hI_spd.det_pos))]
        rw [hinv_Ainv', hinv_4L, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hanti
        have := mul_le_mul_of_nonneg_left hanti (by linarith : (0 : ℚ) ≤ 4 * Λ)
        have hcancel : (4 * Λ) * ((1 / (4 * Λ)) * dotProduct v v) = dotProduct v v := by
          field_simp [(by linarith : (4 * Λ : ℚ) ≠ 0)]
        linarith
      have hcoef : 2 * (d : ℚ) * δ * (4 * Λ) ≤ 1 / (16 * (d : ℚ) * ((d : ℚ) + 1)) := by
        dsimp only [δ]
        rw [mul_one_div, div_mul_eq_mul_div, div_le_div_iff₀ h2p_pos (by positivity)]
        have : 2 * (d : ℚ) * (4 * Λ) * (16 * (d : ℚ) * ((d : ℚ) + 1)) =
            128 * (d : ℚ) ^ 2 * ((d : ℚ) + 1) * Λ := by ring
        rw [this]
        have hd_ge2 : (128 : ℚ) * (d : ℚ) ^ 2 * ((d : ℚ) + 1) * Λ ≤
            64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * Λ := by
          have hpos : (0 : ℚ) ≤ (d : ℚ) ^ 2 * ((d : ℚ) + 1) * Λ := by positivity
          have hfac : (128 : ℚ) ≤ 64 * (d : ℚ) * ((d : ℚ) + 1) := by nlinarith
          nlinarith
        linarith
      have hAv_nn : 0 ≤ dotProduct v (A'.mulVec v) := hExact.2.2.1.nonneg v
      have h2 : 2 * (d : ℚ) * δ * dotProduct v v ≤
          (1 / (16 * (d : ℚ) * ((d : ℚ) + 1))) * dotProduct v (A'.mulVec v) := by
        have ha : 2 * (d : ℚ) * δ * dotProduct v v ≤ 2 * (d : ℚ) * δ * ((4 * Λ) * dotProduct v (A'.mulVec v)) :=
          mul_le_mul_of_nonneg_left hvv_le (by positivity)
        have hb : 2 * (d : ℚ) * δ * ((4 * Λ) * dotProduct v (A'.mulVec v)) =
            (2 * (d : ℚ) * δ * (4 * Λ)) * dotProduct v (A'.mulVec v) := by ring
        have hc := mul_le_mul_of_nonneg_right hcoef hAv_nn
        linarith
      have hβ_eq : β = ellipInflate d + 1 / (16 * (d : ℚ) * ((d : ℚ) + 1)) := by
        dsimp only [β, ellipInflate]; field_simp [(by linarith : (d : ℚ) ≠ 0), (by linarith : (d : ℚ) + 1 ≠ 0)]; ring
      have hA''_v : dotProduct v (A''.mulVec v) = ellipInflate d * dotProduct v (A'.mulVec v) := by
        simp [A'', Matrix.smul_mulVec, dotProduct_smul]
      have hβA'_v : dotProduct v ((β • A').mulVec v) = β * dotProduct v (A'.mulVec v) := by
        simp [Matrix.smul_mulVec, dotProduct_smul]
      rw [hβA'_v, hβ_eq, add_mul, ← hA''_v]
      linarith
    have hβA'_spd : SymPosDef (β • A') := by
      refine ⟨by simp [Matrix.transpose_smul, hA'_sym], fun v hv => ?_⟩
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos hβ_pos (hExact.2.2.1.pos v hv)
    have hdetQ : ATilde.det ≤ β ^ d * A'.det := by
      have h := spd_det_le_of_loewner hATilde_spd hβA'_spd hATilde_le_β
      simpa [Matrix.det_smul, Fintype.card_fin] using h
    have hdetR : (ATilde.det : ℝ) ≤ (β : ℝ) ^ d * (A'.det : ℝ) := by exact_mod_cast hdetQ
    have hβ_exp : (β : ℝ) ^ d ≤ Real.exp (1 / (8 * ((d : ℝ) + 1))) := by
      have h1 : (β : ℝ) ≤ Real.exp (1 / (8 * (d : ℝ) * ((d : ℝ) + 1))) := by
        have hβR : (β : ℝ) = 1 + 1 / (8 * (d : ℝ) * ((d : ℝ) + 1)) := by dsimp only [β]; push_cast; rfl
        rw [hβR]; linarith [Real.add_one_le_exp (1 / (8 * (d : ℝ) * ((d : ℝ) + 1)))]
      calc (β : ℝ) ^ d
          ≤ (Real.exp (1 / (8 * (d : ℝ) * ((d : ℝ) + 1)))) ^ d :=
            pow_le_pow_left₀ (by positivity) h1 d
        _ = Real.exp ((d : ℝ) * (1 / (8 * (d : ℝ) * ((d : ℝ) + 1)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (1 / (8 * ((d : ℝ) + 1))) := by
          congr 1; field_simp [(by linarith : (d : ℝ) ≠ 0), (by linarith : (d : ℝ) + 1 ≠ 0)]
    have hA'_det_R : (A'.det : ℝ) ≤ Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
      have hsh := ellipsoid_det_shrink_factor hd
      have hAdet_pos : (0 : ℝ) < (A.det : ℝ) := by exact_mod_cast hA.det_pos
      have heq : (A'.det : ℝ) =
          (((ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) : ℚ) : ℝ) * (A.det : ℝ) := by
        exact_mod_cast hExact.2.2.2.2.1
      rw [heq]
      exact mul_le_mul_of_nonneg_right hsh (le_of_lt hAdet_pos)
    have hA'_pos : (0 : ℝ) ≤ (A'.det : ℝ) := by exact_mod_cast (le_of_lt hExact.2.2.1.det_pos)
    calc (ATilde.det : ℝ)
        ≤ (β : ℝ) ^ d * (A'.det : ℝ) := hdetR
      _ ≤ Real.exp (1 / (8 * ((d : ℝ) + 1))) * (Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ)) :=
          mul_le_mul hβ_exp hA'_det_R hA'_pos (le_of_lt (Real.exp_pos _))
      _ = (Real.exp (1 / (8 * ((d : ℝ) + 1))) * Real.exp (- 1 / (4 * ((d : ℝ) + 1)))) * (A.det : ℝ) := by ring
      _ = Real.exp (- 1 / (8 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
          rw [← Real.exp_add]; congr 2; field_simp [(by linarith : (d : ℝ) + 1 ≠ 0)]; ring
  exact ⟨hATilde_spd, hc_dyad, hA_dyad, hATilde_inv_spec, hContain, hdet_bound⟩

/-! ## 3. Rounded Ellipsoid Minimizer & Complete Polynomial-Size Zero-Oracle Solver -/

/-- Number of rounded Ellipsoid iterations (2x unrounded to compensate for `exp(-1/(8(d+1)))`). -/
def ellipsoidStepsRounded (N d W_nat Q_denom : ℕ) : ℕ :=
  32 * (d + 1) * d * (Nat.log2 (4 * d * N * (2 * W_nat + 1) * Q_denom + 2) + 2)

/-- Dyadic bit-precision `p` for `ellipsoidStepRounded`, strictly polynomial in `(d, log N, log Q_denom)`. -/
def ellipsoidPrec (N d W_nat Q_denom : ℕ) : ℕ :=
  2 * ellipsoidStepsRounded N d W_nat Q_denom + 6 * Nat.log2 (d + 2) + 12

/-- Multi-dimensional Fixed-Precision Dyadic Rounded Ellipsoid Minimizer. -/
def ellipsoidMinimizeRounded {N d D : ℕ} (st : CompressedState N d D) (steps prec : ℕ) : Fin d → ℚ :=
  let c0 : Fin d → ℚ := fun _ => ((N : ℚ) + 1) / 2
  let R0 : ℚ := (d : ℚ) * (N : ℚ)
  let A0 : Matrix (Fin d) (Fin d) ℚ := (R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)
  let rec loop : ℕ → (Fin d → ℚ) → Matrix (Fin d) (Fin d) ℚ → (Fin d → ℚ) → ℚ → (Fin d → ℚ)
    | 0, _, _, uBest, _ => uBest
    | k + 1, c, A, uBest, vBest =>
      match boxSepOracle N c with
      | some g =>
        let (c', A') := ellipsoidStepRounded prec c A g
        loop k c' A' uBest vBest
      | none =>
        let (val, g) := evalPhiAndSubgrad st c
        let (uBest1, vBest1) := if val < vBest then (c, val) else (uBest, vBest)
        if g = 0 then uBest1
        else
          let (c', A') := ellipsoidStepRounded prec c A g
          loop k c' A' uBest1 vBest1
  loop steps c0 A0 c0 (evalPhiAndSubgrad st c0).1

/-- Complete Polynomial-Bit-Size Balanced-Point Oracle (`ellipsoidBalOracleRounded`). -/
def ellipsoidBalOracleRounded {N d D : ℕ} (st : CompressedState N d D) (W_nat Q_denom : ℕ) : Fin d → ℕ :=
  let u := match d with
    | 0 => Fin.elim0
    | 1 => bisect1D st (ellipsoidSteps N 1 W_nat Q_denom)
    | _ + 2 =>
      let steps := ellipsoidStepsRounded N d W_nat Q_denom
      let prec := ellipsoidPrec N d W_nat Q_denom
      ellipsoidMinimizeRounded st steps prec
  bestRoundedGrid st u

private theorem ellipsoidMinimizeRounded_loop_mono {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (prec : ℕ) :
    ∀ (k : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (uBest : Fin d → ℚ) (vBest : ℚ),
      InBoxQ N d uBest →
      vBest = PhiQ w τ uBest →
      let uRes := ellipsoidMinimizeRounded.loop st prec k c A uBest vBest
      InBoxQ N d uRes ∧ PhiQ w τ uRes ≤ vBest
  | 0, _, _, uBest, vBest, huB, hvB => by
    dsimp only; unfold ellipsoidMinimizeRounded.loop; exact ⟨huB, by rw [hvB]⟩
  | k + 1, c, A, uBest, vBest, huB, hvB => by
    dsimp only; unfold ellipsoidMinimizeRounded.loop
    cases hsep : boxSepOracle N c with
    | some g =>
      exact ellipsoidMinimizeRounded_loop_mono st w τ hrep prec k _ _ uBest vBest huB hvB
    | none =>
      have hcBox : InBoxQ N d c := (boxSepOracle_spec N c).1 hsep
      have heval := evalPhiAndSubgrad_spec st w τ hrep c
      set val := (evalPhiAndSubgrad st c).1
      set g := (evalPhiAndSubgrad st c).2
      have hval_eq : val = PhiQ w τ c := heval.1
      by_cases hlt : val < vBest
      · simp only [val] at hlt ⊢
        simp only [hlt, ↓reduceIte]
        by_cases hg0 : (evalPhiAndSubgrad st c).2 = 0
        · simp only [hg0, ↓reduceIte]; exact ⟨hcBox, by linarith⟩
        · simp only [hg0, ↓reduceIte]
          have hrec := ellipsoidMinimizeRounded_loop_mono st w τ hrep prec k
            (ellipsoidStepRounded prec c A (evalPhiAndSubgrad st c).2).1
            (ellipsoidStepRounded prec c A (evalPhiAndSubgrad st c).2).2
            c (evalPhiAndSubgrad st c).1 hcBox hval_eq
          exact ⟨hrec.1, le_trans hrec.2 (le_of_lt hlt)⟩
      · simp only [val] at hlt ⊢
        simp only [hlt, ↓reduceIte]
        by_cases hg0 : (evalPhiAndSubgrad st c).2 = 0
        · simp only [hg0, ↓reduceIte]; exact ⟨huB, by rw [hvB]⟩
        · simp only [hg0, ↓reduceIte]
          exact ellipsoidMinimizeRounded_loop_mono st w τ hrep prec k
            (ellipsoidStepRounded prec c A (evalPhiAndSubgrad st c).2).1
            (ellipsoidStepRounded prec c A (evalPhiAndSubgrad st c).2).2
            uBest vBest huB hvB

set_option maxHeartbeats 800000 in
/-- **Rounded Ellipsoid Convergence Theorem (`ellipsoidMinimizeRounded_eps`)**:
With `steps = ellipsoidStepsRounded N d W_nat Q_denom` and `prec = ellipsoidPrec N d W_nat Q_denom`,
`ellipsoidMinimizeRounded` returns `uBest ∈ [1, N]^d` with `PhiQ w τ uBest < PhiQ w τ xStar + 1 / Q_denom`. -/
theorem ellipsoidMinimizeRounded_eps {N d D : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (hw : ∀ B, 0 ≤ w B)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hW : ∑ B : Bettor N d D, w B ≤ (W_nat : ℚ))
    (xStar : Fin d → ℚ) (hxStar : InBoxQ N d xStar) :
    let steps := ellipsoidStepsRounded N d W_nat Q_denom
    let prec := ellipsoidPrec N d W_nat Q_denom
    let uRes := ellipsoidMinimizeRounded st steps prec
    InBoxQ N d uRes ∧ PhiQ w τ uRes < PhiQ w τ xStar + 1 / (Q_denom : ℚ) := by
  dsimp only
  set steps := ellipsoidStepsRounded N d W_nat Q_denom
  set prec := ellipsoidPrec N d W_nat Q_denom
  set c0 : Fin d → ℚ := fun _ => ((N : ℚ) + 1) / 2
  set R0 : ℚ := (d : ℚ) * (N : ℚ)
  set A0 : Matrix (Fin d) (Fin d) ℚ := (R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)
  have hNR : (1 : ℚ) ≤ (N : ℚ) := Nat.one_le_cast.mpr hN
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
  have hR0_ge2 : (2 : ℚ) ≤ R0 := by dsimp only [R0]; nlinarith
  have hR0_pos : (0 : ℚ) < R0 := by linarith
  have hc0_box : InBoxQ N d c0 := fun _ => ⟨by dsimp only [c0]; linarith, by dsimp only [c0]; linarith⟩
  have hQ_pos : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQpos
  set eps : ℚ := 1 / (Q_denom : ℚ)
  set ρ : ℚ := 1 / (4 * (d : ℚ) * (N : ℚ) * (2 * (W_nat : ℚ) + 1) * (Q_denom : ℚ))
  have hρ_pos : 0 < ρ := by positivity
  -- Trivial N = 1 case: [1, 1]^d is a singleton, so c0 = xStar is already optimal!
  by_cases hN1 : N = 1
  · have hc0_eq : c0 = xStar := by
      ext i
      have hxi := hxStar i
      subst hN1
      dsimp only [c0]
      norm_num at hxi ⊢
      linarith
    change InBoxQ N d (ellipsoidMinimizeRounded.loop st prec steps c0 A0 c0 (evalPhiAndSubgrad st c0).1) ∧
      PhiQ w τ (ellipsoidMinimizeRounded.loop st prec steps c0 A0 c0 (evalPhiAndSubgrad st c0).1) <
      PhiQ w τ xStar + eps
    have hmono := ellipsoidMinimizeRounded_loop_mono st w τ hrep prec steps c0 A0 c0
      (evalPhiAndSubgrad st c0).1 hc0_box (evalPhiAndSubgrad_spec st w τ hrep c0).1
    refine ⟨hmono.1, ?_⟩
    have hval0 : (evalPhiAndSubgrad st c0).1 = PhiQ w τ c0 := (evalPhiAndSubgrad_spec st w τ hrep c0).1
    have hle0 : PhiQ w τ (ellipsoidMinimizeRounded.loop st prec steps c0 A0 c0 (evalPhiAndSubgrad st c0).1) ≤ PhiQ w τ c0 := by
      linarith [hmono.2]
    have hPhi_eq : PhiQ w τ c0 = PhiQ w τ xStar := congrArg (PhiQ w τ) hc0_eq
    have heps_pos : 0 < eps := by positivity
    linarith
  have hN2 : (2 : ℚ) ≤ (N : ℚ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hρ_le_quarter : ρ ≤ 1 / 4 := by
    have hW_nn : (0 : ℚ) ≤ (W_nat : ℚ) := Nat.cast_nonneg _
    have hQ1 : (1 : ℚ) ≤ (Q_denom : ℚ) := Nat.one_le_cast.mpr hQpos
    have hdN : (16 : ℚ) ≤ 4 * (d : ℚ) * (N : ℚ) := by nlinarith
    have hWQ : (1 : ℚ) ≤ (2 * (W_nat : ℚ) + 1) * (Q_denom : ℚ) := by nlinarith
    dsimp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  -- Construct feasible ball around xBall inside [1, N]^d of radius ρ
  set xBall : Fin d → ℚ := fun i =>
    if xStar i ≤ ((N : ℚ) + 1) / 2 then xStar i + ρ else xStar i - ρ
  have hxBall_dist : ∀ i, |xBall i - xStar i| = ρ := fun i => by
    dsimp only [xBall]; split_ifs <;> simp [abs_of_pos hρ_pos]
  have hball_inBox : ∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) → InBoxQ N d y := by
    intro y hy i
    have hxi := hxStar i
    have hyi := abs_le.mp (hy i)
    dsimp only [xBall] at hyi
    split_ifs at hyi with hle
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hball_eps : ∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) →
      PhiQ w τ y < PhiQ w τ xStar + eps := by
    intro y hy
    have hdiff : ∀ i, |y i - xStar i| ≤ 2 * ρ := fun i => by
      have h1 := hy i
      have h2 := hxBall_dist i
      have htri : |y i - xStar i| ≤ |y i - xBall i| + |xBall i - xStar i| := by
        have : y i - xStar i = (y i - xBall i) + (xBall i - xStar i) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    have hlip := PhiQ_lipschitz w τ hw (W_nat : ℚ) hW y xStar (2 * ρ) (by positivity) hdiff
    have hbound : (W_nat : ℚ) * (2 * ρ) < eps := by
      dsimp only [ρ, eps]
      have hden_pos : (0 : ℚ) < 4 * (d : ℚ) * (N : ℚ) * (2 * (W_nat : ℚ) + 1) * (Q_denom : ℚ) := by positivity
      have hlhs : (W_nat : ℚ) * (2 * (1 / (4 * (d : ℚ) * (N : ℚ) * (2 * (W_nat : ℚ) + 1) * (Q_denom : ℚ)))) =
          (2 * (W_nat : ℚ)) / (4 * (d : ℚ) * (N : ℚ) * (2 * (W_nat : ℚ) + 1) * (Q_denom : ℚ)) := by ring
      rw [hlhs, div_lt_div_iff₀ hden_pos hQ_pos]
      have hW_nn : (0 : ℚ) ≤ (W_nat : ℚ) := Nat.cast_nonneg _
      nlinarith
    linarith
  -- Every point in the ρ-ball lies in initial ellipsoid E(c0, A0)
  have hball_in_E0 : ∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) →
      dotProduct (y - c0) (A0⁻¹.mulVec (y - c0)) ≤ 1 := by
    intro y hy
    have hyBox := hball_inBox y hy
    have hA0_spd : SymPosDef A0 := by
      refine ⟨by simp [A0], fun v hv => ?_⟩
      simp only [A0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have hvv : 0 < dotProduct v v := by
        have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
        have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        simpa [dotProduct] using lt_of_lt_of_le (mul_self_pos.mpr hi) this
      exact mul_pos (by positivity) hvv
    have hA0_inv : A0⁻¹ = (1 / R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
      have hmul : A0 * ((1 / R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)) = 1 := by
        simp only [A0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
        rw [one_div_mul_cancel (by positivity), one_smul]
      calc A0⁻¹ = A0⁻¹ * (A0 * ((1 / R0 ^ 2) • 1)) := by rw [hmul, Matrix.mul_one]
        _ = (A0⁻¹ * A0) * ((1 / R0 ^ 2) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((1 / R0 ^ 2) • 1) := by
          rw [Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr (ne_of_gt hA0_spd.det_pos))]
        _ = (1 / R0 ^ 2) • 1 := Matrix.one_mul _
    rw [hA0_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hsq_le : dotProduct (y - c0) (y - c0) ≤ (d : ℚ) * (N : ℚ) ^ 2 := by
      simp only [dotProduct, Pi.sub_apply]
      calc ∑ i : Fin d, (y i - c0 i) * (y i - c0 i)
          ≤ ∑ _i : Fin d, (N : ℚ) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have hi := hyBox i
            dsimp only [c0]
            have habs : |y i - ((N : ℚ) + 1) / 2| ≤ (N : ℚ) := by
              rw [abs_le]; exact ⟨by linarith, by linarith⟩
            have : (y i - ((N : ℚ) + 1) / 2) * (y i - ((N : ℚ) + 1) / 2) = |y i - ((N : ℚ) + 1) / 2| ^ 2 := by
              rw [sq_abs, sq]
            rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (d : ℚ) * (N : ℚ) ^ 2 := by simp
    have hR0_sq : (d : ℚ) * (N : ℚ) ^ 2 ≤ R0 ^ 2 := by dsimp only [R0]; nlinarith
    rw [one_div_mul_eq_div, div_le_one (by positivity)]
    linarith
  -- Precision bound helper: 64 * d^3 * (d + 1)^2 * 4^t ≤ 2^prec for all t ≤ steps
  have hp_ok : ∀ t : ℕ, t ≤ steps →
      64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 * (4 : ℚ) ^ t ≤ (2 : ℚ) ^ prec := by
    intro t ht
    have h4t : (4 : ℚ) ^ t ≤ (2 : ℚ) ^ (2 * steps) := by
      have : (4 : ℚ) ^ t = (2 : ℚ) ^ (2 * t) := by rw [pow_mul]; norm_num
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hd2 : (d : ℚ) + 2 ≤ (2 : ℚ) ^ (Nat.log2 (d + 2) + 1) := by
      exact_mod_cast (le_of_lt (Nat.lt_log2_self (n := d + 2)))
    have h64 : 64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 ≤ (2 : ℚ) ^ (6 * Nat.log2 (d + 2) + 12) := by
      have h5 : (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2 ≤ ((d : ℚ) + 2) ^ 5 := by
        have ha : (d : ℚ) ^ 3 ≤ ((d : ℚ) + 2) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        have hb : ((d : ℚ) + 1) ^ 2 ≤ ((d : ℚ) + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2
            ≤ ((d : ℚ) + 2) ^ 3 * ((d : ℚ) + 2) ^ 2 := mul_le_mul ha hb (by positivity) (by positivity)
          _ = ((d : ℚ) + 2) ^ 5 := by ring
      have hpow5 : ((d : ℚ) + 2) ^ 5 ≤ (2 : ℚ) ^ (5 * (Nat.log2 (d + 2) + 1)) := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) hd2 5
      have h2exp : (64 : ℚ) * (2 : ℚ) ^ (5 * (Nat.log2 (d + 2) + 1)) ≤
          (2 : ℚ) ^ (6 * Nat.log2 (d + 2) + 12) := by
        have h64_eq : (64 : ℚ) = (2 : ℚ) ^ 6 := by norm_num
        rw [h64_eq, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hmul : (64 * (d : ℚ) ^ 3 * ((d : ℚ) + 1) ^ 2) * (4 : ℚ) ^ t ≤
        (2 : ℚ) ^ (6 * Nat.log2 (d + 2) + 12) * (2 : ℚ) ^ (2 * steps) :=
      mul_le_mul h64 h4t (by positivity) (by positivity)
    rw [← pow_add] at hmul
    have hexp : 6 * Nat.log2 (d + 2) + 12 + 2 * steps = prec := by dsimp only [prec, ellipsoidPrec]; omega
    rw [hexp] at hmul
    exact hmul
  -- Inductive loop invariant
  have hloop : ∀ (k t : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ)
      (uBest : Fin d → ℚ) (vBest : ℚ),
      k + t = steps →
      SymPosDef A →
      (∀ v, dotProduct v (A⁻¹.mulVec v) ≤ (4 : ℚ) ^ t * dotProduct v v) →
      InBoxQ N d uBest →
      vBest = PhiQ w τ uBest →
      ((A.det : ℝ) ≤ (Real.exp (- 1 / (8 * ((d : ℝ) + 1)))) ^ t * (A0.det : ℝ)) →
      (∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) → dotProduct (y - c) (A⁻¹.mulVec (y - c)) ≤ 1) →
      let uRes := ellipsoidMinimizeRounded.loop st prec k c A uBest vBest
      InBoxQ N d uRes ∧ PhiQ w τ uRes < PhiQ w τ xStar + eps := by
    intro k
    induction k with
    | zero =>
      intro t c A uBest vBest hkt hA _ huB hvB hdet hball
      have ht_eq : t = steps := by omega
      subst ht_eq
      refine ⟨huB, ?_⟩
      -- Contradiction from volume bound if vBest ≥ PhiQ xStar + eps? Wait: we don't even need vBest!
      -- The ρ-ball CANNOT fit in E(c, A) after `steps` iterations!
      exfalso
      -- Any y in ρ-ball satisfies (y - c)^T A⁻¹ (y - c) ≤ 1; in particular for e_i:
      -- xBall + ρ e_i and xBall - ρ e_i both lie in E(c, A), so ρ^2 * (A⁻¹ i i) ≤ 1!
      -- Hence 1 / (A⁻¹ i i) ≥ ρ^2, and by Hadamard on A⁻¹: A⁻¹.det ≤ ∏ (A⁻¹ i i) ≤ (1 / ρ^2)^d!
      -- Wait: A.det = 1 / A⁻¹.det ≥ ρ^(2*d)!
      have hAinv_diag : ∀ i : Fin d, A⁻¹ i i ≤ 1 / ρ ^ 2 := by
        intro i
        let y1 : Fin d → ℚ := fun j => if j = i then xBall j + ρ else xBall j
        let y2 : Fin d → ℚ := fun j => if j = i then xBall j - ρ else xBall j
        have hy1 : ∀ j, |y1 j - xBall j| ≤ ρ := fun j => by
          dsimp only [y1]; split_ifs <;> simp [abs_of_pos hρ_pos, le_of_lt hρ_pos]
        have hy2 : ∀ j, |y2 j - xBall j| ≤ ρ := fun j => by
          dsimp only [y2]; split_ifs <;> simp [abs_of_pos hρ_pos, le_of_lt hρ_pos]
        have h1 := hball y1 hy1
        have h2 := hball y2 hy2
        -- Parallelogram law: 2*(u^T M u + v^T M v) = (u+v)^T M (u+v) + (u-v)^T M (u-v) ≥ (u-v)^T M (u-v)
        set u := y1 - c
        set v := y2 - c
        have hsym : dotProduct v (A⁻¹.mulVec u) = dotProduct u (A⁻¹.mulVec v) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.inv_transpose, dotProduct_comm]
        have hpar : dotProduct (u - v) (A⁻¹.mulVec (u - v)) + dotProduct (u + v) (A⁻¹.mulVec (u + v)) =
            2 * dotProduct u (A⁻¹.mulVec u) + 2 * dotProduct v (A⁻¹.mulVec v) := by
          rw [Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct, add_dotProduct,
            dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_add, hsym]; ring
        have hnn : 0 ≤ dotProduct (u + v) (A⁻¹.mulVec (u + v)) := hA.inv_spd.nonneg _
        have hdiff_eq : u - v = (2 * ρ) • Pi.single i 1 := by
          ext j; simp only [u, v, Pi.sub_apply, y1, y2, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
          split_ifs <;> ring
        have hdiff_quad : dotProduct (u - v) (A⁻¹.mulVec (u - v)) = 4 * ρ ^ 2 * A⁻¹ i i := by
          rw [hdiff_eq, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          have : dotProduct (Pi.single i (1 : ℚ)) (A⁻¹.mulVec (Pi.single i 1)) = A⁻¹ i i := by
            simp [Matrix.mulVec_single, dotProduct_single]
          rw [this]; ring
        have h4 : 4 * ρ ^ 2 * A⁻¹ i i ≤ 4 := by linarith
        rw [le_div_iff₀ (by positivity)]; linarith
      have hAinv_det_le : A⁻¹.det ≤ (1 / ρ ^ 2) ^ d := by
        have hhad := (spd_det_le_prod_diag A⁻¹ hA.inv_spd).2
        have hprod : ∏ i : Fin d, A⁻¹ i i ≤ (1 / ρ ^ 2) ^ d := by
          have hgen : ∀ s : Finset (Fin d), ∏ i ∈ s, A⁻¹ i i ≤ ∏ _i ∈ s, (1 / ρ ^ 2) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul (hAinv_diag a) ihs
                (Finset.prod_nonneg (fun i _ => le_of_lt (hA.inv_spd.diag_pos i))) (by positivity)
          simpa using hgen Finset.univ
        exact le_trans hhad hprod
      have hAdet_ge : ρ ^ (2 * d) ≤ A.det := by
        have hmul : A.det * A⁻¹.det = 1 := by
          rw [← Matrix.det_mul, hA.mul_inv_eq_one, Matrix.det_one]
        have h1 : A⁻¹.det * ρ ^ (2 * d) ≤ 1 := by
          have hpow1 : (1 / ρ ^ 2) ^ d * ρ ^ (2 * d) = 1 := by
            rw [one_div_pow, ← pow_mul, one_div_mul_cancel (by positivity)]
          have hle1 := mul_le_mul_of_nonneg_right hAinv_det_le (by positivity : (0 : ℚ) ≤ ρ ^ (2 * d))
          linarith
        have hAinv_pos : 0 < A⁻¹.det := hA.inv_spd.det_pos
        nlinarith
      -- Compare ρ^(2*d) ≤ A.det ≤ exp(-steps / (8*(d+1))) * R0^(2*d)
      have hA0_det : A0.det = R0 ^ (2 * d) := by
        simp only [A0, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul]
      have hAdet_R : ((ρ : ℝ) ^ (2 * d)) ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ steps * (R0 : ℝ) ^ (2 * d) := by
        have h1 : ((ρ : ℝ) ^ (2 * d)) ≤ (A.det : ℝ) := by exact_mod_cast hAdet_ge
        have h2 : (A0.det : ℝ) = (R0 : ℝ) ^ (2 * d) := by exact_mod_cast hA0_det
        rw [h2] at hdet; linarith
      set M_nat : ℕ := 4 * d * N * (2 * W_nat + 1) * Q_denom + 2
      have hsteps_exp : Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ steps =
          Real.exp (- (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [steps, ellipsoidStepsRounded, M_nat]
        push_cast
        have hden : (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hden]; ring
      rw [hsteps_exp] at hAdet_R
      have hratio : (R0 : ℝ) / (ρ : ℝ) ≤ (M_nat : ℝ) ^ 2 := by
        have hρ_eq : (ρ : ℝ) = 1 / (4 * (d : ℝ) * (N : ℝ) * (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ)) := by
          dsimp only [ρ]; push_cast; rfl
        have hR0_eq : (R0 : ℝ) = (d : ℝ) * (N : ℝ) := by dsimp only [R0]; push_cast; rfl
        rw [hR0_eq, hρ_eq, div_div_eq_mul_div, div_one]
        have hM_ge : 4 * (d : ℝ) * (N : ℝ) * (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ) ≤ (M_nat : ℝ) := by
          dsimp only [M_nat]; push_cast; linarith
        have hdN_le : (d : ℝ) * (N : ℝ) ≤ (M_nat : ℝ) := by
          have h1 : (1 : ℝ) ≤ (Q_denom : ℝ) := Nat.one_le_cast.mpr hQpos
          have h2 : (1 : ℝ) ≤ 2 * (W_nat : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) W_nat]
          have h3 : (1 : ℝ) ≤ (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ) := by nlinarith
          have hdN_nn : (0 : ℝ) ≤ (d : ℝ) * (N : ℝ) := by positivity
          have h4 : (d : ℝ) * (N : ℝ) ≤ 4 * (d : ℝ) * (N : ℝ) * (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ) := by
            have h4a : (d : ℝ) * (N : ℝ) ≤ 4 * (d : ℝ) * (N : ℝ) * ((2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ)) := by nlinarith
            linarith
          linarith
        have hmul := mul_le_mul hdN_le hM_ge (by positivity) (by positivity)
        linarith [sq (M_nat : ℝ)]
      have hM_lt : (M_nat : ℝ) < (2 : ℝ) ^ (Nat.log2 M_nat + 1) := by
        exact_mod_cast Nat.lt_log2_self (n := M_nat)
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
      have hratio_lt : (R0 : ℝ) / (ρ : ℝ) < Real.exp (2 * ((Nat.log2 M_nat : ℝ) + 2)) := by
        have h1 : (M_nat : ℝ) ^ 2 < ((2 : ℝ) ^ (Nat.log2 M_nat + 1)) ^ 2 :=
          pow_lt_pow_left₀ hM_lt (by positivity) (by norm_num)
        have h2 : ((2 : ℝ) ^ (Nat.log2 M_nat + 1)) ^ 2 < (Real.exp 1 ^ (Nat.log2 M_nat + 1)) ^ 2 :=
          pow_lt_pow_left₀ (pow_lt_pow_left₀ h2_lt_e (by norm_num) (by omega)) (by positivity) (by norm_num)
        have h3 : (Real.exp 1 ^ (Nat.log2 M_nat + 1)) ^ 2 = Real.exp (2 * ((Nat.log2 M_nat : ℝ) + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        have h4 : Real.exp (2 * ((Nat.log2 M_nat : ℝ) + 1)) ≤ Real.exp (2 * ((Nat.log2 M_nat : ℝ) + 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hpow_lt : ((R0 : ℝ) / (ρ : ℝ)) ^ (2 * d) < Real.exp (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2)) := by
        calc ((R0 : ℝ) / (ρ : ℝ)) ^ (2 * d)
            < (Real.exp (2 * ((Nat.log2 M_nat : ℝ) + 2))) ^ (2 * d) :=
              pow_lt_pow_left₀ hratio_lt (by positivity) (by omega)
          _ = Real.exp ((2 * d : ℕ) * (2 * ((Nat.log2 M_nat : ℝ) + 2))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2)) := by push_cast; ring
      have hρ_posR : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ_pos
      have hR0_lt : (R0 : ℝ) ^ (2 * d) < Real.exp (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2)) * (ρ : ℝ) ^ (2 * d) := by
        rw [div_pow, div_lt_iff₀ (pow_pos hρ_posR _)] at hpow_lt
        exact hpow_lt
      have hmul_exp : Real.exp (- (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2))) * (R0 : ℝ) ^ (2 * d) <
          (ρ : ℝ) ^ (2 * d) := by
        have h := mul_lt_mul_of_pos_left hR0_lt (Real.exp_pos (- (4 * (d : ℝ) * ((Nat.log2 M_nat : ℝ) + 2))))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h
        exact h
      linarith
    | succ k ih =>
      intro t c A uBest vBest hkt hA hΛ huB hvB hdet hball
      unfold ellipsoidMinimizeRounded.loop
      have ht_le : t ≤ steps := by omega
      have hΛ1 : (1 : ℚ) ≤ (4 : ℚ) ^ t := one_le_pow₀ (by norm_num)
      cases hsep : boxSepOracle N c with
      | some g =>
        obtain ⟨hg, hsep_le⟩ := (boxSepOracle_spec N c).2 g hsep
        have hstep := ellipsoidStepRounded_spec hd prec c A hA ((4 : ℚ) ^ t) hΛ1 hΛ g hg (hp_ok t ht_le)
        refine ih (t + 1) _ _ uBest vBest (by omega) hstep.1 ?_ huB hvB ?_ ?_
        · intro v
          have hv := hstep.2.2.2.1 v
          rw [pow_succ, mul_comm ((4 : ℚ) ^ t) 4]
          exact hv
        · calc ((ellipsoidStepRounded prec c A g).2.det : ℝ)
              ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) * (A.det : ℝ) := hstep.2.2.2.2.2
            _ ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) *
                (Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ t * (A0.det : ℝ)) :=
                mul_le_mul_of_nonneg_left hdet (le_of_lt (Real.exp_pos _))
            _ = Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ (t + 1) * (A0.det : ℝ) := by
                rw [pow_succ]; ring
        · intro y hy
          exact hstep.2.2.2.2.1 y (hball y hy) (hsep_le y (hball_inBox y hy))
      | none =>
        have hcBox : InBoxQ N d c := (boxSepOracle_spec N c).1 hsep
        have heval := evalPhiAndSubgrad_spec st w τ hrep c
        set val := (evalPhiAndSubgrad st c).1
        set g := (evalPhiAndSubgrad st c).2
        have hval_eq : val = PhiQ w τ c := heval.1
        dsimp only
        by_cases hval_good : val < PhiQ w τ xStar + eps
        · -- Already found a point better than PhiQ xStar + eps!
          by_cases hlt : val < vBest
          · simp only [show (evalPhiAndSubgrad st c).1 < vBest from hlt, ↓reduceIte]
            by_cases hg0 : g = 0
            · simp only [show (evalPhiAndSubgrad st c).2 = 0 from hg0, ↓reduceIte]
              exact ⟨hcBox, by linarith⟩
            · simp only [show (evalPhiAndSubgrad st c).2 ≠ 0 from hg0, ↓reduceIte]
              have hmono := ellipsoidMinimizeRounded_loop_mono st w τ hrep prec k
                (ellipsoidStepRounded prec c A g).1 (ellipsoidStepRounded prec c A g).2
                c val hcBox hval_eq
              exact ⟨hmono.1, lt_of_le_of_lt hmono.2 hval_good⟩
          · simp only [show ¬ (evalPhiAndSubgrad st c).1 < vBest from hlt, ↓reduceIte]
            by_cases hg0 : g = 0
            · simp only [show (evalPhiAndSubgrad st c).2 = 0 from hg0, ↓reduceIte]
              exact ⟨huB, by linarith⟩
            · simp only [show (evalPhiAndSubgrad st c).2 ≠ 0 from hg0, ↓reduceIte]
              have hmono := ellipsoidMinimizeRounded_loop_mono st w τ hrep prec k
                (ellipsoidStepRounded prec c A g).1 (ellipsoidStepRounded prec c A g).2
                uBest vBest huB hvB
              exact ⟨hmono.1, lt_of_le_of_lt hmono.2 (by linarith)⟩
        · -- val ≥ PhiQ xStar + eps, so every y in ρ-ball has PhiQ y < val, hence g^T (y - c) < 0!
          have hg_cut : ∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) → dotProduct g (y - c) < 0 := by
            intro y hy
            have hy_lt := hball_eps y hy
            have hsub : val + dotProduct g (y - c) ≤ PhiQ w τ y := by
              simpa [val, g, dotProduct, Pi.sub_apply] using heval.2 y
            linarith
          have hg_ne : g ≠ 0 := by
            intro hg0
            have h0 := hg_cut xBall (fun _ => by simp [le_of_lt hρ_pos])
            rw [hg0, zero_dotProduct] at h0
            linarith
          have hstep := ellipsoidStepRounded_spec hd prec c A hA ((4 : ℚ) ^ t) hΛ1 hΛ g hg_ne (hp_ok t ht_le)
          set res := ellipsoidStepRounded prec c A g
          have hdet' : (res.2.det : ℝ) ≤
              Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ (t + 1) * (A0.det : ℝ) := by
            calc (res.2.det : ℝ)
                ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) * (A.det : ℝ) := hstep.2.2.2.2.2
              _ ≤ Real.exp (- 1 / (8 * ((d : ℝ) + 1))) *
                  (Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ t * (A0.det : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdet (le_of_lt (Real.exp_pos _))
              _ = Real.exp (- 1 / (8 * ((d : ℝ) + 1))) ^ (t + 1) * (A0.det : ℝ) := by
                  rw [pow_succ]; ring
          have hball' : ∀ y : Fin d → ℚ, (∀ i, |y i - xBall i| ≤ ρ) →
              dotProduct (y - res.1) (res.2⁻¹.mulVec (y - res.1)) ≤ 1 :=
            fun y hy => hstep.2.2.2.2.1 y (hball y hy) (le_of_lt (hg_cut y hy))
          have hΛ' : ∀ v, dotProduct v (res.2⁻¹.mulVec v) ≤ (4 : ℚ) ^ (t + 1) * dotProduct v v := by
            intro v
            have hv := hstep.2.2.2.1 v
            rw [pow_succ, mul_comm ((4 : ℚ) ^ t) 4]
            exact hv
          by_cases hlt : val < vBest
          · simp only [show (evalPhiAndSubgrad st c).1 < vBest from hlt,
              show (evalPhiAndSubgrad st c).2 ≠ 0 from hg_ne, ↓reduceIte]
            exact ih (t + 1) res.1 res.2 c val (by omega) hstep.1 hΛ' hcBox hval_eq hdet' hball'
          · simp only [show ¬ (evalPhiAndSubgrad st c).1 < vBest from hlt,
              show (evalPhiAndSubgrad st c).2 ≠ 0 from hg_ne, ↓reduceIte]
            exact ih (t + 1) res.1 res.2 uBest vBest (by omega) hstep.1 hΛ' huB hvB hdet' hball'
  -- Apply hloop at k = steps, t = 0
  have hA0_spd : SymPosDef A0 := by
    refine ⟨by simp [A0], fun v hv => ?_⟩
    simp only [A0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hvv : 0 < dotProduct v v := by
      have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
      have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simpa [dotProduct] using lt_of_lt_of_le (mul_self_pos.mpr hi) this
    exact mul_pos (by positivity) hvv
  have hA0_inv_spec : ∀ v : Fin d → ℚ, dotProduct v (A0⁻¹.mulVec v) ≤ (4 : ℚ) ^ 0 * dotProduct v v := by
    intro v
    have hA0_inv : A0⁻¹ = (1 / R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
      have hmul : A0 * ((1 / R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)) = 1 := by
        simp only [A0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]
        rw [one_div_mul_cancel (by positivity), one_smul]
      calc A0⁻¹ = A0⁻¹ * (A0 * ((1 / R0 ^ 2) • 1)) := by rw [hmul, Matrix.mul_one]
        _ = (A0⁻¹ * A0) * ((1 / R0 ^ 2) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * ((1 / R0 ^ 2) • 1) := by
          rw [Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr (ne_of_gt hA0_spd.det_pos))]
        _ = (1 / R0 ^ 2) • 1 := Matrix.one_mul _
    rw [hA0_inv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, pow_zero, one_mul]
    have h1 : 1 / R0 ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hvv : 0 ≤ dotProduct v v := by simp only [dotProduct]; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    nlinarith
  exact hloop steps 0 c0 A0 c0 (evalPhiAndSubgrad st c0).1 (by omega) hA0_spd hA0_inv_spec
    hc0_box (evalPhiAndSubgrad_spec st w τ hrep c0).1 (by simp) hball_in_E0


/-- Representation invariance of `ellipsoidBalOracleRounded`: any two `CompressedState`s
representing the same `(w, τ)` yield the exact same balanced grid point! -/
theorem ellipsoidBalOracleRounded_eq_of_represents {N d D : ℕ}
    (st1 st2 : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (h1 : st1.Represents w τ) (h2 : st2.Represents w τ) (W_nat Q_denom : ℕ) :
    ellipsoidBalOracleRounded st1 W_nat Q_denom = ellipsoidBalOracleRounded st2 W_nat Q_denom := by
  have hev : ∀ u : Fin d → ℚ, evalPhiAndSubgrad st1 u = evalPhiAndSubgrad st2 u := fun u => by
    rw [evalPhiAndSubgrad_eq_canonical st1 w τ h1 u, evalPhiAndSubgrad_eq_canonical st2 w τ h2 u]
  have hmin : ∀ (prec steps : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ)
      (uBest : Fin d → ℚ) (vBest : ℚ),
      ellipsoidMinimizeRounded.loop st1 prec steps c A uBest vBest =
      ellipsoidMinimizeRounded.loop st2 prec steps c A uBest vBest := by
    intro prec steps
    induction steps with
    | zero => intros; rfl
    | succ k ih =>
      intro c A uBest vBest
      unfold ellipsoidMinimizeRounded.loop
      cases boxSepOracle N c with
      | some g => exact ih _ _ _ _
      | none =>
        simp only [hev]
        split_ifs <;> first | rfl | exact ih _ _ _ _
  have hbest : ∀ u : Fin d → ℚ, bestRoundedGrid st1 u = bestRoundedGrid st2 u := by
    intro u
    unfold bestRoundedGrid
    simp only [hev]
  unfold ellipsoidBalOracleRounded
  rcases d with _ | _ | k
  · exact hbest _
  · dsimp only
    have hbis : ∀ (steps : ℕ) (lo hi : ℚ),
        bisect1D.loop st1 steps lo hi = bisect1D.loop st2 steps lo hi := by
      intro steps
      induction steps with
      | zero => intros; rfl
      | succ k ih =>
        intro lo hi
        unfold bisect1D.loop
        simp only [hev]
        split_ifs <;> first | rfl | exact ih _ _
    have hb : bisect1D st1 (ellipsoidSteps N 1 W_nat Q_denom) =
        bisect1D st2 (ellipsoidSteps N 1 W_nat Q_denom) := by
      unfold bisect1D; funext _; exact hbis _ _ _
    rw [hb]; exact hbest _
  · dsimp only
    have hm : ellipsoidMinimizeRounded st1 (ellipsoidStepsRounded N (k + 2) W_nat Q_denom)
          (ellipsoidPrec N (k + 2) W_nat Q_denom) =
        ellipsoidMinimizeRounded st2 (ellipsoidStepsRounded N (k + 2) W_nat Q_denom)
          (ellipsoidPrec N (k + 2) W_nat Q_denom) := by
      unfold ellipsoidMinimizeRounded; simp only [hev]; exact hmin _ _ _ _ _ _
    rw [hm]; exact hbest _

/-- **Exact Specification of `ellipsoidBalOracleRounded`**:
Returns a grid point `x ∈ G_{N, d}` that is **EXACTLY BALANCED** (`IsBalanced w τ x`). -/
theorem ellipsoidBalOracleRounded_spec {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (hw : ∀ B, 0 ≤ w B) (hτ : ∀ B, 1 ≤ τ B) (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hW : ∑ B : Bettor N d D, w B ≤ (W_nat : ℚ))
    (hdenom : ∀ B : Bettor N d D, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :
    InGrid N d (ellipsoidBalOracleRounded st W_nat Q_denom) ∧
    IsBalanced w τ (ellipsoidBalOracleRounded st W_nat Q_denom) := by
  let gridFinset : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 N)
  have hgrid_ne : gridFinset.Nonempty :=
    ⟨fun _ => 1, Fintype.mem_piFinset.mpr (fun _ => Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩)⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    Finset.exists_min_image gridFinset (fun y => PhiQ w τ (gridToQ y)) hgrid_ne
  have hxStar_grid : InGrid N d xStar := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxStar_mem i)
  have hmin : ∀ y : Fin d → ℕ, InGrid N d y → PhiQ w τ (gridToQ xStar) ≤ PhiQ w τ (gridToQ y) :=
    fun y hy => hxStar_min y (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hy i)))
  rcases d with _ | _ | k
  · omega
  · have ⟨hu_in, hu_eps⟩ := bisect1D_eps hN st w τ hrep hw W_nat Q_denom hQpos hW xStar hxStar_grid hmin
    unfold ellipsoidBalOracleRounded; dsimp only
    have hx_grid := bestRoundedGrid_inGrid hN st _ hu_in
    have hx_le := bestRoundedGrid_le_PhiQ hN st w τ hrep hw _ hu_in
    refine ⟨hx_grid, exact_grid_minimizer_of_eps hN w τ hw hτ Q_denom hQpos hdenom _ hx_grid ?_⟩
    intro y hy; have := hmin y hy; linarith
  · have hxStar_box : InBoxQ N (k + 2) (gridToQ xStar) := fun i => by
      have hi := hxStar_grid i
      unfold gridToQ
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    have ⟨hu_in, hu_eps⟩ := ellipsoidMinimizeRounded_eps (by omega) hN st w τ hrep hw
      W_nat Q_denom hQpos hW (gridToQ xStar) hxStar_box
    unfold ellipsoidBalOracleRounded; dsimp only
    have hx_grid := bestRoundedGrid_inGrid hN st _ hu_in
    have hx_le := bestRoundedGrid_le_PhiQ hN st w τ hrep hw _ hu_in
    refine ⟨hx_grid, exact_grid_minimizer_of_eps hN w τ hw hτ Q_denom hQpos hdenom _ hx_grid ?_⟩
    intro y hy; have := hmin y hy; linarith

/-- Closed-form exact cardinality of `Bettor N d D`, avoiding `Fintype.card` enumeration. -/
def bettorCardExact (N d D : ℕ) : ℕ :=
  (2 * d * (N / 2)) ^ 4 * (1 + D * (2 * d * (N / 2)))

theorem bettorCardExact_eq (N d D : ℕ) :
    Fintype.card (Bettor N d D) = bettorCardExact N d D := by
  rw [card_bettor, card_bet]; rfl

/-- **Polynomial-Cell-Count & Polynomial-Bit-Width Compressed Recursive Solver**
(`recSolveCompressedPoly`): combines Floyd–Warshall DBM cell pruning (`PolyCellPruning`)
with fixed-precision dyadic rounded Ellipsoid (`ellipsoidBalOracleRounded`). -/
def recSolveCompressedPoly {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) :
    (rem : ℕ) → List (Fin d → ℕ) → CompressedState N d (recDepth d) →
    (Fin d → ℕ) × CompressedState N d (recDepth d) × Option (Fin d → ℕ)
  | 0, anc, st => (coordMedian anc, st, none)
  | rem + 1, anc, st =>
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      loop rem anc j K st [] none
where
  loop (rem : ℕ) (anc : List (Fin d → ℕ)) (j : ℕ) :
      ℕ → CompressedState N d (recDepth d) → List (Fin d → ℕ) → Option (Fin d → ℕ) →
      (Fin d → ℕ) × CompressedState N d (recDepth d) × Option (Fin d → ℕ)
    | 0, stCur, ysRev, found => (coordMedian ysRev.reverse, stCur, found)
    | k + 1, stCur, ysRev, found =>
        let x := ellipsoidBalOracleRounded stCur W_nat Q_denom
        let stChild := updateCompressedThresholdsPruned j x (scaleCompressedState cFrac stCur)
        let rC := recSolveCompressedPoly f V W_nat Q_denom rem (anc ++ [x]) stChild
        let found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
        let v' := modFeedback x rC.1 (f rC.1)
        let stNext := roundCompressedUpdatePruned x v' stCur rC.2.1
        loop rem anc j k stNext (rC.1 :: ysRev) found1

private theorem exists_balanced_grid_poly {N d D : ℕ} (hN : 1 ≤ N)
    (w : Bettor N d D → ℚ) (hw : ∀ B, 0 ≤ w B) (τ : Bettor N d D → ℤ) (hτ : ∀ B, 1 ≤ τ B) :
    ∃ x : Fin d → ℕ, InGrid N d x ∧ IsBalanced w τ x := by
  have hbox : InBoxQ N d (fun _ => 1) := fun _ => ⟨le_refl _, Nat.one_le_cast.mpr hN⟩
  obtain ⟨x0, hx0, _⟩ := exists_grid_le_PhiQ w τ (fun _ => 1) hbox
  set S : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 N)
  have hne : S.Nonempty := ⟨x0, Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hx0 i))⟩
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := S.exists_min_image (fun x => PhiQ w τ (gridToQ x)) hne
  have hxMin : InGrid N d xMin := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxMin_mem i)
  exact ⟨xMin, hxMin, grid_minimizer_of_PhiQ_isBalanced w hw τ hτ xMin hxMin
    (fun y hy => hxMin_le y (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hy i))))⟩

private noncomputable def canonicalBalOracleRounded {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) : Fin d → ℕ := by
  classical
  exact
    if h : (∃ st : CompressedState N d D, st.Represents w τ) ∧
           (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) ∧
           (∑ B, w B ≤ (W_nat : ℚ)) ∧ (∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) then
      ellipsoidBalOracleRounded (Classical.choose h.1) W_nat Q_denom
    else
      if hwt : (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) then
        Classical.choose (exists_balanced_grid_poly hN w hwt.1 τ hwt.2)
      else
        fun _ => 1

private theorem canonicalBalOracleRounded_isValid {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom) :
    IsValidBalOracle (canonicalBalOracleRounded (N := N) (d := d) (D := D) hd hN W_nat Q_denom hQpos) := by
  classical
  intro w τ hw hτ
  unfold canonicalBalOracleRounded
  split_ifs with h hwt
  · exact ellipsoidBalOracleRounded_spec hd hN (Classical.choose h.1) w τ (Classical.choose_spec h.1)
      hw hτ W_nat Q_denom hQpos h.2.2.2.1 h.2.2.2.2
  · exact Classical.choose_spec (exists_balanced_grid_poly hN w hwt.1 τ hwt.2)
  · exact absurd ⟨hw, hτ⟩ hwt

private theorem ellipsoidBalOracleRounded_eq_canonical {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (hw : ∀ B, 0 ≤ w B) (hτ : ∀ B, 1 ≤ τ B)
    (hW : ∑ B, w B ≤ (W_nat : ℚ)) (hdenom : ∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :
    ellipsoidBalOracleRounded st W_nat Q_denom = canonicalBalOracleRounded hd hN W_nat Q_denom hQpos w τ := by
  classical
  unfold canonicalBalOracleRounded
  have hcond : (∃ st0 : CompressedState N d D, st0.Represents w τ) ∧
      (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) ∧
      (∑ B, w B ≤ (W_nat : ℚ)) ∧ (∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :=
    ⟨⟨st, hrep⟩, hw, hτ, hW, hdenom⟩
  rw [dif_pos hcond]
  exact ellipsoidBalOracleRounded_eq_of_represents st (Classical.choose hcond.1) w τ
    hrep (Classical.choose_spec hcond.1) W_nat Q_denom

private theorem hasPow2Denom_mono_poly {N d D : ℕ} {w : Bettor N d D → ℚ} {q1 q2 : ℕ}
    (h : HasPow2Denom w q1) (hle : q1 ≤ q2) : HasPow2Denom w q2 := fun B => by
  obtain ⟨k, hk⟩ := h B
  refine ⟨k * 2 ^ (q2 - q1), ?_⟩
  rw [hk]; push_cast
  have hpow : (2 : ℚ) ^ q2 = (2 : ℚ) ^ q1 * (2 : ℚ) ^ (q2 - q1) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow, mul_div_mul_right _ _ (by positivity)]

private theorem hasPow2Denom_cFrac_poly {N d D : ℕ} {w : Bettor N d D → ℚ} {q : ℕ}
    (h : HasPow2Denom w q) : HasPow2Denom (fun B => cFrac * w B) (q + 14) := fun B => by
  obtain ⟨k, hk⟩ := h B
  refine ⟨k, ?_⟩
  dsimp only
  rw [hk]; unfold cFrac; push_cast; rw [pow_add]; norm_num; ring

private theorem hasPow2Denom_roundWealthUpdate_poly {N d D : ℕ} {τ : Bettor N d D → ℤ}
    {x : Fin d → ℕ} {v' : Fin d → Sign} {w wRet : Bettor N d D → ℚ} {q1 q2 : ℕ}
    (h1 : HasPow2Denom w q1) (h2 : HasPow2Denom wRet q2) :
    HasPow2Denom (roundWealthUpdate τ x v' w wRet) (max (q1 + 18) q2) := by
  have hw1 : HasPow2Denom (fun B => (1 - cFrac) * w B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16)) (q1 + 18) := by
    intro B
    obtain ⟨k, hk⟩ := h1 B
    have hp := bettorPayoff_abs_le_one B (τ B) x v'
    set p : ℕ := (16 + bettorPayoff B (τ B) x v').toNat
    have hp_cast : (p : ℚ) = 16 + (bettorPayoff B (τ B) x v' : ℚ) := by
      have : (p : ℤ) = 16 + bettorPayoff B (τ B) x v' := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    refine ⟨16383 * k * p, ?_⟩
    dsimp only; rw [hk]; unfold cFrac
    have h1c : (1 - (1 / 16384 : ℚ)) = 16383 / (2 : ℚ) ^ 14 := by norm_num
    have h2p : (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) = (p : ℚ) / (2 : ℚ) ^ 4 := by
      rw [hp_cast]; ring
    rw [h1c, h2p]
    have h18 : (2 ^ (q1 + 18) : ℕ) = 2 ^ q1 * 2 ^ 14 * 2 ^ 4 := by
      rw [← pow_add, ← pow_add]
    rw [h18]; push_cast; ring
  have hw1' := hasPow2Denom_mono_poly hw1 (le_max_left (q1 + 18) q2)
  have hwR' := hasPow2Denom_mono_poly h2 (le_max_right (q1 + 18) q2)
  intro B
  obtain ⟨k1, hk1⟩ := hw1' B
  obtain ⟨k2, hk2⟩ := hwR' B
  refine ⟨k1 + k2, ?_⟩
  unfold roundWealthUpdate
  dsimp only at hk1
  rw [hk1, hk2]; push_cast; ring

/-- **Exact Simulation Theorem for `recSolveCompressedPoly`**:
Produces the exact same `(y, found)` and a pruned `CompressedState` representing the exact
output wealth `wOut` as `recSolveTrackV` with `canonicalBalOracleRounded`. -/
theorem recSolveCompressedPoly_simulates {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_exp : ℕ) :
    let Q_denom := 2 ^ Q_exp
    let hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
    let bal := canonicalBalOracleRounded (N := N) (d := d) (D := recDepth d) hd hN W_nat Q_denom hQpos
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (hanc : ∀ z ∈ anc, InGrid N d z)
      (hanc_ne : rem = 0 → anc ≠ [])
      (st : CompressedState N d (recDepth d))
      (w : Bettor N d (recDepth d) → ℚ) (τ : Bettor N d (recDepth d) → ℤ)
      (qCur : ℕ)
      (hrep : st.Represents w τ)
      (hwPos : ∀ B, 0 < w B) (hτ : ∀ B, 1 ≤ τ B)
      (hW : ∑ B, w B ≤ (W_nat : ℚ))
      (hq : HasPow2Denom w qCur)
      (hq_le : qCur + qExpBound N d (recDepth d) rem ≤ Q_exp),
      let rC := recSolveCompressedPoly f V W_nat Q_denom rem anc st
      let rT := recSolveTrackV f V bal rem anc w τ
      rC.1 = rT.1 ∧
      rC.2.2 = rT.2.2 ∧
      rC.2.1.Represents rT.2.1 τ ∧
      HasPow2Denom rT.2.1 (qCur + qExpBound N d (recDepth d) rem) := by
  intro Q_denom hQpos bal rem
  have hbal : IsValidBalOracle bal := canonicalBalOracleRounded_isValid hd hN W_nat Q_denom hQpos
  induction rem with
  | zero =>
    intro anc _ _ st w τ qCur hrep _ _ _ hq _
    simp only [recSolveCompressedPoly, recSolveTrackV, qExpBound, add_zero]
    exact ⟨trivial, trivial, hrep, hq⟩
  | succ rem ih =>
    intro anc hanc _ st w τ qCur hrep hwPos hτ hW hq hq_le
    set j := recDepth d - (rem + 1)
    set K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
    set stepQ := max 18 (14 + qExpBound N d (recDepth d) rem)
    have hq_exp_eq : qExpBound N d (recDepth d) (rem + 1) = K * stepQ := rfl
    have hloop : ∀ (k : ℕ) (stCur : CompressedState N d (recDepth d))
        (wCur : Bettor N d (recDepth d) → ℚ) (qK : ℕ)
        (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
        stCur.Represents wCur τ →
        (∀ B, 0 < wCur B) →
        (∑ B, wCur B ≤ (W_nat : ℚ)) →
        HasPow2Denom wCur qK →
        qK + k * stepQ ≤ Q_exp →
        let rC := recSolveCompressedPoly.loop f V W_nat Q_denom rem anc j k stCur ysRev found
        let rT := recSolveTrackV.loop f V bal rem anc τ j k wCur ysRev found
        rC.1 = rT.1 ∧
        rC.2.2 = rT.2.2 ∧
        rC.2.1.Represents rT.2.1 τ ∧
        HasPow2Denom rT.2.1 (qK + k * stepQ) := by
      intro k
      induction k with
      | zero =>
        intro stCur wCur qK ysRev found hrepK _ _ hqK _
        simp only [recSolveCompressedPoly.loop, recSolveTrackV.loop, zero_mul, add_zero]
        exact ⟨trivial, trivial, hrepK, hqK⟩
      | succ k' ihk =>
        intro stCur wCur qK ysRev found hrepK hwK hWK hqK hqK_le
        rw [recSolveCompressedPoly.loop, recSolveTrackV.loop]
        dsimp only
        have hqK_global : HasPow2Denom wCur Q_exp :=
          hasPow2Denom_mono_poly hqK (by have : 0 ≤ (k' + 1) * stepQ := Nat.zero_le _; omega)
        have hx_eq : ellipsoidBalOracleRounded stCur W_nat Q_denom = bal wCur τ :=
          ellipsoidBalOracleRounded_eq_canonical hd hN W_nat Q_denom hQpos stCur wCur τ
            hrepK (fun B => le_of_lt (hwK B)) hτ hWK hqK_global
        rw [hx_eq]
        set x := bal wCur τ
        have hxGrid : InGrid N d x := (hbal wCur τ (fun B => le_of_lt (hwK B)) hτ).1
        set wChild : Bettor N d (recDepth d) → ℚ := fun B => cFrac * wCur B
        set τChild := updateThresholds j x τ
        have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
        have hrepChild : (updateCompressedThresholdsPruned j x (scaleCompressedState cFrac stCur)).Represents wChild τChild :=
          updateCompressedThresholdsPruned_represents j x _ wChild τ
            (scaleCompressedState_represents cFrac (le_of_lt hcpos) stCur wCur τ hrepK)
        have hwChildPos : ∀ B, 0 < wChild B := fun B => mul_pos hcpos (hwK B)
        have hτChild : ∀ B, 1 ≤ τChild B := fun B => updateThresholds_ge_one j x τ hτ B
        have hWChild : ∑ B, wChild B ≤ (W_nat : ℚ) := by
          have hc1 : cFrac ≤ 1 := by unfold cFrac; norm_num
          have hsum : ∑ B, wChild B = cFrac * ∑ B, wCur B := by
            dsimp only [wChild]; rw [← Finset.mul_sum]
          rw [hsum]
          have hsum_nn : 0 ≤ ∑ B, wCur B := Finset.sum_nonneg (fun B _ => le_of_lt (hwK B))
          nlinarith
        have hqChild : HasPow2Denom wChild (qK + 14) := hasPow2Denom_cFrac_poly hqK
        have hqChild_le : (qK + 14) + qExpBound N d (recDepth d) rem ≤ Q_exp := by
          have h1 : 14 + qExpBound N d (recDepth d) rem ≤ stepQ := le_max_right _ _
          have h2 : stepQ ≤ (k' + 1) * stepQ := Nat.le_mul_of_pos_left stepQ (Nat.succ_pos k')
          omega
        have hanc' : ∀ z ∈ anc ++ [x], InGrid N d z := by
          intro z hz; rw [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl; exact hanc z hz; exact hxGrid
        have hC := ih (anc ++ [x]) hanc' (fun _ => by simp)
          (updateCompressedThresholdsPruned j x (scaleCompressedState cFrac stCur))
          wChild τChild (qK + 14) hrepChild hwChildPos hτChild hWChild hqChild hqChild_le
        obtain ⟨hC1, hC22, hC_rep, hC_q⟩ := hC
        set rCC := recSolveCompressedPoly f V W_nat Q_denom rem (anc ++ [x])
          (updateCompressedThresholdsPruned j x (scaleCompressedState cFrac stCur))
        set rCT := recSolveTrackV f V bal rem (anc ++ [x]) wChild τChild
        have hinvC := recSolve_invariants f bal hbal rem (anc ++ [x]) wChild τChild
          hanc' (fun _ => by simp) hwChildPos hτChild
        have hCT_eq := recSolveTrackV_eq_recSolve f V bal rem (anc ++ [x]) wChild τChild
        have hwRetPos : ∀ B, 0 < rCT.2.1 B := by
          have h2 : rCT.2.1 = (recSolve f bal rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hCT_eq
          rw [h2]; exact hinvC.2.1
        have hWRet : ∑ B, rCT.2.1 B ≤ ∑ B, wChild B := by
          have h2 : rCT.2.1 = (recSolve f bal rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hCT_eq
          rw [h2]; exact hinvC.2.2
        set v' := modFeedback x rCT.1 (f rCT.1)
        set wNext := roundWealthUpdate τ x v' wCur rCT.2.1
        have hwNextPos : ∀ B, 0 < wNext B := by
          intro B; unfold wNext roundWealthUpdate
          have hp := (bettorPayoff_abs_le_one B (τ B) x v').1
          have hpQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hp
          have h1 : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
          have h2 : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
          linarith [mul_pos (mul_pos h1 (hwK B)) h2, hwRetPos B]
        have hWNext : ∑ B, wNext B ≤ (W_nat : ℚ) := by
          have hbal_x := (hbal wCur τ (fun B => le_of_lt (hwK B)) hτ).2
          have hpay_le : ∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ) ≤ 0 := hbal_x v'
          have hsum_next : ∑ B, wNext B =
              (1 - cFrac) * ∑ B, wCur B +
              (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) +
              ∑ B, rCT.2.1 B := by
            unfold wNext roundWealthUpdate
            rw [Finset.sum_add_distrib]
            congr 1
            have hterm : ∀ B, (1 - cFrac) * wCur B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) =
                (1 - cFrac) * wCur B + (1 - cFrac) / 16 * (wCur B * (bettorPayoff B (τ B) x v' : ℚ)) := fun B => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1c_nn : (0 : ℚ) ≤ (1 - cFrac) / 16 := by unfold cFrac; norm_num
          have hmul_le : (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h1c_nn hpay_le
          have hsum_child : ∑ B, wChild B = cFrac * ∑ B, wCur B := by
            dsimp only [wChild]; rw [← Finset.mul_sum]
          linarith
        have hrepNext : (roundCompressedUpdatePruned x v' stCur rCC.2.1).Represents wNext τ :=
          roundCompressedUpdatePruned_represents x v' stCur rCC.2.1 wCur rCT.2.1 τ τChild hrepK hC_rep
        have hqNext0 : HasPow2Denom wNext (max (qK + 18) ((qK + 14) + qExpBound N d (recDepth d) rem)) :=
          hasPow2Denom_roundWealthUpdate_poly hqK hC_q
        have hqNext : HasPow2Denom wNext (qK + stepQ) :=
          hasPow2Denom_mono_poly hqNext0 (by dsimp only [stepQ]; omega)
        have hqNext_le : (qK + stepQ) + k' * stepQ ≤ Q_exp := by
          have : (k' + 1) * stepQ = stepQ + k' * stepQ := by ring
          omega
        have hstep_ih := ihk (roundCompressedUpdatePruned x v' stCur rCC.2.1) wNext (qK + stepQ)
          (rCT.1 :: ysRev) (found.or (rCT.2.2.or (if V rCT.1 then some rCT.1 else none)))
          hrepNext hwNextPos hWNext hqNext hqNext_le
        rw [hC1, hC22]
        have heq_exp : (qK + stepQ) + k' * stepQ = qK + (k' + 1) * stepQ := by ring
        rw [heq_exp] at hstep_ih
        exact hstep_ih
    rw [recSolveCompressedPoly, recSolveTrackV]
    exact hloop K st w qCur [] none hrep hwPos hW hq (by rw [← hq_exp_eq]; exact hq_le)

/-- **Polynomial-Size Zero-Oracle Multi-Solution $L_\infty$-HV Solver**. -/
def fearnleySolveMultiSolHV_poly {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool) : Fin d → ℕ :=
  let D := recDepth d
  let W_nat := bettorCardExact N d D
  let Q_denom := 2 ^ qExpBound N d D D
  let r := recSolveCompressedPoly f V W_nat Q_denom D [] (initCompressedState N d D)
  match r.2.2 with
  | some q => q
  | none => if V r.1 then r.1 else recoverEven r.1 (f r.1)

theorem fearnleySolveMultiSolHV_poly_valid {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (hVh : V h = true)
    (horacle : ∀ x : Fin d → ℕ, InGrid N d x → V x = false → IsLInfOracleAt h f x) :
    InGrid N d (fearnleySolveMultiSolHV_poly (N := N) f V) ∧
    V (fearnleySolveMultiSolHV_poly (N := N) f V) = true := by
  set D := recDepth d
  set W_nat := bettorCardExact N d D
  set Q_exp := qExpBound N d D D
  set Q_denom := 2 ^ Q_exp
  have hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
  set bal := canonicalBalOracleRounded (N := N) (d := d) (D := D) hd hN W_nat Q_denom hQpos
  have hW_eq : (∑ _B : Bettor N d D, (1 : ℚ)) ≤ (W_nat : ℚ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [bettorCardExact_eq]
  have hsim := recSolveCompressedPoly_simulates hd hN f V W_nat Q_exp D []
    (fun _ hz => by cases hz) (fun h0 => absurd h0 (ne_of_gt (recDepth_pos d)))
    (initCompressedState N d D) (fun _ => 1) (initThresholds N d D) 0
    (initCompressedState_represents N d D)
    (fun _ => by norm_num) (initThresholds_ge_one hN)
    hW_eq
    (fun _ => ⟨1, by norm_num⟩)
    (by simp [Q_exp, D])
  have heq : fearnleySolveMultiSolHV_poly (N := N) f V = fearnleySolveMultiSolHV (N := N) f V bal := by
    unfold fearnleySolveMultiSolHV_poly fearnleySolveMultiSolHV
    dsimp only
    have h1 := hsim.1
    have h2 := hsim.2.1
    dsimp only [D, W_nat, Q_exp, Q_denom, bal] at h1 h2 ⊢
    rw [h1, h2]
    rfl
  rw [heq]
  exact fearnleySolveMultiSolHV_valid hd hN f V h hhGrid hheven hVh horacle bal
    (canonicalBalOracleRounded_isValid hd hN W_nat Q_denom hQpos)

/-- **Polynomial-Size Zero-Oracle Entropy-Game Contraction Solver**:
Combines Floyd–Warshall DBM cell pruning (`PolyCellPruning`) with fixed-precision dyadic
rounded Ellipsoid (`ellipsoidBalOracleRounded`). -/
def fearnleyContractionAnswerPoly {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : Fin n → ℚ :=
  let k := fearnleyMeshK G
  let xGrid := fearnleySolveMultiSolHV_poly (N := 2 ^ k + 1) (d := n)
    (contractionHV_f G) (contractionHV_V G)
  fun i => (canonicalBitWidth G : ℚ) * gridToUnitQ k xGrid i

/-- **Unconditional Validity of `fearnleyContractionAnswerPoly`**:
For every integer entropy game `G` with `0 < n`, `fearnleyContractionAnswerPoly G`
satisfies `ValidContractionAnswer G` with polynomial cell count and polynomial bit-width! -/
theorem fearnleyContractionAnswerPoly_valid {n m r : ℕ} (hn : 0 < n)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    ValidContractionAnswer G (fearnleyContractionAnswerPoly G) := by
  set k := fearnleyMeshK G
  have ⟨⟨h, hhGrid, hheven, hVh, horacle⟩, hsound⟩ := entropyGame_to_multiSolHV G
  have ⟨hxGrid, hxV⟩ := fearnleySolveMultiSolHV_poly_valid (N := 2 ^ k + 1) hn (Nat.succ_le_succ (Nat.zero_le _))
    (contractionHV_f G) (contractionHV_V G) h hhGrid hheven hVh horacle
  exact hsound _ hxGrid hxV

end Fearnley
end EntropyGames
