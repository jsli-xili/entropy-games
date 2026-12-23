import EntropyGames.SpectralComparison
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators NNReal ENNReal
open Filter Topology

/-- Complex principal submatrix on a finite subset `S`. -/
noncomputable def submatrixC {I : Type*} (A : I → I → ℝ) (S : Finset I) :
    Matrix {i // i ∈ S} {i // i ∈ S} ℂ :=
  Matrix.of fun a b => (A a.val b.val : ℂ)

/-- Real principal submatrix on a finite subset `S`. -/
def submatrixR {I : Type*} (A : I → I → ℝ) (S : Finset I) :
    Matrix {i // i ∈ S} {i // i ∈ S} ℝ :=
  fun a b => A a.val b.val

theorem principalRadius_eq_submatrixC {I : Type*}
    (A : I → I → ℝ) (S : Finset I) :
    principalRadius A S = (spectralRadius ℂ (submatrixC A S)).toReal := by
  rfl

open scoped Matrix.Norms.Operator

/-- Powers of a real matrix cast to `ℂ` equal the cast of its real powers. -/
theorem submatrixC_pow_eq_map {I : Type*} [DecidableEq I] (A : I → I → ℝ) (S : Finset I) (k : ℕ) :
    (submatrixC A S) ^ k = ((submatrixR A S) ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext a b
    by_cases h : a = b <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext a b
    simp only [Matrix.mul_apply, Matrix.map_apply, submatrixC, submatrixR,
      Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Nonnegativity of entries is preserved under powers of a nonnegative real matrix. -/
theorem submatrixR_pow_nonneg {I : Type*} [DecidableEq I] (A : I → I → ℝ) (S : Finset I)
    (hA : ∀ a b, 0 ≤ A a b) :
    ∀ k : ℕ, ∀ (a b : {i // i ∈ S}), 0 ≤ ((submatrixR A S) ^ k) a b := by
  intro k
  induction k with
  | zero =>
    intro a b
    by_cases h : a = b <;> simp [h]
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hA c.val b.val)

/-- For a nonnegative real matrix, the `ℓ∞` operator norm of its complex cast is at most any
uniform row-sum upper bound. -/
theorem linfty_norm_map_ofReal_le {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hB : ∀ a b, 0 ≤ B a b) (r : ℝ) (hr : 0 ≤ r)
    (hrow : ∀ a, (∑ b : n, B a b) ≤ r) :
    ‖B.map Complex.ofReal‖ ≤ r := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun a : n => ∑ b : n, ‖(B.map Complex.ofReal) a b‖₊) ≤
      ⟨r, hr⟩ := by
    refine Finset.sup_le fun a _ => ?_
    change ((∑ b : n, ‖(B a b : ℂ)‖₊ : ℝ≥0) : ℝ) ≤ r
    push_cast
    calc
      (∑ b : n, ‖(B a b : ℂ)‖) = ∑ b : n, B a b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Complex.norm_real, Real.norm_of_nonneg (hB a b)]
      _ ≤ r := hrow a
  exact_mod_cast hsup

/-- Row sum of a nonnegative matrix is bounded above by its `ℓ∞` operator norm. -/
theorem row_sum_le_linfty_norm_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hB : ∀ a b, 0 ≤ B a b) (a : n) :
    (∑ b : n, B a b) ≤ ‖B.map Complex.ofReal‖ := by
  rw [Matrix.linfty_opNorm_def]
  have hle : (∑ b : n, ‖(B.map Complex.ofReal) a b‖₊) ≤
      Finset.univ.sup (fun i : n => ∑ b : n, ‖(B.map Complex.ofReal) i b‖₊) :=
    Finset.le_sup (f := fun i : n => ∑ b : n, ‖(B.map Complex.ofReal) i b‖₊) (Finset.mem_univ a)
  have hreal : ((∑ b : n, ‖(B.map Complex.ofReal) a b‖₊ : ℝ≥0) : ℝ) ≤
      ((Finset.univ.sup fun i : n => ∑ b : n, ‖(B.map Complex.ofReal) i b‖₊ : ℝ≥0) : ℝ) := by
    exact_mod_cast hle
  calc
    (∑ b : n, B a b) = ∑ b : n, ‖(B a b : ℂ)‖ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Complex.norm_real, Real.norm_of_nonneg (hB a b)]
    _ = ((∑ b : n, ‖(B.map Complex.ofReal) a b‖₊ : ℝ≥0) : ℝ) := by
      simp [Matrix.map_apply]
    _ ≤ _ := hreal

/-- The spectral radius of any complex matrix is finite. -/
theorem spectralRadius_ne_top_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) : spectralRadius ℂ M ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm M)

/-- Law 1: Maximum row-sum upper bound on the spectral radius of a nonnegative submatrix. -/
theorem principalRadius_upper {I : Type*} [Fintype I]
    (A : I → I → ℝ) (S : Finset I) (r : ℝ)
    (hS : S.Nonempty) (hA : ∀ a b, 0 ≤ A a b)
    (hrow : ∀ a ∈ S, (∑ b ∈ S, A a b) ≤ r) :
    principalRadius A S ≤ r := by
  classical
  rw [principalRadius_eq_submatrixC]
  obtain ⟨a₀, ha₀⟩ := hS
  have hr : 0 ≤ r :=
    (Finset.sum_nonneg fun b _ => hA a₀ b).trans (hrow a₀ ha₀)
  have hnorm : ‖submatrixC A S‖ ≤ r := by
    have hmap : submatrixC A S = (submatrixR A S).map Complex.ofReal := rfl
    rw [hmap]
    refine linfty_norm_map_ofReal_le (submatrixR A S) (fun a b => hA a.val b.val) r hr ?_
    intro a
    have hsum : (∑ b : {i // i ∈ S}, submatrixR A S a b) = ∑ b ∈ S, A a.val b := by
      simpa [submatrixR] using (Finset.sum_attach S (fun b => A a.val b))
    rw [hsum]
    exact hrow a.val a.property
  have hle : spectralRadius ℂ (submatrixC A S) ≤ (‖submatrixC A S‖₊ : ℝ≥0∞) :=
    spectralRadius_le_nnnorm (submatrixC A S)
  have hreal : (spectralRadius ℂ (submatrixC A S)).toReal ≤ ‖submatrixC A S‖ := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top hle
    simpa using this
  exact hreal.trans hnorm

/-- Induction step for minimum row-sum lower bound on powers of a nonnegative matrix. -/
theorem submatrixR_pow_row_sum_ge {I : Type*} [DecidableEq I]
    (A : I → I → ℝ) (S : Finset I) (r : ℝ)
    (hA : ∀ a b, 0 ≤ A a b) (hr : 0 ≤ r)
    (hrow : ∀ a ∈ S, r ≤ ∑ b ∈ S, A a b) :
    ∀ k : ℕ, ∀ (a : {i // i ∈ S}), r ^ k ≤ ∑ b : {i // i ∈ S}, ((submatrixR A S) ^ k) a b := by
  intro k
  induction k with
  | zero =>
    intro a
    simp [Matrix.one_apply]
  | succ k ih =>
    intro a
    calc
      r ^ (k + 1) = r ^ k * r := pow_succ r k
      _ ≤ (∑ c : {i // i ∈ S}, ((submatrixR A S) ^ k) a c) * r :=
        mul_le_mul_of_nonneg_right (ih a) hr
      _ = ∑ c : {i // i ∈ S}, ((submatrixR A S) ^ k) a c * r := Finset.sum_mul ..
      _ ≤ ∑ c : {i // i ∈ S}, ((submatrixR A S) ^ k) a c *
            (∑ b : {i // i ∈ S}, submatrixR A S c b) := by
        apply Finset.sum_le_sum
        intro c _
        apply mul_le_mul_of_nonneg_left _ (submatrixR_pow_nonneg A S hA k a c)
        have hsum : (∑ b : {i // i ∈ S}, submatrixR A S c b) = ∑ b ∈ S, A c.val b := by
          simpa [submatrixR] using (Finset.sum_attach S (fun b => A c.val b))
        rw [hsum]
        exact hrow c.val c.property
      _ = ∑ c : {i // i ∈ S}, ∑ b : {i // i ∈ S},
            ((submatrixR A S) ^ k) a c * submatrixR A S c b := by
        apply Finset.sum_congr rfl
        intro c _
        rw [Finset.mul_sum]
      _ = ∑ b : {i // i ∈ S}, ∑ c : {i // i ∈ S},
            ((submatrixR A S) ^ k) a c * submatrixR A S c b := Finset.sum_comm
      _ = ∑ b : {i // i ∈ S}, ((submatrixR A S) ^ (k + 1)) a b := by
        apply Finset.sum_congr rfl
        intro b _
        rw [pow_succ, Matrix.mul_apply]

/-- Law 2: Minimum row-sum lower bound on the spectral radius of a nonnegative submatrix. -/
theorem principalRadius_lower {I : Type*} [Fintype I]
    (A : I → I → ℝ) (S : Finset I) (r : ℝ)
    (hS : S.Nonempty) (hA : ∀ a b, 0 ≤ A a b)
    (hrow : ∀ a ∈ S, r ≤ ∑ b ∈ S, A a b) :
    r ≤ principalRadius A S := by
  classical
  rw [principalRadius_eq_submatrixC]
  by_cases hr : r ≤ 0
  · exact hr.trans ENNReal.toReal_nonneg
  push Not at hr
  have hr0 : 0 ≤ r := le_of_lt hr
  obtain ⟨a₀, ha₀⟩ := hS
  let M : Matrix {i // i ∈ S} {i // i ∈ S} ℂ := submatrixC A S
  have hcomplete : CompleteSpace (Matrix {i // i ∈ S} {i // i ∈ S} ℂ) :=
    FiniteDimensional.complete ℂ _
  have hgelfand : Tendsto (fun k : ℕ => (‖M ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)))
      atTop (𝓝 (spectralRadius ℂ M)) :=
    spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius M
  let rNN : ℝ≥0 := ⟨r, hr0⟩
  have hev : ∀ᶠ k : ℕ in atTop,
      (rNN : ℝ≥0∞) ≤ (‖M ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk => ?_⟩
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : r ^ k ≤ ‖M ^ k‖ := by
      have h1 := submatrixR_pow_row_sum_ge A S r hA hr0 hrow k ⟨a₀, ha₀⟩
      have h2 := row_sum_le_linfty_norm_map_ofReal ((submatrixR A S) ^ k)
        (submatrixR_pow_nonneg A S hA k) ⟨a₀, ha₀⟩
      have h3 : M ^ k = ((submatrixR A S) ^ k).map Complex.ofReal :=
        submatrixC_pow_eq_map A S k
      rw [h3]
      exact h1.trans h2
    have hpowE : (rNN : ℝ≥0∞) ^ k ≤ (‖M ^ k‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.coe_le_coe.mpr (by exact_mod_cast hpow)
    have h1 : ((rNN : ℝ≥0∞) ^ k) ^ (1 / (k : ℝ)) ≤
        (‖M ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) :=
      ENNReal.rpow_le_rpow hpowE (by positivity)
    have h2 : ((rNN : ℝ≥0∞) ^ k) ^ (1 / (k : ℝ)) = (rNN : ℝ≥0∞) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hkR,
        ENNReal.rpow_one]
    rwa [h2] at h1
  have hleE : (rNN : ℝ≥0∞) ≤ spectralRadius ℂ M :=
    ge_of_tendsto hgelfand hev
  have hreal := ENNReal.toReal_mono (spectralRadius_ne_top_matrix M) hleE
  rw [ENNReal.coe_toReal] at hreal
  exact hreal

/-- Entrywise domination of powers of a principal submatrix by a larger nonnegative submatrix. -/
theorem submatrixR_pow_le_of_subset {I : Type*} [DecidableEq I]
    (A : I → I → ℝ) (S U : Finset I)
    (hA : ∀ a b, 0 ≤ A a b) (hSU : S ⊆ U) :
    ∀ k : ℕ, ∀ (a b : {i // i ∈ S}),
      ((submatrixR A S) ^ k) a b ≤
        ((submatrixR A U) ^ k) ⟨a.val, hSU a.property⟩ ⟨b.val, hSU b.property⟩ := by
  intro k
  induction k with
  | zero =>
    intro a b
    by_cases h : a = b
    · subst h; simp
    · have h' : (⟨a.val, hSU a.property⟩ : {i // i ∈ U}) ≠ ⟨b.val, hSU b.property⟩ := by
        intro heq
        apply h
        exact Subtype.ext (Subtype.mk.inj heq)
      simp [h, h']
  | succ k ih =>
    intro a b
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let ι : {i // i ∈ S} → {i // i ∈ U} := fun c => ⟨c.val, hSU c.property⟩
    have hι : Function.Injective ι := fun x y hxy =>
      Subtype.ext (Subtype.mk.inj hxy)
    calc
      ∑ c : {i // i ∈ S}, ((submatrixR A S) ^ k) a c * submatrixR A S c b
          ≤ ∑ c : {i // i ∈ S},
              ((submatrixR A U) ^ k) (ι a) (ι c) * submatrixR A U (ι c) (ι b) := by
        apply Finset.sum_le_sum
        intro c _
        exact mul_le_mul_of_nonneg_right (ih a c) (hA c.val b.val)
      _ = ∑ u ∈ Finset.univ.image ι,
            ((submatrixR A U) ^ k) (ι a) u * submatrixR A U u (ι b) := by
        rw [Finset.sum_image (fun x _ y _ h => hι h)]
      _ ≤ ∑ u : {i // i ∈ U},
            ((submatrixR A U) ^ k) (ι a) u * submatrixR A U u (ι b) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro u _ _
        exact mul_nonneg (submatrixR_pow_nonneg A U hA k (ι a) u) (hA u.val b.val)

/-- Law 3: Monotonicity of the spectral radius under nonnegative principal restriction. -/
theorem principalRadius_mono {I : Type*} [Fintype I]
    (A : I → I → ℝ) (S U : Finset I)
    (hA : ∀ a b, 0 ≤ A a b) (hSU : S ⊆ U) :
    principalRadius A S ≤ principalRadius A U := by
  classical
  rw [principalRadius_eq_submatrixC, principalRadius_eq_submatrixC]
  let MS := submatrixC A S
  let MU := submatrixC A U
  have hcompleteS : CompleteSpace (Matrix {i // i ∈ S} {i // i ∈ S} ℂ) :=
    FiniteDimensional.complete ℂ _
  have hcompleteU : CompleteSpace (Matrix {i // i ∈ U} {i // i ∈ U} ℂ) :=
    FiniteDimensional.complete ℂ _
  have hgS := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius MS
  have hgU := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius MU
  have hnorm_le : ∀ k : ℕ, ‖MS ^ k‖ ≤ ‖MU ^ k‖ := by
    intro k
    change ‖(submatrixC A S) ^ k‖ ≤ ‖(submatrixC A U) ^ k‖
    rw [submatrixC_pow_eq_map A S k, submatrixC_pow_eq_map A U k]
    refine linfty_norm_map_ofReal_le ((submatrixR A S) ^ k)
      (submatrixR_pow_nonneg A S hA k) ‖((submatrixR A U) ^ k).map Complex.ofReal‖
      (norm_nonneg _) ?_
    intro a
    let ι : {i // i ∈ S} → {i // i ∈ U} := fun c => ⟨c.val, hSU c.property⟩
    have hι : Function.Injective ι := fun x y hxy =>
      Subtype.ext (Subtype.mk.inj hxy)
    have hrow : (∑ b : {i // i ∈ S}, ((submatrixR A S) ^ k) a b) ≤
        ∑ u : {i // i ∈ U}, ((submatrixR A U) ^ k) (ι a) u := by
      calc
        ∑ b : {i // i ∈ S}, ((submatrixR A S) ^ k) a b
            ≤ ∑ b : {i // i ∈ S}, ((submatrixR A U) ^ k) (ι a) (ι b) :=
          Finset.sum_le_sum fun b _ => submatrixR_pow_le_of_subset A S U hA hSU k a b
        _ = ∑ u ∈ Finset.univ.image ι, ((submatrixR A U) ^ k) (ι a) u := by
          rw [Finset.sum_image (fun x _ y _ h => hι h)]
        _ ≤ ∑ u : {i // i ∈ U}, ((submatrixR A U) ^ k) (ι a) u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ =>
            submatrixR_pow_nonneg A U hA k (ι a) u
    exact hrow.trans (row_sum_le_linfty_norm_map_ofReal ((submatrixR A U) ^ k)
      (submatrixR_pow_nonneg A U hA k) (ι a))
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖MS ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) ≤ (‖MU ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k _ => ?_⟩
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.mpr (by exact_mod_cast hnorm_le k))
      (by positivity)
  have hleE : spectralRadius ℂ MS ≤ spectralRadius ℂ MU :=
    le_of_tendsto_of_tendsto hgS hgU hev
  exact ENNReal.toReal_mono (spectralRadius_ne_top_matrix MU) hleE

/-- Conjugation by an invertible diagonal matrix preserves the complex quasispectrum. -/
theorem diagonal_conj_quasispectrum_eq {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℂ) (hd : ∀ i, d i ≠ 0) (A : Matrix n n ℂ) :
    quasispectrum ℂ (Matrix.diagonal (fun i => (d i)⁻¹) * A * Matrix.diagonal d) =
      quasispectrum ℂ A := by
  let Q : Matrix n n ℂ := Matrix.diagonal d
  let Qinv : Matrix n n ℂ := Matrix.diagonal (fun i => (d i)⁻¹)
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Q, Qinv, mul_inv_cancel₀ (hd i)]
    · simp [Q, Qinv, h]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Q, Qinv, inv_mul_cancel₀ (hd i)]
    · simp [Q, Qinv, h]
  let e : Matrix n n ℂ ≃ₐ[ℂ] Matrix n n ℂ :=
    { toFun := fun X => Qinv * X * Q
      invFun := fun X => Q * X * Qinv
      left_inv := fun X => by
        calc
          Q * (Qinv * X * Q) * Qinv = (Q * Qinv) * X * (Q * Qinv) := by simp [Matrix.mul_assoc]
          _ = X := by rw [hQQinv]; simp
      right_inv := fun X => by
        calc
          Qinv * (Q * X * Qinv) * Q = (Qinv * Q) * X * (Qinv * Q) := by simp [Matrix.mul_assoc]
          _ = X := by rw [hQinvQ]; simp
      map_mul' := fun X Y => by
        calc
          Qinv * (X * Y) * Q = Qinv * X * (1 * Y) * Q := by simp [Matrix.mul_assoc]
          _ = Qinv * X * ((Q * Qinv) * Y) * Q := by rw [hQQinv]
          _ = (Qinv * X * Q) * (Qinv * Y * Q) := by simp [Matrix.mul_assoc]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hQinvQ] }
  change quasispectrum ℂ (e A) = quasispectrum ℂ A
  by_cases hne : Nontrivial (Matrix n n ℂ)
  · rw [quasispectrum_eq_spectrum_union_zero, quasispectrum_eq_spectrum_union_zero,
      AlgEquiv.spectrum_eq e A]
  · rw [not_nontrivial_iff_subsingleton] at hne
    have h1 : e A = A := Subsingleton.elim _ _
    rw [h1]

/-- Law 4: Exponential diagonal similarity invariance of the principal spectral radius. -/
theorem principalRadius_similarity {I : Type*} [Fintype I]
    (M : I → I → ℕ) (x : I → ℝ) (δ : ℝ) (S : Finset I) (_hd : δ ≠ 0) :
    principalRadius (tiltedEntry M x δ) S =
      principalRadius (fun a b => (M a b : ℝ)) S := by
  classical
  rw [principalRadius_eq_submatrixC, principalRadius_eq_submatrixC]
  let d : {i // i ∈ S} → ℂ := fun a => (Real.exp ((1 - δ) * x a.val / δ) : ℂ)
  have hd : ∀ a, d a ≠ 0 := fun a =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.exp_pos _))
  have hconj : submatrixC (tiltedEntry M x δ) S =
      Matrix.diagonal (fun a => (d a)⁻¹) *
        submatrixC (fun a b => (M a b : ℝ)) S * Matrix.diagonal d := by
    ext a b
    simp only [submatrixC, tiltedEntry, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, d]
    rw [show ((1 - δ) * x b.val - (1 - δ) * x a.val) / δ =
        (1 - δ) * x b.val / δ - (1 - δ) * x a.val / δ by ring,
      Real.exp_sub]
    push_cast
    ring
  rw [hconj]
  congr 1
  unfold spectralRadius
  rw [diagonal_conj_quasispectrum_eq d hd (submatrixC (fun a b => (M a b : ℝ)) S)]

/-- Unconditional instance of `RadiusLaws` for any finite index type `I`. -/
theorem radiusLaws_inst (I : Type*) [Fintype I] : RadiusLaws I where
  upper := principalRadius_upper
  lower := principalRadius_lower
  mono := principalRadius_mono
  similarity := principalRadius_similarity

end EntropyGames
