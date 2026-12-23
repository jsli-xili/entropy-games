import EntropyGames.Growth.OrderGap

/-! A normalized subeigenvector controls the loss on every edge leaving a block. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}

open Matrix
open scoped Matrix.Norms.Operator

private theorem eigenpair {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℂ) :
    ∃ z : ℂ, ‖z‖ = (spectralRadius ℂ M).toReal ∧
      ∃ v : I → ℂ, v ≠ 0 ∧ M *ᵥ v = z • v := by
  obtain ⟨z,hz,h⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  refine ⟨z,by simpa using congrArg ENNReal.toReal h,?_⟩
  have sc : Matrix.scalar I z = z • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar,hij]
  have he := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
  rw [Polynomial.IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff,sc] at he
  simpa only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm] using he

theorem block_witness (T : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (hT : ∀ a b, 0 ≤ T a b) (hS : S.Nonempty) :
    ∃ u : Fin n → ℝ, (∀ a, 0 ≤ u a ∧ u a ≤ 1) ∧ (∃ z ∈ S, u z = 1) ∧
      (∀ b ∉ S, u b = 0) ∧
      ∀ a ∈ S, principalRadius T S * u a ≤ ∑ b, T a b * u b := by
  let _ : Nonempty ↥S := hS.to_subtype
  obtain ⟨w,hw,v,hv,he⟩ := eigenpair (submatrixC T S)
  obtain ⟨z,_,hz⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) Finset.univ_nonempty
  have hmax (a : ↥S) := hz a (Finset.mem_univ a)
  have hp : 0 < ‖v z‖ := by
    by_contra! hn
    exact hv (funext fun a => norm_le_zero_iff.mp ((hmax a).trans hn))
  let u (a : Fin n) := if h : a ∈ S then ‖v ⟨a,h⟩‖ / ‖v z‖ else 0
  have ue (a : ↥S) : u a.val = ‖v a‖ / ‖v z‖ := by simp [u,a.property]
  refine ⟨u,?_,⟨z.val,z.property,(ue z).trans (div_self hp.ne')⟩,
    fun b hb => by simp [u,hb],?_⟩
  · intro a
    by_cases ha : a ∈ S
    · rw [ue ⟨a,ha⟩]
      exact ⟨by positivity, (div_le_one hp).mpr (hmax _)⟩
    · simp [u,ha]
  intro a ha
  let i : ↥S := ⟨a,ha⟩
  have hzero (b : Fin n) (_ : b ∈ Finset.univ) (hb : b ∉ S) : T a b * u b = 0 := by simp [u,hb]
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero,
    ← Finset.sum_attach S (fun b => T a b * u b), ue ⟨a,ha⟩]
  simp only [ue,← mul_div_assoc,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [principalRadius_eq_submatrixC,← hw,← norm_mul]
  change ‖(w • v) i‖ ≤ _
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  simp [submatrixC,Real.norm_eq_abs,abs_of_nonneg (hT a j.val),i]

/-- Write d = 1 - u + ε.  Even if the subeigenvector vanishes at some
    vertices, the logarithm of d is finite. -/
theorem defect_control (T : Fin n → Fin n → ℝ) (S : Finset (Fin n))
    (hT : ∀ a b, 0 ≤ T a b) (hS : S.Nonempty)
    {ε W : ℝ} (hp : 0 < ε) (hw : 1 ≤ W)
    (hr : ∀ a ∈ S, ∑ b, T a b ≤ principalRadius T S + ε)
    (hu : ∀ a ∈ S, ∑ b, T a b ≤ W) :
    ∃ d : Fin n → ℝ, (∀ a, 0 < d a) ∧ (∃ z ∈ S, d z = ε) ∧
      (∀ b ∉ S, 1 ≤ d b) ∧ ∀ a ∈ S, ∀ b, T a b * d b ≤ (2*W) * d a := by
  obtain ⟨u,ub,⟨z,hz,hz'⟩,hout,he⟩ := block_witness T S hT hS
  let d a := 1 - u a + ε
  have dp (a) : 0 < d a := by unfold d; linarith [(ub a).2]
  refine ⟨d,dp,⟨z,hz,by simp [d,hz']⟩,fun b hb => by simp [d,hout b hb,hp.le],?_⟩
  intro a ha b
  have hsum : ∑ c, T a c * d c = (∑ c, T a c) - (∑ c, T a c * u c) + (∑ c, T a c)*ε := by
    simp only [d,mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_mul]
  have hle := Finset.single_le_sum (fun c _ => mul_nonneg (hT a c) (dp c).le) (Finset.mem_univ b)
  rw [hsum] at hle
  have hρ := principalRadius_upper T S W hS hT (fun i hi =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun j _ _ => hT i j)).trans (hu i hi))
  have hu' := mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr (ub a).2)
  have hw' := mul_le_mul_of_nonneg_right (hu a ha) hp.le
  unfold d at *
  linarith [hr a ha,he a ha,mul_le_mul_of_nonneg_right hw hp.le,
    mul_nonneg (show 0 ≤ W by linarith) (sub_nonneg.mpr (ub a).2)]

end EntropyGames.Growth
