import EntropyGames.MatrixRadiusLaws

/-! Bounds for the induced infinity norm of all powers give the exact
    spectral radius by the Gelfand formula. -/
namespace Products
open EntropyGames Filter Topology
open scoped Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Type} [Fintype S] [DecidableEq S]

abbrev Mat (S : Type) := Matrix S S ℚ

noncomputable def rowSum (M : Mat S) (i : S) : ℝ := ↑(∑ j, M i j)

noncomputable def cx (M : Mat S) : Matrix S S ℂ :=
  (M.map (Rat.castHom ℝ)).map Complex.ofRealHom

def PowerBounded (M : Mat S) := ∃ C : ℝ, ∀ n : ℕ, ‖cx M ^ n‖ ≤ C

theorem norm_rows (M : Mat S) (h : ∀ i j, 0 ≤ M i j) (s : S)
    {D : ℝ} (hd : 1 ≤ D) (hl : 1 ≤ rowSum M s) (hu : ∀ i, rowSum M i ≤ D) :
    1 ≤ ‖cx M‖ ∧ ‖cx M‖ ≤ D := by
  let B := M.map (Rat.castHom ℝ)
  have hn (i j : S) : 0 ≤ B i j := by
    change (0:ℝ) ≤ (M i j : ℝ)
    exact_mod_cast h i j
  have he (i : S) : rowSum M i = ∑ j, B i j := by simp [B,rowSum]
  rw [he] at hl
  refine ⟨hl.trans (row_sum_le_linfty_norm_map_ofReal B hn s),
    linfty_norm_map_ofReal_le B hn D (by linarith) ?_⟩
  intro i
  rw [← he]
  exact hu i

theorem radius_one (M : Mat S) (s : S) (h : ∀ n : ℕ, ∀ i j, 0 ≤ (M^n) i j)
    {D : ℝ} (hd : 1 ≤ D) (hb : ∀ n : ℕ, ∀ i, 1 ≤ rowSum (M^n) i ∧ rowSum (M^n) i ≤ D) :
    PowerBounded M ∧ spectralRadius ℂ (cx M) = 1 := by
  have hnorm (n : ℕ) : 1 ≤ ‖cx M ^ n‖ ∧ ‖cx M ^ n‖ ≤ D := by
    have he : cx M ^ n = cx (M^n) := by rw [cx,cx,Matrix.map_pow,Matrix.map_pow]
    rw [he]
    exact norm_rows _ (h n) s hd (hb n s).1 (fun i => (hb n i).2)
  refine ⟨⟨D,fun n => (hnorm n).2⟩,?_⟩
  have hc : CompleteSpace (Matrix S S ℂ) := FiniteDimensional.complete ℂ _
  have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (cx M)
  have ht : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hd' : Tendsto (fun n : ℕ => D ^ (1 / (n:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=D)).rpow ht (Or.inl (by linarith))
  have hh : Tendsto (fun n : ℕ => ‖cx M ^ n‖ ^ (1 / (n:ℝ))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd'
      (fun n => Real.one_le_rpow (hnorm n).1 (by positivity))
      (fun n => Real.rpow_le_rpow (norm_nonneg _) (hnorm n).2 (by positivity))
  exact tendsto_nhds_unique hg (by simpa only [Function.comp_def,ENNReal.ofReal_one] using (ENNReal.continuous_ofReal.tendsto 1).comp hh)

end Products
