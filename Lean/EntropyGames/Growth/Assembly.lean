import EntropyGames.Growth.TrialRows

/-! From independent-row optimality to the full finite-horizon estimates. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical Topology

variable {n m l : ℕ} (G : RatGame (Fin n) (Fin m) (Fin l)) (hn : 0 < n)

theorem column_profile {b : ℕ} {A : Fin n → Fin n → ℕ} {B : ℝ}
    (δ L t ξ : ℝ → ℝ) (x : ℝ → Fin n → ℝ)
    (hs : ∀ y, Scale n b (δ y) B (L y) (t y))
    (ht : ∀ y, y ≤ t y)
    (hw : ∀ y, Window A (x y) b (δ y) B (L y) (t y))
    (hξ : ∀ y, 0 ≤ ξ y ∧ ξ y ≤ t y) :
    ScaleProfile n (matrixDegree A) (fun y => column A (x y) (δ y) (L y) (ξ y)) := by
  constructor
  · intro i
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+B)] with y hy
    have hh := top_amp (hs y) (hw y) i (hξ y).1
    exact le_trans (by linarith [ht y,Real.add_one_le_exp (t y-B)]) hh
  intro i q hq he
  exact ⟨Real.exp B,Eventually.of_forall fun y =>
    bounded_amp (hs y) (hw y) i hq he (hξ y).2⟩

theorem trials_exist :
    let S := fineSolution hn G.toIntGame
    let A := fineMatrix hn G.toIntGame
    Nonempty (Trials G S.despotPolicy S.tribunePolicy (levelRate hn G) (matrixDegree A) n) := by
  intro S A
  let H := G.toIntGame
  let b := canonicalBitWidth H
  let B := Real.log (2 * (2:ℝ)^b)
  let t (y : ℝ) := max (200*(n:ℝ)^2*B) y
  let L (y : ℝ) := 6*n*t y
  let δ (y : ℝ) := Real.exp (-L y)
  have ht (y) : y ≤ t y := le_max_right _ _
  have hs (y) : Scale n b (δ y) B (L y) (t y) := by
    have hh := fine_scale H hn
    refine ⟨hh.n1,hh.B1,hh.expB,Real.exp_pos _,?_,le_max_left _ _,rfl⟩
    rw [one_div,Real.log_inv]
    unfold δ
    rw [Real.log_exp,neg_neg]
  choose u v wu wv hu hv using fun y => family_windows (hs y) H hn rfl
  have hr (i) : (G.commonDenom:ℝ) * levelRate hn G i = stateRadius A i := by
    have hK : (0:ℝ) < G.commonDenom := by exact_mod_cast G.commonDenom_pos
    unfold levelRate
    rw [mul_div_cancel₀ _ hK.ne']
  refine ⟨⟨fun y => column A (u y) (δ y) (L y) (t y),
    fun y => column A (v y) (δ y) (L y) 0,matrixDegree_lt A,
    column_profile δ L t t u hs ht wu (fun y => ⟨(hs y).tp.le,le_rfl⟩),
    column_profile δ L t (fun _ => 0) v hs ht wv (fun y => ⟨le_rfl,(hs y).tp.le⟩),?_,?_⟩⟩
  · intro i p hp q _
    exact ⟨0,Eventually.of_forall fun y => upper_trial (hs y) G (wu y) hr i p (hu y i p hp) q⟩
  intro i a ha keep q _
  exact ⟨_,Eventually.of_forall fun y =>
    lower_trial (hs y) G (wv y) hr i (S.tribunePolicy.val a) keep (hv y i a ha) q⟩

theorem uniform_growth :
    let S := fineSolution hn G.toIntGame
    let A := fineMatrix hn G.toIntGame
    UniformOrder G S.despotPolicy S.tribunePolicy (levelRate hn G) (matrixDegree A) := by
  obtain ⟨w⟩ := trials_exist G hn
  obtain ⟨c⟩ := coefficients_of_trials w
  exact uniform_of_coefficients hn G c

end EntropyGames.Growth
