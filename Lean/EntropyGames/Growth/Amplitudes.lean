import EntropyGames.Growth.Windows

/-! The auxiliary discount supplies an approximate coefficient in each column. -/
namespace EntropyGames.Growth
open Filter
open scoped Classical
set_option autoImplicit false
variable {n b : ℕ} {δ B L t : ℝ} {A D : Fin n → Fin n → ℕ}
  {x : Fin n → ℝ} (h : Scale n b δ B L t)

noncomputable def amp (r y δ L ξ : ℝ) (q : ℕ) :=
  Real.exp (((1-δ)*y - (1-δ)*Real.log r)/δ + L/2 - q*(L-ξ))

noncomputable def column (A : Fin n → Fin n → ℕ) (x : Fin n → ℝ)
    (δ L ξ : ℝ) (i : Fin n) (q : ℕ) := amp (stateRadius A i) (x i) δ L ξ q

theorem next_column (ξ : ℝ) (i : Fin n) (q : ℕ) :
    column A x δ L ξ i (q+1) = column A x δ L ξ i q * Real.exp (-L+ξ) := by
  unfold column amp
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

variable (w : Window A x b δ B L t)
include h w
theorem log_box (i : Fin n) : 0 ≤ Real.log (stateRadius A i) ∧ Real.log (stateRadius A i) ≤ B :=
  ⟨Real.log_nonneg (w.live i), (Real.log_le_iff_le_exp (by linarith [w.live i])).mpr
    (h.rate w.bound i)⟩

theorem amp_band (i : Fin n) :
    let Y := ((1-δ)*x i - (1-δ)*Real.log (stateRadius A i))/δ
    (matrixDegree A i:ℝ)*L - 2*n*t - B ≤ Y ∧ Y ≤ (matrixDegree A i:ℝ)*L + 2*n*t + B := by
  intro Y
  have hx := w.box i
  have hr := log_box h w i
  have h₁ := mul_le_mul_of_nonneg_left (show x i - Real.log (stateRadius A i) ≤ B by
    linarith [hx.2,hr.1]) h.pos.le
  have h₂ := mul_le_mul_of_nonneg_left (show -B ≤ x i - Real.log (stateRadius A i) by
    linarith [hx.1,hr.2]) h.pos.le
  unfold Y
  rw [le_div_iff₀ h.pos,div_le_iff₀ h.pos]
  constructor <;> linarith [w.low i,w.high i]

theorem top_amp (i : Fin n) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Real.exp (t-B) ≤ column A x δ L ξ i (matrixDegree A i) := by
  unfold column amp
  rw [Real.exp_le_exp]
  linarith [(amp_band h w i).1,h.step,h.nt,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (matrixDegree A i)) hξ]

theorem bounded_amp (i : Fin n) {q : ℕ} (hd : matrixDegree A i < q) (hq : q ≤ n)
    {ξ : ℝ} (hξ : ξ ≤ t) : |column A x δ L ξ i q| ≤ Real.exp B := by
  unfold column amp
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hs : (matrixDegree A i:ℝ)+1 ≤ q := by exact_mod_cast hd
  have hl := mul_le_mul_of_nonneg_right hs h.Lpos.le
  have ht := mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg (α := ℝ) q)
  linarith [(amp_band h w i).2,h.step,mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hq) h.tp.le]

theorem lower_edge_amp (i j : Fin n) (lt : stateRadius A j < stateRadius A i) (q : ℕ) :
    amp (stateRadius A i) (x j) δ L 0 q ≤ 1 := by
  have hlog := log_gap h w.bound w.bound (w.live j) lt
  have hn : (matrixDegree A j:ℝ) ≤ n := by exact_mod_cast (matrixDegree_lt A j).le
  have hx : x j + δ*L ≤ Real.log (stateRadius A i) := by
    have he := mul_le_mul_of_nonneg_right hn h.Lpos.le
    linarith [w.high j,mul_le_mul_of_nonneg_left he h.pos.le,
      congrArg (δ * ·) h.step, mul_pos h.pos h.Lpos]
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1-δ by linarith [h.quarter])
  have h₂ := mul_le_mul_of_nonneg_right h.quarter (mul_pos h.pos h.Lpos).le
  have hq : ((1-δ)*x j - (1-δ)*Real.log (stateRadius A i))/δ ≤ -(L/2) := by
    rw [div_le_iff₀ h.pos]
    linarith [mul_pos h.pos h.Lpos]
  unfold amp
  rw [Real.exp_le_one_iff]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) h.Lpos.le]

end EntropyGames.Growth
