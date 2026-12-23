import EntropyGames.Growth.Amplitudes

/-! In the lower inequality a degree-zero coordinate may lose a bounded term. -/
namespace EntropyGames.Growth
open Filter
open scoped Classical
set_option autoImplicit false
variable {n b : ℕ} {δ B L t : ℝ} {A D : Fin n → Fin n → ℕ}
  {x : Fin n → ℝ} (h : Scale n b δ B L t)

variable (w : Window A x b δ B L t)
include h w

theorem upper_charge (i : Fin n) (q : ℕ) :
    Real.exp (x i) * column A x δ L t i q ≤
      stateRadius A i * (column A x δ L t i q + column A x δ L t i (q+1)) := by
  have hr := w.live i
  have hp : 0 < stateRadius A i := by linarith
  have hm := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log (stateRadius A i)-x i)) (Real.exp_pos (x i)).le
  rw [← Real.exp_add,add_sub_cancel,Real.exp_log hp] at hm
  have hn := mul_le_mul_of_nonneg_right
    (show (matrixDegree A i:ℝ) ≤ n by exact_mod_cast (matrixDegree_lt A i).le) h.Lpos.le
  have hx : x i - Real.log (stateRadius A i) ≤ δ * (((n:ℝ)+2)*L) := by
    have ht := congrArg (δ * ·) h.step
    linarith [ht,w.high i,mul_le_mul_of_nonneg_left hn h.pos.le,mul_pos h.pos h.Lpos]
  have hy := (mul_le_mul_of_nonneg_left hx (Real.exp_pos (x i)).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (w.box i).2)
      (mul_nonneg h.pos.le (mul_nonneg (by positivity) h.Lpos.le)))
  have hh : Real.exp (3*t/4) ≤ stateRadius A i * Real.exp t := by
    have hb := Real.exp_le_exp.mpr (show 3*t/4 ≤ t by linarith [h.tp])
    linarith [mul_le_mul_of_nonneg_right hr (Real.exp_pos t).le]
  have he : Real.exp (x i) ≤ stateRadius A i + stateRadius A i * Real.exp (-L+t) := by
    rw [Real.exp_add,h.expL]
    linarith [mul_le_mul_of_nonneg_left (h.tiny.trans hh) h.pos.le]
  rw [next_column]
  have hpos : 0 ≤ column A x δ L t i q := (Real.exp_pos _).le
  linarith only [mul_le_mul_of_nonneg_right he hpos]

theorem lower_charge (i : Fin n) (q : ℕ) :
    stateRadius A i * (column A x δ L 0 i q + column A x δ L 0 i (q+1)) ≤
      Real.exp (x i) * column A x δ L 0 i q + Real.exp B := by
  have hr := w.live i
  have hp : 0 < stateRadius A i := by linarith
  have hd := h.pos
  have hb : 0 ≤ column A x δ L 0 i q := (Real.exp_pos _).le
  rw [next_column,add_zero,h.expL]
  by_cases hz : matrixDegree A i = 0
  · have hl := w.low i
    rw [hz,Nat.cast_zero] at hl
    have hx : Real.log (stateRadius A i) + (-δ*L) ≤ x i := by
      linarith [congrArg (δ * ·) h.step,mul_pos hd h.Lpos]
    have hu : stateRadius A i * (-δ*L+1) ≤ Real.exp (x i) := by
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le).trans ?_
      conv_lhs => lhs; rw [← Real.exp_log hp]
      rw [← Real.exp_add,Real.exp_le_exp]
      exact hx
    have hv : stateRadius A i * (L+1) ≤ Real.exp (3*t/4) := by
      have hv' : L+1 ≤ ((n:ℝ)+2)*L := by
        linarith [h.length,h.small.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h.Lpos.le]
      have hL := h.Lpos
      have he := mul_le_mul (h.rate w.bound i) hv' (by positivity) (Real.exp_pos B).le
      rw [← mul_assoc] at he
      exact he.trans h.tiny
    have hw : column A x δ L 0 i q * (δ * Real.exp (3*t/4)) ≤ Real.exp B := by
      have hf := (amp_band h w i).2
      rw [hz,Nat.cast_zero] at hf
      unfold column amp
      conv_lhs => rhs; lhs; rw [← h.expL]
      rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      linarith [h.step,h.nt,h.tp,mul_nonneg (Nat.cast_nonneg (α := ℝ) q) h.Lpos.le]
    linarith only [hw,mul_le_mul_of_nonneg_left hu hb,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hd.le) hb]
  have hd' : (1:ℝ) ≤ matrixDegree A i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hl : Real.log (stateRadius A i) + δ ≤ x i := by
    have ht : 1 ≤ (matrixDegree A i:ℝ)*L - 2*n*t := by
      linarith [h.step,h.nt,h.small.1,mul_le_mul_of_nonneg_right hd' h.Lpos.le]
    linarith [w.low i,mul_le_mul_of_nonneg_left ht hd.le]
  have hu : stateRadius A i * (δ+1) ≤ Real.exp (x i) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le).trans ?_
    conv_lhs => lhs; rw [← Real.exp_log hp]
    rw [← Real.exp_add,Real.exp_le_exp]
    exact hl
  linarith only [mul_le_mul_of_nonneg_left hu hb,Real.exp_pos B]

end EntropyGames.Growth
