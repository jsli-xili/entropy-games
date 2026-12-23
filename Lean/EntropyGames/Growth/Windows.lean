import EntropyGames.Growth.Trials

/-! Compare arbitrary sufficiently small discounts with the order chosen by the machine. -/
namespace EntropyGames.Growth
open Filter
open scoped Classical
set_option autoImplicit false
variable {n b : ℕ} {δ B L t : ℝ} {A D : Fin n → Fin n → ℕ}
  {x : Fin n → ℝ} (h : Scale n b δ B L t)

include h
theorem Scale.nt : t ≤ (n:ℝ)*t := by nlinarith [h.n1,h.tp]

theorem Scale.quarter : δ ≤ 1 / 4 := by
  rw [← h.expL,Real.exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp L,h.length,h.small.1])

theorem Scale.tiny : Real.exp B * ((n:ℝ)+2) * L ≤ Real.exp (3*t/4) := by
  have h₁ : (n:ℝ)+2 ≤ Real.exp (t/10) := by
    linarith [h.small.1,h.small.2.2,Real.add_one_le_exp (t/10)]
  have h₂ := (Real.exp_log h.Lpos).symm.le.trans (Real.exp_le_exp.mpr h.logL)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos B).le) h₂
    h.Lpos.le (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [h.small.2.1,h.tp]

theorem log_gap (ha : RowBound A (2^b)) (hd : RowBound D (2^b))
    {i j : Fin n} (hp : 1 ≤ stateRadius A i) (lt : stateRadius A i < stateRadius D j) :
    Real.log (stateRadius A i) + δ * (((n:ℝ)+2)*L) ≤ Real.log (stateRadius D j) := by
  have hg := distinct_bins D hd j A ha i lt.ne'
  rw [← mul_sub,abs_of_pos (mul_pos (by positivity) (sub_pos.mpr lt))] at hg
  have hs : (2:ℝ)^precision n b ≤ Real.exp (t/10) := by
    rw [power_precision,← h.expB,← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_left (show (4:ℝ) ≤ Real.exp 3 by
      linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith [h.large,h.small.1]
  have hx : Real.exp (-(t/10)) ≤ stateRadius D j - stateRadius A i := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact hg.trans (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr lt.le))
  have hd' : 0 < stateRadius D j := by linarith
  have ha' : 0 < stateRadius A i := by linarith
  have hm := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log (stateRadius A i)-Real.log (stateRadius D j))) hd'.le
  conv_rhs at hm => lhs; rw [← Real.exp_log hd']
  rw [← Real.exp_add,add_sub_cancel,Real.exp_log ha'] at hm
  have hh : δ * (stateRadius D j * ((n:ℝ)+2) * L) ≤ Real.exp (-(t/10)) := by
    have h₁ := mul_le_mul_of_nonneg_right (h.rate hd j) (by positivity : 0 ≤ (n:ℝ)+2)
    have h₂ := (mul_le_mul_of_nonneg_right h₁ h.Lpos.le).trans h.tiny
    refine (mul_le_mul_of_nonneg_left h₂ h.pos.le).trans ?_
    rw [← h.expL,← Real.exp_add,Real.exp_le_exp]
    linarith [h.length,h.tp]
  apply le_of_mul_le_mul_left _ hd'
  linarith

theorem order_centre (ha : RowBound A (2^b)) (hd : RowBound D (2^b))
    {i : Fin n} (hp : 1 ≤ stateRadius A i) (le : OrderLE A D i) :
    Real.log (stateRadius A i) + δ*((matrixDegree A i:ℝ)*L) ≤
    Real.log (stateRadius D i) + δ*((matrixDegree D i:ℝ)*L) := by
  rcases le with lt | ⟨eq,hle⟩
  · have hm : (matrixDegree A i:ℝ) ≤ n := by exact_mod_cast (matrixDegree_lt A i).le
    have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm h.Lpos.le) h.pos.le
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (matrixDegree D i)) h.Lpos.le
    linarith [log_gap h ha hd hp lt,mul_nonneg h.pos.le hn,mul_pos h.pos h.Lpos]
  rw [eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) h.Lpos.le) h.pos.le)

omit h in
structure Window (A : Fin n → Fin n → ℕ) (x : Fin n → ℝ) (b : ℕ) (δ B L t : ℝ) : Prop where
  bound : RowBound A (2^b)
  live : ∀ i, 1 ≤ stateRadius A i
  box : ∀ i, 0 ≤ x i ∧ x i ≤ B
  low : ∀ i, Real.log (stateRadius A i) + δ*((matrixDegree A i:ℝ)*L - 2*n*t) ≤ x i
  high : ∀ i, x i ≤ Real.log (stateRadius A i) + δ*((matrixDegree A i:ℝ)*L + 2*n*t)

end EntropyGames.Growth
