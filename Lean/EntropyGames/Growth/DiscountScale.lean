import EntropyGames.Growth.OrderGap

/-! One unit t of error per component. The margin between consecutive degrees is 6nt. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}

structure Scale (n b : ℕ) (δ B L t : ℝ) : Prop where
  n1 : 1 ≤ (n : ℝ)
  B1 : 1 ≤ B
  expB : Real.exp B = 2 * 2^b
  pos : 0 < δ
  log : L = Real.log (1 / δ)
  large : 200 * (n:ℝ)^2 * B ≤ t
  step : L = 6 * n * t

variable {b : ℕ} {δ B L t : ℝ} {A : Fin n → Fin n → ℕ} {x : Fin n → ℝ}

namespace Scale
variable (h : Scale n b δ B L t)
include h

theorem nB : (n:ℝ) * B ≤ t / 200 := by
  have h₁ := h.n1
  have h₂ := h.B1
  nlinarith [h.large, mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (n:ℝ)*B by
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith))]

theorem small : 200 ≤ t ∧ B ≤ t / 200 ∧ (n:ℝ) ≤ t / 200 := by
  have h₁ := h.n1
  have h₂ := h.B1
  have hh := h.nB
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem length : 6*t ≤ L := by nlinarith [h.step,h.n1,h.small.1]
theorem Lpos : 0 < L := by linarith [h.length,h.small.1]
theorem np : 0 < (n:ℝ) := by linarith [h.n1]
theorem tp : 0 < t := by linarith [h.small.1]

theorem logL : Real.log L ≤ t / 2 := by
  have hn := h.np
  have ht := h.tp
  have hl := Real.log_le_sub_one_of_pos (show 0 < t/4 by positivity)
  have hr := Real.log_le_sub_one_of_pos (show 0 < 24*(n:ℝ) by positivity)
  rw [show L = (t/4)*(24*n) by rw [h.step]; ring,Real.log_mul (by positivity) (by positivity)]
  linarith [h.small.2.2]

theorem expL : Real.exp (-L) = δ := by
  rw [h.log,one_div,Real.log_inv,neg_neg,Real.exp_log h.pos]

theorem mass : (n:ℝ) ≤ Real.exp (t/200) :=
  (h.small.2.2.trans (by linarith [Real.add_one_le_exp (t/200)]))

theorem rate (hA : RowBound A (2^b)) (i : Fin n) : stateRadius A i ≤ Real.exp B := by
  have hh := (radius_data A hA i).2.1
  push_cast at hh
  rw [h.expB]
  linarith [show (0:ℝ) ≤ 2^b by positivity]

theorem separated (hA : RowBound A (2^b)) (i j : Fin n)
    (hlt : blockRadius A j < stateRadius A i) :
    Real.exp (-(t/10)) ≤ stateRadius A i - blockRadius A j := by
  have hgap := distinct_bins A hA i _ (restrict_bound A hA j)
    j (by rw [block_rate]; exact hlt.ne')
  rw [block_rate,← mul_sub,abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hlt))] at hgap
  have hs : (2:ℝ)^precision n b ≤ Real.exp (t/10) := by
    rw [power_precision,← h.expB,← Real.exp_nat_mul]
    have he : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
    refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    push_cast
    linarith [h.large,h.small.1]
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact hgap.trans (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hlt.le))

end Scale

structure Equilibrium (A : Fin n → Fin n → ℕ) (x : Fin n → ℝ) (b : ℕ) (δ B : ℝ) : Prop where
  rows : RowBound A (2^b)
  live : ∀ i, ∃ j, 0 < A i j
  box : ∀ i, 0 ≤ x i ∧ x i ≤ B
  balance : ∀ i, ∑ j, tiltedEntry A x δ i j = Real.exp (x i)

theorem path_bound (h : Scale n b δ B L t) (e : Equilibrium A x b δ B)
    {i j : Fin n} (p : Reachable (arc A) i j) : x j ≤ x i + δ * (t/50) := by
  have hd := h.pos
  have ht := h.tp
  have edge (a c : Fin n) (ha : arc A a c) : x c - x a ≤ δ * (2*B) := by
    have hw : (1:ℝ) ≤ A a c := by exact_mod_cast (show 1 ≤ A a c from ha)
    have hle := Finset.single_le_sum (fun k _ => tilted_nonneg A x δ a k) (Finset.mem_univ c)
    rw [e.balance,tiltedEntry] at hle
    have hex := (mul_le_mul_of_nonneg_right hw
      (Real.exp_pos (((1-δ)*x c-(1-δ)*x a)/δ)).le).trans hle
    rw [one_mul] at hex
    rw [Real.exp_le_exp,div_le_iff₀ hd] at hex
    linarith [mul_le_mul_of_nonneg_left (show x c ≤ 2*B by linarith [(e.box c).2,h.B1]) hd.le]
  have hh := reachablePotential x _ (mul_nonneg hd.le (show 0 ≤ 2*B by linarith [h.B1])) edge p
  rw [Fintype.card_fin] at hh
  have hm : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hb : 0 ≤ B := by linarith [h.B1]
  have hl := mul_le_mul_of_nonneg_right hm hb
  linarith [mul_le_mul_of_nonneg_left hl hd.le,mul_le_mul_of_nonneg_left h.nB hd.le,
    mul_pos hd ht]

end EntropyGames.Growth
