import Automata.Weights

/-! The same power of two suffices for every row and every output pair. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable [Fintype A] (W : Weights Q A)

def load := (∑ i, W.initial i) + (∑ a, ∑ i, ∑ j, W.step a i j) +
  ∑ i, (W.out true i + W.out false i)

def width : ℕ := ⌈load W⌉₊

theorem load_bound : load W ≤ 2 ^ width W := by
  refine (Nat.le_ceil _).trans ?_
  exact_mod_cast (Nat.lt_two_pow_self (n:=width W)).le

theorem small_shrink : Small (shrink W (width W)) := by
  have hi : 0 ≤ ∑ i, W.initial i := Finset.sum_nonneg (fun i _ => (W.iniOK i).1)
  have ht (a i) : 0 ≤ ∑ j, W.step a i j := Finset.sum_nonneg fun j _ => (W.stepOK a i j).1
  have hu (a) : 0 ≤ ∑ i, ∑ j, W.step a i j := Finset.sum_nonneg fun i _ => ht a i
  have hv : 0 ≤ ∑ a, ∑ i, ∑ j, W.step a i j := Finset.sum_nonneg fun a _ => hu a
  have he (i) : 0 ≤ W.out true i + W.out false i :=
    add_nonneg (W.outOK _ i).1 (W.outOK _ i).1
  have hf : 0 ≤ ∑ i, (W.out true i + W.out false i) := Finset.sum_nonneg fun i _ => he i
  have hb := load_bound W
  unfold load at hb
  constructor
  · simp only [shrink,div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  · intro a i
    simp only [shrink,div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    have h₁ := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => ∑ j, W.step a i j)
      (fun i _ => ht a i) (Finset.mem_univ i)
    have h₂ := Finset.single_le_sum (s:=Finset.univ) (f:=fun a => ∑ i, ∑ j, W.step a i j)
      (fun a _ => hu a) (Finset.mem_univ a)
    linarith
  · intro i
    simp only [shrink]
    rw [← add_div,div_le_one (by positivity)]
    have h₁ := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => W.out true i + W.out false i) (fun i _ => he i) (Finset.mem_univ i)
    linarith

end TrialMachine
