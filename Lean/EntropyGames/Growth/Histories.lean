import EntropyGames.FullHistory
import Mathlib.Analysis.SpecificLimits.Basic

/-! From independent one-round comparisons to uniform estimates on the entire history tree.
    The upper comparison may lose a geometrically decaying factor at each round. -/
namespace EntropyGames.Growth
open FullHistory
set_option autoImplicit false

variable {D T P : Type} [Fintype D] [Fintype P]
variable (R : RatGame D T P)

def profile (rate : D → ℝ) (degree : D → ℕ) (k : ℕ) (i : D) :=
  (k : ℝ) ^ degree i * rate i ^ k

def UniformOrder (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy)
    (r : D → ℝ) (d : D → ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ i k, 1 ≤ k →
    (∀ τ, weight R (minPos R s) τ k [] i ≤ C * profile r d k i) ∧
    (∀ σ, c * profile r d k i ≤ weight R σ (maxPos R t) k [] i)

def row (p : P) (z : D → ℝ) := ∑ j, (R.weight p j : ℝ) * z j

def Above (s : R.toIntGame.DespotPolicy) (U : ℕ → D → ℝ) (N : ℕ) (H η : ℝ) :=
  ∀ k ≥ N, ∀ i, ∀ p ∈ R.nextP (s.val i),
    row R p (U k) ≤ (1 + H * η^k) * U (k+1) i

def Below (t : R.toIntGame.TribunePolicy) (L : ℕ → D → ℝ) (N : ℕ) :=
  ∀ k ≥ N, ∀ i, ∀ a ∈ R.nextT i,
    L (k+1) i ≤ row R (t.val a) (L k)

private theorem row_le (p : P) {f g : D → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a * g i) :
    row R p f ≤ a * row R p g := by
  unfold row
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (h j) (by exact_mod_cast R.weight_nonneg p j)

private theorem le_row (p : P) {f g : D → ℝ} {a : ℝ} (h : ∀ i, a * g i ≤ f i) :
    a * row R p g ≤ row R p f := by
  unfold row
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (h j) (by exact_mod_cast R.weight_nonneg p j)

noncomputable def budget (H η : ℝ) (k : ℕ) :=
  Real.exp (H * ∑ j ∈ Finset.range k, η^j)

theorem budget_step (H η : ℝ) (k : ℕ) :
    budget H η k * (1 + H * η^k) ≤ budget H η (k+1) := by
  unfold budget
  rw [Finset.sum_range_succ,mul_add H,Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [add_comm]; exact Real.add_one_le_exp _

theorem budget_le {H η : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η) (he : η < 1) (k : ℕ) :
    budget H η k ≤ Real.exp (H * (1-η)⁻¹) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hH
  rw [← one_div,le_div_iff₀ (by linarith : 0 < 1-η),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hη _)

variable {R} {s : R.toIntGame.DespotPolicy} {t : R.toIntGame.TribunePolicy}
  {U L : ℕ → D → ℝ} {H η C c : ℝ} {N : ℕ}

theorem upper_tree (h : Above R s U N H η)
    (hC : 0 ≤ C) (pos : ∀ k ≥ N, ∀ i, 0 ≤ U k i)
    (base : ∀ τ h i, weight R (minPos R s) τ N h i ≤ (C * budget H η N) * U N i)
    (k : ℕ) (hk : N ≤ k) (τ : MaxStrategy R) (past : List (D × T × P)) (i : D) :
    weight R (minPos R s) τ k past i ≤ (C * budget H η k) * U k i := by
  induction hk generalizing past i with
  | refl => exact base τ past i
  | @step k hk ih =>
    let p := τ past i (s.val i)
    rw [weight]
    change row R p.val (fun j => weight R (minPos R s) τ k
      (past ++ [(i,s.val i,p.val)]) j) ≤ _
    refine (row_le R p.val (a := C * budget H η k) (g := U k) (fun j => ih _ j)).trans ?_
    have hb : 0 ≤ budget H η k := (Real.exp_pos _).le
    refine (mul_le_mul_of_nonneg_left (h k hk i p.val p.property) (mul_nonneg hC hb)).trans ?_
    rw [← mul_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (budget_step H η k) hC) (pos _ (Nat.le.step hk) i)

theorem lower_tree (h : Below R t L N)
    (hc : 0 ≤ c)
    (base : ∀ σ hist i, c * L N i ≤ weight R σ (maxPos R t) N hist i)
    (k : ℕ) (hk : N ≤ k) (σ : MinStrategy R) (past : List (D × T × P)) (i : D) :
    c * L k i ≤ weight R σ (maxPos R t) k past i := by
  induction hk generalizing past i with
  | refl => exact base σ past i
  | @step k hk ih =>
    let a := σ past i
    rw [weight]
    change _ ≤ row R (t.val a.val) (fun j => weight R σ (maxPos R t) k
      (past ++ [(i,a.val,t.val a.val)]) j)
    exact (mul_le_mul_of_nonneg_left (h k hk i a.val a.property) hc).trans
      (le_row R (t.val a.val) (fun j => ih _ j))

end EntropyGames.Growth
