import Automata.Weights

/-! Replace a distribution by a fresh nonaccepting initial state.
    Its row is the weighted average of the original rows on each letter. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable (P : PFA Q A) (π : Q → ℚ)

def liftEntry (a : A) : Option Q → Option Q → ℚ
  | _, none => 0
  | none, some j => ∑ i, π i * P.mat a i j
  | some i, some j => P.mat a i j

def fresh (hn : ∀ i, Coeff (π i)) (hs : ∑ i, π i = 1) :
    PFA (Option Q) A where
  mat a := Matrix.of (liftEntry P π a)
  start := none
  final i := i.elim false P.final
  nonneg := by
    intro a i j
    simp only [Matrix.of_apply]
    cases j with
    | none => exact le_rfl
    | some j =>
      cases i with
      | none => exact Finset.sum_nonneg (fun i _ => mul_nonneg (hn i).1 (P.nonneg _ _ _))
      | some i => exact P.nonneg _ _ _
  stochastic := by
    intro a i
    rw [Fintype.sum_option]
    cases i with
    | some i => simp [liftEntry,P.stochastic]
    | none =>
      simp only [Matrix.of_apply,liftEntry,zero_add]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum,P.stochastic,hs]

variable (hn : ∀ i, Coeff (π i)) (hs : ∑ i, π i = 1)

theorem fresh_grid [Fintype A] (hp : ∀ a i j, Grid (P.mat a i j)) :
    Dyadic (fresh P π hn hs) := by
  apply grid_pfa
  intro a i j
  change Grid (liftEntry P π a i j)
  cases j with
  | none => exact Grid.zero
  | some j =>
    cases i with
    | some i => exact hp _ _ _
    | none => exact Grid.sum _ (fun i => (hn i).2.mul (hp a i j))

theorem preserve (i : Q) (w : List A) :
    prob (fresh P π hn hs) (some i) w = prob P i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    rw [prob,prob,Fintype.sum_option]
    simp only [ih]
    simp [fresh,liftEntry]

theorem fresh_accept (h0 : ∑ i, π i * prob P i [] = 0) (w : List A) :
    accept (fresh P π hn hs) w = ∑ i, π i * prob P i w := by
  cases w with
  | nil => rw [h0];rfl
  | cons a w =>
    rw [accept,prob,Fintype.sum_option]
    simp only [preserve]
    simp only [fresh,Matrix.of_apply,liftEntry,zero_mul,zero_add,Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [prob,Finset.mul_sum,mul_assoc]

end TrialMachine
