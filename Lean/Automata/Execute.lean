import Automata.Transition
import Automata.Fresh

/-! One fresh start, one waiting state and two absorbing decisions.
    The waiting state returns to the initial distribution at a delimiter. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

open Sum
variable (W : Weights Q A) (h : Small W)

def initialDist : State Q → ℚ
  | inl i => fill W.initial i
  | inr _ => 0

theorem initial_sum : ∑ x, initialDist W x = 1 := by
  simp [Fintype.sum_sum_type,initialDist,fill]

theorem initial_ok (hs : Small W) (x : State Q) : Coeff (initialDist W x) := by
  cases x with
  | inl i => exact fill_ok W.iniOK hs.initial i
  | inr _ => exact Coeff.zero

def runPFA : PFA (Option (State Q)) (Option A) :=
  fresh (core W h) (initialDist W) (initial_ok W h) (initial_sum W)

theorem run_dyadic [Fintype A] : Dyadic (runPFA W h) :=
  fresh_grid _ _ _ _ (fun a x y => (next_ok W h a x y).2)

def live (q : Option Q) (w : List (Option A)) := prob (core W h) (inl q) w

theorem from_initial (w : List (Option A)) :
    accept (runPFA W h) w = ∑ q, fill W.initial q * live W h q w := by
  have h0 : ∑ x, initialDist W x * prob (core W h) x [] = 0 := by
    simp [Fintype.sum_sum_type,initialDist,prob,core]
  rw [runPFA,fresh_accept _ _ _ _ h0,Fintype.sum_sum_type]
  simp [initialDist,live]

theorem absorbed (b : Bool) (w : List (Option A)) :
    prob (core W h) (inr b) w = if b then 1 else 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [core_step,Fintype.sum_sum_type]
    simp [next,ite_mul,ih]

theorem wait_letter (a : A) (w : List (Option A)) :
    live W h none (some a::w) = live W h none w := by
  unfold live
  rw [core_step,Fintype.sum_sum_type]
  simp [next]

theorem live_letter (a : A) (i : Q) (w : List (Option A)) :
    live W h (some i) (some a::w) =
      ∑ q, fill (W.step a i) q * live W h q w := by
  unfold live
  rw [core_step,Fintype.sum_sum_type]
  simp [next]

theorem wait_end (w : List (Option A)) :
    live W h none (none::w) = accept (runPFA W h) w := by
  rw [from_initial]
  unfold live
  rw [core_step,Fintype.sum_sum_type]
  simp [next]

theorem live_end (i : Q) (w : List (Option A)) :
    live W h (some i) (none::w) =
      W.out true i + (1 - (W.out true i + W.out false i))*accept (runPFA W h) w := by
  rw [from_initial]
  unfold live
  rw [core_step,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [next,absorbed,Bool.false_eq_true,↓reduceIte,Finset.mul_sum,mul_assoc]
  ring

theorem incomplete (v : List A) (q : Option Q) : live W h q (v.map some) = 0 := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons]
    cases q with
    | none => rw [wait_letter,ih]
    | some i => simp [live_letter,ih]

theorem no_delimiter (v : List A) : accept (runPFA W h) (v.map some) = 0 := by
  simp [from_initial,incomplete]

end TrialMachine
