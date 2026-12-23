import Automata.Execute
import Automata.Mix
import Automata.Scale

/-! Exact acceptance formula for a completed trial followed by any suffix. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable (W : Weights Q A) (h : Small W)

theorem waiting (v : List A) (w : List (Option A)) :
    live W h none (v.map some ++ none::w) = accept (runPFA W h) w := by
  induction v with
  | nil => exact wait_end W h w
  | cons a v ih => rw [List.map_cons,List.cons_append,wait_letter,ih]

theorem working (v : List A) (w : List (Option A)) (i : Q) :
    live W h (some i) (v.map some ++ none::w) =
      renew (col W true v i) (col W false v i) (accept (runPFA W h) w) := by
  induction v generalizing i with
  | nil => exact live_end W h i w
  | cons a v ih =>
    rw [List.map_cons,List.cons_append,live_letter,col,col]
    exact mix (W.step a i) _ _ _ _ (waiting W h v w) ih

theorem completed (v : List A) (w : List (Option A)) :
    accept (runPFA W h) (v.map some ++ none::w) =
      renew (value W true v) (value W false v) (accept (runPFA W h) w) := by
  rw [from_initial]
  exact mix W.initial _ _ _ _ (waiting W h v w) (working W h v w)

variable [Fintype A]

def automaton := runPFA (shrink W (width W)) (small_shrink W)
def divisor (v : List A) : ℚ := (2^width W)^(v.length+2)

theorem automaton_dyadic : Dyadic (automaton W) := run_dyadic _ _

theorem divisor_pos (v : List A) : 0 < divisor W v := by
  unfold divisor
  positivity

theorem fits (v : List A) : value W true v + value W false v ≤ divisor W v := by
  have h₁ := value_le _ (small_shrink W) v
  rw [shrink_value,shrink_value,← add_div,div_le_one (by positivity)] at h₁
  exact h₁

theorem exact_step (v : List A) (w : List (Option A)) :
    accept (automaton W) (v.map some ++ none::w) =
      renew (value W true v / divisor W v) (value W false v / divisor W v)
        (accept (automaton W) w) := by
  rw [automaton,completed,shrink_value,shrink_value]
  rfl

end TrialMachine
