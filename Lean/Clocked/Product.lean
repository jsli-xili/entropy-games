import Clocked.Schedule

/-! Product with the timer. The stochastic component is fixed once
    and for all and sees the word emitted by the timer. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {Q A B : Type} [Fintype Q] (P : PFA Q (Option A)) (D : Driver A B) (x : ℕ)

def tick (t : Time x) (a : Option B) :=
  stepTime x (reload D (decide (0 < t.val)) a) t

def timed : PFA (Q × Time x) (Option B) where
  start := (P.start,full x)
  final q := P.final q.1
  mat a := Matrix.of fun i j =>
    if j.2 = tick D x i.2 a then
      P.mat (sendAt D (decide (0 < i.2.val)) a) i.1 j.1 else 0
  nonneg := by
    intro a i j
    simp only [Matrix.of_apply]
    split; exact P.nonneg _ _ _; exact le_rfl
  stochastic := by
    intro a i
    simp [Fintype.sum_prod_type,P.stochastic]

theorem timed_sum (a : Option B) (q : Q) (t : Time x) (g : Q × Time x → ℚ) :
    (∑ j, (timed P D x).mat a (q,t) j * g j) =
      ∑ j, P.mat (sendAt D (decide (0 < t.val)) a) q j * g (j,tick D x t a) := by
  simp [Fintype.sum_prod_type,timed,ite_mul]

theorem timed_prob (w : List (Option B)) (q : Q) (t : Time x) :
    prob (timed P D x) (q,t) w = prob P q (out D x t w) := by
  induction w generalizing q t with
  | nil => rfl
  | cons a w ih =>
    rw [prob,timed_sum,out,prob]
    simp only [ih,tick]

theorem timed_accept (w : List (Option B)) :
    accept (timed P D x) w = accept P (out D x (full x) w) :=
  timed_prob P D x w _ _

end Clocked
