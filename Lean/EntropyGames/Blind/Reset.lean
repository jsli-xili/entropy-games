import EntropyGames.Blind.Decision
import Mathlib.Analysis.SpecificLimits.Normed

/-! The rational intermediate reduction adds an absorbing inactive state.
    A word is read from left to right, including the empty ordinary word. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

structure PFA (Q A : Type) [Fintype Q] where
  mat : A → Matrix Q Q ℚ
  nonneg : ∀ a i j, 0 ≤ mat a i j
  stochastic : ∀ a i, ∑ j, mat a i j = 1
  start : Q
  final : Q → Bool

variable (P : PFA Q A)

def prob (i : Q) : List A → ℚ
  | [] => if P.final i then 1 else 0
  | a::w => ∑ j, P.mat a i j * prob j w

omit [DecidableEq Q] in
theorem prob_unit (i : Q) (w : List A) : 0 ≤ prob P i w ∧ prob P i w ≤ 1 := by
  induction w generalizing i with
  | nil => simp [prob]; split <;> simp
  | cons a w ih =>
    rw [prob]
    refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (P.nonneg a i j) (ih j).1,?_⟩
    refine le_trans ?_ (P.stochastic a i).le
    exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (P.nonneg a i j) (ih j).2

def accept (w : List A) := prob P P.start w

inductive Mode
  | amplify
  | deposit
  deriving DecidableEq

def gain : Mode → ℚ
  | .amplify => 5/4
  | .deposit => 1

def surplus : Mode → ℚ
  | .amplify => 0
  | .deposit => 1/4

variable (m : Mode)

/-- None in the alphabet denotes reset. None in the state space is inactive. -/
def transition : Option A → Option Q → Option Q → ℚ
  | _, none, none => 2
  | _, none, some _ => 0
  | some _, some _, none => 0
  | some a, some i, some j => 2 * P.mat a i j
  | none, some i, none => if P.final i then 2 * surplus m else 2
  | none, some i, some j => if P.final i && decide (j = P.start) then 2 * gain m else 0

def resetGame : Arena (Option Q) (Option A) where
  mat a := Matrix.of (transition P m a)
  nonneg := by
    intro a i j
    simp only [Matrix.of_apply]
    cases i with
    | none => cases a <;> cases j <;> norm_num [transition]
    | some i =>
      cases a with
      | none => cases j <;> cases m <;> cases hf : P.final i <;>
          simp [transition,hf,surplus,gain] <;> split <;> norm_num
      | some a =>
        cases j with
        | none => simp [transition]
        | some j => simpa [transition] using mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (P.nonneg a i j)
  live := by
    intro a i
    cases i with
    | none => exact ⟨none,by cases a <;> norm_num [transition]⟩
    | some i =>
      cases a with
      | none =>
        cases hf : P.final i
        · exact ⟨none,by norm_num [transition,hf]⟩
        exact ⟨some P.start,by cases m <;> norm_num [transition,hf,gain]⟩
      | some a =>
        have h : ∃ j, 0 < P.mat a i j := by
          by_contra! hx
          have he := Finset.sum_nonpos (s:=Finset.univ) (fun j _ => hx j)
          linarith [P.stochastic a i]
        obtain ⟨j,hj⟩ := h
        exact ⟨some j,by simpa [transition] using mul_pos (by norm_num : (0:ℚ) < 2) hj⟩

def V (g : Option Q → ℚ) (i : Option Q) (w : List (Option A)) :=
  (∑ j, product (resetGame P m) w i j * g j) / 2^w.length

@[simp] theorem V_nil (g : Option Q → ℚ) (i : Option Q) : V P m g i [] = g i := by
  simp [V,product,Matrix.one_apply]

theorem V_step (g : Option Q → ℚ) (i : Option Q) (a : Option A) (w : List (Option A)) :
    V P m g i (a::w) = (∑ j, transition P m a i j * V P m g j w) / 2 := by
  have he j : product (resetGame P m) (a::w) i j =
      ∑ k, transition P m a i k * product (resetGame P m) w k j := by
    simp [product,Matrix.mul_apply,resetGame]
  unfold V
  simp only [he,Finset.sum_mul,List.length_cons,pow_succ,div_eq_mul_inv,
    Finset.mul_sum,mul_assoc,mul_inv_rev]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

end EntropyGames.Blind
