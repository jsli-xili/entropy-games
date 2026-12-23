import Automata.Weights
import AppendixTrials

/-! Three terminal columns suffice at the record level. The two ordinary
    outputs are s and t. The third is the marked contribution s times the
    input charge. The three columns share transitions and initial weights. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

open AppendixTrials

structure System (Q A : Type) extends Weights Q A where
  marked : Q → ℚ
  markedOK : ∀ i, Coeff (marked i)

variable (D : System Q A)

def forward (f : Q → ℚ) : List A → Q → ℚ
  | [], i => f i
  | a::w, i => ∑ j, D.step a i j * forward f w j

def eval (w : List A) (f : Q → ℚ) := ∑ i, D.initial i * forward D f w i

theorem eval_add (w : List A) (f g : Q → ℚ) :
    eval D w (fun i => f i + g i) = eval D w f + eval D w g := by
  have he (i : Q) :
      forward D (fun j => f j + g j) w i = forward D f w i + forward D g w i := by
    induction w generalizing i with
    | nil => rfl
    | cons a v ih => simp only [forward,ih,mul_add,Finset.sum_add_distrib]
  simp only [eval,he,mul_add,Finset.sum_add_distrib]

theorem eval_mul (w : List A) (f : Q → ℚ) (c : ℚ) :
    eval D w (fun i => f i * c) = eval D w f * c := by
  have he (i : Q) :
      forward D (fun j => f j * c) w i = forward D f w i * c := by
    induction w generalizing i with
    | nil => rfl
    | cons a v ih => simp only [forward,ih,Finset.sum_mul,mul_assoc]
  simp only [eval,he,Finset.sum_mul,mul_assoc]

theorem eval_zero (w : List A) : eval D w (fun _ => 0) = 0 := by
  simpa using eval_mul D w D.marked 0

def s (w : List A) := eval D w (D.out true)
def t (w : List A) := eval D w (D.out false)
def u (w : List A) := eval D w D.marked

def Matches (w : List A) (r : Record) :=
  (s D w : ℝ) = (weights r.2).1 ∧
  (t D w : ℝ) = (weights r.2).2 ∧
  (u D w : ℝ) = charge r.1 * (weights r.2).1

def Blank (w : List A) := s D w = 0 ∧ t D w = 0 ∧ u D w = 0

structure Correct (allowed : Record → Prop) : Prop where
  sound : ∀ w, Blank D w ∨ ∃ r, allowed r ∧ Matches D w r
  complete : ∀ r, allowed r → ∃ w, Matches D w r

theorem weight_pos (l : List (ℕ × ℕ)) : 0 < (weights l).2 := by
  obtain ⟨hs,ht⟩ := weight_ratio l
  have hp : 0 < penalty l := by rcases record_gap l with h|h <;> linarith [h.2]
  rw [ht];exact mul_pos hp hs

def strictW : Weights Q A where
  initial := D.initial
  step := D.step
  out b i := D.out b i * (if b then 9 else 2)
  iniOK := D.iniOK
  stepOK := D.stepOK
  outOK b i := by
    apply (D.outOK b i).mul
    cases b
    · exact ⟨by norm_num,0,2,by norm_num⟩
    · exact ⟨by norm_num,0,9,by norm_num⟩

theorem strict_output (w : List A) (b : Bool) :
    value (strictW D) b w = eval D w (D.out b) * (if b then 9 else 2) := by
  rw [← eval_mul]
  have he (i : Q) : col (strictW D) b w i =
      forward D (fun j => D.out b j * (if b then 9 else 2)) w i := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih => rw [col,forward]; simp only [ih];rfl
  unfold value eval
  simp only [he]
  rfl

end TrialMachine
