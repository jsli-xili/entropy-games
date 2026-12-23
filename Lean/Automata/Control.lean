import Automata.Program

/-! A finite controller checks syntax and emits a finite list of operations
    at each transition. Its state is carried in the product automaton.
    All three outputs vanish on words rejected by the syntax test. -/
namespace TrialMachine
open AppendixTrials
open Sum
set_option autoImplicit false
variable {K : Type} [Fintype K] [DecidableEq K]
variable {X A : Type}

structure Control (K X A : Type) where
  slots : List K
  cover : ∀ i, i ∈ slots
  start : X
  step : X → A → X
  label : X → A → List (Event K)
  terminal : X → Bool

variable (C : Control K X A)

def endAt (x : X) : List A → X
  | [] => x
  | a::w => endAt (C.step x a) w

def labels (x : X) : List A → List (Event K)
  | [] => []
  | a::w => C.label x a ++ labels (C.step x a) w

def prelude := C.slots.map Event.openSlot
def record (w : List A) := result (prelude C) (labels C C.start w)
def syntaxOK (w : List A) := C.terminal (endAt C C.start w) = true
def records (r : Record) := ∃ w, syntaxOK C w ∧ record C w = r

variable [DecidableEq X]

def terminalCol (o : Port) (u : X × Phase K) : ℚ :=
  if C.terminal u.1 then finish o u.2 else 0

omit [Fintype K] [DecidableEq K] [DecidableEq X] in
theorem terminal_ok (o : Port) (u : X × Phase K) : Coeff (terminalCol C o u) := by
  unfold terminalCol finish
  split_ifs <;> first | exact Coeff.zero | exact Coeff.one

def system : System (X × Phase K) A where
  initial u := spot C.start u.1 * seeds (prelude C) u.2
  step a u v := spot (C.step u.1 a) v.1 * emit (C.label u.1 a) u.2 v.2
  out b := terminalCol C (some b)
  marked := terminalCol C none
  iniOK _ := (spot_ok _ _).mul (seeds_ok _ _)
  stepOK _ _ _ := (spot_ok _ _).mul (emit_ok _ _ _)
  outOK _ := terminal_ok _ _
  markedOK := terminal_ok _ _

variable [Fintype X]

theorem point_sum (x : X) (g : Phase K → ℚ) (f : X × Phase K → ℚ) :
    (∑ u : X × Phase K, spot x u.1 * g u.2 * f u) = ∑ j, g j * f (x,j) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum]
  exact spot_sum x (fun y => ∑ j, g j * f (y,j))

theorem forward_label (o : Port) (w : List A) (x : X) (i : Phase K) :
    forward (system C) (terminalCol C o) w (x,i) =
      if C.terminal (endAt C x w) then readEvents (labels C x w) o i else 0 := by
  induction w generalizing x i with
  | nil => rfl
  | cons a w ih =>
    rw [forward,endAt,labels]
    change (∑ u : X × Phase K, spot (C.step x a) u.1 * emit (C.label x a) i u.2 *
        forward (system C) (terminalCol C o) w u) = _
    rw [point_sum]
    simp only [ih]
    split <;> simp [read_append]

theorem system_eval (o : Port) (w : List A) :
    eval (system C) w (terminalCol C o) =
      if C.terminal (endAt C C.start w) then startEval (prelude C) (labels C C.start w) o else 0 := by
  unfold eval
  change (∑ u : X × Phase K, spot C.start u.1 * seeds (prelude C) u.2 *
      forward (system C) (terminalCol C o) w u) = _
  rw [point_sum]
  simp only [forward_label]
  split <;> simp [startEval]

theorem valid_outputs {w : List A} (h : syntaxOK C w) :
    Matches (system C) w (record C w) := by
  have hv (o : Port) : eval (system C) w (terminalCol C o) =
      startEval (prelude C) (labels C C.start w) o := by
    unfold syntaxOK at h
    rw [system_eval,ite_eq_left h]
  change ((eval (system C) w (terminalCol C (some true)):ℚ):ℝ) = _ ∧
    ((eval (system C) w (terminalCol C (some false)):ℚ):ℝ) = _ ∧
    ((eval (system C) w (terminalCol C none):ℚ):ℝ) = _
  rw [hv,hv,hv]
  exact start_formula C.slots C.cover _

theorem invalid_outputs {w : List A} (h : ¬syntaxOK C w) :
    Blank (system C) w := by
  have hv (o : Port) : eval (system C) w (terminalCol C o) = 0 := by
    unfold syntaxOK at h
    rw [system_eval,ite_eq_right h]
  exact ⟨hv _,hv _,hv _⟩

theorem system_correct : Correct (system C) (records C) := by
  constructor
  · intro w
    by_cases h : syntaxOK C w
    · exact .inr ⟨_,⟨w,h,rfl⟩,valid_outputs C h⟩
    exact .inl (invalid_outputs C h)
  · rintro _ ⟨w,h,rfl⟩
    exact ⟨w,valid_outputs C h⟩

end TrialMachine
