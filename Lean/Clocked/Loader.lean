import Clocked.Schedule

/-! One fixed controller loads register i. The parameter is supplied
    through forced letters, so no extra control rows depend on it. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I] (M : Machine I X A) (i : I)

def loader : Control (Option I) (PC I X) (Option (A ⊕ Bool)) where
  slots := (controller M).slots
  cover := (controller M).cover
  start := normal M.start
  step p a := a.elim p (go M p)
  label p a := a.elim [.tick (some i) true] (operations M p)
  terminal := TrialMachine.terminal M

omit [DecidableEq I] in
theorem loader_end (p : PC I X) (w : List (A ⊕ Bool)) (x : ℕ) :
    endAt (loader M i) p (List.replicate x none ++ w.map some) =
      endAt (controller M) p w := by
  induction x with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      rw [List.map_cons,endAt,endAt]
      exact ih _
  | succ x ih =>
    rw [List.replicate_succ,List.cons_append,endAt]
    exact ih

omit [DecidableEq I] in
theorem loader_labels (p : PC I X) (w : List (A ⊕ Bool)) (x : ℕ) :
    labels (loader M i) p (List.replicate x none ++ w.map some) =
      List.replicate x (.tick (some i) true) ++ labels (controller M) p w := by
  induction x with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction w generalizing p with
    | nil => rfl
    | cons a w ih =>
      rw [List.map_cons,labels,labels,ih];rfl
  | succ x ih =>
    rw [List.replicate_succ,List.cons_append,labels]
    change Event.tick (some i) true :: labels (loader M i) p _ = _
    rw [ih,List.replicate_succ,List.cons_append]

theorem load_legal (v : List (Event (Option I))) (c : I → ℕ) (x : ℕ) :
    legal (List.replicate x (.tick (some i) true) ++ v) (embed c) ↔
      legal v (embed (addInput i c x)) := by
  induction x generalizing c with
  | zero => simp [addInput]
  | succ x ih =>
    rw [List.replicate_succ,List.cons_append,legal_tick,addInput_succ]
    simp only [↓reduceIte,embed_up,ih]

theorem load_marks (v : List (Event (Option I))) (x : ℕ) :
    marks (List.replicate x (.tick (some i) true) ++ v) = marks v := by
  induction x with
  | zero => rfl
  | succ x ih => rw [List.replicate_succ,List.cons_append,marks_tick,ih]

theorem input_shift (c : I → ℕ) (n : ℕ) :
    Runs (unary M i) (unary M i).start c n ↔
    0 < n ∧ halts M M.start (addInput i c n) := by
  constructor
  · exact fun h => copy_back M i h
  · rintro ⟨hp,h⟩
    cases n with
    | zero => omega
    | succ n =>
      rw [addInput_succ] at h
      exact Runs.plus (x:=none) (c:=c) (a:=none) (i:=i) (b:=true) (n:=n) rfl
        (input_loop M i _ n h)

end Clocked
