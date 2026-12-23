import Automata.Counters

/-! Conventional positive unary input in counter i. The initial phase
    performs a positive number of marked increments. All later marks
    are erased, so the count is exactly the original unary input. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

variable (i : I)

def addInput (c : I → ℕ) (k : ℕ) : I → ℕ := Function.update c i (c i + k)
def halts (x : X) (c : I → ℕ) := ∃ k, Runs M x c k
def acceptsInput (n : ℕ) := 0 < n ∧ halts M M.start (addInput i 0 n)

def plain : Cmd I → Cmd I
  | .plus j _ => .plus j false
  | x => x

def unary : Machine I (Option (Option X)) (Option A) where
  counters := M.counters
  covers := M.covers
  start := none
  cmd
    | none, _ => .plus i true
    | some y, some a => plain (M.cmd (y.getD M.start) a)
    | some none, none => .plus i true
    | some (some _), none => .block
  target
    | none, _ => some none
    | some _, none => some none
    | some y, some a => some (some (M.target (y.getD M.start) a))
  halt
    | none => false
    | some y => M.halt (y.getD M.start)

theorem addInput_zero (c : I → ℕ) : addInput i c 0 = c := by simp [addInput]

theorem addInput_succ (c : I → ℕ) (n : ℕ) :
    addInput i c (n+1) = addInput i (up c i) n := by
  funext j
  by_cases he : j = i
  · subst j;simp [addInput,up];omega
  · simp [addInput,up,he]

theorem copy_body {x : X} {c : I → ℕ} {k : ℕ} (h : Runs M x c k)
    (y : Option X) (hy : y.getD M.start = x) :
    Runs (unary M i) (some y) c 0 := by
  induction h generalizing y with
  | stop hh =>
    apply Runs.stop
    change M.halt (y.getD M.start) = true
    rw [hy,hh]
  | @plus x c n a j b ha _ ih =>
    refine Runs.plus (a:=some a) (i:=j) (b:=false) (n:=0) ?_ ?_
    · change plain (M.cmd (y.getD M.start) a) = _
      rw [hy,ha];rfl
    · change Runs _ (some (some (M.target (y.getD M.start) a))) _ _
      rw [hy]
      exact ih _ rfl
  | @minus x c n a j ha hc _ ih =>
    refine Runs.minus (a:=some a) (i:=j) ?_ hc ?_
    · change plain (M.cmd (y.getD M.start) a) = _
      rw [hy,ha];rfl
    · change Runs _ (some (some (M.target (y.getD M.start) a))) _ _
      rw [hy]
      exact ih _ rfl
  | @test x c n a j ha hc _ ih =>
    refine Runs.test (a:=some a) (i:=j) ?_ hc ?_
    · change plain (M.cmd (y.getD M.start) a) = _
      rw [hy,ha];rfl
    · change Runs _ (some (some (M.target (y.getD M.start) a))) _ _
      rw [hy]
      exact ih _ rfl

theorem input_loop (c : I → ℕ) (n : ℕ) (h : halts M M.start (addInput i c n)) :
    Runs (unary M i) (some none) c n := by
  induction n generalizing c with
  | zero =>
    rw [addInput_zero] at h
    obtain ⟨k,hk⟩ := h
    exact copy_body M i hk none rfl
  | succ n ih =>
    rw [addInput_succ] at h
    exact Runs.plus (a:=none) (i:=i) (b:=true) (n:=n) rfl (ih _ h)

theorem input_forward {n : ℕ} (h : acceptsInput M i n) : accepts (unary M i) n := by
  obtain ⟨hp,hh⟩ := h
  cases n with
  | zero => omega
  | succ n =>
    rw [addInput_succ] at hh
    exact Runs.plus (x:=none) (c:=0) (a:=none) (i:=i) (b:=true) (n:=n) rfl
      (input_loop M i _ n hh)

end TrialMachine
