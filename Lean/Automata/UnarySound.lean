import Automata.Unary

/-! The input phase is the only phase incrementing the mark count.
    The simulated program may itself carry flags, which no longer
    affect the number of input units. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

variable (i : I)

def meaning : Option (Option X) → (I → ℕ) → ℕ → Prop
  | none, c, n => 0 < n ∧ halts M M.start (addInput i c n)
  | some none, c, n => halts M M.start (addInput i c n)
  | some (some x), c, n => n = 0 ∧ halts M x c

theorem body_here (y : Option X) (c : I → ℕ) (h : halts M (y.getD M.start) c) :
    meaning M i (some y) c 0 := by
  cases y with
  | none => rw [meaning,addInput_zero];exact h
  | some x => exact ⟨rfl,h⟩

theorem copy_back {p : Option (Option X)} {c : I → ℕ} {n : ℕ} (h : Runs (unary M i) p c n) :
    meaning M i p c n := by
  induction h with
  | @stop p hh =>
    cases p with
    | none => exact (Bool.false_ne_true hh).elim
    | some y => exact body_here M i y 0 ⟨0,.stop hh⟩
  | @plus p c n a j b ha _ ih =>
    cases p with
    | none =>
      change Cmd.plus i true = Cmd.plus j b at ha
      cases ha
      rw [meaning]
      simp only [↓reduceIte,addInput_succ]
      exact ⟨Nat.succ_pos _,ih⟩
    | some y =>
      cases a with
      | none =>
        cases y with
        | none =>
          change Cmd.plus i true = Cmd.plus j b at ha
          cases ha
          rw [meaning]
          simp only [↓reduceIte,addInput_succ]
          exact ih
        | some x => contradiction
      | some a =>
        change plain (M.cmd (y.getD M.start) a) = Cmd.plus j b at ha
        change n = 0 ∧ halts M (M.target (y.getD M.start) a) (up c j) at ih
        obtain ⟨rfl,k,hk⟩ := ih
        cases he : M.cmd (y.getD M.start) a with
        | plus z f =>
          rw [he] at ha
          change Cmd.plus z false = Cmd.plus j b at ha
          cases ha
          exact body_here M i y c ⟨_,.plus he hk⟩
        | _ => rw [he] at ha;contradiction
  | @minus p c n a j ha hc _ ih =>
    rcases p with _|y
    · contradiction
    cases a with
    | none => cases y <;> contradiction
    | some a =>
      change plain (M.cmd (y.getD M.start) a) = Cmd.minus j at ha
      have he : M.cmd (y.getD M.start) a = .minus j := by
        cases he : M.cmd (y.getD M.start) a <;> rw [he] at ha <;>
          first | exact ha | contradiction
      change n = 0 ∧ halts M (M.target (y.getD M.start) a) (down c j) at ih
      obtain ⟨rfl,k,hk⟩ := ih
      exact body_here M i y c ⟨k,.minus he hc hk⟩
  | @test p c n a j ha hc _ ih =>
    rcases p with _|y
    · contradiction
    cases a with
    | none => cases y <;> contradiction
    | some a =>
      change plain (M.cmd (y.getD M.start) a) = Cmd.test j at ha
      have he : M.cmd (y.getD M.start) a = .test j := by
        cases he : M.cmd (y.getD M.start) a <;> rw [he] at ha <;>
          first | exact ha | contradiction
      change n = 0 ∧ halts M (M.target (y.getD M.start) a) c at ih
      obtain ⟨rfl,k,hk⟩ := ih
      exact body_here M i y c ⟨k,.test he hc hk⟩

theorem input_exact (n : ℕ) : accepts (unary M i) n ↔ acceptsInput M i n :=
  ⟨fun h => copy_back M i h,input_forward M i⟩

end TrialMachine
