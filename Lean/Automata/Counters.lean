import Automata.Balance

/-! A finite controller for a counter program. A successful run starts and
    finishes at zero. Its input size counts the designated increments.
    Subtraction is enabled only at a positive natural counter. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

inductive Cmd (I : Type)
  | plus (i : I) (count : Bool)
  | minus (i : I)
  | test (i : I)
  | block

structure Machine (I X A : Type) where
  counters : List I
  covers : ∀ i, i ∈ counters
  start : X
  cmd : X → A → Cmd I
  target : X → A → X
  halt : X → Bool

def up (c : I → ℕ) (i : I) := Function.update c i (c i + 1)
def down (c : I → ℕ) (i : I) := Function.update c i (c i - 1)

inductive Runs (M : Machine I X A) : X → (I → ℕ) → ℕ → Prop
  | stop {x} : M.halt x = true → Runs M x 0 0
  | plus {x c n a i b} : M.cmd x a = .plus i b →
      Runs M (M.target x a) (up c i) n → Runs M x c (if b then n+1 else n)
  | minus {x c n a i} : M.cmd x a = .minus i → 0 < c i →
      Runs M (M.target x a) (down c i) n → Runs M x c n
  | test {x c n a i} : M.cmd x a = .test i → c i = 0 →
      Runs M (M.target x a) c n → Runs M x c n

variable (M : Machine I X A)
def accepts (n : ℕ) := Runs M M.start 0 n

abbrev PC (I X : Type) := Option (X ⊕ (X × I × Bool))
abbrev normal (x : X) : PC I X := some (.inl x)
abbrev phase (x : X) (i : I) (b : Bool) : PC I X := some (.inr (x,i,b))

def src (i : I) (b : Bool) : Option I := if b then none else some i
def dst (i : I) (b : Bool) : Option I := if b then some i else none

def go : PC I X → A ⊕ Bool → PC I X
  | some (.inl x), .inl a =>
    match M.cmd x a with
    | .block => none
    | .minus i => phase (M.target x a) i false
    | _ => normal (M.target x a)
  | some (.inr (x,i,b)), .inr false => phase x i b
  | some (.inr (x,i,b)), .inr true => if b then normal x else phase x i true
  | _,_ => none

def operations : PC I X → A ⊕ Bool → List (Event (Option I))
  | some (.inl x), .inl a =>
    match M.cmd x a with
    | .block => []
    | .plus i b => if b then [.input,.tick (some i) true] else [.tick (some i) true]
    | .minus i => [.tick (some i) false]
    | .test i => [.openSlot (some i)]
  | some (.inr (_,i,b)), .inr false => [.tick (src i b) false,.tick (dst i b) true]
  | some (.inr (_,i,b)), .inr true => [.openSlot (src i b)]
  | _,_ => []

def terminal : PC I X → Bool
  | some (.inl x) => M.halt x
  | _ => false

def controller : Control (Option I) (PC I X) (A ⊕ Bool) where
  slots := none :: M.counters.map some
  cover i := by cases i <;> simp [M.covers]
  start := normal M.start
  step := go M
  label := operations M
  terminal := terminal M

def embed (c : I → ℕ) : Option I → ℤ
  | none => 0
  | some i => c i

def checks (p : PC I X) (z : Option I → ℤ) (n : ℕ) (w : List (A ⊕ Bool)) :=
  (controller M).terminal (endAt (controller M) p w) = true ∧
  legal (labels (controller M) p w) z ∧ marks (labels (controller M) p w) = n

theorem reject (z : Option I → ℤ) (n : ℕ) (w : List (A ⊕ Bool)) :
    ¬ checks M none z n w := by
  have he : endAt (controller M) none w = none := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [endAt];exact ih
  intro h
  have hh := h.1
  rw [he] at hh
  exact Bool.false_ne_true hh

theorem empty (p : PC I X) (z : Option I → ℤ) (n : ℕ) :
    checks M p z n [] ↔ terminal M p = true ∧ z = 0 ∧ 0 = n := by
  unfold checks
  rw [endAt,labels,legal_nil]
  rfl

theorem check_cons (p : PC I X) (z : Option I → ℤ) (n : ℕ)
    (a : A ⊕ Bool) (w : List (A ⊕ Bool)) :
    checks M p z n (a::w) ↔
    terminal M (endAt (controller M) (go M p a) w) = true ∧
    legal (operations M p a ++ labels (controller M) (go M p a) w) z ∧
    marks (operations M p a ++ labels (controller M) (go M p a) w) = n := Iff.rfl

theorem bad_step {p : PC I X} (z : Option I → ℤ) (n : ℕ)
    {a : A ⊕ Bool} (w : List (A ⊕ Bool)) (h : go M p a = none) :
    ¬checks M p z n (a::w) := by
  rw [check_cons,h]
  have he : endAt (controller M) none w = none := by
    induction w with
    | nil => rfl
    | cons a w ih => rw [endAt];exact ih
  rw [he]
  exact fun hh => Bool.false_ne_true hh.1

end TrialMachine
