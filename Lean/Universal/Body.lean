import Universal.Guess
import Universal.Tail
import Universal.Primitive

/-! The exit action of the guessing row alters register three. The
    evaluator is correct for every initial value of that register. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
variable {r e pc : ℕ} {L : Rows}

def capacity (p : Block) := max 3 (high p)

def body (p : Block) :=
  let b := (lastRows (capacity p)).length
  asm p b b

def fixed (p : Block) := lastRows (capacity p) ++ (body p).rows

def base (p : Block) :=
  fixed p ++ [guess ((fixed p).length+1) (body p).start]

variable {p : Block} {P : Test}

theorem body_spec (hp : Evaluates p P) (hl : Contains L 0 (fixed p)) (s : Store) :
    H (capacity p) L e (body p).start s ↔ P (s 1,s 0,s 2) := by
  obtain ⟨t,ht,he⟩ := hp s
  unfold fixed at hl
  have h := hl.right
  rw [Nat.zero_add] at h
  have hv : high p ≤ capacity p := le_max_right _ _
  have hz : 3 ≤ capacity p := le_max_left _ _
  exact (translate ht hv _ _ h).trans ((last_spec hz hl.left t).trans he)

theorem base_spec (hp : Evaluates p P) (hl : Contains L 0 (base p)) (s : Store) :
    H (capacity p) L e (base p).length s ↔ ∃ k, P (s 1,s 0,s 2+k) := by
  unfold base at hl ⊢
  have h := hl.right.head
  rw [Nat.zero_add] at h
  rw [List.length_append,List.length_singleton,guess_iff (r:=capacity p) (e:=e) h (le_max_left _ _) s]
  apply exists_congr
  intro k
  rw [body_spec hp hl.left]
  simp [up,addInput]

end CounterCompiler
