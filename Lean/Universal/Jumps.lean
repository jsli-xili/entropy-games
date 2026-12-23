import Universal.Rows

/-! Exact halting equations for all instruction rows except the guess loop. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
variable {r e pc : ℕ} {L : Rows}

def jump (r : ℕ) (L : Rows) (e : ℕ) (s : Store) (d : Item) :=
  goOn (bank r L e) (cut r s) (finite L.length d.2.2) (command r d)

theorem jump_pair (r e : ℕ) (s : Store) {x y : Item} (h : At L pc [x,y]) :
    H r L e pc s ↔ jump r L e s x ∨ jump r L e s y := by
  obtain ⟨hh,he⟩ := at_spec h r e
  rw [H,unfold_halts]
  constructor
  · rintro (⟨hc,_⟩|⟨a,ha⟩)
    · rw [hh] at hc;contradiction
    rw [(he a).1,(he a).2] at ha
    fin_cases a
    · exact .inl ha
    · exact .inr ha
  · rintro (hx|hy)
    · refine .inr ⟨0,?_⟩
      rw [(he 0).1,(he 0).2];exact hx
    · refine .inr ⟨1,?_⟩
      rw [(he 1).1,(he 1).2];exact hy

def incr (i t : ℕ) : Item := (1,i,t)
def check (i t : ℕ) : Item := (3,i,t)
def branch (i yes no : ℕ) : Row := [check i yes,(2,i,no)]
def plusRow (i t : ℕ) : Row := [incr i t,incr i t]
def guardRow (i t : ℕ) : Row := [check i t,check i t]

theorem plus_eq (e : ℕ) (s : Store) {i t : ℕ} (h : At L pc (plusRow i t)) (hi : i ≤ r) :
    H r L e pc s ↔ H r L e t (up s i) := by
  rw [jump_pair r e s h,or_self]
  change halts (bank r L e) (finite _ t) (up (cut r s) (finite r i)) ↔ _
  rw [cut_up _ _ hi];rfl

theorem guard_eq (e : ℕ) (s : Store) {i t : ℕ} (h : At L pc (guardRow i t)) (hi : i ≤ r) :
    H r L e pc s ↔ s i = 0 ∧ H r L e t s := by
  rw [jump_pair r e s h,or_self]
  change cut r s (finite r i) = 0 ∧ H r L e t s ↔ _
  rw [cut_val _ _ hi]

theorem branch_eq (e : ℕ) (s : Store) {i t u : ℕ}
    (h : At L pc (branch i t u)) (hi : i ≤ r) :
    H r L e pc s ↔ (s i = 0 ∧ H r L e t s) ∨ (0 < s i ∧ H r L e u (down s i)) := by
  rw [jump_pair r e s h]
  change (cut r s (finite r i) = 0 ∧ H r L e t s) ∨
    (0 < cut r s (finite r i) ∧
      halts (bank r L e) (finite _ u) (down (cut r s) (finite r i))) ↔ _
  rw [cut_down _ _ hi,cut_val _ _ hi];rfl

theorem terminal (r : ℕ) (L : Rows) (e : ℕ) (s : Store) (hs : ∀ j ≤ r, s j = 0) :
    H r L e 0 s := by
  have he : cut r s = 0 := funext fun i => hs i.val (Nat.le_of_lt_succ i.isLt)
  rw [H,he]
  refine ⟨_,.stop ?_⟩
  change [true].getD (finite L.length 0).val false = true
  simp [finite]

end CounterCompiler
