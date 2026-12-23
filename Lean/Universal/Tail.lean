import Universal.Assembler

/-! Every counter is cleared before halting. The preceding zero
    test is the only way to enter the cleanup block. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
variable {r e pc : ℕ} {L : Rows}

def wipe : ℕ → Block
  | 0 => clear 0
  | n+1 => wipe n ;; clear (n+1)

theorem wipe_high (n : ℕ) : high (wipe n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wipe,high,ih];simp [clear,high]

theorem wipe_exec (r : ℕ) (s : Store) :
    ∃ t, Exec (wipe r) s t ∧ ∀ j ≤ r, t j = 0 := by
  induction r with
  | zero => exact ⟨_,clear_exec s 0,fun j hj => by rw [Nat.eq_zero_of_le_zero hj];simp⟩
  | succ r ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,hv.seq (clear_exec v (r+1)),fun j hj => ?_⟩
    by_cases hj' : j = r+1
    · simp [hj']
    · simp [hj',he j (by omega)]

def lastRows (r : ℕ) : Rows :=
  let w := asm (wipe r) 0 0
  w.rows ++ [guardRow 3 w.start]

theorem last_spec (hr : 3 ≤ r) (h : Contains L 0 (lastRows r)) (s : Store) :
    H r L e (lastRows r).length s ↔ s 3 = 0 := by
  obtain ⟨t,ht,hz⟩ := wipe_exec r s
  unfold lastRows at h ⊢
  dsimp only at h ⊢
  have hl := (h.right).head
  rw [Nat.zero_add] at hl
  rw [List.length_append,List.length_singleton,guard_eq e s hl hr]
  have hdone := (translate (e:=e) ht (wipe_high r).le 0 0 h.left).mpr (terminal _ _ _ _ hz)
  exact ⟨And.left,fun hs => ⟨hs,hdone⟩⟩

end CounterCompiler
