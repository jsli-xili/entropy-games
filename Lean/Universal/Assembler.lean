import Universal.Jumps

/-! Blocks occupy consecutive rows. A loop head precedes its body.
    In a sequence the continuation is placed first, so both entry
    addresses are known before the preceding block is assembled. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
variable {r e pc : ℕ} {L : Rows}

def Contains (L : Rows) (b : ℕ) (p : Rows) :=
  ∀ j x, p[j]? = some x → At L (b+j+1) x

variable {b : ℕ} {p q : Rows}

theorem Contains.left (h : Contains L b (p++q)) : Contains L b p := by
  intro j x hj
  have hj' : j < p.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hj;contradiction
  exact h j x (by rw [List.getElem?_append_left hj',hj])

theorem Contains.right (h : Contains L b (p++q)) : Contains L (b+p.length) q := by
  intro j x hj
  rw [Nat.add_assoc b p.length j]
  apply h
  rw [List.getElem?_append_right (by omega)]
  simpa using hj

theorem Contains.head {x : Row} (h : Contains L b (x::p)) : At L (b+1) x :=
  h 0 x rfl

theorem Contains.tail {x : Row} (h : Contains L b (x::p)) : Contains L (b+1) p := by
  intro j y hj
  rw [show b+1+j = b+(j+1) by omega]
  exact h (j+1) y hj

theorem Contains.self (L : Rows) : Contains L 0 L := by
  intro j x hj;exact ⟨j,by omega,hj⟩

structure Piece where
  start : ℕ
  rows : Rows

def asm : Block → ℕ → ℕ → Piece
  | .skip, _, z => ⟨z,[]⟩
  | .inc i, k, z => ⟨k+1,[plusRow i z]⟩
  | .seq a b, k, z =>
    let v := asm b k z
    let u := asm a (k+v.rows.length) v.start
    ⟨u.start,v.rows ++ u.rows⟩
  | .loop i a, k, z =>
    let u := asm a (k+1) (k+1)
    ⟨k+1,branch i z u.start :: u.rows⟩

def high : Block → ℕ
  | .skip => 0
  | .inc i => i
  | .seq p q => max (high p) (high q)
  | .loop i p => max i (high p)

theorem translate {a : Block} {s t : Store} (h : Exec a s t)
    (hr : high a ≤ r) (k z : ℕ) (hl : Contains L k (asm a k z).rows) :
    H r L e (asm a k z).start s ↔ H r L e z t := by
  induction h generalizing k z with
  | skip => rfl
  | inc s i =>
    rw [asm] at hl ⊢
    exact plus_eq e s hl.head hr
  | @seq p q s t u _ _ h₁ h₂ =>
    simp only [asm] at hl ⊢
    rw [high,max_le_iff] at hr
    exact (h₁ hr.1 _ _ hl.right).trans (h₂ hr.2 _ _ hl.left)
  | @done i s p hs =>
    simp only [asm] at hl ⊢
    rw [high,max_le_iff] at hr
    rw [branch_eq e s hl.head hr.1]
    simp [hs]
  | @more i s p t u hs _ _ h₁ h₂ =>
    have ih := h₂ hr k z hl
    simp only [asm] at hl ⊢ ih
    rw [high,max_le_iff] at hr
    rw [branch_eq e s hl.head hr.1,h₁ hr.2 (k+1) (k+1) hl.tail]
    simpa [hs,hs.ne'] using ih

end CounterCompiler
