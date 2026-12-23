import Universal.Assembler

/-! Only the number of initialization rows depends on the reduction
    parameter. Their generation is primitive recursive on actual codes. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
variable {r e pc : ℕ} {L : Rows}

def loadRows (b x : ℕ) : Rows := (List.range x).map fun j => plusRow 1 (b+j)

theorem load_succ (b x : ℕ) :
    loadRows b (x+1) = loadRows b x ++ [plusRow 1 (b+x)] := by
  simp [loadRows,List.range_succ]

theorem load_spec (e : ℕ) (hr : 1 ≤ r) (b x : ℕ) (h : Contains L b (loadRows b x))
    (s : Store) : H r L e (b+x) s ↔ H r L e b (addInput 1 s x) := by
  induction x generalizing s with
  | zero => simp [addInput]
  | succ x ih =>
    rw [load_succ] at h
    have hl := h.right.head
    rw [show (loadRows b x).length = x by simp [loadRows]] at hl
    rw [← Nat.add_assoc,plus_eq e s hl hr,ih h.left,addInput_succ]

def listing (r : ℕ) (base : Rows) (x : ℕ) :=
  bundle r (base ++ loadRows base.length x) (base.length+x)

def code (r : ℕ) (base : Rows) (x : ℕ) := Encodable.encode (listing r base x)

open Primrec in
theorem load_pr (b : ℕ) : Primrec (loadRows b) := by
  have hi : Primrec (fun j => incr 1 (b+j)) :=
    (const 1).pair ((const 1).pair (nat_add.comp (const b) .id))
  have hp : Primrec (fun j => plusRow 1 (b+j)) :=
    list_cons.comp hi (list_cons.comp hi (const []))
  exact list_map list_range (to₂ (hp.comp snd))

open Primrec in
theorem code_pr (r : ℕ) (base : Rows) : Primrec (code r base) := by
  have hl := list_append.comp (const base) (load_pr base.length)
  have he : Primrec (fun x : ℕ => base.length + x) := nat_add.comp (const _) .id
  have hp : Primrec (listing r base) :=
    (const r).pair ((list_length.comp hl).pair ((const 2).pair
      (he.pair ((const [true]).pair (list_cons.comp (const []) hl)))))
  exact Primrec.encode.comp hp

end CounterCompiler
