import Universal.Compose
import Universal.Recursion

/-! Every primitive recursive relation of three arguments can be
    evaluated in cell three, with zero representing truth. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
open List.Vector
variable {m n : ℕ}

theorem can_vector {f : Vec n → ℕ} (h : Nat.Primrec' f) : Can f := by
  induction h with
  | zero => exact can_zero
  | succ => exact can_succ
  | get i => exact can_get i
  | comp g _ _ hf hg => exact can_comp g hf hg
  | prec _ _ hf hg => exact can_prec hf hg

abbrev Test := ℕ × ℕ × ℕ → Prop
def Evaluates (p : Block) (P : Test) :=
  ∀ s : Store, ∃ t, Exec p s t ∧ (t 3 = 0 ↔ P (s 1, s 0, s 2))

theorem evaluator {P : Test} (hp : PrimrecPred P) : ∃ p, Evaluates p P := by
  classical
  let f (v : Vec 3) := if P (v.get 1,v.get 0,v.get 2) then (0:ℕ) else 1
  have hg (i : Fin 3) : Primrec (fun v : Vec 3 => v.get i) :=
    Primrec.vector_get.comp .id (.const i)
  have hf : Primrec f :=
    Primrec.ite (hp.comp ((hg 1).pair ((hg 0).pair (hg 2)))) (.const 0) (.const 1)
  obtain ⟨p,h⟩ := can_vector (Nat.Primrec'.of_prim hf) Fin.val 3 (fun i => i.isLt)
  refine ⟨p,fun s => ?_⟩
  obtain ⟨t,ht,_,he⟩ := h s (ofFn fun i => s i.val) (by intro i;rw [get_ofFn])
  exact ⟨t,ht,by simp [he,f]⟩

end CounterCompiler
