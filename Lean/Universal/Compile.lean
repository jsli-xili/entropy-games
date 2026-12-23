import Universal.Body
import Universal.Load
import Automata.Natural

/-! Uniform specialization. The same block is used for every x and n.
    The natural code of the specialized machine depends only on x. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

def initial (n : ℕ) : Store := addInput 0 0 n

theorem boot (r : ℕ) (L : Rows) (e n : ℕ) :
    inputSemantics (bundle r L e) n ↔ 0 < n ∧ H r L e e (initial n) := by
  have he : cut r (initial n) = addInput (0 : Fin (r+1)) 0 n := by
    unfold initial
    rw [← cut_input r 0 n (Nat.zero_le _)]
    have hf : finite r 0 = 0 := by ext;simp [finite]
    rw [hf]
    rfl
  rw [H,he]
  rfl

def specialize (p : Block) := code (capacity p) (base p)

theorem specialize_pr (p : Block) : Primrec (specialize p) := code_pr _ _

theorem specialize_spec {p : Block} {P : Test} (hp : Evaluates p P) (x n : ℕ) :
    indexed (specialize p x) n ↔ 0 < n ∧ ∃ k, P (x,n,k) := by
  let L := base p ++ loadRows (base p).length x
  have hl : Contains L 0 (base p ++ loadRows (base p).length x) := Contains.self _
  have h := hl.right
  rw [Nat.zero_add] at h
  have hr : 1 ≤ capacity p := le_trans (by decide : 1 ≤ 3) (le_max_left _ _)
  rw [specialize,code,unpack_input,listing,boot]
  rw [load_spec _ hr _ _ h,base_spec hp hl.left]
  simp [initial,addInput]

theorem compile {P : Test} (hp : PrimrecPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x n, indexed (f x) n ↔ 0 < n ∧ ∃ k, P (x,n,k) := by
  obtain ⟨p,he⟩ := evaluator hp
  exact ⟨specialize p,specialize_pr _,specialize_spec he⟩

end CounterCompiler
