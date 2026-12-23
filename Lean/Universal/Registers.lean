import Universal.Core
import Mathlib.Computability.Primrec.List

/-! A procedure writing register b preserves all registers below b.
    The initial values of the working registers are arbitrary. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
open List.Vector
abbrev Vec (n : ℕ) := List.Vector ℕ n

def reads {n : ℕ} (s : Store) (j : Fin n → ℕ) (v : Vec n) :=
  ∀ i, s (j i) = v.get i

def Can {n : ℕ} (f : Vec n → ℕ) :=
  ∀ (j : Fin n → ℕ) (b : ℕ), (∀ i, j i < b) →
    ∃ p, ∀ s v, reads s j v → ∃ t, Exec p s t ∧ Same b s t ∧ t b = f v

theorem read_same {n b : ℕ} {s t : Store} {j : Fin n → ℕ} {v : Vec n}
    (hr : reads s j v) (hs : Same b s t) (hj : ∀ i, j i < b) : reads t j v :=
  fun i => (hs _ (hj i)).trans (hr i)

theorem reset (s : Store) (b : ℕ) :
    ∃ t, Exec (clear b) s t ∧ Same b s t ∧ t b = 0 := by
  refine ⟨_,clear_exec s b,?_,by simp⟩
  intro j hj
  simp [hj.ne]

def copy (a b : ℕ) :=
  clear b ;; clear (b+1) ;; dup a b (b+1) ;; shift (b+1) a

theorem copy_exec (s : Store) {a b : ℕ} (ha : a < b) :
    ∃ t, Exec (copy a b) s t ∧ Same b s t ∧ t b = s a := by
  obtain ⟨u,hu,gu,eu⟩ := reset s b
  obtain ⟨v,hv,gv,ev⟩ := reset u (b+1)
  obtain ⟨w,hw,wa,wb,wx,wo⟩ := dup_exec v ha.ne
    (show a ≠ b+1 by omega) (by omega)
  obtain ⟨t,ht,_,ta,to'⟩ := shift_exec w (show b+1 ≠ a by omega)
  have va := (gv a (by omega)).trans (gu a ha)
  have vb := (gv b (by omega)).trans eu
  refine ⟨t,hu.seq (hv.seq (hw.seq ht)),?_,?_⟩
  · intro j hj
    by_cases h : j = a
    · subst j;omega
    · rw [to' _ (by omega) h,wo _ h (by omega) (by omega),gv j (by omega),gu j hj]
  · rw [to' _ (by omega) (by omega)];omega

def move (a b : ℕ) : Block := if a = b then .skip else clear b ;; shift a b

theorem move_exec (s : Store) {a b : ℕ} (ha : b ≤ a) :
    ∃ t, Exec (move a b) s t ∧ Same b s t ∧ t b = s a := by
  by_cases he : a = b
  · subst a;exact ⟨s,by simp [move];exact .skip s,Same.refl _ _,rfl⟩
  let v := Function.update s b 0
  obtain ⟨t,ht,_,tb,to'⟩ := shift_exec v he
  have va : v a = s a := by simp [v,he]
  have vb : v b = 0 := by simp [v]
  refine ⟨t,by rw [move,ite_eq_right he];exact (clear_exec s b).seq ht,?_,by omega⟩
  intro j hj
  rw [to' _ (by omega) hj.ne];simp [v,hj.ne]

theorem can_zero : @Can 0 (fun _ => 0) := by
  intro j b _
  exact ⟨clear b,fun s _ _ => reset s b⟩

theorem can_get {n : ℕ} (i : Fin n) : Can (fun v : Vec n => v.get i) := by
  intro j b hj
  refine ⟨copy (j i) b,fun s v hr => ?_⟩
  obtain ⟨t,ht,hs,he⟩ := copy_exec s (hj i)
  exact ⟨t,ht,hs,he.trans (hr i)⟩

theorem can_succ : Can (fun v : Vec 1 => Nat.succ v.head) := by
  intro j b hj
  refine ⟨copy (j 0) b ;; .inc b,fun s v hr => ?_⟩
  obtain ⟨t,ht,hs,he⟩ := copy_exec s (hj 0)
  refine ⟨_,ht.seq (.inc t b),hs.trans (up_same t b),?_⟩
  simp only [up,Function.update_self,he,hr 0,get_zero]

end CounterCompiler
