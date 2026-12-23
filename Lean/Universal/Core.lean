import Automata.Counters

/-! Blocks consume the loop counter before entering the body. They have
    no jumps out of the block. Only their finite terminating executions
    are needed for the translation to the concrete machine. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

abbrev Store := ℕ → ℕ

inductive Block
  | skip
  | inc (i : ℕ)
  | seq (p q : Block)
  | loop (i : ℕ) (p : Block)

infixr:62 " ;; " => Block.seq

inductive Exec : Block → Store → Store → Prop
  | skip (s) : Exec .skip s s
  | inc (s i) : Exec (.inc i) s (up s i)
  | seq {p q s t u} : Exec p s t → Exec q t u → Exec (p ;; q) s u
  | done {i s p} : s i = 0 → Exec (.loop i p) s s
  | more {i s p t u} : 0 < s i → Exec p (down s i) t →
      Exec (.loop i p) t u → Exec (.loop i p) s u

def Same (b : ℕ) (s t : Store) := ∀ j, j < b → t j = s j

theorem Same.refl (b : ℕ) (s : Store) : Same b s s := fun _ _ => rfl

theorem Same.trans {b : ℕ} {s t u : Store} (h : Same b s t) (h' : Same b t u) :
    Same b s u := fun j hj => (h' j hj).trans (h j hj)

theorem Same.le {b a : ℕ} {s t : Store} (h : Same b s t) (ha : a ≤ b) :
    Same a s t := fun _ hj => h _ (hj.trans_le ha)

theorem down_same (s : Store) (i : ℕ) : Same i s (down s i) := by
  intro j hj
  simp [down,hj.ne]

theorem up_same (s : Store) (i : ℕ) : Same i s (up s i) := by
  intro j hj
  simp [up,hj.ne]

def clear (i : ℕ) := Block.loop i .skip

theorem clear_exec (s : Store) (i : ℕ) : Exec (clear i) s (Function.update s i 0) := by
  suffices aux : ∀ n, ∀ t : Store, t i = n → Exec (clear i) t (Function.update t i 0) from aux _ s rfl
  intro n
  induction n with
  | zero =>
    intro t he
    have hu : Function.update t i 0 = t := by rw [← he,Function.update_eq_self]
    rw [hu];exact .done he
  | succ n ih =>
    intro t he
    have hh : down t i i = n := by simp [down,he]
    have hm := ih _ hh
    rw [show Function.update (down t i) i 0 = Function.update t i 0 by simp [down]] at hm
    exact .more (by omega) (.skip _) hm

def shift (i j : ℕ) := Block.loop i (.inc j)
def dup (i j k : ℕ) := Block.loop i (.inc j ;; .inc k)

theorem shift_exec (s : Store) {i j : ℕ} (h : i ≠ j) :
    ∃ t, Exec (shift i j) s t ∧ t i = 0 ∧ t j = s j + s i ∧
      ∀ k, k ≠ i → k ≠ j → t k = s k := by
  induction hn : s i generalizing s with
  | zero => exact ⟨s,.done hn,hn,by simp,fun _ _ _ => rfl⟩
  | succ n ih =>
    let u := up (down s i) j
    have hi : u i = n := by simp [u,up,down,h,hn]
    have hj : u j = s j+1 := by simp [u,up,down,h.symm]
    obtain ⟨t,ht,h₀,he,hf⟩ := ih u hi
    refine ⟨t,.more (by omega) (.inc _ _) ht,h₀,by omega,?_⟩
    intro k ki kj
    rw [hf k ki kj];simp [u,up,down,ki,kj]

theorem dup_exec (s : Store) {i j k : ℕ} (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    ∃ t, Exec (dup i j k) s t ∧ t i = 0 ∧ t j = s j + s i ∧ t k = s k + s i ∧
      ∀ a, a ≠ i → a ≠ j → a ≠ k → t a = s a := by
  induction hn : s i generalizing s with
  | zero => exact ⟨s,.done hn,hn,by simp,by simp,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let u := up (up (down s i) j) k
    have ha : u i = n := by simp [u,up,down,h,hi,hn]
    have hb : u j = s j+1 := by simp [u,up,down,hj,h.symm]
    have hc : u k = s k+1 := by simp [u,up,down,hj.symm,hi.symm]
    obtain ⟨t,ht,h₀,hb',hc',hf⟩ := ih u ha
    refine ⟨t,.more (by omega) (.seq (.inc _ _) (.inc _ _)) ht,h₀,by omega,by omega,?_⟩
    intro a ai aj ak
    rw [hf a ai aj ak];simp [u,up,down,ai,aj,ak]

end CounterCompiler
