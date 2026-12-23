import Universal.Registers

/-! Evaluate each argument in a new register. The output of the outer
    function is brought back to the first available cell. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
open List.Vector
variable {m n : ℕ}

theorem build_list (g : Fin n → Vec m → ℕ) (hg : ∀ i, Can (g i))
    (j : Fin m → ℕ) (b : ℕ) (hj : ∀ i, j i < b) (k : ℕ) (hk : k ≤ n) :
    ∃ p, ∀ s v, reads s j v → ∃ t, Exec p s t ∧ Same b s t ∧
      ∀ i : Fin n, i.val < k → t (b+i.val) = g i v := by
  induction k with
  | zero => exact ⟨.skip,fun s _ _ => ⟨s,.skip s,Same.refl _ _,by simp⟩⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨q,hq⟩ := hg i j (b+k) (fun a => (hj a).trans_le (by omega))
    refine ⟨p ;; q,fun s v hr => ?_⟩
    obtain ⟨t,ht,hs,hv⟩ := hp s v hr
    obtain ⟨u,hu,hs',he⟩ := hq t v (read_same hr hs hj)
    refine ⟨u,ht.seq hu,hs.trans (hs'.le (by omega)),fun a ha => ?_⟩
    by_cases h : a.val = k
    · have e : a = i := Fin.ext h
      subst a;exact he
    · rw [hs' _ (by omega)];exact hv _ (by omega)

theorem can_comp {f : Vec n → ℕ} (g : Fin n → Vec m → ℕ)
    (hf : Can f) (hg : ∀ i, Can (g i)) :
    Can (fun v => f (ofFn fun i => g i v)) := by
  intro j b hj
  obtain ⟨p,hp⟩ := build_list g hg j b hj n le_rfl
  obtain ⟨q,hq⟩ := hf (fun i => b+i.val) (b+n) (fun i => by omega)
  refine ⟨p ;; q ;; move (b+n) b,fun s v hr => ?_⟩
  obtain ⟨t,ht,hs,hv⟩ := hp s v hr
  obtain ⟨u,hu,hs',he⟩ := hq t (ofFn fun i => g i v) (fun i => by rw [get_ofFn];exact hv i i.isLt)
  obtain ⟨a,ha,hs'',e⟩ := move_exec u (show b ≤ b+n by omega)
  exact ⟨a,ht.seq (hu.seq ha),(hs.trans (hs'.le (by omega))).trans hs'',e.trans he⟩

end CounterCompiler
