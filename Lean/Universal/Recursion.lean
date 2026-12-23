import Universal.Registers

/-! A counted loop implements primitive recursion. Its first three work
    cells hold the remaining iterations, the index and the accumulator. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine
open List.Vector
variable {m n : ℕ}

def stepArgs (j : Fin n → ℕ) (b : ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (b+1) (Fin.cases (b+2) j)

theorem step_read {j : Fin n → ℕ} {b : ℕ} {s : Store} {v : Vec n}
    (hr : reads s j v) (m a : ℕ) (hm : s (b+1) = m) (ha : s (b+2) = a) :
    reads s (stepArgs j b) (m ::ᵥ a ::ᵥ v) := by
  intro i
  cases i using Fin.cases with
  | zero => rw [get_cons_zero];exact hm
  | succ i =>
    rw [get_cons_succ]
    cases i using Fin.cases with
    | zero => rw [get_cons_zero];exact ha
    | succ i => rw [get_cons_succ];exact hr i

def advance (q : Block) (b : ℕ) := q ;; move (b+3) (b+2) ;; .inc (b+1)

theorem loop_run {j : Fin n → ℕ} {b : ℕ} (hj : ∀ i, j i < b)
    (g : Vec (n+2) → ℕ) {q : Block}
    (hq : ∀ s v, reads s (stepArgs j b) v → ∃ t, Exec q s t ∧ Same (b+3) s t ∧ t (b+3) = g v)
    (v : Vec n) (a : ℕ → ℕ) (ha : ∀ i, a (i+1) = g (i ::ᵥ a i ::ᵥ v))
    (k l : ℕ) (s : Store) (hr : reads s j v)
    (h₁ : s b = k) (h₂ : s (b+1) = l) (h₃ : s (b+2) = a l) :
    ∃ t, Exec (.loop b (advance q b)) s t ∧ Same b s t ∧ t (b+2) = a (l+k) := by
  induction k generalizing l s with
  | zero => exact ⟨s,.done h₁,Same.refl _ _,h₃⟩
  | succ k ih =>
    have hd := down_same s b
    have h₂' : down s b (b+1) = l := by simp [down,h₂]
    have h₃' : down s b (b+2) = a l := by simp [down,h₃]
    obtain ⟨t,ht,hst,he⟩ := hq _ _ (step_read (b:=b) (read_same hr hd hj) l (a l) h₂' h₃')
    obtain ⟨u,hu,htu,hu'⟩ := move_exec t (show b+2 ≤ b+3 by omega)
    let y := up u (b+1)
    have hsy : Same b s y := ((hd.trans (hst.le (by omega))).trans
      (htu.le (by omega))).trans ((up_same _ _).le (by omega))
    have hy₁ : y b = k := by
      rw [show y b = u b from up_same _ _ b (by omega),htu b (by omega),hst b (by omega)]
      simp [down,h₁]
    have hy₂ : y (b+1) = l+1 := by
      simp only [y,up,Function.update_self,htu _ (by omega : b+1 < b+2),
        hst _ (by omega : b+1 < b+3),h₂']
    have hy₃ : y (b+2) = a (l+1) := by simp [y,up,hu',he,ha l]
    obtain ⟨z,hz,hyz,hz'⟩ := ih (l+1) y (read_same hr hsy hj) hy₁ hy₂ hy₃
    exact ⟨z,.more (by omega) (ht.seq (hu.seq (.inc _ _))) hz,hsy.trans hyz,
      by rw [show l+k.succ = l+1+k by omega];exact hz'⟩

theorem can_prec {f : Vec n → ℕ} {g : Vec (n+2) → ℕ}
    (hf : Can f) (hg : Can g) :
    Can (fun v : Vec (n+1) =>
      Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) v.head) := by
  intro j b hj
  let js := fun i : Fin n => j i.succ
  have hs : ∀ i, js i < b := fun i => hj _
  obtain ⟨p,hp⟩ := hf js (b+2) (fun i => (hs i).trans_le (by omega))
  obtain ⟨q,hq⟩ := hg (stepArgs js b) (b+3) (by
    intro i
    cases i using Fin.cases with
    | zero => exact (show b+1 < b+3 by omega)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (show b+2 < b+3 by omega)
      | succ i => exact (hs i).trans_le (by omega))
  refine ⟨copy (j 0) b ;; clear (b+1) ;; p ;; .loop b (advance q b) ;; move (b+2) b,?_⟩
  intro s v hr
  let a : ℕ → ℕ := Nat.rec (f v.tail) (fun y IH => g (y ::ᵥ IH ::ᵥ v.tail))
  obtain ⟨t,ht,st,ht'⟩ := copy_exec s (hj 0)
  obtain ⟨u,hu,tu,hu'⟩ := reset t (b+1)
  have hr' : reads s js v.tail := fun i => by rw [get_tail_succ];exact hr _
  have su := st.trans (tu.le (by omega))
  obtain ⟨y,hy,uy,hy'⟩ := hp u _ (read_same hr' su hs)
  have sy := su.trans (uy.le (by omega))
  have h₁ : y b = v.head := by rw [uy b (by omega),tu b (by omega),ht',hr 0,get_zero]
  have h₂ : y (b+1) = 0 := (uy _ (by omega)).trans hu'
  obtain ⟨z,hz,yz,hz'⟩ := loop_run hs g hq v.tail a (fun _ => rfl) v.head 0 y
    (read_same hr' sy hs) h₁ h₂ hy'
  obtain ⟨r,hrun,zr,e⟩ := move_exec z (show b ≤ b+2 by omega)
  rw [Nat.zero_add] at hz'
  exact ⟨r,ht.seq (hu.seq (hy.seq (hz.seq hrun))),(sy.trans yz).trans zr,e.trans hz'⟩

end CounterCompiler
