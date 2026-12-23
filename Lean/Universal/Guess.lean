import Universal.Jumps

/-! A witness is guessed by taking the first increment any finite
    number of times. The second action exits to the predicate evaluator.
    The reverse implication uses induction on the accepting run. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

variable {I X : Type} [DecidableEq I] (M : Machine I X (Fin 2))
  (x y : X) (i j : I)

structure Choice : Prop where
  live : M.halt x = false
  again : M.cmd x 0 = .plus i false
  stay : M.target x 0 = x
  finish : M.cmd x 1 = .plus j false
  leave : M.target x 1 = y

theorem choose_in (h : Choice M x y i j) (c : I → ℕ) (k : ℕ)
    (hh : halts M y (up (addInput i c k) j)) : halts M x c := by
  induction k generalizing c with
  | zero =>
    simp only [addInput,Nat.add_zero,Function.update_eq_self] at hh
    apply (unfold_halts _ _ _).mpr
    exact .inr ⟨1,by rw [h.finish,h.leave];exact hh⟩
  | succ k ih =>
    rw [addInput_succ] at hh
    apply (unfold_halts _ _ _).mpr
    exact .inr ⟨0,by rw [h.again,h.stay];exact ih _ hh⟩

theorem choose_out (h : Choice M x y i j) {z : X} {c : I → ℕ} {n : ℕ}
    (hr : Runs M z c n) (hz : z = x) : ∃ k, halts M y (up (addInput i c k) j) := by
  induction hr with
  | stop hf =>
    rw [hz,h.live] at hf;contradiction
  | @plus z c n a w b ha ht ih =>
    subst z
    rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · rw [h.again] at ha
      cases ha
      obtain ⟨k,hk⟩ := ih h.stay
      exact ⟨k+1,by rw [addInput_succ];exact hk⟩
    · rw [h.finish] at ha
      cases ha
      rw [h.leave] at ht
      exact ⟨0,by simpa [addInput] using (show halts M y (up c j) from ⟨_,ht⟩)⟩
  | @minus z c n a w ha _ _ _ =>
    subst z;rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · rw [h.again] at ha;contradiction
    · rw [h.finish] at ha;contradiction
  | @test z c n a w ha _ _ _ =>
    subst z;rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
    · rw [h.again] at ha;contradiction
    · rw [h.finish] at ha;contradiction

theorem cut_input (r : ℕ) (s : Store) (k : ℕ) {a : ℕ} (ha : a ≤ r) :
    addInput (finite r a) (cut r s) k = cut r (addInput a s k) := by
  funext l
  have he : l = finite r a ↔ l.val = a := by
    rw [Fin.ext_iff];simp [finite,Nat.mod_eq_of_lt (show a < r+1 by omega)]
  simp only [addInput,Function.update_apply,he,cut]
  simp [finite,Nat.mod_eq_of_lt (show a < r+1 by omega)]

def guess (p t : ℕ) : Row := [incr 2 p,incr 3 t]

theorem guess_iff {r e pc t : ℕ} {L : Rows} (h : At L pc (guess pc t))
    (hr : 3 ≤ r) (s : Store) :
    H r L e pc s ↔ ∃ k, H r L e t (up (addInput 2 s k) 3) := by
  obtain ⟨hh,hc⟩ := at_spec h r e
  have hv : Choice (bank r L e) (finite _ pc) (finite _ t) (finite _ 2) (finite _ 3) :=
    ⟨hh,(hc 0).1,(hc 0).2,(hc 1).1,(hc 1).2⟩
  have he (k : ℕ) : up (addInput (finite r 2) (cut r s) k) (finite r 3) =
      cut r (up (addInput 2 s k) 3) := by
    rw [cut_input _ _ _ (by omega),cut_up _ _ hr]
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨k,hk⟩ := choose_out _ _ _ _ _ hv hn rfl
    rw [he] at hk
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    exact choose_in _ _ _ _ _ hv _ k (by rw [he];exact hk)

end CounterCompiler
