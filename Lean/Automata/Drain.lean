import Automata.Counters

/-! A loop transfers one unit per false letter and closes on true.
    Its exit test forces the loop count to equal the old source value. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

def drain (z : Option I → ℤ) (i : I) (b : Bool) (k : ℕ) : Option I → ℤ :=
  fun j => z j - (if j = src i b then (k:ℤ) else 0) + (if j = dst i b then (k:ℤ) else 0)

def after (x : X) (i : I) (b : Bool) : PC I X :=
  if b then normal x else phase x i true

def once (z : Option I → ℤ) (i : I) (b : Bool) :=
  bump (bump z (src i b) (-1)) (dst i b) 1

omit [DecidableEq I] in
theorem apart (i : I) (b : Bool) : src i b ≠ dst i b := by cases b <;> simp [src,dst]

theorem once_src (z : Option I → ℤ) (i : I) (b : Bool) :
    once z i b (src i b) = z (src i b)-1 := by
  simp [once,bump,apart,sub_eq_add_neg]

theorem drain_zero (z : Option I → ℤ) (i : I) (b : Bool) : drain z i b 0 = z := by
  funext j; simp [drain]

theorem drain_succ (z : Option I → ℤ) (i : I) (b : Bool) (k : ℕ) :
    drain z i b (k+1) = drain (once z i b) i b k := by
  funext j
  unfold drain once bump
  split_ifs <;> omega

theorem loop_step (x : X) (i : I) (b : Bool) (z : Option I → ℤ) (n : ℕ) (w : List (A ⊕ Bool)) :
    checks M (phase x i b) z n (.inr false::w) ↔
    checks M (phase x i b) (once z i b) n w := by
  rw [check_cons]
  simp only [phase,operations,go,List.cons_append,List.nil_append,legal_tick]
  rfl

theorem loop_end (x : X) (i : I) (b : Bool) (z : Option I → ℤ) (n : ℕ) (w : List (A ⊕ Bool)) :
    checks M (phase x i b) z n (.inr true::w) ↔
    z (src i b) = 0 ∧ checks M (after x i b) z n w := by
  rw [check_cons]
  simp only [phase,operations,go,List.cons_append,List.nil_append,legal_open]
  rw [and_assoc,and_left_comm]
  rfl

theorem drain_out (x : X) (i : I) (b : Bool) (z : Option I → ℤ) (n : ℕ)
    (w : List (A ⊕ Bool)) (h : checks M (phase x i b) z n w) :
    ∃ (k : ℕ) (r : List (A ⊕ Bool)), r.length < w.length ∧ z (src i b) = k ∧
      checks M (after x i b) (drain z i b k) n r := by
  induction w generalizing z with
  | nil =>
    have hf := ((empty M _ _ _).mp h).1
    exact (Bool.false_ne_true hf).elim
  | cons a w ih =>
    rcases a with a|(_|_)
    · exact (bad_step M z n w (p:=phase x i b) (a:=.inl a) rfl h).elim
    · obtain ⟨k,r,hr,hk,hc⟩ := ih _ ((loop_step M _ _ _ _ _ _).mp h)
      rw [once_src] at hk
      refine ⟨k+1,r,by simp;omega,by omega,?_⟩
      rw [drain_succ];exact hc
    · obtain ⟨he,hc⟩ := (loop_end M _ _ _ _ _ _).mp h
      exact ⟨0,w,by simp,by simpa using he,by rw [drain_zero];exact hc⟩

theorem drain_in (x : X) (i : I) (b : Bool) (z : Option I → ℤ) (n k : ℕ)
    (w : List (A ⊕ Bool)) (hk : z (src i b) = k)
    (h : checks M (after x i b) (drain z i b k) n w) :
    ∃ v, checks M (phase x i b) z n v := by
  induction k generalizing z with
  | zero =>
    rw [drain_zero] at h
    exact ⟨.inr true::w,(loop_end M _ _ _ _ _ _).mpr ⟨by simpa using hk,h⟩⟩
  | succ k ih =>
    rw [drain_succ] at h
    obtain ⟨v,hv⟩ := ih _ (by rw [once_src];omega) h
    exact ⟨.inr false::v,(loop_step M _ _ _ _ _ _).mpr hv⟩

end TrialMachine
