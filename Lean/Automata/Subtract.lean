import Automata.Drain

/-! The two transfer phases are a certificate that the decremented value
    is a natural number. In particular, decrementing zero has no witness. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

def reduced (c : I → ℕ) (i : I) := bump (embed c) (some i) (-1)

theorem amount_left (c : I → ℕ) (i : I) :
    reduced c i (src i false) = (c i:ℤ) - 1 := by
  simp [src,reduced,bump,embed,sub_eq_add_neg]

theorem stored (c : I → ℕ) (i : I) (k : ℕ) :
    drain (reduced c i) i false k (src i true) = k := by
  simp [drain,src,dst,reduced,bump,embed]

theorem restored (c : I → ℕ) (i : I) (k : ℕ) (hc : 0 < c i) :
    drain (drain (reduced c i) i false k) i true k = embed (down c i) := by
  funext j
  cases j with
  | none => simp [drain,src,dst,reduced,bump,embed]
  | some j =>
    by_cases hj : j = i
    · subst j
      simp [drain,src,dst,reduced,bump,embed,down]
      omega
    · simp [drain,src,dst,reduced,bump,embed,down,hj]

theorem minus_out (x : X) (c : I → ℕ) (i : I) (n : ℕ) (w : List (A ⊕ Bool))
    (h : checks M (phase x i false) (reduced c i) n w) :
    0 < c i ∧ ∃ r : List (A ⊕ Bool), r.length < w.length ∧ checks M (normal x) (embed (down c i)) n r := by
  obtain ⟨k,v,hv,hk,h₁⟩ := drain_out M x i false _ n w h
  rw [amount_left] at hk
  have hc : 0 < c i := by omega
  obtain ⟨l,r,hr,hl,h₂⟩ := drain_out M x i true _ n v h₁
  rw [stored] at hl
  have he : l = k := by omega
  subst l
  rw [restored c i k hc] at h₂
  exact ⟨hc,r,hr.trans hv,h₂⟩

theorem minus_in (x : X) (c : I → ℕ) (i : I) (n : ℕ) (w : List (A ⊕ Bool))
    (hc : 0 < c i) (h : checks M (normal x) (embed (down c i)) n w) :
    ∃ v, checks M (phase x i false) (reduced c i) n v := by
  let k := c i - 1
  obtain ⟨v,hv⟩ := drain_in M x i true _ n k w (stored c i k) (by
    rw [restored c i k hc];exact h)
  exact drain_in M x i false _ n k v (by rw [amount_left];dsimp [k];omega) hv

theorem zero_disabled (x : X) (c : I → ℕ) (i : I) (n : ℕ) (w : List (A ⊕ Bool))
    (hc : c i = 0) : ¬ checks M (phase x i false) (reduced c i) n w := by
  intro h
  exact (minus_out M x c i n w h).1.ne hc.symm

end TrialMachine
