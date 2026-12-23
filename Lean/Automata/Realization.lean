import Automata.Cut

/-! A two-column representation may give zero on malformed words.
    A positive row must correspond to the specified pair of weights,
    and each specified pair must be realized by some word. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable [Fintype A] (W : Weights Q A)

variable {X : Type} (domain : X → Prop) (a r : X → ℝ)

def Pair (w : List A) (x : X) :=
  (value W true w : ℝ) = a x ∧ (value W false w : ℝ) = r x

structure Presents : Prop where
  positive : ∀ x, domain x → 0 < r x
  sound : ∀ w, (value W true w = 0 ∧ value W false w = 0) ∨
    ∃ x, domain x ∧ Pair W a r w x
  complete : ∀ x, domain x → ∃ w, Pair W a r w x

omit [Fintype A] in
theorem proper_of_presents (h : Presents W domain a r) : Proper W := by
  intro v hv
  rcases h.sound v with hh|⟨x,hx,_,hr⟩
  · exact hh.1
  · have hp := h.positive x hx
    rw [hv,Rat.cast_zero] at hr
    exact (hp.ne hr).elim

theorem ratio_of_presents (h : Presents W domain a r) :
    Represents domain (fun x => a x / (a x + r x)) (valid W) := by
  constructor
  · intro x hx
    obtain ⟨v,ha,hr⟩ := h.complete x hx
    have hv : 0 < value W false v := by
      have hh := h.positive x hx
      rw [← hr] at hh
      exact_mod_cast hh
    obtain ⟨t,ht⟩ := trial_exists W v hv
    refine ⟨t,⟨v,hv,ht⟩,?_⟩
    rw [ht.2.2,odds,ha,hr]
  · rintro t ⟨v,hv,ht⟩
    rcases h.sound v with hh|⟨x,hx,ha,hr⟩
    · exact (hv.ne hh.2.symm).elim
    refine ⟨x,hx,?_⟩
    rw [ht.2.2,odds,ha,hr]

end TrialMachine
