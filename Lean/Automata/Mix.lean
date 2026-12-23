import Automata.Transition

/-! Affine continuation value for one trial. The waiting state contributes
    the whole continuation value, including the empty word case. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

def renew (a r c : ℚ) := a + (1-(a+r))*c

theorem mix (v : Q → ℚ) (f : Option Q → ℚ) (a r : Q → ℚ) (c : ℚ)
    (hw : f none = c) (hl : ∀ i, f (some i) = renew (a i) (r i) c) :
    (∑ q, fill v q * f q) = renew (∑ i, v i * a i) (∑ i, v i * r i) c := by
  rw [Fintype.sum_option]
  simp only [fill,hw,hl,renew]
  have he (i : Q) :
      v i * (a i + (1-(a i+r i))*c) =
        v i * a i + v i*c - (v i*a i+v i*r i)*c := by ring
  simp only [he,Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_add_distrib]
  ring

end TrialMachine
