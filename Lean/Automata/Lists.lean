import Automata.Payload
import Automata.Realization

/-! The trial weight formulas are realized by finite matrices on four
    copies of the state set, including all words with empty segments. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

variable (allowed : Record → Prop)

def admissible (l : List Record) := l ≠ [] ∧ ∀ r ∈ l, allowed r
noncomputable def wins (l : List Record) := l.length * sProd l
noncomputable def losses (l : List Record) := cost l * sProd l + tProd l

theorem loss_positive (l : List Record) : 0 < losses l := by
  have hs := (product_ratio l).1
  have ht : 0 < tProd l := by
    induction l with
    | nil => simp [tProd]
    | cons r l ih =>
      rw [show tProd (r::l) = (weights r.2).2 * tProd l by simp [tProd]]
      exact mul_pos (weight_pos _) (ih (product_ratio l).1)
  have hc : 0 ≤ cost l := List.sum_nonneg (fun x hx => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact (positive _).le)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hc hs.le) ht

theorem list_pair {w : List (Option A)} {l : List Record} (hw : Payload D w l) :
    Pair (listW D) wins losses w l := by
  constructor
  · rw [total_slices,Rat.cast_add,hw.yes,hw.alt];simp [wins]
  · rw [total_slices,Rat.cast_add,hw.no,hw.alt];simp [losses]

theorem read_list (h : Correct D allowed) (w : List (Option A)) :
    Void D w ∨ ∃ l, admissible allowed l ∧ Payload D w l := by
  induction w using reset_induction with
  | h₀ v =>
    rcases h.sound v with hb|⟨r,hr,he⟩
    · exact .inl (void_last D hb)
    exact .inr ⟨[r],by simp [admissible,hr],payload_last D he⟩
  | step v w ih =>
    rcases h.sound v with hb|⟨r,hr,he⟩
    · exact .inl (void_left D hb w)
    rcases ih with hw|⟨l,hl,hp⟩
    · exact .inl (void_right D v hw)
    refine .inr ⟨r::l,⟨by simp,?_⟩,payload_cons D he hp⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact hr
    · exact hl.2 x hx

theorem write_list (h : Correct D allowed) (l : List Record) (hl : admissible allowed l) :
    ∃ w, Payload D w l := by
  induction l with
  | nil => exact (hl.1 rfl).elim
  | cons r l ih =>
    obtain ⟨v,hv⟩ := h.complete r (hl.2 r (by simp))
    by_cases he : l = []
    · subst l;exact ⟨_,payload_last D hv⟩
    obtain ⟨w,hw⟩ := ih ⟨he,fun x hx => hl.2 x (List.mem_cons_of_mem _ hx)⟩
    exact ⟨_,payload_cons D hv hw⟩

theorem list_presents (h : Correct D allowed) :
    Presents (listW D) (admissible allowed) wins losses := by
  constructor
  · exact fun l _ => loss_positive l
  · intro w
    rcases read_list D allowed h w with hw|⟨l,hl,hp⟩
    · left
      simp only [total_slices,hw _ _,add_zero,and_self]
    exact .inr ⟨l,hl,list_pair D hp⟩
  · intro l hl
    obtain ⟨w,hw⟩ := write_list D allowed h l hl
    exact ⟨w,list_pair D hw⟩

theorem list_exact [Fintype A] (h : Correct D allowed) :
    ValueOne (automaton (listW D)) ↔
      ∀ N : ℕ, ∃ r, allowed r ∧ exactFields r.2 ∧ N < r.1 := by
  have hp := list_presents D allowed h
  have hr := ratio_of_presents _ _ _ _ hp
  have he : (fun l => wins l / (wins l + losses l)) = probability :=
    funext value_trial_weights
  rw [he] at hr
  exact (trace_value _ (proper_of_presents _ _ _ _ hp)).trans (completed_value allowed hr)

end TrialMachine
