import Clocked.Trials
import Clocked.Padding

/-! Fixed PFA matrices suffice once the timer restricts the trial words. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {A K X : Type} (C : Control K X (Option A)) (x : ℕ)

variable [Fintype A] [Fintype K] [DecidableEq K] [Fintype X] [DecidableEq X]

theorem strict_timed :
    (∃ w, 4/5 < accept (timed (automaton (strictW (system C))) singleDriver x) w) ↔
      ∃ r, allowed C x r ∧ exactFields r.2 := by
  have h := single_presents _ _ (system_correct C)
  have hm : Represents (allowed C x) (fun r => win r/(win r+lose r))
      (good (strictW (system C)) singleDriver x) := by
    apply restricted_ratio
    · exact fun r _ => mul_pos (by norm_num) (weight_pos _)
    · intro v
      rw [pad_eq]
      rcases read_padded C x v with hb|⟨r,hr,he⟩
      · left;rw [strict_output,show eval (system C) _ ((system C).out false) = 0 from hb.2.1,zero_mul]
      exact .inr ⟨r,hr,single_pair _ _ _ he⟩
    · rintro r ⟨v,hv,rfl⟩
      exact ⟨v,by rw [pad_eq];exact single_pair _ _ _ (valid_outputs C hv)⟩
  have he := (cut _ singleDriver x (proper_of_presents _ _ _ _ h) (4/5)).trans
    (completed_strict _ hm)
  rw [← show ((4/5:ℚ):ℝ) = 4/5 by norm_num] at he
  simpa only [Rat.cast_lt] using he

theorem value_timed :
    ValueOne (timed (automaton (listW (system C))) listDriver x) ↔
      ∀ N : ℕ, ∃ r, allowed C x r ∧ exactFields r.2 ∧ N < r.1 := by
  have h := list_presents _ _ (system_correct C)
  have hm : Represents (admissible (allowed C x)) (fun l => wins l/(wins l+losses l))
      (good (listW (system C)) listDriver x) := by
    apply restricted_ratio
    · exact fun l _ => loss_positive l
    · intro v
      change value _ false (batch x v) = 0 ∨ ∃ l, _ ∧ Pair _ _ _ (batch x v) l
      rcases padded_list C x v with hb|⟨l,hl,hp⟩
      · left;rw [total_slices,hb,hb,add_zero]
      exact .inr ⟨l,hl,list_pair _ hp⟩
    · intro l hl
      obtain ⟨v,hv⟩ := padded_write C x l hl
      exact ⟨v,list_pair _ hv⟩
  have he : (fun l => wins l / (wins l + losses l)) = probability :=
    funext value_trial_weights
  rw [he] at hm
  exact (one _ listDriver x (proper_of_presents _ _ _ _ h)).trans (completed_value _ hm)

theorem timed_lt (w : List (Option (Option A))) :
    accept (timed (automaton (listW (system C))) listDriver x) w < 1 := by
  rw [timed_accept]
  exact list_never _ _ (system_correct C) _

end Clocked
