import Automata.Realization
import Automata.Record

/-! The strict comparison construction uses a single record, without
    an additional syntax or nonemptiness assumption on its encoding. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

variable (allowed : Record → Prop)

noncomputable def win (r : Record) := 9 * (weights r.2).1
noncomputable def lose (r : Record) := 2 * (weights r.2).2

theorem single_pair (v : List A) (r : Record) (h : Matches D v r) :
    Pair (strictW D) win lose v r := by
  constructor
  · rw [strict_output]
    change ((s D v * (9:ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_mul,h.1]
    unfold win
    norm_num
    ring
  · rw [strict_output]
    change ((t D v * (2:ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_mul,h.2.1]
    unfold lose
    norm_num
    ring

theorem single_presents (h : Correct D allowed) : Presents (strictW D) allowed win lose := by
  constructor
  · intro r _
    exact mul_pos (by norm_num) (weight_pos _)
  · intro v
    rcases h.sound v with hb|⟨r,hr,he⟩
    · left
      rw [strict_output,strict_output]
      exact ⟨by rw [show eval D v (D.out true) = 0 from hb.1,zero_mul],
        by rw [show eval D v (D.out false) = 0 from hb.2.1,zero_mul]⟩
    exact .inr ⟨r,hr,single_pair D v r he⟩
  · intro r hr
    obtain ⟨v,hv⟩ := h.complete r hr
    exact ⟨v,single_pair D v r hv⟩

theorem single_exact [Fintype A] (h : Correct D allowed) :
    (∃ w, 4/5 < accept (automaton (strictW D)) w) ↔
      ∃ r, allowed r ∧ exactFields r.2 := by
  have hp := single_presents D allowed h
  have he := (trace_cut _ (proper_of_presents _ _ _ _ hp) (4/5)).trans
    (completed_strict allowed (ratio_of_presents _ _ _ _ hp))
  have hc : ((4/5:ℚ):ℝ) = 4/5 := by norm_num
  rw [← hc] at he
  simpa only [Rat.cast_lt] using he

end TrialMachine
