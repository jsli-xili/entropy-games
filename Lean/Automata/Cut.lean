import Automata.Trace

/-! Exact cutpoints and value one, with rational approximations on the
    automaton side and real inequalities for the trial weights. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable [Fintype A] (W : Weights Q A)

theorem trace_cut (h : Proper W) (c : ℝ) :
    (∃ w, c < (accept (automaton W) w : ℝ)) ↔
    ∃ l, (∀ t ∈ l, valid W t) ∧ c < accepted l := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨l,hl,he⟩ := decode W h w
    exact ⟨l,hl,hw.trans_eq he⟩
  · rintro ⟨l,hl,ha⟩
    obtain ⟨w,hw⟩ := encode W l hl
    exact ⟨w,ha.trans_eq hw.symm⟩

theorem trace_value (h : Proper W) :
    ValueOne (automaton W) ↔
    ∀ ε : ℝ, 0 < ε → ∃ l, (∀ t ∈ l, valid W t) ∧ 1-ε < accepted l := by
  constructor
  · intro hv ε he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
    obtain ⟨w,hw⟩ := hv q (by exact_mod_cast hq)
    apply (trace_cut W h _).mp
    refine ⟨w,(sub_lt_sub_left hq' _).trans ?_⟩
    exact_mod_cast hw
  · intro hv q hq
    obtain ⟨w,hw⟩ := (trace_cut W h _).mpr (hv (q:ℝ) (by exact_mod_cast hq))
    exact ⟨w,by exact_mod_cast hw⟩

theorem odds_represents :
    Represents (fun v => 0 < value W false v) (odds W) (valid W) := by
  constructor
  · intro v hv
    obtain ⟨t,ht⟩ := trial_exists W v hv
    exact ⟨t,⟨v,hv,ht⟩,ht.2.2⟩
  · rintro t ⟨v,hv,ht⟩
    exact ⟨v,hv,ht.2.2⟩

theorem weight_cut (h : Proper W) (c : ℝ) (hc : 0 ≤ c) :
    (∃ w, c < (accept (automaton W) w : ℝ)) ↔
    ∃ v, 0 < value W false v ∧ c < odds W v :=
  (trace_cut W h c).trans (represented_cut (odds_represents W) c hc)

theorem weight_strict (h : Proper W) :
    (∃ w, 4/5 < accept (automaton W) w) ↔
    ∃ v, 4 * value W false v < value W true v := by
  have he (v : List A) (hv : 0 < value W false v) :
      4/5 < odds W v ↔ 4 * value W false v < value W true v := by
    have hr : (0:ℝ) < value W false v := by exact_mod_cast hv
    have ha : (0:ℝ) ≤ value W true v := by exact_mod_cast (value_ok W true v).1
    unfold odds
    rw [lt_div_iff₀ (by linarith)]
    have hp : 4 * (value W false v : ℝ) < (value W true v : ℝ) ↔
        4 * value W false v < value W true v := by norm_cast
    rw [← hp]
    constructor <;> intro <;> linarith
  have hc : ((4/5:ℚ):ℝ) = 4/5 := by norm_num
  have hb := weight_cut W h (4/5) (by norm_num)
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv,ho⟩ := hb.mp ⟨w,by rw [← hc]; exact_mod_cast hw⟩
    exact ⟨v,(he v hv).mp ho⟩
  · rintro ⟨v,hv⟩
    have hr : 0 < value W false v := by
      rcases (value_ok W false v).1.eq_or_lt with hr|hr
      · linarith [h v hr.symm]
      exact hr
    obtain ⟨w,hw⟩ := hb.mpr ⟨v,hr,(he v hr).mpr hv⟩
    rw [← hc] at hw
    exact ⟨w,by exact_mod_cast hw⟩

end TrialMachine
