import Automata.Renew
import AppendixTrials

/-! An input may contain any number of malformed trials and may end
    without a delimiter. Its acceptance probability agrees exactly with
    a finite list of completed trials. The converse holds as well. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable [Fintype A] (W : Weights Q A)

def Proper := ∀ v, value W false v = 0 → value W true v = 0

noncomputable def odds (v : List A) :=
  (value W true v : ℝ) / ((value W true v : ℝ) + (value W false v : ℝ))

def Realizes (v : List A) (t : Trial) :=
  t.q*t.p = (value W true v : ℝ)/divisor W v ∧
  t.q*(1-t.p) = (value W false v : ℝ)/divisor W v ∧
  t.p = odds W v

def valid (t : Trial) := ∃ v, 0 < value W false v ∧ Realizes W v t

theorem trial_exists (v : List A) (h : 0 < value W false v) :
    ∃ t, Realizes W v t := by
  exact scaled_trial (A:=(value W true v : ℝ)) (R:=(value W false v : ℝ))
    (D:=(divisor W v : ℝ)) (by exact_mod_cast (value_ok W true v).1)
    (by exact_mod_cast h) (by exact_mod_cast fits W v)

theorem join {v : List A} {t : Trial} (ht : Realizes W v t)
    (w : List (Option A)) (l : List Trial)
    (hw : (accept (automaton W) w : ℝ) = accepted l) :
    (accept (automaton W) (v.map some ++ none::w) : ℝ) = accepted (t::l) := by
  rw [exact_step,renew,accepted]
  push_cast
  rw [← ht.1,← ht.2.1,hw]
  ring

theorem erase (v : List A) (w : List (Option A)) (hr : value W false v = 0)
    (ha : value W true v = 0) :
    accept (automaton W) (v.map some ++ none::w) = accept (automaton W) w := by
  simp [exact_step,renew,hr,ha]

theorem decode (h : Proper W) (w : List (Option A)) :
    ∃ l, (∀ t ∈ l, valid W t) ∧ (accept (automaton W) w : ℝ) = accepted l := by
  induction w using reset_induction with
  | h₀ v => exact ⟨[],by simp,by simp [automaton,no_delimiter,accepted]⟩
  | step v w ih =>
    obtain ⟨l,hl,hw⟩ := ih
    rcases (value_ok W false v).1.eq_or_lt with he | hp
    · exact ⟨l,hl,by rw [erase W v w he.symm (h v he.symm),hw]⟩
    obtain ⟨t,ht⟩ := trial_exists W v hp
    refine ⟨t::l,?_,join W ht w l hw⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨v,hp,ht⟩
    · exact hl _ hx

theorem encode (l : List Trial) (hl : ∀ t ∈ l, valid W t) :
    ∃ w, (accept (automaton W) w : ℝ) = accepted l := by
  induction l with
  | nil => exact ⟨[],by simp [accept,automaton,runPFA,fresh,prob,accepted]⟩
  | cons t l ih =>
    obtain ⟨v,_,ht⟩ := hl t (by simp)
    obtain ⟨w,hw⟩ := ih (fun x hx => hl _ (List.mem_cons_of_mem _ hx))
    exact ⟨_,join W ht w l hw⟩

theorem never_certain (h : Proper W) (w : List (Option A)) :
    accept (automaton W) w < 1 := by
  obtain ⟨l,_,hl⟩ := decode W h w
  have hh := hl.trans_lt (finite_lt l)
  exact_mod_cast hh

end TrialMachine
