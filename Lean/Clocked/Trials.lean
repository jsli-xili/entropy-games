import Clocked.Product

/-! Trial words are restricted by a driver. Zero-decision trials
    are erased, and an incomplete last trial contributes zero. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {Q A B : Type} [Fintype Q] [Fintype A]
variable (W : Weights Q A) (D : Driver A B) (x : ℕ)

def good (t : Trial) :=
  ∃ v, 0 < value W false (recordWord D x v) ∧ Realizes W (recordWord D x v) t

theorem parse (h : Proper W) (w : List (Option B)) :
    ∃ l, (∀ t ∈ l, good W D x t) ∧
      (accept (automaton W) (out D x (full x) w) : ℝ) = accepted l := by
  induction w using (measure List.length).wf.induction with
  | h w ih =>
    rcases schedule D x (full x) w with ⟨v,he⟩|⟨v,u,hu,he⟩
    · exact ⟨[],by simp,by simp [he,automaton,no_delimiter,accepted]⟩
    obtain ⟨l,hl,hw⟩ := ih u hu
    change out D x (full x) w = (recordWord D x v).map some ++ none::out D x (full x) u at he
    rw [he]
    rcases (value_ok W false (recordWord D x v)).1.eq_or_lt with hz|hp
    · exact ⟨l,hl,by rw [erase W _ _ hz.symm (h _ hz.symm),hw]⟩
    obtain ⟨t,ht⟩ := trial_exists W _ hp
    refine ⟨t::l,?_,TrialMachine.join W ht _ l hw⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨v,hp,ht⟩
    · exact hl _ hy

theorem write (l : List Trial) (h : ∀ t ∈ l, good W D x t) :
    ∃ w, (accept (automaton W) (out D x (full x) w) : ℝ) = accepted l := by
  induction l with
  | nil => exact ⟨[],by simp [out,accepted,automaton,accept,runPFA,fresh,prob]⟩
  | cons t l ih =>
    obtain ⟨v,_,hv⟩ := h t (by simp)
    obtain ⟨w,hw⟩ := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    obtain ⟨u,hu⟩ := transcribe D x v w (full x)
    exact ⟨u,by rw [hu];exact TrialMachine.join W hv _ _ hw⟩

theorem cut (h : Proper W) (c : ℝ) :
    (∃ w, c < (accept (timed (automaton W) D x) w : ℝ)) ↔
    ∃ l, (∀ t ∈ l, good W D x t) ∧ c < accepted l := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨l,hl,he⟩ := parse W D x h w
    rw [timed_accept,he] at hw
    exact ⟨l,hl,hw⟩
  · rintro ⟨l,hl,hc⟩
    obtain ⟨w,hw⟩ := write W D x l hl
    exact ⟨w,by rw [timed_accept,hw];exact hc⟩

theorem one (h : Proper W) :
    ValueOne (timed (automaton W) D x) ↔
    ∀ ε : ℝ, 0 < ε → ∃ l, (∀ t ∈ l, good W D x t) ∧ 1-ε < accepted l := by
  constructor
  · intro hv ε he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
    obtain ⟨w,hw⟩ := hv q (by exact_mod_cast hq)
    apply (cut W D x h _).mp
    refine ⟨w,(sub_lt_sub_left hq' _).trans ?_⟩
    exact_mod_cast hw
  · intro hv q hq
    obtain ⟨w,hw⟩ := (cut W D x h _).mpr (hv (q:ℝ) (by exact_mod_cast hq))
    exact ⟨w,by exact_mod_cast hw⟩

variable {T : Type} {p : T → Prop} {a r : T → ℝ}

theorem restricted_ratio (pos : ∀ i, p i → 0 < r i)
    (sound : ∀ v, value W false (recordWord D x v) = 0 ∨
      ∃ i, p i ∧ Pair W a r (recordWord D x v) i)
    (onto : ∀ i, p i → ∃ v, Pair W a r (recordWord D x v) i) :
    Represents p (fun i => a i/(a i+r i)) (good W D x) := by
  constructor
  · intro i hi
    obtain ⟨v,ha,hr⟩ := onto i hi
    have hv : 0 < value W false (recordWord D x v) := by
      have hh := pos i hi
      rw [← hr] at hh
      exact_mod_cast hh
    obtain ⟨t,ht⟩ := trial_exists W _ hv
    refine ⟨t,⟨v,hv,ht⟩,?_⟩
    rw [ht.2.2,odds,ha,hr]
  · rintro t ⟨v,hv,ht⟩
    rcases sound v with hh|⟨i,hi,ha,hr⟩
    · exact (hv.ne hh.symm).elim
    exact ⟨i,hi,by rw [ht.2.2,odds,ha,hr]⟩

end Clocked
