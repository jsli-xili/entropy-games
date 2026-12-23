import Automata.Simulation
import Automata.Transfer

/-! From natural counter programs to dyadic stochastic matrices and the
    two restricted binary arenas. These are semantic equivalences.
    A recursive many-one reduction needs a separate theorem on codes. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

open AppendixTrials Filter
open scoped Topology

theorem accepts_iff :
    (∃ r, records (controller M) r ∧ exactFields r.2) ↔ ∃ n, accepts M n := by
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r.1,(records_iff M _).mp ⟨r,hr,he,rfl⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨r,hr,he,_⟩ := (records_iff M n).mpr hn
    exact ⟨r,hr,he⟩

theorem unbounded_iff :
    (∀ N : ℕ, ∃ r, records (controller M) r ∧ exactFields r.2 ∧ N < r.1) ↔
    ∀ N : ℕ, ∃ n, accepts M n ∧ N < n := by
  constructor
  · intro h N
    obtain ⟨r,hr,he,hN⟩ := h N
    exact ⟨r.1,(records_iff M _).mp ⟨r,hr,he,rfl⟩,hN⟩
  · intro h N
    obtain ⟨n,hn,hN⟩ := h N
    obtain ⟨r,hr,he,hs⟩ := (records_iff M n).mpr hn
    exact ⟨r,hr,he,by simpa [hs] using hN⟩

def RateTarget (p : Prop) :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (W : Wiring S) (i : S),
    Sparse W i ∧ (Strict (wireGame W) i ↔ p)

def BoundTarget (p : Prop) :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (W : Wiring S) (i : S),
    Sparse W i ∧ (Bounded (wireGame W) i ↔ p) ∧
    (∀ f, Tendsto (streamRoot (wireGame W) i f) atTop (𝓝 2)) ∧
    PeriodicBound (wireGame W) i ∧ LinearFull W i ∧
    (¬ Bounded (wireGame W) i → ∃ f, ¬ EventuallyPeriodic f ∧ Escapes (wireGame W) i f)

theorem rate_target {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B]
    (P : PFA Q B) (h : Dyadic P) {p : Prop} (hp : (∃ w, 4/5 < accept P w) ↔ p) :
    RateTarget p := by
  obtain ⟨d,W,i,hs,hc,_⟩ := dyadic_reduction P h
  exact ⟨Node (Q ⊕ Bool) d,inferInstance,inferInstance,W .amplify,i,hs _,hc.trans hp⟩

theorem bound_target {Q B : Type} [Fintype Q] [DecidableEq Q] [Fintype B]
    (P : PFA Q B) (h : Dyadic P) (hn : ∀ w, accept P w < 1)
    {p : Prop} (hp : ¬ ValueOne P ↔ p) : BoundTarget p := by
  obtain ⟨d,W,i,hs,_,hb,hr,ht,he,hf⟩ := dyadic_reduction P h
  refine ⟨Node (Q ⊕ Bool) d,inferInstance,inferInstance,W .deposit,i,hs _,
    hb.trans hp,hr,ht hn,hf,?_⟩
  intro hu
  have hv : ValueOne P := by
    by_contra hn'
    exact hu (hb.mpr hn')
  obtain ⟨f,hf'⟩ := he hv
  exact ⟨f,escapes_not_periodic (ht hn) hf',hf'⟩

variable [Fintype I] [Fintype X] [DecidableEq X] [Fintype A]

def strictPFA := automaton (strictW (system (controller M)))
def valuePFA := automaton (listW (system (controller M)))

theorem counter_automata :
    Dyadic (strictPFA M) ∧ Dyadic (valuePFA M) ∧
    ((∃ w, 4/5 < accept (strictPFA M) w) ↔ ∃ n, accepts M n) ∧
    (ValueOne (valuePFA M) ↔ ∀ N : ℕ, ∃ n, accepts M n ∧ N < n) ∧
    ∀ w, accept (valuePFA M) w < 1 := by
  obtain ⟨ha,hb,hc,hv,hn⟩ := source_automata _ _ (system_correct (controller M))
  exact ⟨ha,hb,hc.trans (accepts_iff M),hv.trans (unbounded_iff M),hn⟩

theorem counter_arenas :
    RateTarget (∃ n, accepts M n) ∧
    BoundTarget (∃ N : ℕ, ∀ n, accepts M n → n ≤ N) := by
  classical
  obtain ⟨ha,hb,hc,hv,hn⟩ := counter_automata M
  constructor
  · exact rate_target _ ha hc
  · apply bound_target _ hb hn
    rw [hv]
    push Not
    rfl

end TrialMachine
