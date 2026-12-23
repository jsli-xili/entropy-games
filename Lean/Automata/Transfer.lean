import Automata.Single
import Automata.Lists

/-! From the three finite record columns to the two restricted binary
    arenas. The strict instance and the boundedness instance may have
    different state spaces. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

open Filter
open scoped Topology
variable [Fintype A] (allowed : Record → Prop)

theorem list_never (h : Correct D allowed) (w : List (Option (Option A))) :
    accept (automaton (listW D)) w < 1 :=
  never_certain _ (proper_of_presents _ _ _ _ (list_presents D allowed h)) w

theorem source_automata (h : Correct D allowed) :
    Dyadic (automaton (strictW D)) ∧ Dyadic (automaton (listW D)) ∧
    ((∃ w, 4/5 < accept (automaton (strictW D)) w) ↔ ∃ r, allowed r ∧ exactFields r.2) ∧
    (ValueOne (automaton (listW D)) ↔ ∀ N : ℕ, ∃ r, allowed r ∧ exactFields r.2 ∧ N < r.1) ∧
    ∀ w, accept (automaton (listW D)) w < 1 :=
  ⟨automaton_dyadic _,automaton_dyadic _,single_exact D allowed h,
   list_exact D allowed h,list_never D allowed h⟩

variable [DecidableEq Q]

theorem strict_arena (h : Correct D allowed) :
    ∃ (d : ℕ) (W : Wiring (Node (Option (State Q) ⊕ Bool) d)) (i : Node (Option (State Q) ⊕ Bool) d),
      Sparse W i ∧ (Strict (wireGame W) i ↔ ∃ r, allowed r ∧ exactFields r.2) := by
  obtain ⟨d,W,i,hs,hc,_⟩ := dyadic_reduction _ (automaton_dyadic (strictW D))
  exact ⟨d,W .amplify,i,hs _,hc.trans (single_exact D allowed h)⟩

abbrev ListNode (Q : Type) (d : ℕ) := Node (Option (State (Track × Q)) ⊕ Bool) d

local instance trackEq : DecidableEq Track := by unfold Track; infer_instance

local instance listNodeEq (d : ℕ) : DecidableEq (ListNode Q d) :=
  nodeEq (Q:=Option (State (Track × Q)) ⊕ Bool) (d:=d)

theorem bounded_arena (h : Correct D allowed) :
    ∃ (d : ℕ) (W : Wiring (ListNode Q d)) (i : ListNode Q d),
      Sparse W i ∧
      (Bounded (wireGame W) i ↔ ∃ N : ℕ, ∀ r, allowed r → exactFields r.2 → r.1 ≤ N) ∧
      (∀ f, Tendsto (streamRoot (wireGame W) i f) atTop (𝓝 2)) ∧
      PeriodicBound (wireGame W) i ∧ LinearFull W i ∧
      (¬ Bounded (wireGame W) i → ∃ f, ¬ EventuallyPeriodic f ∧ Escapes (wireGame W) i f) := by
  obtain ⟨d,W,i,hs,_,hb,hr,hp,he,hf⟩ := dyadic_reduction _ (automaton_dyadic (listW D))
  specialize hp (list_never D allowed h)
  refine ⟨d,W .deposit,i,hs _,?_,hr,hp,hf,?_⟩
  · rw [hb,list_exact D allowed h]
    push Not
    rfl
  · intro hu
    have hv : ValueOne (automaton (listW D)) := by
      by_contra hn
      exact hu (hb.mpr hn)
    obtain ⟨f,hf'⟩ := he hv
    exact ⟨f,escapes_not_periodic hp hf',hf'⟩

end TrialMachine
