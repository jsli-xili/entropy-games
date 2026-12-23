import Automata.Reduction

/-! The restricted witnesses here are tied to the actual output codes.
    In particular the history-dependent player uses exactly the rows
    underlying the second dense table. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

open Filter
open scoped Topology

def RateCertificate (code : Code) (p : Prop) :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Encodable S) (W : Wiring S) (i : S),
    code = dense (wireGame W) i ∧ Sparse W i ∧ (Strict (wireGame W) i ↔ p)

def BoundCertificate (code : Code) (p : Prop) :=
  ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Encodable S) (W : Wiring S) (i : S),
    code = dense (wireGame W) i ∧ Sparse W i ∧ (Bounded (wireGame W) i ↔ p) ∧
    (∀ f, Tendsto (streamRoot (wireGame W) i f) atTop (𝓝 2)) ∧
    PeriodicBound (wireGame W) i ∧ LinearFull W i ∧
    (¬ p → ∃ f, ¬ EventuallyPeriodic f ∧ Escapes (wireGame W) i f)

variable [DecidableEq Q] [Fintype A] [Encodable Q] [Encodable A]
  (P : PFA Q A) (h : Dyadic P) {p : Prop}

theorem strict_certificate (hc : (∃ w, 4/5 < accept P w) ↔ p) :
    RateCertificate (toTable P h .amplify) p := by
  let X := demoSource P h
  let W := machine (augment P) X .amplify
  let i := gate (augment P) X (augment P).start 0
  refine ⟨Node (Q ⊕ Bool) (depth (augment P) (dyadic_augment P h)),inferInstance,
    inferInstance,inferInstance,W,i,rfl,table_rows P h _,?_⟩
  exact (binary_strict _ X).trans ((augmented_cut P).trans hc)

theorem bound_certificate (hn : ∀ w, accept P w < 1) (hc : ¬ValueOne P ↔ p) :
    BoundCertificate (toTable P h .deposit) p := by
  let X := demoSource P h
  let W := machine (augment P) X .deposit
  let i := gate (augment P) X (augment P).start 0
  have hv := (not_congr (augmented_value P)).trans hc
  have hp : PeriodicBound (wireGame W) i := binary_periodic _ X (augmented_lt P hn)
  refine ⟨Node (Q ⊕ Bool) (depth (augment P) (dyadic_augment P h)),inferInstance,
    inferInstance,inferInstance,W,i,rfl,table_rows P h _,
    (binary_bounded _ X).trans hv,binary_stream _ X,hp,?_,?_⟩
  · exact ⟨1/(16*((depth (augment P) (dyadic_augment P h):ℚ)+2)),by positivity,full_order _ X (augmented_commands P)⟩
  · intro hnp
    have hy : ValueOne (augment P) := by
      by_contra hno
      exact hnp (hv.mp hno)
    obtain ⟨f,hf⟩ := unbounded_stream _ X hy
    exact ⟨f,escapes_not_periodic hp hf,hf⟩

attribute [local instance] workCode frontEq multiEq

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  [Encodable I] [Encodable X]

theorem certified_tables (M : Machine I X A) (i : I) :
    RateCertificate (outputTables M i).1 (∃ n, acceptsInput M i n) ∧
    BoundCertificate (outputTables M i).2 (∃ N : ℕ, ∀ n, acceptsInput M i n → n ≤ N) := by
  obtain ⟨ha,hb,hc,hv,hn⟩ := unary_automata M i
  constructor
  · exact strict_certificate _ ha hc
  · refine bound_certificate _ hb hn ?_
    rw [hv]
    push Not
    rfl

end TrialMachine
