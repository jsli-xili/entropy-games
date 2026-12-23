import Universal.Compile
import Universal.Prefix

/-! Hardness at the counter-program source. Each fixed predicate
    determines a primitive recursive specialization on natural numbers. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

def nonemptyInputs (e : ℕ) := ∃ n, indexed e n
def boundedInputs (e : ℕ) := ∃ N : ℕ, ∀ n, indexed e n → n ≤ N

theorem specialize_re {P : ℕ → Prop} (hp : REPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x n, indexed (f x) n ↔ 0 < n ∧ P x := by
  obtain ⟨B,hb,he⟩ := re_normal hp
  let T : Test := fun v => B (v.1,v.2.2)
  have ht : PrimrecPred T := hb.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  obtain ⟨f,hf,hs⟩ := compile ht
  exact ⟨f,hf,fun x n => by rw [hs,he]⟩

theorem specialize_columns {R : Triple → Prop} (hr : ComputablePred R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x n, indexed (f x) n ↔
      0 < n ∧ ∀ j < n, ∃ t, ¬R (x,j,t) := by
  obtain ⟨B,hb,he⟩ := bad_witness hr
  obtain ⟨f,hf,hs⟩ := compile (window_pr hb)
  refine ⟨f,hf,fun x n => ?_⟩
  rw [hs,window_spec]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => he x j

theorem first_index {P : ℕ → Prop} (hp : REPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, P x ↔ nonemptyInputs (f x) := by
  obtain ⟨f,hf,hs⟩ := specialize_re hp
  refine ⟨f,hf,fun x => ⟨fun hx => ⟨1,(hs _ _).mpr ⟨by decide,hx⟩⟩,?_⟩⟩
  rintro ⟨n,hn⟩
  exact ((hs _ _).mp hn).2

theorem second_index {R : Triple → Prop} (hr : ComputablePred R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, (∃ j, ∀ t, R (x,j,t)) ↔ boundedInputs (f x) := by
  obtain ⟨f,hf,hs⟩ := specialize_columns hr
  refine ⟨f,hf,fun x => ?_⟩
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,fun n hn => ?_⟩
    by_contra! h
    obtain ⟨t,ht⟩ := ((hs x n).mp hn).2 j h
    exact ht (hj t)
  · rintro ⟨N,hN⟩
    by_contra! h
    have hu := hN (N+1) ((hs _ _).mpr ⟨by omega,fun j _ => h j⟩)
    omega

theorem sigma_one_hard {P : ℕ → Prop} (hp : REPred P) :
    ManyOneReducible P nonemptyInputs := by
  obtain ⟨f,hf,he⟩ := first_index hp
  exact ⟨f,hf.to_comp,he⟩

theorem sigma_two_hard {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ManyOneReducible (fun x : ℕ => ∃ j, ∀ t, R (x,j,t)) boundedInputs := by
  obtain ⟨f,hf,he⟩ := second_index hr
  exact ⟨f,hf.to_comp,he⟩

end CounterCompiler
