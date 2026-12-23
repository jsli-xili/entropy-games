import Clocked.Compile
import Clocked.Source

/-! Many-one completeness on natural-number codes, with the promised
    sparse arenas certified at every image point. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false

theorem first {P : ℕ → Prop} (hp : REPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      (P x ↔ RateYes (f x)) ∧ RateCertificate (readTable (f x)) (P x) := by
  classical
  obtain ⟨B,hB,hb⟩ := re_normal hp
  let T : CounterCompiler.Test := fun v => B (v.1,v.2.2)
  have ht : PrimrecPred T := hB.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  obtain ⟨p,he⟩ := evaluator ht
  apply rate_compile (amplifier p) singleDriver (amplifier_dyadic p) P
  intro x
  rw [rate_input he,hb]
  exact ⟨fun ⟨_,_,h⟩ => h, fun h => ⟨1,by decide,h⟩⟩

theorem second {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      ((∃ j, ∀ k, R (x,j,k)) ↔ BoundYes (f x)) ∧
      BoundCertificate (readTable (f x)) (∃ j, ∀ k, R (x,j,k)) := by
  classical
  obtain ⟨B,hB,hb⟩ := bad_witness hr
  obtain ⟨p,he⟩ := evaluator (window_pr hB)
  apply bound_compile (accumulator p) listDriver (accumulator_dyadic p)
    (fun x => ∃ j, ∀ k, R (x,j,k)) (accumulator_lt p)
  intro x
  rw [value_input he]
  constructor
  · intro h
    by_contra! hn
    apply h
    intro N
    refine ⟨N+1,Nat.lt_succ_self N,?_⟩
    rw [window_spec]
    exact fun j _ => (hb x j).mpr (hn j)
  · rintro ⟨j,hj⟩ hv
    obtain ⟨n,hn,hn'⟩ := hv j
    rw [window_spec] at hn'
    obtain ⟨t,ht⟩ := (hb x j).mp (hn' j hn)
    exact ht (hj t)

theorem first_hard {P : ℕ → Prop} (hp : REPred P) : ManyOneReducible P RateYes := by
  obtain ⟨f,hf,he⟩ := first hp
  exact ⟨f,hf.to_comp,fun x => (he x).1⟩

theorem second_hard {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ManyOneReducible (fun x : ℕ => ∃ j, ∀ k, R (x,j,k)) BoundYes := by
  obtain ⟨f,hf,he⟩ := second hr
  exact ⟨f,hf.to_comp,fun x => (he x).1⟩

theorem strict_complete :
    PrimrecRel rateTest ∧
    (∀ y, RateYes y ↔ ∃ u, rateTest y u) ∧
    ∀ R : ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ m, R (x,m)) RateYes :=
  ⟨rateTest_pr,fun _ => Iff.rfl,fun _ h => first_hard (exists_re h)⟩

theorem bounded_complete :
    PrimrecRel boundTest ∧
    (∀ y, BoundYes y ↔ ∃ c, ∀ u, boundTest (y,c) u) ∧
    ∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ j, ∀ k, R (x,j,k)) BoundYes :=
  ⟨boundTest_pr,fun _ => Iff.rfl,fun _ h => second_hard h⟩

end Clocked
