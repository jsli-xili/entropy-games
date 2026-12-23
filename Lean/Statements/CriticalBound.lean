import EntropyGames.Growth.FullObservation
import Brackets.Search
import Products.Complete

namespace Zenodo
set_option autoImplicit false
open TrialMachine CounterCompiler EntropyGames.Blind Filter
open EntropyGames.Blind (H)
open scoped Topology

theorem critical_boundedness :
    (∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n),
      (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → H G i k / 2^k ≤ C) ↔
        BoundYes (Encodable.encode (data G i))) ∧
    PrimrecRel boundTest ∧
    (∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ j, ∀ k, R (x,j,k)) BoundYes) ∧
    ∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
        ((∃ j, ∀ k, R (x,j,k)) ↔ BoundYes (f x)) ∧
        BoundCertificate (readTable (f x)) (∃ j, ∀ k, R (x,j,k)) :=
  Clocked.critical_boundedness

end Zenodo
