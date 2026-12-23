import Clocked.Complete

/-! Strict rate comparison and critical boundedness.
    Decision predicates are total on natural numbers and agree with
    the game questions on all valid finite rational inputs. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind Filter
open EntropyGames.Blind (H)
open scoped Topology
set_option autoImplicit false

theorem encoded {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n) :
    (RateYes (Encodable.encode (data G i)) ↔ 2 < rate G i) ∧
    (BoundYes (Encodable.encode (data G i)) ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → H G i k / 2^k ≤ C) := by
  unfold RateYes BoundYes rateTest boundTest readTable
  simp only [Encodable.encodek,Option.getD_some]
  exact ⟨(strict_iff_exists G i (NeZero.pos _)).symm,
    (bounded_iff_exists_forall G i (NeZero.pos _)).symm⟩

theorem strict_rate_comparison :
    (∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n),
      Tendsto (fun k : ℕ => (best G i k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (rate G i)) ∧
      (∀ ε : ℚ, ∀ h : 0 < ε, let p := approximate G i ε h
        0 < p.1 ∧ (p.1:ℝ) < rate G i ∧ rate G i < (p.2:ℝ) ∧ p.2-p.1 < ε) ∧
      (2 < rate G i ↔ ∃ f : ℕ → Fin m, 2 < limsup (streamRoot G i f) atTop) ∧
      (2 < rate G i ↔ RateYes (Encodable.encode (data G i)))) ∧
    PrimrecRel rateTest ∧
    (∀ R : ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ j, R (x,j)) RateYes) ∧
    ∀ R : ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
        ((∃ j, R (x,j)) ↔ RateYes (f x)) ∧
        RateCertificate (readTable (f x)) (∃ j, R (x,j)) :=
  ⟨fun G i => ⟨rate_limit _ _,approximate_spec _ _,(analytic_conclusions G i).2.2.1,
    (encoded G i).1.symm⟩,strict_complete.1,strict_complete.2.2,fun _ h => first (exists_re h)⟩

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
  ⟨fun G i => (encoded G i).2.symm,bounded_complete.1,bounded_complete.2.2,fun _ h => second h⟩

end Clocked
