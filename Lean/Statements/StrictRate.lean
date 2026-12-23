import EntropyGames.Growth.FullObservation
import Brackets.Search
import Products.Complete

namespace Zenodo
set_option autoImplicit false
open TrialMachine CounterCompiler EntropyGames.Blind Filter
open EntropyGames.Blind (H)
open scoped Topology

theorem strict_rate :
    (∃ c : Nat.Partrec.Code,
      ∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n)
        (a b : ℕ), 0 < a → 0 < b →
        ∃ l d u t k : ℕ,
          c.eval (Encodable.encode (Encodable.encode (data G i),a,b)) =
            Part.some (Encodable.encode ((l,d),(u,t))) ∧
          c.evaln k (Encodable.encode (Encodable.encode (data G i),a,b)) =
            some (Encodable.encode ((l,d),(u,t))) ∧
          (0 < l ∧ 0 < d) ∧ (0 < u ∧ 0 < t) ∧
          ((l / (d:ℚ) : ℚ) : ℝ) < rate G i ∧ rate G i < ((u / (t:ℚ) : ℚ) : ℝ) ∧
          (u / (t:ℚ) : ℚ) - l / (d:ℚ) < a / (b:ℚ)) ∧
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
        RateCertificate (readTable (f x)) (∃ j, R (x,j)) := by
  refine ⟨?_,Clocked.strict_rate_comparison⟩
  obtain ⟨c,hc⟩ := Brackets.approximation_machine
  refine ⟨c,?_⟩
  intro n m _ G i a b ha hb
  obtain ⟨⟨⟨l,d⟩,⟨u,t⟩⟩,k,h,hk,he⟩ := hc G i (a,b) ⟨ha,hb⟩
  exact ⟨l,d,u,t,k,h,hk,he⟩

end Zenodo
