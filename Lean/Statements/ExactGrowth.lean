import EntropyGames.Growth.FullObservation
import Brackets.Search
import Products.Complete

namespace Zenodo
set_option autoImplicit false
open EntropyGames EntropyGames.Growth
open Polynomial Isolation TM2 TM2.BitPolyAlgebra TM2.BitPolyDyadic Fearnley FullHistory

theorem exact_growth :
    ∃ (M : FiniteAlphabetMachine) (b e : ℕ),
    ∀ {n m l : ℕ}, 0 < n → 0 < m → 0 < l →
    ∀ R : RatGame (Fin n) (Fin m) (Fin l),
    ∃ (s : ExactGameSolution R.toIntGame) (d : Fin n → ℕ) (p : ℕ) (a : Fin n → ℕ)
        (v : Fin n → ℝ) (c C₀ : ℝ),
      let A := R.toIntGame.roundMatrix s.despotPolicy s.tribunePolicy
      (∀ i, let f := polyListToPoly (s.valuePolyCoeffs i)
            v i = stateRadius A i / (R.commonDenom : ℝ) ∧ 0 < v i ∧
            f.Monic ∧ f.natDegree ≤ n ∧
            Isolates (f.comp (C (R.commonDenom : ℤ) * X))
              (v i) (unscale R.commonDenom (box p (a i)))) ∧
      (∀ i, d i = matrixDegree A i ∧ d i < n) ∧
      (0 < c ∧ c ≤ C₀ ∧ ∀ i k, 1 ≤ k →
        (∀ τ, weight R (minPos R s.despotPolicy) τ k [] i ≤ C₀ * ((k:ℝ)^d i * v i^k)) ∧
        (∀ σ, c * ((k:ℝ)^d i * v i^k) ≤ weight R σ (maxPos R s.tribunePolicy) k [] i)) ∧
      Realizes M b e (encodeRatGame R) (reportCode R s d p a) :=
  EntropyGames.Growth.growth_machine

end Zenodo
