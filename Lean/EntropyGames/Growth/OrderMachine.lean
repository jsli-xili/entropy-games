import EntropyGames.Growth.Order

/-! The order bounds and the binary output use the very same pair of policies. -/
namespace EntropyGames.Growth
open Polynomial Isolation TM2 TM2.BitPolyAlgebra TM2.BitPolyDyadic Fearnley FullHistory
set_option autoImplicit false

theorem order_machine :
    ∃ (M : FiniteAlphabetMachine) (c e : ℕ),
    ∀ {n m r : ℕ}, 0 < n → 0 < m → 0 < r →
    ∀ R : RatGame (Fin n) (Fin m) (Fin r),
    ∃ (s : ExactGameSolution R.toIntGame) (d : Fin n → ℕ) (p : ℕ) (a : Fin n → ℕ),
      let G := R.toIntGame
      let A := G.roundMatrix s.despotPolicy s.tribunePolicy
      let v := fun i => stateRadius A i / (R.commonDenom : ℝ)
      (∀ τ i, payoff R (minPos R s.despotPolicy) τ i ≤ v i) ∧
      (∀ σ i, v i ≤ payoff R σ (maxPos R s.tribunePolicy) i) ∧
      (∀ i, let f := polyListToPoly (s.valuePolyCoeffs i)
            0 < v i ∧ f.Monic ∧ f.natDegree ≤ n ∧
            Isolates (f.comp (C (R.commonDenom : ℤ) * X))
              (v i) (unscale R.commonDenom (box p (a i)))) ∧
      (∀ i, d i = matrixDegree A i ∧ d i < n ∧
        HasChain (arc A) (criticalAt A i) i (d i) ∧
        ∀ k, HasChain (arc A) (criticalAt A i) i k → k ≤ d i) ∧
      (∀ q, upperLegal G s.despotPolicy q → ∀ σ : G.DespotPolicy, ∀ i,
        OrderLE (rows G q) A i ∧ OrderLE A (G.roundMatrix σ s.tribunePolicy) i) ∧
      Realizes M c e (encodeRatGame R) (reportCode R s d p a) := by
  obtain ⟨M,c,e,run⟩ := machine_of_unary (f := fineRun) fineRun_poly
  refine ⟨M,c,e,?_⟩
  intro n m r hn hm hr R
  let G := R.toIntGame
  let H := fineGame hn G
  let A := fineMatrix hn G
  have h := run (encodeRatGame R)
  rw [fineRun_spec hn hm hr R] at h
  have hs := fine_saddle hn R
  exact ⟨fineSolution hn G,matrixDegree A,precision n (canonicalBitWidth H),
    center (internalInput H),hs.1,hs.2,fine_roots hn R,fun i =>
      ⟨rfl,matrixDegree_lt A i,matrixDegree_maximal A i⟩,sandwich G hn,h⟩

end EntropyGames.Growth
