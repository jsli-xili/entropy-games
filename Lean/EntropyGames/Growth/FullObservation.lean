import EntropyGames.Growth.Assembly
import EntropyGames.Growth.OrderMachine

/-! Full observation. A single machine returns a pair, algebraic root data and
    degrees with uniform finite-horizon bounds against pure branch histories. -/
namespace EntropyGames.Growth
open Polynomial Isolation TM2 TM2.BitPolyAlgebra TM2.BitPolyDyadic Fearnley FullHistory
set_option autoImplicit false

theorem growth_machine :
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
      Realizes M b e (encodeRatGame R) (reportCode R s d p a) := by
  obtain ⟨M,b,e,run⟩ := machine_of_unary (f := fineRun) fineRun_poly
  refine ⟨M,b,e,?_⟩
  intro n m l hn hm hl R
  let G := R.toIntGame
  let H := fineGame hn G
  let A := fineMatrix hn G
  have h := run (encodeRatGame R)
  rw [fineRun_spec hn hm hl R] at h
  obtain ⟨c,C₀,lo,hi,hw⟩ := uniform_growth R hn
  exact ⟨fineSolution hn G,matrixDegree A,precision n (canonicalBitWidth H),
    center (internalInput H),levelRate hn R,c,C₀,fun i => ⟨rfl,fine_roots hn R i⟩,
    fun i => ⟨rfl,matrixDegree_lt A i⟩,⟨lo,hi,hw⟩,h⟩

end EntropyGames.Growth
