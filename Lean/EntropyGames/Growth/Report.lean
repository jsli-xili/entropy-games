import EntropyGames.Growth.Attainment
import EntropyGames.Growth.Intervals
import EntropyGames.Growth.Compare
import EntropyGames.Endpoint

/-! A common reporting machine. Its degree field describes the exact
    critical-chain length of the matrix of the returned rate policies.
    The comparison with history-dependent play is treated in Growth.Compare. -/
namespace EntropyGames.Growth
open Polynomial Isolation TM2 TM2.BitPolyAlgebra TM2.BitPolyDyadic Fearnley
open FullHistory

set_option autoImplicit false

def annotated (z : Word) := packPair (joint z) (centersTape z)
def reportBits (x : Word) :=
  packPair (denominatorTape x) (annotated (recover (scaledGame x)))

theorem reportBits_poly : BitPoly (fun v : Env 1 => reportBits (v 0)) := by
  have h : BitPoly (fun v : Env 1 => annotated (v 0)) :=
    BitPoly.packPair joint_poly centers_poly
  exact BitPoly.packPair denominator_poly
    (unary_comp annotated (fun x => recover (scaledGame x)) h (recover_poly scaledGame_poly))

variable {n m r : ℕ}

def reportCode (R : RatGame (Fin n) (Fin m) (Fin r))
    (s : ExactGameSolution R.toIntGame) (d : Fin n → ℕ) (p : ℕ) (a : Fin n → ℕ) :=
  packPair (encodeNat R.commonDenom)
    (packPair (packPair (encodeExactSolution s) (encodeDegrees d)) (encodeNat p ++ encodeDegrees a))

theorem reportBits_spec (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (R : RatGame (Fin n) (Fin m) (Fin r)) :
    let G := R.toIntGame
    let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
    let A := G.roundMatrix s.despotPolicy s.tribunePolicy
    reportBits (encodeRatGame R) = reportCode R s (matrixDegree A)
      (precision n (canonicalBitWidth G)) (center (internalInput G)) := by
  intro G s A
  have hv : ValidContractionAnswer (internalInput G).game (internalInput G).oracleVec :=
    fearnleyContractionAnswerPoly_valid hn G
  unfold reportBits annotated reportCode
  rw [denominator_spec,scaledGame_spec,recover_eq hn hm hr G,centers_spec _ hv,
    joint,TM2.BitPolySolver.entropyGameSolverBits_correct _ hv,codes_spec _ hv]
  rfl

/-- On the raw rational input, return simultaneous optimal policies for the
    rate, isolating intervals and the longest critical chains of their matrix. -/
theorem rate_and_matrix_degrees :
    ∃ (M : FiniteAlphabetMachine) (c e : ℕ),
    ∀ {n m r : ℕ}, 0 < n → 0 < m → 0 < r →
    ∀ R : RatGame (Fin n) (Fin m) (Fin r),
    ∃ (s : ExactGameSolution R.toIntGame) (v : Fin n → ℝ) (d : Fin n → ℕ)
        (p : ℕ) (a : Fin n → ℕ),
      let A := R.toIntGame.roundMatrix s.despotPolicy s.tribunePolicy
      (∀ τ i, payoff R (minPos R s.despotPolicy) τ i ≤ v i) ∧
      (∀ σ i, v i ≤ payoff R σ (maxPos R s.tribunePolicy) i) ∧
      (∀ i, 0 < v i ∧
        Isolates ((polyListToPoly (s.valuePolyCoeffs i)).comp (C (R.commonDenom : ℤ) * X))
          (v i) (unscale R.commonDenom (box p (a i)))) ∧
      (∀ i, d i < n ∧ HasChain (arc A) (criticalAt A i) i (d i) ∧
        ∀ k, HasChain (arc A) (criticalAt A i) i k → k ≤ d i) ∧
      Realizes M c e (encodeRatGame R) (reportCode R s d p a) := by
  obtain ⟨M,c,e,run⟩ := machine_of_unary (f := reportBits) reportBits_poly
  refine ⟨M,c,e,?_⟩
  intro n m r hn hm hr R
  let G := R.toIntGame
  let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
  let A := G.roundMatrix s.despotPolicy s.tribunePolicy
  let v := fun i => stateRadius A i / (R.commonDenom : ℝ)
  have hs := Contract.complete_history_and_interval hn hm hr R
  refine ⟨s,v,matrixDegree A,precision n (canonicalBitWidth G),center (internalInput G),
    hs.1,hs.2.1,?_,fun i => ⟨matrixDegree_lt A i,matrixDegree_maximal A i⟩,?_⟩
  · intro i
    have hpos : ∀ j, ∃ k, 0 < A j k := by
      intro j
      by_contra! h
      have hz : ∀ k, A j k = 0 := fun k => Nat.eq_zero_of_le_zero (h k)
      have hp : 0 < ∑ k, A j k := G.weight_pos (s.tribunePolicy.val (s.despotPolicy.val j))
      simp [hz] at hp
    have hK : (0:ℝ) < R.commonDenom := by exact_mod_cast R.commonDenom_pos
    have hρ := stateRadius_ge_one (radiusLaws_inst (Fin n)) A hpos i
    have hv : ValidContractionAnswer (internalInput G).game (internalInput G).oracleVec :=
      fearnleyContractionAnswerPoly_valid hn G
    exact ⟨div_pos (zero_lt_one.trans_le hρ) hK,
      unscale_spec _ _ _ _ R.commonDenom_pos (center_spec (internalInput G) hv i)⟩
  · have h := run (encodeRatGame R)
    rw [reportBits_spec hn hm hr R] at h
    exact h

end EntropyGames.Growth
