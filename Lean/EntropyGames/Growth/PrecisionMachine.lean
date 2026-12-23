import EntropyGames.Growth.Calibrated

/-!
# Finer discount, rational inputs and structural degrees

All bit computations use the original rational input. The reporting theorem
quantifies the machine and the two polynomial constants before the dimension.
Its order field counts critical components in the selected round matrix.
-/
namespace EntropyGames.Growth
open Polynomial Isolation TM2 TM2.BitPolyAlgebra TM2.BitPolyDyadic Fearnley FullHistory
set_option autoImplicit false

def fineRun (x : Word) : Word :=
  packPair (denominatorTape x) (annotated (recover (padBits (scaledGame x))))

theorem fineRun_poly : BitPoly (fun v : Env 1 => fineRun (v 0)) := by
  have h : BitPoly (fun v : Env 1 => annotated (v 0)) :=
    BitPoly.packPair joint_poly centers_poly
  have hp := unary_comp padBits scaledGame padBits_poly scaledGame_poly
  exact BitPoly.packPair denominator_poly
    (unary_comp annotated (fun x => recover (padBits (scaledGame x))) h (recover_poly hp))

variable {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (R : RatGame (Fin n) (Fin m) (Fin r))

include hn hm hr in
theorem fineRun_spec :
    let G := R.toIntGame
    let H := fineGame hn G
    let p := precision n (canonicalBitWidth H)
    fineRun (encodeRatGame R) = reportCode R (fineSolution hn G)
      (matrixDegree (fineMatrix hn G)) p (center (internalInput H)) := by
  intro G H p
  have hv : ValidContractionAnswer (internalInput H).game (internalInput H).oracleVec :=
    fearnleyContractionAnswerPoly_valid hn H
  have hr' : 0 < r + extra G := by omega
  unfold fineRun annotated reportCode
  rw [denominator_spec,scaledGame_spec,padBits_spec G hn]
  change packPair _ (packPair (joint (recover (encodeIntGame H))) (centersTape (recover (encodeIntGame H)))) = _
  rw [recover_eq hn hm hr' H,centers_spec _ hv,joint,
    TM2.BitPolySolver.entropyGameSolverBits_correct _ hv,codes_spec _ hv,fineMatrix_eq hn G]
  rfl

include hn in
theorem fine_saddle :
    let G := R.toIntGame
    let s := fineSolution hn G
    let v := fun i => stateRadius (fineMatrix hn G) i / (R.commonDenom : ℝ)
    (∀ τ i, payoff R (minPos R s.despotPolicy) τ i ≤ v i) ∧
    (∀ σ i, v i ≤ payoff R σ (maxPos R s.tribunePolicy) i) := by
  intro G s v
  have hK : (0:ℝ) < R.commonDenom := by exact_mod_cast R.commonDenom_pos
  have hs := fine_optimal hn G
  apply transfer_saddle
  constructor
  · intro τ i
    rw [ratHistoryPayoff_eq_div]
    exact div_le_div_of_nonneg_right (hs.1 τ i) hK.le
  · intro σ i
    rw [ratHistoryPayoff_eq_div]
    exact div_le_div_of_nonneg_right (hs.2 σ i) hK.le

include hn in
theorem fine_roots (i : Fin n) :
    let G := R.toIntGame
    let H := fineGame hn G
    let s := fineSolution hn G
    let A := fineMatrix hn G
    let p := precision n (canonicalBitWidth H)
    let a := center (internalInput H)
    let f := polyListToPoly (s.valuePolyCoeffs i)
    0 < stateRadius A i / (R.commonDenom : ℝ) ∧ f.Monic ∧ f.natDegree ≤ n ∧
      Isolates (f.comp (C (R.commonDenom : ℤ) * X)) (stateRadius A i / R.commonDenom)
        (unscale R.commonDenom (box p (a i))) := by
  intro G H s A p a f
  have hK : (0:ℝ) < R.commonDenom := by exact_mod_cast R.commonDenom_pos
  have hpos : ∀ j, ∃ l, 0 < A j l := by
    intro j
    by_contra! h
    have hz : ∀ l, A j l = 0 := fun l => Nat.eq_zero_of_le_zero (h l)
    have hp : 0 < ∑ l, A j l := G.weight_pos (s.tribunePolicy.val (s.despotPolicy.val j))
    simp [hz] at hp
  have hρ := stateRadius_ge_one (radiusLaws_inst (Fin n)) A hpos i
  have hv := fearnleyContractionAnswerPoly_valid hn H
  have hp := (solveIntGameFast_correct H _ hv).2 i
  refine ⟨div_pos (zero_lt_one.trans_le hρ) hK,hp.1,hp.2.1,?_⟩
  rw [show A = chosenMatrix (internalInput H) from fineMatrix_eq hn G]
  exact unscale_spec _ _ _ _ R.commonDenom_pos (center_spec (internalInput H) hv i)

/-- A structural statement with no assumed algorithm, matrix data or row witnesses. -/
theorem fine_machine :
    ∃ (M : FiniteAlphabetMachine) (c e : ℕ),
    ∀ {n m r : ℕ}, 0 < n → 0 < m → 0 < r →
    ∀ R : RatGame (Fin n) (Fin m) (Fin r),
    ∃ (s : ExactGameSolution R.toIntGame) (d : Fin n → ℕ) (p : ℕ) (a : Fin n → ℕ)
        (δ : ℝ) (x : Fin n → ℝ),
      let G := R.toIntGame
      let A := G.roundMatrix s.despotPolicy s.tribunePolicy
      let v := fun i => stateRadius A i / (R.commonDenom : ℝ)
      (0 < δ ∧ δ ≤ 1/4 ∧
        100 * Real.log ((2 * (2:ℝ)^canonicalBitWidth G) ^ (12*n^3)) ≤ Real.log (1/δ) ∧
        LocalRows G s x δ) ∧
      (∀ τ i, payoff R (minPos R s.despotPolicy) τ i ≤ v i) ∧
      (∀ σ i, v i ≤ payoff R σ (maxPos R s.tribunePolicy) i) ∧
      (∀ i, let f := polyListToPoly (s.valuePolyCoeffs i)
            0 < v i ∧ f.Monic ∧ f.natDegree ≤ n ∧
            Isolates (f.comp (C (R.commonDenom : ℤ) * X))
              (v i) (unscale R.commonDenom (box p (a i)))) ∧
      (∀ i, d i < n ∧ HasChain (arc A) (criticalAt A i) i (d i) ∧
        ∀ k, HasChain (arc A) (criticalAt A i) i k → k ≤ d i) ∧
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
    center (internalInput H),fineDelta hn G,fineVector hn G,
    fine_valid hn G,hs.1,hs.2,fine_roots hn R,fun i =>
      ⟨matrixDegree_lt A i,matrixDegree_maximal A i⟩,h⟩

end EntropyGames.Growth
