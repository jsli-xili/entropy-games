import EntropyGames.PaperTheorems
import EntropyGames.FullHistory
import EntropyGames.Isolation

/- Specialize the history and isolation lemmas to the policies and coefficients returned by
   the actual rational-input machine. The open isolating interval is computed
   in a separate postprocessing step. -/
namespace EntropyGames.Contract
open Polynomial TM2.BitPolyDyadic FullHistory Isolation
set_option autoImplicit false

theorem complete_history_and_interval {n m r : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hr : 0 < r) (R : RatGame (Fin n) (Fin m) (Fin r)) :
    let G := R.toIntGame
    let x := Fearnley.fearnleyContractionAnswerPoly G
    let sol := solveIntGameFast G x
    let M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    let v := fun i => stateRadius M i / (R.commonDenom : ℝ)
    (∀ τ i, payoff R (minPos R sol.despotPolicy) τ i ≤ v i) ∧
    (∀ σ i, v i ≤ payoff R σ (maxPos R sol.tribunePolicy) i) ∧
    (∀ i, Isolates ((polyListToPoly (sol.valuePolyCoeffs i)).comp
        (C (R.commonDenom : ℤ) * X)) (v i)
      (unscale R.commonDenom (interval G M i))) ∧
    steps (canonicalBitWidth G) n ≤ 8 * (explicitIntGameSize G + 1)^3 := by
  intro G x sol M v
  obtain ⟨_, _, _, h⟩ := paper_theorem1_monolithic_zero_oracle_finTM2_time_space_rat
  have hs := transfer_saddle R sol.despotPolicy sol.tribunePolicy v (h hn hm hr R 0).2.1
  exact ⟨hs.1, hs.2, rational_interval_spec R x, steps_bound G⟩

end EntropyGames.Contract
