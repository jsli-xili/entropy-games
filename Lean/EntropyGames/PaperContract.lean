import EntropyGames.PaperTheorems
import EntropyGames.Protocol
import EntropyGames.FullHistory

/- A solver-independent interface for the original growth-rate problem.
   The statement contains no solver, fixed-point witness or assumed radius laws.
   Rational isolating intervals are postprocessed, not part of the output tape. -/
namespace EntropyGames.Contract
open Polynomial TM2 TM2.BitPolyDyadic TM2.BitPolyOracleEval TM2.BitStackTM
open FullHistory
set_option autoImplicit false

def Answer (o : Ordering) (v : ℝ) (q : ℚ) : Prop :=
  (o = .lt ↔ v < q) ∧ (o = .eq ↔ v = q) ∧ (o = .gt ↔ (q : ℝ) < v)

private theorem exhaustive {o : Ordering} {x : ℝ} {q : ℚ}
    (h : (o = .lt → x < q) ∧ (o = .eq → x = q) ∧ (o = .gt → (q : ℝ) < x)) :
    Answer o x q := by
  rcases h with ⟨hl,he,hg⟩
  cases o with
  | lt =>
    have h := hl rfl
    simp [Answer,h,h.ne,not_lt.mpr h.le]
  | eq => simp [Answer,he rfl]
  | gt =>
    have h := hg rfl
    simp [Answer,h,h.ne',not_lt.mpr h.le]

def Runs (M : FiniteAlphabetMachine) (x y : List Bool) (bound : ℕ) : Prop :=
  let start := Turing.initList M.tm (x.map M.inputAlphabet.invFun)
  let stop := Turing.haltList M.tm (y.map M.outputAlphabet.invFun)
  ∃ t : ℕ, t ≤ bound ∧
    (flip bind M.tm.step)^[t] (some start) = some stop ∧
    ∀ k ≤ t, ∀ c, (flip bind M.tm.step)^[k] (some start) = some c →
      tm2CfgSpace M.tm c ≤ bound

private theorem runs_of_witness (M : FiniteAlphabetMachine) (x y : List Bool) (B : ℕ)
    (w : Nonempty (TM2OutputsInTimeSpace M.tm (x.map M.inputAlphabet.invFun)
      (some (y.map M.outputAlphabet.invFun)) B B)) : Runs M x y B := by
  obtain ⟨w⟩ := w
  exact ⟨w.toTime.steps, w.toTime.steps_le_m, w.toTime.evals_in_steps, w.space_le⟩

theorem paper_rate_contract :
    ∃ (M : FiniteAlphabetMachine) (c d : ℕ),
    ∀ {n m r : ℕ} (hn : 0 < n), 0 < m → 0 < r →
    ∀ R : RatGame (Fin n) (Fin m) (Fin r),
    ∃ (s : ExactGameSolution R.toIntGame) (v : Fin n → ℝ),
      (∀ τ i, payoff R (minPos R s.despotPolicy) τ i ≤ v i) ∧
      (∀ σ i, v i ≤ payoff R σ (maxPos R s.tribunePolicy) i) ∧
      (∀ i, 0 < v i ∧
        let p := polyListToPoly (s.valuePolyCoeffs i)
        let K := (R.commonDenom : ℝ)
        p.Monic ∧ p.natDegree ≤ n ∧
        (p.map (Int.castRingHom ℂ)).IsRoot ((K * v i : ℝ) : ℂ) ∧
        (∀ z : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (z : ℂ) → z ≤ K * v i)) ∧
      ∀ q : ℚ, ∃ (o : Fin n → Ordering) (z : Ordering),
        (∀ i, Answer (o i) (v i) q) ∧
        Answer z (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ v) q ∧
        let x := encodeRatGame R ++ encodeRat q
        Runs M x (output s o z) (c * (x.length + 1)^d) := by
  obtain ⟨M,c,d,h⟩ := paper_theorem1_monolithic_zero_oracle_finTM2_time_space_rat
  refine ⟨M,c,d,?_⟩
  intro n m r hn hm hr R
  let G := R.toIntGame
  let s := solveIntGameFast G (Fearnley.fearnleyContractionAnswerPoly G)
  let A := G.roundMatrix s.despotPolicy s.tribunePolicy
  let v := fun i => stateRadius A i / (R.commonDenom : ℝ)
  have hs := transfer_saddle R s.despotPolicy s.tribunePolicy v (h hn hm hr R 0).2.1
  refine ⟨s,v,hs.1,hs.2,?_,?_⟩
  · intro i
    have hK : (0 : ℝ) < R.commonDenom := by exact_mod_cast R.commonDenom_pos
    have hpos : ∀ a, ∃ j, 0 < A a j := by
      intro a
      by_contra! h'
      have hz : ∀ j, A a j = 0 := fun j => Nat.eq_zero_of_le_zero (h' j)
      have hp : 0 < ∑ j, A a j := G.weight_pos (s.tribunePolicy.val (s.despotPolicy.val a))
      simp [hz] at hp
    have hsr := stateRadius_ge_one (radiusLaws_inst (Fin n)) A hpos i
    refine ⟨div_pos (zero_lt_one.trans_le hsr) hK,?_⟩
    dsimp only [v]
    rw [mul_div_cancel₀ _ hK.ne']
    exact (h hn hm hr R 0).2.2.1 i
  · intro q
    let o := fun i => compareStateRadiusRat A i (canonicalRowBound G) ((R.commonDenom : ℚ) * q)
    have hq := h hn hm hr R q
    refine ⟨o,freeInitialOrdering o,fun i => exhaustive (hq.2.2.2.1 i),?_,?_⟩
    · exact exhaustive hq.2.2.2.2.2.2
    · exact runs_of_witness M _ _ _ hq.1

end EntropyGames.Contract
