import EntropyGames.GeneralSeparation
import EntropyGames.MachineRealization
import EntropyGames.TM2.BitPolySolver
import EntropyGames.TM2.BitPolyRatSolver
import EntropyGames.TM2.BitPolyOracleEval
import EntropyGames.Fearnley.ContractionSolver
import EntropyGames.TM2.BitPolyFearnleySolver

/-!
# Spectral comparison and the growth-rate algorithm

This module proves the comparison, determinacy, and finite-machine
results used to compute exponential rates. The exact growth-order
theorem, including the polynomial degree, is in Statements.ExactGrowth.
-/

namespace EntropyGames

open scoped BigOperators
open Polynomial
open EntropyGames.TM2
open EntropyGames.TM2.BitStackTM
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolySolver
open EntropyGames.TM2.BitPolyRatSolver
open EntropyGames.TM2.BitPolyOracleEval

set_option autoImplicit false

/-! ## Unconditional mathematical results -/

/-- **Lemma 2 (Unconditional statewise spectral comparison).**
Discharges all matrix spectral radius laws unconditionally via `radiusLaws_inst`. -/
theorem paper_lemma2_spectral_comparison {I : Type*} [Fintype I]
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ i, 1 ≤ (∑ j : I, (M i j : ℝ)) ∧ (∑ j : I, (M i j : ℝ)) ≤ W) :
    ((∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) →
      ∀ i, Real.log (stateRadius M i) ≤ x i + spectralError (Fintype.card I) B W δ) ∧
    ((∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) →
      ∀ i, x i - spectralError (Fintype.card I) B W δ ≤ Real.log (stateRadius M i)) :=
  spectral_comparison_unconditional M x B W δ hW hB hd hd' hx hM

/-- **Game-specific corollary of Lemma 3.**
Any two distinct game log-payoffs are separated by at least `separationGap n W`. -/
theorem paper_lemma3_eigenvalue_separation {D T P : Type*} [Fintype D]
    (G : Game D T P) (W : ℝ)
    (hW : 1 ≤ W) (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (s t s' t') (i : D) (hne : G.logPayoff s t i ≠ G.logPayoff s' t' i) :
    separationGap (Fintype.card D) W ≤ |G.logPayoff s t i - G.logPayoff s' t' i| :=
  game_logPayoff_separation G W hW hM s t s' t' i hne

/-- **Unconditional history-dependent positional determinacy.**
Every finite entropy game admits a pair of positional policies `(s, t)` that is
simultaneously optimal against all history-dependent opponents from every
initial state `i`. -/
theorem paper_history_determinacy {D T P : Type*} [Fintype D] [Fintype P]
    (G : Game D T P) :
    ∃ (s : G.DespotPolicy) (t : G.TribunePolicy),
      (∀ (τ : TribuneHistoryStrategy G) (i : D),
        historyPayoff G (DespotPolicy.toHistory s) τ i ≤
        historyPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i) ∧
      (∀ (σ : DespotHistoryStrategy G) (i : D),
        historyPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i ≤
        historyPayoff G σ (TribunePolicy.toHistory t) i) := by
  obtain ⟨s, t, hsaddle⟩ := exists_optimal_positional_strategies G
  exact ⟨s, t, positional_saddle_optimal_against_history G s t hsaddle⟩

/-! ## End-to-end algorithmic and machine-level theorems -/

/-- **Theorem 1 (Computable exact recovery for integer- and rational-weight games).**
Combines the explicit polynomial dyadic parameter bound, existence of valid
rational contraction-oracle answers, history-dependent positional optimality,
exact monic integer characteristic polynomials, and exact computable rational
threshold comparison for both integer-weight (`Game`) and rational-weight
(`RatGame`) entropy games. -/
theorem paper_theorem1_exact_int_and_rat :
    (∀ {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)),
      canonicalDyadicK G ≤ 20 * (explicitIntGameSize G + 1) ^ 3 ∧
      (∃ x : Fin n → ℚ, ValidContractionAnswer G x) ∧
      (∀ x : Fin n → ℚ, ValidContractionAnswer G x →
        let sol := solveIntGameCanonical G x
        let M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
        ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
            historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius M i) ∧
         (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
            stateRadius M i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius M i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius M i)) ∧
        (∀ (i : Fin n) (q : ℚ),
          (compareStateRadiusRat M i (canonicalRowBound G) q = Ordering.lt ↔ stateRadius M i < (q : ℝ)) ∧
          (compareStateRadiusRat M i (canonicalRowBound G) q = Ordering.eq ↔ stateRadius M i = (q : ℝ)) ∧
          (compareStateRadiusRat M i (canonicalRowBound G) q = Ordering.gt ↔ (q : ℝ) < stateRadius M i)))) ∧
    (∀ {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)),
      let G := R.toIntGame
      let K := R.commonDenom
      (0 < K) ∧
      (∃ x : Fin n → ℚ, ValidContractionAnswer G x) ∧
      (∀ x : Fin n → ℚ, ValidContractionAnswer G x →
        let sol := solveIntGameCanonical G x
        let M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
        ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
            ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
            stateRadius M i / (K : ℝ)) ∧
         (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
            stateRadius M i / (K : ℝ) ≤
            ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ (i : Fin n) (q : ℚ),
          (compareStateRadiusRat M i (canonicalRowBound G) ((K : ℚ) * q) = Ordering.lt ↔
            stateRadius M i / (K : ℝ) < (q : ℝ)) ∧
          (compareStateRadiusRat M i (canonicalRowBound G) ((K : ℚ) * q) = Ordering.eq ↔
            stateRadius M i / (K : ℝ) = (q : ℝ)) ∧
          (compareStateRadiusRat M i (canonicalRowBound G) ((K : ℚ) * q) = Ordering.gt ↔
            (q : ℝ) < stateRadius M i / (K : ℝ))))) :=
  ⟨fun G => entropy_games_end_to_end_int G, fun R => entropy_games_end_to_end_rat R⟩

/-- **Theorem 1 (Unconditional `Turing.FinTM2` machine-level polynomial-time solver).**
There exists a concrete finite-alphabet Turing machine `M : FiniteAlphabetMachine`
(`Turing.FinTM2`) and fixed universal constants `C, D : ℕ` (quantified before all
games and dimensions, with zero external realization assumptions) such that on
every prefix-free binary input `x = encodeBundledOracleInput inp` with
`ValidContractionAnswer inp.game inp.oracleVec`, `M` halts within
`C * (x.length + 1) ^ D` `Turing.TM2OutputsInTime` steps and outputs
`encodeExactSolution sol`, encoding simultaneously optimal positional strategies
against all history-dependent opponents and exact monic integer characteristic
polynomials for every initial state. -/
theorem paper_theorem1_finTM2_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledOracleInput),
        ValidContractionAnswer inp.game inp.oracleVec →
        let x := encodeBundledOracleInput inp
        let sol := solveIntGameFast inp.game inp.oracleVec
        let Mmat := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game) (i : Fin inp.n),
            historyPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
         (∀ (σ : DespotHistoryStrategy inp.game) (i : Fin inp.n),
            stateRadius Mmat i ≤ historyPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) :=
  entropy_games_finTM2_unconditional

/-- **Theorem 1 (Unconditional `Turing.FinTM2` simultaneous bit-time and peak stack space, integer games).**
Upgrades `paper_theorem1_finTM2_unconditional` to simultaneous polynomial bit-time
AND polynomial peak total stack space (`TM2OutputsInTimeSpace`) on a single
`FiniteAlphabetMachine` (`Turing.FinTM2`). -/
theorem paper_theorem1_finTM2_time_space_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledOracleInput),
        ValidContractionAnswer inp.game inp.oracleVec →
        let x := encodeBundledOracleInput inp
        let sol := solveIntGameFast inp.game inp.oracleVec
        let Mmat := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game) (i : Fin inp.n),
            historyPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
         (∀ (σ : DespotHistoryStrategy inp.game) (i : Fin inp.n),
            stateRadius Mmat i ≤ historyPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) :=
  entropy_games_finTM2_time_space_unconditional

/-- **Theorem 1 (Unconditional `Turing.FinTM2` simultaneous bit-time and peak stack space, rational games + threshold).**
There exists a single concrete finite-alphabet Turing machine `M : FiniteAlphabetMachine`
(`Turing.FinTM2`) and universal constants `C, D : ℕ` (independent of all games, dimensions,
weights, and thresholds) that, given any rational-weight entropy game `R`, valid contraction-oracle
vector `oracleVec`, and rational threshold `q : ℚ`, clears denominators on-tape, extracts
optimal positional strategies against all history-dependent opponents, computes exact monic
integer characteristic polynomials, and decides `v_i < q`, `v_i = q`, or `v_i > q` for every
state `i`, all within simultaneous polynomial bit-time and peak total stack space
`C * (|x| + 1) ^ D`. -/
theorem paper_theorem1_rat_finTM2_time_space_unconditional :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : BundledRatOracleInput),
        ValidContractionAnswer inp.game.toIntGame inp.oracleVec →
        let x := encodeBundledRatOracleInput inp
        let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
        let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (inp.game.commonDenom : ℝ)
        let ord : Fin inp.n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold)
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            ratHistoryPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin inp.n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (inp.threshold : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (inp.threshold : ℝ)) ∧
          (ord i = Ordering.gt → (inp.threshold : ℝ) < stateRadius Mmat i / K)) :=
  entropy_games_rat_finTM2_time_space_unconditional

/-- **Theorem 1 (Pre-Oracle `Turing.FinTM2` Discounted-Operator Evaluator, Time + Space)**:
Concrete finite-alphabet `Turing.FinTM2` machine `M_eval` that evaluates the rescaled `[0, 1]^n`
discounted operator `z ↦ G_δ(B z) / B` to any requested dyadic accuracy `2^{-q}` in simultaneous
polynomial bit-time and peak total stack space (`TM2OutputsInTimeSpace`). -/
theorem paper_theorem1_oracle_eval_finTM2_time_space_unconditional :
    ∃ (M_eval : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : OracleQueryInput),
        (∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) →
        let x := encodeOracleQueryInput inp
        let d : Fin inp.n → ℕ := evalDiscountedFPQ inp.game inp.queryVec inp.prec
        Nonempty (TM2OutputsInTimeSpace M_eval.tm
          (x.map M_eval.inputAlphabet.invFun)
          (some ((EntropyGames.encodeList EntropyGames.encodeNat ((List.finRange inp.n).map d)).map
            M_eval.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        (∀ i : Fin inp.n,
          |(d i : ℝ) / (2 : ℝ) ^ (inp.prec + 1) -
            rescaledDiscounted inp.game (fun j => (inp.queryVec j : ℝ)) i| ≤
            (2 : ℝ)⁻¹ ^ inp.prec) :=
  discounted_oracle_eval_finTM2_time_space_unconditional

/-- **Theorem 1 (Complete End-to-End One-Call Fearnley Reduction on `Turing.FinTM2`, Time + Space)**:
Pairs BOTH concrete finite-alphabet `Turing.FinTM2` machines in Theorem 1:
(1) the `[0, 1]^n` `(1 - δ)`-contraction, polynomial Fearnley mesh `fearnleyMeshK G ≤ 68 * (|G| + 1)^3`,
and rescaling bridge `z ↦ B · z` into `ValidContractionAnswer`;
(2) the pre-oracle dyadic evaluator `M_eval` in simultaneous polynomial bit-time and peak stack space;
(3) the post-oracle rational-weight + exact rational threshold solver `M_solve` in simultaneous
polynomial bit-time and peak stack space. -/
theorem paper_theorem1_fearnley_reduction_finTM2_time_space :
    ∃ (M_eval M_solve : FiniteAlphabetMachine) (C D : ℕ),
      (∀ {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)),
        let δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
        (∀ z, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → ∀ i, 0 ≤ rescaledDiscounted G z i ∧ rescaledDiscounted G z i ≤ 1) ∧
        (∀ z₁ z₂ (d : ℝ), 0 ≤ d → (∀ j, |z₁ j - z₂ j| ≤ d) →
          ∀ i, |rescaledDiscounted G z₁ i - rescaledDiscounted G z₂ i| ≤ (1 - δ) * d) ∧
        fearnleyMeshK G ≤ 68 * (explicitIntGameSize G + 1) ^ 3 ∧
        (2 : ℝ)⁻¹ ^ fearnleyMeshK G ≤
          δ * (δ ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 16 ∧
        (∀ z : Fin n → ℚ,
          (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
          (∀ i, |rescaledDiscounted G (fun j => (z j : ℝ)) i - (z i : ℝ)| ≤
            δ ^ 2 / (2 * (canonicalBitWidth G : ℝ))) →
          ValidContractionAnswer G (fun j => (canonicalBitWidth G : ℚ) * z j))) ∧
      (∀ (inp : OracleQueryInput),
        (∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) →
        let x := encodeOracleQueryInput inp
        let d : Fin inp.n → ℕ := evalDiscountedFPQ inp.game inp.queryVec inp.prec
        Nonempty (TM2OutputsInTimeSpace M_eval.tm
          (x.map M_eval.inputAlphabet.invFun)
          (some ((EntropyGames.encodeList EntropyGames.encodeNat ((List.finRange inp.n).map d)).map
            M_eval.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        (∀ i : Fin inp.n,
          |(d i : ℝ) / (2 : ℝ) ^ (inp.prec + 1) -
            rescaledDiscounted inp.game (fun j => (inp.queryVec j : ℝ)) i| ≤
            (2 : ℝ)⁻¹ ^ inp.prec)) ∧
      (∀ (inp : BundledRatOracleInput),
        ValidContractionAnswer inp.game.toIntGame inp.oracleVec →
        let x := encodeBundledRatOracleInput inp
        let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
        let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (inp.game.commonDenom : ℝ)
        let ord : Fin inp.n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold)
        Nonempty (TM2OutputsInTimeSpace M_solve.tm
          (x.map M_solve.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord).map M_solve.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            ratHistoryPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin inp.n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (inp.threshold : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (inp.threshold : ℝ)) ∧
          (ord i = Ordering.gt → (inp.threshold : ℝ) < stateRadius Mmat i / K))) :=
  entropy_games_fearnley_reduction_finTM2_time_space

/-- **Theorem 1 (Direct Rational-Weight Pre-Oracle `Turing.FinTM2` Evaluator, Time + Space)**:
A single concrete finite-alphabet `Turing.FinTM2` machine `M_eval` clears rational denominators on-tape
and evaluates the rescaled `[0, 1]^n` discounted operator `rescaledDiscounted R.toIntGame z` to arbitrary
dyadic precision `2^{-q}` in simultaneous polynomial bit-time and peak total stack space. -/
theorem paper_theorem1_rat_oracle_eval_finTM2_time_space_unconditional :
    ∃ (M_eval : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (inp : RatOracleQueryInput),
        (∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) →
        let x := encodeRatOracleQueryInput inp
        let d : Fin inp.n → ℕ := evalDiscountedFPQ inp.game.toIntGame inp.queryVec inp.prec
        Nonempty (TM2OutputsInTimeSpace M_eval.tm
          (x.map M_eval.inputAlphabet.invFun)
          (some ((EntropyGames.encodeList EntropyGames.encodeNat ((List.finRange inp.n).map d)).map
            M_eval.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        (∀ i : Fin inp.n,
          |(d i : ℝ) / (2 : ℝ) ^ (inp.prec + 1) -
            rescaledDiscounted inp.game.toIntGame (fun j => (inp.queryVec j : ℝ)) i| ≤
            (2 : ℝ)⁻¹ ^ inp.prec) :=
  rat_discounted_oracle_eval_finTM2_time_space_unconditional

/-- **Theorem 1 (Ultimate Rational-Weight + Free-Initial-State One-Call Fearnley Reduction on `Turing.FinTM2`)**:
Pairs BOTH concrete finite-alphabet `Turing.FinTM2` machines directly on **raw rational-weight games** `R`
in simultaneous polynomial bit-time and peak total stack space, including fixed-initial-state optimal
positional strategies, certified monic value polynomials, exact per-state threshold decisions (`v_i ⋚ q`),
AND the Section 1 free-initial-state saddle-point value `max_i v_i` with its exact bit-level threshold
decision (`max_i v_i ⋚ q`). -/
theorem paper_theorem1_rat_fearnley_reduction_finTM2_time_space :
    ∃ (M_eval M_solve : FiniteAlphabetMachine) (C D : ℕ),
      (∀ {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)),
        let G := R.toIntGame
        let δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
        (∀ z, (∀ i, 0 ≤ z i ∧ z i ≤ 1) → ∀ i, 0 ≤ rescaledDiscounted G z i ∧ rescaledDiscounted G z i ≤ 1) ∧
        (∀ z₁ z₂ (d : ℝ), 0 ≤ d → (∀ j, |z₁ j - z₂ j| ≤ d) →
          ∀ i, |rescaledDiscounted G z₁ i - rescaledDiscounted G z₂ i| ≤ (1 - δ) * d) ∧
        fearnleyMeshK G ≤ 68 * (explicitIntGameSize G + 1) ^ 3 ∧
        (2 : ℝ)⁻¹ ^ fearnleyMeshK G ≤
          δ * (δ ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 16 ∧
        (∀ z : Fin n → ℚ,
          (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
          (∀ i, |rescaledDiscounted G (fun j => (z j : ℝ)) i - (z i : ℝ)| ≤
            δ ^ 2 / (2 * (canonicalBitWidth G : ℝ))) →
          ValidContractionAnswer G (fun j => (canonicalBitWidth G : ℚ) * z j))) ∧
      (∀ (inp : RatOracleQueryInput),
        (∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) →
        let x := encodeRatOracleQueryInput inp
        let d : Fin inp.n → ℕ := evalDiscountedFPQ inp.game.toIntGame inp.queryVec inp.prec
        Nonempty (TM2OutputsInTimeSpace M_eval.tm
          (x.map M_eval.inputAlphabet.invFun)
          (some ((EntropyGames.encodeList EntropyGames.encodeNat ((List.finRange inp.n).map d)).map
            M_eval.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        (∀ i : Fin inp.n,
          |(d i : ℝ) / (2 : ℝ) ^ (inp.prec + 1) -
            rescaledDiscounted inp.game.toIntGame (fun j => (inp.queryVec j : ℝ)) i| ≤
            (2 : ℝ)⁻¹ ^ inp.prec)) ∧
      (∀ (inp : BundledRatOracleInput),
        ValidContractionAnswer inp.game.toIntGame inp.oracleVec →
        let x := encodeBundledRatOracleInput inp
        let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
        let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (inp.game.commonDenom : ℝ)
        let ord : Fin inp.n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold)
        Nonempty (TM2OutputsInTimeSpace M_solve.tm
          (x.map M_solve.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord ++
              BitPolyThreshold.encodeOrdering (freeInitialOrdering ord)).map
            M_solve.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            ratHistoryPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy inp.game.toIntGame) (i : Fin inp.n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin inp.n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (inp.threshold : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (inp.threshold : ℝ)) ∧
          (ord i = Ordering.gt → (inp.threshold : ℝ) < stateRadius Mmat i / K)) ∧
        (∀ hn : 0 < inp.n,
          (∀ (i : Fin inp.n) (τ : TribuneHistoryStrategy inp.game.toIntGame),
            ratHistoryPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy) ∧
          (∃ i_star : Fin inp.n, ∀ (σ : DespotHistoryStrategy inp.game.toIntGame),
            freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy ≤
              ratHistoryPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i_star) ∧
          (freeInitialOrdering ord = Ordering.lt →
            freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy < (inp.threshold : ℝ)) ∧
          (freeInitialOrdering ord = Ordering.eq →
            freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy = (inp.threshold : ℝ)) ∧
          (freeInitialOrdering ord = Ordering.gt →
            (inp.threshold : ℝ) < freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy))) :=
  entropy_games_rat_fearnley_reduction_finTM2_time_space


/-! ## Zero-Oracle Fearnley $L_\infty$-Contraction Solver (No External Black-Box Oracle) -/

/-- **Contraction solver for the discounted maps of entropy games**:
For every integer-weight entropy game `G : Game (Fin n) (Fin m) (Fin r)` with `0 < n`,
the fully formalized computable solver `Fearnley.fearnleyContractionAnswer G` produces a
rational vector unconditionally satisfying `ValidContractionAnswer G` — eliminating the
external $L_\infty$-contraction black-box oracle completely. -/
theorem paper_fearnley_contraction_solver_unconditional {n m r : ℕ} (hn : 0 < n)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    ValidContractionAnswer G (Fearnley.fearnleyContractionAnswer G) :=
  Fearnley.fearnleyContractionAnswer_valid hn G

/-- **Theorem 1 (Unconditional Zero-Oracle Exact Solver — Integer-Weight Games)**:
Given ONLY `G : Game (Fin n) (Fin m) (Fin r)` (`0 < n`) with **zero external oracle input**,
`Fearnley.solveIntGameZeroOracle G` computes simultaneously optimal positional strategies
against all history-dependent opponents, exact monic integer characteristic polynomials
whose largest real root is the game value from each state, and exact computable rational
threshold comparisons (`<`, `=`, `>`). -/
theorem paper_theorem1_zero_oracle_int {n m r : ℕ} (hn : 0 < n)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    let sol := Fearnley.solveIntGameZeroOracle G
    let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
        historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
     (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
        stateRadius Mmat i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
    (∀ i : Fin n,
      let p := polyListToPoly (sol.valuePolyCoeffs i)
      p.Monic ∧
      p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
      (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
    (∀ (i : Fin n) (q : ℚ),
      (compareStateRadiusRat Mmat i (canonicalRowBound G) q = Ordering.lt ↔ stateRadius Mmat i < (q : ℝ)) ∧
      (compareStateRadiusRat Mmat i (canonicalRowBound G) q = Ordering.eq ↔ stateRadius Mmat i = (q : ℝ)) ∧
      (compareStateRadiusRat Mmat i (canonicalRowBound G) q = Ordering.gt ↔ (q : ℝ) < stateRadius Mmat i)) := by
  have hcore := Fearnley.solveIntGameZeroOracle_correct hn G
  refine ⟨hcore.1, hcore.2, fun i q => ?_⟩
  let sol := Fearnley.solveIntGameZeroOracle G
  let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
  have hpos : ∀ a : Fin n, ∃ b : Fin n, 0 < Mmat a b := fun a => by
    have hp := G.weight_pos (sol.tribunePolicy.val (sol.despotPolicy.val a))
    have hne : ∑ b : Fin n, Mmat a b ≠ 0 := Nat.ne_of_gt hp
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨b, Nat.pos_of_ne_zero hb⟩
  exact compareStateRadiusRat_correct Mmat i (canonicalRowBound G) q
    (Nat.one_le_pow _ 2 (by norm_num)) hpos
    (fun u => rowSum_le_two_pow_explicitSize G _)

/-- **Theorem 1 (Unconditional Zero-Oracle Exact Solver — Rational-Weight & Free-Initial-State Games)**:
Given ONLY a rational-weight entropy game `R : RatGame (Fin n) (Fin m) (Fin r)` (`0 < n`) with
**zero external oracle input**, `Fearnley.solveIntGameZeroOracle R.toIntGame` computes:
1. Simultaneously optimal positional strategies against all history-dependent opponents for every
   initial state `i` (with exact value `stateRadius Mmat i / R.commonDenom`).
2. Exact monic integer characteristic polynomials for the cleared integer game.
3. Exact computable rational threshold comparisons (`<`, `=`, `>`) for every fixed initial state `i`.
4. The Section 1 free-initial-state saddle-point value `max_i v_i` and its exact computable
   rational threshold comparison (`<`, `=`, `>`). -/
theorem paper_theorem1_zero_oracle_rat {n m r : ℕ} (hn : 0 < n)
    (R : RatGame (Fin n) (Fin m) (Fin r)) :
    let G := R.toIntGame
    let K : ℝ := (R.commonDenom : ℝ)
    let sol := Fearnley.solveIntGameZeroOracle G
    let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    (0 < R.commonDenom) ∧
    ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
        ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i / K) ∧
     (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
        stateRadius Mmat i / K ≤ ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
    (∀ i : Fin n,
      let p := polyListToPoly (sol.valuePolyCoeffs i)
      p.Monic ∧
      p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
      (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
    (∀ (i : Fin n) (q : ℚ),
      (compareStateRadiusRat Mmat i (canonicalRowBound G) ((R.commonDenom : ℚ) * q) = Ordering.lt ↔
        stateRadius Mmat i / K < (q : ℝ)) ∧
      (compareStateRadiusRat Mmat i (canonicalRowBound G) ((R.commonDenom : ℚ) * q) = Ordering.eq ↔
        stateRadius Mmat i / K = (q : ℝ)) ∧
      (compareStateRadiusRat Mmat i (canonicalRowBound G) ((R.commonDenom : ℚ) * q) = Ordering.gt ↔
        (q : ℝ) < stateRadius Mmat i / K)) ∧
    (∀ q : ℚ,
      let ord : Fin n → Ordering := fun i =>
        compareStateRadiusRat Mmat i (canonicalRowBound G) ((R.commonDenom : ℚ) * q)
      (∀ (i : Fin n) (τ : TribuneHistoryStrategy G),
        ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
          freeInitialValue R hn sol.despotPolicy sol.tribunePolicy) ∧
      (∃ i_star : Fin n, ∀ (σ : DespotHistoryStrategy G),
        freeInitialValue R hn sol.despotPolicy sol.tribunePolicy ≤
          ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i_star) ∧
      (freeInitialOrdering ord = Ordering.lt →
        freeInitialValue R hn sol.despotPolicy sol.tribunePolicy < (q : ℝ)) ∧
      (freeInitialOrdering ord = Ordering.eq →
        freeInitialValue R hn sol.despotPolicy sol.tribunePolicy = (q : ℝ)) ∧
      (freeInitialOrdering ord = Ordering.gt →
        (q : ℝ) < freeInitialValue R hn sol.despotPolicy sol.tribunePolicy)) := by
  have hx := Fearnley.fearnleyContractionAnswer_valid hn R.toIntGame
  have hfull := (entropy_games_rat_fearnley_reduction_finTM2_time_space)
  rcases hfull with ⟨M_eval, M_solve, C, D, _, _, hsolve⟩
  refine ⟨R.commonDenom_pos, ?_, ?_, ?_, ?_⟩
  · have hspec := hsolve ⟨n, m, r, R, Fearnley.fearnleyContractionAnswer R.toIntGame, 0⟩ hx
    exact hspec.2.1
  · have hspec := hsolve ⟨n, m, r, R, Fearnley.fearnleyContractionAnswer R.toIntGame, 0⟩ hx
    exact hspec.2.2.1
  · intro i q
    have hKpos : (0 : ℝ) < (R.commonDenom : ℝ) := by exact_mod_cast R.commonDenom_pos
    have hcmp := (paper_theorem1_zero_oracle_int hn R.toIntGame).2.2 i ((R.commonDenom : ℚ) * q)
    have hcast : (((R.commonDenom : ℚ) * q : ℚ) : ℝ) = (R.commonDenom : ℝ) * (q : ℝ) := by
      push_cast; ring
    rw [hcast] at hcmp
    refine ⟨?_, ?_, ?_⟩
    · rw [hcmp.1, div_lt_iff₀ hKpos, mul_comm]
    · rw [hcmp.2.1, div_eq_iff (ne_of_gt hKpos), mul_comm]
    · rw [hcmp.2.2, lt_div_iff₀ hKpos, mul_comm]
  · intro q
    have hspec := hsolve ⟨n, m, r, R, Fearnley.fearnleyContractionAnswer R.toIntGame, q⟩ hx
    exact hspec.2.2.2.2 hn


/-- **Main Theorem 1 (Monolithic Zero-Oracle `Turing.FinTM2` — Integer-Weight Games, Simultaneous
Polynomial Bit-Time & Peak Total Stack Space)**:
There exists a single concrete finite-alphabet `Turing.FinTM2` machine `M` and fixed universal
constants `C, D : ℕ` taking ONLY `encodeIntGame G` (no oracle vector in the input), halting
within `C * (|encodeIntGame G| + 1)^D` atomic `TM2` steps AND peak total stack space
`C * (|encodeIntGame G| + 1)^D`, and outputting optimal positional strategies against all
history-dependent opponents together with exact monic integer characteristic polynomials. -/
theorem paper_theorem1_monolithic_zero_oracle_finTM2_time_space_int :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ {n m r : ℕ} (_hn : 0 < n) (_hm : 0 < m) (_hr : 0 < r)
        (G : Game (Fin n) (Fin m) (Fin r)),
        let x := encodeIntGame G
        let sol := solveIntGameFast G (Fearnley.fearnleyContractionAnswerPoly G)
        let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (TM2.BitStackTM.TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
            historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
         (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
            stateRadius Mmat i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) :=
  TM2.BitPolyFearnleySolver.paper_theorem1_monolithic_zero_oracle_finTM2_time_space_int

/-- **Main Theorem 1 (Monolithic Zero-Oracle `Turing.FinTM2` — Rational-Weight Games with
Statewise & Free-Initial-State Threshold Decisions, Simultaneous Polynomial Bit-Time & Space)**:
There exists a single concrete finite-alphabet `Turing.FinTM2` machine `M` and fixed universal
constants `C, D : ℕ` taking ONLY `encodeRatGame R ++ encodeRat q` (no oracle vector in the input),
halting within `C * (|x| + 1)^D` atomic `TM2` steps AND peak total stack space `C * (|x| + 1)^D`,
and outputting optimal positional strategies, exact monic integer characteristic polynomials,
statewise threshold decisions `v_i ⋚ q`, and free-initial-state threshold decisions `max_i v_i ⋚ q`. -/
theorem paper_theorem1_monolithic_zero_oracle_finTM2_time_space_rat :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ {n m r : ℕ} (hn : 0 < n) (_hm : 0 < m) (_hr : 0 < r)
        (R : RatGame (Fin n) (Fin m) (Fin r)) (q : ℚ),
        let x := encodeRatGame R ++ encodeRat q
        let sol := solveIntGameFast R.toIntGame (Fearnley.fearnleyContractionAnswerPoly R.toIntGame)
        let Mmat := R.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (R.commonDenom : ℝ)
        let ord : Fin n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound R.toIntGame)
            ((R.commonDenom : ℚ) * q)
        Nonempty (TM2.BitStackTM.TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord ++
              TM2.BitPolyThreshold.encodeOrdering (freeInitialOrdering ord)).map
            M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy R.toIntGame) (i : Fin n),
            ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy R.toIntGame) (i : Fin n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (q : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (q : ℝ)) ∧
          (ord i = Ordering.gt → (q : ℝ) < stateRadius Mmat i / K)) ∧
        ((∀ (i : Fin n) (τ : TribuneHistoryStrategy R.toIntGame),
            ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              freeInitialValue R hn sol.despotPolicy sol.tribunePolicy) ∧
         (∃ i_star : Fin n, ∀ (σ : DespotHistoryStrategy R.toIntGame),
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy ≤
              ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i_star) ∧
         (freeInitialOrdering ord = Ordering.lt →
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy < (q : ℝ)) ∧
         (freeInitialOrdering ord = Ordering.eq →
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy = (q : ℝ)) ∧
         (freeInitialOrdering ord = Ordering.gt →
            (q : ℝ) < freeInitialValue R hn sol.despotPolicy sol.tribunePolicy)) :=
  TM2.BitPolyFearnleySolver.paper_theorem1_monolithic_zero_oracle_finTM2_time_space_rat

end EntropyGames
