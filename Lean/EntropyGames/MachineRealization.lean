import EntropyGames.ExplicitEncoding
import Mathlib.Computability.TuringMachine.Computable

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-! ## 1. Polynomial Bit-Length Bounds in Explicit Binary Input Size `L` -/

/-- Canonical bit-width parameter `b(G) = 2 * explicitIntGameSize G + 1` derived directly from
the explicit binary encoding length `L = explicitIntGameSize G`. -/
def canonicalBitWidth {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℕ :=
  2 * explicitIntGameSize G + 1

/-- Canonical row-sum bound `W(G) = 2 ^ canonicalBitWidth G`. -/
def canonicalRowBound {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℕ :=
  2 ^ canonicalBitWidth G

/-- Canonical dyadic discount exponent `k(G) = polyDyadicK n (canonicalBitWidth G)`. -/
def canonicalDyadicK {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℕ :=
  polyDyadicK n (canonicalBitWidth G)

/-- Explicit cubic polynomial bound on the dyadic discount exponent in terms of the binary
input size `L = explicitIntGameSize G`: `canonicalDyadicK G ≤ 20 * (L + 1) ^ 3`. -/
theorem canonicalDyadicK_poly_bound {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    canonicalDyadicK G ≤ 20 * (explicitIntGameSize G + 1) ^ 3 := by
  set L := explicitIntGameSize G
  have hn : n ≤ L := (explicitIntGameSize_dominates G).1
  unfold canonicalDyadicK polyDyadicK canonicalBitWidth
  have hn2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn 2
  nlinarith

/-- Explicit polynomial bound on the Taylor series truncation orders used in `evalActionScoreRat`:
both `expPrec` and `logPrec` are `O(L^3)` in the binary input size `L = explicitIntGameSize G`. -/
theorem oraclePrecision_poly_bound {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    let L := explicitIntGameSize G
    let k := canonicalDyadicK G
    let logW := Nat.log 2 (canonicalRowBound G) + 1
    k + logW + 6 ≤ 28 * (L + 1) ^ 3 := by
  intro L k logW
  have hk : k ≤ 20 * (L + 1) ^ 3 := canonicalDyadicK_poly_bound G
  have hlogW : logW = 2 * L + 2 := by
    dsimp only [logW, canonicalRowBound, canonicalBitWidth]
    rw [Nat.log_pow (by norm_num : 1 < 2)]
  have hcub : L + 1 ≤ (L + 1) ^ 3 := Nat.le_self_pow (by norm_num) (L + 1)
  omega

/-- Total arithmetic operation count budget for all post-oracle computable phases
(`evalActionScoreRat` + `greedyRecoverComputable` + `reachableFinsetComp` + Berkowitz/Gaussian
exact value & threshold phase) is bounded by an explicit fixed polynomial `C * (L + 1)^5`. -/
def postOracleWorkBudget (n m r k : ℕ) : ℕ :=
  r * n * (k + 1) + m * r + n * m + n ^ 3 + n ^ 4

theorem postOracleWorkBudget_poly {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    postOracleWorkBudget n m r (canonicalDyadicK G) ≤
      26 * (explicitIntGameSize G + 1) ^ 5 := by
  set L := explicitIntGameSize G
  have hdom := explicitIntGameSize_dominates G
  have hn : n ≤ L := hdom.1
  have hm : m ≤ L := hdom.2.1
  have hr : r ≤ L := hdom.2.2.1
  have hk : canonicalDyadicK G ≤ 20 * (L + 1) ^ 3 := canonicalDyadicK_poly_bound G
  unfold postOracleWorkBudget
  have h1 : r * n * (canonicalDyadicK G + 1) ≤ L * L * (20 * (L + 1) ^ 3 + 1) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul hr hn) (Nat.succ_le_succ hk)
  have h2 : m * r ≤ L * L := Nat.mul_le_mul hm hr
  have h3 : n * m ≤ L * L := Nat.mul_le_mul hn hm
  have h4 : n ^ 3 ≤ L ^ 3 := Nat.pow_le_pow_left hn 3
  have h5 : n ^ 4 ≤ L ^ 4 := Nat.pow_le_pow_left hn 4
  have hL1 : L ≤ L + 1 := Nat.le_succ L
  have hL2 : L * L ≤ (L + 1) ^ 2 := by nlinarith
  have hL3 : L ^ 3 ≤ (L + 1) ^ 3 := Nat.pow_le_pow_left hL1 3
  have hL4 : L ^ 4 ≤ (L + 1) ^ 4 := Nat.pow_le_pow_left hL1 4
  have hpow2 : (L + 1) ^ 2 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
  have hpow3 : (L + 1) ^ 3 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
  have hpow4 : (L + 1) ^ 4 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by norm_num)
  have hmain : L * L * (20 * (L + 1) ^ 3 + 1) ≤ 21 * (L + 1) ^ 5 := by
    calc L * L * (20 * (L + 1) ^ 3 + 1)
        ≤ (L + 1) ^ 2 * (21 * (L + 1) ^ 3) := by
          apply Nat.mul_le_mul hL2
          have : 1 ≤ (L + 1) ^ 3 := Nat.one_le_pow 3 (L + 1) (Nat.succ_pos L)
          omega
      _ = 21 * (L + 1) ^ 5 := by ring
  omega

/-! ## 2. Existence of Valid Rational Contraction-Oracle Answers -/

/-- Specification of a valid rational vector `x : Fin n → ℚ` returned by the single call to the
maximum-norm contraction approximation algorithm on `(G, k, B)`. -/
def ValidContractionAnswer {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) : Prop :=
  let b := canonicalBitWidth G
  let δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  (∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b : ℝ) + 1) ∧
  (∀ i, |G.discounted (fun j => (x j : ℝ)) δ i - (x i : ℝ)| ≤ δ ^ 2 / 2)

/-- Existence of a valid rational contraction answer: for every finite entropy game `G`,
rounding the unique Banach fixed point `x^* ∈ [0, b + 1]^n` to a dyadic rational grid of step
`2^{-(2k + 3)}` yields a rational vector `x : Fin n → ℚ` satisfying `ValidContractionAnswer G x`. -/
theorem exists_valid_contraction_answer {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    ∃ x : Fin n → ℚ, ValidContractionAnswer G x := by
  set b := canonicalBitWidth G
  set Wnat := canonicalRowBound G
  set k := canonicalDyadicK G
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  set B : ℝ := (b : ℝ) + 1
  have hW1 : 1 ≤ Wnat := Nat.one_le_pow b 2 (by norm_num)
  have hW1R : (1 : ℝ) ≤ (Wnat : ℝ) := by exact_mod_cast hW1
  have hWbR : (Wnat : ℝ) ≤ (2 : ℝ) ^ b := by
    dsimp only [Wnat, canonicalRowBound, b]; push_cast; exact le_refl _
  have hrow : ∀ p : Fin r, ∑ j : Fin n, G.weight p j ≤ Wnat :=
    fun p => rowSum_le_two_pow_explicitSize G p
  have hpoly := explicit_poly_dyadic_sufficient n b (Wnat : ℝ) hW1R hWbR
  have hk2 : 2 ≤ k := hpoly.1
  have hlogW : Real.log (Wnat : ℝ) ≤ B := hpoly.2.1
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp only [δ]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hW_rowR : ∀ p : Fin r, ∑ j : Fin n, (G.weight p j : ℝ) ≤ (Wnat : ℝ) :=
    fun p => by exact_mod_cast hrow p
  obtain ⟨xStar, ⟨hxStar_box, hxStar_fix⟩, _⟩ :=
    exists_unique_discounted_fixedPoint G B (Wnat : ℝ) δ hW1R hlogW hδ0 (le_of_lt hδ1) hW_rowR
  -- Round `xStar i` down to the dyadic grid with step `1 / 2^(2k + 3)`
  let N : ℕ := 2 ^ (2 * k + 3)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let x : Fin n → ℚ := fun i => (⌊(N : ℝ) * xStar i⌋₊ : ℚ) / (N : ℚ)
  refine ⟨x, fun i => ?_, fun i => ?_⟩
  · -- Box containment `0 ≤ x i ≤ B`
    have hx0 : 0 ≤ (x i : ℝ) := by
      dsimp only [x]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos)
    have hx_le : (x i : ℝ) ≤ xStar i := by
      dsimp only [x]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      rw [div_le_iff₀ hN_pos]
      have hfl := Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hxStar_box i).1)
      linarith
    exact ⟨hx0, hx_le.trans (hxStar_box i).2⟩
  · -- Residual bound `|G.discounted x δ i - x i| ≤ δ^2 / 2`
    have hdist : ∀ j : Fin n, |(x j : ℝ) - xStar j| ≤ δ ^ 2 / 8 := by
      intro j
      have hfl_le : (⌊(N : ℝ) * xStar j⌋₊ : ℝ) ≤ (N : ℝ) * xStar j :=
        Nat.floor_le (mul_nonneg (le_of_lt hN_pos) (hxStar_box j).1)
      have hlt_fl : (N : ℝ) * xStar j < (⌊(N : ℝ) * xStar j⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hx_cast : (x j : ℝ) = (⌊(N : ℝ) * xStar j⌋₊ : ℝ) / (N : ℝ) := by
        dsimp only [x]; rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
      have hsub_nonpos : (x j : ℝ) - xStar j ≤ 0 := by
        rw [hx_cast, sub_nonpos, div_le_iff₀ hN_pos]; linarith
      have hsub_ge : -((N : ℝ)⁻¹) ≤ (x j : ℝ) - xStar j := by
        rw [hx_cast, neg_le_sub_iff_le_add]
        have : xStar j - (⌊(N : ℝ) * xStar j⌋₊ : ℝ) / (N : ℝ) ≤ (N : ℝ)⁻¹ := by
          rw [sub_le_iff_le_add]
          have hsum : (N : ℝ)⁻¹ + (⌊(N : ℝ) * xStar j⌋₊ : ℝ) / (N : ℝ) =
              ((⌊(N : ℝ) * xStar j⌋₊ : ℝ) + 1) / (N : ℝ) := by field_simp [ne_of_gt hN_pos]; ring
          rw [hsum, le_div_iff₀ hN_pos]
          linarith
        linarith
      have habs : |(x j : ℝ) - xStar j| ≤ (N : ℝ)⁻¹ := by
        rw [abs_of_nonpos hsub_nonpos]; linarith
      have hN_eq : ((N : ℝ)⁻¹) = δ ^ 2 / 8 := by
        dsimp only [N, δ]
        push_cast
        rw [show (2 : ℝ) ^ (2 * k + 3) = ((2 : ℝ) ^ k) ^ 2 * 8 by rw [pow_add, show 2 * k = k * 2 by omega, pow_mul]; norm_num,
          mul_inv, inv_pow, inv_pow, div_eq_mul_inv]
      rwa [hN_eq] at habs
    have hcontr : |G.discounted (fun j => (x j : ℝ)) δ i - G.discounted xStar δ i| ≤
        (1 - δ) * (δ ^ 2 / 8) :=
      discounted_lipschitz G (fun j => (x j : ℝ)) xStar δ (δ ^ 2 / 8) hδ0 (le_of_lt hδ1)
        hdist i
    have hfix_i : G.discounted xStar δ i = xStar i := hxStar_fix i
    rw [hfix_i] at hcontr
    calc |G.discounted (fun j => (x j : ℝ)) δ i - (x i : ℝ)|
        = |(G.discounted (fun j => (x j : ℝ)) δ i - xStar i) - ((x i : ℝ) - xStar i)| := by ring_nf
      _ ≤ |G.discounted (fun j => (x j : ℝ)) δ i - xStar i| + |(x i : ℝ) - xStar i| := abs_sub _ _
      _ ≤ (1 - δ) * (δ ^ 2 / 8) + δ ^ 2 / 8 := add_le_add hcontr (hdist i)
      _ ≤ δ ^ 2 / 2 := by nlinarith [sq_nonneg δ]

/-! ## 3. Complete End-to-End Machine-Level Theorem 1 (Integer & Rational Weights) -/

/-- Canonical end-to-end computable solver parameterized purely by the game `G` and the single
contraction-oracle vector `x : Fin n → ℚ` (with `W`, `b`, `k` derived from `explicitIntGameSize G`). -/
def solveIntGameCanonical {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) : ExactGameSolution G :=
  solveGameComputable G x (canonicalRowBound G) (canonicalBitWidth G)

/-- End-to-End Theorem 1 (Integer Weights):
For every finite binary-encoded integer-weight entropy game `G`:
1. The dyadic discount exponent `k = canonicalDyadicK G` is polynomial (`≤ 20 (L + 1)^3`) in the
   explicit binary input length `L = explicitIntGameSize G`.
2. A valid rational contraction-oracle answer `x : Fin n → ℚ` always exists.
3. For ANY valid rational answer `x` from a single call to the contraction approximation algorithm,
   the 100% computable solver `solveIntGameCanonical G x` computes:
   - simultaneously optimal positional strategies `(sHat, tHat)` optimal against ALL history-dependent
     opponents at every initial state `i`,
   - exact monic integer characteristic polynomials `valuePolyCoeffs i` of degree `≤ n` whose
     maximum real root is the exact growth-rate value `V_i^*`,
   - exact computable rational threshold comparisons `compareStateRadiusRat` (`<`, `=`, `>`) against
     every rational `q : ℚ`. -/
theorem entropy_games_end_to_end_int {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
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
        (compareStateRadiusRat M i (canonicalRowBound G) q = Ordering.gt ↔ (q : ℝ) < stateRadius M i))) := by
  refine ⟨canonicalDyadicK_poly_bound G, exists_valid_contraction_answer G, fun x hx => ?_⟩
  have hW1 : 1 ≤ canonicalRowBound G := Nat.one_le_pow (canonicalBitWidth G) 2 (by norm_num)
  have hWb : (canonicalRowBound G : ℝ) ≤ (2 : ℝ) ^ canonicalBitWidth G := by
    unfold canonicalRowBound; norm_num
  have hrow : ∀ p : Fin r, ∑ j : Fin n, G.weight p j ≤ canonicalRowBound G :=
    fun p => rowSum_le_two_pow_explicitSize G p
  exact solveGameComputable_correct G x (canonicalRowBound G) (canonicalBitWidth G)
    hW1 hWb hrow hx.1 hx.2

/-- End-to-End Theorem 1 (Rational Weights):
For every finite rational-weight entropy game `R : RatGame (Fin n) (Fin m) (Fin r)`, clearing
denominators via the computable common denominator `K = R.commonDenom` reduces `R` to the integer
game `G = R.toIntGame`, so `solveIntGameCanonical G x` computes simultaneously optimal positional
strategies for `R` against all history-dependent opponents, and exact algebraic values `V_i^*(R) =
V_i^*(G) / K` with exact rational threshold comparison `V_i^*(R) ⋚ q ↔ V_i^*(G) ⋚ K * q`. -/
theorem entropy_games_end_to_end_rat {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)) :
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
          (q : ℝ) < stateRadius M i / (K : ℝ)))) := by
  intro G K
  have hKpos : 0 < K := R.commonDenom_pos
  have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have hint := entropy_games_end_to_end_int G
  refine ⟨hKpos, hint.2.1, fun x hx => ?_⟩
  have hsol := hint.2.2 x hx
  set sol := solveIntGameCanonical G x
  set M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
  refine ⟨⟨fun τ i => by
            rw [ratHistoryPayoff_eq_div]
            exact div_le_div_of_nonneg_right (hsol.1.1 τ i) (le_of_lt hKposR),
           fun σ i => by
            rw [ratHistoryPayoff_eq_div]
            exact div_le_div_of_nonneg_right (hsol.1.2 σ i) (le_of_lt hKposR)⟩,
          fun i q => ?_⟩
  have hcmp := hsol.2.2 i ((K : ℚ) * q)
  have hKq : (((K : ℚ) * q : ℚ) : ℝ) = (K : ℝ) * (q : ℝ) := by push_cast; rfl
  rw [hKq] at hcmp
  refine ⟨?_, ?_, ?_⟩
  · rw [hcmp.1, div_lt_iff₀ hKposR, mul_comm]
  · rw [hcmp.2.1, div_eq_iff (ne_of_gt hKposR), mul_comm]
  · rw [hcmp.2.2, lt_div_iff₀ hKposR, mul_comm]

/-! ## 4. MMN-Grade `Turing.FinTM2` Polynomial-Time Machine Interface -/

/-- Fixed finite-alphabet Turing machine over `Bool` (Mathlib's `Turing.FinTM2` with explicit
binary input/output alphabet equivalences). -/
abbrev BinaryFinTM2 := Turing.TM2ComputableAux Bool Bool

/-- Bundled binary-encoded entropy-game instance paired with a single contraction-oracle answer,
matching the input/output interface of a fixed `Turing.FinTM2` machine over `Bool`. -/
structure BundledOracleInput where
  n : ℕ
  m : ℕ
  r : ℕ
  game : Game (Fin n) (Fin m) (Fin r)
  oracleVec : Fin n → ℚ

/-- Explicit binary encoding of a `BundledOracleInput` over `Bool`. -/
def encodeBundledOracleInput (inp : BundledOracleInput) : List Bool :=
  encodeIntGame inp.game ++ encodeList encodeRat ((List.finRange inp.n).map inp.oracleVec)

/-- Explicit binary encoding of the canonical exact solution for a `BundledOracleInput`. -/
def encodeBundledOutput (inp : BundledOracleInput) : List Bool :=
  encodeExactSolution (solveIntGameCanonical inp.game inp.oracleVec)

/-- Machine-level specification of a fixed `Turing.FinTM2` polynomial-bit-time entropy-game
solver (single contraction-oracle call interface, fixed machine `M` and polynomial time bound
`time : Polynomial ℕ` quantified before all inputs). -/
structure EntropyGameTM2Realization where
  machine : Turing.TM2ComputableInPolyTime
    encodeBundledOracleInput
    (fun l : List Bool => l)
    encodeBundledOutput

/-- Any `EntropyGameTM2Realization` yields a fixed `Turing.FinTM2` machine `tm` and fixed
constants `(Ct, Dt)` (independent of the game) such that for EVERY finite entropy game `G` and
valid contraction-oracle answer `x`, `tm` halts in at most `Ct * (L_in + 1) ^ Dt` bit-steps and
outputs the exact binary encoding of simultaneously optimal positional strategies (optimal against
all history-dependent opponents) and exact monic integer characteristic polynomials for every
initial state. -/
theorem tm2_realization_implies_uniform_polytime (R : EntropyGameTM2Realization) :
    ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ Bool) (eOut : tm.Γ tm.k₁ ≃ Bool)
      (T : Polynomial ℕ),
      ∀ (inp : BundledOracleInput),
        ValidContractionAnswer inp.game inp.oracleVec →
        let sol := solveIntGameCanonical inp.game inp.oracleVec
        let M := inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (Turing.TM2OutputsInTime tm
          ((encodeBundledOracleInput inp).map eIn.invFun)
          (some ((encodeExactSolution sol).map eOut.invFun))
          (T.eval (encodeBundledOracleInput inp).length)) ∧
        (∀ (τ : TribuneHistoryStrategy inp.game) (i : Fin inp.n),
          historyPayoff inp.game (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius M i) ∧
        (∀ (σ : DespotHistoryStrategy inp.game) (i : Fin inp.n),
          stateRadius M i ≤ historyPayoff inp.game σ (TribunePolicy.toHistory sol.tribunePolicy) i) ∧
        (∀ i : Fin inp.n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ inp.n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius M i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius M i)) := by
  refine ⟨R.machine.tm, R.machine.inputAlphabet, R.machine.outputAlphabet, R.machine.time,
    fun inp hvalid => ?_⟩
  have hrun := R.machine.outputsFun inp
  have hsem := (entropy_games_end_to_end_int inp.game).2.2 inp.oracleVec hvalid
  exact ⟨⟨hrun⟩, hsem.1.1, hsem.1.2, hsem.2.1⟩

end EntropyGames
