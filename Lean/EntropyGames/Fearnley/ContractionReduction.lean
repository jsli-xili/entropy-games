import EntropyGames.TM2.BitPolyOracleEval

/-!
# Fearnley Section 2 & Section 4: $L_\infty$-Hidden Vector Problem & Contraction Reduction

Formalizes Section 2 (the $L_\infty$-norm hidden vector problem on $G_{N, d} = [N]^d$) and
Section 4 (Definition 1: Multi-solution $L_\infty$-HV and the reduction from an
$L_\infty$-contraction map $g : [0, 1]^d \to [0, 1]^d$ to Multi-solution $L_\infty$-HV)
of John Fearnley, *How OpenAI Solved the $L_\infty$-Norm Contraction Problem in Polynomial Time*
(`arXiv:2612.02217v1`), instantiated directly on our rescaled discounted entropy-game operator
`rescaledDiscounted G` and fixed-point dyadic evaluator `evalDiscountedFPQ G`.

Main theorem (`entropyGame_to_multiSolHV`):
For any explicit integer-weight entropy game `G : Game (Fin n) (Fin m) (Fin r)` with `0 < n`,
setting `k = fearnleyMeshK G` and `N = 2^k + 1`:
1. There exists an even-coordinate hidden vector `h ∈ G_{N, n}` with `V(h) = true`;
2. At every grid point `x ∈ G_{N, n}` with `V(x) = false`, the sign oracle `f(x)` satisfies
   the exact $L_\infty$-norm oracle condition for `h`;
3. Every grid point `x ∈ G_{N, n}` with `V(x) = true` maps via `t(x) = (x - 1) / 2^k` to a
   rational vector `z ∈ [0, 1]^n` satisfying `ValidContractionAnswer G (B · z)`.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators
open EntropyGames.TM2.BitPolyOracleEval

set_option autoImplicit false

/-! ## 1. Grid $G_{N, d} = [N]^d$ and the $L_\infty$-Norm Oracle (Section 2) -/

/-- Membership in the $d$-dimensional integer grid $G_{N, d} = \{1, \dots, N\}^d$. -/
def InGrid (N d : ℕ) (x : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, 1 ≤ x i ∧ x i ≤ N

/-- Coordinate-wise integer distance $|a - b|$ as a natural number. -/
def natDist (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

theorem natDist_symm (a b : ℕ) : natDist a b = natDist b a := by
  unfold natDist; split_ifs <;> omega

theorem natDist_cast_real (a b : ℕ) : (natDist a b : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natDist
  split_ifs with h
  · have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
    rw [Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have hlt : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr (by omega)
    rw [Nat.cast_sub (by omega), abs_of_pos (by linarith)]

/-- The $\ell_\infty$ distance $\|x - y\|_\infty = \max_i |x_i - y_i|$ on $\mathbb{N}^d$. -/
def gridLInfDist {d : ℕ} (x y : Fin d → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin d)).sup (fun i => natDist (x i) (y i))

theorem natDist_le_gridLInfDist {d : ℕ} (x y : Fin d → ℕ) (i : Fin d) :
    natDist (x i) (y i) ≤ gridLInfDist x y :=
  Finset.le_sup (f := fun j => natDist (x j) (y j)) (Finset.mem_univ i)

theorem gridLInfDist_le_iff {d : ℕ} (x y : Fin d → ℕ) (M : ℕ) :
    gridLInfDist x y ≤ M ↔ ∀ i : Fin d, natDist (x i) (y i) ≤ M := by
  unfold gridLInfDist
  simp [Finset.sup_le_iff]

/-- Feedback sign in $\{+, -\}$ (`true` encodes `+`, `false` encodes `-`). -/
abbrev Sign := Bool

/-- The $L_\infty$-norm oracle condition at a single query point $x$ relative to hidden vector $h$:
whenever $|x_i - h_i| = \|x - h\|_\infty$, `f x i = true` (`+`) if $x_i \le h_i$ and
`f x i = false` (`-`) if $x_i > h_i$. -/
def IsLInfOracleAt {d : ℕ} (h : Fin d → ℕ) (f : (Fin d → ℕ) → Fin d → Sign) (x : Fin d → ℕ) : Prop :=
  ∀ i : Fin d, natDist (x i) (h i) = gridLInfDist x h →
    (x i ≤ h i → f x i = true) ∧ (h i < x i → f x i = false)

/-- **Definition 1 (Multi-solution $L_\infty$-HV problem, Fearnley Section 4)**:
There exists an even-coordinate hidden vector $h \in G_{N, d}$ such that $V(h) = \text{true}$ and
at every $x \in G_{N, d}$ with $V(x) = \text{false}$, $f(x)$ satisfies the $L_\infty$-norm oracle
condition for $h$. -/
structure MultiSolHV (N d : ℕ) (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool) : Prop where
  hidden : ∃ h : Fin d → ℕ,
    InGrid N d h ∧
    (∀ i : Fin d, Even (h i)) ∧
    V h = true ∧
    (∀ x : Fin d → ℕ, InGrid N d x → V x = false → IsLInfOracleAt h f x)

/-! ## 2. Grid-to-Unit-Box Map & Dyadic Contraction Oracle Construction (Section 4) -/

/-- Exact rational mapping $t(x)_i = (x_i - 1) / 2^k$ from $G_{2^k + 1, d}$ into $[0, 1]^d$. -/
def gridToUnitQ (k : ℕ) {d : ℕ} (x : Fin d → ℕ) : Fin d → ℚ :=
  fun i => ((x i - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k

theorem gridToUnitQ_mem_unitBox (k : ℕ) {d : ℕ} (x : Fin d → ℕ) (hx : InGrid (2 ^ k + 1) d x) :
    ∀ i : Fin d, (0 : ℚ) ≤ gridToUnitQ k x i ∧ gridToUnitQ k x i ≤ 1 := by
  intro i
  obtain ⟨h1, h2⟩ := hx i
  unfold gridToUnitQ
  have hpow : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hpow), ?_⟩
  rw [div_le_one hpow]
  have hsub : x i - 1 ≤ 2 ^ k := by omega
  exact_mod_cast hsub

/-- Real value of `gridToUnitQ k x i`. -/
theorem gridToUnitQ_cast_real (k : ℕ) {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    ((gridToUnitQ k x i : ℚ) : ℝ) = ((x i - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  unfold gridToUnitQ
  push_cast
  rfl

/-- Exact distance scaling between grid points and $[0, 1]^d$:
$|t(x)_i - t(y)_i| = |x_i - y_i| / 2^k$ for $x, y \in G_{2^k + 1, d}$. -/
theorem abs_gridToUnitQ_sub (k : ℕ) {d : ℕ} (x y : Fin d → ℕ)
    (hx : InGrid (2 ^ k + 1) d x) (hy : InGrid (2 ^ k + 1) d y) (i : Fin d) :
    |((gridToUnitQ k x i : ℚ) : ℝ) - ((gridToUnitQ k y i : ℚ) : ℝ)| =
      (natDist (x i) (y i) : ℝ) / (2 : ℝ) ^ k := by
  rw [gridToUnitQ_cast_real, gridToUnitQ_cast_real, ← sub_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  congr 1
  have hx1 : 1 ≤ x i := (hx i).1
  have hy1 : 1 ≤ y i := (hy i).1
  rw [Nat.cast_sub hx1, Nat.cast_sub hy1, natDist_cast_real]
  ring_nf

/-- For any $u \in [0, 1]$ and $k \ge 1$, there exists an **even** integer $h \in [1, 2^k + 1]$
such that $|(h - 1) / 2^k - u| \le 2^{-k}$. -/
theorem exists_even_grid_approx (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ 2 ^ k + 1 ∧ Even h ∧
      |((h - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - u| ≤ (2 : ℝ)⁻¹ ^ k := by
  set M : ℕ := 2 ^ (k - 1)
  have h2M : 2 * M = 2 ^ k := by
    have : k = (k - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ]
    ring
  have hMpos : 1 ≤ M := Nat.one_le_two_pow
  -- Choose `j ∈ {0, ..., M - 1}` so that `(2j + 1) / 2^k` is within `1 / 2^k` of `u`.
  -- Specifically, `j = min (M - 1) ⌊u * 2^(k-1)⌋`.
  set j : ℕ := min (M - 1) ⌊u * (M : ℝ)⌋₊
  refine ⟨2 * j + 2, by omega, by omega, ⟨j + 1, by ring⟩, ?_⟩
  have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
  rw [hsub]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [inv_pow, abs_le]
  have h2M_real : (2 : ℝ) * (M : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast h2M
  have hfloor_le : (⌊u * (M : ℝ)⌋₊ : ℝ) ≤ u * (M : ℝ) :=
    Nat.floor_le (mul_nonneg hu0 (Nat.cast_nonneg M))
  have hlt_floor : u * (M : ℝ) < (⌊u * (M : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one (u * (M : ℝ))
  have hj_le_M : j ≤ M - 1 := min_le_left _ _
  have hbound : -1 ≤ ((2 * j + 1 : ℕ) : ℝ) - u * (2 : ℝ) ^ k ∧
      ((2 * j + 1 : ℕ) : ℝ) - u * (2 : ℝ) ^ k ≤ 1 := by
    rw [← h2M_real]
    by_cases hcmp : ⌊u * (M : ℝ)⌋₊ ≤ M - 1
    · have hj_eq : j = ⌊u * (M : ℝ)⌋₊ := min_eq_right hcmp
      rw [hj_eq]; push_cast
      constructor <;> linarith
    · have hj_eq : j = M - 1 := min_eq_left (by omega)
      rw [hj_eq]
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hMpos]; norm_num
      have hge : (M : ℝ) - 1 ≤ u * (M : ℝ) := by
        have h1 : M ≤ ⌊u * (M : ℝ)⌋₊ := by omega
        have h2 : (M : ℝ) ≤ (⌊u * (M : ℝ)⌋₊ : ℝ) := by exact_mod_cast h1
        linarith
      have hle : u * (M : ℝ) ≤ (M : ℝ) := by nlinarith
      push_cast; rw [hM1]
      constructor <;> linarith
  have hdiv_eq : ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - u =
      (((2 * j + 1 : ℕ) : ℝ) - u * (2 : ℝ) ^ k) / (2 : ℝ) ^ k := by
    rw [sub_div, mul_div_cancel_right₀ u (ne_of_gt hpow_pos)]
  rw [hdiv_eq, inv_eq_one_div]
  constructor
  · have h1 := div_le_div_of_nonneg_right hbound.1 (le_of_lt hpow_pos)
    rw [neg_div] at h1
    linarith
  · exact div_le_div_of_nonneg_right hbound.2 (le_of_lt hpow_pos)

/-- Target residual $\varepsilon(G) = \delta^2 / (2 B)$ from `rescaled_approx_fixedPoint_implies_valid`,
represented as a rational number. -/
def targetEpsQ {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℚ :=
  ((2 : ℚ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℚ))

theorem targetEpsQ_cast_real {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    ((targetEpsQ G : ℚ) : ℝ) =
      ((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ)) := by
  unfold targetEpsQ
  push_cast
  rfl

/-- Dyadic approximation `y_i = evalDiscountedFPQ G (gridToUnitQ k x) k i / 2^(k + 1)`
at grid point `x`, where `k = fearnleyMeshK G`. -/
def contractionEvalQ {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ) : Fin n → ℚ :=
  let k := fearnleyMeshK G
  fun i => (evalDiscountedFPQ G (gridToUnitQ k x) k i : ℚ) / (2 : ℚ) ^ (k + 1)

/-- Multi-solution $L_\infty$-HV verifier circuit $V(x)$ for `rescaledDiscounted G`:
returns `true` iff `‖contractionEvalQ G x - gridToUnitQ k x‖_∞ ≤ targetEpsQ G / 2`. -/
def contractionHV_V {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ) : Bool :=
  let k := fearnleyMeshK G
  let z := gridToUnitQ k x
  let y := contractionEvalQ G x
  (List.finRange n).all fun i => decide (|y i - z i| ≤ targetEpsQ G / 2)

/-- Multi-solution $L_\infty$-HV sign oracle circuit $f(x)$ for `rescaledDiscounted G`:
returns `true` (`+`) iff `y_i ≥ z_i`, and `false` (`-`) iff `y_i < z_i`. -/
def contractionHV_f {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ) : Fin n → Sign :=
  let k := fearnleyMeshK G
  let z := gridToUnitQ k x
  let y := contractionEvalQ G x
  fun i => decide (z i ≤ y i)

theorem contractionHV_V_eq_true_iff {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ) :
    contractionHV_V G x = true ↔
      ∀ i : Fin n, |contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2 := by
  unfold contractionHV_V
  simp [List.all_eq_true]

/-- **Section 4 Soundness (Verifier → `ValidContractionAnswer`)**:
Any grid point `x ∈ G_{2^k + 1, n}` accepted by `contractionHV_V G x = true` maps via
`z = gridToUnitQ k x` to a `ValidContractionAnswer G (B · z)`. -/
theorem contractionHV_V_true_implies_valid {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℕ) (hx : InGrid (2 ^ fearnleyMeshK G + 1) n x)
    (hV : contractionHV_V G x = true) :
    ValidContractionAnswer G (fun j => (canonicalBitWidth G : ℚ) * gridToUnitQ (fearnleyMeshK G) x j) := by
  set k := fearnleyMeshK G
  set z := gridToUnitQ k x
  set y := contractionEvalQ G x
  have hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1 := gridToUnitQ_mem_unitBox k x hx
  have hV_all := (contractionHV_V_eq_true_iff G x).mp hV
  have hmesh := fearnleyMeshK_sufficient G
  have hδ_le_one : (2 : ℝ)⁻¹ ^ canonicalDyadicK G ≤ 1 := by
    have : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
    exact pow_le_one₀ (by positivity) this
  have hδ_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ canonicalDyadicK G := by positivity
  have hB_pos : (0 : ℝ) < (canonicalBitWidth G : ℝ) := Nat.cast_pos.mpr (by unfold canonicalBitWidth; omega)
  have heps_pos : (0 : ℝ) < ((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ)) := by
    positivity
  have h2k_le_half : (2 : ℝ)⁻¹ ^ k ≤
      (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 2 := by
    have h1 : (2 : ℝ)⁻¹ ^ canonicalDyadicK G *
        (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 16 ≤
        (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 2 := by
      have : (2 : ℝ)⁻¹ ^ canonicalDyadicK G *
          (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) ≤
          1 * (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) :=
        mul_le_mul_of_nonneg_right hδ_le_one (le_of_lt heps_pos)
      linarith
    exact le_trans hmesh h1
  apply rescaled_approx_fixedPoint_implies_valid G z
    (fun i => ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩)
  intro i
  have herr : |(y i : ℝ) - rescaledDiscounted G (fun j => (z j : ℝ)) i| ≤ (2 : ℝ)⁻¹ ^ k := by
    have h := evalDiscountedFPQ_error G z k i (fun j => by exact_mod_cast (hz j).1)
    have hy_cast : (y i : ℝ) = (evalDiscountedFPQ G z k i : ℝ) / (2 : ℝ) ^ (k + 1) := by
      simp only [y, contractionEvalQ, z, k]; push_cast; rfl
    rw [hy_cast]; exact h
  have hVi_real : |(y i : ℝ) - (z i : ℝ)| ≤
      (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 2 := by
    have h := hV_all i
    have hr : ((|y i - z i| : ℚ) : ℝ) ≤ ((targetEpsQ G / 2 : ℚ) : ℝ) := by exact_mod_cast h
    have h1 : ((|y i - z i| : ℚ) : ℝ) = |(y i : ℝ) - (z i : ℝ)| := by push_cast; rfl
    have h2 : ((targetEpsQ G / 2 : ℚ) : ℝ) =
        (((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) / 2 := by
      rw [Rat.cast_div, Rat.cast_ofNat, targetEpsQ_cast_real]
    rw [h1, h2] at hr
    exact hr
  have htri : |rescaledDiscounted G (fun j => (z j : ℝ)) i - (z i : ℝ)| ≤
      |rescaledDiscounted G (fun j => (z j : ℝ)) i - (y i : ℝ)| + |(y i : ℝ) - (z i : ℝ)| := by
    have : rescaledDiscounted G (fun j => (z j : ℝ)) i - (z i : ℝ) =
        (rescaledDiscounted G (fun j => (z j : ℝ)) i - (y i : ℝ)) + ((y i : ℝ) - (z i : ℝ)) := by ring
    rw [this]; exact abs_add_le _ _
  rw [abs_sub_comm (rescaledDiscounted G (fun j => (z j : ℝ)) i) (y i : ℝ)] at htri
  linarith

private lemma fearnleyMeshK_ge_one {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    1 ≤ fearnleyMeshK G := by
  unfold fearnleyMeshK; omega

/-- Existence of a unique fixed point $z^* \in [0, 1]^n$ of `rescaledDiscounted G`. -/
theorem exists_rescaled_fixedPoint {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    ∃ zStar : Fin n → ℝ,
      (∀ i, 0 ≤ zStar i ∧ zStar i ≤ 1) ∧
      (∀ i, rescaledDiscounted G zStar i = zStar i) := by
  set B : ℝ := (canonicalBitWidth G : ℝ)
  set W : ℝ := (canonicalRowBound G : ℝ)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  have hBpos : 0 < B := Nat.cast_pos.mpr (by unfold canonicalBitWidth; omega)
  have hW : 1 ≤ W := by
    have h1 : 1 ≤ canonicalRowBound G := Nat.one_le_pow _ 2 (by norm_num)
    change (1 : ℝ) ≤ (canonicalRowBound G : ℝ)
    exact_mod_cast h1
  have hB : Real.log W ≤ B := by
    have h1 : W = (2 : ℝ) ^ canonicalBitWidth G := by simp [W, canonicalRowBound]
    rw [h1, Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hB0 : 0 ≤ B := le_of_lt hBpos
    nlinarith
  have hd : 0 < δ := by positivity
  have hd1 : δ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hM : ∀ p, (∑ j : Fin n, (G.weight p j : ℝ)) ≤ W := by
    intro p
    have h1 := rowSum_le_two_pow_explicitSize G p
    change (∑ j : Fin n, (G.weight p j : ℝ)) ≤ (canonicalRowBound G : ℝ)
    unfold canonicalRowBound canonicalBitWidth
    exact_mod_cast h1
  obtain ⟨xStar, ⟨hxBox, hxFix⟩, _⟩ := exists_unique_discounted_fixedPoint G B W δ hW hB hd hd1 hM
  refine ⟨fun i => xStar i / B, fun i => ?_, fun i => ?_⟩
  · refine ⟨div_nonneg (hxBox i).1 (le_of_lt hBpos), ?_⟩
    rw [div_le_one hBpos]; exact (hxBox i).2
  · unfold rescaledDiscounted
    dsimp only
    have hmul : (fun j => (canonicalBitWidth G : ℝ) * (xStar j / B)) = xStar := by
      funext j; exact mul_div_cancel₀ (xStar j) (ne_of_gt hBpos)
    rw [hmul, hxFix i]

/-- **Fearnley Section 4 Main Reduction Theorem (`entropyGame_to_multiSolHV`)**:
For any explicit integer-weight entropy game `G : Game (Fin n) (Fin m) (Fin r)` with `0 < n`,
the dyadic circuits `(contractionHV_f G, contractionHV_V G)` form a valid `MultiSolHV` instance
on `G_{2^k + 1, n}` (where `k = fearnleyMeshK G`), AND every accepted grid point `x` with
`contractionHV_V G x = true` yields `ValidContractionAnswer G (B · gridToUnitQ k x)`. -/
theorem entropyGame_to_multiSolHV {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    MultiSolHV (2 ^ fearnleyMeshK G + 1) n (contractionHV_f G) (contractionHV_V G) ∧
    (∀ x : Fin n → ℕ, InGrid (2 ^ fearnleyMeshK G + 1) n x →
      contractionHV_V G x = true →
      ValidContractionAnswer G (fun j => (canonicalBitWidth G : ℚ) * gridToUnitQ (fearnleyMeshK G) x j)) := by
  refine ⟨⟨?_⟩, fun x hx hV => contractionHV_V_true_implies_valid G x hx hV⟩
  set k := fearnleyMeshK G
  set δ_grid : ℝ := (2 : ℝ)⁻¹ ^ k
  set δ_disc : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  set ε : ℝ := δ_disc ^ 2 / (2 * (canonicalBitWidth G : ℝ))
  have hk1 : 1 ≤ k := fearnleyMeshK_ge_one G
  have hmesh : δ_grid ≤ δ_disc * ε / 16 := fearnleyMeshK_sufficient G
  have hδ_disc_pos : 0 < δ_disc := by positivity
  have hδ_disc_le1 : δ_disc ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hε_pos : 0 < ε := by
    have hB : (0 : ℝ) < (canonicalBitWidth G : ℝ) := Nat.cast_pos.mpr (by unfold canonicalBitWidth; omega)
    positivity
  have hδ_grid_pos : 0 < δ_grid := by positivity
  have h16 : 16 * δ_grid ≤ δ_disc * ε := by linarith
  -- Obtain the unique fixed point `zStar ∈ [0, 1]^n` and snap to an even grid point `h ∈ G_{2^k + 1, n}`.
  obtain ⟨zStar, hzStarBox, hzStarFix⟩ := exists_rescaled_fixedPoint G
  have hchoose : ∀ i : Fin n, ∃ hi : ℕ, 1 ≤ hi ∧ hi ≤ 2 ^ k + 1 ∧ Even hi ∧
      |((hi - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k - zStar i| ≤ δ_grid :=
    fun i => exists_even_grid_approx k hk1 (zStar i) (hzStarBox i).1 (hzStarBox i).2
  choose h hh1 hh2 hheven hhdist using hchoose
  have hhGrid : InGrid (2 ^ k + 1) n h := fun i => ⟨hh1 i, hh2 i⟩
  set h' : Fin n → ℝ := fun i => ((gridToUnitQ k h i : ℚ) : ℝ)
  have hh'_dist : ∀ i, |h' i - zStar i| ≤ δ_grid := by
    intro i; rw [show h' i = ((h i - 1 : ℕ) : ℝ) / (2 : ℝ) ^ k from gridToUnitQ_cast_real k h i]
    exact hhdist i
  have hh'_box : ∀ i, 0 ≤ h' i ∧ h' i ≤ 1 := fun i =>
    ⟨by dsimp only [h']; exact_mod_cast (gridToUnitQ_mem_unitBox k h hhGrid i).1,
     by dsimp only [h']; exact_mod_cast (gridToUnitQ_mem_unitBox k h hhGrid i).2⟩
  -- Bound `|T(h')_i - h'_i| ≤ 2 * δ_grid`
  have hTh'_sub_h' : ∀ i, |rescaledDiscounted G h' i - h' i| ≤ 2 * δ_grid := by
    intro i
    have hcon := rescaledDiscounted_contraction G h' zStar δ_grid (le_of_lt hδ_grid_pos) hh'_dist i
    rw [hzStarFix i] at hcon
    change |rescaledDiscounted G h' i - zStar i| ≤ (1 - δ_disc) * δ_grid at hcon
    have h1 : |rescaledDiscounted G h' i - h' i| ≤
        |rescaledDiscounted G h' i - zStar i| + |zStar i - h' i| := by
      have : rescaledDiscounted G h' i - h' i =
          (rescaledDiscounted G h' i - zStar i) + (zStar i - h' i) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm (zStar i) (h' i)] at h1
    have h2 : (1 - δ_disc) * δ_grid ≤ δ_grid := by nlinarith
    linarith [hh'_dist i]
  -- Show `contractionHV_V G h = true`
  have hVh : contractionHV_V G h = true := by
    rw [contractionHV_V_eq_true_iff]
    intro i
    have herr : |(contractionEvalQ G h i : ℝ) - rescaledDiscounted G h' i| ≤ δ_grid := by
      have h1 := evalDiscountedFPQ_error G (gridToUnitQ k h) k i (fun j => (hh'_box j).1)
      have hcast : (contractionEvalQ G h i : ℝ) =
          (evalDiscountedFPQ G (gridToUnitQ k h) k i : ℝ) / (2 : ℝ) ^ (k + 1) := by
        simp only [contractionEvalQ, k]; push_cast; rfl
      rw [hcast]; exact h1
    have htri : |(contractionEvalQ G h i : ℝ) - h' i| ≤ 3 * δ_grid := by
      have : (contractionEvalQ G h i : ℝ) - h' i =
          ((contractionEvalQ G h i : ℝ) - rescaledDiscounted G h' i) +
          (rescaledDiscounted G h' i - h' i) := by ring
      rw [this]; linarith [abs_add_le ((contractionEvalQ G h i : ℝ) - rescaledDiscounted G h' i)
        (rescaledDiscounted G h' i - h' i), hTh'_sub_h' i]
    have h3 : 3 * δ_grid ≤ ε / 2 := by nlinarith
    have hreal : ((|contractionEvalQ G h i - gridToUnitQ k h i| : ℚ) : ℝ) ≤ ((targetEpsQ G / 2 : ℚ) : ℝ) := by
      have h1 : ((|contractionEvalQ G h i - gridToUnitQ k h i| : ℚ) : ℝ) =
          |(contractionEvalQ G h i : ℝ) - h' i| := by push_cast; rfl
      have h2 : ((targetEpsQ G / 2 : ℚ) : ℝ) = ε / 2 := by
        rw [Rat.cast_div, Rat.cast_ofNat, targetEpsQ_cast_real]
      rw [h1, h2]; linarith
    exact_mod_cast hreal
  refine ⟨h, hhGrid, hheven, hVh, ?_⟩
  -- Show `IsLInfOracleAt h (contractionHV_f G) x` for every `x ∈ G_{2^k + 1, n}` with `V(x) = false`.
  intro x hx hVx
  set x' : Fin n → ℝ := fun i => ((gridToUnitQ k x i : ℚ) : ℝ)
  set y : Fin n → ℝ := fun i => ((contractionEvalQ G x i : ℚ) : ℝ)
  have hx'_box : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := fun i =>
    ⟨by dsimp only [x']; exact_mod_cast (gridToUnitQ_mem_unitBox k x hx i).1,
     by dsimp only [x']; exact_mod_cast (gridToUnitQ_mem_unitBox k x hx i).2⟩
  -- Since `V(x) = false`, there is some coordinate `i0` with `|y i0 - x' i0| > ε / 2`.
  have hex_big : ∃ i0 : Fin n, ε / 2 < |y i0 - x' i0| := by
    by_contra hall
    push Not at hall
    have hVtrue : contractionHV_V G x = true := by
      rw [contractionHV_V_eq_true_iff]
      intro i
      have hi := hall i
      have hreal : ((|contractionEvalQ G x i - gridToUnitQ k x i| : ℚ) : ℝ) ≤ ((targetEpsQ G / 2 : ℚ) : ℝ) := by
        have h1 : ((|contractionEvalQ G x i - gridToUnitQ k x i| : ℚ) : ℝ) = |y i - x' i| := by
          push_cast; rfl
        have h2 : ((targetEpsQ G / 2 : ℚ) : ℝ) = ε / 2 := by
          rw [Rat.cast_div, Rat.cast_ofNat, targetEpsQ_cast_real]
        rw [h1, h2]; exact hi
      exact_mod_cast hreal
    rw [hVx] at hVtrue; exact absurd hVtrue (by decide)
  obtain ⟨i0, hi0⟩ := hex_big
  -- Let `D_real = gridLInfDist x h / 2^k = max_j |x'_j - h'_j|`.
  set D_real : ℝ := (gridLInfDist x h : ℝ) / (2 : ℝ) ^ k
  have hD_nonneg : 0 ≤ D_real := by positivity
  have hx'_h'_le : ∀ j, |x' j - h' j| ≤ D_real := by
    intro j
    rw [abs_gridToUnitQ_sub k x h hx hhGrid j]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (natDist_le_gridLInfDist x h j)) (by positivity)
  -- For EVERY coordinate `j`, `|y j - h' j| ≤ (1 - δ_disc) * D_real + 3 * δ_grid`.
  have hy_h'_le : ∀ j, |y j - h' j| ≤ (1 - δ_disc) * D_real + 3 * δ_grid := by
    intro j
    have herr : |y j - rescaledDiscounted G x' j| ≤ δ_grid := by
      have h1 := evalDiscountedFPQ_error G (gridToUnitQ k x) k j (fun u => (hx'_box u).1)
      have hcast : y j = (evalDiscountedFPQ G (gridToUnitQ k x) k j : ℝ) / (2 : ℝ) ^ (k + 1) := by
        simp only [y, contractionEvalQ, k]; push_cast; rfl
      rw [hcast]; exact h1
    have hcon : |rescaledDiscounted G x' j - rescaledDiscounted G h' j| ≤ (1 - δ_disc) * D_real :=
      rescaledDiscounted_contraction G x' h' D_real hD_nonneg hx'_h'_le j
    have h1 : |y j - h' j| ≤
        |y j - rescaledDiscounted G x' j| +
        |rescaledDiscounted G x' j - rescaledDiscounted G h' j| +
        |rescaledDiscounted G h' j - h' j| := by
      have hdecomp : y j - h' j =
          (y j - rescaledDiscounted G x' j) +
          ((rescaledDiscounted G x' j - rescaledDiscounted G h' j) +
           (rescaledDiscounted G h' j - h' j)) := by ring
      rw [hdecomp]
      linarith [abs_add_le (y j - rescaledDiscounted G x' j)
          ((rescaledDiscounted G x' j - rescaledDiscounted G h' j) + (rescaledDiscounted G h' j - h' j)),
        abs_add_le (rescaledDiscounted G x' j - rescaledDiscounted G h' j)
          (rescaledDiscounted G h' j - h' j)]
    linarith [hTh'_sub_h' j]
  -- Key Fearnley strict contraction inequality: `(1 - δ_disc) * D_real + 3 * δ_grid < D_real`.
  have hstrict : (1 - δ_disc) * D_real + 3 * δ_grid < D_real := by
    by_contra hle
    push Not at hle
    -- Then `δ_disc * D_real ≤ 3 * δ_grid`, so `D_real ≤ 3 * δ_grid / δ_disc ≤ 3 * ε / 16`.
    have hD_small : δ_disc * D_real ≤ 3 * δ_grid := by linarith
    have hD_eps : D_real ≤ 3 * ε / 16 := by
      have : δ_disc * D_real ≤ δ_disc * (3 * ε / 16) := by nlinarith
      exact le_of_mul_le_mul_left this hδ_disc_pos
    -- At `i0`, `|y i0 - x' i0| ≤ |y i0 - h' i0| + |x' i0 - h' i0| ≤ 2 * D_real + 3 * δ_grid`
    have htri0 : |y i0 - x' i0| ≤ |y i0 - h' i0| + |h' i0 - x' i0| := by
      have : y i0 - x' i0 = (y i0 - h' i0) + (h' i0 - x' i0) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm (h' i0) (x' i0)] at htri0
    have hy0 := hy_h'_le i0
    have hx0 := hx'_h'_le i0
    have h3δ : 3 * δ_grid ≤ 3 * ε / 16 := by nlinarith
    have hD_nonneg' : 0 ≤ δ_disc * D_real := mul_nonneg (le_of_lt hδ_disc_pos) hD_nonneg
    -- `|y i0 - x' i0| ≤ (2 - δ_disc) * D_real + 3 * δ_grid ≤ 2 * (3ε/16) + 3ε/16 = 9ε/16`? Wait:
    -- Better: `(1 - δ_disc) * D_real + 3 * δ_grid ≤ D_real + 3 * δ_grid`? Even sharper:
    -- Since `δ_disc * D_real ≤ 3 * δ_grid`, `|y i0 - h' i0| ≤ D_real - δ_disc * D_real + 3 * δ_grid ≤ D_real + 3 * δ_grid`
    -- Wait: `3 * δ_grid / δ_disc ≤ 3 * ε / 16`, so `2 * (3 * ε / 16) = 6 * ε / 16 = 3 * ε / 8 < ε / 2`!
    -- Wait: we also have `|y i0 - h' i0| ≤ D_real + 3 * δ_grid - δ_disc * D_real` -> actually `D_real` alone is `≤ 3ε/16`,
    -- and `3 * δ_grid ≤ 3 * δ_disc * ε / 16 ≤ 3 * ε / 16`, wait: `2 * (3/16) + 3/16 = 9/16 > 8/16`!
    -- AHA! Use `|y i0 - h' i0| ≤ (1 - δ_disc) * D_real + 3 * δ_grid` with `δ_disc * D_real ≤ 3 * δ_grid`:
    -- No, if `D_real ≤ 3 * δ_grid / δ_disc` then `(1 - δ_disc) * D_real + 3 * δ_grid ≤ 3 * δ_grid / δ_disc = 3ε/16`!!
    have hy0_sharp : (1 - δ_disc) * D_real + 3 * δ_grid ≤ 3 * δ_grid / δ_disc := by
      rw [le_div_iff₀ hδ_disc_pos]
      have : ((1 - δ_disc) * D_real + 3 * δ_grid) * δ_disc =
          (1 - δ_disc) * (δ_disc * D_real) + 3 * δ_grid * δ_disc := by ring
      rw [this]
      nlinarith
    have h3div : 3 * δ_grid / δ_disc ≤ 3 * ε / 16 := by
      rw [div_le_iff₀ hδ_disc_pos]; linarith
    linarith
  -- Now prove `IsLInfOracleAt h (contractionHV_f G) x`:
  intro i hmax
  have hi_dist : |x' i - h' i| = D_real := by
    rw [abs_gridToUnitQ_sub k x h hx hhGrid i, hmax]
  have hyi_lt : |y i - h' i| < |x' i - h' i| := by
    rw [hi_dist]; exact lt_of_le_of_lt (hy_h'_le i) hstrict
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  refine ⟨fun hle => ?_, fun hlt => ?_⟩
  · -- `x i ≤ h i`, so `x' i ≤ h' i`, hence `h' i - x' i = |x' i - h' i| > |y i - h' i| ≥ h' i - y i`, so `x' i < y i`!
    have hx'le : x' i ≤ h' i := by
      dsimp only [x', h']
      rw [gridToUnitQ_cast_real, gridToUnitQ_cast_real]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hpow_pos)
    have habs : |x' i - h' i| = h' i - x' i := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hylb : h' i - y i ≤ |y i - h' i| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have hx'lt_y : x' i < y i := by linarith
    have hq : gridToUnitQ k x i ≤ contractionEvalQ G x i := by
      have : ((gridToUnitQ k x i : ℚ) : ℝ) ≤ ((contractionEvalQ G x i : ℚ) : ℝ) := le_of_lt hx'lt_y
      exact_mod_cast this
    simp [contractionHV_f, k, hq]
  · -- `h i < x i`, so `h' i < x' i`, hence `x' i - h' i = |x' i - h' i| > |y i - h' i| ≥ y i - h' i`, so `y i < x' i`!
    have hx'gt : h' i < x' i := by
      dsimp only [x', h']
      rw [gridToUnitQ_cast_real, gridToUnitQ_cast_real]
      have hx1 : 1 ≤ x i := (hx i).1
      have hh1' : 1 ≤ h i := (hhGrid i).1
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) hpow_pos
    have habs : |x' i - h' i| = x' i - h' i := abs_of_pos (by linarith)
    have hyub : y i - h' i ≤ |y i - h' i| := le_abs_self _
    have hylt_x' : y i < x' i := by linarith
    have hq : ¬ (gridToUnitQ k x i ≤ contractionEvalQ G x i) := by
      intro hle'
      have : ((gridToUnitQ k x i : ℚ) : ℝ) ≤ ((contractionEvalQ G x i : ℚ) : ℝ) := by exact_mod_cast hle'
      linarith
    simp [contractionHV_f, k, hq]

end Fearnley
end EntropyGames
