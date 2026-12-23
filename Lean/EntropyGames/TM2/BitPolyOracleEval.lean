import EntropyGames.TM2.BitPolyRatSolver

/-!
# Bit-Level `Turing.FinTM2` Discounted-Operator Oracle Evaluator & Fearnley Reduction

Completes the pre-oracle half of Section 4 of *Entropy Games in Polynomial Time*
(Jiashuo Li and Haoran Xu):

1. **Rescaled `[0, 1]^n` Contraction & Fearnley Mesh Bound**:
   The rescaled discounted operator `T(z)_i = G_δ(B z)_i / B` maps `[0, 1]^n` into
   itself, is a `(1 - δ)`-contraction in `ℓ_∞`, has polynomially bounded Fearnley
   dyadic mesh parameter `fearnleyMeshK G` satisfying `2^{-k_mesh} ≤ δ · (δ^2 / (2 B)) / 16`,
   and any `z ∈ [0, 1]^n` with `‖T(z) - z‖_∞ ≤ δ^2 / (2 B)` rescales via `x = B · z`
   to a `ValidContractionAnswer G x`.
2. **Arbitrary-Precision Dyadic Evaluator (`evalDiscountedFPQ`)**:
   Evaluates `T(z)_i` to any requested accuracy `2^{-q}` using pure unsigned fixed-point
   arithmetic (`expNegFP`, `logFP`) and outputs exact dyadic rationals `d_i / 2^{q+1}`.
3. **Unconditional `Turing.FinTM2` Simultaneous Bit-Time & Peak Stack Space**:
   Compiles the dyadic evaluator to a single concrete `FiniteAlphabetMachine` (`Turing.FinTM2`)
   via `BitPoly → BitStackMachine → Turing.FinTM2` (`TM2OutputsInTimeSpace`), and pairs it
   with `entropy_games_rat_finTM2_time_space_unconditional` to give the complete one-call
   machine-level reduction to Fearnley's Theorem 4.1.
-/

namespace EntropyGames
namespace TM2
namespace BitPolyOracleEval

open scoped BigOperators
open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyDyadicBits
open EntropyGames.TM2.BitPolyInputParse
open EntropyGames.TM2.BitPolyGreedyBits
open EntropyGames.TM2.BitPolyRatSolver
open EntropyGames.TM2.BitStackTM

set_option autoImplicit false

/-! ## 1. Rescaled `[0, 1]^n` Contraction, Fearnley Mesh Bound & Free Initial State -/

/-- The rescaled discounted operator `z ↦ G_δ(B z) / B` on `[0, 1]^n` from Section 4
of the paper, where `B = canonicalBitWidth G` and `δ = 2^{-canonicalDyadicK G}`. -/
noncomputable def rescaledDiscounted {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  let B : ℝ := (canonicalBitWidth G : ℝ)
  let δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  G.discounted (fun j => B * z j) δ i / B

private lemma canonicalBitWidth_pos {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    0 < canonicalBitWidth G := by
  unfold canonicalBitWidth; omega

private lemma canonicalDyadicK_ge_two {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    2 ≤ canonicalDyadicK G := by
  unfold canonicalDyadicK polyDyadicK; omega

private lemma canonicalDelta_le_quarter {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    (2 : ℝ)⁻¹ ^ canonicalDyadicK G ≤ 1 / 4 := by
  have hk := canonicalDyadicK_ge_two G
  calc (2 : ℝ)⁻¹ ^ canonicalDyadicK G
      ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ = 1 / 4 := by norm_num

private lemma log_canonicalRowBound_le_bitWidth {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    Real.log (canonicalRowBound G : ℝ) ≤ (canonicalBitWidth G : ℝ) := by
  have hW : (canonicalRowBound G : ℝ) = (2 : ℝ) ^ canonicalBitWidth G := by
    unfold canonicalRowBound; push_cast; rfl
  rw [hW, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h1
    rwa [Real.log_exp] at h2
  nlinarith [Nat.cast_nonneg (α := ℝ) (canonicalBitWidth G)]

/-- `rescaledDiscounted G` maps the unit cube `[0, 1]^n` into `[0, 1]^n`. -/
theorem rescaledDiscounted_mem_unitBox {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z : Fin n → ℝ) (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) :
    ∀ i, 0 ≤ rescaledDiscounted G z i ∧ rescaledDiscounted G z i ≤ 1 := by
  intro i
  set B : ℝ := (canonicalBitWidth G : ℝ)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  have hBpos : 0 < B := Nat.cast_pos.mpr (canonicalBitWidth_pos G)
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < 1 := lt_of_le_of_lt (canonicalDelta_le_quarter G) (by norm_num)
  have hW1 : (1 : ℝ) ≤ (canonicalRowBound G : ℝ) := by
    exact_mod_cast (Nat.one_le_pow (canonicalBitWidth G) 2 (by norm_num))
  have hM : ∀ p, (∑ j : Fin n, (G.weight p j : ℝ)) ≤ (canonicalRowBound G : ℝ) := fun p => by
    exact_mod_cast rowSum_le_two_pow_explicitSize G p
  have hBx : ∀ j, 0 ≤ B * z j ∧ B * z j ≤ B := fun j =>
    ⟨mul_nonneg (le_of_lt hBpos) (hz j).1, by nlinarith [(hz j).2]⟩
  have hbox := discounted_mem_box G (fun j => B * z j) B (canonicalRowBound G : ℝ) δ
    hW1 (log_canonicalRowBound_le_bitWidth G) hδpos (le_of_lt hδlt) hBx hM i
  exact ⟨div_nonneg hbox.1 (le_of_lt hBpos), (div_le_one hBpos).mpr hbox.2⟩

/-- `rescaledDiscounted G` is a `(1 - δ)`-contraction in the `ℓ_∞` norm. -/
theorem rescaledDiscounted_contraction {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z1 z2 : Fin n → ℝ) (D : ℝ) (_hD : 0 ≤ D)
    (hdist : ∀ j, |z1 j - z2 j| ≤ D) :
    ∀ i, |rescaledDiscounted G z1 i - rescaledDiscounted G z2 i| ≤
      (1 - (2 : ℝ)⁻¹ ^ canonicalDyadicK G) * D := by
  intro i
  set B : ℝ := (canonicalBitWidth G : ℝ)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  have hBpos : 0 < B := Nat.cast_pos.mpr (canonicalBitWidth_pos G)
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < 1 := lt_of_le_of_lt (canonicalDelta_le_quarter G) (by norm_num)
  have hBx : ∀ j, |B * z1 j - B * z2 j| ≤ B * D := fun j => by
    rw [← mul_sub, abs_mul, abs_of_pos hBpos]
    exact mul_le_mul_of_nonneg_left (hdist j) (le_of_lt hBpos)
  have hlip := discounted_lipschitz G (fun j => B * z1 j) (fun j => B * z2 j) δ (B * D)
    hδpos (le_of_lt hδlt) hBx i
  unfold rescaledDiscounted
  dsimp only
  rw [← sub_div, abs_div, abs_of_pos hBpos, div_le_iff₀ hBpos]
  change |G.discounted (fun j => B * z1 j) δ i - G.discounted (fun j => B * z2 j) δ i| ≤ (1 - δ) * D * B
  linarith

/-- Explicit dyadic mesh parameter `k_mesh` for Fearnley's Section 4 algorithm applied to
`rescaledDiscounted G` with contraction factor `λ = 1 - δ` and tolerance `ε = δ^2 / (2 B)`. -/
def fearnleyMeshK {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℕ :=
  3 * canonicalDyadicK G + canonicalBitWidth G + 5

/-- `fearnleyMeshK G` is polynomially bounded in `explicitIntGameSize G`. -/
theorem fearnleyMeshK_poly {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    fearnleyMeshK G ≤ 68 * (explicitIntGameSize G + 1) ^ 3 := by
  have hk := canonicalDyadicK_poly_bound G
  have hb : canonicalBitWidth G = 2 * explicitIntGameSize G + 1 := rfl
  have hL : explicitIntGameSize G + 1 ≤ (explicitIntGameSize G + 1) ^ 3 := by
    have h1 : 1 ≤ (explicitIntGameSize G + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  unfold fearnleyMeshK
  omega

/-- `fearnleyMeshK G` satisfies Fearnley's Section 4 mesh requirement
`2^{-k_mesh} ≤ (1 - λ) * ε / 16` with `λ = 1 - δ` and `ε = δ^2 / (2 B)`. -/
theorem fearnleyMeshK_sufficient {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    let B : ℝ := (canonicalBitWidth G : ℝ)
    let δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
    (2 : ℝ)⁻¹ ^ fearnleyMeshK G ≤ δ * (δ ^ 2 / (2 * B)) / 16 := by
  intro B δ
  have hBpos : 0 < B := Nat.cast_pos.mpr (canonicalBitWidth_pos G)
  have hB_le : B ≤ (2 : ℝ) ^ canonicalBitWidth G := by
    have hnat : canonicalBitWidth G ≤ 2 ^ canonicalBitWidth G :=
      le_of_lt Nat.lt_two_pow_self
    have hR : (canonicalBitWidth G : ℝ) ≤ ((2 ^ canonicalBitWidth G : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [B] using hR
  have h1 : (2 : ℝ)⁻¹ ^ fearnleyMeshK G =
      δ ^ 3 * (2 : ℝ)⁻¹ ^ canonicalBitWidth G / 32 := by
    unfold fearnleyMeshK
    dsimp only [δ]
    rw [pow_add, pow_add, mul_comm 3, pow_mul]
    ring
  rw [h1]
  have h2 : (2 : ℝ)⁻¹ ^ canonicalBitWidth G ≤ 1 / B := by
    rw [le_div_iff₀ hBpos, inv_pow]
    calc (2 ^ canonicalBitWidth G : ℝ)⁻¹ * B
        ≤ (2 ^ canonicalBitWidth G : ℝ)⁻¹ * (2 : ℝ) ^ canonicalBitWidth G :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h3 : δ ^ 3 * (2 : ℝ)⁻¹ ^ canonicalBitWidth G ≤ δ ^ 3 * (1 / B) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  calc δ ^ 3 * (2 : ℝ)⁻¹ ^ canonicalBitWidth G / 32
      ≤ δ ^ 3 * (1 / B) / 32 := div_le_div_of_nonneg_right h3 (by norm_num)
    _ = δ * (δ ^ 2 / (2 * B)) / 16 := by ring

/-- Any rational `z ∈ [0, 1]^n` achieving residual `≤ δ^2 / (2 B)` for `rescaledDiscounted G`
rescales via `x_i = B · z_i` to a `ValidContractionAnswer G x`. -/
theorem rescaled_approx_fixedPoint_implies_valid {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z : Fin n → ℚ)
    (hz_box : ∀ i, 0 ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ 1)
    (hz_res : ∀ i, |rescaledDiscounted G (fun j => (z j : ℝ)) i - (z i : ℝ)| ≤
      ((2 : ℝ)⁻¹ ^ canonicalDyadicK G) ^ 2 / (2 * (canonicalBitWidth G : ℝ))) :
    ValidContractionAnswer G (fun i => (canonicalBitWidth G : ℚ) * z i) := by
  set B : ℝ := (canonicalBitWidth G : ℝ)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ canonicalDyadicK G
  have hBpos : 0 < B := Nat.cast_pos.mpr (canonicalBitWidth_pos G)
  constructor
  · intro i
    have hcast : (((canonicalBitWidth G : ℚ) * z i : ℚ) : ℝ) = B * (z i : ℝ) := by
      push_cast; rfl
    rw [hcast]
    exact ⟨mul_nonneg (le_of_lt hBpos) (hz_box i).1, by nlinarith [(hz_box i).2]⟩
  · intro i
    have hcast : ∀ j, (((canonicalBitWidth G : ℚ) * z j : ℚ) : ℝ) = B * (z j : ℝ) := fun j => by
      push_cast; rfl
    simp only [hcast]
    have hr := hz_res i
    unfold rescaledDiscounted at hr
    dsimp only at hr
    have heq : G.discounted (fun j => B * (z j : ℝ)) δ i - B * (z i : ℝ) =
        B * (G.discounted (fun j => B * (z j : ℝ)) δ i / B - (z i : ℝ)) := by
      field_simp [ne_of_gt hBpos]
    rw [heq, abs_mul, abs_of_pos hBpos]
    have hmul := mul_le_mul_of_nonneg_left hr (le_of_lt hBpos)
    calc B * |G.discounted (fun j => B * (z j : ℝ)) δ i / B - (z i : ℝ)|
        ≤ B * (δ ^ 2 / (2 * B)) := hmul
      _ = δ ^ 2 / 2 := by field_simp [ne_of_gt hBpos]

/-! ## 2. Arbitrary-Precision Fixed-Point Dyadic Evaluation of `rescaledDiscounted` -/

/-- Pure unsigned `ℕ` fixed-point evaluator for `rescaledDiscounted G z i`, returning an exact
dyadic numerator `d_i` representing `d_i / 2^{q + 1}` with error `≤ 2^{-q}`. -/
def evalDiscountedFPQ {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z : Fin n → ℚ) (q : ℕ) (i : Fin n) : ℕ :=
  let b := canonicalBitWidth G
  let k := canonicalDyadicK G
  let k_eff := k + q
  let P := fpPrec k_eff b
  let Y : Fin n → ℕ := fun j => quantizeY k P ((b : ℚ) * z j)
  let scoreP : Fin r → ℕ := fun p => evalActionScoreFP G Y k_eff b p
  let maxNextP : Fin m → ℕ := fun a =>
    (G.nextP a).sup' (G.nextP_nonempty a) scoreP
  let minNextT : ℕ :=
    (G.nextT i).inf' (G.nextT_nonempty i) maxNextP
  let shift := k + P - (q + 1)
  (minNextT / 2 ^ shift) / b

private lemma two_pow_gt_linear' (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

private lemma foldl_max_pos' {n : ℕ} (w Y : Fin n → ℕ) (hw : 0 < ∑ j : Fin n, w j) :
    let a := (List.finRange n).foldl (fun acc j => if 0 < w j then max acc (Y j) else acc) 0
    (∀ j : Fin n, 0 < w j → Y j ≤ a) ∧ (∃ j : Fin n, 0 < w j ∧ Y j = a) := by
  have hgen : ∀ (l : List (Fin n)) (init : ℕ),
      let a := l.foldl (fun acc j => if 0 < w j then max acc (Y j) else acc) init
      init ≤ a ∧ (∀ j ∈ l, 0 < w j → Y j ≤ a) ∧ (a = init ∨ ∃ j ∈ l, 0 < w j ∧ Y j = a) := by
    intro l
    induction l with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by simp at h, Or.inl rfl⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      split_ifs with hx
      · obtain ⟨h1, h2, h3⟩ := ih (max init (Y x))
        refine ⟨(le_max_left _ _).trans h1, fun j hj hwj => ?_, ?_⟩
        · rcases List.mem_cons.mp hj with rfl | hmem
          · exact (le_max_right _ _).trans h1
          · exact h2 j hmem hwj
        · rcases h3 with heq | ⟨j, hmem, hwj, hj_eq⟩
          · rcases le_total init (Y x) with hle | hle
            · exact Or.inr ⟨x, List.mem_cons_self, hx, by rw [heq, max_eq_right hle]⟩
            · exact Or.inl (by rw [heq, max_eq_left hle])
          · exact Or.inr ⟨j, List.mem_cons_of_mem x hmem, hwj, hj_eq⟩
      · obtain ⟨h1, h2, h3⟩ := ih init
        refine ⟨h1, fun j hj hwj => ?_, ?_⟩
        · rcases List.mem_cons.mp hj with rfl | hmem
          · exact absurd hwj hx
          · exact h2 j hmem hwj
        · rcases h3 with heq | ⟨j, hmem, hwj, hj_eq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨j, List.mem_cons_of_mem x hmem, hwj, hj_eq⟩
  obtain ⟨h0, hmax, hatt⟩ := hgen (List.finRange n) 0
  have hex : ∃ j : Fin n, 0 < w j := by
    by_contra! h
    have hz : ∀ j, w j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    simp [hz] at hw
  refine ⟨fun j hwj => hmax j (List.mem_finRange j) hwj, ?_⟩
  rcases hatt with heq | ⟨j, _, hwj, hj_eq⟩
  · obtain ⟨j0, hj0⟩ := hex
    have hle := hmax j0 (List.mem_finRange j0) hj0
    exact ⟨j0, hj0, by omega⟩
  · exact ⟨j, hwj, hj_eq⟩

private lemma foldl_add_finRange' {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin n, f j := by
  have hgen : ∀ (l : List (Fin n)) (init : ℕ),
      l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen, zero_add, ← Fin.sum_univ_def]

private lemma logSumExp_lipschitz_inf' {n : ℕ} (w : Fin n → ℕ) (y1 y2 : Fin n → ℝ) (ε : ℝ)
    (hw : 0 < ∑ j : Fin n, w j)
    (hdist : ∀ j : Fin n, |y1 j - y2 j| ≤ ε) :
    |Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (y1 j)) -
     Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (y2 j))| ≤ ε := by
  have hpos : ∀ y : Fin n → ℝ, 0 < ∑ j : Fin n, (w j : ℝ) * Real.exp (y j) := by
    intro y
    have hex : ∃ j : Fin n, 0 < w j := by
      by_contra! h; have hz : ∀ j, w j = 0 := fun j => Nat.eq_zero_of_le_zero (h j); simp [hz] at hw
    obtain ⟨j0, hj0⟩ := hex
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ j0))
    exact mul_pos (Nat.cast_pos.mpr hj0) (Real.exp_pos _)
  have hstep : ∀ a b : Fin n → ℝ, (∀ j, a j ≤ b j + ε) →
      Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (a j)) ≤
      Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (b j)) + ε := by
    intro a b hab
    have hsum : ∑ j : Fin n, (w j : ℝ) * Real.exp (a j) ≤
        Real.exp ε * ∑ j : Fin n, (w j : ℝ) * Real.exp (b j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [mul_left_comm, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hab j])) (Nat.cast_nonneg _)
    calc Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (a j))
        ≤ Real.log (Real.exp ε * ∑ j : Fin n, (w j : ℝ) * Real.exp (b j)) :=
          Real.log_le_log (hpos a) hsum
      _ = ε + Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (b j)) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos ε)) (ne_of_gt (hpos b)), Real.log_exp]
      _ = Real.log (∑ j : Fin n, (w j : ℝ) * Real.exp (b j)) + ε := add_comm _ _
  rw [abs_le]
  constructor
  · linarith [hstep y2 y1 (fun j => by linarith [(abs_le.mp (hdist j)).1])]
  · linarith [hstep y1 y2 (fun j => by linarith [(abs_le.mp (hdist j)).2])]

/-- Generalized fixed-point action-score error bound with arbitrary extra precision `q`:
`|G.actionScore x δ p - δ * (evalActionScoreFP G Y (k + q) b p / 2^P)| ≤ δ * 2^{-(k+q)} / 4`. -/
private lemma evalActionScoreFPQ_budget (k_eff b : ℕ) :
    let P := fpPrec k_eff b
    let H := fpH k_eff b
    let mShift := fpShift k_eff b
    let Nexp := fpExpPairs k_eff b
    let Mlog := fpLogTerms k_eff b
    let W : ℝ := (2 : ℝ) ^ b
    let ε_exp : ℝ := (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Nexp))
    (2 : ℝ)⁻¹ ^ P +
    W * (ε_exp + Real.exp (-(H : ℝ))) +
    ((2 : ℝ)⁻¹ ^ P + ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Mlog))) ≤
    (2 : ℝ)⁻¹ ^ k_eff / 4 := by
  intro P H mShift Nexp Mlog W ε_exp
  have h2m_le : (2 : ℝ) ^ mShift ≤ 4 * (H : ℝ) := by
    dsimp only [mShift, fpShift]
    have hHpos : 0 < 2 * H := by dsimp only [H, fpH]; omega
    have hlog : 2 ^ Nat.log 2 (2 * H) ≤ 2 * H := Nat.pow_log_le_self 2 (by omega)
    have hnat : 2 ^ (Nat.log 2 (2 * H) + 1) ≤ 4 * H := by rw [pow_succ]; omega
    exact_mod_cast hnat
  have hpow_le : ∀ a c : ℕ, a ≤ c → (2 : ℝ)⁻¹ ^ c ≤ (2 : ℝ)⁻¹ ^ a :=
    fun a c hac => pow_le_pow_of_le_one (by positivity) (by norm_num) hac
  have hlin_pow : ∀ a : ℕ, (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := fun a => by
    exact_mod_cast two_pow_gt_linear' a
  have hT1 : (2 : ℝ)⁻¹ ^ P ≤ (2 : ℝ)⁻¹ ^ (k_eff + 5) := hpow_le (k_eff + 5) P (by dsimp only [P, fpPrec]; omega)
  have hWeH : W * Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (k_eff + 4) := by
    have hexp2 : Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ H := by
      rw [inv_pow, Real.exp_neg]
      apply inv_anti₀ (by positivity)
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ H ≤ (Real.exp 1) ^ H := pow_le_pow_left₀ (by norm_num) h2e H
        _ = Real.exp (H : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hmul : W * (2 : ℝ)⁻¹ ^ H = (2 : ℝ)⁻¹ ^ (k_eff + 6) := by
      dsimp only [W, H, fpH]
      rw [inv_pow, inv_pow, show k_eff + b + 6 = b + (k_eff + 6) by omega, pow_add, mul_inv]
      field_simp
    calc W * Real.exp (-(H : ℝ))
        ≤ W * (2 : ℝ)⁻¹ ^ H := mul_le_mul_of_nonneg_left hexp2 (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k_eff + 6) := hmul
      _ ≤ (2 : ℝ)⁻¹ ^ (k_eff + 4) := hpow_le (k_eff + 4) (k_eff + 6) (by omega)
  have hcancel : ∀ a c : ℕ, (2 : ℝ) ^ a * (2 : ℝ)⁻¹ ^ (a + c) = (2 : ℝ)⁻¹ ^ c := by
    intro a c
    rw [inv_pow, inv_pow, pow_add, mul_inv]
    field_simp
  have hH_pow : 4 * (H : ℝ) ≤ (2 : ℝ) ^ H := by
    have hnat : 4 * H ≤ 2 ^ H := by
      have h6 : 6 ≤ H := by dsimp only [H, fpH]; omega
      have hlin := two_pow_gt_linear' (H - 3)
      have hpow : 2 ^ H = 8 * 2 ^ (H - 3) := by
        rw [show H = 3 + (H - 3) by omega, pow_add]; norm_num
      omega
    exact_mod_cast hnat
  have hWe1 : W * ((2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P)) ≤ (2 : ℝ)⁻¹ ^ (k_eff + 5) := by
    have hN_pow : 4 * (Nexp : ℝ) + 2 ≤ (2 : ℝ) ^ (Nexp + 2) := by
      have := hlin_pow Nexp; rw [pow_add]; linarith
    have hprod : W * (2 : ℝ) ^ mShift * (4 * (Nexp : ℝ) + 2) ≤ (2 : ℝ) ^ (b + H + (Nexp + 2)) := by
      dsimp only [W]; rw [pow_add, pow_add]
      have h1 : (2 : ℝ) ^ b * (2 : ℝ) ^ mShift ≤ (2 : ℝ) ^ b * (2 : ℝ) ^ H :=
        mul_le_mul_of_nonneg_left (le_trans h2m_le hH_pow) (by positivity)
      exact mul_le_mul h1 hN_pow (by positivity) (by positivity)
    have hP_ge : (b + H + (Nexp + 2)) + (k_eff + 5) ≤ P := by
      dsimp only [P, fpPrec, H, fpH, Nexp, fpExpPairs]; omega
    calc W * ((2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P))
        = (W * (2 : ℝ) ^ mShift * (4 * (Nexp : ℝ) + 2)) * (2 : ℝ)⁻¹ ^ P := by ring
      _ ≤ (2 : ℝ) ^ (b + H + (Nexp + 2)) * (2 : ℝ)⁻¹ ^ ((b + H + (Nexp + 2)) + (k_eff + 5)) :=
          mul_le_mul hprod (hpow_le _ _ hP_ge) (by positivity) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k_eff + 5) := hcancel _ _
  have hWe2 : W * ((2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp)) ≤ (2 : ℝ)⁻¹ ^ (k_eff + 5) := by
    have hprod : W * (2 : ℝ) ^ mShift ≤ (2 : ℝ) ^ (b + H) := by
      dsimp only [W]; rw [pow_add]
      exact mul_le_mul_of_nonneg_left (le_trans h2m_le hH_pow) (by positivity)
    have hN_ge : (b + H) + (k_eff + 5) ≤ 2 * Nexp := by
      dsimp only [H, fpH, Nexp, fpExpPairs]; omega
    calc W * ((2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp))
        = (W * (2 : ℝ) ^ mShift) * (2 : ℝ)⁻¹ ^ (2 * Nexp) := by ring
      _ ≤ (2 : ℝ) ^ (b + H) * (2 : ℝ)⁻¹ ^ ((b + H) + (k_eff + 5)) :=
          mul_le_mul hprod (hpow_le _ _ hN_ge) (by positivity) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k_eff + 5) := hcancel _ _
  have hL1 : ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P) ≤ (2 : ℝ)⁻¹ ^ (k_eff + 5) := by
    have hb_pow : (b : ℝ) + 1 ≤ (2 : ℝ) ^ b := hlin_pow b
    have hM_pow : 9 * (Mlog : ℝ) ≤ (2 : ℝ) ^ (Mlog + 4) := by
      have := hlin_pow Mlog; rw [pow_add]; linarith
    have hprod : ((b : ℝ) + 1) * (9 * (Mlog : ℝ)) ≤ (2 : ℝ) ^ (b + (Mlog + 4)) := by
      rw [pow_add]; exact mul_le_mul hb_pow hM_pow (by positivity) (by positivity)
    have hP_ge : (b + (Mlog + 4)) + (k_eff + 5) ≤ P := by
      dsimp only [P, fpPrec, Mlog, fpLogTerms]; omega
    calc ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P)
        = (((b : ℝ) + 1) * (9 * (Mlog : ℝ))) * (2 : ℝ)⁻¹ ^ P := by ring
      _ ≤ (2 : ℝ) ^ (b + (Mlog + 4)) * (2 : ℝ)⁻¹ ^ ((b + (Mlog + 4)) + (k_eff + 5)) :=
          mul_le_mul hprod (hpow_le _ _ hP_ge) (by positivity) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k_eff + 5) := hcancel _ _
  have hL2 : ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog) ≤ (2 : ℝ)⁻¹ ^ (k_eff + 5) := by
    have hb_pow : (b : ℝ) + 1 ≤ (2 : ℝ) ^ b := hlin_pow b
    have hM_ge : b + (k_eff + 5) ≤ 2 * Mlog := by dsimp only [Mlog, fpLogTerms]; omega
    calc ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog)
        ≤ (2 : ℝ) ^ b * (2 : ℝ)⁻¹ ^ (b + (k_eff + 5)) :=
          mul_le_mul hb_pow (hpow_le _ _ hM_ge) (by positivity) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k_eff + 5) := hcancel _ _
  have hsum_pow : (2 : ℝ)⁻¹ ^ (k_eff + 5) + (2 : ℝ)⁻¹ ^ (k_eff + 5) + (2 : ℝ)⁻¹ ^ (k_eff + 5) +
      (2 : ℝ)⁻¹ ^ (k_eff + 4) + (2 : ℝ)⁻¹ ^ (k_eff + 5) + (2 : ℝ)⁻¹ ^ (k_eff + 5) + (2 : ℝ)⁻¹ ^ (k_eff + 5) =
      (2 : ℝ)⁻¹ ^ k_eff / 4 := by
    rw [pow_add, pow_add]; ring
  have hsplit : W * (ε_exp + Real.exp (-(H : ℝ))) =
      W * ((2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P)) +
      W * ((2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp)) +
      W * Real.exp (-(H : ℝ)) := by dsimp only [ε_exp]; ring
  have hsplitL : ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Mlog)) =
      ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P) +
      ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog) := by ring
  linarith

theorem evalActionScoreFPQ_error {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (k q b : ℕ) (p : Fin r)
    (hx0 : ∀ j, 0 ≤ (x j : ℝ))
    (hM : ∑ j : Fin n, G.weight p j ≤ 2 ^ b) :
    let δ : ℝ := (2 : ℝ)⁻¹ ^ k
    let k_eff := k + q
    let P := fpPrec k_eff b
    let Y : Fin n → ℕ := fun j => quantizeY k P (x j)
    |G.actionScore (fun j => (x j : ℝ)) δ p -
      δ * ((evalActionScoreFP G Y k_eff b p : ℝ) / (2 : ℝ) ^ P)| ≤
      δ * ((2 : ℝ)⁻¹ ^ k_eff / 4) := by
  intro δ k_eff P Y
  set H := fpH k_eff b
  set mShift := fpShift k_eff b
  set Nexp := fpExpPairs k_eff b
  set Mlog := fpLogTerms k_eff b
  set W : ℝ := (2 : ℝ) ^ b
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hW1 : (1 : ℝ) ≤ W := one_le_pow₀ (by norm_num)
  have hδ_pos : 0 < δ := by positivity
  let yR : Fin n → ℝ := fun j => (1 - δ) * (x j : ℝ) / δ
  let yFP : Fin n → ℝ := fun j => (Y j : ℝ) / (2 : ℝ) ^ P
  have hyR_eq : ∀ j, yR j = ((2 ^ k - 1 : ℕ) : ℝ) * (x j : ℝ) := by
    intro j
    dsimp only [yR, δ]
    have h1le : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [inv_pow, div_inv_eq_mul]
    field_simp [h2k]
  have hy_err : ∀ j, |yR j - yFP j| ≤ (2 : ℝ)⁻¹ ^ P := by
    intro j
    rw [hyR_eq j]
    dsimp only [yFP, Y, quantizeY]
    have hxj0 : (0 : ℚ) ≤ x j := by exact_mod_cast hx0 j
    have hnum0 : 0 ≤ (x j).num := Rat.num_nonneg.mpr hxj0
    have htoNat : ((x j).num.toNat : ℝ) = ((x j).num : ℝ) := by
      have h1 : ((x j).num.toNat : ℤ) = (x j).num := Int.toNat_of_nonneg hnum0
      exact_mod_cast h1
    have hden_pos : (0 : ℝ) < ((x j).den : ℝ) := Nat.cast_pos.mpr (x j).pos
    have hx_eq : (x j : ℝ) = ((x j).num : ℝ) / ((x j).den : ℝ) := by
      rw [Rat.cast_def]
    set A := (2 ^ k - 1) * (x j).num.toNat * 2 ^ P
    set D := (x j).den
    have hD : 0 < D := (x j).pos
    have hdiv_lo : (A / D : ℕ) * D ≤ A := Nat.div_mul_le_self A D
    have hdiv_hi : A < (A / D + 1) * D := by
      have := Nat.lt_mul_div_succ A hD; linarith
    have hA_eq : (A : ℝ) / ((D : ℝ) * (2 : ℝ) ^ P) = ((2 ^ k - 1 : ℕ) : ℝ) * (x j : ℝ) := by
      dsimp only [A]
      rw [hx_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, htoNat]
      field_simp [ne_of_gt hden_pos, ne_of_gt h2P]
    rw [← hA_eq, abs_le]
    have hloR : ((A / D : ℕ) : ℝ) * (D : ℝ) ≤ (A : ℝ) := by exact_mod_cast hdiv_lo
    have hhiR : (A : ℝ) ≤ (((A / D : ℕ) : ℝ) + 1) * (D : ℝ) := by
      have : (A : ℝ) < (((A / D + 1 : ℕ) : ℝ)) * (D : ℝ) := by exact_mod_cast hdiv_hi
      push_cast at this; linarith
    have hdiv1 : ((A / D : ℕ) : ℝ) ≤ (A : ℝ) / (D : ℝ) := (le_div_iff₀ hden_pos).mpr hloR
    have hdiv2 : (A : ℝ) / (D : ℝ) ≤ ((A / D : ℕ) : ℝ) + 1 := (div_le_iff₀ hden_pos).mpr hhiR
    have hgoal1 : (A : ℝ) / ((D : ℝ) * (2 : ℝ) ^ P) - ((A / D : ℕ) : ℝ) / (2 : ℝ) ^ P =
        ((A : ℝ) / (D : ℝ) - ((A / D : ℕ) : ℝ)) / (2 : ℝ) ^ P := by
      field_simp [ne_of_gt hden_pos, ne_of_gt h2P]
    rw [hgoal1, inv_pow]
    constructor
    · have : (0 : ℝ) ≤ ((A : ℝ) / (D : ℝ) - ((A / D : ℕ) : ℝ)) / (2 : ℝ) ^ P :=
        div_nonneg (by linarith) (le_of_lt h2P)
      linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ P)⁻¹ by positivity]
    · rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2P)
  have hstep1 : |Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)) -
      Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j))| ≤ (2 : ℝ)⁻¹ ^ P :=
    logSumExp_lipschitz_inf' (G.weight p) yR yFP ((2 : ℝ)⁻¹ ^ P) (G.weight_pos p) hy_err
  set aFP := (List.finRange n).foldl
    (fun acc j => if 0 < G.weight p j then max acc (Y j) else acc) 0
  obtain ⟨ha_ge, j0, hj0_w, hj0_eq⟩ := foldl_max_pos' (G.weight p) Y (G.weight_pos p)
  set aR : ℝ := (aFP : ℝ) / (2 : ℝ) ^ P
  have ha_shift : Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j)) =
      aR + Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j - aR)) := by
    have hsum_pos : 0 < ∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j - aR) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ j0))
      exact mul_pos (Nat.cast_pos.mpr hj0_w) (Real.exp_pos _)
    have hfac : ∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j) =
        Real.exp aR * ∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j - aR) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm, ← Real.exp_add, add_sub_cancel]
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos aR)) (ne_of_gt hsum_pos), Real.log_exp]
  set S_true : ℝ := ∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j - aR)
  have hS_true_ge : 1 ≤ S_true := by
    have h1 : (1 : ℝ) ≤ (G.weight p j0 : ℝ) * Real.exp (yFP j0 - aR) := by
      have h0 : yFP j0 - aR = 0 := by dsimp only [yFP, aR]; rw [hj0_eq]; ring
      rw [h0, Real.exp_zero, mul_one]
      exact_mod_cast hj0_w
    exact le_trans h1 (Finset.single_le_sum (f := fun j => (G.weight p j : ℝ) * Real.exp (yFP j - aR))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _))) (Finset.mem_univ j0))
  have hS_true_le : S_true ≤ W := by
    have hle : ∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j - aR) ≤
        ∑ j : Fin n, (G.weight p j : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hw : 0 < G.weight p j
      · have hle_a : yFP j ≤ aR := div_le_div_of_nonneg_right (by exact_mod_cast ha_ge j hw) (le_of_lt h2P)
        have hexp : Real.exp (yFP j - aR) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hexp
      · have hw0 : G.weight p j = 0 := by omega
        simp [hw0]
    have hMR : ∑ j : Fin n, (G.weight p j : ℝ) ≤ W := by
      dsimp only [W]
      have h1 : ((∑ j : Fin n, G.weight p j : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.mpr hM
      simpa using h1
    exact le_trans hle hMR
  set termFP : Fin n → ℕ := fun j =>
    let w := G.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then w * expNegFP U mShift Nexp P else 0
    else 0
  set sApprox := (List.finRange n).foldl (fun acc j =>
    let w := G.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
    else acc) 0
  have hsApprox_eq : sApprox = ∑ j : Fin n, termFP j := by
    have hfn : (fun acc (j : Fin n) =>
        let w := G.weight p j
        if 0 < w then
          let U := aFP - Y j
          if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
        else acc) = (fun acc j => acc + termFP j) := by
      funext acc j; dsimp only [termFP]; split_ifs <;> omega
    dsimp only [sApprox]; rw [hfn, foldl_add_finRange']
  have hmShift_ge : 2 * H ≤ 2 ^ mShift := by
    dsimp only [mShift, fpShift]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * H))
  have h2m_le : (2 : ℝ) ^ mShift ≤ 4 * (H : ℝ) := by
    dsimp only [mShift, fpShift]
    have hHpos : 0 < 2 * H := by dsimp only [H, fpH]; omega
    have hlog : 2 ^ Nat.log 2 (2 * H) ≤ 2 * H := Nat.pow_log_le_self 2 (by omega)
    have hnat : 2 ^ (Nat.log 2 (2 * H) + 1) ≤ 4 * H := by rw [pow_succ]; omega
    exact_mod_cast hnat
  set ε_exp : ℝ := (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Nexp))
  have hε_exp_nn : 0 ≤ ε_exp := by positivity
  have hterm_err : ∀ j : Fin n,
      |(termFP j : ℝ) / (2 : ℝ) ^ P - (G.weight p j : ℝ) * Real.exp (yFP j - aR)| ≤
        (G.weight p j : ℝ) * (ε_exp + Real.exp (-(H : ℝ))) := by
    intro j
    dsimp only [termFP]
    by_cases hw : 0 < G.weight p j
    · simp only [hw, ↓reduceIte]
      set U := aFP - Y j
      have hU_eq : -((U : ℝ) / (2 : ℝ) ^ P) = yFP j - aR := by
        have hle := ha_ge j hw
        dsimp only [U, yFP, aR]
        rw [Nat.cast_sub hle]; ring
      by_cases hU : U ≤ H * 2 ^ P
      · simp only [hU, ↓reduceIte]
        have hU_div : U / 2 ^ mShift ≤ 2 ^ P / 2 := by
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.two_pow_pos _)]
          have hP1 : 2 ^ P = 2 * (2 ^ P / 2) := by
            have hPpos : 1 ≤ P := by dsimp only [P, fpPrec]; omega
            have : 2 ^ P = 2 ^ (P - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hPpos]
            omega
          have hstep_a : H * 2 ^ P = (2 * H) * (2 ^ P / 2) := by
            calc H * 2 ^ P = H * (2 * (2 ^ P / 2)) := congrArg (H * ·) hP1
              _ = (2 * H) * (2 ^ P / 2) := by ring
          calc U ≤ H * 2 ^ P := hU
            _ = (2 * H) * (2 ^ P / 2) := hstep_a
            _ ≤ 2 ^ mShift * (2 ^ P / 2) := Nat.mul_le_mul_right _ hmShift_ge
            _ ≤ 2 ^ mShift * (2 ^ P / 2) + (2 ^ mShift - 1) := Nat.le_add_right _ _
        have hexp := expNegFP_error U mShift Nexp P hU_div (by dsimp only [Nexp, fpExpPairs]; omega)
        rw [hU_eq] at hexp
        have halg : ((G.weight p j * expNegFP U mShift Nexp P : ℕ) : ℝ) / (2 : ℝ) ^ P -
            (G.weight p j : ℝ) * Real.exp (yFP j - aR) =
            (G.weight p j : ℝ) * ((expNegFP U mShift Nexp P : ℝ) / (2 : ℝ) ^ P - Real.exp (yFP j - aR)) := by
          push_cast; ring
        rw [halg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (le_trans hexp (by dsimp only [ε_exp]; linarith [Real.exp_pos (-(H : ℝ))]))
          (Nat.cast_nonneg _)
      · simp only [hU, ↓reduceIte, Nat.cast_zero, zero_div, zero_sub, abs_neg,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))]
        have hU_gt : (H : ℝ) < (U : ℝ) / (2 : ℝ) ^ P := by
          rw [lt_div_iff₀ h2P]
          have : H * 2 ^ P < U := by omega
          exact_mod_cast this
        have hexp_le : Real.exp (yFP j - aR) ≤ Real.exp (-(H : ℝ)) := by
          rw [← hU_eq]; exact Real.exp_le_exp.mpr (by linarith)
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · simp only [hw, ↓reduceIte, Nat.cast_zero, zero_div]
      have hw0 : G.weight p j = 0 := by omega
      simp [hw0]
  have hsApprox_err : |(sApprox : ℝ) / (2 : ℝ) ^ P - S_true| ≤
      W * (ε_exp + Real.exp (-(H : ℝ))) := by
    rw [hsApprox_eq, Nat.cast_sum, Finset.sum_div]
    dsimp only [S_true]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin n, ((termFP j : ℝ) / (2 : ℝ) ^ P - (G.weight p j : ℝ) * Real.exp (yFP j - aR))|
        ≤ ∑ j : Fin n, |(termFP j : ℝ) / (2 : ℝ) ^ P - (G.weight p j : ℝ) * Real.exp (yFP j - aR)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, (G.weight p j : ℝ) * (ε_exp + Real.exp (-(H : ℝ))) :=
          Finset.sum_le_sum (fun j _ => hterm_err j)
      _ = (∑ j : Fin n, (G.weight p j : ℝ)) * (ε_exp + Real.exp (-(H : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ W * (ε_exp + Real.exp (-(H : ℝ))) := by
          have hMR : ∑ j : Fin n, (G.weight p j : ℝ) ≤ W := by
            dsimp only [W]
            have h1 : ((∑ j : Fin n, G.weight p j : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := Nat.cast_le.mpr hM
            simpa using h1
          exact mul_le_mul_of_nonneg_right hMR (by positivity)
  set sClip := max (2 ^ P) (min (2 ^ (P + b)) sApprox)
  have hsClip_ge : 2 ^ P ≤ sClip := le_max_left _ _
  have hsClip_le : sClip ≤ 2 ^ (P + b) := max_le (Nat.pow_le_pow_right (by norm_num) (by omega)) (min_le_left _ _)
  have hsClip_eq : (sClip : ℝ) / (2 : ℝ) ^ P =
      max 1 (min W ((sApprox : ℝ) / (2 : ℝ) ^ P)) := by
    have hdiv_min : ∀ a c : ℕ, ((min a c : ℕ) : ℝ) / (2 : ℝ) ^ P =
        min ((a : ℝ) / (2 : ℝ) ^ P) ((c : ℝ) / (2 : ℝ) ^ P) := by
      intro a c; rcases le_total a c with hle | hle
      · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
      · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
    have hdiv_max : ∀ a c : ℕ, ((max a c : ℕ) : ℝ) / (2 : ℝ) ^ P =
        max ((a : ℝ) / (2 : ℝ) ^ P) ((c : ℝ) / (2 : ℝ) ^ P) := by
      intro a c; rcases le_total a c with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
    dsimp only [sClip, W]
    rw [hdiv_max, hdiv_min, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [div_self (ne_of_gt h2P), pow_add, mul_div_cancel_left₀ _ (ne_of_gt h2P)]
  have hsClip_err : |(sClip : ℝ) / (2 : ℝ) ^ P - S_true| ≤
      W * (ε_exp + Real.exp (-(H : ℝ))) := by
    rw [hsClip_eq]
    exact le_trans (clip_error_le hS_true_ge hS_true_le) hsApprox_err
  have hlog_lip : |Real.log ((sClip : ℝ) / (2 : ℝ) ^ P) - Real.log S_true| ≤
      W * (ε_exp + Real.exp (-(H : ℝ))) := by
    have h1 : (1 : ℝ) ≤ (sClip : ℝ) / (2 : ℝ) ^ P := (one_le_div h2P).mpr (by exact_mod_cast hsClip_ge)
    exact le_trans (log_lipschitz_on_ge_one h1 hS_true_ge) hsClip_err
  have hlog_fp := logFP_error sClip b Mlog P hsClip_ge hsClip_le
  have heval_eq : (evalActionScoreFP G Y k_eff b p : ℝ) / (2 : ℝ) ^ P =
      aR + (logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P := by
    unfold evalActionScoreFP
    dsimp only [P, H, mShift, Nexp, Mlog, aFP, sApprox, sClip, aR]
    rw [Nat.cast_add, add_div]
  have htotal : |Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)) -
      (evalActionScoreFP G Y k_eff b p : ℝ) / (2 : ℝ) ^ P| ≤
      (2 : ℝ)⁻¹ ^ P +
      W * (ε_exp + Real.exp (-(H : ℝ))) +
      ((2 : ℝ)⁻¹ ^ P + ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Mlog))) := by
    rw [heval_eq]
    have htri1 := abs_sub_le
      (Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)))
      (Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j)))
      (aR + (logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P)
    rw [ha_shift] at htri1
    have hcancel : (aR + Real.log S_true) - (aR + (logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P) =
        Real.log S_true - (logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P := by ring
    rw [hcancel] at htri1
    have htri2 := abs_sub_le (Real.log S_true) (Real.log ((sClip : ℝ) / (2 : ℝ) ^ P))
      ((logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P)
    rw [abs_sub_comm (Real.log S_true) (Real.log ((sClip : ℝ) / (2 : ℝ) ^ P))] at htri2
    rw [abs_sub_comm (Real.log ((sClip : ℝ) / (2 : ℝ) ^ P)) ((logFP sClip b Mlog P : ℝ) / (2 : ℝ) ^ P)] at htri2
    rw [ha_shift] at hstep1
    linarith
  have hbudget := evalActionScoreFPQ_budget k_eff b
  have hfinal : G.actionScore (fun j => (x j : ℝ)) δ p -
      δ * ((evalActionScoreFP G Y k_eff b p : ℝ) / (2 : ℝ) ^ P) =
      δ * (Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)) -
        (evalActionScoreFP G Y k_eff b p : ℝ) / (2 : ℝ) ^ P) := by
    unfold Game.actionScore; dsimp only [yR]; ring
  rw [hfinal, abs_mul, abs_of_pos hδ_pos]
  exact mul_le_mul_of_nonneg_left (le_trans htotal hbudget) (le_of_lt hδ_pos)

private lemma abs_sup'_sub_sup'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) (ε : ℝ) (h : ∀ a ∈ s, |f a - g a| ≤ ε) :
    |s.sup' hs f - s.sup' hs g| ≤ ε := by
  rw [abs_le]
  constructor
  · have : s.sup' hs g ≤ s.sup' hs f + ε := by
      apply Finset.sup'_le; intro a ha
      have h1 := (abs_le.mp (h a ha)).1
      have h2 := Finset.le_sup' f ha
      linarith
    linarith
  · have : s.sup' hs f ≤ s.sup' hs g + ε := by
      apply Finset.sup'_le; intro a ha
      have h1 := (abs_le.mp (h a ha)).2
      have h2 := Finset.le_sup' g ha
      linarith
    linarith

private lemma abs_inf'_sub_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) (ε : ℝ) (h : ∀ a ∈ s, |f a - g a| ≤ ε) :
    |s.inf' hs f - s.inf' hs g| ≤ ε := by
  rw [abs_le]
  constructor
  · have : s.inf' hs g - ε ≤ s.inf' hs f := by
      apply Finset.le_inf'; intro a ha
      have h1 := (abs_le.mp (h a ha)).1
      have h2 := Finset.inf'_le g ha
      linarith
    linarith
  · have : s.inf' hs f - ε ≤ s.inf' hs g := by
      apply Finset.le_inf'; intro a ha
      have h1 := (abs_le.mp (h a ha)).2
      have h2 := Finset.inf'_le f ha
      linarith
    linarith

/-- Exact accuracy theorem for the dyadic evaluator `evalDiscountedFPQ`:
for every rational `z ∈ [0, 1]^n`, `evalDiscountedFPQ G z q i / 2^{q + 1}` approximates
`rescaledDiscounted G z i` to within `2^{-q}`. -/
theorem evalDiscountedFPQ_error {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (z : Fin n → ℚ) (q : ℕ) (i : Fin n)
    (hz : ∀ j, 0 ≤ (z j : ℝ)) :
    |(evalDiscountedFPQ G z q i : ℝ) / (2 : ℝ) ^ (q + 1) -
      rescaledDiscounted G (fun j => (z j : ℝ)) i| ≤ (2 : ℝ)⁻¹ ^ q := by
  set b := canonicalBitWidth G
  set k := canonicalDyadicK G
  set k_eff := k + q
  set P := fpPrec k_eff b
  set B : ℝ := (b : ℝ)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hBpos : 0 < B := Nat.cast_pos.mpr (canonicalBitWidth_pos G)
  have hBge1 : (1 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast (show 1 ≤ b from canonicalBitWidth_pos G)
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  set x : Fin n → ℚ := fun j => (b : ℚ) * z j
  have hx0 : ∀ j, 0 ≤ (x j : ℝ) := fun j => by
    dsimp only [x]; push_cast; exact mul_nonneg (le_of_lt hBpos) (hz j)
  set Y : Fin n → ℕ := fun j => quantizeY k P (x j)
  set scoreP : Fin r → ℕ := fun p => evalActionScoreFP G Y k_eff b p
  set scoreR : Fin r → ℝ := fun p => δ * ((scoreP p : ℝ) / (2 : ℝ) ^ P)
  have hscore_err : ∀ p : Fin r,
      |G.actionScore (fun j => B * (z j : ℝ)) δ p - scoreR p| ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by
    intro p
    have hM : ∑ j : Fin n, G.weight p j ≤ 2 ^ b := rowSum_le_two_pow_explicitSize G p
    have herr := evalActionScoreFPQ_error G x k q b p hx0 hM
    have hx_eq : (fun j => (x j : ℝ)) = (fun j => B * (z j : ℝ)) := by
      funext j; dsimp only [x, B]; push_cast; rfl
    rw [hx_eq] at herr
    refine le_trans herr ?_
    have h1 : δ * ((2 : ℝ)⁻¹ ^ k_eff / 4) = (2 : ℝ)⁻¹ ^ (2 * k + q + 2) := by
      dsimp only [δ, k_eff]; rw [pow_add, pow_add, two_mul, pow_add]; ring
    rw [h1]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  set maxNextP : Fin m → ℕ := fun a => (G.nextP a).sup' (G.nextP_nonempty a) scoreP
  set minNextT : ℕ := (G.nextT i).inf' (G.nextT_nonempty i) maxNextP
  have hmono : Monotone (fun u : ℕ => δ * ((u : ℝ) / (2 : ℝ) ^ P)) := by
    intro u v huv
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr huv) (le_of_lt h2P)
  -- Build a `GreedyPair G scoreR` whose value at `i` equals `δ * (minNextT / 2^P)`
  let gApprox : GreedyPair G scoreR :=
    let tFun : Fin m → Fin r := fun a => (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreP).val
    let sFun : Fin n → Fin m := fun u =>
      (argminNatFin (G.nextT u) (G.nextT_nonempty u) (fun a => scoreP (tFun a))).val
    { s := ⟨sFun, fun u => (argminNatFin (G.nextT u) (G.nextT_nonempty u) (fun a => scoreP (tFun a))).property.1⟩
      t := ⟨tFun, fun a => (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreP).property.1⟩
      max_t := fun a p hp => hmono ((argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreP).property.2 p hp)
      min_s := fun u a ha => hmono ((argminNatFin (G.nextT u) (G.nextT_nonempty u) (fun c => scoreP (tFun c))).property.2 a ha) }
  have hmax_eq : ∀ a : Fin m,
      scoreP (gApprox.t.val a) = maxNextP a := by
    intro a
    apply le_antisymm
    · exact Finset.le_sup' scoreP (gApprox.t.property a)
    · apply Finset.sup'_le; intro p hp
      exact (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreP).property.2 p hp
  have hmin_eq : scoreP (gApprox.t.val (gApprox.s.val i)) = minNextT := by
    apply le_antisymm
    · apply Finset.le_inf'; intro a ha
      rw [← hmax_eq a]
      exact (argminNatFin (G.nextT i) (G.nextT_nonempty i) (fun c => scoreP (gApprox.t.val c))).property.2 a ha
    · rw [hmax_eq (gApprox.s.val i)]
      exact Finset.inf'_le maxNextP (gApprox.s.property i)
  have hgApprox_val : gApprox.value i = δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) := by
    change scoreR (gApprox.t.val (gApprox.s.val i)) = _
    dsimp only [scoreR]; rw [hmin_eq]
  have hdisc_err : |G.discounted (fun j => B * (z j : ℝ)) δ i -
      δ * ((minNextT : ℝ) / (2 : ℝ) ^ P)| ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by
    rw [← hgApprox_val]
    unfold Game.discounted
    exact greedyValueError (Classical.choice (greedy_exists G (G.actionScore (fun j => B * (z j : ℝ)) δ)))
      gApprox ((2 : ℝ)⁻¹ ^ (q + 1)) hscore_err i
  have hrescaled_err : |δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) / B -
      rescaledDiscounted G (fun j => (z j : ℝ)) i| ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by
    unfold rescaledDiscounted
    dsimp only [B, δ]
    rw [← sub_div, abs_div, abs_of_pos hBpos, abs_sub_comm]
    calc |G.discounted (fun j => B * (z j : ℝ)) δ i - δ * ((minNextT : ℝ) / (2 : ℝ) ^ P)| / B
        ≤ (2 : ℝ)⁻¹ ^ (q + 1) / B := div_le_div_of_nonneg_right hdisc_err (le_of_lt hBpos)
      _ ≤ (2 : ℝ)⁻¹ ^ (q + 1) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hBge1
      _ = (2 : ℝ)⁻¹ ^ (q + 1) := div_one _
  -- Rounding error from `(minNextT / 2^shift) / b`
  set shift := k + P - (q + 1)
  have hshift_eq : shift + (q + 1) = k + P := by
    dsimp only [shift, P, fpPrec, k_eff]; omega
  have hdiv_eq : (minNextT / 2 ^ shift) / b = minNextT / (b * 2 ^ shift) := by
    rw [Nat.div_div_eq_div_mul, mul_comm]
  set D := b * 2 ^ shift
  have hDpos : 0 < D := Nat.mul_pos (canonicalBitWidth_pos G) (Nat.two_pow_pos shift)
  have hDRpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hq_lo : ((minNextT / D : ℕ) : ℝ) ≤ (minNextT : ℝ) / (D : ℝ) := by
    rw [le_div_iff₀ hDRpos]; exact_mod_cast Nat.div_mul_le_self minNextT D
  have hq_hi : (minNextT : ℝ) / (D : ℝ) < ((minNextT / D : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDRpos]
    have := Nat.lt_mul_div_succ minNextT hDpos
    have : (minNextT : ℝ) < ((minNextT / D + 1 : ℕ) : ℝ) * (D : ℝ) := by
      exact_mod_cast (by linarith : minNextT < (minNextT / D + 1) * D)
    push_cast at this; linarith
  have hval_eq : δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) / B =
      ((minNextT : ℝ) / (D : ℝ)) / (2 : ℝ) ^ (q + 1) := by
    dsimp only [D, B, δ]
    push_cast
    rw [inv_pow]
    have hpow : (2 : ℝ) ^ shift * (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ P := by
      rw [← pow_add, ← pow_add, hshift_eq]
    field_simp [ne_of_gt hBpos, ne_of_gt h2P]
    rw [mul_assoc (minNextT : ℝ), hpow]
    ring
  have hround_err : |(evalDiscountedFPQ G z q i : ℝ) / (2 : ℝ) ^ (q + 1) -
      δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) / B| ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by
    have heval_d : evalDiscountedFPQ G z q i = minNextT / D := by
      unfold evalDiscountedFPQ
      dsimp only [b, k, k_eff, P, Y, scoreP, maxNextP, minNextT, shift, D]
      exact hdiv_eq
    have h2q1 : (0 : ℝ) < (2 : ℝ) ^ (q + 1) := by positivity
    rw [heval_d, hval_eq, ← sub_div, abs_div, abs_of_pos h2q1, inv_pow, ← one_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2q1)
    rw [abs_le]
    constructor <;> linarith
  have hsum : (2 : ℝ)⁻¹ ^ (q + 1) + (2 : ℝ)⁻¹ ^ (q + 1) = (2 : ℝ)⁻¹ ^ q := by
    rw [pow_succ]; ring
  calc |(evalDiscountedFPQ G z q i : ℝ) / (2 : ℝ) ^ (q + 1) -
        rescaledDiscounted G (fun j => (z j : ℝ)) i|
      ≤ |(evalDiscountedFPQ G z q i : ℝ) / (2 : ℝ) ^ (q + 1) -
          δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) / B| +
        |δ * ((minNextT : ℝ) / (2 : ℝ) ^ P) / B -
          rescaledDiscounted G (fun j => (z j : ℝ)) i| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ)⁻¹ ^ (q + 1) + (2 : ℝ)⁻¹ ^ (q + 1) := add_le_add hround_err hrescaled_err
    _ = (2 : ℝ)⁻¹ ^ q := hsum

/-! ## 3. Bit-Level `BitPoly` Discounted-Operator Oracle Evaluator -/

/-- Prefix-free input bundle for the discounted-operator oracle evaluator:
an explicit integer-weight game `G`, a rational query vector `z ∈ [0, 1]^n`,
and a unary target precision parameter `prec` (`q : ℕ`). -/
structure OracleQueryInput where
  n : ℕ
  m : ℕ
  r : ℕ
  game : Game (Fin n) (Fin m) (Fin r)
  queryVec : Fin n → ℚ
  prec : ℕ

/-- Prefix-free binary encoding of an `OracleQueryInput` (with `prec` encoded in unary
so polynomial bit-time in `|encodeOracleQueryInput inp|` is polynomial in `|G| + |z| + q`). -/
def encodeOracleQueryInput (inp : OracleQueryInput) : List Bool :=
  encodeIntGame inp.game ++
  encodeList encodeRat ((List.finRange inp.n).map inp.queryVec) ++
  List.replicate inp.prec true

private lemma fixedLoop_length_inv (step : List Bool → List Bool → List Bool) (init c : List Bool)
    (L : ℕ) (hinit : init.length = L)
    (hstep : ∀ idx acc, acc.length = L → (step idx acc).length = L) :
    (fixedLoop step init c).length = L := by
  induction c with
  | nil => simpa [fixedLoop] using hinit
  | cons _ cs ih => simp only [fixedLoop]; exact hstep cs _ ih

private lemma fixedLoop_length_le_poly {m : ℕ} {w : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) :
    ∃ C D : ℕ, ∀ (c : List Bool) (v : Fin m → List Bool) (x : List Bool),
      x.length = (w v).length → x.length ≤ C * (c.length + tupleLen v + 1) ^ D := by
  obtain ⟨C, D, hCD⟩ := BitPoly.length_poly hw
  exact ⟨C, D, fun c v x hx => hx ▸ le_trans (hCD v)
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D))⟩

/-- Extract the trailing unary precision `q_u` from `encodeOracleQueryInput inp`. -/
def parseQ_u (xs : List Bool) : List Bool :=
  skipRats (parseN_u xs) (decodePrefixNatRest (parseOracleStream xs))

/-- Effective precision parameter `k_eff = k + q` in unary. -/
def parseKP_u (xs : List Bool) : List Bool :=
  parseK_u xs ++ parseQ_u xs

/-- Exact unary `fpH (k + q) b = (k + q) + b + 6`. -/
def parseHQ_u (xs : List Bool) : List Bool :=
  parseKP_u xs ++ parseB_u xs ++ List.replicate 6 true

/-- Exact unary `fpShift (k + q) b = Nat.log 2 (2 * fpH (k + q) b) + 1`. -/
def parseMShiftQ_u (xs : List Bool) : List Bool :=
  stripTrailingFalse (unaryToBinLoop (parseHQ_u xs ++ parseHQ_u xs))

/-- Exact unary `fpExpPairs (k + q) b = (k + q) + b + 16`. -/
def parseNExpQ_u (xs : List Bool) : List Bool :=
  parseKP_u xs ++ parseB_u xs ++ List.replicate 16 true

/-- Exact unary `fpLogTerms (k + q) b = (k + q) + b + 10`. -/
def parseMLogQ_u (xs : List Bool) : List Bool :=
  parseKP_u xs ++ parseB_u xs ++ List.replicate 10 true

/-- Exact unary `fpPrec (k + q) b = 3 * (k + q + b) + 30`. -/
def parsePQ_u (xs : List Bool) : List Bool :=
  let kp := parseKP_u xs
  let b := parseB_u xs
  kp ++ kp ++ kp ++ b ++ b ++ b ++ List.replicate 30 true

/-- Working bit-width `w_u` dominating `xs.length` and `2*(P + k_eff + b) + 64`. -/
def parseWQ_u (xs : List Bool) : List Bool :=
  let p := parsePQ_u xs
  let kp := parseKP_u xs
  let b := parseB_u xs
  xs ++ p ++ p ++ kp ++ kp ++ b ++ b ++ List.replicate 64 true

/-- Right-shift amount `k + P - (q + 1) = 4*k + 2*q + 3*b + 29` in unary. -/
def parseShiftQ_u (xs : List Bool) : List Bool :=
  let k := parseK_u xs
  let q := parseQ_u xs
  let b := parseB_u xs
  k ++ k ++ k ++ k ++ q ++ q ++ b ++ b ++ b ++ List.replicate 29 true

theorem parseQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseQ_u (xs v)) :=
  skipRats_bitPoly (parseN_u_bitPoly hxs) (BitPoly.decodePrefixNatRest (parseOracleStream_bitPoly hxs))

theorem parseKP_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseKP_u (xs v)) :=
  BitPoly.append (parseK_u_bitPoly hxs) (parseQ_u_bitPoly hxs)

theorem parseHQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseHQ_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseKP_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 6 true))

theorem parseMShiftQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseMShiftQ_u (xs v)) :=
  BitPoly.stripTrailingFalse (BitPoly.unaryToBin
    (BitPoly.append (parseHQ_u_bitPoly hxs) (parseHQ_u_bitPoly hxs)))

theorem parseNExpQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseNExpQ_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseKP_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 16 true))

theorem parseMLogQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseMLogQ_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseKP_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 10 true))

theorem parsePQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parsePQ_u (xs v)) := by
  unfold parsePQ_u; dsimp only
  have hkp := parseKP_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hkp hkp) hkp) hb) hb) hb)
    (BitPoly.const (List.replicate 30 true))

theorem parseWQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseWQ_u (xs v)) := by
  unfold parseWQ_u; dsimp only
  have hp := parsePQ_u_bitPoly hxs
  have hkp := parseKP_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hxs hp) hp) hkp) hkp) hb) hb)
    (BitPoly.const (List.replicate 64 true))

theorem parseShiftQ_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseShiftQ_u (xs v)) := by
  unfold parseShiftQ_u; dsimp only
  have hk := parseK_u_bitPoly hxs
  have hq := parseQ_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append
    (BitPoly.append (BitPoly.append (BitPoly.append hk hk) hk) hk) hq) hq) hb) hb) hb)
    (BitPoly.const (List.replicate 29 true))

/-- Quantized coordinate `Y_j = quantizeY k P (B * z_j)` as a `parseWQ_u xs`-bit word. -/
def evalYQBits (xs j_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let k_u := parseK_u xs
  let p_u := parsePQ_u xs
  let b_bin := padFalse w (unaryToBinLoop (parseB_u xs))
  let oStream := parseOracleStream xs
  let num := padFalse w (nthRatNumInList oStream j_u)
  let den := nthRatDenInList oStream j_u
  quantizeYBits w k_u p_u (padFalse w (mulBits w b_bin num)) den

theorem evalYQBits_length (xs j_u : List Bool) :
    (evalYQBits xs j_u).length = (parseWQ_u xs).length :=
  quantizeYBits_length _ _ _ _ _

theorem evalYQBits_bitPoly {m : ℕ} {xs j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hj : BitPoly j_u) :
    BitPoly (fun v => evalYQBits (xs v) (j_u v)) := by
  unfold evalYQBits; dsimp only
  have hw := parseWQ_u_bitPoly hxs
  have hb := BitPoly.padFalse hw (BitPoly.unaryToBin (parseB_u_bitPoly hxs))
  have hnum := BitPoly.padFalse hw (nthRatNumInList_bitPoly (parseOracleStream_bitPoly hxs) hj)
  exact quantizeYBits_bitPoly hw (parseK_u_bitPoly hxs) (parsePQ_u_bitPoly hxs)
    (BitPoly.padFalse hw (BitPoly.mulBits hw hb hnum))
    (nthRatDenInList_bitPoly (parseOracleStream_bitPoly hxs) hj)

/-- Compute `aFP(p) = max_{j : w_{pj} > 0} Y_j` as a `parseWQ_u xs`-bit word. -/
def evalAFPQBits (xs p_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let n_u := parseN_u xs
  let wStream := parseWeightStream xs
  fixedLoop (fun j_u acc =>
    let wij := padFalse w (nthEntryInMatrix wStream p_u j_u)
    let yj := evalYQBits xs j_u
    bitIf (isPosBits w wij) (maxBits w acc yj) acc) (replicateFalse w) n_u

private lemma bitIf_length_eq (cond a b : List Bool) (L : ℕ) (ha : a.length = L) (hb : b.length = L) :
    (bitIf cond a b).length = L := by
  cases cond with
  | nil => simpa [bitIf] using hb
  | cons c cs => cases c <;> simp [bitIf, ha, hb]

theorem evalAFPQBits_length (xs p_u : List Bool) :
    (evalAFPQBits xs p_u).length = (parseWQ_u xs).length := by
  unfold evalAFPQBits; dsimp only
  exact fixedLoop_length_inv _ _ _ (parseWQ_u xs).length (by simp [replicateFalse])
    (fun _ _ hacc => bitIf_length_eq _ _ _ _ (maxBits_length _ _ _) hacc)

theorem evalAFPQBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => evalAFPQBits (u 0) (u 1)) := by
  have hxs : BitPoly (fun u : Fin 2 → List Bool => u 0) := BitPoly.proj 0
  have hw := parseWQ_u_bitPoly hxs
  have hclock := parseN_u_bitPoly hxs
  have hinit := BitPoly.replicateFalse hw
  have hstep : BitPoly (fun v : Fin 4 → List Bool =>
      let xs := v 2; let p_u := v 3; let j_u := v 0; let acc := v 1
      let w := parseWQ_u xs
      let wij := padFalse w (nthEntryInMatrix (parseWeightStream xs) p_u j_u)
      let yj := evalYQBits xs j_u
      bitIf (isPosBits w wij) (maxBits w acc yj) acc) := by
    have hxs4 : BitPoly (fun v : Fin 4 → List Bool => v 2) := BitPoly.proj 2
    have hp4 : BitPoly (fun v : Fin 4 → List Bool => v 3) := BitPoly.proj 3
    have hj4 : BitPoly (fun v : Fin 4 → List Bool => v 0) := BitPoly.proj 0
    have hacc4 : BitPoly (fun v : Fin 4 → List Bool => v 1) := BitPoly.proj 1
    have hw4 := parseWQ_u_bitPoly hxs4
    have hwij4 := BitPoly.padFalse hw4 (nthEntryInMatrix_bitPoly (parseWeightStream_bitPoly hxs4) hp4 hj4)
    have hcond4 : BitPoly (fun v : Fin 4 → List Bool =>
        isPosBits (parseWQ_u (v 2)) (padFalse (parseWQ_u (v 2)) (nthEntryInMatrix (parseWeightStream (v 2)) (v 3) (v 0)))) :=
      (BitPoly.ltBits hw4 (BitPoly.const []) hwij4).of_eq fun _ => rfl
    have hy4 := evalYQBits_bitPoly hxs4 hj4
    exact BitPoly.bitIf hcond4 (maxBits_bitPoly hw4 hacc4 hy4) hacc4
  obtain ⟨C, D, hCD⟩ := fixedLoop_length_le_poly hw
  have hfl := BitPoly.fixedLoop C D hclock hinit hstep (fun c v =>
    hCD c v _ (fixedLoop_length_inv _ _ c (parseWQ_u (v 0)).length List.length_replicate
      (fun _ _ hacc => bitIf_length_eq _ _ _ _ (maxBits_length _ _ _) hacc)))
  exact hfl.of_eq fun _ => rfl

theorem evalAFPQBits_bitPoly {m : ℕ} {xs p_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) :
    BitPoly (fun v => evalAFPQBits (xs v) (p_u v)) :=
  (BitPoly.comp2 evalAFPQBits_bitPoly2 hxs hp).of_eq fun _ => rfl

/-- Compute `sApprox(p)` at precision `k + q` as a `parseWQ_u xs`-bit word. -/
def evalSApproxQBits (xs p_u aFP : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let n_u := parseN_u xs
  let p_prec := parsePQ_u xs
  let mShift_u := parseMShiftQ_u xs
  let nExp_u := parseNExpQ_u xs
  let wStream := parseWeightStream xs
  let H_bin := padFalse w (unaryToBinLoop (parseHQ_u xs))
  let H_scaled := padFalse w (replicateFalse p_prec ++ H_bin)
  fixedLoop (fun j_u acc =>
    let wij := padFalse w (nthEntryInMatrix wStream p_u j_u)
    let yj := evalYQBits xs j_u
    let U := subBits w aFP yj
    let eVal := expNegFPBits w p_prec U mShift_u nExp_u
    let term := padFalse w (mulBits w wij eVal)
    let nextAcc := padFalse w (addBits w acc term)
    let cond := boolAnd (isPosBits w wij) (leBits w U H_scaled)
    bitIf cond nextAcc acc) (replicateFalse w) n_u

theorem evalSApproxQBits_length (xs p_u aFP : List Bool) :
    (evalSApproxQBits xs p_u aFP).length = (parseWQ_u xs).length := by
  unfold evalSApproxQBits; dsimp only
  exact fixedLoop_length_inv _ _ _ (parseWQ_u xs).length (by simp [replicateFalse])
    (fun _ _ hacc => bitIf_length_eq _ _ _ _ (padFalse_length _ _) hacc)

theorem evalSApproxQBits_bitPoly3 :
    BitPoly (fun u : Fin 3 → List Bool => evalSApproxQBits (u 0) (u 1) (u 2)) := by
  have hxs : BitPoly (fun u : Fin 3 → List Bool => u 0) := BitPoly.proj 0
  have hw := parseWQ_u_bitPoly hxs
  have hclock := parseN_u_bitPoly hxs
  have hinit := BitPoly.replicateFalse hw
  have hstep : BitPoly (fun v : Fin 5 → List Bool =>
      let xs := v 2; let p_u := v 3; let aFP := v 4; let j_u := v 0; let acc := v 1
      let w := parseWQ_u xs
      let p_prec := parsePQ_u xs
      let H_bin := padFalse w (unaryToBinLoop (parseHQ_u xs))
      let H_scaled := padFalse w (replicateFalse p_prec ++ H_bin)
      let wij := padFalse w (nthEntryInMatrix (parseWeightStream xs) p_u j_u)
      let yj := evalYQBits xs j_u
      let U := subBits w aFP yj
      let eVal := expNegFPBits w p_prec U (parseMShiftQ_u xs) (parseNExpQ_u xs)
      let term := padFalse w (mulBits w wij eVal)
      let nextAcc := padFalse w (addBits w acc term)
      let cond := boolAnd (isPosBits w wij) (leBits w U H_scaled)
      bitIf cond nextAcc acc) := by
    have hxs5 : BitPoly (fun v : Fin 5 → List Bool => v 2) := BitPoly.proj 2
    have hp5 : BitPoly (fun v : Fin 5 → List Bool => v 3) := BitPoly.proj 3
    have ha5 : BitPoly (fun v : Fin 5 → List Bool => v 4) := BitPoly.proj 4
    have hj5 : BitPoly (fun v : Fin 5 → List Bool => v 0) := BitPoly.proj 0
    have hacc5 : BitPoly (fun v : Fin 5 → List Bool => v 1) := BitPoly.proj 1
    have hw5 := parseWQ_u_bitPoly hxs5
    have hpp5 := parsePQ_u_bitPoly hxs5
    have hHbin := BitPoly.padFalse hw5 (BitPoly.unaryToBin (parseHQ_u_bitPoly hxs5))
    have hHsc := BitPoly.padFalse hw5 (BitPoly.append (BitPoly.replicateFalse hpp5) hHbin)
    have hwij := BitPoly.padFalse hw5 (nthEntryInMatrix_bitPoly (parseWeightStream_bitPoly hxs5) hp5 hj5)
    have hyj := evalYQBits_bitPoly hxs5 hj5
    have hU := BitPoly.subBits hw5 ha5 hyj
    have heVal := expNegFPBits_bitPoly hw5 hpp5 hU (parseMShiftQ_u_bitPoly hxs5) (parseNExpQ_u_bitPoly hxs5)
    have hterm := BitPoly.padFalse hw5 (BitPoly.mulBits hw5 hwij heVal)
    have hnext := BitPoly.padFalse hw5 (BitPoly.addBits hw5 hacc5 hterm)
    have hpos : BitPoly (fun v : Fin 5 → List Bool =>
        isPosBits (parseWQ_u (v 2)) (padFalse (parseWQ_u (v 2)) (nthEntryInMatrix (parseWeightStream (v 2)) (v 3) (v 0)))) :=
      (BitPoly.ltBits hw5 (BitPoly.const []) hwij).of_eq fun _ => rfl
    have hcond := BitPoly.boolAnd hpos (BitPoly.leBits hw5 hU hHsc)
    exact BitPoly.bitIf hcond hnext hacc5
  obtain ⟨C, D, hCD⟩ := fixedLoop_length_le_poly hw
  have hfl := BitPoly.fixedLoop C D hclock hinit hstep (fun c v =>
    hCD c v _ (fixedLoop_length_inv _ _ c (parseWQ_u (v 0)).length List.length_replicate
      (fun _ _ hacc => bitIf_length_eq _ _ _ _ (padFalse_length _ _) hacc)))
  exact hfl.of_eq fun _ => rfl

theorem evalSApproxQBits_bitPoly {m : ℕ} {xs p_u aFP : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) (ha : BitPoly aFP) :
    BitPoly (fun v => evalSApproxQBits (xs v) (p_u v) (aFP v)) :=
  (BitPoly.comp3 evalSApproxQBits_bitPoly3 hxs hp ha).of_eq fun _ => rfl

/-- Bit-level fixed-point action score `evalActionScoreFP G Y (k + q) b p` as a `parseWQ_u xs`-bit word. -/
def evalActionScoreQBits (xs p_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let p_prec := parsePQ_u xs
  let b_u := parseB_u xs
  let mLog_u := parseMLogQ_u xs
  let aFP := evalAFPQBits xs p_u
  let sApprox := evalSApproxQBits xs p_u aFP
  let lo := padFalse w (pow2Bits p_prec)
  let hi := padFalse w (pow2Bits (p_prec ++ b_u))
  let sClip := maxBits w lo (minBits w hi sApprox)
  let logVal := logFPBits w p_prec sClip b_u mLog_u
  padFalse w (addBits w aFP logVal)

theorem evalActionScoreQBits_length (xs p_u : List Bool) :
    (evalActionScoreQBits xs p_u).length = (parseWQ_u xs).length :=
  padFalse_length _ _

theorem evalActionScoreQBits_bitPoly {m : ℕ} {xs p_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) :
    BitPoly (fun v => evalActionScoreQBits (xs v) (p_u v)) := by
  unfold evalActionScoreQBits; dsimp only
  have hw := parseWQ_u_bitPoly hxs
  have hpp := parsePQ_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  have ha := evalAFPQBits_bitPoly hxs hp
  have hs := evalSApproxQBits_bitPoly hxs hp ha
  have hlo := BitPoly.padFalse hw (pow2Bits_bitPoly hpp)
  have hhi := BitPoly.padFalse hw (pow2Bits_bitPoly (BitPoly.append hpp hb))
  have hsClip := maxBits_bitPoly hw hlo (minBits_bitPoly hw hhi hs)
  have hlog := logFPBits_bitPoly hw hpp hsClip hb (parseMLogQ_u_bitPoly hxs)
  exact BitPoly.padFalse hw (BitPoly.addBits hw ha hlog)

/-- Compute `max_{p ∈ nextP a} evalActionScoreQBits xs p` as a `parseWQ_u xs`-bit word. -/
def evalMaxNextPQBits (xs a_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let listStream := nthNatListStream (parseNextPStream xs) a_u
  let len_u := decodeListLenUnary listStream
  fixedLoop (fun idx_u acc =>
    let p_bin := nthNatInList listStream idx_u
    let p_u := binToUnaryCapped xs p_bin
    let sc := evalActionScoreQBits xs p_u
    maxBits w acc sc) (replicateFalse w) len_u

theorem evalMaxNextPQBits_length (xs a_u : List Bool) :
    (evalMaxNextPQBits xs a_u).length = (parseWQ_u xs).length := by
  unfold evalMaxNextPQBits; dsimp only
  exact fixedLoop_length_inv _ _ _ (parseWQ_u xs).length (by simp [replicateFalse])
    (fun _ _ _ => maxBits_length _ _ _)

theorem evalMaxNextPQBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => evalMaxNextPQBits (u 0) (u 1)) := by
  have hxs : BitPoly (fun u : Fin 2 → List Bool => u 0) := BitPoly.proj 0
  have ha : BitPoly (fun u : Fin 2 → List Bool => u 1) := BitPoly.proj 1
  have hw := parseWQ_u_bitPoly hxs
  have hls := nthNatListStream_bitPoly (parseNextPStream_bitPoly hxs) ha
  have hclock := decodeListLenUnary_bitPoly hls
  have hinit := BitPoly.replicateFalse hw
  have hstep : BitPoly (fun v : Fin 4 → List Bool =>
      let xs := v 2; let a_u := v 3; let idx_u := v 0; let acc := v 1
      let w := parseWQ_u xs
      let listStream := nthNatListStream (parseNextPStream xs) a_u
      let p_u := binToUnaryCapped xs (nthNatInList listStream idx_u)
      maxBits w acc (evalActionScoreQBits xs p_u)) := by
    have hxs4 : BitPoly (fun v : Fin 4 → List Bool => v 2) := BitPoly.proj 2
    have ha4 : BitPoly (fun v : Fin 4 → List Bool => v 3) := BitPoly.proj 3
    have hidx4 : BitPoly (fun v : Fin 4 → List Bool => v 0) := BitPoly.proj 0
    have hacc4 : BitPoly (fun v : Fin 4 → List Bool => v 1) := BitPoly.proj 1
    have hw4 := parseWQ_u_bitPoly hxs4
    have hls4 := nthNatListStream_bitPoly (parseNextPStream_bitPoly hxs4) ha4
    have hp4 := binToUnaryCapped_bitPoly hxs4 (nthNatInList_bitPoly hls4 hidx4)
    exact maxBits_bitPoly hw4 hacc4 (evalActionScoreQBits_bitPoly hxs4 hp4)
  obtain ⟨C, D, hCD⟩ := fixedLoop_length_le_poly hw
  have hfl := BitPoly.fixedLoop C D hclock hinit hstep (fun c v =>
    hCD c v _ (fixedLoop_length_inv _ _ c (parseWQ_u (v 0)).length List.length_replicate
      (fun _ _ _ => maxBits_length _ _ _)))
  exact hfl.of_eq fun _ => rfl

theorem evalMaxNextPQBits_bitPoly {m : ℕ} {xs a_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (ha : BitPoly a_u) :
    BitPoly (fun v => evalMaxNextPQBits (xs v) (a_u v)) :=
  (BitPoly.comp2 evalMaxNextPQBits_bitPoly2 hxs ha).of_eq fun _ => rfl

/-- Compute `min_{a ∈ nextT i} max_{p ∈ nextP a} evalActionScoreQBits xs p` as a `parseWQ_u xs`-bit word. -/
def evalMinNextTQBits (xs i_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let listStream := nthNatListStream (parseNextTStream xs) i_u
  let len_u := decodeListLenUnary listStream
  fixedLoop (fun idx_u acc =>
    let a_bin := nthNatInList listStream idx_u
    let a_u := binToUnaryCapped xs a_bin
    let mv := evalMaxNextPQBits xs a_u
    minBits w acc mv) (List.replicate w.length true) len_u

theorem evalMinNextTQBits_length (xs i_u : List Bool) :
    (evalMinNextTQBits xs i_u).length = (parseWQ_u xs).length := by
  unfold evalMinNextTQBits; dsimp only
  exact fixedLoop_length_inv _ _ _ (parseWQ_u xs).length List.length_replicate
    (fun _ _ _ => minBits_length _ _ _)

theorem evalMinNextTQBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => evalMinNextTQBits (u 0) (u 1)) := by
  have hxs : BitPoly (fun u : Fin 2 → List Bool => u 0) := BitPoly.proj 0
  have hi : BitPoly (fun u : Fin 2 → List Bool => u 1) := BitPoly.proj 1
  have hw := parseWQ_u_bitPoly hxs
  have hls := nthNatListStream_bitPoly (parseNextTStream_bitPoly hxs) hi
  have hclock := decodeListLenUnary_bitPoly hls
  have hinit := BitPoly.replicateTrue hw
  have hstep : BitPoly (fun v : Fin 4 → List Bool =>
      let xs := v 2; let i_u := v 3; let idx_u := v 0; let acc := v 1
      let w := parseWQ_u xs
      let listStream := nthNatListStream (parseNextTStream xs) i_u
      let a_u := binToUnaryCapped xs (nthNatInList listStream idx_u)
      minBits w acc (evalMaxNextPQBits xs a_u)) := by
    have hxs4 : BitPoly (fun v : Fin 4 → List Bool => v 2) := BitPoly.proj 2
    have hi4 : BitPoly (fun v : Fin 4 → List Bool => v 3) := BitPoly.proj 3
    have hidx4 : BitPoly (fun v : Fin 4 → List Bool => v 0) := BitPoly.proj 0
    have hacc4 : BitPoly (fun v : Fin 4 → List Bool => v 1) := BitPoly.proj 1
    have hw4 := parseWQ_u_bitPoly hxs4
    have hls4 := nthNatListStream_bitPoly (parseNextTStream_bitPoly hxs4) hi4
    have ha4 := binToUnaryCapped_bitPoly hxs4 (nthNatInList_bitPoly hls4 hidx4)
    exact minBits_bitPoly hw4 hacc4 (evalMaxNextPQBits_bitPoly hxs4 ha4)
  obtain ⟨C, D, hCD⟩ := fixedLoop_length_le_poly hw
  have hfl := BitPoly.fixedLoop C D hclock hinit hstep (fun c v =>
    hCD c v _ (fixedLoop_length_inv _ _ c (parseWQ_u (v 0)).length List.length_replicate
      (fun _ _ _ => minBits_length _ _ _)))
  exact hfl.of_eq fun _ => rfl

theorem evalMinNextTQBits_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => evalMinNextTQBits (xs v) (i_u v)) :=
  (BitPoly.comp2 evalMinNextTQBits_bitPoly2 hxs hi).of_eq fun _ => rfl

/-- Prefix-free encoding of the dyadic numerator `evalDiscountedFPQ G z q i` for state `i_u`. -/
def evalDyadicRescaledBits (xs i_u : List Bool) : List Bool :=
  let w := parseWQ_u xs
  let b_bin := padFalse w (unaryToBinLoop (parseB_u xs))
  let minVal := evalMinNextTQBits xs i_u
  let shifted := padFalse w (dropUnary (parseShiftQ_u xs) minVal)
  let d_bits := divBits w shifted b_bin
  encodeNatFromBin (stripTrailingFalse d_bits)

theorem evalDyadicRescaledBits_bitPoly2 :
    BitPoly (fun u : Fin 2 → List Bool => evalDyadicRescaledBits (u 1) (u 0)) := by
  unfold evalDyadicRescaledBits; dsimp only
  have hxs : BitPoly (fun u : Fin 2 → List Bool => u 1) := BitPoly.proj 1
  have hi : BitPoly (fun u : Fin 2 → List Bool => u 0) := BitPoly.proj 0
  have hw := parseWQ_u_bitPoly hxs
  have hb := BitPoly.padFalse hw (BitPoly.unaryToBin (parseB_u_bitPoly hxs))
  have hmin := evalMinNextTQBits_bitPoly hxs hi
  have hsh := BitPoly.padFalse hw (dropUnary_bitPoly (parseShiftQ_u_bitPoly hxs) hmin)
  have hd := BitPoly.divBits hw hsh hb
  exact BitPoly.encodeNatFromBin (BitPoly.stripTrailingFalse hd)

/-- Complete bit-level discounted-operator oracle evaluator: given `encodeOracleQueryInput inp`,
outputs `encodeList encodeNat ((List.finRange inp.n).map (evalDiscountedFPQ inp.game inp.queryVec inp.prec))`. -/
def discountedOracleEvalBits (xs : List Bool) : List Bool :=
  let n_u := parseN_u xs
  encodeNatFromBin (unaryToBinLoop n_u) ++
    buildRow (fun i_u => evalDyadicRescaledBits xs i_u) n_u

theorem discountedOracleEvalBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => discountedOracleEvalBits (v 0)) := by
  unfold discountedOracleEvalBits; dsimp only
  have hxs1 := BitPoly.proj (m := 1) 0
  obtain ⟨Ct, Dt, hCt⟩ := BitPoly.length_poly evalDyadicRescaledBits_bitPoly2
  have hrow_raw := BitPoly.buildRow Ct Dt
    (clock := fun v : Fin 1 → List Bool => parseN_u (v 0))
    (cell := fun u : Fin 2 → List Bool => evalDyadicRescaledBits (u 1) (u 0))
    (parseN_u_bitPoly hxs1) evalDyadicRescaledBits_bitPoly2 (fun u v => by
      have h := hCt (Fin.cons u v)
      have ht : tupleLen (Fin.cons u v) = tupleLen v + u.length := by
        unfold tupleLen; simp [Fin.sum_univ_succ]; omega
      rw [ht] at h; exact h)
  have hrow : BitPoly (fun v : Fin 1 → List Bool =>
      buildRow (fun i_u => evalDyadicRescaledBits (v 0) i_u) (parseN_u (v 0))) :=
    hrow_raw.of_eq fun _ => rfl
  exact BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin (parseN_u_bitPoly hxs1))) hrow

/-! ## 4. Bit-for-Bit Correctness & Unconditional `Turing.FinTM2` Fearnley Reduction -/

private lemma nat_le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private lemma natToBin_length_eq (m : ℕ) (hm : 1 ≤ m) :
    (natToBin m).length = Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => omega
    | succ k =>
      by_cases hk : 2 ≤ k + 1
      · have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by norm_num)
        have hge : 1 ≤ (k + 1) / 2 := by omega
        have hstep : natToBin (k + 1) = ((k + 1) % 2 == 1) :: natToBin ((k + 1) / 2) := by
          conv_lhs => rw [natToBin]
        rw [hstep, List.length_cons, ih ((k + 1) / 2) hlt hge]
        have hge1 : 1 ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hdiv := Nat.log_div_base 2 (k + 1)
        omega
      · have h1 : k + 1 = 1 := by omega
        rw [h1]; simp [natToBin]

private def tm2OutputsInTimeSpace_mono {tm : Turing.FinTM2}
    {l : List (tm.Γ tm.k₀)} {o : Option (List (tm.Γ tm.k₁))} {T₁ T₂ S₁ S₂ : ℕ}
    (h : TM2OutputsInTimeSpace tm l o T₁ S₁) (hT : T₁ ≤ T₂) (hS : S₁ ≤ S₂) :
    TM2OutputsInTimeSpace tm l o T₂ S₂ :=
  ⟨⟨h.toTime.toTM2Outputs, le_trans h.toTime.steps_le_m hT⟩,
   fun s hs c hc => le_trans (h.space_le s hs c hc) hS⟩

theorem parseOracleQuery_streams (inp : OracleQueryInput) :
    let xs := encodeOracleQueryInput inp
    let nextTLists := (List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val
    let nextPLists := (List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val
    let weightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
    let queryList := (List.finRange inp.n).map inp.queryVec
    let qSuffix := List.replicate inp.prec true
    (parseN_u xs).length = inp.n ∧
    (parseM_u xs).length = inp.m ∧
    (parseR_u xs).length = inp.r ∧
    parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextTLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextPLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat queryList ++ qSuffix ∧
    parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextPLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat queryList ++ qSuffix ∧
    parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat queryList ++ qSuffix ∧
    parseOracleStream xs = EntropyGames.encodeList EntropyGames.encodeRat queryList ++ qSuffix := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  set qSuffix := List.replicate inp.prec true
  have hdom := explicitIntGameSize_dominates inp.game
  have hxs_ge : explicitIntGameSize inp.game ≤ xs.length := by
    simp only [xs, encodeOracleQueryInput, explicitIntGameSize, List.length_append]
    omega
  have hxs_eq : xs = EntropyGames.encodeNat inp.n ++ (EntropyGames.encodeNat inp.m ++
      (EntropyGames.encodeNat inp.r ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
        (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix)))))) := by
    simp only [xs, qSuffix, encodeOracleQueryInput, encodeIntGame, List.append_assoc]
  have hr1 : parseR1 xs = EntropyGames.encodeNat inp.m ++
      (EntropyGames.encodeNat inp.r ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
        (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix))))) := by
    unfold parseR1; rw [hxs_eq, decodePrefixNatRest_encodeNat_append]
  have hr2 : parseR2 xs = EntropyGames.encodeNat inp.r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix)))) := by
    unfold parseR2; rw [hr1, decodePrefixNatRest_encodeNat_append]
  have hT : parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix))) := by
    unfold parseNextTStream; rw [hr2, decodePrefixNatRest_encodeNat_append]
  have hP : parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix)) := by
    unfold parseNextPStream; rw [hT, skipNatListList_encodeList]
  have hW : parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix) := by
    unfold parseWeightStream; rw [hP, skipNatListList_encodeList]
  have hO : parseOracleStream xs =
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix := by
    unfold parseOracleStream; rw [hW]
    exact skipNatListList_encodeList
      ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++ qSuffix)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hO⟩
  · unfold parseN_u
    have hval : decodePrefixNatVal xs = natToBin inp.n := by
      rw [hxs_eq, decodePrefixNatVal_encodeNat_append]
    rw [hval, binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · unfold parseM_u
    rw [hr1, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · unfold parseR_u
    rw [hr2, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · simpa only [List.append_assoc] using hT
  · simpa only [List.append_assoc] using hP
  · simpa only [List.append_assoc] using hW

theorem parseOracleQuery_params (inp : OracleQueryInput) :
    let xs := encodeOracleQueryInput inp
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let q := inp.prec
    let k_eff := k + q
    (parseL_u xs).length = explicitIntGameSize inp.game ∧
    (parseB_u xs).length = b ∧
    (parseK_u xs).length = k ∧
    (parseQ_u xs).length = q ∧
    (parseKP_u xs).length = k_eff ∧
    (parseHQ_u xs).length = fpH k_eff b ∧
    (parseMShiftQ_u xs).length = fpShift k_eff b ∧
    (parseNExpQ_u xs).length = fpExpPairs k_eff b ∧
    (parseMLogQ_u xs).length = fpLogTerms k_eff b ∧
    (parsePQ_u xs).length = fpPrec k_eff b ∧
    (parseShiftQ_u xs).length = k + fpPrec k_eff b - (q + 1) := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  obtain ⟨hn, _, _, _, _, _, hO⟩ := parseOracleQuery_streams inp
  have hL : (parseL_u xs).length = explicitIntGameSize inp.game := by
    unfold parseL_u
    rw [dropUnary_eq, List.length_drop, hO]
    simp only [xs, encodeOracleQueryInput, explicitIntGameSize, List.length_append]
    omega
  have hb : (parseB_u xs).length = canonicalBitWidth inp.game := by
    unfold parseB_u canonicalBitWidth
    simp only [List.length_append, List.length_cons, List.length_nil, hL]; omega
  have hn' : (parseN_u xs).length = inp.n := hn
  have hk : (parseK_u xs).length = canonicalDyadicK inp.game := by
    unfold parseK_u canonicalDyadicK polyDyadicK
    simp only [List.length_append, List.length_cons, List.length_replicate, unaryMul_length, hn', hb]
    ring
  have hq : (parseQ_u xs).length = inp.prec := by
    unfold parseQ_u
    rw [hO]
    unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]
    have hlen : ((List.finRange inp.n).map inp.queryVec).length = inp.n := by simp
    rw [skipRats_flatMap_encodeRat ((List.finRange inp.n).map inp.queryVec)
      (List.replicate inp.prec true) (parseN_u xs) (by omega)]
    have hdrop : ((List.finRange inp.n).map inp.queryVec).drop (parseN_u xs).length = [] := by
      rw [List.drop_eq_nil_iff]; omega
    rw [hdrop, List.flatMap_nil, List.nil_append, List.length_replicate]
  have hkp : (parseKP_u xs).length = canonicalDyadicK inp.game + inp.prec := by
    unfold parseKP_u; rw [List.length_append, hk, hq]
  have hH : (parseHQ_u xs).length = fpH (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) := by
    unfold parseHQ_u fpH
    simp only [List.length_append, List.length_replicate, hkp, hb]
  have hM : (parseMShiftQ_u xs).length = fpShift (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) := by
    unfold parseMShiftQ_u fpShift
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, List.length_append, hH]
    rw [show fpH (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) +
            fpH (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) =
            2 * fpH (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) by omega]
    exact natToBin_length_eq _ (by unfold fpH; omega)
  have hNE : (parseNExpQ_u xs).length = fpExpPairs (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) := by
    unfold parseNExpQ_u fpExpPairs
    simp only [List.length_append, List.length_replicate, hkp, hb]
  have hML : (parseMLogQ_u xs).length = fpLogTerms (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) := by
    unfold parseMLogQ_u fpLogTerms
    simp only [List.length_append, List.length_replicate, hkp, hb]
  have hP : (parsePQ_u xs).length = fpPrec (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) := by
    unfold parsePQ_u fpPrec
    simp only [List.length_append, List.length_replicate, hkp, hb]
    omega
  have hSh : (parseShiftQ_u xs).length =
      canonicalDyadicK inp.game + fpPrec (canonicalDyadicK inp.game + inp.prec) (canonicalBitWidth inp.game) - (inp.prec + 1) := by
    unfold parseShiftQ_u fpPrec
    simp only [List.length_append, List.length_replicate, hk, hq, hb]
    omega
  exact ⟨hL, hb, hk, hq, hkp, hH, hM, hNE, hML, hP, hSh⟩

private lemma parseWQ_u_len_eq (inp : OracleQueryInput) :
    let xs := encodeOracleQueryInput inp
    let b := canonicalBitWidth inp.game
    let k_eff := canonicalDyadicK inp.game + inp.prec
    let P := fpPrec k_eff b
    (parseWQ_u xs).length = xs.length + 2 * P + 2 * k_eff + 2 * b + 64 := by
  dsimp only
  obtain ⟨_, hb, _, _, hkp, _, _, _, _, hP, _⟩ := parseOracleQuery_params inp
  unfold parseWQ_u
  simp only [List.length_append, List.length_replicate, hb, hkp, hP]
  omega

private lemma nat_div_eq_of_cross_mul {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    a / b = c / d := by
  have h1 : (a * d) / (b * d) = a / b := Nat.mul_div_mul_right a b hd
  have h2 : (c * b) / (d * b) = c / d := Nat.mul_div_mul_right c d hb
  rw [← h1, ← h2, h, mul_comm b d]

private lemma quantizeY_mul_nat (k P b : ℕ) (z : ℚ) (hz : 0 ≤ z) :
    quantizeY k P ((b : ℚ) * z) = ((2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P) / z.den := by
  unfold quantizeY
  have hbz : 0 ≤ (b : ℚ) * z := mul_nonneg (Nat.cast_nonneg b) hz
  have hnum_z : (z.num.natAbs : ℤ) = z.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hz)
  have hnum_bz : (((b : ℚ) * z).num.toNat : ℤ) = ((b : ℚ) * z).num :=
    Int.toNat_of_nonneg (Rat.num_nonneg.mpr hbz)
  have hq : ((((b : ℚ) * z).num.toNat : ℕ) : ℚ) / (((b : ℚ) * z).den : ℚ) =
      ((b * z.num.natAbs : ℕ) : ℚ) / (z.den : ℚ) := by
    have h1 : ((((b : ℚ) * z).num.toNat : ℕ) : ℚ) / (((b : ℚ) * z).den : ℚ) = (b : ℚ) * z := by
      have : ((((b : ℚ) * z).num.toNat : ℕ) : ℚ) = (((b : ℚ) * z).num : ℚ) := by
        rw [← Int.cast_natCast, hnum_bz]
      rw [this, Rat.num_div_den]
    have h2 : ((b * z.num.natAbs : ℕ) : ℚ) / (z.den : ℚ) = (b : ℚ) * z := by
      push_cast
      have : (z.num.natAbs : ℚ) = (z.num : ℚ) := by
        rw [← Int.cast_natCast, hnum_z]
      rw [this, mul_div_assoc, Rat.num_div_den]
    rw [h1, h2]
  have hcross : (((b : ℚ) * z).num.toNat) * z.den = (b * z.num.natAbs) * ((b : ℚ) * z).den := by
    have hd1 : (((b : ℚ) * z).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ((b : ℚ) * z).pos)
    have hd2 : (z.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt z.pos)
    have hmul : ((((b : ℚ) * z).num.toNat : ℕ) : ℚ) * (z.den : ℚ) =
        ((b * z.num.natAbs : ℕ) : ℚ) * (((b : ℚ) * z).den : ℚ) := (div_eq_div_iff hd1 hd2).mp hq
    exact_mod_cast hmul
  apply nat_div_eq_of_cross_mul ((b : ℚ) * z).pos z.pos
  calc (2 ^ k - 1) * ((b : ℚ) * z).num.toNat * 2 ^ P * z.den
      = (2 ^ k - 1) * (((b : ℚ) * z).num.toNat * z.den) * 2 ^ P := by ring
    _ = (2 ^ k - 1) * ((b * z.num.natAbs) * ((b : ℚ) * z).den) * 2 ^ P := by rw [hcross]
    _ = (2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P * ((b : ℚ) * z).den := by ring

private lemma quantizeY_unit_lt (k P b : ℕ) (z : ℚ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    quantizeY k P ((b : ℚ) * z) < 2 ^ (P + k + b + 4) := by
  rw [quantizeY_mul_nat k P b z hz0]
  have hnum_le_den : z.num.natAbs ≤ z.den := by
    have hnum_nonneg : 0 ≤ z.num := Rat.num_nonneg.mpr hz0
    have h1 : (z.num : ℚ) ≤ (z.den : ℚ) := by
      have hd : (0 : ℚ) < (z.den : ℚ) := Nat.cast_pos.mpr z.pos
      rw [← Rat.num_div_den z] at hz1
      exact (div_le_one hd).mp hz1
    have h2 : z.num ≤ (z.den : ℤ) := by exact_mod_cast h1
    omega
  have hnum_bound : (2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P ≤
      z.den * (2 ^ k * b * 2 ^ P) := by
    calc (2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P
        ≤ 2 ^ k * (b * z.den) * 2 ^ P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul_left _ hnum_le_den))
      _ = z.den * (2 ^ k * b * 2 ^ P) := by ring
  have hdiv_le : ((2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P) / z.den ≤ 2 ^ k * b * 2 ^ P :=
    Nat.div_le_of_le_mul hnum_bound
  have hb_lt : b < 2 ^ (b + 4) := lt_of_le_of_lt (nat_le_two_pow_self b)
    (Nat.pow_lt_pow_right (by norm_num) (by omega))
  calc ((2 ^ k - 1) * (b * z.num.natAbs) * 2 ^ P) / z.den
      ≤ 2 ^ k * b * 2 ^ P := hdiv_le
    _ = b * (2 ^ k * 2 ^ P) := by ring
    _ < 2 ^ (b + 4) * (2 ^ k * 2 ^ P) :=
        Nat.mul_lt_mul_of_pos_right hb_lt (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    _ = 2 ^ (P + k + b + 4) := by
        rw [← pow_add (2 : ℕ) k P, ← pow_add (2 : ℕ) (b + 4) (k + P)]
        congr 1; omega

private lemma quantizeY_rescaled_le_bound (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) (j : Fin inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let P := fpPrec (k + inp.prec) b
    quantizeY k P ((b : ℚ) * inp.queryVec j) < 2 ^ (P + k + b + 4) :=
  quantizeY_unit_lt _ _ _ (inp.queryVec j) (hz j).1 (hz j).2

theorem evalYQBits_val (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1)
    (j_u : List Bool) (hj : j_u.length < inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let P := fpPrec (k + inp.prec) b
    binVal (evalYQBits (encodeOracleQueryInput inp) j_u) =
      quantizeY k P ((b : ℚ) * inp.queryVec ⟨j_u.length, hj⟩) := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set k_eff := k + inp.prec
  set P := fpPrec k_eff b
  obtain ⟨_, _, _, _, _, _, hO⟩ := parseOracleQuery_streams inp
  obtain ⟨_, hb, hk, _, _, _, _, _, _, hP, _⟩ := parseOracleQuery_params inp
  have hW_len : (parseWQ_u xs).length = xs.length + 2 * P + 2 * k_eff + 2 * b + 64 :=
    parseWQ_u_len_eq inp
  unfold evalYQBits; dsimp only
  have hlen_o : j_u.length < ((List.finRange inp.n).map inp.queryVec).length := by simp [hj]
  have hget_o : ((List.finRange inp.n).map inp.queryVec)[j_u.length]'hlen_o = inp.queryVec ⟨j_u.length, hj⟩ := by
    simp [List.getElem_finRange]
  have hnum : nthRatNumInList (parseOracleStream xs) j_u = natToBin (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs := by
    rw [hO]
    have h := nthRatNumInList_encodeList ((List.finRange inp.n).map inp.queryVec) (List.replicate inp.prec true) j_u hlen_o
    rw [hget_o] at h; exact h
  have hden : nthRatDenInList (parseOracleStream xs) j_u = natToBin (inp.queryVec ⟨j_u.length, hj⟩).den := by
    rw [hO]
    have h := nthRatDenInList_encodeList ((List.finRange inp.n).map inp.queryVec) (List.replicate inp.prec true) j_u hlen_o
    rw [hget_o] at h; exact h
  have hnum_len_xs : (nthRatNumInList (parseOracleStream xs) j_u).length ≤ xs.length := by
    have h1 : (nthRatNumInList (parseOracleStream xs) j_u).length ≤ (parseOracleStream xs).length := by
      unfold nthRatNumInList
      exact le_trans (decodePrefixNatVal_length_le _)
        (le_trans (by rw [List.length_tail]; exact Nat.sub_le _ _)
          (le_trans (skipRats_length_le _ _) (decodePrefixNatRest_length_le _)))
    have h2 : (parseOracleStream xs).length ≤ xs.length := by
      rw [hO]; simp only [xs, encodeOracleQueryInput, List.length_append]; omega
    omega
  have hden_len : (nthRatDenInList (parseOracleStream xs) j_u).length ≤
      (parseWQ_u xs ++ parseWQ_u xs ++ parseWQ_u xs).length := by
    have h1 : (nthRatDenInList (parseOracleStream xs) j_u).length ≤ (parseOracleStream xs).length := by
      unfold nthRatDenInList
      exact le_trans (decodePrefixNatVal_length_le _)
        (le_trans (decodePrefixNatRest_length_le _)
          (le_trans (by rw [List.length_tail]; exact Nat.sub_le _ _)
            (le_trans (skipRats_length_le _ _) (decodePrefixNatRest_length_le _))))
    have h2 : (parseOracleStream xs).length ≤ xs.length := by
      rw [hO]; simp only [xs, encodeOracleQueryInput, List.length_append]; omega
    simp only [List.length_append]; omega
  have hb_bin_val : binVal (padFalse (parseWQ_u xs) (unaryToBinLoop (parseB_u xs))) = b := by
    have hb_lt : b < 2 ^ (parseWQ_u xs).length :=
      lt_of_le_of_lt (nat_le_two_pow_self b) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [padFalse_val_of_lt (by rw [unaryToBinLoop_val, hb]; exact hb_lt), unaryToBinLoop_val, hb]
  have hnum_lt_xs : (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs < 2 ^ xs.length := by
    have h1 := binVal_lt_two_pow (nthRatNumInList (parseOracleStream xs) j_u)
    have h2 : (nthRatNumInList (parseOracleStream xs) j_u).length ≤ xs.length := hnum_len_xs
    have h3 : binVal (nthRatNumInList (parseOracleStream xs) j_u) < 2 ^ xs.length :=
      lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2)
    rw [hnum, binVal_natToBin] at h3
    exact h3
  have hnum_pad_val : binVal (padFalse (parseWQ_u xs) (nthRatNumInList (parseOracleStream xs) j_u)) =
      (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs := by
    have hlt : (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs < 2 ^ (parseWQ_u xs).length :=
      lt_of_lt_of_le hnum_lt_xs (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [padFalse_val_of_lt (by rw [hnum, binVal_natToBin]; exact hlt), hnum, binVal_natToBin]
  have hprod_val : binVal (mulBits (parseWQ_u xs)
      (padFalse (parseWQ_u xs) (unaryToBinLoop (parseB_u xs)))
      (padFalse (parseWQ_u xs) (nthRatNumInList (parseOracleStream xs) j_u))) =
      b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs := by
    rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)),
      hb_bin_val, hnum_pad_val]
  have hprod_lt : b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs < 2 ^ (parseWQ_u xs).length := by
    have hb_le : b ≤ 2 ^ b := nat_le_two_pow_self b
    calc b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs
        ≤ 2 ^ b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs := Nat.mul_le_mul_right _ hb_le
      _ < 2 ^ b * 2 ^ xs.length := Nat.mul_lt_mul_of_pos_left hnum_lt_xs (Nat.two_pow_pos b)
      _ = 2 ^ (b + xs.length) := by rw [← pow_add]
      _ ≤ 2 ^ (parseWQ_u xs).length := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprod_pad_val : binVal (padFalse (parseWQ_u xs) (mulBits (parseWQ_u xs)
      (padFalse (parseWQ_u xs) (unaryToBinLoop (parseB_u xs)))
      (padFalse (parseWQ_u xs) (nthRatNumInList (parseOracleStream xs) j_u)))) =
      b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs := by
    rw [padFalse_val_of_lt (by rw [hprod_val]; exact hprod_lt), hprod_val]
  have hw_k : (parseK_u xs).length + 1 ≤ (parseWQ_u xs).length := by
    change (parseK_u (encodeOracleQueryInput inp)).length + 1 ≤ _; rw [hk]; change k + 1 ≤ _; omega
  have hw_p : (parsePQ_u xs).length ≤ (parseWQ_u xs).length := by
    change (parsePQ_u (encodeOracleQueryInput inp)).length ≤ _; rw [hP]; change P ≤ _; omega
  have hout : ((2 ^ k - 1) * (b * (inp.queryVec ⟨j_u.length, hj⟩).num.natAbs) * 2 ^ P) /
      (inp.queryVec ⟨j_u.length, hj⟩).den < 2 ^ (parseWQ_u xs).length := by
    rw [← quantizeY_mul_nat k P b (inp.queryVec ⟨j_u.length, hj⟩) (hz ⟨j_u.length, hj⟩).1]
    have hPkb : P + k + b + 4 ≤ (parseWQ_u xs).length := by
      have hk_le : k ≤ k_eff := Nat.le_add_right k inp.prec
      omega
    exact lt_of_lt_of_le (quantizeY_rescaled_le_bound inp hz ⟨j_u.length, hj⟩)
      (Nat.pow_le_pow_right (by norm_num) hPkb)
  rw [quantizeYBits_val (parseWQ_u xs) (parseK_u xs) (parsePQ_u xs) _ _
    (le_of_eq (padFalse_length _ _)) hden_len
    (by rw [hden, binVal_natToBin]; exact (inp.queryVec ⟨j_u.length, hj⟩).pos)
    hw_k hw_p
    (by rw [hprod_pad_val, hden, binVal_natToBin, hk, hP]; exact hout)]
  rw [hprod_pad_val, hden, binVal_natToBin, hk, hP,
    quantizeY_mul_nat k P b (inp.queryVec ⟨j_u.length, hj⟩) (hz ⟨j_u.length, hj⟩).1]

private lemma weight_entry_bits_oracle (inp : OracleQueryInput)
    (p_u j_u : List Bool) (hp : p_u.length < inp.r) (hj : j_u.length < inp.n) :
    nthEntryInMatrix (parseWeightStream (encodeOracleQueryInput inp)) p_u j_u =
      natToBin (inp.game.weight ⟨p_u.length, hp⟩ ⟨j_u.length, hj⟩) := by
  obtain ⟨_, _, _, _, _, hW, _⟩ := parseOracleQuery_streams inp
  rw [hW, List.append_assoc]
  have hp' : p_u.length < ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j).length := by
    simp [hp]
  have hj' : j_u.length < (((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)[p_u.length]'hp').length := by
    simp [hj]
  rw [nthEntryInMatrix_encodeList _ _ p_u j_u hp' hj']
  simp [List.getElem_finRange]

private lemma expNegFP_le_two_pow (U m N P : ℕ) :
    expNegFP U m N P ≤ 2 ^ P := by
  have hsq : ∀ (x P m : ℕ), x ≤ 2 ^ P → sqLoopFP x P m ≤ 2 ^ P := by
    intro x P m
    induction m with
    | zero => intro hx; exact hx
    | succ k ih =>
      intro hx
      simp only [sqLoopFP]
      have h := ih hx
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul h h)
  unfold expNegFP
  exact hsq _ P m (Nat.min_le_left _ _)

private lemma logSmallFP_le_bound (T M P : ℕ) (_hT1 : 2 ^ P ≤ T) :
    logSmallFP T M P ≤ 2 * M * 2 ^ P := by
  unfold logSmallFP
  dsimp only
  set v := ((T - 2 ^ P) * 2 ^ P) / (T + 2 ^ P)
  set v2 := (v * v) / 2 ^ P
  have hv_le : v ≤ 2 ^ P := by
    apply Nat.div_le_of_le_mul
    have h1 : T - 2 ^ P ≤ T + 2 ^ P := le_trans (Nat.sub_le T (2 ^ P)) (Nat.le_add_right T (2 ^ P))
    exact Nat.mul_le_mul_right _ h1
  have hv2_le : v2 ≤ 2 ^ P :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul hv_le hv_le)
  have hloop : ∀ j, (logSmallFPLoop v v2 P j).1 ≤ 2 * j * 2 ^ P ∧ (logSmallFPLoop v v2 P j).2 ≤ 2 ^ P := by
    intro j
    induction j with
    | zero => exact ⟨Nat.zero_le _, hv_le⟩
    | succ j ih =>
      obtain ⟨hacc, hpow⟩ := ih
      simp only [logSmallFPLoop]
      refine ⟨?_, Nat.div_le_of_le_mul (Nat.mul_le_mul hpow hv2_le)⟩
      have hterm : 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1) ≤ 2 * 2 ^ P :=
        le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left 2 hpow)
      calc (logSmallFPLoop v v2 P j).1 + 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1)
          ≤ 2 * j * 2 ^ P + 2 * 2 ^ P := Nat.add_le_add hacc hterm
        _ = 2 * (j + 1) * 2 ^ P := by ring
  exact (hloop M).1

private lemma logReduceLoop_bounds (S P b : ℕ) (hS1 : 2 ^ P ≤ S) (_hSb : S ≤ 2 ^ (P + b)) :
    2 ^ P ≤ (logReduceLoop S P b).1 ∧ (logReduceLoop S P b).2 ≤ b := by
  have hinv : ∀ s, s ≤ b → 2 ^ P ≤ (logReduceLoop S P s).1 ∧ (logReduceLoop S P s).2 ≤ s := by
    intro s
    induction s with
    | zero => intro _; exact ⟨hS1, le_refl 0⟩
    | succ s ih =>
      intro hs
      obtain ⟨hT1, he⟩ := ih (by omega)
      simp only [logReduceLoop]
      split_ifs with hge
      · refine ⟨?_, by omega⟩
        have h2 : 2 ^ (P + 1) = 2 * 2 ^ P := by rw [pow_succ]; ring
        omega
      · exact ⟨hT1, by omega⟩
  exact hinv b (le_refl b)

private lemma logFP_le_bound (S b M P : ℕ) (hS1 : 2 ^ P ≤ S) (hSb : S ≤ 2 ^ (P + b)) :
    logFP S b M P ≤ 2 * (b + 1) * M * 2 ^ P := by
  unfold logFP
  obtain ⟨hT1, he_le⟩ := logReduceLoop_bounds S P b hS1 hSb
  have hlog2 := logSmallFP_le_bound (2 ^ (P + 1)) M P
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlogT := logSmallFP_le_bound (logReduceLoop S P b).1 M P hT1
  calc (logReduceLoop S P b).2 * logSmallFP (2 ^ (P + 1)) M P +
        logSmallFP (logReduceLoop S P b).1 M P
      ≤ b * (2 * M * 2 ^ P) + 2 * M * 2 ^ P :=
        Nat.add_le_add (Nat.mul_le_mul he_le hlog2) hlogT
    _ = 2 * (b + 1) * M * 2 ^ P := by ring

theorem evalActionScoreQBits_val (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1)
    (p_u : List Bool) (hp : p_u.length < inp.r) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let k_eff := k + inp.prec
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
    binVal (evalActionScoreQBits (encodeOracleQueryInput inp) p_u) =
      evalActionScoreFP inp.game Y k_eff b ⟨p_u.length, hp⟩ := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set k_eff := k + inp.prec
  set P := fpPrec k_eff b
  set H := fpH k_eff b
  set mShift := fpShift k_eff b
  set Nexp := fpExpPairs k_eff b
  set Mlog := fpLogTerms k_eff b
  set p : Fin inp.r := ⟨p_u.length, hp⟩
  set Y : Fin inp.n → ℕ := fun j => quantizeY k P ((b : ℚ) * inp.queryVec j)
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseOracleQuery_streams inp
  obtain ⟨_, hb, hk, _, hkp, hH, hM, hNE, hML, hP, _⟩ := parseOracleQuery_params inp
  have hW_len : (parseWQ_u xs).length = xs.length + 2 * P + 2 * k_eff + 2 * b + 64 :=
    parseWQ_u_len_eq inp
  have hrow_sum : ∑ j : Fin inp.n, inp.game.weight p j ≤ 2 ^ b :=
    rowSum_le_two_pow_explicitSize inp.game p
  have hwij_pad_val : ∀ (j_u : List Bool) (hj : j_u.length < inp.n),
      binVal (padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u j_u)) =
        inp.game.weight p ⟨j_u.length, hj⟩ := by
    intro j_u hj
    have hwij := weight_entry_bits_oracle inp p_u j_u hp hj
    have hw_le : inp.game.weight p ⟨j_u.length, hj⟩ ≤ 2 ^ b :=
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)) hrow_sum
    have hw_lt : inp.game.weight p ⟨j_u.length, hj⟩ < 2 ^ (parseWQ_u xs).length :=
      lt_of_le_of_lt hw_le (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hwij, padFalse_val_of_lt (by rw [binVal_natToBin]; exact hw_lt), binVal_natToBin]
  -- 1. `evalAFPQBits` equals `aFP`
  set aFP := (List.finRange inp.n).foldl (fun acc j => if 0 < inp.game.weight p j then max acc (Y j) else acc) 0
  have haFP_eq : binVal (evalAFPQBits xs p_u) = aFP := by
    unfold evalAFPQBits; dsimp only
    refine (fixedLoop_foldl_finRange_inv (fun s => s.length = (parseWQ_u xs).length) binVal _ _ _ 0
      (by simp [replicateFalse])
      (by simp [replicateFalse, binVal_replicate_false])
      (fun j_u acc _ hlen => by
        simp only [isPosBits]; rw [ltBits_eq]
        split_ifs
        · rw [bitIf_true, maxBits_length]
        · rw [bitIf_false]; exact hlen)
      (fun j_u acc hj hlen => by
        have hyj := evalYQBits_val inp hz j_u hj
        have hyj_len := evalYQBits_length xs j_u
        rw [isPosBits_eq (le_of_eq (padFalse_length _ _)), hwij_pad_val j_u hj]
        change binVal (bitIf (if 0 < inp.game.weight p ⟨j_u.length, hj⟩ then [true] else []) _ _) = _
        by_cases hpos : 0 < inp.game.weight p ⟨j_u.length, hj⟩
        · simp only [hpos, ↓reduceIte, bitIf_true]
          rw [maxBits_val (le_of_eq hlen) (le_of_eq hyj_len), hyj]
        · simp only [hpos, ↓reduceIte, bitIf_false])
      (parseN_u xs) hn).2
  have haFP_lt : aFP < 2 ^ (P + k + b + 4) := by
    have hfold : ∀ (l : List (Fin inp.n)) (init : ℕ), init < 2 ^ (P + k + b + 4) →
        l.foldl (fun acc j => if 0 < inp.game.weight p j then max acc (Y j) else acc) init < 2 ^ (P + k + b + 4) := by
      intro l
      induction l with
      | nil => intro init h; exact h
      | cons j js ih =>
        intro init h
        simp only [List.foldl_cons]
        apply ih
        split_ifs
        · exact max_lt h (quantizeY_rescaled_le_bound inp hz j)
        · exact h
    exact hfold (List.finRange inp.n) 0 (by positivity)
  have hH_lt : H * 2 ^ P < 2 ^ (parseWQ_u xs).length := by
    have h1 : H ≤ 2 ^ H := nat_le_two_pow_self H
    have h2 : H * 2 ^ P ≤ 2 ^ (H + P) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    have h3 : H + P < (parseWQ_u xs).length := by change (k_eff + b + 6) + P < _; omega
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)
  have h2m_ge : 2 * H ≤ 2 ^ mShift := by
    change 2 * H ≤ 2 ^ (Nat.log 2 (2 * H) + 1)
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * H))
  have hw_p : (parsePQ_u xs).length + 2 ≤ (parseWQ_u xs).length := by
    change (parsePQ_u (encodeOracleQueryInput inp)).length + 2 ≤ _; rw [hP]; change P + 2 ≤ _; omega
  have hw_acc_exp : (parseNExpQ_u xs).length * 2 ^ (parsePQ_u xs).length < 2 ^ (parseWQ_u xs).length := by
    change (parseNExpQ_u (encodeOracleQueryInput inp)).length *
      2 ^ (parsePQ_u (encodeOracleQueryInput inp)).length < _
    rw [hNE, hP]
    have h1 : Nexp ≤ 2 ^ Nexp := nat_le_two_pow_self Nexp
    have h2 : Nexp * 2 ^ P ≤ 2 ^ (Nexp + P) := by rw [pow_add]; exact Nat.mul_le_mul_right _ h1
    have h3 : Nexp + P < (parseWQ_u xs).length := by change (k_eff + b + 16) + P < _; omega
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) h3)
  have hw_idx_exp : 2 * (parseNExpQ_u xs).length + 2 < 2 ^ (parseWQ_u xs).length := by
    change 2 * (parseNExpQ_u (encodeOracleQueryInput inp)).length + 2 < _
    rw [hNE]
    have h1 : 2 * Nexp + 2 ≤ 2 ^ (2 * Nexp + 2) := nat_le_two_pow_self (2 * Nexp + 2)
    have h2 : 2 * Nexp + 2 < (parseWQ_u xs).length := by change 2 * (k_eff + b + 16) + 2 < _; omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)
  -- 2. `evalSApproxQBits` equals `sApprox`
  set sApprox := (List.finRange inp.n).foldl (fun acc j =>
    let w := inp.game.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
    else acc) 0
  have hH_scaled_val : binVal (padFalse (parseWQ_u xs)
      (replicateFalse (parsePQ_u xs) ++ padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs)))) =
      H * 2 ^ P := by
    have hH_bin_val : binVal (padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs))) = H := by
      have hH_lt_W : H < 2 ^ (parseWQ_u xs).length :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right H (Nat.two_pow_pos P)) hH_lt
      rw [padFalse_val_of_lt (by rw [unaryToBinLoop_val, hH]; exact hH_lt_W), unaryToBinLoop_val, hH]
    have happ_val : binVal (replicateFalse (parsePQ_u xs) ++
        padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs))) = H * 2 ^ P := by
      rw [binVal_append, show replicateFalse (parsePQ_u xs) = List.replicate (parsePQ_u xs).length false from rfl,
        binVal_replicate_false, zero_add, List.length_replicate, hP, hH_bin_val, mul_comm]
    rw [padFalse_val_of_lt (by rw [happ_val]; exact hH_lt), happ_val]
  have hsApprox_eq : binVal (evalSApproxQBits xs p_u (evalAFPQBits xs p_u)) = sApprox := by
    unfold evalSApproxQBits; dsimp only
    have hs_inv : ∀ d : List Bool, d.length ≤ inp.n →
        let acc := fixedLoop (fun j_u acc =>
          let wij := padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u j_u)
          let yj := evalYQBits xs j_u
          let U := subBits (parseWQ_u xs) (evalAFPQBits xs p_u) yj
          let eVal := expNegFPBits (parseWQ_u xs) (parsePQ_u xs) U (parseMShiftQ_u xs) (parseNExpQ_u xs)
          let term := padFalse (parseWQ_u xs) (mulBits (parseWQ_u xs) wij eVal)
          let nextAcc := padFalse (parseWQ_u xs) (addBits (parseWQ_u xs) acc term)
          let cond := boolAnd (isPosBits (parseWQ_u xs) wij)
            (leBits (parseWQ_u xs) U (padFalse (parseWQ_u xs)
              (replicateFalse (parsePQ_u xs) ++ padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs)))))
          bitIf cond nextAcc acc) (replicateFalse (parseWQ_u xs)) d
        acc.length = (parseWQ_u xs).length ∧
        binVal acc = ((List.finRange inp.n).take d.length).foldl (fun acc j =>
          let w := inp.game.weight p j
          if 0 < w then
            let U := aFP - Y j
            if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
          else acc) 0 ∧
        binVal acc ≤ (((List.finRange inp.n).take d.length).map (fun j => inp.game.weight p j)).sum * 2 ^ P := by
      intro d
      induction d with
      | nil =>
        intro _
        simp [fixedLoop, replicateFalse, binVal_replicate_false]
      | cons _ ds ih =>
        intro hd
        have hlt : ds.length < inp.n := by simp at hd; omega
        obtain ⟨hlen_prev, hval_prev, hsum_prev⟩ := ih (Nat.le_of_lt hlt)
        have htake : (List.finRange inp.n).take (ds.length + 1) =
            (List.finRange inp.n).take ds.length ++ [⟨ds.length, hlt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt]), Option.toList_some]
          simp [List.getElem_finRange]
        simp only [fixedLoop, List.length_cons, htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        set acc := fixedLoop (fun j_u acc =>
          let wij := padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u j_u)
          let yj := evalYQBits xs j_u
          let U := subBits (parseWQ_u xs) (evalAFPQBits xs p_u) yj
          let eVal := expNegFPBits (parseWQ_u xs) (parsePQ_u xs) U (parseMShiftQ_u xs) (parseNExpQ_u xs)
          let term := padFalse (parseWQ_u xs) (mulBits (parseWQ_u xs) wij eVal)
          let nextAcc := padFalse (parseWQ_u xs) (addBits (parseWQ_u xs) acc term)
          let cond := boolAnd (isPosBits (parseWQ_u xs) wij)
            (leBits (parseWQ_u xs) U (padFalse (parseWQ_u xs)
              (replicateFalse (parsePQ_u xs) ++ padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs)))))
          bitIf cond nextAcc acc) (replicateFalse (parseWQ_u xs)) ds
        have hyj := evalYQBits_val inp hz ds hlt
        have hU_val : binVal (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds)) =
            aFP - Y ⟨ds.length, hlt⟩ := by
          rw [subBits_val, List.take_of_length_le (le_of_eq (evalAFPQBits_length xs p_u)),
            List.take_of_length_le (le_of_eq (evalYQBits_length xs ds)), haFP_eq, hyj]
        have hpos_bits : isPosBits (parseWQ_u xs)
            (padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u ds)) =
            if 0 < inp.game.weight p ⟨ds.length, hlt⟩ then [true] else [] := by
          rw [isPosBits_eq (le_of_eq (padFalse_length _ _)), hwij_pad_val ds hlt]
        have hle_bits : leBits (parseWQ_u xs)
            (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds))
            (padFalse (parseWQ_u xs)
              (replicateFalse (parsePQ_u xs) ++ padFalse (parseWQ_u xs) (unaryToBinLoop (parseHQ_u xs)))) =
            if aFP - Y ⟨ds.length, hlt⟩ ≤ H * 2 ^ P then [true] else [] := by
          rw [leBits_eq, List.take_of_length_le (le_of_eq (subBits_length _ _ _)),
            List.take_of_length_le (le_of_eq (padFalse_length _ _)), hU_val, hH_scaled_val]
        rw [hpos_bits, hle_bits]
        by_cases hpos : 0 < inp.game.weight p ⟨ds.length, hlt⟩
        · simp only [hpos, ↓reduceIte]
          by_cases hcut : aFP - Y ⟨ds.length, hlt⟩ ≤ H * 2 ^ P
          · simp only [hcut, ↓reduceIte, boolAnd, bitIf_true]
            have hU_div_le : binVal (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds)) /
                2 ^ (parseMShiftQ_u xs).length ≤ 2 ^ (parsePQ_u xs).length := by
              rw [hU_val, hM, hP]
              apply Nat.div_le_of_le_mul
              calc aFP - Y ⟨ds.length, hlt⟩
                  ≤ H * 2 ^ P := hcut
                _ ≤ (2 ^ mShift) * 2 ^ P := Nat.mul_le_mul_right _ (by omega)
            have hexp_val : binVal (expNegFPBits (parseWQ_u xs) (parsePQ_u xs)
                (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds))
                (parseMShiftQ_u xs) (parseNExpQ_u xs)) =
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
              rw [expNegFPBits_val _ _ _ _ _
                hU_div_le hw_p hw_acc_exp hw_idx_exp, hU_val, hM, hNE, hP]
            have hsum_le_row : (((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                inp.game.weight p ⟨ds.length, hlt⟩ ≤ 2 ^ b := by
              have h1 : (((List.finRange inp.n).take (ds.length + 1)).map (fun j => inp.game.weight p j)).sum ≤
                  ((List.finRange inp.n).map (fun j => inp.game.weight p j)).sum := by
                have hsplit := List.take_append_drop (ds.length + 1) (List.finRange inp.n)
                conv_rhs => rw [← hsplit]
                rw [List.map_append, List.sum_append]
                exact Nat.le_add_right _ _
              have h2 : ((List.finRange inp.n).map (fun j => inp.game.weight p j)).sum =
                  ∑ j : Fin inp.n, inp.game.weight p j := by rw [← Fin.sum_univ_def]
              rw [htake, List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil, add_zero] at h1
              exact le_trans h1 (by rw [h2]; exact hrow_sum)
            have hw_le_2b : inp.game.weight p ⟨ds.length, hlt⟩ ≤ 2 ^ b := by omega
            have hterm_le : inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P ≤
                inp.game.weight p ⟨ds.length, hlt⟩ * 2 ^ P :=
              Nat.mul_le_mul_left _ (expNegFP_le_two_pow _ _ _ _)
            have hterm_lt_W : inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P <
                2 ^ (parseWQ_u xs).length := by
              have h1 : inp.game.weight p ⟨ds.length, hlt⟩ * 2 ^ P ≤ 2 ^ (b + P) := by
                rw [pow_add]; exact Nat.mul_le_mul_right _ hw_le_2b
              exact lt_of_le_of_lt (le_trans hterm_le h1)
                (Nat.pow_lt_pow_right (by norm_num) (by omega))
            have hterm_val : binVal (padFalse (parseWQ_u xs) (mulBits (parseWQ_u xs)
                (padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u ds))
                (expNegFPBits (parseWQ_u xs) (parsePQ_u xs)
                  (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds))
                  (parseMShiftQ_u xs) (parseNExpQ_u xs)))) =
                inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
              rw [padFalse_val_of_lt, mulBits_val (le_of_eq (padFalse_length _ _))
                (le_of_eq (expNegFPBits_length _ _ _ _ _)), hwij_pad_val ds hlt, hexp_val]
              rw [mulBits_val (le_of_eq (padFalse_length _ _))
                (le_of_eq (expNegFPBits_length _ _ _ _ _)), hwij_pad_val ds hlt, hexp_val]
              exact hterm_lt_W
            have hnew_sum : binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ *
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P ≤
                ((((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                  inp.game.weight p ⟨ds.length, hlt⟩) * 2 ^ P := by
              rw [Nat.add_mul]; exact Nat.add_le_add hsum_prev hterm_le
            have hnew_lt_W : binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ *
                expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P < 2 ^ (parseWQ_u xs).length := by
              have h1 : ((((List.finRange inp.n).take ds.length).map (fun j => inp.game.weight p j)).sum +
                  inp.game.weight p ⟨ds.length, hlt⟩) * 2 ^ P ≤ 2 ^ (b + P) := by
                rw [pow_add]; exact Nat.mul_le_mul_right _ hsum_le_row
              exact lt_of_le_of_lt (le_trans hnew_sum h1)
                (Nat.pow_lt_pow_right (by norm_num) (by omega))
            have hadd : binVal (addBits (parseWQ_u xs) acc (padFalse (parseWQ_u xs) (mulBits (parseWQ_u xs)
                  (padFalse (parseWQ_u xs) (nthEntryInMatrix (parseWeightStream xs) p_u ds))
                  (expNegFPBits (parseWQ_u xs) (parsePQ_u xs)
                    (subBits (parseWQ_u xs) (evalAFPQBits xs p_u) (evalYQBits xs ds))
                    (parseMShiftQ_u xs) (parseNExpQ_u xs))))) =
                  binVal acc + inp.game.weight p ⟨ds.length, hlt⟩ * expNegFP (aFP - Y ⟨ds.length, hlt⟩) mShift Nexp P := by
              rw [addBits_val, List.take_of_length_le (le_of_eq hlen_prev),
                List.take_of_length_le (le_of_eq (padFalse_length _ _)), hterm_val]
            refine ⟨padFalse_length _ _, ?_, ?_⟩
            · rw [padFalse_val_of_lt (by rw [hadd]; exact hnew_lt_W), hadd, hval_prev]
            · rw [padFalse_val_of_lt (by rw [hadd]; exact hnew_lt_W), hadd]; exact hnew_sum
          · simp only [hcut, ↓reduceIte, boolAnd, bitIf_false]
            refine ⟨hlen_prev, hval_prev, le_trans hsum_prev (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
        · simp only [hpos, ↓reduceIte, boolAnd, bitIf_false]
          refine ⟨hlen_prev, hval_prev, le_trans hsum_prev (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
    have h := (hs_inv (parseN_u xs) (le_of_eq hn)).2.1
    rw [hn, show (List.finRange inp.n).take inp.n = List.finRange inp.n by
      rw [List.take_of_length_le]; simp] at h
    exact h
  -- 3. `sClip`, `logFPBits`, and final addition
  unfold evalActionScoreQBits evalActionScoreFP
  dsimp only
  set sClipBits := maxBits (parseWQ_u xs) (padFalse (parseWQ_u xs) (pow2Bits (parsePQ_u xs)))
    (minBits (parseWQ_u xs) (padFalse (parseWQ_u xs) (pow2Bits (parsePQ_u xs ++ parseB_u xs)))
      (evalSApproxQBits xs p_u (evalAFPQBits xs p_u)))
  set sClip := max (2 ^ P) (min (2 ^ (P + b)) sApprox)
  have h2P_lt : 2 ^ P < 2 ^ (parseWQ_u xs).length := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2Pb_lt : 2 ^ (P + b) < 2 ^ (parseWQ_u xs).length := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsClip_val : binVal sClipBits = sClip := by
    dsimp only [sClipBits, sClip]
    rw [maxBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (minBits_length _ _ _)),
      minBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (evalSApproxQBits_length _ _ _)),
      padFalse_val_of_lt (by rw [pow2Bits_val, hP]; exact h2P_lt), pow2Bits_val, hP,
      padFalse_val_of_lt (by rw [pow2Bits_val, List.length_append, hP, hb]; exact h2Pb_lt),
      pow2Bits_val, List.length_append, hP, hb, hsApprox_eq]
  have hsClip_ge : 2 ^ P ≤ sClip := le_max_left _ _
  have hsClip_le : sClip ≤ 2 ^ (P + b) :=
    max_le (Nat.pow_le_pow_right (by norm_num) (by omega)) (min_le_left _ _)
  have hw_b : (parseB_u xs).length + 1 < 2 ^ (parseWQ_u xs).length := by
    change (parseB_u (encodeOracleQueryInput inp)).length + 1 < _
    rw [hb]
    exact lt_of_le_of_lt (nat_le_two_pow_self (b + 1)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hw_acc_log : 2 * ((parseB_u xs).length + 1) * (parseMLogQ_u xs).length * 2 ^ (parsePQ_u xs).length <
      2 ^ (parseWQ_u xs).length := by
    change 2 * ((parseB_u (encodeOracleQueryInput inp)).length + 1) *
      (parseMLogQ_u (encodeOracleQueryInput inp)).length *
      2 ^ (parsePQ_u (encodeOracleQueryInput inp)).length < _
    rw [hb, hML, hP]
    have h1 : 2 * (b + 1) ≤ 2 ^ (b + 2) := by
      have := nat_le_two_pow_self (b + 1)
      rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]; omega
    have h2 : Mlog ≤ 2 ^ Mlog := nat_le_two_pow_self Mlog
    have h3 : 2 * (b + 1) * Mlog * 2 ^ P ≤ 2 ^ (b + 2 + Mlog + P) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    have h4 : b + 2 + Mlog + P < (parseWQ_u xs).length := by
      change b + 2 + (k_eff + b + 10) + P < _; omega
    exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right (by norm_num) h4)
  have hw_idx_log : 2 * (parseMLogQ_u xs).length + 2 < 2 ^ (parseWQ_u xs).length := by
    change 2 * (parseMLogQ_u (encodeOracleQueryInput inp)).length + 2 < _
    rw [hML]
    have h1 : 2 * Mlog + 2 ≤ 2 ^ (2 * Mlog + 2) := nat_le_two_pow_self (2 * Mlog + 2)
    have h2 : 2 * Mlog + 2 < (parseWQ_u xs).length := by change 2 * (k_eff + b + 10) + 2 < _; omega
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) h2)
  have hlog_val : binVal (logFPBits (parseWQ_u xs) (parsePQ_u xs) sClipBits (parseB_u xs) (parseMLogQ_u xs)) =
      logFP sClip b Mlog P := by
    rw [logFPBits_val _ _ _ _ _ (le_of_eq (maxBits_length _ _ _))
      (by rw [hsClip_val, hP]; exact hsClip_ge)
      (by rw [hsClip_val, hP, hb]; exact hsClip_le)
      hw_p hw_b hw_acc_log hw_idx_log, hsClip_val, hb, hML, hP]
  have hlog_le : logFP sClip b Mlog P ≤ 2 * (b + 1) * Mlog * 2 ^ P :=
    logFP_le_bound sClip b Mlog P hsClip_ge hsClip_le
  have hlog_lt_half : logFP sClip b Mlog P < 2 ^ (P + k_eff + 2 * b + 16) := by
    have h1 : 2 * (b + 1) ≤ 2 ^ (b + 2) := by
      have := nat_le_two_pow_self (b + 1)
      rw [show b + 2 = (b + 1) + 1 by omega, pow_succ]; omega
    have h2 : Mlog ≤ 2 ^ Mlog := nat_le_two_pow_self Mlog
    have h3 : 2 * (b + 1) * Mlog * 2 ^ P ≤ 2 ^ (b + 2 + Mlog + P) := by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
    have h4 : b + 2 + Mlog + P < P + k_eff + 2 * b + 16 := by
      change b + 2 + (k_eff + b + 10) + P < _; omega
    exact lt_of_le_of_lt (le_trans hlog_le h3) (Nat.pow_lt_pow_right (by norm_num) h4)
  have hfinal_lt : aFP + logFP sClip b Mlog P < 2 ^ (parseWQ_u xs).length := by
    have ha_le : aFP < 2 ^ (P + k_eff + 2 * b + 16) :=
      lt_of_lt_of_le haFP_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hsum : aFP + logFP sClip b Mlog P < 2 ^ (P + k_eff + 2 * b + 17) := by
      rw [show P + k_eff + 2 * b + 17 = (P + k_eff + 2 * b + 16) + 1 by omega, pow_succ]
      omega
    exact lt_of_lt_of_le hsum (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hadd_final : binVal (addBits (parseWQ_u xs) (evalAFPQBits xs p_u)
      (logFPBits (parseWQ_u xs) (parsePQ_u xs) sClipBits (parseB_u xs) (parseMLogQ_u xs))) =
      aFP + logFP sClip b Mlog P := by
    rw [addBits_val, List.take_of_length_le (le_of_eq (evalAFPQBits_length _ _)),
      List.take_of_length_le (le_of_eq (logFPBits_length _ _ _ _ _)), haFP_eq, hlog_val]
  rw [padFalse_val_of_lt (by rw [hadd_final]; exact hfinal_lt), hadd_final]

theorem evalMaxNextPQBits_val (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1)
    (a_u : List Bool) (ha : a_u.length < inp.m) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let k_eff := k + inp.prec
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
    let scoreP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k_eff b p
    binVal (evalMaxNextPQBits (encodeOracleQueryInput inp) a_u) =
      ((inp.game.nextP ⟨a_u.length, ha⟩).sort (· ≤ ·)).foldl (fun acc p => max acc (scoreP p)) 0 := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  set a : Fin inp.m := ⟨a_u.length, ha⟩
  set l := (inp.game.nextP a).sort (· ≤ ·)
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set k_eff := k + inp.prec
  set Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
  set scoreP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k_eff b p
  obtain ⟨_, _, _, _, hNP, _, _⟩ := parseOracleQuery_streams inp
  have hdom := explicitIntGameSize_dominates inp.game
  have hxs_ge : explicitIntGameSize inp.game ≤ xs.length := by
    simp only [xs, encodeOracleQueryInput, explicitIntGameSize, List.length_append]; omega
  have ha' : a_u.length < ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val).length := by
    simp [ha]
  obtain ⟨restP, hstream⟩ := nthNatListStream_encodeList
    ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val)
    (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
      ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
     EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
     List.replicate inp.prec true)
    a_u ha'
  have hgetP : ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val)[a_u.length]'ha' =
      l.map Fin.val := by
    simp [l, a, List.getElem_finRange]
  have hstream_eq : nthNatListStream (parseNextPStream xs) a_u =
      EntropyGames.encodeList EntropyGames.encodeNat (l.map Fin.val) ++ restP := by
    rw [hNP, List.append_assoc, List.append_assoc]
    have h1 := hstream
    rw [hgetP] at h1
    simpa only [List.append_assoc] using h1
  have hlen_u : (decodeListLenUnary (nthNatListStream (parseNextPStream xs) a_u)).length = l.length := by
    rw [hstream_eq]
    unfold decodeListLenUnary EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatVal_encodeNat_append, List.length_map]
    have h2 : l.length ≤ ((l.map Fin.val).flatMap EntropyGames.encodeNat).length := by
      have hlen_ge : ∀ ns : List ℕ, ns.length ≤ (ns.flatMap EntropyGames.encodeNat).length := by
        intro ns; induction ns with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have : 1 ≤ (EntropyGames.encodeNat x).length := by
            unfold EntropyGames.encodeNat; cases x <;> simp [EntropyGames.encodeNatBits]
          omega
      simpa using hlen_ge (l.map Fin.val)
    have hls_ge : l.length ≤ (EntropyGames.encodeNat l.length ++
        ((l.map Fin.val).flatMap EntropyGames.encodeNat ++ restP)).length := by
      simp only [List.length_append]; omega
    rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; exact hls_ge), binVal_natToBin]
  unfold evalMaxNextPQBits; dsimp only
  have hinv : ∀ d : List Bool, d.length ≤ l.length →
      let acc := fixedLoop (fun idx_u acc =>
        let p_bin := nthNatInList (nthNatListStream (parseNextPStream xs) a_u) idx_u
        let p_u := binToUnaryCapped xs p_bin
        let sc := evalActionScoreQBits xs p_u
        maxBits (parseWQ_u xs) acc sc) (replicateFalse (parseWQ_u xs)) d
      acc.length = (parseWQ_u xs).length ∧
      binVal acc = (l.take d.length).foldl (fun acc p => max acc (scoreP p)) 0 := by
    intro d
    induction d with
    | nil => intro _; simp [fixedLoop, replicateFalse, binVal_replicate_false]
    | cons _ ds ih =>
      intro hd
      have hlt : ds.length < l.length := by simp at hd; omega
      obtain ⟨hlen_prev, hval_prev⟩ := ih (Nat.le_of_lt hlt)
      have htake : l.take (ds.length + 1) = l.take ds.length ++ [l[ds.length]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      simp only [fixedLoop, List.length_cons, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hp_bin : nthNatInList (nthNatListStream (parseNextPStream xs) a_u) ds =
          natToBin (l[ds.length]'hlt).val := by
        rw [hstream_eq, nthNatInList_encodeList (l.map Fin.val) restP ds (by simp [hlt])]
        simp
      have hp_u_len : (binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val)).length = (l[ds.length]'hlt).val := by
        rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; have := (l[ds.length]'hlt).isLt; omega),
          binVal_natToBin]
      refine ⟨maxBits_length _ _ _, ?_⟩
      rw [maxBits_val (le_of_eq hlen_prev) (le_of_eq (evalActionScoreQBits_length _ _)), hval_prev, hp_bin]
      have hsc := evalActionScoreQBits_val inp hz (binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val))
        (by rw [hp_u_len]; exact (l[ds.length]'hlt).isLt)
      dsimp only at hsc
      have hp_eq : (⟨(binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val)).length,
          by rw [hp_u_len]; exact (l[ds.length]'hlt).isLt⟩ : Fin inp.r) = l[ds.length]'hlt := by
        ext; exact hp_u_len
      rw [hp_eq] at hsc
      rw [hsc]
  have h := (hinv (decodeListLenUnary (nthNatListStream (parseNextPStream xs) a_u)) (le_of_eq hlen_u)).2
  rw [hlen_u, List.take_of_length_le (le_refl _)] at h
  exact h

private lemma evalMaxNextPQBits_lt_two_pow_WQ (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) (a : Fin inp.m) :
    let xs := encodeOracleQueryInput inp
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let k_eff := k + inp.prec
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
    let scoreP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k_eff b p
    ((inp.game.nextP a).sort (· ≤ ·)).foldl (fun acc p => max acc (scoreP p)) 0 < 2 ^ (parseWQ_u xs).length := by
  dsimp only
  have hval := evalMaxNextPQBits_val inp hz (List.replicate a.val true) (by simp)
  dsimp only at hval
  have ha_eq : (⟨(List.replicate a.val true).length, by simp⟩ : Fin inp.m) = a := by ext; simp
  rw [ha_eq] at hval
  rw [← hval, ← evalMaxNextPQBits_length (encodeOracleQueryInput inp) (List.replicate a.val true)]
  exact binVal_lt_two_pow _

private lemma binVal_replicate_true (n : ℕ) :
    binVal (List.replicate n true) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [binVal]
  | succ k ih =>
    simp only [List.replicate_succ, binVal, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 1 + 2 * (2 ^ k - 1) = 2 ^ k * 2 - 1 := by omega
    exact h2

private lemma foldl_min_eq_finset_inf {α : Type*} [LinearOrder α] (s : Finset α) (hne : s.Nonempty)
    (f : α → ℕ) (M : ℕ) (hM : ∀ x ∈ s, f x ≤ M) :
    (s.sort (· ≤ ·)).foldl (fun acc x => min acc (f x)) M = s.inf' hne f := by
  have hle : ∀ x ∈ s.sort (· ≤ ·), (s.sort (· ≤ ·)).foldl (fun acc y => min acc (f y)) M ≤ f x := by
    have hgen : ∀ (l : List α) (init : ℕ),
        (∀ x ∈ l, l.foldl (fun acc y => min acc (f y)) init ≤ f x) ∧
        l.foldl (fun acc y => min acc (f y)) init ≤ init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h => by simp at h, le_refl _⟩
      | cons a as ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (min init (f a))
        refine ⟨fun x hx => ?_, le_trans h2 (min_le_left _ _)⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_trans h2 (min_le_right _ _)
        · exact h1 x hmem
    exact (hgen _ M).1
  have hmem_or : ∀ (l : List α) (init : ℕ),
      l.foldl (fun acc y => min acc (f y)) init = init ∨
      ∃ x ∈ l, l.foldl (fun acc y => min acc (f y)) init = f x := by
    intro l
    induction l with
    | nil => intro init; left; rfl
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (min init (f a)) with h | ⟨x, hx, hfx⟩
      · rcases min_cases init (f a) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · left; rw [h, hmin]
        · right; exact ⟨a, by simp, by rw [h, hmin]⟩
      · right; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro x hx
    exact hle x ((Finset.mem_sort (· ≤ ·)).mpr hx)
  · rcases hmem_or (s.sort (· ≤ ·)) M with heq | ⟨x, hx, heq⟩
    · rw [heq]
      obtain ⟨y, hy⟩ := hne
      exact le_trans (Finset.inf'_le f hy) (hM y hy)
    · rw [heq]
      exact Finset.inf'_le f ((Finset.mem_sort (· ≤ ·)).mp hx)

private lemma foldl_max_eq_finset_sup {α : Type*} [LinearOrder α] (s : Finset α) (hne : s.Nonempty)
    (f : α → ℕ) :
    (s.sort (· ≤ ·)).foldl (fun acc x => max acc (f x)) 0 = s.sup' hne f := by
  have hge : ∀ (l : List α) (init : ℕ),
      (∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) init) ∧
      init ≤ l.foldl (fun acc y => max acc (f y)) init := by
    intro l
    induction l with
    | nil => intro init; exact ⟨fun _ h => by simp at h, le_refl _⟩
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) h2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right _ _) h2
      · exact h1 x hmem
  have hmem_or : ∀ (l : List α) (init : ℕ),
      l.foldl (fun acc y => max acc (f y)) init = init ∨
      ∃ x ∈ l, l.foldl (fun acc y => max acc (f y)) init = f x := by
    intro l
    induction l with
    | nil => intro init; left; rfl
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons]
      rcases ih (max init (f a)) with h | ⟨x, hx, hfx⟩
      · rcases max_cases init (f a) with ⟨hmax, _⟩ | ⟨hmax, _⟩
        · left; rw [h, hmax]
        · right; exact ⟨a, by simp, by rw [h, hmax]⟩
      · right; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
  apply le_antisymm
  · rcases hmem_or (s.sort (· ≤ ·)) 0 with heq | ⟨x, hx, heq⟩
    · rw [heq]; exact Nat.zero_le _
    · rw [heq]; exact Finset.le_sup' f ((Finset.mem_sort (· ≤ ·)).mp hx)
  · rw [Finset.sup'_le_iff]
    intro x hx
    exact (hge (s.sort (· ≤ ·)) 0).1 x ((Finset.mem_sort (· ≤ ·)).mpr hx)

theorem evalMinNextTQBits_val (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    let k_eff := k + inp.prec
    let Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
    let scoreP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k_eff b p
    let maxNextP : Fin inp.m → ℕ := fun a => (inp.game.nextP a).sup' (inp.game.nextP_nonempty a) scoreP
    binVal (evalMinNextTQBits (encodeOracleQueryInput inp) i_u) =
      (inp.game.nextT ⟨i_u.length, hi⟩).inf' (inp.game.nextT_nonempty ⟨i_u.length, hi⟩) maxNextP := by
  dsimp only
  set xs := encodeOracleQueryInput inp
  set i : Fin inp.n := ⟨i_u.length, hi⟩
  set l := (inp.game.nextT i).sort (· ≤ ·)
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set k_eff := k + inp.prec
  set Y : Fin inp.n → ℕ := fun j => quantizeY k (fpPrec k_eff b) ((b : ℚ) * inp.queryVec j)
  set scoreP : Fin inp.r → ℕ := fun p => evalActionScoreFP inp.game Y k_eff b p
  set maxNextP : Fin inp.m → ℕ := fun a => (inp.game.nextP a).sup' (inp.game.nextP_nonempty a) scoreP
  obtain ⟨_, _, _, hNT, _, _, _⟩ := parseOracleQuery_streams inp
  have hdom := explicitIntGameSize_dominates inp.game
  have hxs_ge : explicitIntGameSize inp.game ≤ xs.length := by
    simp only [xs, encodeOracleQueryInput, explicitIntGameSize, List.length_append]; omega
  have hi' : i_u.length < ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val).length := by
    simp [hi]
  obtain ⟨restT, hstream⟩ := nthNatListStream_encodeList
    ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val)
    (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
      ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
     EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
      ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
     EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
     List.replicate inp.prec true)
    i_u hi'
  have hgetT : ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val)[i_u.length]'hi' =
      l.map Fin.val := by
    simp [l, i, List.getElem_finRange]
  have hstream_eq : nthNatListStream (parseNextTStream xs) i_u =
      EntropyGames.encodeList EntropyGames.encodeNat (l.map Fin.val) ++ restT := by
    rw [hNT, List.append_assoc, List.append_assoc, List.append_assoc]
    have h1 := hstream
    rw [hgetT] at h1
    simpa only [List.append_assoc] using h1
  have hlen_u : (decodeListLenUnary (nthNatListStream (parseNextTStream xs) i_u)).length = l.length := by
    rw [hstream_eq]
    unfold decodeListLenUnary EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatVal_encodeNat_append, List.length_map]
    have h2 : l.length ≤ ((l.map Fin.val).flatMap EntropyGames.encodeNat).length := by
      have hlen_ge : ∀ ns : List ℕ, ns.length ≤ (ns.flatMap EntropyGames.encodeNat).length := by
        intro ns; induction ns with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have : 1 ≤ (EntropyGames.encodeNat x).length := by
            unfold EntropyGames.encodeNat; cases x <;> simp [EntropyGames.encodeNatBits]
          omega
      simpa using hlen_ge (l.map Fin.val)
    have hls_ge : l.length ≤ (EntropyGames.encodeNat l.length ++
        ((l.map Fin.val).flatMap EntropyGames.encodeNat ++ restT)).length := by
      simp only [List.length_append]; omega
    rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; exact hls_ge), binVal_natToBin]
  unfold evalMinNextTQBits; dsimp only
  have hinv : ∀ d : List Bool, d.length ≤ l.length →
      let acc := fixedLoop (fun idx_u acc =>
        let a_bin := nthNatInList (nthNatListStream (parseNextTStream xs) i_u) idx_u
        let a_u := binToUnaryCapped xs a_bin
        let mv := evalMaxNextPQBits xs a_u
        minBits (parseWQ_u xs) acc mv) (List.replicate (parseWQ_u xs).length true) d
      acc.length = (parseWQ_u xs).length ∧
      binVal acc = (l.take d.length).foldl (fun acc a => min acc (maxNextP a)) (2 ^ (parseWQ_u xs).length - 1) := by
    intro d
    induction d with
    | nil => intro _; simp [fixedLoop, binVal_replicate_true]
    | cons _ ds ih =>
      intro hd
      have hlt : ds.length < l.length := by simp at hd; omega
      obtain ⟨hlen_prev, hval_prev⟩ := ih (Nat.le_of_lt hlt)
      have htake : l.take (ds.length + 1) = l.take ds.length ++ [l[ds.length]'hlt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      simp only [fixedLoop, List.length_cons, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ha_bin : nthNatInList (nthNatListStream (parseNextTStream xs) i_u) ds =
          natToBin (l[ds.length]'hlt).val := by
        rw [hstream_eq, nthNatInList_encodeList (l.map Fin.val) restT ds (by simp [hlt])]
        simp
      have ha_u_len : (binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val)).length = (l[ds.length]'hlt).val := by
        rw [binToUnaryCapped_eq_val (by rw [binVal_natToBin]; have := (l[ds.length]'hlt).isLt; omega),
          binVal_natToBin]
      refine ⟨minBits_length _ _ _, ?_⟩
      rw [minBits_val (le_of_eq hlen_prev) (le_of_eq (evalMaxNextPQBits_length _ _)), hval_prev, ha_bin]
      have hmv := evalMaxNextPQBits_val inp hz (binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val))
        (by rw [ha_u_len]; exact (l[ds.length]'hlt).isLt)
      dsimp only at hmv
      have ha_eq : (⟨(binToUnaryCapped xs (natToBin (l[ds.length]'hlt).val)).length,
          by rw [ha_u_len]; exact (l[ds.length]'hlt).isLt⟩ : Fin inp.m) = l[ds.length]'hlt := by
        ext; exact ha_u_len
      rw [ha_eq] at hmv
      rw [hmv, foldl_max_eq_finset_sup (inp.game.nextP (l[ds.length]'hlt)) (inp.game.nextP_nonempty _) scoreP]
  have h := (hinv (decodeListLenUnary (nthNatListStream (parseNextTStream xs) i_u)) (le_of_eq hlen_u)).2
  rw [hlen_u, List.take_of_length_le (le_refl _)] at h
  rw [h]
  exact foldl_min_eq_finset_inf (inp.game.nextT i) (inp.game.nextT_nonempty i) maxNextP
    (2 ^ (parseWQ_u xs).length - 1) (fun a _ => by
      have hlt := evalMaxNextPQBits_lt_two_pow_WQ inp hz a
      dsimp only at hlt
      rw [foldl_max_eq_finset_sup (inp.game.nextP a) (inp.game.nextP_nonempty a) scoreP] at hlt
      change maxNextP a < 2 ^ (parseWQ_u xs).length at hlt
      omega)

theorem evalDyadicRescaledBits_eq (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1)
    (i_u : List Bool) (hi : i_u.length < inp.n) :
    evalDyadicRescaledBits (encodeOracleQueryInput inp) i_u =
      EntropyGames.encodeNat (evalDiscountedFPQ inp.game inp.queryVec inp.prec ⟨i_u.length, hi⟩) := by
  set xs := encodeOracleQueryInput inp
  set b := canonicalBitWidth inp.game
  set k := canonicalDyadicK inp.game
  set k_eff := k + inp.prec
  set P := fpPrec k_eff b
  obtain ⟨_, hb, _, _, _, _, _, _, _, _, hSh⟩ := parseOracleQuery_params inp
  have hW_len : (parseWQ_u xs).length = xs.length + 2 * P + 2 * k_eff + 2 * b + 64 :=
    parseWQ_u_len_eq inp
  unfold evalDyadicRescaledBits; dsimp only
  have hmin_val := evalMinNextTQBits_val inp hz i_u hi
  dsimp only at hmin_val
  have hdrop_val : binVal (dropUnary (parseShiftQ_u xs) (evalMinNextTQBits xs i_u)) =
      binVal (evalMinNextTQBits xs i_u) / 2 ^ (k + P - (inp.prec + 1)) := by
    rw [dropUnary_eq, binVal_drop, hSh]
  have hsh_lt : binVal (dropUnary (parseShiftQ_u xs) (evalMinNextTQBits xs i_u)) < 2 ^ (parseWQ_u xs).length := by
    rw [hdrop_val]
    have h1 := binVal_lt_two_pow (evalMinNextTQBits xs i_u)
    rw [evalMinNextTQBits_length] at h1
    exact lt_of_le_of_lt (Nat.div_le_self _ _) h1
  have hsh_pad_val : binVal (padFalse (parseWQ_u xs) (dropUnary (parseShiftQ_u xs) (evalMinNextTQBits xs i_u))) =
      binVal (evalMinNextTQBits xs i_u) / 2 ^ (k + P - (inp.prec + 1)) := by
    rw [padFalse_val_of_lt hsh_lt, hdrop_val]
  have hb_pad_val : binVal (padFalse (parseWQ_u xs) (unaryToBinLoop (parseB_u xs))) = b := by
    have hb_lt : b < 2 ^ (parseWQ_u xs).length :=
      lt_of_le_of_lt (nat_le_two_pow_self b) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [padFalse_val_of_lt (by rw [unaryToBinLoop_val, hb]; exact hb_lt), unaryToBinLoop_val, hb]
  have hdiv_val : binVal (divBits (parseWQ_u xs)
      (padFalse (parseWQ_u xs) (dropUnary (parseShiftQ_u xs) (evalMinNextTQBits xs i_u)))
      (padFalse (parseWQ_u xs) (unaryToBinLoop (parseB_u xs)))) =
      (binVal (evalMinNextTQBits xs i_u) / 2 ^ (k + P - (inp.prec + 1))) / b := by
    rw [divBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
      (by rw [hb_pad_val]; exact canonicalBitWidth_pos inp.game), hsh_pad_val, hb_pad_val]
  rw [encodeNatFromBin_eq, stripTrailingFalse_eq_natToBin, binVal_natToBin, hdiv_val, hmin_val]
  rfl

private lemma buildRow_eq_flatMap_finRange {n : ℕ} (f : List Bool → List Bool)
    (g : Fin n → List Bool) (hf : ∀ u : List Bool, (hu : u.length < n) → f u = g ⟨u.length, hu⟩)
    (c : List Bool) (hc : c.length = n) :
    buildRow f c = ((List.finRange n).map g).flatMap id := by
  have hgen : ∀ d : List Bool, d.length ≤ n →
      buildRow f d = (((List.finRange n).take d.length).map g).flatMap id := by
    intro d
    induction d with
    | nil => intro _; simp [buildRow]
    | cons _ ds ih =>
      intro hd
      have hlt : ds.length < n := by simp at hd; omega
      have htake : (List.finRange n).take (ds.length + 1) =
          (List.finRange n).take ds.length ++ [⟨ds.length, hlt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt]), Option.toList_some]
        simp [List.getElem_finRange]
      simp only [buildRow, List.length_cons, htake, List.map_append, List.map_cons, List.map_nil,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, id]
      rw [ih (Nat.le_of_lt hlt), hf ds hlt]
  have h := hgen c (le_of_eq hc)
  rw [hc, List.take_of_length_le (by simp)] at h
  exact h

theorem discountedOracleEvalBits_correct (inp : OracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) :
    discountedOracleEvalBits (encodeOracleQueryInput inp) =
      EntropyGames.encodeList EntropyGames.encodeNat
        ((List.finRange inp.n).map (evalDiscountedFPQ inp.game inp.queryVec inp.prec)) := by
  obtain ⟨hn, _, _, _, _, _, _⟩ := parseOracleQuery_streams inp
  unfold discountedOracleEvalBits EntropyGames.encodeList
  dsimp only
  rw [encodeNatFromBin_eq, unaryToBinLoop_val, hn, List.length_map, List.length_finRange]
  rw [buildRow_eq_flatMap_finRange
    (fun i_u => evalDyadicRescaledBits (encodeOracleQueryInput inp) i_u)
    (fun i => EntropyGames.encodeNat (evalDiscountedFPQ inp.game inp.queryVec inp.prec i))
    (fun i_u hi => evalDyadicRescaledBits_eq inp hz i_u hi)
    (parseN_u (encodeOracleQueryInput inp)) hn]
  rw [List.flatMap_map, List.flatMap_map]
  rfl

/-- **Unconditional `Turing.FinTM2` Discounted-Operator Oracle Evaluator (Simultaneous Bit-Time & Peak Stack Space)**:
There exists a single concrete finite-alphabet `Turing.FinTM2` machine `M_eval` and universal polynomial
constants `C, D` such that for every explicit integer-weight game `G`, rational query vector `z ∈ [0, 1]^n`,
and unary target accuracy `q`, `M_eval` halts on `encodeOracleQueryInput ⟨n, m, r, G, z, q⟩` within
`C * (|x| + 1)^D` machine steps AND `C * (|x| + 1)^D` peak total stack symbols (`TM2OutputsInTimeSpace`),
outputting the prefix-free binary encoding of the dyadic vector `d : Fin n → ℕ` satisfying
`|(d i : ℝ) / 2^(q + 1) - rescaledDiscounted G z i| ≤ 2^(-q)` for all `i`. -/
theorem discounted_oracle_eval_finTM2_time_space_unconditional :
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
            (2 : ℝ)⁻¹ ^ inp.prec) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space discountedOracleEvalBits_bitPoly
  refine ⟨M, C, D, fun inp hz => ?_⟩
  dsimp only
  have hrun := hTM (encodeOracleQueryInput inp)
    (C * ((encodeOracleQueryInput inp).length + 1) ^ D)
    (C * ((encodeOracleQueryInput inp).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq := discountedOracleEvalBits_correct inp hz
  rw [show (![encodeOracleQueryInput inp] 0) = encodeOracleQueryInput inp from rfl, heq] at hrun
  exact ⟨hrun, fun i => evalDiscountedFPQ_error inp.game inp.queryVec inp.prec i
    (fun j => by exact_mod_cast (hz j).1)⟩

/-- **Complete End-to-End One-Call Fearnley Reduction on `Turing.FinTM2` (Simultaneous Bit-Time & Peak Stack Space)**:
Pairs BOTH concrete finite-alphabet `Turing.FinTM2` machines in Theorem 1 of *Entropy Games in Polynomial Time*:
1. **Pre-oracle evaluator `M_eval`**: evaluates the rescaled `[0, 1]^n` `(1 - δ)`-contraction
   `z ↦ G_δ(B z) / B` to arbitrary dyadic precision `2^{-q}` in simultaneous polynomial bit-time
   and peak stack space, with polynomial Fearnley mesh precision `fearnleyMeshK G ≤ 68 * (|G| + 1)^3`.
2. **Oracle-to-solver bridge**: any rational `z ∈ [0, 1]^n` returned by one call to Fearnley's
   `L_∞`-contraction algorithm with residual `‖T(z) - z‖_∞ ≤ δ^2 / (2 B)` rescales via `x = B · z`
   to a `ValidContractionAnswer G x`.
3. **Post-oracle solver `M_solve`**: given any rational-weight game `R`, a `ValidContractionAnswer`
   on its integer-scaled game, and a rational threshold `q`, outputs optimal positional strategies,
   certified monic value polynomials, and exact rational threshold decisions (`v_i ⋚ q`) in
   simultaneous polynomial bit-time and peak stack space. -/
theorem entropy_games_fearnley_reduction_finTM2_time_space :
    ∃ (M_eval M_solve : FiniteAlphabetMachine) (C D : ℕ),
      -- (1) Rescaled `[0, 1]^n` contraction & polynomial Fearnley mesh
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
      -- (2) Pre-oracle `Turing.FinTM2` dyadic evaluator `M_eval`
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
      -- (3) Post-oracle `Turing.FinTM2` rational-weight + threshold solver `M_solve`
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
          (ord i = Ordering.gt → (inp.threshold : ℝ) < stateRadius Mmat i / K))) := by
  obtain ⟨M_eval, C1, D1, hEval⟩ := discounted_oracle_eval_finTM2_time_space_unconditional
  obtain ⟨M_solve, C2, D2, hSolve⟩ := entropy_games_rat_finTM2_time_space_unconditional
  refine ⟨M_eval, M_solve, max C1 C2, max D1 D2, ?_, ?_, ?_⟩
  · intro n m r G
    exact ⟨fun z hz => rescaledDiscounted_mem_unitBox G z hz,
      fun z₁ z₂ d hd hdist i => rescaledDiscounted_contraction G z₁ z₂ d hd hdist i,
      fearnleyMeshK_poly G,
      fearnleyMeshK_sufficient G,
      fun z hz hres => rescaled_approx_fixedPoint_implies_valid G z
        (fun i => ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩) hres⟩
  · intro inp hz
    obtain ⟨⟨hrun⟩, herr⟩ := hEval inp hz
    have hle : C1 * ((encodeOracleQueryInput inp).length + 1) ^ D1 ≤
        max C1 C2 * ((encodeOracleQueryInput inp).length + 1) ^ max D1 D2 :=
      Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    exact ⟨⟨tm2OutputsInTimeSpace_mono hrun hle hle⟩, herr⟩
  · intro inp hval
    obtain ⟨⟨hrun⟩, hopt, hpoly, hord⟩ := hSolve inp hval
    have hle : C2 * ((encodeBundledRatOracleInput inp).length + 1) ^ D2 ≤
        max C1 C2 * ((encodeBundledRatOracleInput inp).length + 1) ^ max D1 D2 :=
      Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    exact ⟨⟨tm2OutputsInTimeSpace_mono hrun hle hle⟩, hopt, hpoly, hord⟩

/-! ## 5. Direct Rational-Weight Pre-Oracle Evaluator & Free-Initial-State Model -/

/-- Bundled binary-encoded **rational-weight** oracle query: a rational-weight game `R`,
a rational query vector `z ∈ [0, 1]^n`, and a unary target precision `prec` (representing `2^{-prec}`). -/
structure RatOracleQueryInput where
  n : ℕ
  m : ℕ
  r : ℕ
  game : RatGame (Fin n) (Fin m) (Fin r)
  queryVec : Fin n → ℚ
  prec : ℕ

/-- Corresponding cleared-denominator integer-weight oracle query. -/
def RatOracleQueryInput.toIntInput (inp : RatOracleQueryInput) : OracleQueryInput :=
  ⟨inp.n, inp.m, inp.r, inp.game.toIntGame, inp.queryVec, inp.prec⟩

/-- Explicit self-delimiting binary encoding of a `RatOracleQueryInput` over `Bool`. -/
def encodeRatOracleQueryInput (inp : RatOracleQueryInput) : List Bool :=
  encodeRatGame inp.game ++
  EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
  List.replicate inp.prec true

/-- Bit-level conversion from `encodeRatOracleQueryInput inp` to `encodeOracleQueryInput inp.toIntInput`,
reusing `scaleRatToIntBundledBits` by temporarily appending the dummy threshold `encodeRat 0`. -/
def scaleRatOracleQueryBits (xs : List Bool) : List Bool :=
  let precBits := skipRatList (parseRatOracleStream xs)
  let prefixWithQuery := xs.take (dropUnary precBits xs).length
  let asBundled := prefixWithQuery ++ EntropyGames.encodeRat 0
  scaleRatToIntBundledBits asBundled ++ precBits

/-- Bit-level rational-weight discounted-operator evaluator: clears denominators on-tape
and evaluates `rescaledDiscounted R.toIntGame z` to dyadic precision `2^{-prec}`. -/
def ratDiscountedOracleEvalBits (xs : List Bool) : List Bool :=
  discountedOracleEvalBits (scaleRatOracleQueryBits xs)

theorem scaleRatOracleQueryBits_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => scaleRatOracleQueryBits (xs v)) := by
  unfold scaleRatOracleQueryBits; dsimp only
  have hprec : BitPoly (fun v => skipRatList (parseRatOracleStream (xs v))) :=
    skipRatList_bitPoly (parseRatOracleStream_bitPoly hxs)
  have hpref : BitPoly (fun v => (xs v).take (dropUnary (skipRatList (parseRatOracleStream (xs v))) (xs v)).length) :=
    BitPoly.take (dropUnary_bitPoly hprec hxs) hxs
  have hbun : BitPoly (fun v =>
      (xs v).take (dropUnary (skipRatList (parseRatOracleStream (xs v))) (xs v)).length ++
        EntropyGames.encodeRat 0) :=
    BitPoly.append hpref (BitPoly.const _)
  exact BitPoly.append (scaleRatToIntBundledBits_bitPoly hbun) hprec

theorem ratDiscountedOracleEvalBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => ratDiscountedOracleEvalBits (v 0)) := by
  unfold ratDiscountedOracleEvalBits
  exact (BitPoly.comp (g := fun v : Fin 1 → List Bool => discountedOracleEvalBits (v 0))
    (hs := fun _ : Fin 1 => fun v : Fin 1 → List Bool => scaleRatOracleQueryBits (v 0))
    discountedOracleEvalBits_bitPoly
    (fun _ => scaleRatOracleQueryBits_bitPoly (BitPoly.proj 0))).of_eq fun _ => rfl

private lemma parseRatOracleStream_encodeRatOracleQuery (inp : RatOracleQueryInput) :
    parseRatOracleStream (encodeRatOracleQueryInput inp) =
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
        List.replicate inp.prec true := by
  unfold parseRatOracleStream encodeRatOracleQueryInput encodeRatGame
  set rest := EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
    List.replicate inp.prec true
  have hW : parseWeightStream
      ((EntropyGames.encodeNat inp.n ++ EntropyGames.encodeNat inp.m ++ EntropyGames.encodeNat inp.r ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)) ++ rest) =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++ rest := by
    unfold parseWeightStream parseNextPStream parseNextTStream parseR2 parseR1
    simp only [List.append_assoc]
    rw [decodePrefixNatRest_encodeNat_append, decodePrefixNatRest_encodeNat_append,
      decodePrefixNatRest_encodeNat_append,
      skipNatListList_encodeList, skipNatListList_encodeList]
  have heq : (EntropyGames.encodeNat inp.n ++ EntropyGames.encodeNat inp.m ++ EntropyGames.encodeNat inp.r ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)) ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
      List.replicate inp.prec true =
      (EntropyGames.encodeNat inp.n ++ EntropyGames.encodeNat inp.m ++ EntropyGames.encodeNat inp.r ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)) ++ rest := by
    simp [rest, List.append_assoc]
  rw [heq, hW, skipRatListList_encodeList]

theorem scaleRatOracleQueryBits_eq (inp : RatOracleQueryInput) :
    scaleRatOracleQueryBits (encodeRatOracleQueryInput inp) =
      encodeOracleQueryInput inp.toIntInput := by
  unfold scaleRatOracleQueryBits
  dsimp only
  have hprec : skipRatList (parseRatOracleStream (encodeRatOracleQueryInput inp)) =
      List.replicate inp.prec true := by
    rw [parseRatOracleStream_encodeRatOracleQuery inp, skipRatList_encodeList]
  rw [hprec]
  have htake : (encodeRatOracleQueryInput inp).take
      (dropUnary (List.replicate inp.prec true) (encodeRatOracleQueryInput inp)).length =
      encodeRatGame inp.game ++
        EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) := by
    unfold encodeRatOracleQueryInput
    rw [dropUnary_eq, List.length_drop, List.length_append, List.length_replicate,
      Nat.add_sub_cancel, List.take_left]
  rw [htake]
  let bun : BundledRatOracleInput := ⟨inp.n, inp.m, inp.r, inp.game, inp.queryVec, 0⟩
  have hbun : encodeRatGame inp.game ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.queryVec) ++
      EntropyGames.encodeRat 0 = encodeBundledRatOracleInput bun := rfl
  rw [hbun, scaleRatToIntBundledBits_eq bun]
  rfl

theorem ratDiscountedOracleEvalBits_correct (inp : RatOracleQueryInput)
    (hz : ∀ j, 0 ≤ inp.queryVec j ∧ inp.queryVec j ≤ 1) :
    ratDiscountedOracleEvalBits (encodeRatOracleQueryInput inp) =
      EntropyGames.encodeList EntropyGames.encodeNat
        ((List.finRange inp.n).map (evalDiscountedFPQ inp.game.toIntGame inp.queryVec inp.prec)) := by
  unfold ratDiscountedOracleEvalBits
  rw [scaleRatOracleQueryBits_eq inp]
  exact discountedOracleEvalBits_correct inp.toIntInput hz

/-- **Unconditional `Turing.FinTM2` Rational-Weight Pre-Oracle Evaluator (Simultaneous Bit-Time & Peak Stack Space)**:
A single concrete finite-alphabet `Turing.FinTM2` machine `M_eval` clears rational denominators on-tape
and evaluates the rescaled `[0, 1]^n` `(1 - δ)`-contraction `rescaledDiscounted R.toIntGame z` to arbitrary
dyadic precision `2^{-prec}` in simultaneous polynomial bit-time and peak total stack space. -/
theorem rat_discounted_oracle_eval_finTM2_time_space_unconditional :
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
            (2 : ℝ)⁻¹ ^ inp.prec) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space ratDiscountedOracleEvalBits_bitPoly
  refine ⟨M, C, D, fun inp hz => ?_⟩
  dsimp only
  have hrun := hTM (encodeRatOracleQueryInput inp)
    (C * ((encodeRatOracleQueryInput inp).length + 1) ^ D)
    (C * ((encodeRatOracleQueryInput inp).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq := ratDiscountedOracleEvalBits_correct inp hz
  rw [show (![encodeRatOracleQueryInput inp] 0) = encodeRatOracleQueryInput inp from rfl, heq] at hrun
  exact ⟨hrun, fun i => evalDiscountedFPQ_error inp.game.toIntGame inp.queryVec inp.prec i
    (fun j => by exact_mod_cast (hz j).1)⟩

/-! ### Free-Initial-State Value & Exact Bit-Level Threshold Decision (Paper Section 1) -/

/-- Free-initial-state game value `max_i v_i` for a rational-weight entropy game with `0 < n` states
(Paper Section 1: *"In the original model with a free initial state, the value is the maximum of the
initial-state values"*). -/
noncomputable def freeInitialValue {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)) (hn : 0 < n)
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy) : ℝ :=
  (Finset.univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i => stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ))

/-- Maximum of two `Ordering` values (`lt < eq < gt`). -/
def maxOrdering : Ordering → Ordering → Ordering
  | Ordering.gt, _ => Ordering.gt
  | _, Ordering.gt => Ordering.gt
  | Ordering.eq, _ => Ordering.eq
  | _, Ordering.eq => Ordering.eq
  | Ordering.lt, Ordering.lt => Ordering.lt

/-- Aggregate threshold ordering for the free-initial-state value `max_i v_i` against `q`. -/
def freeInitialOrdering {n : ℕ} (ord : Fin n → Ordering) : Ordering :=
  (List.finRange n).foldl (fun acc i => maxOrdering acc (ord i)) Ordering.lt

private lemma foldl_maxOrdering_eq_lt {α : Type*} (l : List α) (f : α → Ordering) (init : Ordering) :
    l.foldl (fun acc x => maxOrdering acc (f x)) init = Ordering.lt ↔
      init = Ordering.lt ∧ ∀ x ∈ l, f x = Ordering.lt := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.mem_cons, forall_eq_or_imp]
    cases init <;> cases hfa : f a <;> simp [maxOrdering]

private lemma foldl_maxOrdering_eq_gt {α : Type*} (l : List α) (f : α → Ordering) (init : Ordering) :
    l.foldl (fun acc x => maxOrdering acc (f x)) init = Ordering.gt ↔
      init = Ordering.gt ∨ ∃ x ∈ l, f x = Ordering.gt := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    cases init <;> cases hfa : f a <;> simp [maxOrdering, hfa]

theorem freeInitialOrdering_eq_lt_iff {n : ℕ} (ord : Fin n → Ordering) :
    freeInitialOrdering ord = Ordering.lt ↔ ∀ i : Fin n, ord i = Ordering.lt := by
  unfold freeInitialOrdering
  rw [foldl_maxOrdering_eq_lt]
  simp

theorem freeInitialOrdering_eq_gt_iff {n : ℕ} (ord : Fin n → Ordering) :
    freeInitialOrdering ord = Ordering.gt ↔ ∃ i : Fin n, ord i = Ordering.gt := by
  unfold freeInitialOrdering
  rw [foldl_maxOrdering_eq_gt]
  simp

theorem freeInitialOrdering_eq_eq_iff {n : ℕ} (ord : Fin n → Ordering) :
    freeInitialOrdering ord = Ordering.eq ↔
      (∀ i : Fin n, ord i ≠ Ordering.gt) ∧ (∃ i : Fin n, ord i = Ordering.eq) := by
  constructor
  · intro heq
    have hnogt : ∀ i : Fin n, ord i ≠ Ordering.gt := by
      intro i hgt
      have := (freeInitialOrdering_eq_gt_iff ord).mpr ⟨i, hgt⟩
      rw [heq] at this; exact absurd this (by decide)
    have hnotalllt : ¬ ∀ i : Fin n, ord i = Ordering.lt := by
      intro hall
      have := (freeInitialOrdering_eq_lt_iff ord).mpr hall
      rw [heq] at this; exact absurd this (by decide)
    push Not at hnotalllt
    obtain ⟨i, hi⟩ := hnotalllt
    refine ⟨hnogt, i, ?_⟩
    cases h : ord i
    · exact absurd h hi
    · rfl
    · exact absurd h (hnogt i)
  · rintro ⟨hnogt, i, hi⟩
    cases h : freeInitialOrdering ord
    · have := (freeInitialOrdering_eq_lt_iff ord).mp h i
      rw [hi] at this; exact absurd this (by decide)
    · rfl
    · obtain ⟨j, hj⟩ := (freeInitialOrdering_eq_gt_iff ord).mp h
      exact absurd hj (hnogt j)

/-- **Free-Initial-State Saddle-Point Value Theorem (Paper Section 1)**:
For any rational-weight game `R` with `0 < n` states and optimal positional strategies `(s*, t*)`:
1. Despot caps every initial state `i` and every history-dependent Tribune strategy `τ` at `≤ freeInitialValue`;
2. There exists an optimal initial state `i* : Fin n` from which Tribune guarantees `≥ freeInitialValue`
   against every history-dependent Despot strategy `σ`. -/
theorem freeInitialValue_saddle {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)) (hn : 0 < n)
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy)
    (hD : ∀ (τ : TribuneHistoryStrategy R.toIntGame) (i : Fin n),
      ratHistoryPayoff R (DespotPolicy.toHistory s) τ i ≤
        stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ))
    (hT : ∀ (σ : DespotHistoryStrategy R.toIntGame) (i : Fin n),
      stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ) ≤
        ratHistoryPayoff R σ (TribunePolicy.toHistory t) i) :
    (∀ (i : Fin n) (τ : TribuneHistoryStrategy R.toIntGame),
      ratHistoryPayoff R (DespotPolicy.toHistory s) τ i ≤ freeInitialValue R hn s t) ∧
    (∃ i_star : Fin n, ∀ (σ : DespotHistoryStrategy R.toIntGame),
      freeInitialValue R hn s t ≤ ratHistoryPayoff R σ (TribunePolicy.toHistory t) i_star) := by
  refine ⟨fun i τ => le_trans (hD τ i) (by unfold freeInitialValue; exact Finset.le_sup' (fun j => stateRadius (R.toIntGame.roundMatrix s t) j / (R.commonDenom : ℝ)) (Finset.mem_univ i)), ?_⟩
  obtain ⟨i_star, _, hmax⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin n)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i => stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ))
  exact ⟨i_star, fun σ => by rw [freeInitialValue, hmax]; exact hT σ i_star⟩

/-- Exact correspondence between `freeInitialOrdering ord` and comparing `freeInitialValue` against `q`. -/
theorem freeInitialOrdering_correct {n m r : ℕ} (R : RatGame (Fin n) (Fin m) (Fin r)) (hn : 0 < n)
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy)
    (q : ℚ) (ord : Fin n → Ordering)
    (hord : ∀ i : Fin n,
      (ord i = Ordering.lt → stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ) < (q : ℝ)) ∧
      (ord i = Ordering.eq → stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ) = (q : ℝ)) ∧
      (ord i = Ordering.gt → (q : ℝ) < stateRadius (R.toIntGame.roundMatrix s t) i / (R.commonDenom : ℝ))) :
    (freeInitialOrdering ord = Ordering.lt → freeInitialValue R hn s t < (q : ℝ)) ∧
    (freeInitialOrdering ord = Ordering.eq → freeInitialValue R hn s t = (q : ℝ)) ∧
    (freeInitialOrdering ord = Ordering.gt → (q : ℝ) < freeInitialValue R hn s t) := by
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hall := (freeInitialOrdering_eq_lt_iff ord).mp hlt
    unfold freeInitialValue
    exact (Finset.sup'_lt_iff _).mpr fun i _ => (hord i).1 (hall i)
  · obtain ⟨hnogt, i0, hi0⟩ := (freeInitialOrdering_eq_eq_iff ord).mp heq
    unfold freeInitialValue
    apply le_antisymm
    · exact (Finset.sup'_le_iff _ _).mpr fun i _ => by
        cases h : ord i
        · exact le_of_lt ((hord i).1 h)
        · exact le_of_eq ((hord i).2.1 h)
        · exact absurd h (hnogt i)
    · rw [← (hord i0).2.1 hi0]
      exact Finset.le_sup' (fun j => stateRadius (R.toIntGame.roundMatrix s t) j / (R.commonDenom : ℝ)) (Finset.mem_univ i0)
  · obtain ⟨i0, hi0⟩ := (freeInitialOrdering_eq_gt_iff ord).mp hgt
    unfold freeInitialValue
    exact lt_of_lt_of_le ((hord i0).2.2 hi0)
      (Finset.le_sup' (fun j => stateRadius (R.toIntGame.roundMatrix s t) j / (R.commonDenom : ℝ)) (Finset.mem_univ i0))

/-- Bit-level maximum of two `encodeOrdering` values (`encodeNat 0 / 1 / 2`). -/
def maxOrderingBits (a b : List Bool) : List Bool :=
  let w : List Bool := [true, true]
  let av := padFalse w (decodePrefixNatVal a)
  let bv := padFalse w (decodePrefixNatVal b)
  encodeNatFromBin (maxBits w av bv)

private lemma encodeNat_small_length_le (k : ℕ) (hk : k < 4) :
    (EntropyGames.encodeNat k).length ≤ 6 := by
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    simp [EntropyGames.encodeNat, EntropyGames.encodeNatBits]

private lemma maxOrderingBits_length_le (a b : List Bool) :
    (maxOrderingBits a b).length ≤ 6 := by
  unfold maxOrderingBits
  rw [encodeNatFromBin_eq]
  apply encodeNat_small_length_le
  have hlt := binVal_lt_two_pow (maxBits [true, true]
    (padFalse [true, true] (decodePrefixNatVal a))
    (padFalse [true, true] (decodePrefixNatVal b)))
  rw [maxBits_length] at hlt
  simpa using hlt

theorem maxOrderingBits_bitPoly {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => maxOrderingBits (a v) (b v)) := by
  unfold maxOrderingBits
  have hw := BitPoly.const (m := m) [true, true]
  have hav := BitPoly.padFalse hw (BitPoly.decodePrefixNatVal ha)
  have hbv := BitPoly.padFalse hw (BitPoly.decodePrefixNatVal hb)
  exact BitPoly.encodeNatFromBin (maxBits_bitPoly hw hav hbv)

private def ordNat : Ordering → ℕ
  | Ordering.lt => 0
  | Ordering.eq => 1
  | Ordering.gt => 2

private lemma encodeOrdering_eq_encodeNat (o : Ordering) :
    BitPolyThreshold.encodeOrdering o = EntropyGames.encodeNat (ordNat o) := by
  cases o <;> rfl

private lemma ordNat_maxOrdering (o1 o2 : Ordering) :
    ordNat (maxOrdering o1 o2) = max (ordNat o1) (ordNat o2) := by
  cases o1 <;> cases o2 <;> rfl

theorem maxOrderingBits_eq (o1 o2 : Ordering) :
    maxOrderingBits (BitPolyThreshold.encodeOrdering o1) (BitPolyThreshold.encodeOrdering o2) =
      BitPolyThreshold.encodeOrdering (maxOrdering o1 o2) := by
  unfold maxOrderingBits
  rw [encodeNatFromBin_eq, encodeOrdering_eq_encodeNat o1, encodeOrdering_eq_encodeNat o2,
    encodeOrdering_eq_encodeNat (maxOrdering o1 o2), ordNat_maxOrdering]
  have h1 : decodePrefixNatVal (EntropyGames.encodeNat (ordNat o1)) = natToBin (ordNat o1) := by
    have := decodePrefixNatVal_encodeNat_append (ordNat o1) []
    simpa using this
  have h2 : decodePrefixNatVal (EntropyGames.encodeNat (ordNat o2)) = natToBin (ordNat o2) := by
    have := decodePrefixNatVal_encodeNat_append (ordNat o2) []
    simpa using this
  have hlt1 : ordNat o1 < 2 ^ ([true, true] : List Bool).length := by cases o1 <;> simp [ordNat]
  have hlt2 : ordNat o2 < 2 ^ ([true, true] : List Bool).length := by cases o2 <;> simp [ordNat]
  rw [maxBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)),
    h1, h2,
    padFalse_val_of_lt (by rw [binVal_natToBin]; exact hlt1),
    padFalse_val_of_lt (by rw [binVal_natToBin]; exact hlt2),
    binVal_natToBin, binVal_natToBin]

/-- Bit-level free-initial-state threshold decision `encodeOrdering (freeInitialOrdering ord)`. -/
def freeInitialThresholdBits (xs : List Bool) : List Bool :=
  fixedLoop (fun i_u acc => maxOrderingBits acc (stateThresholdBits xs i_u))
    (BitPolyThreshold.encodeOrdering Ordering.lt) (parseN_u xs)

theorem freeInitialThresholdBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => freeInitialThresholdBits (v 0)) := by
  unfold freeInitialThresholdBits
  refine (BitPoly.fixedLoop 6 1
    (clock := fun v : Fin 1 → List Bool => parseN_u (v 0))
    (init := fun _ : Fin 1 → List Bool => BitPolyThreshold.encodeOrdering Ordering.lt)
    (step := fun u : Fin 3 → List Bool => maxOrderingBits (u 1) (stateThresholdBits (u 2) (u 0)))
    (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.const _)
    (maxOrderingBits_bitPoly (BitPoly.proj 1)
      (stateThresholdOnIntBits_bitPoly (BitPoly.proj 2)
        (scaleRatToIntBundledBits_bitPoly (BitPoly.proj 2)) (BitPoly.proj 0)))
    (fun c v => by
      cases c with
      | nil =>
        have h1 : 6 ≤ 6 * (([] : List Bool).length + tupleLen v + 1) ^ 1 := by simp
        exact le_trans (encodeNat_small_length_le 0 (by omega)) h1
      | cons hd cs =>
        have h1 : 6 ≤ 6 * ((hd :: cs).length + tupleLen v + 1) ^ 1 := by simp
        exact le_trans (maxOrderingBits_length_le _ _) h1)).of_eq fun _ => rfl

/-- Complete bit-level rational-weight solver outputting per-state solutions + per-state threshold
decisions + free-initial-state threshold decision `encodeOrdering (freeInitialOrdering ord)`. -/
def ratEntropyGameFullWithFreeBits (xs : List Bool) : List Bool :=
  ratEntropyGameSolverBits xs ++ freeInitialThresholdBits xs

theorem ratEntropyGameFullWithFreeBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => ratEntropyGameFullWithFreeBits (v 0)) :=
  BitPoly.append ratEntropyGameSolverBits_bitPoly freeInitialThresholdBits_bitPoly

theorem freeInitialThresholdBits_correct (inp : BundledRatOracleInput)
    (hval : ValidContractionAnswer inp.game.toIntGame inp.oracleVec) :
    let sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
    let Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
    let ord : Fin inp.n → Ordering := fun i =>
      compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
        ((inp.game.commonDenom : ℚ) * inp.threshold)
    freeInitialThresholdBits (encodeBundledRatOracleInput inp) =
      BitPolyThreshold.encodeOrdering (freeInitialOrdering ord) := by
  dsimp only
  set xs := encodeBundledRatOracleInput inp
  set sol := solveIntGameFast inp.game.toIntGame inp.oracleVec
  set Mmat := inp.game.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
  set ord : Fin inp.n → Ordering := fun i =>
    compareStateRadiusRat Mmat i (canonicalRowBound inp.game.toIntGame)
      ((inp.game.commonDenom : ℚ) * inp.threshold)
  have hn : (parseN_u xs).length = inp.n := (parseBundledRat_streams inp).1
  have hloop : ∀ (c : List Bool) (hc : c.length ≤ inp.n),
      fixedLoop (fun i_u acc => maxOrderingBits acc (stateThresholdBits xs i_u))
        (BitPolyThreshold.encodeOrdering Ordering.lt) c =
        BitPolyThreshold.encodeOrdering
          (((List.finRange inp.n).take c.length).foldl (fun acc i => maxOrdering acc (ord i)) Ordering.lt) := by
    intro c
    induction c with
    | nil => intro _; simp [fixedLoop]
    | cons _ cs ih =>
      intro hc
      have hlt : cs.length < inp.n := by simp at hc; omega
      have htake : (List.finRange inp.n).take (cs.length + 1) =
          (List.finRange inp.n).take cs.length ++ [⟨cs.length, hlt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt]), Option.toList_some]
        simp [List.getElem_finRange]
      simp only [fixedLoop, List.length_cons, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [ih (Nat.le_of_lt hlt), stateThresholdBits_eq inp hval cs hlt, maxOrderingBits_eq]
  unfold freeInitialThresholdBits
  rw [hloop (parseN_u xs) (le_of_eq hn), hn, List.take_of_length_le (by simp)]
  rfl

/-- **Ultimate Rational-Weight One-Call Fearnley Reduction on `Turing.FinTM2` (Simultaneous Bit-Time & Peak Stack Space)**:
Pairs BOTH concrete finite-alphabet `Turing.FinTM2` machines directly on **raw rational-weight games** `R`,
including the **free-initial-state** saddle-point value `max_i v_i` and its exact threshold decision:
1. **Rescaled `[0, 1]^n` Contraction & Polynomial Fearnley Mesh**: for any rational-weight game `R`,
   `rescaledDiscounted R.toIntGame` maps `[0, 1]^n → [0, 1]^n`, contracts by `1 - δ`, has polynomial
   Fearnley mesh `fearnleyMeshK R.toIntGame ≤ 68 * (|R.toIntGame| + 1)^3`, and rescales any approximate
   fixed point `z` to `ValidContractionAnswer R.toIntGame (B · z)`.
2. **Pre-Oracle Rational-Weight `Turing.FinTM2` Evaluator `M_eval`**: takes a raw `RatOracleQueryInput`
   (rational game `R`, query `z ∈ [0, 1]^n`, unary precision `q`) and outputs dyadic approximations to
   `rescaledDiscounted R.toIntGame z` within `2^{-q}` in simultaneous polynomial bit-time & peak stack space.
3. **Post-Oracle Rational-Weight `Turing.FinTM2` Solver `M_solve`**: takes a raw `BundledRatOracleInput`
   (rational game `R`, valid oracle vector, rational threshold `q`) and outputs in simultaneous polynomial
   bit-time & peak stack space:
   - optimal positional strategies `(s*, t*)` against ALL history-dependent opponents for every fixed initial state,
   - certified monic integer value polynomials `p_i(x)` of degree `≤ n` for `K · v_i`,
   - exact per-state rational threshold decisions (`v_i ⋚ q`), and
   - (when `0 < n`) the exact free-initial-state saddle-point value `max_i v_i` and its bit-level threshold
     decision (`max_i v_i ⋚ q`). -/
theorem entropy_games_rat_fearnley_reduction_finTM2_time_space :
    ∃ (M_eval M_solve : FiniteAlphabetMachine) (C D : ℕ),
      -- (1) Rescaled `[0, 1]^n` contraction & polynomial Fearnley mesh on `R.toIntGame`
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
      -- (2) Pre-oracle rational-weight `Turing.FinTM2` dyadic evaluator `M_eval`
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
      -- (3) Post-oracle rational-weight + fixed & free initial-state threshold `Turing.FinTM2` solver `M_solve`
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
            (inp.threshold : ℝ) < freeInitialValue inp.game hn sol.despotPolicy sol.tribunePolicy))) := by
  obtain ⟨M_eval, C1, D1, hEval⟩ := rat_discounted_oracle_eval_finTM2_time_space_unconditional
  obtain ⟨M_solve, C2, D2, hTM2⟩ :=
    BitStackTM.bitPoly_soundness_time_space ratEntropyGameFullWithFreeBits_bitPoly
  obtain ⟨_, _, _, hRat⟩ := entropy_games_rat_finTM2_time_space_unconditional
  refine ⟨M_eval, M_solve, max C1 C2, max D1 D2, ?_, ?_, ?_⟩
  · intro n m r R
    exact ⟨fun z hz => rescaledDiscounted_mem_unitBox R.toIntGame z hz,
      fun z₁ z₂ d hd hdist i => rescaledDiscounted_contraction R.toIntGame z₁ z₂ d hd hdist i,
      fearnleyMeshK_poly R.toIntGame,
      fearnleyMeshK_sufficient R.toIntGame,
      fun z hz hres => rescaled_approx_fixedPoint_implies_valid R.toIntGame z
        (fun i => ⟨by exact_mod_cast (hz i).1, by exact_mod_cast (hz i).2⟩) hres⟩
  · intro inp hz
    obtain ⟨⟨hrun⟩, herr⟩ := hEval inp hz
    have hle : C1 * ((encodeRatOracleQueryInput inp).length + 1) ^ D1 ≤
        max C1 C2 * ((encodeRatOracleQueryInput inp).length + 1) ^ max D1 D2 :=
      Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    exact ⟨⟨tm2OutputsInTimeSpace_mono hrun hle hle⟩, herr⟩
  · intro inp hval
    obtain ⟨_, hopt, hpoly, hord⟩ := hRat inp hval
    have hrun := hTM2 (encodeBundledRatOracleInput inp)
      (max C1 C2 * ((encodeBundledRatOracleInput inp).length + 1) ^ max D1 D2)
      (max C1 C2 * ((encodeBundledRatOracleInput inp).length + 1) ^ max D1 D2)
      (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      (Nat.mul_le_mul (le_max_right _ _)
        (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
    have heq : ratEntropyGameFullWithFreeBits (![encodeBundledRatOracleInput inp] 0) =
        encodeRatFullSolution (solveIntGameFast inp.game.toIntGame inp.oracleVec)
          (fun i => compareStateRadiusRat
            (inp.game.toIntGame.roundMatrix
              (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
              (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy)
            i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold)) ++
        BitPolyThreshold.encodeOrdering (freeInitialOrdering
          (fun i => compareStateRadiusRat
            (inp.game.toIntGame.roundMatrix
              (solveIntGameFast inp.game.toIntGame inp.oracleVec).despotPolicy
              (solveIntGameFast inp.game.toIntGame inp.oracleVec).tribunePolicy)
            i (canonicalRowBound inp.game.toIntGame)
            ((inp.game.commonDenom : ℚ) * inp.threshold))) := by
      change ratEntropyGameSolverBits (encodeBundledRatOracleInput inp) ++
        freeInitialThresholdBits (encodeBundledRatOracleInput inp) = _
      rw [ratEntropyGameSolverBits_correct inp hval, freeInitialThresholdBits_correct inp hval]
    rw [heq] at hrun
    refine ⟨hrun, hopt, hpoly, hord, fun hn => ?_⟩
    obtain ⟨hfreeD, hfreeT⟩ := freeInitialValue_saddle inp.game hn _ _ hopt.1 hopt.2
    obtain ⟨hflt, hfeq, hfgt⟩ := freeInitialOrdering_correct inp.game hn _ _ inp.threshold _ hord
    exact ⟨hfreeD, hfreeT, hflt, hfeq, hfgt⟩

end BitPolyOracleEval
end TM2
end EntropyGames
