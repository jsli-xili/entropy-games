import EntropyGames.MainTheorems
import EntropyGames.MatrixRadiusLaws
import EntropyGames.EigenvalueSeparation
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Real.Sqrt

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- For nonnegative `x` and `0 < δ ≤ 1`, every action score is nonnegative. -/
theorem actionScore_nonneg {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (δ : ℝ) (p : P)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ G.actionScore x δ p := by
  unfold Game.actionScore
  apply mul_nonneg (le_of_lt hd)
  apply Real.log_nonneg
  have h1 : (1 : ℝ) ≤ ∑ j : D, (G.weight p j : ℝ) := by
    have hpos : 1 ≤ ∑ j : D, G.weight p j := G.weight_pos p
    exact_mod_cast hpos
  calc (1 : ℝ) ≤ ∑ j : D, (G.weight p j : ℝ) := h1
    _ = ∑ j : D, (G.weight p j : ℝ) * 1 := by simp
    _ ≤ ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Real.one_le_exp (div_nonneg (mul_nonneg (by linarith) (hx j)) (le_of_lt hd))

/-- For `x ≤ B`, `Real.log W ≤ B`, `0 < δ ≤ 1`, and row sums `≤ W`,
every action score is at most `B`. -/
theorem actionScore_le {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (B W δ : ℝ) (p : P)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hx : ∀ j, x j ≤ B) (hM : (∑ j : D, (G.weight p j : ℝ)) ≤ W) :
    G.actionScore x δ p ≤ B := by
  unfold Game.actionScore
  have hsum_pos : 0 < ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ) := by
    have h1 : (1 : ℝ) ≤ ∑ j : D, (G.weight p j : ℝ) := by
      exact_mod_cast (G.weight_pos p : 1 ≤ ∑ j : D, G.weight p j)
    have hne : ∃ j : D, 0 < G.weight p j := by
      by_contra! h
      have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
      have hp := G.weight_pos p
      simp [hz] at hp
    obtain ⟨j₀, hj₀⟩ := hne
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (G.weight p j : ℝ) *
      Real.exp ((1 - δ) * x j / δ))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ j₀))
    exact mul_pos (Nat.cast_pos.mpr hj₀) (Real.exp_pos _)
  have hsum_le : ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ) ≤
      W * Real.exp ((1 - δ) * B / δ) := by
    calc ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ)
        ≤ ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * B / δ) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hx j) (by linarith)) (le_of_lt hd)
      _ = (∑ j : D, (G.weight p j : ℝ)) * Real.exp ((1 - δ) * B / δ) := by
          rw [← Finset.sum_mul]
      _ ≤ W * Real.exp ((1 - δ) * B / δ) :=
          mul_le_mul_of_nonneg_right hM (le_of_lt (Real.exp_pos _))
  have hlog : Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ)) ≤
      Real.log W + (1 - δ) * B / δ := by
    calc Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ))
        ≤ Real.log (W * Real.exp ((1 - δ) * B / δ)) :=
          Real.log_le_log hsum_pos hsum_le
      _ = Real.log W + Real.log (Real.exp ((1 - δ) * B / δ)) :=
          Real.log_mul (by linarith) (ne_of_gt (Real.exp_pos _))
      _ = Real.log W + (1 - δ) * B / δ := by rw [Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hd)
  have hsimp : δ * (Real.log W + (1 - δ) * B / δ) = δ * Real.log W + (1 - δ) * B := by
    field_simp [ne_of_gt hd]
  rw [hsimp] at hmul
  nlinarith

private lemma actionScore_sub_le {D T P : Type*} [Fintype D]
    (G : Game D T P) (x y : D → ℝ) (δ M : ℝ) (p : P)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hxy : ∀ j, x j - y j ≤ M) :
    G.actionScore x δ p - G.actionScore y δ p ≤ (1 - δ) * M := by
  unfold Game.actionScore
  have hpos_y : 0 < ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ) := by
    have hne : ∃ j : D, 0 < G.weight p j := by
      by_contra! h
      have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
      have hp := G.weight_pos p
      simp [hz] at hp
    obtain ⟨j₀, hj₀⟩ := hne
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (G.weight p j : ℝ) *
      Real.exp ((1 - δ) * y j / δ))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ j₀))
    exact mul_pos (Nat.cast_pos.mpr hj₀) (Real.exp_pos _)
  have hpos_x : 0 < ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ) := by
    have hne : ∃ j : D, 0 < G.weight p j := by
      by_contra! h
      have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
      have hp := G.weight_pos p
      simp [hz] at hp
    obtain ⟨j₀, hj₀⟩ := hne
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (G.weight p j : ℝ) *
      Real.exp ((1 - δ) * x j / δ))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ j₀))
    exact mul_pos (Nat.cast_pos.mpr hj₀) (Real.exp_pos _)
  have hsum : ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ) ≤
      Real.exp ((1 - δ) * M / δ) *
      ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hmul_eq : Real.exp ((1 - δ) * M / δ) *
        ((G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ)) =
        (G.weight p j : ℝ) * Real.exp ((1 - δ) * (y j + M) / δ) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hmul_eq]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith [hxy j]) (by linarith)) (le_of_lt hd)
  have hlog : Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ)) ≤
      (1 - δ) * M / δ +
      Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ)) := by
    calc Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ))
        ≤ Real.log (Real.exp ((1 - δ) * M / δ) *
            ∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ)) :=
          Real.log_le_log hpos_x hsum
      _ = (1 - δ) * M / δ +
            Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ)) := by
          rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hpos_y), Real.log_exp]
  have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hd)
  have hsimp : δ * ((1 - δ) * M / δ +
      Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ))) =
      (1 - δ) * M +
      δ * Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * y j / δ)) := by
    field_simp [ne_of_gt hd]
  rw [hsimp] at hmul
  linarith

/-- Each action score is `(1 - δ)`-Lipschitz in the `ℓ∞` norm. -/
theorem actionScore_lipschitz {D T P : Type*} [Fintype D]
    (G : Game D T P) (x y : D → ℝ) (δ M : ℝ) (p : P)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hxy : ∀ j, |x j - y j| ≤ M) :
    |G.actionScore x δ p - G.actionScore y δ p| ≤ (1 - δ) * M := by
  apply abs_le.mpr
  constructor
  · have h := actionScore_sub_le G y x δ M p hd hd1 (fun j => by
      have := (abs_le.mp (hxy j)).1; linarith)
    linarith
  · exact actionScore_sub_le G x y δ M p hd hd1 (fun j => (abs_le.mp (hxy j)).2)

/-- The discounted Bellman operator `G.discounted` maps `[0, B]^D` into `[0, B]^D`. -/
theorem discounted_mem_box {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W) :
    ∀ i, 0 ≤ G.discounted x δ i ∧ G.discounted x δ i ≤ B := by
  intro i
  unfold Game.discounted GreedyPair.value
  exact ⟨actionScore_nonneg G x δ _ hd hd1 (fun j => (hx j).1),
    actionScore_le G x B W δ _ hW hB hd hd1 (fun j => (hx j).2) (hM _)⟩

/-- The discounted Bellman operator `G.discounted` is a `(1 - δ)`-contraction in `ℓ∞`. -/
theorem discounted_lipschitz {D T P : Type*} [Fintype D]
    (G : Game D T P) (x y : D → ℝ) (δ M : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hxy : ∀ j, |x j - y j| ≤ M) :
    ∀ i, |G.discounted x δ i - G.discounted y δ i| ≤ (1 - δ) * M := by
  intro i
  unfold Game.discounted
  exact greedyValueError
    (Classical.choice (greedy_exists G (G.actionScore x δ)))
    (Classical.choice (greedy_exists G (G.actionScore y δ)))
    ((1 - δ) * M)
    (fun p => actionScore_lipschitz G x y δ M p hd hd1 hxy) i

/-- Banach fixed-point existence and uniqueness for the discounted Bellman operator
`G.discounted · δ` on the closed box `[0, B]^D`. -/
theorem exists_unique_discounted_fixedPoint {D T P : Type*} [Fintype D]
    (G : Game D T P) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W) :
    ∃! x : D → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ B) ∧ (∀ i, G.discounted x δ i = x i) := by
  let S : Set (D → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ B}
  have hS_closed : IsClosed S := by
    have h1 : S = ⋂ i : D, {x : D → ℝ | 0 ≤ x i ∧ x i ≤ B} := by
      ext x; simp [S]
    rw [h1]
    apply isClosed_iInter
    intro i
    exact (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have : CompleteSpace S := hS_closed.completeSpace_coe
  let K : NNReal := ⟨1 - δ, by linarith⟩
  have hK : K < 1 := by
    change (1 - δ : ℝ) < 1
    linarith
  let f : S → S := fun x =>
    ⟨fun i => G.discounted x.val δ i, discounted_mem_box G x.val B W δ hW hB hd hd1 x.property hM⟩
  have hf_lip : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x).val (f y).val ≤ (1 - δ) * dist x.val y.val
    rw [dist_pi_le_iff (mul_nonneg (by linarith) dist_nonneg)]
    intro i
    rw [Real.dist_eq]
    exact discounted_lipschitz G x.val y.val δ (dist x.val y.val) hd hd1
      (fun j => by rw [← Real.dist_eq]; exact dist_le_pi_dist x.val y.val j) i
  have hf_contr : ContractingWith K f := ⟨hK, hf_lip⟩
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  let x0 : S := ⟨fun _ => 0, fun _ => ⟨le_rfl, hB0⟩⟩
  have hne : edist x0 (f x0) ≠ ⊤ := edist_ne_top x0 (f x0)
  obtain ⟨xstar, hxstar_fp, _, _⟩ := hf_contr.exists_fixedPoint x0 hne
  refine ⟨xstar.val, ⟨xstar.property, fun i => congr_fun (congr_arg Subtype.val hxstar_fp) i⟩, ?_⟩
  intro y ⟨hy_box, hy_fp⟩
  let yS : S := ⟨y, hy_box⟩
  have hyS_fp : Function.IsFixedPt f yS := by
    apply Subtype.ext
    funext i
    exact hy_fp i
  have : Nonempty S := ⟨x0⟩
  have heq : yS = xstar := (hf_contr.fixedPoint_unique hyS_fp).trans (hf_contr.fixedPoint_unique hxstar_fp).symm
  exact congr_arg Subtype.val heq

/-- Value iteration for the discounted Bellman operator starting from the zero vector. -/
noncomputable def Game.valueIter {D T P : Type*} [Fintype D]
    (G : Game D T P) (δ : ℝ) : ℕ → D → ℝ
  | 0 => fun _ => 0
  | m + 1 => fun i => G.discounted (G.valueIter δ m) δ i

/-- Every iterate of value iteration stays in `[0, B]^D`. -/
theorem valueIter_mem_box {D T P : Type*} [Fintype D]
    (G : Game D T P) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W) (m : ℕ) :
    ∀ i, 0 ≤ G.valueIter δ m i ∧ G.valueIter δ m i ≤ B := by
  induction m with
  | zero =>
    intro i
    exact ⟨le_rfl, (Real.log_nonneg hW).trans hB⟩
  | succ m ih =>
    exact discounted_mem_box G (G.valueIter δ m) B W δ hW hB hd hd1 ih hM

/-- The Bellman residual after `m` steps of value iteration decays geometrically as `(1 - δ)^m * B`. -/
theorem valueIter_residual_le {D T P : Type*} [Fintype D]
    (G : Game D T P) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W) (m : ℕ) :
    ∀ i, |G.discounted (G.valueIter δ m) δ i - G.valueIter δ m i| ≤ (1 - δ) ^ m * B := by
  induction m with
  | zero =>
    intro i
    have hbox := valueIter_mem_box G B W δ hW hB hd hd1 hM 1 i
    change |G.valueIter δ 1 i - 0| ≤ (1 - δ) ^ 0 * B
    rw [sub_zero, pow_zero, one_mul, abs_of_nonneg hbox.1]
    exact hbox.2
  | succ m ih =>
    intro i
    have hlip := discounted_lipschitz G (G.valueIter δ (m + 1)) (G.valueIter δ m)
      δ ((1 - δ) ^ m * B) hd hd1 ih i
    calc |G.discounted (G.valueIter δ (m + 1)) δ i - G.valueIter δ (m + 1) i|
        = |G.discounted (G.valueIter δ (m + 1)) δ i - G.discounted (G.valueIter δ m) δ i| := rfl
      _ ≤ (1 - δ) * ((1 - δ) ^ m * B) := hlip
      _ = (1 - δ) ^ (m + 1) * B := by ring

/-- Value iteration reaches residual `≤ δ^2 / 2` in finitely many steps. -/
theorem exists_valueIter_approx_fixedPoint {D T P : Type*} [Fintype D]
    (G : Game D T P) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W) :
    ∃ m : ℕ, ∀ i, |G.discounted (G.valueIter δ m) δ i - G.valueIter δ m i| ≤ δ ^ 2 / 2 := by
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  by_cases hBz : B = 0
  · refine ⟨0, fun i => ?_⟩
    have h := valueIter_residual_le G B W δ hW hB hd hd1 hM 0 i
    rw [hBz, mul_zero] at h
    exact h.trans (by positivity)
  · have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBz)
    have hε : 0 < (δ ^ 2 / 2) / B := by positivity
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 - δ : ℝ) < 1 by linarith)
    refine ⟨m, fun i => (valueIter_residual_le G B W δ hW hB hd hd1 hM m i).trans ?_⟩
    exact le_of_lt ((lt_div_iff₀ hBpos).mp hm)

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt ht)]
    rw [Real.log_pow]; norm_num
  linarith

/-- Explicit dyadic discount parameter `δ = 2^(-k)` (with `k ≥ 2`) exists making
`2 * spectralError n B W δ < separationGap n W`, eliminating the `hsmall` premise. -/
theorem exists_dyadic_discount (n : ℕ) (B W : ℝ) (hW : 1 ≤ W) (hB : Real.log W ≤ B) :
    ∃ k : ℕ, 2 ≤ k ∧
      let δ : ℝ := (2 : ℝ)⁻¹ ^ k
      0 < δ ∧ δ ≤ 1 / 4 ∧
      2 * spectralError n B W δ < separationGap n W := by
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  have hgap_pos : 0 < separationGap n W := by
    unfold separationGap
    have h2W : 0 < 2 * W := by linarith
    positivity
  let C : ℝ := 4 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ 4 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) := by positivity
    linarith
  have htarget_pos : 0 < (separationGap n W / C) ^ 2 := by positivity
  obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one htarget_pos (show ((2 : ℝ)⁻¹ : ℝ) < 1 by norm_num)
  let k : ℕ := max 2 k0
  refine ⟨k, le_max_left 2 k0, ?_⟩
  dsimp only
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hd_pos : 0 < δ := by positivity
  have hd_le_quarter : δ ≤ 1 / 4 := by
    calc δ = (2 : ℝ)⁻¹ ^ k := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left 2 k0)
      _ = 1 / 4 := by norm_num
  have hd_lt_target : δ < (separationGap n W / C) ^ 2 := by
    have hle : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right 2 k0)
    exact lt_of_le_of_lt hle hk0
  have hsqrt_lt : Real.sqrt δ < separationGap n W / C := by
    have := Real.sqrt_lt_sqrt (le_of_lt hd_pos) hd_lt_target
    rwa [Real.sqrt_sq (by positivity)] at this
  have hd_le_sqrt : δ ≤ Real.sqrt δ := by
    have h1 : δ ≤ 1 := by linarith
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
      _ ≤ Real.sqrt δ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt h1
      _ = Real.sqrt δ := mul_one _
  have hlog_bound : δ * Real.log (4 * W / δ) ≤ 4 * Real.sqrt W * Real.sqrt δ := by
    have harg : 0 < 4 * W / δ := by positivity
    have h1 := log_le_two_mul_sqrt harg
    have h2 : Real.sqrt (4 * W / δ) = 2 * Real.sqrt W / Real.sqrt δ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
    have hsimp : δ * (2 * (2 * Real.sqrt W / Real.sqrt δ)) = 4 * Real.sqrt W * Real.sqrt δ := by
      have hne : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp [hne]
      rw [Real.sq_sqrt (le_of_lt hd_pos)]
      ring
    linarith
  have h2E_le : 2 * spectralError n B W δ ≤ C * Real.sqrt δ := by
    unfold spectralError
    have h1 : 2 * (2 * (n : ℝ) * δ * (B + Real.log (4 * W / δ) + 2)) =
        4 * (n : ℝ) * ((B + 2) * δ + δ * Real.log (4 * W / δ)) := by ring
    rw [h1]
    have h2 : (B + 2) * δ + δ * Real.log (4 * W / δ) ≤
        (B + 2 + 4 * Real.sqrt W) * Real.sqrt δ := by
      have ha : (B + 2) * δ ≤ (B + 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left hd_le_sqrt (by linarith)
      linarith
    have h3 : 4 * (n : ℝ) * ((B + 2) * δ + δ * Real.log (4 * W / δ)) ≤
        4 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) * Real.sqrt δ := by
      have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity)
      linarith
    have h4 : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
    dsimp only [C]
    nlinarith
  refine ⟨hd_pos, hd_le_quarter, ?_⟩
  calc 2 * spectralError n B W δ ≤ C * Real.sqrt δ := h2E_le
    _ < C * (separationGap n W / C) := mul_lt_mul_of_pos_left hsqrt_lt hC_pos
    _ = separationGap n W := mul_div_cancel₀ _ (ne_of_gt hC_pos)

/-- Unconditional Lemma 2 (spectral comparison): eliminates the `RadiusLaws I` premise. -/
theorem spectral_comparison_unconditional {I : Type*} [Fintype I]
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ i, 1 ≤ (∑ j : I, (M i j : ℝ)) ∧ (∑ j : I, (M i j : ℝ)) ≤ W) :
    ((∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) →
      ∀ i, Real.log (stateRadius M i) ≤ x i + spectralError (Fintype.card I) B W δ) ∧
    ((∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) →
      ∀ i, x i - spectralError (Fintype.card I) B W δ ≤ Real.log (stateRadius M i)) :=
  spectral_comparison (radiusLaws_inst I) M x B W δ hW hB hd hd' hx hM

/-- Unconditional strategy recovery from an approximate fixed point and approximate
action scores: eliminates both `RadiusLaws D` and `hsep`. -/
theorem optimal_positional_from_approx_unconditional {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (B W δ : ℝ) (ca : P → ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (he : ∀ p, |G.actionScore x δ p - ca p| ≤ δ ^ 2 / 4)
    (hf : ∀ i, |G.discounted x δ i - x i| ≤ δ ^ 2 / 2)
    (hsmall : 2 * spectralError (Fintype.card D) B W δ < separationGap (Fintype.card D) W) :
    ∃ (s : G.DespotPolicy) (t : G.TribunePolicy),
      (∀ t' i, G.logPayoff s t' i ≤ G.logPayoff s t i) ∧
      (∀ s' i, G.logPayoff s t i ≤ G.logPayoff s' t i) :=
  optimal_positional_from_approx G (radiusLaws_inst D) x B W δ ca hW hB hd hd' hx hM he hf hsmall
    (game_logPayoff_separation G W hW hM)

/-- Completely unconditional existence of simultaneously optimal positional strategies
for every finite entropy game (with zero external mathematical premises). -/
theorem exists_optimal_positional_strategies {D T P : Type*} [Fintype D] [Fintype P]
    (G : Game D T P) :
    ∃ (s : G.DespotPolicy) (t : G.TribunePolicy),
      (∀ t' i, G.logPayoff s t' i ≤ G.logPayoff s t i) ∧
      (∀ s' i, G.logPayoff s t i ≤ G.logPayoff s' t i) := by
  let W : ℝ := max 1 (∑ p : P, ∑ j : D, (G.weight p j : ℝ))
  have hW : 1 ≤ W := le_max_left _ _
  have hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W := by
    intro p
    refine le_trans ?_ (le_max_right 1 _)
    exact Finset.single_le_sum (f := fun q => ∑ j : D, (G.weight q j : ℝ))
      (fun q _ => Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)) (Finset.mem_univ p)
  let B : ℝ := Real.log W
  obtain ⟨k, _, hd_pos, hd_quarter, hsmall⟩ :=
    exists_dyadic_discount (Fintype.card D) B W hW le_rfl
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hd1 : δ ≤ 1 := by linarith
  obtain ⟨m, hm⟩ := exists_valueIter_approx_fixedPoint G B W δ hW le_rfl hd_pos hd1 hM
  let x := G.valueIter δ m
  have hx := valueIter_mem_box G B W δ hW le_rfl hd_pos hd1 hM m
  exact optimal_positional_from_approx_unconditional G x B W δ (G.actionScore x δ)
    hW le_rfl hd_pos hd_quarter hx hM
    (fun p => by rw [sub_self, abs_zero]; positivity)
    hm hsmall

end EntropyGames
