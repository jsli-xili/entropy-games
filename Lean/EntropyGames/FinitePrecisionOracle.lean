import EntropyGames.DiscountedOperator
import EntropyGames.PayoffSemantics

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- For `1 ≤ W`, `Real.log W ≤ B`, and dyadic `δ = 2^(-k)`,
`Real.log (4 * W / δ) ≤ B + k + 2`. -/
theorem log_four_mul_W_div_dyadic_le (W B : ℝ) (k : ℕ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) :
    Real.log (4 * W / (2 : ℝ)⁻¹ ^ k) ≤ B + (k : ℝ) + 2 := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog4 : Real.log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
    linarith
  have hd_pos : 0 < (2 : ℝ)⁻¹ ^ k := by positivity
  rw [Real.log_div (by positivity) (ne_of_gt hd_pos),
    Real.log_mul (by norm_num) (by linarith),
    Real.log_pow, Real.log_inv]
  have hk : (k : ℝ) * Real.log 2 ≤ (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
    linarith
  linarith

/-- The paper's explicit rational test `4 n 2^(-k) (2B + k + 4) < separationGap n W`
implies `2 * spectralError n B W (2^(-k)) < separationGap n W`. -/
theorem rational_dyadic_test_implies_hsmall (n k : ℕ) (B W : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (htest : 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) < separationGap n W) :
    2 * spectralError n B W ((2 : ℝ)⁻¹ ^ k) < separationGap n W := by
  have hlog := log_four_mul_W_div_dyadic_le W B k hW hB
  unfold spectralError
  have hfac : 0 ≤ 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k := by positivity
  have hle : 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (B + Real.log (4 * W / (2 : ℝ)⁻¹ ^ k) + 2) ≤
      4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) := by
    apply mul_le_mul_of_nonneg_left _ hfac
    linarith
  linarith

/-- The natural logarithm is `1`-Lipschitz on `[1, ∞)`. -/
theorem log_lipschitz_on_ge_one {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  have hstep : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → Real.log b - Real.log a ≤ b - a := by
    intro a b ha hab
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    rw [← Real.log_div (ne_of_gt hb_pos) (ne_of_gt ha_pos)]
    have h1 : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ne_of_gt ha_pos]
    have h3 : (b - a) / a ≤ b - a := div_le_self (by linarith) ha
    linarith
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) huv)),
      abs_of_nonpos (sub_nonpos.mpr huv)]
    linarith [hstep hu huv]
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hstep hv hvu

/-- Clipping an approximation `sApprox` into `[1, W]` never increases its distance
to any true value `s ∈ [1, W]`. -/
theorem clip_error_le {s sApprox W : ℝ} (hs1 : 1 ≤ s) (hsW : s ≤ W) :
    |max 1 (min W sApprox) - s| ≤ |sApprox - s| := by
  rw [abs_le]
  have h1 := (abs_le.mp (le_rfl : |sApprox - s| ≤ |sApprox - s|)).1
  have h2 := (abs_le.mp (le_rfl : |sApprox - s| ≤ |sApprox - s|)).2
  constructor
  · have hmin : min W sApprox ≥ s - |sApprox - s| := by
      apply le_min
      · linarith [abs_nonneg (sApprox - s)]
      · linarith
    have hmax : max 1 (min W sApprox) ≥ min W sApprox := le_max_right _ _
    linarith
  · have hmin : min W sApprox ≤ s + |sApprox - s| := by
      exact (min_le_right W sApprox).trans (by linarith)
    have hmax : max 1 (min W sApprox) ≤ s + |sApprox - s| := by
      apply max_le
      · linarith [abs_nonneg (sApprox - s)]
      · exact hmin
    linarith

/-- Max-shift identity for log-sum-exp with nonnegative integer weights. -/
theorem logSumExp_max_shift {D : Type*} [Fintype D]
    (m : D → ℕ) (y : D → ℝ) (a : ℝ)
    (hm : 0 < ∑ j : D, m j) :
    Real.log (∑ j : D, (m j : ℝ) * Real.exp (y j)) =
      a + Real.log (∑ j : D, (m j : ℝ) * Real.exp (y j - a)) := by
  have hne : ∃ j : D, 0 < m j := by
    by_contra! h
    have hz : ∀ j, m j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    simp [hz] at hm
  obtain ⟨j0, hj0⟩ := hne
  have hpos : 0 < ∑ j : D, (m j : ℝ) * Real.exp (y j - a) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun j => (m j : ℝ) * Real.exp (y j - a))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ j0))
    exact mul_pos (Nat.cast_pos.mpr hj0) (Real.exp_pos _)
  have hfac : ∑ j : D, (m j : ℝ) * Real.exp (y j) =
      Real.exp a * ∑ j : D, (m j : ℝ) * Real.exp (y j - a) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel]
  rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos a)) (ne_of_gt hpos), Real.log_exp]

/-- Finite-precision log-sum-exp evaluation bound (Section 4.1 of the paper):
max-shift by `a = max_{m_j > 0} y_j`, discard shifted exponents `< -H` with `W e^{-H} ≤ 2^{-q-4}`,
approximate retained exponentials to `2^{-q-4} / W`, clip to `[1, W]`, and approximate `log`
to `2^{-q-2}`. The resulting total error is at most `2^{-q-1}`. -/
theorem finite_precision_logSumExp_error {D : Type*} [Fintype D] [DecidableEq D]
    (m : D → ℕ) (y : D → ℝ) (W H a : ℝ) (q : ℕ)
    (eApprox : D → ℝ) (logApprox : ℝ)
    (hW : 1 ≤ W)
    (hm_pos : 0 < ∑ j : D, m j)
    (hm_le : (∑ j : D, (m j : ℝ)) ≤ W)
    (ha_max : ∀ j, 0 < m j → y j ≤ a)
    (ha_attained : ∃ j, 0 < m j ∧ y j = a)
    (hcut : W * Real.exp (-H) ≤ (2 : ℝ)⁻¹ ^ (q + 4))
    (hexp : ∀ j, -H ≤ y j - a → |eApprox j - Real.exp (y j - a)| ≤ (2 : ℝ)⁻¹ ^ (q + 4) / W)
    (hlog :
      let kept := Finset.univ.filter (fun j : D => -H ≤ y j - a)
      let sApprox := ∑ j ∈ kept, (m j : ℝ) * eApprox j
      let sClip := max 1 (min W sApprox)
      |logApprox - Real.log sClip| ≤ (2 : ℝ)⁻¹ ^ (q + 2)) :
    |(a + logApprox) - Real.log (∑ j : D, (m j : ℝ) * Real.exp (y j))| ≤
      (2 : ℝ)⁻¹ ^ (q + 1) := by
  classical
  let kept := Finset.univ.filter (fun j : D => -H ≤ y j - a)
  let sTrue : ℝ := ∑ j : D, (m j : ℝ) * Real.exp (y j - a)
  let sApprox : ℝ := ∑ j ∈ kept, (m j : ℝ) * eApprox j
  let sClip : ℝ := max 1 (min W sApprox)
  -- `1 ≤ sTrue ≤ W`
  have hsTrue_ge1 : 1 ≤ sTrue := by
    obtain ⟨j0, hj0_pos, hj0_eq⟩ := ha_attained
    have h1 : (1 : ℝ) ≤ (m j0 : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj0_pos)
    calc (1 : ℝ) ≤ (m j0 : ℝ) := h1
      _ = (m j0 : ℝ) * Real.exp (y j0 - a) := by rw [hj0_eq, sub_self, Real.exp_zero, mul_one]
      _ ≤ sTrue := Finset.single_le_sum
          (f := fun j => (m j : ℝ) * Real.exp (y j - a))
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ j0)
  have hsTrue_leW : sTrue ≤ W := by
    calc sTrue ≤ ∑ j : D, (m j : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          by_cases hz : m j = 0
          · simp [hz]
          · have hle : y j - a ≤ 0 := by linarith [ha_max j (Nat.pos_of_ne_zero hz)]
            have hexp1 : Real.exp (y j - a) ≤ 1 := Real.exp_le_one_iff.mpr hle
            calc (m j : ℝ) * Real.exp (y j - a) ≤ (m j : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (Nat.cast_nonneg _)
              _ = (m j : ℝ) := mul_one _
      _ ≤ W := hm_le
  -- Bound `|sApprox - sTrue| ≤ 2^{-(q+4)} + 2^{-(q+4)} = 2^{-(q+3)}`
  have hsplit : sTrue = (∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a)) +
      (∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ kept)]
  have hkept_err : |sApprox - ∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a)| ≤
      (2 : ℝ)⁻¹ ^ (q + 4) := by
    have hsub : sApprox - ∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a) =
        ∑ j ∈ kept, (m j : ℝ) * (eApprox j - Real.exp (y j - a)) := by
      dsimp only [sApprox]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [hsub]
    calc |∑ j ∈ kept, (m j : ℝ) * (eApprox j - Real.exp (y j - a))|
        ≤ ∑ j ∈ kept, |(m j : ℝ) * (eApprox j - Real.exp (y j - a))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ kept, (m j : ℝ) * ((2 : ℝ)⁻¹ ^ (q + 4) / W) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hexp j (Finset.mem_filter.mp hj).2) (Nat.cast_nonneg _)
      _ = (∑ j ∈ kept, (m j : ℝ)) * ((2 : ℝ)⁻¹ ^ (q + 4) / W) := by rw [← Finset.sum_mul]
      _ ≤ W * ((2 : ℝ)⁻¹ ^ (q + 4) / W) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact (Finset.sum_le_univ_sum_of_nonneg fun j => Nat.cast_nonneg _).trans hm_le
      _ = (2 : ℝ)⁻¹ ^ (q + 4) := mul_div_cancel₀ _ (by linarith)
  have hdisc_err : |∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)| ≤
      (2 : ℝ)⁻¹ ^ (q + 4) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))]
    calc ∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)
        ≤ ∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (-H) := by
          apply Finset.sum_le_sum
          intro j hj
          have hnot : ¬ (-H ≤ y j - a) := by
            intro hmem
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
          have hlt : y j - a ≤ -H := le_of_lt (lt_of_not_ge hnot)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlt) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.univ \ kept, (m j : ℝ)) * Real.exp (-H) := by rw [← Finset.sum_mul]
      _ ≤ W * Real.exp (-H) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
          exact (Finset.sum_le_univ_sum_of_nonneg fun j => Nat.cast_nonneg _).trans hm_le
      _ ≤ (2 : ℝ)⁻¹ ^ (q + 4) := hcut
  have hs_err : |sApprox - sTrue| ≤ 2 * (2 : ℝ)⁻¹ ^ (q + 4) := by
    have hdiff : sApprox - sTrue =
        (sApprox - ∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a)) -
        (∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)) := by
      linarith [hsplit]
    rw [hdiff]
    calc |(sApprox - ∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a)) -
            ∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)|
        ≤ |sApprox - ∑ j ∈ kept, (m j : ℝ) * Real.exp (y j - a)| +
          |∑ j ∈ Finset.univ \ kept, (m j : ℝ) * Real.exp (y j - a)| := abs_sub _ _
      _ ≤ (2 : ℝ)⁻¹ ^ (q + 4) + (2 : ℝ)⁻¹ ^ (q + 4) := add_le_add hkept_err hdisc_err
      _ = 2 * (2 : ℝ)⁻¹ ^ (q + 4) := by ring
  have hclip_ge1 : 1 ≤ sClip := le_max_left _ _
  have hclip_err : |sClip - sTrue| ≤ 2 * (2 : ℝ)⁻¹ ^ (q + 4) :=
    (clip_error_le hsTrue_ge1 hsTrue_leW).trans hs_err
  have hlog_clip : |Real.log sClip - Real.log sTrue| ≤ 2 * (2 : ℝ)⁻¹ ^ (q + 4) :=
    (log_lipschitz_on_ge_one hclip_ge1 hsTrue_ge1).trans hclip_err
  rw [logSumExp_max_shift m y a hm_pos]
  have hcancel : (a + logApprox) - (a + Real.log sTrue) =
      (logApprox - Real.log sClip) + (Real.log sClip - Real.log sTrue) := by ring
  rw [hcancel]
  have hpow_alg : (2 : ℝ)⁻¹ ^ (q + 2) + 2 * (2 : ℝ)⁻¹ ^ (q + 4) ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by
    have h1 : (2 : ℝ)⁻¹ ^ (q + 2) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ (q + 1) := by
      rw [pow_succ']
    have h2 : (2 : ℝ)⁻¹ ^ (q + 4) = ((2 : ℝ)⁻¹ ^ 3) * (2 : ℝ)⁻¹ ^ (q + 1) := by
      rw [show q + 4 = 3 + (q + 1) by omega, pow_add]
    rw [h1, h2]
    have hpos : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (q + 1) := by positivity
    nlinarith
  calc |(logApprox - Real.log sClip) + (Real.log sClip - Real.log sTrue)|
      ≤ |logApprox - Real.log sClip| + |Real.log sClip - Real.log sTrue| := abs_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ ^ (q + 2) + 2 * (2 : ℝ)⁻¹ ^ (q + 4) := add_le_add hlog hlog_clip
    _ ≤ (2 : ℝ)⁻¹ ^ (q + 1) := hpow_alg

/-- End-to-end algorithmic recovery theorem:
given a finite entropy game `G`, a dyadic `δ = 2^(-k)` passing the explicit rational test
`4 n 2^(-k) (2B + k + 4) < separationGap n W`, an approximate fixed point `x ∈ [0, B]^D`
with residual `≤ δ^2 / 2`, and finite-precision action-score evaluations `ca` at precision
`q = k + 1`, the greedy positional strategies `(ga.s, ga.t)` for `ca` are simultaneously
optimal at every initial state for the exact growth-rate payoff
`V_i(σ, τ) = limsup_{m→∞} (R_i^m(σ, τ))^(1/m)`. -/
theorem end_to_end_finite_precision_recovery {D T P : Type*} [Fintype D] [DecidableEq D]
    (G : Game D T P) (x : D → ℝ) (B W : ℝ) (k : ℕ) (ca : P → ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B) (hk : 2 ≤ k)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (htest : 4 * (Fintype.card D : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) <
      separationGap (Fintype.card D) W)
    (hf : ∀ i, |G.discounted x ((2 : ℝ)⁻¹ ^ k) i - x i| ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 / 2)
    (horacle : ∀ p, ∃ (H a : ℝ) (eApprox : D → ℝ) (logApprox : ℝ),
      let δ := (2 : ℝ)⁻¹ ^ k
      let y : D → ℝ := fun j => (1 - δ) * x j / δ
      (∀ j, 0 < G.weight p j → y j ≤ a) ∧
      (∃ j, 0 < G.weight p j ∧ y j = a) ∧
      W * Real.exp (-H) ≤ (2 : ℝ)⁻¹ ^ (k + 5) ∧
      (∀ j, -H ≤ y j - a → |eApprox j - Real.exp (y j - a)| ≤ (2 : ℝ)⁻¹ ^ (k + 5) / W) ∧
      (let kept := Finset.univ.filter (fun j : D => -H ≤ y j - a)
       let sClip := max 1 (min W (∑ j ∈ kept, (G.weight p j : ℝ) * eApprox j))
       |logApprox - Real.log sClip| ≤ (2 : ℝ)⁻¹ ^ (k + 3)) ∧
      ca p = δ * (a + logApprox)) :
    let ga := Classical.choice (greedy_exists G ca)
    (∀ (t' : G.TribunePolicy) (i : D),
      Filter.limsup (fun m : ℕ => (roundHistoryWeight (G.roundMatrix ga.s t') m i) ^ ((m : ℝ)⁻¹)) Filter.atTop ≤
      Filter.limsup (fun m : ℕ => (roundHistoryWeight (G.roundMatrix ga.s ga.t) m i) ^ ((m : ℝ)⁻¹)) Filter.atTop) ∧
    (∀ (s' : G.DespotPolicy) (i : D),
      Filter.limsup (fun m : ℕ => (roundHistoryWeight (G.roundMatrix ga.s ga.t) m i) ^ ((m : ℝ)⁻¹)) Filter.atTop ≤
      Filter.limsup (fun m : ℕ => (roundHistoryWeight (G.roundMatrix s' ga.t) m i) ^ ((m : ℝ)⁻¹)) Filter.atTop) := by
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  have hd_pos : 0 < δ := by positivity
  have hd_quarter : δ ≤ 1 / 4 := by
    calc δ = (2 : ℝ)⁻¹ ^ k := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 4 := by norm_num
  have hsmall : 2 * spectralError (Fintype.card D) B W δ < separationGap (Fintype.card D) W :=
    rational_dyadic_test_implies_hsmall (Fintype.card D) k B W hW hB htest
  have he : ∀ p, |G.actionScore x δ p - ca p| ≤ δ ^ 2 / 4 := by
    intro p
    obtain ⟨H, a, eApprox, logApprox, ha_max, ha_att, hcut, hexp, hlog, hca⟩ := horacle p
    have herr := finite_precision_logSumExp_error (G.weight p) (fun j => (1 - δ) * x j / δ)
      W H a (k + 1) eApprox logApprox hW (G.weight_pos p) (hM p) ha_max ha_att hcut hexp hlog
    rw [hca]
    unfold Game.actionScore
    rw [← mul_sub, abs_mul, abs_of_pos hd_pos, abs_sub_comm]
    calc δ * |(a + logApprox) - Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp ((1 - δ) * x j / δ))|
        ≤ δ * (2 : ℝ)⁻¹ ^ (k + 1 + 1) := mul_le_mul_of_nonneg_left herr (le_of_lt hd_pos)
      _ = δ ^ 2 / 4 := by
          dsimp only [δ]
          rw [show k + 1 + 1 = k + 2 by omega, pow_add]
          ring
  let g := Classical.choice (greedy_exists G (G.actionScore x δ))
  let ga := Classical.choice (greedy_exists G ca)
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  have hm : ∀ p, ∃ j, 0 < G.weight p j := by
    intro p
    by_contra! h
    have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp := G.weight_pos p
    simp [hz] at hp
  have hsaddle := gameSaddleRecovery g ga x δ (spectralError (Fintype.card D) B W δ)
    (separationGap (Fintype.card D) W) he hf G.logPayoff
    (fun s t hr i => statewiseSpectralUpper (radiusLaws_inst D) (G.roundMatrix s t) x B W δ
      hB0 hW hd_pos hd_quarter (fun j => (hx j).2) (fun j => hm (t.val (s.val j))) hr i)
    (fun s t hr i => statewiseSpectralLower (radiusLaws_inst D) (G.roundMatrix s t) x B W δ
      hB0 hW hd_pos hd_quarter (fun j => (hx j).1) (fun j => hm (t.val (s.val j)))
      (fun j => hM (t.val (s.val j))) hr i)
    hsmall (game_logPayoff_separation G W hW hM)
  have hpos_val : ∀ (s : G.DespotPolicy) (t : G.TribunePolicy) (i : D),
      0 < Filter.limsup (fun m : ℕ => (roundHistoryWeight (G.roundMatrix s t) m i) ^ ((m : ℝ)⁻¹)) Filter.atTop := by
    intro s t i
    rw [limsup_roundHistoryWeight_eq_stateRadius (G.roundMatrix s t) (fun a => hm (t.val (s.val a))) i]
    have h1 := stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s t)
      (fun a => hm (t.val (s.val a))) i
    linarith
  constructor
  · intro t' i
    have hle := hsaddle.1 t' i
    rw [game_logPayoff_eq_log_limsup, game_logPayoff_eq_log_limsup] at hle
    exact (Real.log_le_log_iff (hpos_val ga.s t' i) (hpos_val ga.s ga.t i)).mp hle
  · intro s' i
    have hle := hsaddle.2 s' i
    rw [game_logPayoff_eq_log_limsup, game_logPayoff_eq_log_limsup] at hle
    exact (Real.log_le_log_iff (hpos_val ga.s ga.t i) (hpos_val s' ga.t i)).mp hle

end EntropyGames
