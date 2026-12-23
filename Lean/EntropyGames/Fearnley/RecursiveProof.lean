import EntropyGames.Fearnley.RecursiveWealth

/-!
# Fearnley Section 3.4 (Completion): Lemma 3.6 & Main Correctness Theorem for `recSolve`

Completes Layer 3 by proving:
1. **Per-round log-return decomposition** for `recSolve.loop`,
2. **Type 1 / Type 2 / Type 3 round lower bounds** (using Lemma 3.3, `pivotSet_properties`,
   and the elementary `Real.log` inequalities from `RecursiveWealth.lean`),
3. **Fearnley Lemma 3.6** (`failing_call_weighted_log_return`): every failing call $C$
   achieves $\sum_{B \in \mathcal{B}} \pi_B(C) \ln(1 + \frac{c}{2} m_B(C)) \ge \frac{T_C}{1024}$,
4. **Main Theorem** (`recSolve_top_dist_le_one`): the top-level call returns $y \in G_{N, d}$
   with $\|y - h\|_\infty \le 1$, and `fearnley_solve_exact` recovers the even hidden vector $h$
   exactly in one additional query via Lemma 3.2.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

set_option autoImplicit false

/-! ## 1. Log-Return Definition & Per-Round Telescoping Inequality -/

/-- Contributed log-return $L(w_{\text{in}}, w_{\text{out}}) = \ln(1 + \frac{c}{2} \cdot \frac{w_{\text{out}}}{w_{\text{in}}})$. -/
noncomputable def logReturn (wIn wOut : ℚ) : ℝ :=
  Real.log (1 + (cFrac : ℝ) / 2 * ((wOut : ℝ) / (wIn : ℝ)))

theorem logReturn_nonneg {wIn wOut : ℚ} (hIn : 0 < wIn) (hOut : 0 ≤ wOut) :
    0 ≤ logReturn wIn wOut := by
  unfold logReturn cFrac
  apply Real.log_nonneg
  have hInR : (0 : ℝ) < (wIn : ℝ) := by exact_mod_cast hIn
  have hOutR : (0 : ℝ) ≤ (wOut : ℝ) := by exact_mod_cast hOut
  have hdiv : 0 ≤ (wOut : ℝ) / (wIn : ℝ) := div_nonneg hOutR (le_of_lt hInR)
  push_cast
  linarith

/-- Per-round log-wealth increment for a single bettor $B$:
$\ln(w^{\text{next}}_B) - \ln(w^{\text{cur}}_B) \ge \ln(1 - c) + \ln(1 + g / 16) + L(c \cdot w^{\text{cur}}_B, w^{\text{ret}}_B)$. -/
theorem round_log_increment {wCur wRet : ℚ} (hwCur : 0 < wCur) (hwRet : 0 < wRet)
    (g : ℤ) (hg1 : -1 ≤ g) (hg2 : g ≤ 1) :
    Real.log (1 - (cFrac : ℝ)) + Real.log (1 + (g : ℝ) / 16) + logReturn (cFrac * wCur) wRet ≤
      Real.log (((1 - cFrac) * wCur * (1 + (g : ℚ) / 16) + wRet : ℚ) : ℝ) - Real.log (wCur : ℝ) := by
  have hcpos : (0 : ℝ) < (cFrac : ℝ) := by unfold cFrac; norm_num
  have h1mc : (0 : ℝ) < 1 - (cFrac : ℝ) := by unfold cFrac; norm_num
  have hwCurR : (0 : ℝ) < (wCur : ℝ) := by exact_mod_cast hwCur
  have hwRetR : (0 : ℝ) < (wRet : ℝ) := by exact_mod_cast hwRet
  have hg1R : (-1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have hg2R : (g : ℝ) ≤ 1 := by exact_mod_cast hg2
  have h1g : (0 : ℝ) < 1 + (g : ℝ) / 16 := by linarith
  set A : ℝ := (1 - (cFrac : ℝ)) * (1 + (g : ℝ) / 16)
  have hApos : 0 < A := mul_pos h1mc h1g
  have hAlt2 : A ≤ 2 := by
    have h1 : 1 - (cFrac : ℝ) ≤ 1 := by unfold cFrac; norm_num
    have h2 : 1 + (g : ℝ) / 16 ≤ 2 := by linarith
    dsimp only [A]; nlinarith
  set m : ℝ := (wRet : ℝ) / ((cFrac : ℝ) * (wCur : ℝ))
  have hmpos : 0 < m := div_pos hwRetR (mul_pos hcpos hwCurR)
  have hstep : A * (1 + (cFrac : ℝ) / 2 * m) ≤ A + (cFrac : ℝ) * m := by
    have : A * ((cFrac : ℝ) / 2) ≤ (cFrac : ℝ) := by nlinarith
    nlinarith
  have hnext_eq : (((1 - cFrac) * wCur * (1 + (g : ℚ) / 16) + wRet : ℚ) : ℝ) / (wCur : ℝ) =
      A + (cFrac : ℝ) * m := by
    push_cast
    dsimp only [A, m]
    field_simp
  have hnext_pos : 0 < (((1 - cFrac) * wCur * (1 + (g : ℚ) / 16) + wRet : ℚ) : ℝ) := by
    have : 0 < (A + (cFrac : ℝ) * m) * (wCur : ℝ) := mul_pos (by nlinarith) hwCurR
    have heq : (((1 - cFrac) * wCur * (1 + (g : ℚ) / 16) + wRet : ℚ) : ℝ) =
        (A + (cFrac : ℝ) * m) * (wCur : ℝ) := by
      rw [← hnext_eq, div_mul_cancel₀ _ (ne_of_gt hwCurR)]
    linarith
  rw [← Real.log_div (ne_of_gt hnext_pos) (ne_of_gt hwCurR), hnext_eq]
  have hlog_le : Real.log (A * (1 + (cFrac : ℝ) / 2 * m)) ≤ Real.log (A + (cFrac : ℝ) * m) :=
    Real.log_le_log (mul_pos hApos (by nlinarith)) hstep
  rw [Real.log_mul (ne_of_gt hApos) (ne_of_gt (by nlinarith)),
      Real.log_mul (ne_of_gt h1mc) (ne_of_gt h1g)] at hlog_le
  unfold logReturn
  have hm_eq : (wRet : ℝ) / ((cFrac * wCur : ℚ) : ℝ) = m := by push_cast; rfl
  rw [hm_eq]
  linarith

/-- Lower bound relating `logReturn wIn wOut` to `Real.log wOut - Real.log wIn`:
`Real.log wOut - Real.log wIn - 15 ≤ logReturn wIn wOut`. -/
theorem log_sub_sub_fifteen_le_logReturn {wIn wOut : ℚ} (hIn : 0 < wIn) (hOut : 0 < wOut) :
    Real.log (wOut : ℝ) - Real.log (wIn : ℝ) - 15 ≤ logReturn wIn wOut := by
  have hInR : (0 : ℝ) < (wIn : ℝ) := by exact_mod_cast hIn
  have hOutR : (0 : ℝ) < (wOut : ℝ) := by exact_mod_cast hOut
  have hc2 : (0 : ℝ) < (cFrac : ℝ) / 2 := by unfold cFrac; norm_num
  have hdiv : 0 < (wOut : ℝ) / (wIn : ℝ) := div_pos hOutR hInR
  unfold logReturn
  have h1 : Real.log ((cFrac : ℝ) / 2 * ((wOut : ℝ) / (wIn : ℝ))) ≤
      Real.log (1 + (cFrac : ℝ) / 2 * ((wOut : ℝ) / (wIn : ℝ))) :=
    Real.log_le_log (mul_pos hc2 hdiv) (by linarith)
  rw [Real.log_mul (ne_of_gt hc2) (ne_of_gt hdiv), Real.log_div (ne_of_gt hOutR) (ne_of_gt hInR)] at h1
  linarith [log_cFrac_div_two_ge]

/-! ## 2. Per-Round Expected Payoff Bounds (Types 1, 2, 3) -/

/-- Any bettor with threshold `τ = N` always has payoff `0` at any grid point `x ∈ G_{N, d}`. -/
theorem bettorPayoff_eq_zero_of_thresh_N {N d D : ℕ} (B : Bettor N d D)
    (x : Fin d → ℕ) (hx : InGrid N d x) (v : Fin d → Sign) :
    bettorPayoff B (N : ℤ) x v = 0 := by
  have hlt : bettorMaxScore B x < (N : ℤ) := by
    have hle : bettorMaxScore B x ≤ (N : ℤ) - 1 := by
      rw [bettorMaxScore_le_iff]
      intro k
      have ha2 := (B.bets k).evenVal_ge_two
      have haN := (B.bets k).evenVal_le_N
      have ⟨hx1, hxN⟩ := hx (B.bets k).coord
      unfold betScore
      split_ifs <;> omega
    omega
  unfold bettorPayoff
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]

/-- In a succeeding light round (`gridLInfDist y h ≤ t`), every `R`-bettor with positive
`bettorTupleProb` and threshold `τ B = t` has `bettorPayoff B (τ B) x v' ≥ 0`. -/
theorem light_round_payoff_nonneg {N d D : ℕ} (h x y : Fin d → ℕ)
    (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (f : (Fin d → ℕ) → Fin d → Sign) (t : ℕ) (ht : 1 ≤ t)
    (hdist : gridLInfDist y h ≤ t) (horacle : IsLInfOracleAt h f y)
    (B : Bettor N d D) (hcorr : ∀ k : Fin 4, (B.bets k).evenVal = h (B.bets k).coord) :
    0 ≤ bettorPayoff B (t : ℤ) x (modFeedback x y (f y)) := by
  set M := bettorMaxScore B x
  set v' := modFeedback x y (f y)
  have hall : (t : ℤ) ≤ M →
      ∀ k : Fin 4, betScore (B.bets k) x = M → v' (B.bets k).coord = (B.bets k).sign := by
    intro hM k hk
    exact correctBet_wins_modFeedback h x y f t ht hdist horacle (B.bets k) (hcorr k) (by omega)
  unfold bettorPayoff
  dsimp only
  by_cases hgt : M > (t : ℤ)
  · rw [if_pos hgt, decide_eq_true (hall (by omega)), if_pos rfl]; omega
  · rw [if_neg hgt]
    by_cases heq : M = (t : ℤ)
    · rw [if_pos heq, decide_eq_true (hall (by omega)), if_pos rfl]
    · rw [if_neg heq]

/-- In a succeeding heavy round (`gridLInfDist y h ≤ t'` with `t < t'` and
`∑_{w : s_w ≥ t'} p(w) ≥ 3/16`), the `bettorTupleProb`-weighted log-payoff over `B.rule = R`
is at least `1 / 300`! -/
theorem heavy_round_expected_log_payoff {N d D : ℕ} (h x y : Fin d → ℕ)
    (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (f : (Fin d → ℕ) → Fin d → Sign) (p : SignedCoord d → ℚ) (hp : IsProbDist p)
    (R : ThresholdRule N d D) (t t' : ℕ) (ht : 1 ≤ t) (htt' : t < t')
    (hdist : gridLInfDist y h ≤ t') (horacle : IsLInfOracleAt h f y)
    (hmass : (3 / 16 : ℚ) ≤
      ∑ w ∈ Finset.univ.filter (fun w => (t' : ℤ) ≤ signedScore h x w), p w) :
    (1 / 300 : ℝ) ≤
      ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        (bettorTupleProb h hhGrid hheven p B : ℝ) *
          Real.log (1 + (bettorPayoff B (t : ℤ) x (modFeedback x y (f y)) : ℝ) / 16) := by
  set v' := modFeedback x y (f y)
  -- Step 1: Lower bound Real.log (1 + g/16) ≥ g/16 - 1/240
  have hstep1 : ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
      (bettorTupleProb h hhGrid hheven p B : ℝ) *
        ((bettorPayoff B (t : ℤ) x v' : ℝ) / 16 - 1 / 240) ≤
      ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        (bettorTupleProb h hhGrid hheven p B : ℝ) *
          Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) := by
    apply Finset.sum_le_sum
    intro B _
    have hnn : (0 : ℝ) ≤ (bettorTupleProb h hhGrid hheven p B : ℝ) := by
      exact_mod_cast bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
    have ⟨hg1, hg2⟩ := bettorPayoff_abs_le_one B (t : ℤ) x v'
    exact mul_le_mul_of_nonneg_left (log_one_add_payoff_ge _ hg1 hg2) hnn
  -- Step 2: Show ∑_{B : R} q_B * payoff(B) ≥ 1 - 2 * (13/16)^4
  -- Define bad bets: score < t'. If B has ALL 4 bets bad, payoff ≥ -1; else payoff = +1!
  have hpay_ge : ∀ B : Bettor N d D,
      (∀ k : Fin 4, (B.bets k).evenVal = h (B.bets k).coord) →
      (1 : ℚ) - 2 * (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then 1 else 0) ≤
        (bettorPayoff B (t : ℤ) x v' : ℚ) := by
    intro B hcorr
    by_cases hbad : ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ)
    · rw [if_pos hbad]
      have := (bettorPayoff_abs_le_one B (t : ℤ) x v').1
      have : (-1 : ℚ) ≤ (bettorPayoff B (t : ℤ) x v' : ℚ) := by exact_mod_cast this
      linarith
    · rw [if_neg hbad]
      push_neg at hbad
      obtain ⟨k0, hk0⟩ := hbad
      have hM_ge : (t' : ℤ) ≤ bettorMaxScore B x := le_trans hk0 (betScore_le_bettorMaxScore B x k0)
      have hM_gt : bettorMaxScore B x > (t : ℤ) := by omega
      have hall : ∀ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x →
          v' (B.bets k).coord = (B.bets k).sign := by
        intro k hk
        exact correctBet_wins_modFeedback h x y f t' (by omega) hdist horacle (B.bets k) (hcorr k) (by omega)
      have hpay1 : bettorPayoff B (t : ℤ) x v' = 1 := by
        unfold bettorPayoff; dsimp only
        rw [if_pos hM_gt, decide_eq_true hall, if_pos rfl]
      rw [hpay1]; norm_num
  have hsum_payQ : (8414 / 65536 : ℚ) ≤
      ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        bettorTupleProb h hhGrid hheven p B * (bettorPayoff B (t : ℤ) x v' : ℚ) := by
    -- Replace each term using hpay_ge (when bettorTupleProb = 0, both sides are 0)
    have hterm : ∀ B : Bettor N d D,
        bettorTupleProb h hhGrid hheven p B *
          ((1 : ℚ) - 2 * (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then 1 else 0)) ≤
        bettorTupleProb h hhGrid hheven p B * (bettorPayoff B (t : ℤ) x v' : ℚ) := by
      intro B
      by_cases hcorr : ∀ k : Fin 4, (B.bets k).evenVal = h (B.bets k).coord
      · exact mul_le_mul_of_nonneg_left (hpay_ge B hcorr)
          (bettorTupleProb_nonneg h hhGrid hheven p hp.1 B)
      · have hzero : bettorTupleProb h hhGrid hheven p B = 0 := by
          push_neg at hcorr
          obtain ⟨k, hk⟩ := hcorr
          unfold bettorTupleProb
          exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
        rw [hzero, zero_mul, zero_mul]
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R))
      (fun B _ => hterm B)
    -- Compute ∑_{B : R} q_B * (1 - 2 * 1_{all bad}) = 1 - 2 * (∑_{w : s_w < t'} p w)^4
    have hbad_sum : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        bettorTupleProb h hhGrid hheven p B *
          (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then (1 : ℚ) else 0)) =
        (∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)), p w) ^ 4 := by
      -- Biject with Fin 4 → Bet N d and factor via Fintype.prod_sum
      have hbij : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
          bettorTupleProb h hhGrid hheven p B *
            (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then (1 : ℚ) else 0)) =
          ∑ bs : Fin 4 → Bet N d,
            ∏ k : Fin 4,
              if (bs k).evenVal = h (bs k).coord ∧ betScore (bs k) x < (t' : ℤ) then
                p ((bs k).coord, (bs k).sign)
              else 0 := by
        apply Finset.sum_bij (fun B _ => B.bets)
        · intro _ _; exact Finset.mem_univ _
        · intro B1 hB1 B2 hB2 heq
          rw [Finset.mem_filter] at hB1 hB2
          exact Bettor.ext heq (hB1.2.trans hB2.2.symm)
        · intro bs _; exact ⟨⟨bs, R⟩, by simp, rfl⟩
        · intro B _
          unfold bettorTupleProb
          by_cases hbad : ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ)
          · rw [if_pos hbad, mul_one]
            apply Finset.prod_congr rfl; intro k _
            simp [hbad k]
          · rw [if_neg hbad, mul_zero]
            push_neg at hbad
            obtain ⟨k, hk⟩ := hbad
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg (fun h => by omega))
      rw [hbij]
      have hprod : (∑ bs : Fin 4 → Bet N d,
            ∏ k : Fin 4,
              if (bs k).evenVal = h (bs k).coord ∧ betScore (bs k) x < (t' : ℤ) then
                p ((bs k).coord, (bs k).sign)
              else 0) =
          ∏ _k : Fin 4, ∑ b : Bet N d,
            if b.evenVal = h b.coord ∧ betScore b x < (t' : ℤ) then p (b.coord, b.sign) else 0 :=
        (Fintype.prod_sum (fun (_ : Fin 4) (b : Bet N d) => if b.evenVal = h b.coord ∧ betScore b x < (t' : ℤ) then p (b.coord, b.sign) else 0)).symm
      rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [← Finset.sum_filter]
      symm
      apply Finset.sum_bij (fun u _ => correctBet h hhGrid hheven u)
      · intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, correctBet_evenVal h hhGrid hheven u, ?_⟩
        rw [betScore_correctBet]; exact hu.2
      · intro u1 _ u2 _ heq
        exact Prod.ext (congrArg Bet.coord heq) (congrArg Bet.sign heq)
      · intro b hb
        rw [Finset.mem_filter] at hb
        refine ⟨(b.coord, b.sign), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hbe : b = correctBet h hhGrid hheven (b.coord, b.sign) := by
            ext
            · rfl
            · have h1 : 2 * ((correctBet h hhGrid hheven (b.coord, b.sign)).halfVal.val + 1) = h b.coord :=
                correctBet_evenVal h hhGrid hheven (b.coord, b.sign)
              have h2 : 2 * (b.halfVal.val + 1) = h b.coord := hb.2.1
              omega
            · rfl
          have := hb.2.2
          rw [hbe, betScore_correctBet] at this
          exact this
        · ext
          · rfl
          · have h1 : 2 * ((correctBet h hhGrid hheven (b.coord, b.sign)).halfVal.val + 1) = h b.coord :=
              correctBet_evenVal h hhGrid hheven (b.coord, b.sign)
            have h2 : 2 * (b.halfVal.val + 1) = h b.coord := hb.2.1
            omega
          · rfl
      · intro u _; rfl
    -- Bound (∑_{w : s_w < t'} p w) ≤ 13/16
    have hbad_le : (∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)), p w) ≤
        13 / 16 := by
      have hpart : (∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)), p w) +
          (∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => (t' : ℤ) ≤ signedScore h x w), p w) = 1 := by
        rw [← hp.2]
        have hdisj : Disjoint
            (Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)))
            (Finset.univ.filter (fun w : SignedCoord d => (t' : ℤ) ≤ signedScore h x w)) := by
          rw [Finset.disjoint_filter]; intro w _ h1 h2; omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext w; simp [lt_or_ge]
      linarith
    have hbad_nn : 0 ≤ ∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)), p w :=
      Finset.sum_nonneg (fun w _ => hp.1 w)
    have hpow4 : (∑ w ∈ Finset.univ.filter (fun w : SignedCoord d => signedScore h x w < (t' : ℤ)), p w) ^ 4 ≤
        (13 / 16 : ℚ) ^ 4 :=
      pow_le_pow_left₀ hbad_nn hbad_le 4
    have hexpand : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        bettorTupleProb h hhGrid hheven p B *
          ((1 : ℚ) - 2 * (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then 1 else 0))) =
        1 - 2 * (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
          bettorTupleProb h hhGrid hheven p B *
            (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then (1 : ℚ) else 0)) := by
      have h1 : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
          bettorTupleProb h hhGrid hheven p B *
            ((1 : ℚ) - 2 * (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then 1 else 0))) =
          (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
            bettorTupleProb h hhGrid hheven p B) -
          2 * (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
            bettorTupleProb h hhGrid hheven p B *
              (if ∀ k : Fin 4, betScore (B.bets k) x < (t' : ℤ) then (1 : ℚ) else 0)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro B _; ring
      rw [h1, sum_bettorTupleProb_fixedRule h hhGrid hheven p hp R]
    rw [hexpand, hbad_sum] at hsum1
    have hnum : (8414 / 65536 : ℚ) = 1 - 2 * (13 / 16 : ℚ) ^ 4 := by norm_num
    linarith
  -- Combine Step 1 and Step 2 in ℝ
  have hsum_payR : (8414 / 65536 : ℝ) ≤
      ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        (bettorTupleProb h hhGrid hheven p B : ℝ) * (bettorPayoff B (t : ℤ) x v' : ℝ) := by
    have hcast : ((8414 / 65536 : ℚ) : ℝ) ≤
        ((∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
          bettorTupleProb h hhGrid hheven p B * (bettorPayoff B (t : ℤ) x v' : ℚ) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hsum_payQ
    push_cast at hcast
    exact hcast
  have hsum_qR : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
      (bettorTupleProb h hhGrid hheven p B : ℝ)) = 1 := by
    exact_mod_cast sum_bettorTupleProb_fixedRule h hhGrid hheven p hp R
  have hlin : ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
      (bettorTupleProb h hhGrid hheven p B : ℝ) * ((bettorPayoff B (t : ℤ) x v' : ℝ) / 16 - 1 / 240) =
      (1 / 16 : ℝ) * (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        (bettorTupleProb h hhGrid hheven p B : ℝ) * (bettorPayoff B (t : ℤ) x v' : ℝ)) -
      (1 / 240 : ℝ) * (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        (bettorTupleProb h hhGrid hheven p B : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro B _; ring
  rw [hlin, hsum_qR] at hstep1
  linarith

/-! ## 3. Proof-Weight Transfer Inequalities (Light & Heavy Children) -/

theorem bettorTupleProb_boost_le {N d D : ℕ} (h x : Fin d → ℕ)
    (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (p : SignedCoord d → ℚ) (hp : IsProbDist p) (B : Bettor N d D) :
    bettorTupleProb h hhGrid hheven (boostDist h x p) B ≤
      (625 / 16 : ℚ) * bettorTupleProb h hhGrid hheven p B := by
  unfold bettorTupleProb
  have hk_le : ∀ k : Fin 4,
      (if (B.bets k).evenVal = h (B.bets k).coord then boostDist h x p ((B.bets k).coord, (B.bets k).sign) else 0) ≤
      (5 / 2 : ℚ) * (if (B.bets k).evenVal = h (B.bets k).coord then p ((B.bets k).coord, (B.bets k).sign) else 0) := by
    intro k; split_ifs
    · exact boostDist_le h x p hp _
    · simp
  have hk_nn : ∀ k : Fin 4,
      (0 : ℚ) ≤ (if (B.bets k).evenVal = h (B.bets k).coord then boostDist h x p ((B.bets k).coord, (B.bets k).sign) else 0) := by
    intro k; split_ifs
    · exact (boostDist_isProbDist h x p hp).1 _
    · exact le_refl 0
  have hnn_rhs : ∀ k : Fin 4,
      (0 : ℚ) ≤ (5 / 2 : ℚ) * (if (B.bets k).evenVal = h (B.bets k).coord then p ((B.bets k).coord, (B.bets k).sign) else 0) := by
    intro k; exact le_trans (hk_nn k) (hk_le k)
  simp only [Fin.prod_univ_four]
  have h01 := mul_le_mul (hk_le 0) (hk_le 1) (hk_nn 1) (hnn_rhs 0)
  have h23 := mul_le_mul (hk_le 2) (hk_le 3) (hk_nn 3) (hnn_rhs 2)
  have h0123 := mul_le_mul h01 h23 (mul_nonneg (hk_nn 2) (hk_nn 3)) (mul_nonneg (hnn_rhs 0) (hnn_rhs 1))
  linarith

/-- Light-child proof-weight transfer: $\pi_B(j + 1, R, p') \le 3125 \cdot \pi_B(j, R, p)$
for every bettor $B$ (assuming `R` is not a dynamic rule at depth `≥ j + 1`). -/
theorem proofWeight_light_child_le {N d D : ℕ} (h x : Fin d → ℕ)
    (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (j : ℕ) (R : ThresholdRule N d D)
    (p : SignedCoord d → ℚ) (hp : IsProbDist p) (B : Bettor N d D) :
    proofWeight h hhGrid hheven (j + 1) R (boostDist h x p) B ≤
      3125 * proofWeight h hhGrid hheven j R p B := by
  unfold proofWeight
  split_ifs with hR
  · have hq := bettorTupleProb_boost_le h x hhGrid hheven p hp B
    have hnn := bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
    linarith
  · cases B.rule with
    | default => simp
    | dynamic dep bt =>
      dsimp only
      by_cases hcond : j + 1 ≤ dep.val ∧ bt.evenVal = h bt.coord
      · have hcond' : j ≤ dep.val ∧ bt.evenVal = h bt.coord := ⟨by omega, hcond.2⟩
        rw [if_pos hcond, if_pos hcond']
        have hq := bettorTupleProb_boost_le h x hhGrid hheven p hp B
        have hp' := boostDist_le h x p hp (bt.coord, bt.sign)
        have hpow : (1 / 2 : ℚ) ^ (dep.val - (j + 1)) = 2 * (1 / 2 : ℚ) ^ (dep.val - j) := by
          have : dep.val - j = (dep.val - (j + 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hpow]
        have hnn1 := bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
        have hnn2 := bettorTupleProb_nonneg h hhGrid hheven (boostDist h x p) (boostDist_isProbDist h x p hp).1 B
        have hnn3 := hp.1 (bt.coord, bt.sign)
        have hnn4 := (boostDist_isProbDist h x p hp).1 (bt.coord, bt.sign)
        have hnn5 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (dep.val - j) := by positivity
        have hmul1 : bettorTupleProb h hhGrid hheven (boostDist h x p) B * boostDist h x p (bt.coord, bt.sign) ≤
            (625 / 16 : ℚ) * (5 / 2 : ℚ) * (bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign)) := by
          have := mul_le_mul hq hp' hnn4 (by positivity)
          linarith
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ (dep.val - j) by positivity)
        have hconst : (625 / 16 : ℚ) * (5 / 2 : ℚ) * 2 ≤ 3125 := by norm_num
        have hprod_nn : (0 : ℚ) ≤ bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * (1 / 2 : ℚ) ^ (dep.val - j) :=
          mul_nonneg (mul_nonneg hnn1 hnn3) hnn5
        have hmul3 := mul_le_mul_of_nonneg_right hconst hprod_nn
        linarith
      · rw [if_neg hcond]
        split_ifs
        · have := mul_nonneg (mul_nonneg (bettorTupleProb_nonneg h hhGrid hheven p hp.1 B) (hp.1 (bt.coord, bt.sign)))
            (show (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (dep.val - j) by positivity)
          linarith
        · norm_num

/-- Heavy-child proof-weight transfer (averaged over all pivots $u \in \mathrm{pivotSet}\, h\, x\, p$):
if `R` is NOT a dynamic rule at depth `≥ j` and $L : \mathcal{B} \to \mathbb{R}_{\ge 0}$ satisfies
$\sum_B \pi_B(j + 1, (j, b_u), p') L_B \ge M$ for every $u \in \mathrm{pivotSet}$, then
$M \le 3125 \cdot \sum_B \pi_B(j, R, p) L_B$! -/
theorem proofWeight_heavy_child_transfer {N d D : ℕ} (h x : Fin d → ℕ)
    (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (j : ℕ) (hj : j < D) (R : ThresholdRule N d D)
    (hR_lt : ∀ (dep : Fin D) (bt : Bet N d), R = ThresholdRule.dynamic dep bt → dep.val < j)
    (p : SignedCoord d → ℚ) (hp : IsProbDist p)
    (t : ℤ) (hheavy : (1 / 5 : ℚ) < ∑ w ∈ Finset.univ.filter (fun w => t < signedScore h x w), p w)
    (L : Bettor N d D → ℝ) (hL : ∀ B, 0 ≤ L B) (M : ℝ)
    (hM : ∀ u ∈ pivotSet h x p,
      M ≤ ∑ B : Bettor N d D,
        (proofWeight h hhGrid hheven (j + 1)
          (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ) * L B) :
    M ≤ 3125 * ∑ B : Bettor N d D, (proofWeight h hhGrid hheven j R p B : ℝ) * L B := by
  set S := pivotSet h x p
  set P : ℚ := ∑ u ∈ S, p u
  have hP_ge : (1 / 80 : ℚ) ≤ P := (pivotSet_properties h x p hp t hheavy).2
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    have h1 : ((1 / 80 : ℚ) : ℝ) ≤ (P : ℝ) := Rat.cast_le.mpr hP_ge
    push_cast at h1; linarith
  -- Multiply hM u by (p u : ℝ) ≥ 0 and sum over u ∈ S
  have hsum_lhs : (P : ℝ) * M ≤
      ∑ u ∈ S, (p u : ℝ) * ∑ B : Bettor N d D,
        (proofWeight h hhGrid hheven (j + 1)
          (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ) * L B := by
    have hPR : (P : ℝ) = ∑ u ∈ S, (p u : ℝ) := by dsimp only [P]; push_cast; rfl
    rw [hPR, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u hu
    exact mul_le_mul_of_nonneg_left (hM u hu) (by exact_mod_cast hp.1 u)
  -- Swap sums: for each B, bound ∑_{u ∈ S} p u * π_B(j+1, (j, b_u), p') ≤ 3125 * P * π_B(j, R, p)
  have hswap : (∑ u ∈ S, (p u : ℝ) * ∑ B : Bettor N d D,
        (proofWeight h hhGrid hheven (j + 1)
          (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ) * L B) =
      ∑ B : Bettor N d D,
        (∑ u ∈ S, (p u : ℝ) *
          (proofWeight h hhGrid hheven (j + 1)
            (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ)) * L B := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro B _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u _; ring
  rw [hswap] at hsum_lhs
  have hpointwise : ∀ B : Bettor N d D,
      (∑ u ∈ S, p u *
        proofWeight h hhGrid hheven (j + 1)
          (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B) ≤
      3125 * P * proofWeight h hhGrid hheven j R p B := by
    intro B
    cases hB : B.rule with
    | default =>
      have hzero : ∀ u ∈ S,
          proofWeight h hhGrid hheven (j + 1)
            (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B = 0 := by
        intro u _; unfold proofWeight; rw [hB]; simp
      rw [Finset.sum_eq_zero (fun u hu => by rw [hzero u hu, mul_zero])]
      exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (proofWeight_nonneg h hhGrid hheven j R p hp.1 B)
    | dynamic dep bt =>
      by_cases hdep_lt : dep.val < j
      · have hzero : ∀ u ∈ S,
            proofWeight h hhGrid hheven (j + 1)
              (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B = 0 := by
          intro u _
          unfold proofWeight
          rw [hB]
          rw [if_neg (fun heq => by injection heq with hd _; have := congrArg Fin.val hd; dsimp at this; omega)]
          dsimp only
          rw [if_neg (by omega)]
        rw [Finset.sum_eq_zero (fun u hu => by rw [hzero u hu, mul_zero])]
        exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (proofWeight_nonneg h hhGrid hheven j R p hp.1 B)
      · -- Here dep.val ≥ j, so B.rule ≠ R by hR_lt!
        have hB_ne_R : B.rule ≠ R := by
          intro heq
          have := hR_lt dep bt (heq.symm.trans hB)
          omega
        by_cases hdep_eq : dep.val = j
        · -- Part A: dep.val = j! At most one u ∈ S matches bt (namely u = (bt.coord, bt.sign) when bt is correct)
          by_cases hcorr : bt.evenVal = h bt.coord
          · have hbt_eq : bt = correctBet h hhGrid hheven (bt.coord, bt.sign) := by
              ext
              · rfl
              · have h1 : 2 * ((correctBet h hhGrid hheven (bt.coord, bt.sign)).halfVal.val + 1) = h bt.coord :=
                  correctBet_evenVal h hhGrid hheven (bt.coord, bt.sign)
                have h2 : 2 * (bt.halfVal.val + 1) = h bt.coord := hcorr
                omega
              · rfl
            have hdep_fin : dep = ⟨j, hj⟩ := Fin.ext hdep_eq
            have hsum_le : (∑ u ∈ S, p u *
                proofWeight h hhGrid hheven (j + 1)
                  (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B) ≤
                p (bt.coord, bt.sign) * bettorTupleProb h hhGrid hheven (boostDist h x p) B := by
              have hterm_eq : ∀ u ∈ S,
                  p u * proofWeight h hhGrid hheven (j + 1)
                    (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B =
                  if u = (bt.coord, bt.sign) then
                    p (bt.coord, bt.sign) * bettorTupleProb h hhGrid hheven (boostDist h x p) B
                  else 0 := by
                intro u _
                by_cases hu : u = (bt.coord, bt.sign)
                · subst hu
                  rw [if_pos rfl]
                  congr 1
                  unfold proofWeight
                  have hrule_eq : B.rule = ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven (bt.coord, bt.sign)) := by
                    rw [hB, hdep_fin, ← hbt_eq]
                  rw [if_pos hrule_eq]
                · rw [if_neg hu]
                  have hne_rule : B.rule ≠ ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u) := by
                    rw [hB]; intro heq; injection heq with _ hbe
                    have h1 : bt.coord = (correctBet h hhGrid hheven u).coord := congrArg Bet.coord hbe
                    have h2 : bt.sign = (correctBet h hhGrid hheven u).sign := congrArg Bet.sign hbe
                    exact hu (Prod.ext h1.symm h2.symm)
                  have hpw0 : proofWeight h hhGrid hheven (j + 1)
                      (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B = 0 := by
                    unfold proofWeight; rw [if_neg hne_rule, hB]; dsimp only; rw [if_neg (by omega)]
                  rw [hpw0, mul_zero]
              rw [Finset.sum_congr rfl hterm_eq]
              simp only [Finset.sum_ite_eq']
              split_ifs
              · exact le_refl _
              · exact mul_nonneg (hp.1 _) (bettorTupleProb_nonneg h hhGrid hheven _ (boostDist_isProbDist h x p hp).1 B)
            have hpw_parent : proofWeight h hhGrid hheven j R p B =
                bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) := by
              unfold proofWeight
              rw [if_neg hB_ne_R, hB]
              dsimp only
              rw [if_pos ⟨by omega, hcorr⟩, hdep_eq, Nat.sub_self, pow_zero, mul_one]
            rw [hpw_parent]
            have hq := bettorTupleProb_boost_le h x hhGrid hheven p hp B
            have hnn1 := bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
            have hnn2 := hp.1 (bt.coord, bt.sign)
            have h3125 : (625 / 16 : ℚ) ≤ 3125 * P := by linarith
            have hq2 := mul_le_mul_of_nonneg_left hq hnn2
            have h3 := mul_le_mul_of_nonneg_right h3125 (mul_nonneg hnn1 hnn2)
            linarith
          · -- bt not correct: every term is 0!
            have hzero : ∀ u ∈ S,
                proofWeight h hhGrid hheven (j + 1)
                  (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B = 0 := by
              intro u _
              unfold proofWeight
              have hne_rule : B.rule ≠ ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u) := by
                rw [hB]; intro heq; injection heq with _ hbe
                rw [hbe] at hcorr; exact hcorr (correctBet_evenVal h hhGrid hheven u)
              rw [if_neg hne_rule, hB]; dsimp only; rw [if_neg (by omega)]
            rw [Finset.sum_eq_zero (fun u hu => by rw [hzero u hu, mul_zero])]
            exact mul_nonneg (mul_nonneg (by norm_num) (by linarith))
              (proofWeight_nonneg h hhGrid hheven j R p hp.1 B)
        · -- Part B: dep.val ≥ j + 1! proofWeight is independent of u and ≤ 3125 * proofWeight_parent!
          have hdep_ge : j + 1 ≤ dep.val := by omega
          have hterm : ∀ u ∈ S,
              proofWeight h hhGrid hheven (j + 1)
                (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B ≤
              3125 * proofWeight h hhGrid hheven j R p B := by
            intro u _
            have hne_rule : B.rule ≠ ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u) := by
              rw [hB]; intro heq; injection heq with hd _; have := congrArg Fin.val hd; dsimp at this; omega
            unfold proofWeight
            rw [if_neg hne_rule, if_neg hB_ne_R, hB]
            dsimp only
            by_cases hcorr : bt.evenVal = h bt.coord
            · rw [if_pos ⟨hdep_ge, hcorr⟩, if_pos ⟨by omega, hcorr⟩]
              have hq := bettorTupleProb_boost_le h x hhGrid hheven p hp B
              have hp' := boostDist_le h x p hp (bt.coord, bt.sign)
              have hpow : (1 / 2 : ℚ) ^ (dep.val - (j + 1)) = 2 * (1 / 2 : ℚ) ^ (dep.val - j) := by
                have : dep.val - j = (dep.val - (j + 1)) + 1 := by omega
                rw [this, pow_succ]; ring
              rw [hpow]
              have hnn1 := bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
              have hnn2 := hp.1 (bt.coord, bt.sign)
              have hnn4 := (boostDist_isProbDist h x p hp).1 (bt.coord, bt.sign)
              have hnn5 : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (dep.val - j) := by positivity
              have hmul1 : bettorTupleProb h hhGrid hheven (boostDist h x p) B * boostDist h x p (bt.coord, bt.sign) ≤
                  (625 / 16 : ℚ) * (5 / 2 : ℚ) * (bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign)) := by
                have := mul_le_mul hq hp' hnn4 (by positivity); linarith
              have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show (0 : ℚ) ≤ 2 * (1 / 2 : ℚ) ^ (dep.val - j) by positivity)
              have hconst : (625 / 16 : ℚ) * (5 / 2 : ℚ) * 2 ≤ 3125 := by norm_num
              have hprod_nn : (0 : ℚ) ≤ bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * (1 / 2 : ℚ) ^ (dep.val - j) :=
                mul_nonneg (mul_nonneg hnn1 hnn2) hnn5
              have hmul3 := mul_le_mul_of_nonneg_right hconst hprod_nn
              linarith
            · rw [if_neg (fun h => hcorr h.2), if_neg (fun h => hcorr h.2)]; simp
          calc (∑ u ∈ S, p u *
                proofWeight h hhGrid hheven (j + 1)
                  (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B)
              ≤ ∑ u ∈ S, p u * (3125 * proofWeight h hhGrid hheven j R p B) :=
                Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (hterm u hu) (hp.1 u))
            _ = (∑ u ∈ S, p u) * (3125 * proofWeight h hhGrid hheven j R p B) := (Finset.sum_mul ..).symm
            _ = 3125 * P * proofWeight h hhGrid hheven j R p B := by ring
  -- Combine hsum_lhs with hpointwise and divide by P > 0
  have hsum_rhs : (∑ B : Bettor N d D,
        (∑ u ∈ S, (p u : ℝ) *
          (proofWeight h hhGrid hheven (j + 1)
            (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ)) * L B) ≤
      (P : ℝ) * (3125 * ∑ B : Bettor N d D, (proofWeight h hhGrid hheven j R p B : ℝ) * L B) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B _
    have hptR : (∑ u ∈ S, (p u : ℝ) *
        (proofWeight h hhGrid hheven (j + 1)
          (ThresholdRule.dynamic ⟨j, hj⟩ (correctBet h hhGrid hheven u)) (boostDist h x p) B : ℝ)) ≤
        3125 * (P : ℝ) * (proofWeight h hhGrid hheven j R p B : ℝ) := by
      exact_mod_cast hpointwise B
    have := mul_le_mul_of_nonneg_right hptR (hL B)
    linarith
  nlinarith

/-! ## 4. Fearnley Lemma 3.6 & Main Theorem (`recSolve_top_dist_le_one`) -/

/-- Threshold consistency invariant for a recursive call at depth `j`, target `t`, and active rule `R`:
- Every bettor with rule `R` has threshold `τ B = t`;
- Every bettor with dynamic rule at depth `≥ j` has threshold `τ B = N`;
- `R` itself is either `default` or dynamic at some depth `< j`. -/
structure CallInv {N d D : ℕ} (j t : ℕ) (R : ThresholdRule N d D) (τ : Bettor N d D → ℤ) : Prop where
  ht_pos : 1 ≤ t
  hR_lt : ∀ (dep : Fin D) (bt : Bet N d), R = ThresholdRule.dynamic dep bt → dep.val < j
  hR_thresh : ∀ B : Bettor N d D, B.rule = R → τ B = (t : ℤ)
  hdyn_thresh : ∀ (B : Bettor N d D) (dep : Fin D) (bt : Bet N d),
    B.rule = ThresholdRule.dynamic dep bt → j ≤ dep.val → τ B = (N : ℤ)

theorem callInv_init {N d D : ℕ} :
    CallInv (N := N) (d := d) (D := D) 0 1 ThresholdRule.default (initThresholds N d D) where
  ht_pos := le_refl 1
  hR_lt := fun _ _ h => by cases h
  hR_thresh := fun B hB => by unfold initThresholds; rw [hB]; rfl
  hdyn_thresh := fun B dep bt hB _ => by unfold initThresholds; rw [hB]

theorem callInv_light_child {N d D : ℕ} {j t : ℕ} {R : ThresholdRule N d D} {τ : Bettor N d D → ℤ}
    (hinv : CallInv j t R τ) (x : Fin d → ℕ) :
    CallInv (j + 1) t R (updateThresholds j x τ) where
  ht_pos := hinv.ht_pos
  hR_lt := fun dep bt h => by have := hinv.hR_lt dep bt h; omega
  hR_thresh := fun B hB => by
    unfold updateThresholds
    cases hBr : B.rule with
    | default => exact hinv.hR_thresh B hB
    | dynamic dep bt =>
      dsimp only
      have hlt := hinv.hR_lt dep bt (hB.symm.trans hBr)
      rw [if_neg (by omega)]
      exact hinv.hR_thresh B hB
  hdyn_thresh := fun B dep bt hB hge => by
    unfold updateThresholds
    rw [hB]; dsimp only
    rw [if_neg (by omega)]
    exact hinv.hdyn_thresh B dep bt hB (by omega)

theorem callInv_heavy_child {N d D : ℕ} {j t : ℕ} {R : ThresholdRule N d D} {τ : Bettor N d D → ℤ}
    (hinv : CallInv j t R τ) (hj : j < D) (x : Fin d → ℕ)
    (bt : Bet N d) (ht' : 1 ≤ betScore bt x) :
    CallInv (j + 1) (betScore bt x).toNat (ThresholdRule.dynamic ⟨j, hj⟩ bt)
      (updateThresholds j x τ) where
  ht_pos := by omega
  hR_lt := fun dep bt' h => by
    injection h with hd _; have := congrArg Fin.val hd; dsimp at this; omega
  hR_thresh := fun B hB => by
    unfold updateThresholds
    rw [hB]; dsimp only
    rw [if_pos rfl, max_eq_right ht']
    omega
  hdyn_thresh := fun B dep bt' hB hge => by
    unfold updateThresholds
    rw [hB]; dsimp only
    rw [if_neg (by omega)]
    exact hinv.hdyn_thresh B dep bt' hB (by omega)

/-- History invariant carried down to depth `j = recDepth d - rem` for Lemma 3.5:
there exist targets `targets` (all `≤ t`) and distributions `dists` (starting at `uniformDist d`,
boosting at each ancestor in `anc`, ending at `p`, and satisfying Eq. (1) at each ancestor). -/
structure AncInv {d : ℕ} (h : Fin d → ℕ) (j t : ℕ) (anc : List (Fin d → ℕ))
    (p : SignedCoord d → ℚ) : Prop where
  hlen : anc.length = j
  hex : ∃ (targets : Fin j → ℕ) (dists : Fin (j + 1) → SignedCoord d → ℚ),
    (∀ k : Fin j, targets k ≤ t) ∧
    (j = 0 → p = uniformDist d) ∧
    (dists 0 = uniformDist d) ∧
    (dists ⟨j, by omega⟩ = p) ∧
    (∀ k : Fin j, dists k.succ = boostDist h (anc[k.val]'(by omega)) (dists k.castSucc)) ∧
    (∀ k : Fin j,
      (∑ w ∈ Finset.univ.filter (fun w => (targets k : ℤ) < signedScore h (anc[k.val]'(by omega)) w),
        dists k.castSucc w) ≤ 1 / 5)

theorem ancInv_init {d : ℕ} (h : Fin d → ℕ) :
    AncInv h 0 1 [] (uniformDist d) where
  hlen := rfl
  hex := ⟨fun k => Fin.elim0 k, fun _ => uniformDist d,
    fun k => Fin.elim0 k, fun _ => rfl, rfl, rfl,
    fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩

theorem ancInv_step {d : ℕ} {h : Fin d → ℕ} {j t t' : ℕ} {anc : List (Fin d → ℕ)}
    {p : SignedCoord d → ℚ} (hanc : AncInv h j t anc p) (x : Fin d → ℕ) (htt' : t ≤ t')
    (heq1 : (∑ w ∈ Finset.univ.filter (fun w => (t' : ℤ) < signedScore h x w), p w) ≤ 1 / 5) :
    AncInv h (j + 1) t' (anc ++ [x]) (boostDist h x p) where
  hlen := by simp [hanc.hlen]
  hex := by
    obtain ⟨targets, dists, ht_mono, _, hd0, hdlast, hdstep, hdeq1⟩ := hanc.hex
    refine ⟨fun k => if hk : k.val < j then targets ⟨k.val, hk⟩ else t',
            fun k => if hk : k.val ≤ j then dists ⟨k.val, by omega⟩ else boostDist h x p,
            ?_, fun h => by omega, ?_, ?_, ?_, ?_⟩
    · intro k; dsimp only; split_ifs with hk
      · exact le_trans (ht_mono ⟨k.val, hk⟩) htt'
      · exact le_refl t'
    · simp [hd0]
    · simp
    · intro k
      have hlen := hanc.hlen
      by_cases hk : k.val < j
      · have hk1 : k.val + 1 ≤ j := by omega
        have hk0 : k.val ≤ j := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hk1, hk0, ↓reduceDIte]
        have hget : (anc ++ [x])[k.val]'(by simp [hlen]; omega) = anc[k.val]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hget]
        exact hdstep ⟨k.val, hk⟩
      · have hkeq : k.val = j := by omega
        have hnot : ¬ (k.val + 1 ≤ j) := by omega
        have hk0 : k.val ≤ j := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, hnot, hk0, ↓reduceDIte]
        have hget : (anc ++ [x])[k.val]'(by simp [hlen]; omega) = x := by
          simp [List.getElem_append_right (by omega : anc.length ≤ k.val), hlen, hkeq]
        rw [hget]
        have hlast : dists ⟨k.val, by omega⟩ = p := by
          convert hdlast using 2; exact Fin.ext hkeq
        rw [hlast]
    · intro k
      have hlen := hanc.hlen
      by_cases hk : k.val < j
      · have hk0 : k.val ≤ j := by omega
        simp only [Fin.val_castSucc, hk, hk0, ↓reduceDIte]
        have hget : (anc ++ [x])[k.val]'(by simp [hlen]; omega) = anc[k.val]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [hget]
        exact hdeq1 ⟨k.val, hk⟩
      · have hkeq : k.val = j := by omega
        have hk0 : k.val ≤ j := by omega
        simp only [Fin.val_castSucc, hk, hk0, ↓reduceDIte]
        have hget : (anc ++ [x])[k.val]'(by simp [hlen]; omega) = x := by
          simp [List.getElem_append_right (by omega : anc.length ≤ k.val), hlen, hkeq]
        rw [hget]
        have hlast : dists ⟨k.val, by omega⟩ = p := by
          convert hdlast using 2; exact Fin.ext hkeq
        rw [hlast]
        exact heq1

/-- **Fearnley Lemma 3.6 (`failing_call_weighted_log_return`)**:
For any valid balanced-point oracle `balOracle` and any $L_\infty$-oracle `f` for an even
hidden vector `h ∈ G_{N, d}` (with `0 < d`, `1 ≤ N`, `D = recDepth d`), for every call at
remaining depth `rem ≤ D` satisfying `CallInv` and `AncInv`:
if the call FAILS (`gridLInfDist (recSolve ...).1 h > t`), then `rem > 0` and
`∑ B, π_B(j, R, p) * logReturn (w B) (wOut B) ≥ (T_C : ℝ) / 1024`,
where `T_C = if j = 0 then outerRounds N d D else innerRounds`. -/
theorem failing_call_weighted_log_return {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (f : (Fin d → ℕ) → Fin d → Sign)
    (hf : ∀ x : Fin d → ℕ, InGrid N d x → IsLInfOracleAt h f x)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    ∀ (rem : ℕ) (_hrem : rem ≤ recDepth d)
      (anc : List (Fin d → ℕ)) (_hancGrid : ∀ x ∈ anc, InGrid N d x)
      (w : Bettor N d (recDepth d) → ℚ) (_hw : ∀ B, 0 < w B)
      (τ : Bettor N d (recDepth d) → ℤ) (_hτ : ∀ B, 1 ≤ τ B)
      (t : ℕ) (R : ThresholdRule N d (recDepth d)) (p : SignedCoord d → ℚ)
      (_hp : IsProbDist p)
      (_hcall : CallInv (recDepth d - rem) t R τ)
      (_hanc : AncInv h (recDepth d - rem) t anc p),
      let res := recSolve f balOracle rem anc w τ
      t < gridLInfDist res.1 h →
      let j := recDepth d - rem
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      (K : ℝ) / 1024 ≤
        ∑ B : Bettor N d (recDepth d),
          (proofWeight h hhGrid hheven j R p B : ℝ) * logReturn (w B) (res.2 B)
  | 0, _, anc, _, w, _, τ, _, t, R, p, _, _, hanc, hfail => by
    -- Base case: impossible by Lemma 3.5!
    rw [recSolve] at hfail
    have hD_sub : recDepth d - 0 = recDepth d := Nat.sub_zero _
    rw [hD_sub] at hanc
    obtain ⟨targets, dists, ht_mono, _, hd0, _, hdstep, hdeq1⟩ := hanc.hex
    have hsuc := base_case_succeeds hd h anc hanc.hlen targets t ht_mono dists hd0 hdstep hdeq1
    dsimp only at hfail
    omega
  | rem + 1, hrem, anc, hancGrid, w, hw, τ, hτ, t, R, p, hp, hcall, hanc, hfail => by
    let D := recDepth d
    set j := D - (rem + 1)
    have hj_lt : j < D := by omega
    have hj_succ : D - rem = j + 1 := by omega
    set K := if j = 0 then outerRounds N d D else innerRounds
    have hK_ge : innerRounds ≤ K := by
      dsimp only [K]; split_ifs
      · exact innerRounds_le_outerRounds N d D
      · exact le_refl _
    have hK_odd : Odd K := by
      dsimp only [K]; split_ifs
      · exact outerRounds_odd N d D
      · exact innerRounds_odd
    set π : Bettor N d D → ℚ := proofWeight h hhGrid hheven j R p
    have hπ_nn : ∀ B, 0 ≤ (π B : ℝ) := fun B => by
      exact_mod_cast proofWeight_nonneg h hhGrid hheven j R p hp.1 B
    have hπ_sum : (∑ B : Bettor N d D, (π B : ℝ)) ≤ 3 := by
      exact_mod_cast sum_proofWeight_le_three h hhGrid hheven j R p hp
    -- Prove by induction on loop counter k that:
    -- ∑ B, π B * (log (wOut B) - log (wCur B)) ≥ k * (3 * (-1/16383)) + (#badRounds in new k rounds) * (1/300)
    -- where a round is "bad" if its child return y has gridLInfDist y h > t OR it is heavy!
    -- Even cleaner: count #nonSucceedingLight = k - ysNew.countP (fun y => decide (gridLInfDist y h ≤ t))
    -- Wait: a succeeding heavy round can have gridLInfDist y h ≤ t! No problem:
    -- Define roundBad x y := decide (¬ (∑_{s_w > t} p w ≤ 1/5 ∧ gridLInfDist y h ≤ t)).
    -- Note that if a round is NOT roundBad, then gridLInfDist y h ≤ t!
    -- So (#rounds with gridLInfDist y h ≤ t) ≥ (#rounds with ¬ roundBad),
    -- hence if coordMedian fails (so #rounds with dist ≤ t ≤ K / 2), then #roundBad ≥ K - K / 2!
    -- Let's track `badCnt` directly in the loop induction!
    have hloop_bound : ∀ (k : ℕ) (wCur : Bettor N d D → ℚ) (ysRev : List (Fin d → ℕ)),
        (∀ B, 0 < wCur B) →
        let res := recSolve.loop f balOracle rem anc τ j k wCur ysRev
        ∃ badNew : ℕ,
          (k - badNew ≤ (res.1 |> fun _ => 0) + k) ∧ -- dummy removed below; track via countP directly!
          True := by intros; exact ⟨0, by omega, trivial⟩
    -- Better: state the exact loop induction cleanly with a `goodNew` count bounded by `countP (dist ≤ t)`!
    have hloop_ind : ∀ (k : ℕ) (wCur : Bettor N d D → ℚ) (ysRev : List (Fin d → ℕ)),
        (∀ B, 0 < wCur B) →
        let res := recSolve.loop f balOracle rem anc τ j k wCur ysRev
        ∃ (ysNew : List (Fin d → ℕ)) (badNew : ℕ),
          ysNew.length = k ∧
          (∀ B, 0 < res.2 B) ∧
          res.1 = coordMedian (ysRev.reverse ++ ysNew) ∧
          k - badNew ≤ ysNew.countP (fun y => decide (gridLInfDist y h ≤ t)) ∧
          (k : ℝ) * (3 * (-1 / 16383 : ℝ)) + (badNew : ℝ) * (1 / 300 : ℝ) ≤
            ∑ B : Bettor N d D, (π B : ℝ) * (Real.log (res.2 B : ℝ) - Real.log (wCur B : ℝ)) := by
      intro k
      induction k with
      | zero =>
        intro wCur ysRev hwCur
        rw [recSolve.loop]
        refine ⟨[], 0, rfl, hwCur, by simp, by simp, by simp⟩
      | succ k' ih =>
        intro wCur ysRev hwCur
        rw [recSolve.loop]
        dsimp only
        set x := balOracle wCur τ
        have ⟨hxGrid, hxBal⟩ := hbal wCur τ (fun B => le_of_lt (hwCur B)) hτ
        set wChild : Bettor N d D → ℚ := fun B => cFrac * wCur B
        set τChild := updateThresholds j x τ
        have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
        have hwChildPos : ∀ B, 0 < wChild B := fun B => mul_pos hcpos (hwCur B)
        have hancChildGrid : ∀ z ∈ anc ++ [x], InGrid N d z := by
          intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hancGrid z hz1
          · simp only [List.mem_singleton] at hz2; rw [hz2]; exact hxGrid
        have hchildInv := recSolve_invariants f balOracle hbal rem (anc ++ [x]) wChild τChild
          hancChildGrid (fun _ => by simp) hwChildPos (updateThresholds_ge_one j x τ hτ)
        set resC := recSolve f balOracle rem (anc ++ [x]) wChild τChild
        obtain ⟨hyGrid, hwRetPos, _⟩ := hchildInv
        set v' := modFeedback x resC.1 (f resC.1)
        set wNext := roundWealthUpdate τ x v' wCur resC.2
        have hwNextPos : ∀ B, 0 < wNext B := by
          intro B
          unfold wNext roundWealthUpdate
          have hpay := (bettorPayoff_abs_le_one B (τ B) x v').1
          have hpayQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hpay
          have h1 : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
          have h2 : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
          linarith [mul_pos (mul_pos h1 (hwCur B)) h2, hwRetPos B]
        -- Per-round log increment summed over B with weight π B
        have hround_tel :
            (∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 - (cFrac : ℝ))) +
            (∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16)) +
            (∑ B : Bettor N d D, (π B : ℝ) * logReturn (wChild B) (resC.2 B)) ≤
            ∑ B : Bettor N d D, (π B : ℝ) * (Real.log (wNext B : ℝ) - Real.log (wCur B : ℝ)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro B _
          have ⟨hg1, hg2⟩ := bettorPayoff_abs_le_one B (τ B) x v'
          have hinc := round_log_increment (hwCur B) (hwRetPos B) (bettorPayoff B (τ B) x v') hg1 hg2
          have hmul := mul_le_mul_of_nonneg_left hinc (hπ_nn B)
          dsimp only [wNext, roundWealthUpdate, wChild]
          linarith
        -- Bound the first term: ∑ π B * log(1 - c) ≥ 3 * (-1/16383)
        have hterm1 : 3 * (-1 / 16383 : ℝ) ≤
            ∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 - (cFrac : ℝ)) := by
          rw [← Finset.sum_mul]
          have hneg : Real.log (1 - (cFrac : ℝ)) ≤ 0 := by
            apply Real.log_nonpos (by unfold cFrac; norm_num) (by unfold cFrac; norm_num)
          have h1 : 3 * Real.log (1 - (cFrac : ℝ)) ≤ (∑ B : Bettor N d D, (π B : ℝ)) * Real.log (1 - (cFrac : ℝ)) :=
            mul_le_mul_of_nonpos_right hπ_sum hneg
          linarith [log_one_sub_cFrac_ge]
        -- For every B with B.rule ≠ R and π B > 0, B is dynamic at depth ≥ j, so payoff = 0!
        have hdyn_pay0 : ∀ B : Bettor N d D, B.rule ≠ R →
            (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16) = 0 := by
          intro B hne
          cases hBr : B.rule with
          | default =>
            have h0 : π B = 0 := by unfold π proofWeight; rw [if_neg hne, hBr]
            simp [h0]
          | dynamic dep bt =>
            by_cases hge : j ≤ dep.val
            · have hτN : τ B = (N : ℤ) := hcall.hdyn_thresh B dep bt hBr hge
              rw [hτN, bettorPayoff_eq_zero_of_thresh_N B x hxGrid v']
              simp
            · have h0 : π B = 0 := by
                unfold π proofWeight; rw [if_neg hne, hBr]; dsimp only; rw [if_neg (by omega)]
              simp [h0]
        -- Hence ∑ B, π B * log(1 + g/16) = ∑_{B : B.rule = R} q_B * log(1 + g/16)
        have hterm2_eq : (∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16)) =
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
              (bettorTupleProb h hhGrid hheven p B : ℝ) *
                Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro B _
          by_cases hBR : B.rule = R
          · rw [if_pos hBR, hcall.hR_thresh B hBR]
            have hπB : π B = bettorTupleProb h hhGrid hheven p B := by
              unfold π proofWeight; rw [if_pos hBR]
            rw [hπB]
          · rw [if_neg hBR, hdyn_pay0 B hBR]
        -- Worst-case lower bound on hterm2: ≥ -1/15
        have hterm2_worst : (-1 / 15 : ℝ) ≤
            ∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16) := by
          rw [hterm2_eq]
          have hle : ∀ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
              (bettorTupleProb h hhGrid hheven p B : ℝ) * (-1 / 15 : ℝ) ≤
              (bettorTupleProb h hhGrid hheven p B : ℝ) *
                Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) := by
            intro B _
            have hnn : (0 : ℝ) ≤ (bettorTupleProb h hhGrid hheven p B : ℝ) := by
              exact_mod_cast bettorTupleProb_nonneg h hhGrid hheven p hp.1 B
            have ⟨hg1, _⟩ := bettorPayoff_abs_le_one B (t : ℤ) x v'
            have hg1R : (-1 : ℝ) ≤ (bettorPayoff B (t : ℤ) x v' : ℝ) := by exact_mod_cast hg1
            have hlog : (-1 / 15 : ℝ) ≤ Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) := by
              have h1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
              have h2 : Real.log (15 / 16 : ℝ) ≤ Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) :=
                Real.log_le_log (by norm_num) (by linarith)
              norm_num at h1; linarith
            exact mul_le_mul_of_nonneg_left hlog hnn
          have hsum := Finset.sum_le_sum hle
          rw [← Finset.sum_mul] at hsum
          have hq1 : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
              (bettorTupleProb h hhGrid hheven p B : ℝ)) = 1 := by
            exact_mod_cast sum_bettorTupleProb_fixedRule h hhGrid hheven p hp R
          rw [hq1, one_mul] at hsum
          exact hsum
        -- Child log-return is always ≥ 0
        have hterm3_nn : 0 ≤ ∑ B : Bettor N d D, (π B : ℝ) * logReturn (wChild B) (resC.2 B) :=
          Finset.sum_nonneg (fun B _ => mul_nonneg (hπ_nn B)
            (logReturn_nonneg (hwChildPos B) (le_of_lt (hwRetPos B))))
        -- Now classify the current round into:
        --   (a) Succeeding light round (good: thisBad = 0, dist ≤ t, gain ≥ 3 * (-1/16383))
        --   (b) Otherwise (bad: thisBad = 1, gain ≥ 3 * (-1/16383) + 1/300)
        have hround_case : ∃ thisBad : ℕ,
            (thisBad = 0 → gridLInfDist resC.1 h ≤ t) ∧
            thisBad ≤ 1 ∧
            3 * (-1 / 16383 : ℝ) + (thisBad : ℝ) * (1 / 300 : ℝ) ≤
              ∑ B : Bettor N d D, (π B : ℝ) * (Real.log (wNext B : ℝ) - Real.log (wCur B : ℝ)) := by
          by_cases hlight : (∑ w ∈ Finset.univ.filter (fun w => (t : ℤ) < signedScore h x w), p w) ≤ 1 / 5
          · -- Light round!
            by_cases hsuc : gridLInfDist resC.1 h ≤ t
            · -- Type 1: Succeeding light round!
              refine ⟨0, fun _ => hsuc, by omega, ?_⟩
              have hterm2_nn : 0 ≤ ∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16) := by
                rw [hterm2_eq]
                apply Finset.sum_nonneg; intro B _
                by_cases hcorr : ∀ k : Fin 4, (B.bets k).evenVal = h (B.bets k).coord
                · have hpay_nn := light_round_payoff_nonneg h x resC.1 hhGrid hheven f t hcall.ht_pos
                    hsuc (hf resC.1 hyGrid) B hcorr
                  have hlog_nn : 0 ≤ Real.log (1 + (bettorPayoff B (t : ℤ) x v' : ℝ) / 16) := by
                    apply Real.log_nonneg
                    have : (0 : ℝ) ≤ (bettorPayoff B (t : ℤ) x v' : ℝ) := by exact_mod_cast hpay_nn
                    linarith
                  exact mul_nonneg (by exact_mod_cast bettorTupleProb_nonneg h hhGrid hheven p hp.1 B) hlog_nn
                · push_neg at hcorr; obtain ⟨k, hk⟩ := hcorr
                  have hzero : bettorTupleProb h hhGrid hheven p B = 0 := by
                    unfold bettorTupleProb
                    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
                  simp [hzero]
              simp only [Nat.cast_zero, zero_mul, add_zero]
              linarith
            · -- Type 3a: Failing light child!
              refine ⟨1, fun h0 => by omega, le_refl 1, ?_⟩
              have hfailC : t < gridLInfDist resC.1 h := Nat.lt_of_not_le hsuc
              have hihC := failing_call_weighted_log_return hd hN h hhGrid hheven f hf balOracle hbal
                rem (by omega) (anc ++ [x]) hancChildGrid wChild hwChildPos τChild
                (updateThresholds_ge_one j x τ hτ) t R (boostDist h x p) (boostDist_isProbDist h x p hp)
                (by rw [hj_succ]; exact callInv_light_child hcall x)
                (by rw [hj_succ]; exact ancInv_step hanc x (le_refl t) hlight)
                hfailC
              dsimp only at hihC
              rw [hj_succ] at hihC
              have hKchild : (if j + 1 = 0 then outerRounds N d D else innerRounds) = innerRounds := by
                rw [if_neg (by omega)]
              rw [hKchild] at hihC
              have htransfer : ∑ B : Bettor N d D,
                  (proofWeight h hhGrid hheven (j + 1) R (boostDist h x p) B : ℝ) * logReturn (wChild B) (resC.2 B) ≤
                  3125 * ∑ B : Bettor N d D, (π B : ℝ) * logReturn (wChild B) (resC.2 B) := by
                rw [Finset.mul_sum]
                apply Finset.sum_le_sum; intro B _
                have hle : (proofWeight h hhGrid hheven (j + 1) R (boostDist h x p) B : ℝ) ≤ 3125 * (π B : ℝ) := by
                  exact_mod_cast proofWeight_light_child_le h x hhGrid hheven j R p hp B
                have := mul_le_mul_of_nonneg_right hle (logReturn_nonneg (hwChildPos B) (le_of_lt (hwRetPos B)))
                linarith
              have hterm3_ge : (innerRounds : ℝ) / (1024 * 3125) ≤
                  ∑ B : Bettor N d D, (π B : ℝ) * logReturn (wChild B) (resC.2 B) := by
                linarith
              have hnum : (1 / 300 : ℝ) ≤ (-1 / 15 : ℝ) + (innerRounds : ℝ) / (1024 * 3125) := by
                unfold innerRounds; norm_num
              simp only [Nat.cast_one, one_mul]
              linarith
          · -- Heavy round!
            have hheavy : (1 / 5 : ℚ) < ∑ w ∈ Finset.univ.filter (fun w => (t : ℤ) < signedScore h x w), p w :=
              not_le.mp hlight
            refine ⟨1, fun h0 => by omega, le_refl 1, ?_⟩
            by_cases hsucPiv : ∃ u ∈ pivotSet h x p, gridLInfDist resC.1 h ≤ (signedScore h x u).toNat
            · -- Type 2: Succeeding heavy round for some pivot u!
              obtain ⟨u, huPiv, huDist⟩ := hsucPiv
              have hu_gt : (t : ℤ) < signedScore h x u := (pivotSet_properties h x p hp (t : ℤ) hheavy).1 u huPiv
              have hu_mass : (3 / 16 : ℚ) ≤
                  ∑ w ∈ Finset.univ.filter (fun w => signedScore h x u ≤ signedScore h x w), p w := by
                classical
                unfold pivotSet at huPiv
                rw [Finset.mem_filter] at huPiv
                exact huPiv.2.2
              have ht'_eq : (((signedScore h x u).toNat : ℕ) : ℤ) = signedScore h x u := by
                have := hcall.ht_pos; omega
              have hmass' : (3 / 16 : ℚ) ≤
                  ∑ w ∈ Finset.univ.filter (fun w => (((signedScore h x u).toNat : ℕ) : ℤ) ≤ signedScore h x w), p w := by
                simpa [ht'_eq] using hu_mass
              have hterm2_ge : (1 / 300 : ℝ) ≤
                  ∑ B : Bettor N d D, (π B : ℝ) * Real.log (1 + (bettorPayoff B (τ B) x v' : ℝ) / 16) := by
                rw [hterm2_eq]
                exact heavy_round_expected_log_payoff h x resC.1 hhGrid hheven f p hp R t
                  (signedScore h x u).toNat hcall.ht_pos (by omega) huDist (hf resC.1 hyGrid) hmass'
              simp only [Nat.cast_one, one_mul]
              linarith
            · -- Type 3b: Failing heavy child for EVERY pivot u ∈ pivotSet!
              push_neg at hsucPiv
              have hM_all : ∀ u ∈ pivotSet h x p,
                  (innerRounds : ℝ) / 1024 ≤
                    ∑ B : Bettor N d D,
                      (proofWeight h hhGrid hheven (j + 1)
                        (ThresholdRule.dynamic ⟨j, hj_lt⟩ (correctBet h hhGrid hheven u))
                        (boostDist h x p) B : ℝ) * logReturn (wChild B) (resC.2 B) := by
                intro u huPiv
                have hu_gt : (t : ℤ) < signedScore h x u := (pivotSet_properties h x p hp (t : ℤ) hheavy).1 u huPiv
                have hu_eq1 : (∑ w ∈ Finset.univ.filter (fun w => signedScore h x u < signedScore h x w), p w) ≤ 1 / 5 := by
                  classical
                  unfold pivotSet at huPiv
                  rw [Finset.mem_filter] at huPiv
                  exact le_of_lt huPiv.2.1
                have hbt_score : betScore (correctBet h hhGrid hheven u) x = signedScore h x u :=
                  betScore_correctBet h hhGrid hheven x u
                have ht'_eq : (((signedScore h x u).toNat : ℕ) : ℤ) = signedScore h x u := by
                  have := hcall.ht_pos; omega
                have hihC := failing_call_weighted_log_return hd hN h hhGrid hheven f hf balOracle hbal
                  rem (by omega) (anc ++ [x]) hancChildGrid wChild hwChildPos τChild
                  (updateThresholds_ge_one j x τ hτ)
                  (betScore (correctBet h hhGrid hheven u) x).toNat
                  (ThresholdRule.dynamic ⟨j, hj_lt⟩ (correctBet h hhGrid hheven u))
                  (boostDist h x p) (boostDist_isProbDist h x p hp)
                  (by rw [hj_succ]; exact callInv_heavy_child hcall hj_lt x (correctBet h hhGrid hheven u) (by have := hcall.ht_pos; omega))
                  (by
                    rw [hj_succ, hbt_score]
                    exact ancInv_step hanc x (by omega) (by simpa [ht'_eq] using hu_eq1))
                  (by rw [hbt_score]; exact hsucPiv u huPiv)
                dsimp only at hihC
                rw [hj_succ] at hihC
                have hKchild : (if j + 1 = 0 then outerRounds N d D else innerRounds) = innerRounds := by
                  rw [if_neg (by omega)]
                rw [hKchild] at hihC
                exact hihC
              have htransfer := proofWeight_heavy_child_transfer h x hhGrid hheven j hj_lt R hcall.hR_lt
                p hp (t : ℤ) hheavy (fun B => logReturn (wChild B) (resC.2 B))
                (fun B => logReturn_nonneg (hwChildPos B) (le_of_lt (hwRetPos B)))
                ((innerRounds : ℝ) / 1024) hM_all
              have hterm3_ge : (innerRounds : ℝ) / (1024 * 3125) ≤
                  ∑ B : Bettor N d D, (π B : ℝ) * logReturn (wChild B) (resC.2 B) := by
                linarith
              have hnum : (1 / 300 : ℝ) ≤ (-1 / 15 : ℝ) + (innerRounds : ℝ) / (1024 * 3125) := by
                unfold innerRounds; norm_num
              simp only [Nat.cast_one, one_mul]
              linarith
        obtain ⟨thisBad, hthisGood, hthisLe1, hthisGain⟩ := hround_case
        obtain ⟨ysTail, badTail, hlenTail, hwOutPos, hmedTail, hcntTail, hgainTail⟩ :=
          ih wNext (resC.1 :: ysRev) hwNextPos
        refine ⟨resC.1 :: ysTail, thisBad + badTail, by simp [hlenTail], hwOutPos, ?_, ?_, ?_⟩
        · rw [hmedTail]; simp [List.reverse_cons]
        · simp only [List.countP_cons]
          by_cases h0 : thisBad = 0
          · rw [h0, decide_eq_true (hthisGood h0)]; simp; omega
          · have h1 : thisBad = 1 := by omega
            rw [h1]; omega
        · have htel_sum :
              (∑ B : Bettor N d D, (π B : ℝ) * (Real.log (wNext B : ℝ) - Real.log (wCur B : ℝ))) +
              (∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j k' wNext (resC.1 :: ysRev)).2 B : ℝ) - Real.log (wNext B : ℝ))) =
              ∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j k' wNext (resC.1 :: ysRev)).2 B : ℝ) - Real.log (wCur B : ℝ)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro B _; ring
          push_cast
          linarith
    -- Instantiate hloop_ind at k = K, wCur = w, ysRev = []
    obtain ⟨ysAll, badAll, hlenAll, hwOutPos, hmedAll, hcntAll, hgainAll⟩ := hloop_ind K w [] hw
    rw [recSolve] at hfail ⊢
    dsimp only at hfail ⊢
    change t < gridLInfDist (recSolve.loop f balOracle rem anc τ j K w []).1 h at hfail
    rw [hmedAll] at hfail
    simp only [List.reverse_nil, List.nil_append] at hfail
    have hKpos : 0 < K := lt_of_lt_of_le (by unfold innerRounds; omega) hK_ge
    have hys_ne : ysAll ≠ [] := List.ne_nil_of_length_pos (by omega)
    -- By Lemma 3.4 contrapositive, countP (dist ≤ t) ≤ K / 2, so badAll ≥ K / 2
    have hcnt_le : ysAll.countP (fun y => decide (gridLInfDist y h ≤ t)) ≤ K / 2 := by
      by_contra hgt
      have hmaj : ysAll.length / 2 < ysAll.countP (fun y => decide (gridLInfDist y h ≤ t)) := by omega
      have hsuc := coordMedian_succeeds_of_majority hys_ne h t hmaj
      omega
    have hbad_ge : K / 2 ≤ badAll := by omega
    have hbad_geR : (K : ℝ) / 2 ≤ (badAll : ℝ) := by
      obtain ⟨m, hm⟩ := hK_odd
      have h1 : m + 1 ≤ badAll := by omega
      have h1R : (m : ℝ) + 1 ≤ (badAll : ℝ) := by exact_mod_cast h1
      have hKR : (K : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
      linarith
    -- Convert ∑ π B * (log wOut - log w) to ∑ π B * logReturn (w B) (wOut B) via -45
    have hlog_to_ret :
        (∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j K w []).2 B : ℝ) - Real.log (w B : ℝ))) - 45 ≤
        ∑ B : Bettor N d D, (π B : ℝ) * logReturn (w B) ((recSolve.loop f balOracle rem anc τ j K w []).2 B) := by
      have h1 : ∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j K w []).2 B : ℝ) - Real.log (w B : ℝ) - 15) ≤
          ∑ B : Bettor N d D, (π B : ℝ) * logReturn (w B) ((recSolve.loop f balOracle rem anc τ j K w []).2 B) :=
        Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left
          (log_sub_sub_fifteen_le_logReturn (hw B) (hwOutPos B)) (hπ_nn B))
      have h2 : ∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j K w []).2 B : ℝ) - Real.log (w B : ℝ) - 15) =
          (∑ B : Bettor N d D, (π B : ℝ) * (Real.log ((recSolve.loop f balOracle rem anc τ j K w []).2 B : ℝ) - Real.log (w B : ℝ))) -
          15 * (∑ B : Bettor N d D, (π B : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro B _; ring
      linarith
    have hKR : (524289 : ℝ) ≤ (K : ℝ) := by
      have : 524289 ≤ K := hK_ge
      exact_mod_cast this
    -- Final numerical check: K * (1/600 - 3/16383) - 45 ≥ K / 1024 for K ≥ 524289!
    linarith

/-- **Fearnley Main Theorem (Section 3.4)**:
Starting from uniform wealth `w = 1` and `initThresholds N d (recDepth d)`, the top-level
call of `recSolve` returns a grid point `y ∈ G_{N, d}` with `gridLInfDist y h ≤ 1`! -/
theorem recSolve_top_dist_le_one {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (f : (Fin d → ℕ) → Fin d → Sign)
    (hf : ∀ x : Fin d → ℕ, InGrid N d x → IsLInfOracleAt h f x)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    let res := recSolve f balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))
    InGrid N d res.1 ∧ gridLInfDist res.1 h ≤ 1 := by
  let D := recDepth d
  let w0 : Bettor N d D → ℚ := fun _ => 1
  set τ0 := initThresholds N d D
  have hinv := recSolve_invariants f balOracle hbal D [] w0 τ0
    (by simp) (fun h0 => absurd h0 (ne_of_gt (recDepth_pos d)))
    (fun _ => by norm_num) (initThresholds_ge_one hN)
  set res := recSolve f balOracle D [] w0 τ0
  refine ⟨hinv.1, ?_⟩
  by_contra hfail
  have hgt : 1 < gridLInfDist res.1 h := Nat.lt_of_not_le hfail
  have hlow := failing_call_weighted_log_return hd hN h hhGrid hheven f hf balOracle hbal
    D (le_refl D) [] (by simp) w0 (fun _ => by norm_num) τ0 (initThresholds_ge_one hN)
    1 ThresholdRule.default (uniformDist d) (uniformDist_isProbDist hd)
    (by rw [Nat.sub_self]; exact callInv_init)
    (by rw [Nat.sub_self]; exact ancInv_init h)
    hgt
  dsimp only at hlow; rw [Nat.sub_self, if_pos rfl] at hlow
  -- Upper bound every logReturn (1) (res.2 B) ≤ log (1 + |B|)
  have hsum_w0 : ∑ _B : Bettor N d D, w0 _B = (Fintype.card (Bettor N d D) : ℚ) := by
    simp [w0]
  have hB_le : ∀ B : Bettor N d D,
      logReturn (w0 B) (res.2 B) ≤ Real.log (1 + (Fintype.card (Bettor N d D) : ℝ)) := by
    intro B
    have hle_sum : res.2 B ≤ ∑ B' : Bettor N d D, res.2 B' :=
      Finset.single_le_sum (fun B' _ => le_of_lt (hinv.2.1 B')) (Finset.mem_univ B)
    have hle_card : res.2 B ≤ (Fintype.card (Bettor N d D) : ℚ) := by linarith [hinv.2.2]
    have hle_cardR : (res.2 B : ℝ) ≤ (Fintype.card (Bettor N d D) : ℝ) := by exact_mod_cast hle_card
    have hwBpos : (0 : ℝ) < (res.2 B : ℝ) := by exact_mod_cast hinv.2.1 B
    unfold logReturn w0
    apply Real.log_le_log (by unfold cFrac; push_cast; linarith)
    have hc2 : (cFrac : ℝ) / 2 ≤ 1 := by unfold cFrac; norm_num
    push_cast
    rw [div_one]
    nlinarith
  have hhigh : ∑ B : Bettor N d D,
      (proofWeight h hhGrid hheven 0 ThresholdRule.default (uniformDist d) B : ℝ) * logReturn (w0 B) (res.2 B) ≤
      3 * Real.log (1 + (Fintype.card (Bettor N d D) : ℝ)) := by
    have h1 : ∑ B : Bettor N d D,
        (proofWeight h hhGrid hheven 0 ThresholdRule.default (uniformDist d) B : ℝ) * logReturn (w0 B) (res.2 B) ≤
        ∑ B : Bettor N d D,
          (proofWeight h hhGrid hheven 0 ThresholdRule.default (uniformDist d) B : ℝ) *
            Real.log (1 + (Fintype.card (Bettor N d D) : ℝ)) :=
      Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (hB_le B)
        (by exact_mod_cast (proofWeight_nonneg h hhGrid hheven 0 ThresholdRule.default (uniformDist d) (uniformDist_isProbDist hd).1 B)))
    rw [← Finset.sum_mul] at h1
    have hπ3 : (∑ B : Bettor N d D, (proofWeight h hhGrid hheven 0 ThresholdRule.default (uniformDist d) B : ℝ)) ≤ 3 := by
      exact_mod_cast sum_proofWeight_le_three h hhGrid hheven 0 ThresholdRule.default (uniformDist d)
        (uniformDist_isProbDist hd)
    have hlog_nn : 0 ≤ Real.log (1 + (Fintype.card (Bettor N d D) : ℝ)) :=
      Real.log_nonneg (by have hnn : (0 : ℝ) ≤ (Fintype.card (Bettor N d D) : ℝ) := Nat.cast_nonneg _; linarith)
    exact le_trans h1 (mul_le_mul_of_nonneg_right hπ3 hlog_nn)
  linarith [outerRounds_gt_three_log N d D]

/-- **Complete Exact Solver for $L_\infty$-HV (Sections 3.1–3.4 + 3.6)**:
One call to `recSolve` followed by one query via `recoverEven` (Lemma 3.2) recovers the
even hidden vector `h` exactly! -/
def fearnleySolveHV {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ)) :
    Fin d → ℕ :=
  let y := (recSolve f balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1
  recoverEven y (f y)

theorem fearnleySolveHV_eq_hidden {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (f : (Fin d → ℕ) → Fin d → Sign)
    (hf : ∀ x : Fin d → ℕ, InGrid N d x → IsLInfOracleAt h f x)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    fearnleySolveHV f balOracle = h := by
  have ⟨hyGrid, hyDist⟩ := recSolve_top_dist_le_one hd hN h hhGrid hheven f hf balOracle hbal
  exact recoverEven_eq_hidden h _ f hheven hyDist (hf _ hyGrid)

/-! ## 5. Multi-Solution $L_\infty$-HV Wrapper (Fearnley Section 3.6 / Reduction Target) -/

/-- Ideal $L_\infty$-oracle for a fixed hidden vector `h`: returns `true` iff `x i ≤ h i`. -/
def idealLInfOracle {d : ℕ} (h : Fin d → ℕ) : (Fin d → ℕ) → Fin d → Sign :=
  fun x i => decide (x i ≤ h i)

theorem idealLInfOracle_isLInfOracleAt {d : ℕ} (h x : Fin d → ℕ) :
    IsLInfOracleAt h (idealLInfOracle h) x := by
  intro i _
  unfold idealLInfOracle
  exact ⟨fun hle => decide_eq_true hle, fun hgt => decide_eq_false (by omega)⟩

/-- Query-logging version of `recSolve` that records the first grid query `q` encountered
for which `V q = true` (if any), while running the exact same trajectory as `recSolve f balOracle`. -/
def recSolveTrackV {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ)) :
    (rem : ℕ) → List (Fin d → ℕ) → (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) →
    (Fin d → ℕ) × (Bettor N d (recDepth d) → ℚ) × Option (Fin d → ℕ)
  | 0, anc, w, _ => (coordMedian anc, w, none)
  | rem + 1, anc, w, τ =>
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      loop rem anc τ j K w [] none
where
  loop (rem : ℕ) (anc : List (Fin d → ℕ)) (τ : Bettor N d (recDepth d) → ℤ) (j : ℕ) :
      ℕ → (Bettor N d (recDepth d) → ℚ) → List (Fin d → ℕ) → Option (Fin d → ℕ) →
      (Fin d → ℕ) × (Bettor N d (recDepth d) → ℚ) × Option (Fin d → ℕ)
    | 0, wCur, ysRev, found => (coordMedian ysRev.reverse, wCur, found)
    | k + 1, wCur, ysRev, found =>
        let x := balOracle wCur τ
        let wChild := fun B => cFrac * wCur B
        let τChild := updateThresholds j x τ
        let rC := recSolveTrackV f V balOracle rem (anc ++ [x]) wChild τChild
        let found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
        let v' := modFeedback x rC.1 (f rC.1)
        let wNext := roundWealthUpdate τ x v' wCur rC.2.1
        loop rem anc τ j k wNext (rC.1 :: ysRev) found1

theorem recSolveTrackV_eq_recSolve {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ)) :
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ))
      (w : Bettor N d (recDepth d) → ℚ) (τ : Bettor N d (recDepth d) → ℤ),
      let r := recSolveTrackV f V balOracle rem anc w τ
      (r.1, r.2.1) = recSolve f balOracle rem anc w τ
  | 0, anc, w, τ => by simp [recSolveTrackV, recSolve]
  | rem + 1, anc, w, τ => by
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      have hloop : ∀ (k : ℕ) (wCur : Bettor N d (recDepth d) → ℚ)
          (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
          let r := recSolveTrackV.loop f V balOracle rem anc τ j k wCur ysRev found
          (r.1, r.2.1) = recSolve.loop f balOracle rem anc τ j k wCur ysRev := by
        intro k
        induction k with
        | zero => intro wCur ysRev found; simp only [recSolveTrackV.loop, recSolve.loop]
        | succ k' ih =>
          intro wCur ysRev found
          rw [recSolveTrackV.loop, recSolve.loop]
          dsimp only
          have hC := recSolveTrackV_eq_recSolve f V balOracle rem (anc ++ [balOracle wCur τ])
            (fun B => cFrac * wCur B) (updateThresholds j (balOracle wCur τ) τ)
          have hC1 : (recSolveTrackV f V balOracle rem (anc ++ [balOracle wCur τ])
              (fun B => cFrac * wCur B) (updateThresholds j (balOracle wCur τ) τ)).1 =
              (recSolve f balOracle rem (anc ++ [balOracle wCur τ])
              (fun B => cFrac * wCur B) (updateThresholds j (balOracle wCur τ) τ)).1 :=
            congrArg Prod.fst hC
          have hC2 : (recSolveTrackV f V balOracle rem (anc ++ [balOracle wCur τ])
              (fun B => cFrac * wCur B) (updateThresholds j (balOracle wCur τ) τ)).2.1 =
              (recSolve f balOracle rem (anc ++ [balOracle wCur τ])
              (fun B => cFrac * wCur B) (updateThresholds j (balOracle wCur τ) τ)).2 :=
            congrArg Prod.snd hC
          rw [hC1, hC2]
          exact ih _ _ _
      rw [recSolveTrackV, recSolve]; exact hloop K w [] none

theorem recSolveTrackV_spec {N d : ℕ}
    (f f' : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (hagree : ∀ q : Fin d → ℕ, InGrid N d q → V q = false → f q = f' q)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (hanc : ∀ z ∈ anc, InGrid N d z)
      (hanc_ne : rem = 0 → anc ≠ [])
      (w : Bettor N d (recDepth d) → ℚ) (hw : ∀ B, 0 < w B)
      (τ : Bettor N d (recDepth d) → ℤ) (hτ : ∀ B, 1 ≤ τ B),
      let r := recSolveTrackV f V balOracle rem anc w τ
      (∀ q, r.2.2 = some q → InGrid N d q ∧ V q = true) ∧
      (r.2.2 = none → (r.1, r.2.1) = recSolve f' balOracle rem anc w τ)
  | 0, anc, _, _, w, _, τ, _ => by
      simp [recSolveTrackV, recSolve]
  | rem + 1, anc, hanc, _, w, hw, τ, hτ => by
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      have hloop : ∀ (k : ℕ) (wCur : Bettor N d (recDepth d) → ℚ) (hwCur : ∀ B, 0 < wCur B)
          (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ))
          (hfound : ∀ q, found = some q → InGrid N d q ∧ V q = true),
          let r := recSolveTrackV.loop f V balOracle rem anc τ j k wCur ysRev found
          (∀ q, r.2.2 = some q → InGrid N d q ∧ V q = true) ∧
          (r.2.2 = none → found = none ∧ (r.1, r.2.1) = recSolve.loop f' balOracle rem anc τ j k wCur ysRev) := by
        intro k
        induction k with
        | zero =>
          intro wCur _ ysRev found hfound
          rw [recSolveTrackV.loop, recSolve.loop]
          exact ⟨hfound, fun h => ⟨h, rfl⟩⟩
        | succ k' ih =>
          intro wCur hwCur ysRev found hfound
          rw [recSolveTrackV.loop]
          dsimp only
          set x := balOracle wCur τ
          have ⟨hxGrid, _⟩ := hbal wCur τ (fun B => le_of_lt (hwCur B)) hτ
          set wChild : Bettor N d (recDepth d) → ℚ := fun B => cFrac * wCur B
          set τChild := updateThresholds j x τ
          have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
          have hwChildPos : ∀ B, 0 < wChild B := fun B => mul_pos hcpos (hwCur B)
          have hancC : ∀ z ∈ anc ++ [x], InGrid N d z := by
            intro z hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hanc z hz1
            · simp only [List.mem_singleton] at hz2; rw [hz2]; exact hxGrid
          have hchild := recSolveTrackV_spec f f' V hagree balOracle hbal rem (anc ++ [x]) hancC
            (fun _ => by simp) wChild hwChildPos τChild (updateThresholds_ge_one j x τ hτ)
          set rC := recSolveTrackV f V balOracle rem (anc ++ [x]) wChild τChild
          have hC_eq_f := recSolveTrackV_eq_recSolve f V balOracle rem (anc ++ [x]) wChild τChild
          have hinv_f := recSolve_invariants f balOracle hbal rem (anc ++ [x]) wChild τChild
            hancC (fun _ => by simp) hwChildPos (updateThresholds_ge_one j x τ hτ)
          have hyGrid : InGrid N d rC.1 := by
            have h1 : rC.1 = (recSolve f balOracle rem (anc ++ [x]) wChild τChild).1 := congrArg Prod.fst hC_eq_f
            rw [h1]; exact hinv_f.1
          have hwRetPos : ∀ B, 0 < rC.2.1 B := by
            have h2 : rC.2.1 = (recSolve f balOracle rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hC_eq_f
            rw [h2]; exact hinv_f.2.1
          set found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
          have hfound1 : ∀ q, found1 = some q → InGrid N d q ∧ V q = true := by
            intro q hq
            dsimp only [found1] at hq
            cases hf0 : found with
            | some q0 =>
              rw [hf0] at hq; simp only [Option.some_or, Option.some.injEq] at hq
              subst hq; exact hfound q0 hf0
            | none =>
              rw [hf0, Option.none_or] at hq
              cases hfc : rC.2.2 with
              | some qc =>
                rw [hfc] at hq; simp only [Option.some_or, Option.some.injEq] at hq
                subst hq; exact hchild.1 qc hfc
              | none =>
                rw [hfc, Option.none_or] at hq
                split_ifs at hq with hVy
                · simp only [Option.some.injEq] at hq; subst hq; exact ⟨hyGrid, hVy⟩
          set v' := modFeedback x rC.1 (f rC.1)
          set wNext := roundWealthUpdate τ x v' wCur rC.2.1
          have hwNextPos : ∀ B, 0 < wNext B := by
            intro B
            unfold wNext roundWealthUpdate
            have hpay := (bettorPayoff_abs_le_one B (τ B) x v').1
            have hpayQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hpay
            have h1 : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
            have h2 : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
            linarith [mul_pos (mul_pos h1 (hwCur B)) h2, hwRetPos B]
          have hih := ih wNext hwNextPos (rC.1 :: ysRev) found1 hfound1
          refine ⟨hih.1, ?_⟩
          intro hnone
          have ⟨hf1_none, hloop_eq⟩ := hih.2 hnone
          dsimp only [found1] at hf1_none
          have hf0_none : found = none := by
            cases hf0 : found with
            | none => rfl
            | some q0 => rw [hf0, Option.some_or] at hf1_none; cases hf1_none
          rw [hf0_none, Option.none_or] at hf1_none
          have hfc_none : rC.2.2 = none := by
            cases hfc : rC.2.2 with
            | none => rfl
            | some qc => rw [hfc, Option.some_or] at hf1_none; cases hf1_none
          rw [hfc_none, Option.none_or] at hf1_none
          have hVy_false : V rC.1 = false := by
            cases hVy : V rC.1 with
            | false => rfl
            | true => rw [hVy] at hf1_none; simp at hf1_none
          refine ⟨hf0_none, ?_⟩
          rw [hloop_eq, recSolve.loop]
          dsimp only
          have hC_eq_f' := hchild.2 hfc_none
          have hC1' : rC.1 = (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).1 := congrArg Prod.fst hC_eq_f'
          have hC2' : rC.2.1 = (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hC_eq_f'
          have hfq : f rC.1 = f' rC.1 := hagree rC.1 hyGrid hVy_false
          have hv'_eq : v' = modFeedback x (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).1
              (f' (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).1) := by
            dsimp only [v']; rw [hfq, ← hC1']
          have hwNext_eq : wNext = roundWealthUpdate τ x
              (modFeedback x (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).1
                (f' (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).1))
              wCur (recSolve f' balOracle rem (anc ++ [x]) wChild τChild).2 := by
            dsimp only [wNext]; rw [hv'_eq, ← hC2']
          rw [hwNext_eq, ← hC1']
      rw [recSolveTrackV, recSolve]
      have hres := hloop K w hw [] none (fun _ h => by cases h)
      exact ⟨hres.1, fun h => (hres.2 h).2⟩

/-- **Complete Exact Solver for Multi-Solution $L_\infty$-HV**:
Runs `recSolveTrackV f V balOracle`; if any query hits `V q = true`, returns `q`;
otherwise checks `V y` and returns `y` or `recoverEven y (f y)`. -/
def fearnleySolveMultiSolHV {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ)) :
    Fin d → ℕ :=
  let r := recSolveTrackV f V balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))
  match r.2.2 with
  | some q => q
  | none => if V r.1 then r.1 else recoverEven r.1 (f r.1)

theorem fearnleySolveMultiSolHV_valid {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (hVh : V h = true)
    (horacle : ∀ x : Fin d → ℕ, InGrid N d x → V x = false → IsLInfOracleAt h f x)
    (balOracle : (Bettor N d (recDepth d) → ℚ) → (Bettor N d (recDepth d) → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    InGrid N d (fearnleySolveMultiSolHV f V balOracle) ∧
    V (fearnleySolveMultiSolHV f V balOracle) = true := by
  let f' : (Fin d → ℕ) → Fin d → Sign := fun x => if V x then idealLInfOracle h x else f x
  have hagree : ∀ q : Fin d → ℕ, InGrid N d q → V q = false → f q = f' q := by
    intro q _ hVq; simp [f', hVq]
  have hf' : ∀ x : Fin d → ℕ, InGrid N d x → IsLInfOracleAt h f' x := by
    intro x hx
    intro i hi
    dsimp only [f']
    cases hVx : V x with
    | true => simp only [↓reduceIte]; exact idealLInfOracle_isLInfOracleAt h x i hi
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact horacle x hx hVx i hi
  have hspec := recSolveTrackV_spec f f' V hagree balOracle hbal (recDepth d) []
    (by simp) (fun h0 => absurd h0 (ne_of_gt (recDepth_pos d)))
    (fun _ => 1) (fun _ => by norm_num) (initThresholds N d (recDepth d)) (initThresholds_ge_one hN)
  unfold fearnleySolveMultiSolHV
  dsimp only
  cases hopt : (recSolveTrackV f V balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).2.2 with
  | some q =>
    exact hspec.1 q hopt
  | none =>
    have heq := hspec.2 hopt
    have htop := recSolve_top_dist_le_one hd hN h hhGrid hheven f' hf' balOracle hbal
    have hy_eq : (recSolveTrackV f V balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1 =
        (recSolve f' balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1 :=
      congrArg Prod.fst heq
    rw [hy_eq]
    have ⟨hyGrid, hyDist⟩ := htop
    cases hVy : V (recSolve f' balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1 with
    | true =>
      simp only [↓reduceIte]
      exact ⟨hyGrid, hVy⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec : recoverEven (recSolve f' balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1
          (f (recSolve f' balOracle (recDepth d) [] (fun _ => 1) (initThresholds N d (recDepth d))).1) = h :=
        recoverEven_eq_hidden h _ f hheven hyDist (horacle _ hyGrid hVy)
      rw [hrec]
      exact ⟨hhGrid, hVh⟩

end Fearnley
end EntropyGames
