import EntropyGames.ComputableOracle
import EntropyGames.ExactAlgorithm
import EntropyGames.MachineRealization
import EntropyGames.TM2.BitPolyFaddeevCharpoly

/-!
# Pure Unsigned Fixed-Point Dyadic Recovery & Fast Exact Solver

This module replaces rational-number transcendental arithmetic with **pure unsigned `ℕ`
fixed-point arithmetic** at uniform binary scale `2^P` (`P = 3 * (k + b) + 30 = O(L^3)`),
paired with Faddeev-LeVerrier exact integer characteristic polynomials (`faddeevCharpoly`).

Every arithmetic operation in `expNegFP`, `logFP`, `evalActionScoreFP`, and `greedyRecoverFP`
is unsigned natural-number addition, subtraction, multiplication, division, and bit-shift,
making its subsequent `BitPoly` compilation in `BitPolyDyadicBits.lean` direct and exact.
-/

namespace EntropyGames.TM2.BitPolyDyadic
set_option autoImplicit false
open scoped BigOperators
open EntropyGames
open EntropyGames.BitPolyFaddeev

/-! ## 1. Pure Unsigned `ℕ` Fixed-Point `exp(-u)` -/

/-- Pair-grouped alternating Taylor loop for `exp(-z / 2^P)` on `0 ≤ z ≤ 2^(P-1)`.
Each step `j` adds `term_{2j} - term_{2j+1} ≥ 0` (always nonnegative since `z ≤ 2^(P-1)`),
so every intermediate value is an unsigned natural number. -/
def expNegSmallFPLoop (z P : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 2 ^ P, 0)
  | j + 1 =>
    let (acc, term, idx) := expNegSmallFPLoop z P j
    let term1 := (term * z) / ((idx + 1) * 2 ^ P)
    let term2 := (term1 * z) / ((idx + 2) * 2 ^ P)
    (acc + (term - term1), term2, idx + 2)

/-- Fixed-point approximation of `exp(-z / 2^P)` at scale `2^P` using `N` pairs (`2N` terms),
clipped to `[0, 2^P]`. -/
def expNegSmallFP (z N P : ℕ) : ℕ :=
  min (2 ^ P) (expNegSmallFPLoop z P N).1

/-- Repeated fixed-point squaring: `m` squarings at scale `2^P`. -/
def sqLoopFP (y P : ℕ) : ℕ → ℕ
  | 0 => y
  | m + 1 =>
    let prev := sqLoopFP y P m
    (prev * prev) / 2 ^ P

/-- Pure unsigned fixed-point approximation of `exp(-U / 2^P)` at scale `2^P`,
given reduction shift `m` (`2^m ≥ 2 * H`) and pair count `N`. -/
def expNegFP (U m N P : ℕ) : ℕ :=
  let z := U / 2 ^ m
  let y0 := expNegSmallFP z N P
  sqLoopFP y0 P m

/-! ### Error Analysis for `expNegFP` -/

private lemma expNegSmallFPLoop_idx (z P j : ℕ) :
    (expNegSmallFPLoop z P j).2.2 = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [expNegSmallFPLoop, ih]; omega

private lemma expNegSmallFPLoop_term_le_prev {z P : ℕ} (hz : z ≤ 2 ^ P / 2) (t k : ℕ) :
    (t * z) / ((k + 1) * 2 ^ P) ≤ t := by
  have h1 : t * z ≤ t * ((k + 1) * 2 ^ P) := by
    apply Nat.mul_le_mul_left
    have h2 : z ≤ 2 ^ P := hz.trans (Nat.div_le_self _ _)
    calc z ≤ 2 ^ P := h2
      _ = 1 * 2 ^ P := by ring
      _ ≤ (k + 1) * 2 ^ P := Nat.mul_le_mul_right _ (Nat.succ_pos k)
  exact Nat.div_le_of_le_mul (by linarith)

private lemma nat_div_real_err (a b : ℕ) (hb : 0 < b) :
    0 ≤ (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ∧
    (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hdm : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have hmod : a % b < b := Nat.mod_lt a hb
  have hdmR : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by exact_mod_cast hdm
  have hmodR : ((a % b : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_of_lt hmod
  have hsub : (a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ) = ((a % b : ℕ) : ℝ) / (b : ℝ) := by
    rw [hdmR]; field_simp [ne_of_gt hbR]; ring
  rw [hsub]
  exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hbR), (div_le_one hbR).mpr hmodR⟩

private lemma nat_div_fp_round_err (a b P : ℕ) (hb : 0 < b) :
    |((a / b : ℕ) : ℝ) / (2 : ℝ) ^ P - ((a : ℝ) / (b : ℝ)) / (2 : ℝ) ^ P| ≤ (2 : ℝ)⁻¹ ^ P := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hdiv := nat_div_real_err a b hb
  rw [← sub_div, abs_div, abs_of_pos h2P, abs_sub_comm, abs_of_nonneg hdiv.1]
  rw [inv_pow, div_eq_mul_inv]
  calc ((a : ℝ) / (b : ℝ) - ((a / b : ℕ) : ℝ)) * ((2 : ℝ) ^ P)⁻¹
      ≤ 1 * ((2 : ℝ) ^ P)⁻¹ := mul_le_mul_of_nonneg_right hdiv.2 (by positivity)
    _ = ((2 : ℝ) ^ P)⁻¹ := one_mul _

private lemma fp_step_err (t z k P : ℕ) (hz : (z : ℝ) / (2 : ℝ) ^ P ≤ 1 / 2)
    (r : ℝ) (herr : |(t : ℝ) / (2 : ℝ) ^ P - r| ≤ 2 * (2 : ℝ)⁻¹ ^ P) :
    let t' := (t * z) / ((k + 1) * 2 ^ P)
    let r' := r * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ)
    |(t' : ℝ) / (2 : ℝ) ^ P - r'| ≤ 2 * (2 : ℝ)⁻¹ ^ P := by
  intro t' r'
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hden : 0 < (k + 1) * 2 ^ P := Nat.mul_pos (Nat.succ_pos k) (by positivity)
  have hquot_eq : ((t * z : ℕ) : ℝ) / (((k + 1) * 2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P =
      ((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [ne_of_gt h2P, ne_of_gt hk1]
  have hround : |(t' : ℝ) / (2 : ℝ) ^ P - ((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ)| ≤
      (2 : ℝ)⁻¹ ^ P := by
    rw [← hquot_eq]
    exact nat_div_fp_round_err (t * z) ((k + 1) * 2 ^ P) P hden
  have hprop : |((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) - r'| ≤
      (2 : ℝ)⁻¹ ^ P := by
    have hfac : ((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) - r' =
        ((t : ℝ) / (2 : ℝ) ^ P - r) * (((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ)) := by
      dsimp only [r']; ring
    rw [hfac, abs_mul]
    have hcoeff_nn : 0 ≤ ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hcoeff_le : ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hk1_ge : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      exact (div_le_self (by positivity) hk1_ge).trans hz
    rw [abs_of_nonneg hcoeff_nn]
    calc |(t : ℝ) / (2 : ℝ) ^ P - r| * (((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ))
        ≤ (2 * (2 : ℝ)⁻¹ ^ P) * (1 / 2) := mul_le_mul herr hcoeff_le hcoeff_nn (by positivity)
      _ = (2 : ℝ)⁻¹ ^ P := by ring
  calc |(t' : ℝ) / (2 : ℝ) ^ P - r'|
      = |((t' : ℝ) / (2 : ℝ) ^ P - ((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ)) +
          (((t : ℝ) / (2 : ℝ) ^ P) * ((z : ℝ) / (2 : ℝ) ^ P) / ((k + 1 : ℕ) : ℝ) - r')| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ P := add_le_add hround hprop
    _ = 2 * (2 : ℝ)⁻¹ ^ P := by ring

private lemma expNegSmallFPLoop_spec (z P j : ℕ) (hz : z ≤ 2 ^ P / 2) :
    let zR : ℝ := (z : ℝ) / (2 : ℝ) ^ P
    let res := expNegSmallFPLoop z P j
    |(res.2.1 : ℝ) / (2 : ℝ) ^ P - zR ^ (2 * j) / ((2 * j).factorial : ℝ)| ≤ 2 * (2 : ℝ)⁻¹ ^ P ∧
    |(res.1 : ℝ) / (2 : ℝ) ^ P - ∑ i ∈ Finset.range (2 * j), (-zR) ^ i / (i.factorial : ℝ)| ≤
      (4 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ P := by
  intro zR
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hzR : zR ≤ 1 / 2 := by
    dsimp only [zR]
    rw [div_le_iff₀ h2P]
    have h2 : 2 * z ≤ 2 ^ P := by omega
    have h2R : (2 : ℝ) * (z : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast h2
    linarith
  induction j with
  | zero =>
    simp [expNegSmallFPLoop]
  | succ j ih =>
    obtain ⟨hterm, hacc⟩ := ih
    set acc := (expNegSmallFPLoop z P j).1
    set term := (expNegSmallFPLoop z P j).2.1
    have hidx : (expNegSmallFPLoop z P j).2.2 = 2 * j := expNegSmallFPLoop_idx z P j
    set term1 := (term * z) / ((2 * j + 1) * 2 ^ P)
    set term2 := (term1 * z) / ((2 * j + 2) * 2 ^ P)
    have hstep1 := fp_step_err term z (2 * j) P hzR (zR ^ (2 * j) / ((2 * j).factorial : ℝ)) hterm
    have hr1 : zR ^ (2 * j) / ((2 * j).factorial : ℝ) * zR / ((2 * j + 1 : ℕ) : ℝ) =
        zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]
      have hf : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      push_cast at h1 ⊢; field_simp [hf, h1]
    rw [hr1] at hstep1
    have hstep2 := fp_step_err term1 z (2 * j + 1) P hzR (zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) hstep1
    have hr2 : zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * zR / ((2 * j + 2 : ℕ) : ℝ) =
        zR ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
      have hfac : ((2 * j + 1).factorial : ℝ) * ((2 * j + 2 : ℕ) : ℝ) = ((2 * (j + 1)).factorial : ℝ) := by
        rw [← Nat.cast_mul, mul_comm]
        have hnat : (2 * j + 2) * (2 * j + 1).factorial = (2 * (j + 1)).factorial := by
          have h1 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
          rw [h1]
          exact (Nat.factorial_succ (2 * j + 1)).symm
        exact_mod_cast hnat
      rw [div_mul_eq_mul_div, div_div, hfac, ← pow_succ]
      congr 2
    rw [hr2] at hstep2
    have hle_t : term1 ≤ term := expNegSmallFPLoop_term_le_prev hz term (2 * j)
    have hsub_cast : ((term - term1 : ℕ) : ℝ) = (term : ℝ) - (term1 : ℝ) := Nat.cast_sub hle_t
    have hsum_step : ∑ i ∈ Finset.range (2 * (j + 1)), (-zR) ^ i / (i.factorial : ℝ) =
        (∑ i ∈ Finset.range (2 * j), (-zR) ^ i / (i.factorial : ℝ)) +
        (zR ^ (2 * j) / ((2 * j).factorial : ℝ) - zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : (-zR) ^ (2 * j) = zR ^ (2 * j) := by rw [neg_pow, Even.neg_one_pow (even_two_mul j), one_mul]
      have hodd : (-zR) ^ (2 * j + 1) = -(zR ^ (2 * j + 1)) := by
        rw [pow_succ, heven]; ring
      rw [heven, hodd]; ring
    have hloop_eq : expNegSmallFPLoop z P (j + 1) = (acc + (term - term1), term2, 2 * j + 2) := by
      simp only [expNegSmallFPLoop, hidx]; rfl
    rw [hloop_eq]
    refine ⟨hstep2, ?_⟩
    rw [hsum_step]
    push_cast [hsub_cast]
    have halg : ((acc : ℝ) + ((term : ℝ) - (term1 : ℝ))) / (2 : ℝ) ^ P -
        ((∑ i ∈ Finset.range (2 * j), (-zR) ^ i / (i.factorial : ℝ)) +
         (zR ^ (2 * j) / ((2 * j).factorial : ℝ) - zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) =
        ((acc : ℝ) / (2 : ℝ) ^ P - ∑ i ∈ Finset.range (2 * j), (-zR) ^ i / (i.factorial : ℝ)) +
        (((term : ℝ) / (2 : ℝ) ^ P - zR ^ (2 * j) / ((2 * j).factorial : ℝ)) -
         ((term1 : ℝ) / (2 : ℝ) ^ P - zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))) := by ring
    rw [halg]
    calc _ ≤ |(acc : ℝ) / (2 : ℝ) ^ P - ∑ i ∈ Finset.range (2 * j), (-zR) ^ i / (i.factorial : ℝ)| +
             (|(term : ℝ) / (2 : ℝ) ^ P - zR ^ (2 * j) / ((2 * j).factorial : ℝ)| +
              |(term1 : ℝ) / (2 : ℝ) ^ P - zR ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)|) := by
            exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
      _ ≤ (4 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 * (2 : ℝ)⁻¹ ^ P + 2 * (2 : ℝ)⁻¹ ^ P) :=
            add_le_add hacc (add_le_add hterm hstep1)
      _ = 4 * ((j : ℝ) + 1) * (2 : ℝ)⁻¹ ^ P := by ring

private lemma sqLoopFP_le (y P m : ℕ) (hy : y ≤ 2 ^ P) :
    sqLoopFP y P m ≤ 2 ^ P := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    simp only [sqLoopFP]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih ih)

private lemma sqLoopFP_error (y P m : ℕ) (e : ℝ)
    (hy : y ≤ 2 ^ P) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ε0 : ℝ) (hε0 : |(y : ℝ) / (2 : ℝ) ^ P - e| ≤ ε0) :
    |(sqLoopFP y P m : ℝ) / (2 : ℝ) ^ P - e ^ (2 ^ m)| ≤
      (2 : ℝ) ^ m * (ε0 + (2 : ℝ)⁻¹ ^ P) := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have htight : ∀ t, |(sqLoopFP y P t : ℝ) / (2 : ℝ) ^ P - e ^ (2 ^ t)| ≤
      (2 : ℝ) ^ t * ε0 + ((2 : ℝ) ^ t - 1) * (2 : ℝ)⁻¹ ^ P := by
    intro t
    induction t with
    | zero =>
      simp only [sqLoopFP, pow_zero, pow_one, one_mul, sub_self, zero_mul, add_zero]
      exact hε0
    | succ t ih =>
      set prev := sqLoopFP y P t
      have hprev_le : prev ≤ 2 ^ P := sqLoopFP_le y P t hy
      have hprevR0 : 0 ≤ (prev : ℝ) / (2 : ℝ) ^ P := by positivity
      have hprevR1 : (prev : ℝ) / (2 : ℝ) ^ P ≤ 1 := by
        rw [div_le_one h2P]; exact_mod_cast hprev_le
      have he2t0 : 0 ≤ e ^ (2 ^ t) := pow_nonneg he0 _
      have he2t1 : e ^ (2 ^ t) ≤ 1 := pow_le_one₀ he0 he1
      have hround : |((prev * prev / 2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P - ((prev : ℝ) / (2 : ℝ) ^ P) ^ 2| ≤
          (2 : ℝ)⁻¹ ^ P := by
        have hsq : ((prev * prev : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P = ((prev : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
          push_cast; field_simp [ne_of_gt h2P]
        rw [← hsq]
        exact nat_div_fp_round_err (prev * prev) (2 ^ P) P (by positivity)
      have hsq_diff : |((prev : ℝ) / (2 : ℝ) ^ P) ^ 2 - (e ^ (2 ^ t)) ^ 2| ≤
          2 * |(prev : ℝ) / (2 : ℝ) ^ P - e ^ (2 ^ t)| := by
        rw [show ((prev : ℝ) / (2 : ℝ) ^ P) ^ 2 - (e ^ (2 ^ t)) ^ 2 =
            ((prev : ℝ) / (2 : ℝ) ^ P + e ^ (2 ^ t)) * ((prev : ℝ) / (2 : ℝ) ^ P - e ^ (2 ^ t)) by ring,
          abs_mul, abs_of_nonneg (add_nonneg hprevR0 he2t0)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have hpow_eq : e ^ (2 ^ (t + 1)) = (e ^ (2 ^ t)) ^ 2 := by rw [pow_succ, pow_mul]
      simp only [sqLoopFP]
      rw [hpow_eq]
      calc |((prev * prev / 2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P - (e ^ (2 ^ t)) ^ 2|
          = |(((prev * prev / 2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P - ((prev : ℝ) / (2 : ℝ) ^ P) ^ 2) +
             (((prev : ℝ) / (2 : ℝ) ^ P) ^ 2 - (e ^ (2 ^ t)) ^ 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ ^ P + 2 * ((2 : ℝ) ^ t * ε0 + ((2 : ℝ) ^ t - 1) * (2 : ℝ)⁻¹ ^ P) :=
            add_le_add hround (hsq_diff.trans (mul_le_mul_of_nonneg_left ih (by norm_num)))
        _ = (2 : ℝ) ^ (t + 1) * ε0 + ((2 : ℝ) ^ (t + 1) - 1) * (2 : ℝ)⁻¹ ^ P := by rw [pow_succ]; ring
  exact (htight m).trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P by positivity])

/-- Master accuracy bound for `expNegFP`:
whenever `U / 2^m ≤ 2^P / 2` and `1 ≤ N`,
`|(expNegFP U m N P : ℝ) / 2^P - exp(-(U : ℝ) / 2^P)| ≤ 2^m * ((4*N + 2) * 2^{-P} + 2^{-(2*N)})`. -/
theorem expNegFP_error (U m N P : ℕ) (hU : U / 2 ^ m ≤ 2 ^ P / 2) (hN : 1 ≤ N) :
    |(expNegFP U m N P : ℝ) / (2 : ℝ) ^ P - Real.exp (-((U : ℝ) / (2 : ℝ) ^ P))| ≤
      (2 : ℝ) ^ m * ((4 * (N : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N)) := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  set z := U / 2 ^ m
  set zR : ℝ := (z : ℝ) / (2 : ℝ) ^ P
  set uR : ℝ := (U : ℝ) / (2 : ℝ) ^ P
  have hzR0 : 0 ≤ zR := by positivity
  have hzR_half : zR ≤ 1 / 2 := by
    dsimp only [zR]; rw [div_le_iff₀ h2P]
    have h2 : 2 * z ≤ 2 ^ P := by omega
    have h2R : (2 : ℝ) * (z : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast h2
    linarith
  -- Step 1: Taylor truncation error `|exp(-zR) - sum_{i<2N} (-zR)^i / i!| ≤ 2^{-(2N)}`
  have htaylor : |Real.exp (-zR) - ∑ i ∈ Finset.range (2 * N), (-zR) ^ i / (i.factorial : ℝ)| ≤
      (2 : ℝ)⁻¹ ^ (2 * N) := by
    have hbound := Real.exp_bound (x := -zR) (by rw [abs_neg, abs_of_nonneg hzR0]; linarith) (by omega : 0 < 2 * N)
    have hfac_ge : ((2 * N : ℕ) + 1 : ℝ) ≤ ((2 * N).factorial : ℝ) * ((2 * N : ℕ) : ℝ) := by
      have h2 : 2 ≤ (2 * N).factorial := by
        have h2le : 2 ≤ 2 * N := by omega
        exact (by decide : 2 = Nat.factorial 2) ▸ Nat.factorial_le h2le
      have h2R : (2 : ℝ) ≤ ((2 * N).factorial : ℝ) := by exact_mod_cast h2
      have hnR : (2 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * N by omega)
      nlinarith
    have hratio : (((2 * N).succ : ℝ) / (((2 * N).factorial : ℝ) * ((2 * N : ℕ) : ℝ))) ≤ 1 := by
      have hden : (0 : ℝ) < ((2 * N).factorial : ℝ) * ((2 * N : ℕ) : ℝ) := by
        have : 0 < (2 * N).factorial := Nat.factorial_pos _
        positivity
      rw [div_le_one hden]; simpa [Nat.succ_eq_add_one] using hfac_ge
    calc |Real.exp (-zR) - ∑ i ∈ Finset.range (2 * N), (-zR) ^ i / (i.factorial : ℝ)|
        ≤ |-zR| ^ (2 * N) * (((2 * N).succ : ℝ) / (((2 * N).factorial : ℝ) * ((2 * N : ℕ) : ℝ))) := hbound
      _ ≤ (2 : ℝ)⁻¹ ^ (2 * N) * 1 := by
          apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_neg, abs_of_nonneg hzR0]; linarith) _)
            hratio (by positivity) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (2 * N) := mul_one _
  -- Step 2: Combine with fixed-point loop error
  have hloop := (expNegSmallFPLoop_spec z P N hU).2
  have hraw_err : |((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P - Real.exp (-zR)| ≤
      (4 * (N : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N) := by
    calc |((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P - Real.exp (-zR)|
        = |(((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P - ∑ i ∈ Finset.range (2 * N), (-zR) ^ i / (i.factorial : ℝ)) -
           (Real.exp (-zR) - ∑ i ∈ Finset.range (2 * N), (-zR) ^ i / (i.factorial : ℝ))| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ (4 * (N : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N) := add_le_add hloop htaylor
  -- Step 3: Clipping to `[0, 2^P]` only reduces error to `exp(-zR) ∈ (0, 1]`
  have hy0_clip : |(expNegSmallFP z N P : ℝ) / (2 : ℝ) ^ P - Real.exp (-zR)| ≤
      (4 * (N : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N) := by
    have hez1 : Real.exp (-zR) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold expNegSmallFP
    have hmin_div : ((min (2 ^ P) (expNegSmallFPLoop z P N).1 : ℕ) : ℝ) / (2 : ℝ) ^ P =
        min 1 (((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P) := by
      rcases le_total (2 ^ P) (expNegSmallFPLoop z P N).1 with hle | hle
      · rw [min_eq_left hle, Nat.cast_pow, Nat.cast_ofNat, div_self (ne_of_gt h2P)]
        have hleR : (1 : ℝ) ≤ ((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P := by
          rw [le_div_iff₀ h2P, one_mul]; exact_mod_cast hle
        rw [min_eq_left hleR]
      · rw [min_eq_right hle]
        have hleR : ((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P ≤ 1 := by
          rw [div_le_iff₀ h2P, one_mul]; exact_mod_cast hle
        rw [min_eq_right hleR]
    rw [hmin_div]
    by_cases hle : ((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P ≤ 1
    · rw [min_eq_right hle]; exact hraw_err
    · rw [min_eq_left (le_of_not_ge hle)]
      have h1 : 0 ≤ 1 - Real.exp (-zR) := by linarith
      have h2 : 1 - Real.exp (-zR) ≤ ((expNegSmallFPLoop z P N).1 : ℝ) / (2 : ℝ) ^ P - Real.exp (-zR) := by linarith
      rw [abs_of_nonneg h1]
      exact h2.trans ((le_abs_self _).trans hraw_err)
  -- Step 4: Shift quantization error `|exp(-zR) - exp(-uR / 2^m)| ≤ 2^{-P}`
  have hshift_err : |Real.exp (-zR) - Real.exp (-(uR / (2 : ℝ) ^ m))| ≤ (2 : ℝ)⁻¹ ^ P := by
    have hdiv := nat_div_real_err U (2 ^ m) (by positivity)
    push_cast at hdiv
    have hdiff : uR / (2 : ℝ) ^ m - zR = ((U : ℝ) / (2 : ℝ) ^ m - (z : ℝ)) / (2 : ℝ) ^ P := by
      dsimp only [uR, zR]; field_simp [ne_of_gt h2P]
    have hge : zR ≤ uR / (2 : ℝ) ^ m := by
      have : 0 ≤ uR / (2 : ℝ) ^ m - zR := by rw [hdiff]; exact div_nonneg hdiv.1 (le_of_lt h2P)
      linarith
    have hle : uR / (2 : ℝ) ^ m - zR ≤ (2 : ℝ)⁻¹ ^ P := by
      rw [hdiff, inv_pow, div_eq_mul_inv]
      calc ((U : ℝ) / (2 : ℝ) ^ m - (z : ℝ)) * ((2 : ℝ) ^ P)⁻¹
          ≤ 1 * ((2 : ℝ) ^ P)⁻¹ := mul_le_mul_of_nonneg_right hdiv.2 (by positivity)
        _ = ((2 : ℝ) ^ P)⁻¹ := one_mul _
    have hexp_ge : Real.exp (-(uR / (2 : ℝ) ^ m)) ≤ Real.exp (-zR) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr hexp_ge)]
    -- `exp(-zR) - exp(-uR/2^m) = exp(-zR) * (1 - exp(-(uR/2^m - zR))) ≤ 1 * (uR/2^m - zR)`
    have h1 : Real.exp (-zR) - Real.exp (-(uR / (2 : ℝ) ^ m)) =
        Real.exp (-zR) * (1 - Real.exp (-(uR / (2 : ℝ) ^ m - zR))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h2 : 1 - Real.exp (-(uR / (2 : ℝ) ^ m - zR)) ≤ uR / (2 : ℝ) ^ m - zR := by
      have := Real.add_one_le_exp (-(uR / (2 : ℝ) ^ m - zR))
      linarith
    have hez0 : 0 ≤ Real.exp (-zR) := le_of_lt (Real.exp_pos _)
    have hez1 : Real.exp (-zR) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1nn : 0 ≤ 1 - Real.exp (-(uR / (2 : ℝ) ^ m - zR)) := by
      have := Real.exp_le_one_iff.mpr (show -(uR / (2 : ℝ) ^ m - zR) ≤ 0 by linarith)
      linarith
    calc Real.exp (-zR) - Real.exp (-(uR / (2 : ℝ) ^ m))
        = Real.exp (-zR) * (1 - Real.exp (-(uR / (2 : ℝ) ^ m - zR))) := h1
      _ ≤ 1 * (uR / (2 : ℝ) ^ m - zR) := mul_le_mul hez1 h2 h1nn (by norm_num)
      _ ≤ (2 : ℝ)⁻¹ ^ P := by linarith
  have hy0_total : |(expNegSmallFP z N P : ℝ) / (2 : ℝ) ^ P - Real.exp (-(uR / (2 : ℝ) ^ m))| ≤
      (4 * (N : ℝ) + 1) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N) := by
    calc _ = |((expNegSmallFP z N P : ℝ) / (2 : ℝ) ^ P - Real.exp (-zR)) +
              (Real.exp (-zR) - Real.exp (-(uR / (2 : ℝ) ^ m)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ ((4 * (N : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N)) + (2 : ℝ)⁻¹ ^ P :=
          add_le_add hy0_clip hshift_err
      _ = (4 * (N : ℝ) + 1) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N) := by ring
  -- Step 5: Apply `sqLoopFP_error`
  have hpow_exp : (Real.exp (-(uR / (2 : ℝ) ^ m))) ^ (2 ^ m) = Real.exp (-uR) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    push_cast; field_simp [ne_of_gt h2m]
  have hsq := sqLoopFP_error (expNegSmallFP z N P) P m (Real.exp (-(uR / (2 : ℝ) ^ m)))
    (Nat.min_le_left _ _) (le_of_lt (Real.exp_pos _))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    ((4 * (N : ℝ) + 1) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * N)) hy0_total
  rw [hpow_exp] at hsq
  unfold expNegFP
  convert hsq using 1
  ring

/-! ## 2. Pure Unsigned `ℕ` Fixed-Point `log(s)` -/

/-- Odd-power series loop for `log(T / 2^P)` on `2^P ≤ T ≤ 2^(P+1)`,
using `v = ((T - 2^P) * 2^P) / (T + 2^P)` and `v2 = (v * v) / 2^P`. -/
def logSmallFPLoop (v v2 P : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, v)
  | j + 1 =>
    let (acc, pow) := logSmallFPLoop v v2 P j
    let term := (2 * pow) / (2 * j + 1)
    let nextPow := (pow * v2) / 2 ^ P
    (acc + term, nextPow)

/-- Fixed-point approximation of `log(T / 2^P)` at scale `2^P` for `2^P ≤ T ≤ 2^(P+1)`. -/
def logSmallFP (T M P : ℕ) : ℕ :=
  let v := ((T - 2 ^ P) * 2 ^ P) / (T + 2 ^ P)
  let v2 := (v * v) / 2 ^ P
  (logSmallFPLoop v v2 P M).1

/-- Halving loop to reduce `S ∈ [2^P, 2^(P+b)]` to `(T, e)` with `T ∈ [2^P, 2^(P+1)]` and `S / 2^e = T`. -/
def logReduceLoop (S P : ℕ) : ℕ → ℕ × ℕ
  | 0 => (S, 0)
  | step + 1 =>
    let (T, e) := logReduceLoop S P step
    if 2 ^ (P + 1) ≤ T then (T / 2, e + 1) else (T, e)

/-- Pure unsigned fixed-point approximation of `log(S / 2^P)` at scale `2^P`,
given halving bound `b` (`S ≤ 2^(P+b)`) and series term count `M`. -/
def logFP (S b M P : ℕ) : ℕ :=
  let (T, e) := logReduceLoop S P b
  e * logSmallFP (2 ^ (P + 1)) M P + logSmallFP T M P

/-! ### Error Analysis for `logFP` -/

private lemma logSmallFPLoop_err (T P j : ℕ) (hT1 : 2 ^ P ≤ T) (hT2 : T ≤ 2 ^ (P + 1)) :
    let v := ((T - 2 ^ P) * 2 ^ P) / (T + 2 ^ P)
    let v2 := (v * v) / 2 ^ P
    let xR : ℝ := ((T : ℝ) / (2 : ℝ) ^ P - 1) / ((T : ℝ) / (2 : ℝ) ^ P + 1)
    let res := logSmallFPLoop v v2 P j
    |(res.2 : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * j + 1)| ≤ 4 * (2 : ℝ)⁻¹ ^ P ∧
    |(res.1 : ℝ) / (2 : ℝ) ^ P - ∑ r ∈ Finset.range j, (2 : ℝ) * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)| ≤
      (9 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ P := by
  intro v v2 xR
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hTR1 : 1 ≤ (T : ℝ) / (2 : ℝ) ^ P := by rw [le_div_iff₀ h2P, one_mul]; exact_mod_cast hT1
  have hTR2 : (T : ℝ) / (2 : ℝ) ^ P ≤ 2 := by
    rw [div_le_iff₀ h2P]; have : (T : ℝ) ≤ (2 : ℝ) ^ (P + 1) := by exact_mod_cast hT2
    rw [pow_succ] at this; linarith
  have hx0 : 0 ≤ xR := div_nonneg (by linarith) (by linarith)
  have hx3 : xR ≤ 1 / 3 := by
    dsimp only [xR]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < (T : ℝ) / (2 : ℝ) ^ P + 1)]; linarith
  -- `|v / 2^P - xR| ≤ 2^{-P}`
  have hv_exact : (((T - 2 ^ P) * 2 ^ P : ℕ) : ℝ) / ((T + 2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P = xR := by
    dsimp only [xR]
    rw [Nat.cast_mul, Nat.cast_sub hT1, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [ne_of_gt h2P]
  have hTp_pos : 0 < T + 2 ^ P := Nat.add_pos_right T (by positivity)
  have hv_div := nat_div_real_err ((T - 2 ^ P) * 2 ^ P) (T + 2 ^ P) hTp_pos
  have hv_err : |(v : ℝ) / (2 : ℝ) ^ P - xR| ≤ (2 : ℝ)⁻¹ ^ P := by
    rw [← hv_exact]
    exact nat_div_fp_round_err ((T - 2 ^ P) * 2 ^ P) (T + 2 ^ P) P hTp_pos
  have hv_le_x : (v : ℝ) / (2 : ℝ) ^ P ≤ xR := by
    rw [← hv_exact]
    exact div_le_div_of_nonneg_right (by linarith [hv_div.1]) (le_of_lt h2P)
  have hv_le3 : (v : ℝ) / (2 : ℝ) ^ P ≤ 1 / 3 := hv_le_x.trans hx3
  -- `|v2 / 2^P - xR^2| ≤ 2 * 2^{-P}` and `v2 / 2^P ≤ 1 / 9`
  have hv2_div := nat_div_real_err (v * v) (2 ^ P) (by positivity)
  have hv2_round : |(v2 : ℝ) / (2 : ℝ) ^ P - ((v : ℝ) / (2 : ℝ) ^ P) ^ 2| ≤ (2 : ℝ)⁻¹ ^ P := by
    have hsq : ((v * v : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P = ((v : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
      push_cast; field_simp [ne_of_gt h2P]
    rw [← hsq]
    exact nat_div_fp_round_err (v * v) (2 ^ P) P (by positivity)
  have hv2_err : |(v2 : ℝ) / (2 : ℝ) ^ P - xR ^ 2| ≤ 2 * (2 : ℝ)⁻¹ ^ P := by
    have hsq : |((v : ℝ) / (2 : ℝ) ^ P) ^ 2 - xR ^ 2| ≤ (2 / 3) * |(v : ℝ) / (2 : ℝ) ^ P - xR| := by
      rw [show ((v : ℝ) / (2 : ℝ) ^ P) ^ 2 - xR ^ 2 = ((v : ℝ) / (2 : ℝ) ^ P + xR) * ((v : ℝ) / (2 : ℝ) ^ P - xR) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc |(v2 : ℝ) / (2 : ℝ) ^ P - xR ^ 2|
        = |((v2 : ℝ) / (2 : ℝ) ^ P - ((v : ℝ) / (2 : ℝ) ^ P) ^ 2) + (((v : ℝ) / (2 : ℝ) ^ P) ^ 2 - xR ^ 2)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ ^ P + (2 / 3) * (2 : ℝ)⁻¹ ^ P :=
          add_le_add hv2_round (hsq.trans (mul_le_mul_of_nonneg_left hv_err (by norm_num)))
      _ ≤ 2 * (2 : ℝ)⁻¹ ^ P := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P by positivity]
  have hv2_le9 : (v2 : ℝ) / (2 : ℝ) ^ P ≤ 1 / 9 := by
    have hle1 : (v2 : ℝ) / (2 : ℝ) ^ P ≤ ((v : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
      have hsq : ((v * v : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P = ((v : ℝ) / (2 : ℝ) ^ P) ^ 2 := by
        push_cast; field_simp [ne_of_gt h2P]
      rw [← hsq]
      exact div_le_div_of_nonneg_right (by linarith [hv2_div.1]) (le_of_lt h2P)
    have hnn : 0 ≤ (v : ℝ) / (2 : ℝ) ^ P := by positivity
    nlinarith
  induction j with
  | zero =>
    simp only [logSmallFPLoop, mul_zero, zero_add, pow_one, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero, zero_div, sub_zero, abs_zero]
    exact ⟨hv_err.trans (by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P by positivity]), by positivity⟩
  | succ j ih =>
    obtain ⟨hpow, hacc⟩ := ih
    set acc := (logSmallFPLoop v v2 P j).1
    set p := (logSmallFPLoop v v2 P j).2
    set term := (2 * p) / (2 * j + 1)
    set nextP := (p * v2) / 2 ^ P
    -- Next power error
    have hp_round : |(nextP : ℝ) / (2 : ℝ) ^ P - ((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P)| ≤
        (2 : ℝ)⁻¹ ^ P := by
      have hmul : ((p * v2 : ℕ) : ℝ) / ((2 ^ P : ℕ) : ℝ) / (2 : ℝ) ^ P =
          ((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P) := by
        push_cast; field_simp [ne_of_gt h2P]
      rw [← hmul]
      exact nat_div_fp_round_err (p * v2) (2 ^ P) P (by positivity)
    have hxpow_le : xR ^ (2 * j + 1) ≤ 1 / 3 := by
      calc xR ^ (2 * j + 1) ≤ (1 / 3 : ℝ) ^ (2 * j + 1) := pow_le_pow_left₀ hx0 hx3 _
        _ ≤ (1 / 3 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 3 := pow_one _
    have hnext_err : |(nextP : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * (j + 1) + 1)| ≤ 4 * (2 : ℝ)⁻¹ ^ P := by
      have hpow_split : xR ^ (2 * (j + 1) + 1) = xR ^ (2 * j + 1) * xR ^ 2 := by
        rw [← pow_add]; congr 1
      rw [hpow_split]
      have hdecomp : ((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P) - xR ^ (2 * j + 1) * xR ^ 2 =
          ((p : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * j + 1)) * ((v2 : ℝ) / (2 : ℝ) ^ P) +
          xR ^ (2 * j + 1) * ((v2 : ℝ) / (2 : ℝ) ^ P - xR ^ 2) := by ring
      have hprod_err : |((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P) - xR ^ (2 * j + 1) * xR ^ 2| ≤
          3 * (2 : ℝ)⁻¹ ^ P := by
        rw [hdecomp]
        have hv2_nn : 0 ≤ (v2 : ℝ) / (2 : ℝ) ^ P := by positivity
        calc _ ≤ |((p : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * j + 1)) * ((v2 : ℝ) / (2 : ℝ) ^ P)| +
                 |xR ^ (2 * j + 1) * ((v2 : ℝ) / (2 : ℝ) ^ P - xR ^ 2)| := abs_add_le _ _
          _ = |(p : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * j + 1)| * ((v2 : ℝ) / (2 : ℝ) ^ P) +
              xR ^ (2 * j + 1) * |(v2 : ℝ) / (2 : ℝ) ^ P - xR ^ 2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hv2_nn, abs_of_nonneg (pow_nonneg hx0 _)]
          _ ≤ (4 * (2 : ℝ)⁻¹ ^ P) * (1 / 9) + (1 / 3) * (2 * (2 : ℝ)⁻¹ ^ P) :=
              add_le_add (mul_le_mul hpow hv2_le9 (by positivity) (by positivity))
                (mul_le_mul hxpow_le hv2_err (abs_nonneg _) (by norm_num))
          _ ≤ 3 * (2 : ℝ)⁻¹ ^ P := by linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P by positivity]
      calc |(nextP : ℝ) / (2 : ℝ) ^ P - xR ^ (2 * j + 1) * xR ^ 2|
          = |((nextP : ℝ) / (2 : ℝ) ^ P - ((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P)) +
             (((p : ℝ) / (2 : ℝ) ^ P) * ((v2 : ℝ) / (2 : ℝ) ^ P) - xR ^ (2 * j + 1) * xR ^ 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ ^ P + 3 * (2 : ℝ)⁻¹ ^ P := add_le_add hp_round hprod_err
        _ = 4 * (2 : ℝ)⁻¹ ^ P := by ring
    -- Term error `|term / 2^P - 2 * (1 / (2j + 1)) * xR^(2j+1)| ≤ 9 * 2^{-P}`
    have h2j1 : (1 : ℝ) ≤ 2 * (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hterm_round : |(term : ℝ) / (2 : ℝ) ^ P - 2 * (1 / (2 * (j : ℝ) + 1)) * ((p : ℝ) / (2 : ℝ) ^ P)| ≤
        (2 : ℝ)⁻¹ ^ P := by
      have heq : ((2 * p : ℕ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ P =
          2 * (1 / (2 * (j : ℝ) + 1)) * ((p : ℝ) / (2 : ℝ) ^ P) := by
        push_cast; field_simp [ne_of_gt h2P, show (2 * (j : ℝ) + 1) ≠ 0 by linarith]
      rw [← heq]
      exact nat_div_fp_round_err (2 * p) (2 * j + 1) P (by omega)
    have hterm_err : |(term : ℝ) / (2 : ℝ) ^ P - 2 * (1 / (2 * (j : ℝ) + 1)) * xR ^ (2 * j + 1)| ≤
        9 * (2 : ℝ)⁻¹ ^ P := by
      have hprop : |2 * (1 / (2 * (j : ℝ) + 1)) * ((p : ℝ) / (2 : ℝ) ^ P) -
          2 * (1 / (2 * (j : ℝ) + 1)) * xR ^ (2 * j + 1)| ≤ 8 * (2 : ℝ)⁻¹ ^ P := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        have hfac : 2 * (1 / (2 * (j : ℝ) + 1)) ≤ 2 := by
          have : 1 / (2 * (j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ h2j1 (by linarith)
          linarith
        calc _ ≤ 2 * (4 * (2 : ℝ)⁻¹ ^ P) := mul_le_mul hfac hpow (abs_nonneg _) (by norm_num)
          _ = 8 * (2 : ℝ)⁻¹ ^ P := by ring
      calc _ = |((term : ℝ) / (2 : ℝ) ^ P - 2 * (1 / (2 * (j : ℝ) + 1)) * ((p : ℝ) / (2 : ℝ) ^ P)) +
                (2 * (1 / (2 * (j : ℝ) + 1)) * ((p : ℝ) / (2 : ℝ) ^ P) -
                 2 * (1 / (2 * (j : ℝ) + 1)) * xR ^ (2 * j + 1))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ (2 : ℝ)⁻¹ ^ P + 8 * (2 : ℝ)⁻¹ ^ P := add_le_add hterm_round hprop
        _ = 9 * (2 : ℝ)⁻¹ ^ P := by ring
    refine ⟨hnext_err, ?_⟩
    simp only [logSmallFPLoop, Finset.sum_range_succ, Nat.cast_add]
    have halg : ((acc : ℝ) + (term : ℝ)) / (2 : ℝ) ^ P -
        ((∑ r ∈ Finset.range j, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)) +
         2 * (1 / (2 * (j : ℝ) + 1)) * xR ^ (2 * j + 1)) =
        ((acc : ℝ) / (2 : ℝ) ^ P - ∑ r ∈ Finset.range j, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)) +
        ((term : ℝ) / (2 : ℝ) ^ P - 2 * (1 / (2 * (j : ℝ) + 1)) * xR ^ (2 * j + 1)) := by ring
    rw [halg]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (9 * (j : ℝ)) * (2 : ℝ)⁻¹ ^ P + 9 * (2 : ℝ)⁻¹ ^ P := add_le_add hacc hterm_err
      _ = 9 * ((j : ℝ) + (1 : ℕ)) * (2 : ℝ)⁻¹ ^ P := by push_cast; ring

private lemma logSmallFP_error (T M P : ℕ) (hT1 : 2 ^ P ≤ T) (hT2 : T ≤ 2 ^ (P + 1)) :
    |(logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log ((T : ℝ) / (2 : ℝ) ^ P)| ≤
      (9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M) := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  set tR : ℝ := (T : ℝ) / (2 : ℝ) ^ P
  set xR : ℝ := (tR - 1) / (tR + 1)
  have htR1 : 1 ≤ tR := by rw [le_div_iff₀ h2P, one_mul]; exact_mod_cast hT1
  have htR2 : tR ≤ 2 := by
    rw [div_le_iff₀ h2P]; have : (T : ℝ) ≤ (2 : ℝ) ^ (P + 1) := by exact_mod_cast hT2
    rw [pow_succ] at this; linarith
  have hx0 : 0 ≤ xR := div_nonneg (by linarith) (by linarith)
  have hx3 : xR ≤ 1 / 3 := by
    dsimp only [xR]; rw [div_le_iff₀ (by linarith : (0 : ℝ) < tR + 1)]; linarith
  -- Series tail bound `|Real.log tR - sum| ≤ 2^{-(2M)}`
  have htail : |Real.log tR - ∑ r ∈ Finset.range M, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)| ≤
      (2 : ℝ)⁻¹ ^ (2 * M) := by
    have hlog_eq : Real.log (1 + xR) - Real.log (1 - xR) = Real.log tR := by
      rw [← Real.log_div (by linarith) (by linarith)]
      congr 1; dsimp only [xR]; field_simp [show tR + 1 ≠ 0 by linarith]; ring
    have hhas := Real.hasSum_log_sub_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; linarith : |xR| < 1)
    rw [hlog_eq] at hhas
    have htail_has : HasSum (fun r : ℕ => 2 * (1 / (2 * ((r + M : ℕ) : ℝ) + 1)) * xR ^ (2 * (r + M) + 1))
        (Real.log tR - ∑ r ∈ Finset.range M, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)) := by
      have hshift := (hasSum_nat_add_iff' M).mpr hhas
      simpa [sub_eq_add_neg] using hshift
    have hgeom : HasSum (fun r : ℕ => (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 / 9 : ℝ) ^ r)
        ((2 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 - (1 / 9 : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle : Real.log tR - ∑ r ∈ Finset.range M, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1) ≤
        (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 - (1 / 9 : ℝ))⁻¹ := by
      rw [← htail_has.tsum_eq, ← hgeom.tsum_eq]
      apply htail_has.summable.tsum_le_tsum _ hgeom.summable
      intro r
      have hden1 : (1 : ℝ) ≤ 2 * ((r + M : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (r + M)]
      have h1 : 1 / (2 * ((r + M : ℕ) : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hden1 (by positivity)
      have hpow : xR ^ (2 * (r + M) + 1) ≤ (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 / 9 : ℝ) ^ r := by
        have hp : xR ^ (2 * (r + M) + 1) ≤ (1 / 3 : ℝ) ^ (2 * (r + M) + 1) :=
          pow_le_pow_left₀ hx0 hx3 _
        have heq : (1 / 3 : ℝ) ^ (2 * (r + M) + 1) = (1 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 / 9 : ℝ) ^ r := by
          rw [pow_succ, show 2 * (r + M) = 2 * M + 2 * r by omega, pow_add, pow_mul, pow_mul]
          norm_num; ring
        linarith
      calc 2 * (1 / (2 * ((r + M : ℕ) : ℝ) + 1)) * xR ^ (2 * (r + M) + 1)
          ≤ 2 * 1 * ((1 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 / 9 : ℝ) ^ r) := by gcongr
        _ = (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 / 9 : ℝ) ^ r := by ring
    have hnn : 0 ≤ Real.log tR - ∑ r ∈ Finset.range M, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1) :=
      htail_has.nonneg fun r => by positivity
    rw [abs_of_nonneg hnn]
    calc _ ≤ (2 / 3 : ℝ) * (1 / 9 : ℝ) ^ M * (1 - (1 / 9 : ℝ))⁻¹ := hle
      _ = (3 / 4 : ℝ) * (1 / 9 : ℝ) ^ M := by ring
      _ ≤ 1 * (1 / 4 : ℝ) ^ M := by
          apply mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) M) (by positivity) (by norm_num)
      _ = (2 : ℝ)⁻¹ ^ (2 * M) := by rw [one_mul, pow_mul]; norm_num
  have hloop := (logSmallFPLoop_err T P M hT1 hT2).2
  set S_part : ℝ := ∑ r ∈ Finset.range M, 2 * (1 / (2 * (r : ℝ) + 1)) * xR ^ (2 * r + 1)
  have htri : (logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log tR =
      ((logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - S_part) - (Real.log tR - S_part) := by ring
  rw [htri]
  exact (abs_sub _ _).trans (add_le_add hloop htail)

private lemma logReduceLoop_spec (S P b : ℕ) (hS1 : 2 ^ P ≤ S) (hSb : S ≤ 2 ^ (P + b)) :
    let (T, e) := logReduceLoop S P b
    2 ^ P ≤ T ∧ T ≤ 2 ^ (P + 1) ∧ e ≤ b ∧ T = S / 2 ^ e := by
  have hinv : ∀ s, s ≤ b →
      let (T, e) := logReduceLoop S P s
      2 ^ P ≤ T ∧ T ≤ 2 ^ (P + (b - s) + 1) ∧ e ≤ s ∧ T = S / 2 ^ e := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [logReduceLoop, Nat.sub_zero, pow_zero, Nat.div_one, le_refl, true_and]
      exact ⟨hS1, hSb.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ (P + b))), trivial⟩
    | succ s ih =>
      intro hs
      obtain ⟨hT1, hT2, he, hTeq⟩ := ih (by omega)
      simp only [logReduceLoop]
      split_ifs with hge
      · refine ⟨?_, ?_, by omega, ?_⟩
        · have : 2 ^ (P + 1) = 2 * 2 ^ P := by rw [pow_succ]; ring
          omega
        · have h1 : 2 ^ (P + (b - s) + 1) = 2 * 2 ^ (P + (b - (s + 1)) + 1) := by
            rw [show P + (b - s) + 1 = (P + (b - (s + 1)) + 1) + 1 by omega, pow_succ]; ring
          omega
        · rw [hTeq, Nat.div_div_eq_div_mul, ← pow_succ]
      · refine ⟨hT1, ?_, by omega, hTeq⟩
        have h1 : 2 ^ (P + 1) ≤ 2 ^ (P + (b - (s + 1)) + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  have h := hinv b (le_refl b)
  simp only [Nat.sub_self, add_zero] at h
  exact h

/-- Master accuracy bound for `logFP`:
whenever `2^P ≤ S ≤ 2^(P + b)`,
`|(logFP S b M P : ℝ) / 2^P - Real.log ((S : ℝ) / 2^P)| ≤ (2 : ℝ)⁻¹ ^ P + (b + 1) * (9 * M * 2^{-P} + 2^{-(2M)})`. -/
theorem logFP_error (S b M P : ℕ) (hS1 : 2 ^ P ≤ S) (hSb : S ≤ 2 ^ (P + b)) :
    |(logFP S b M P : ℝ) / (2 : ℝ) ^ P - Real.log ((S : ℝ) / (2 : ℝ) ^ P)| ≤
      (2 : ℝ)⁻¹ ^ P + ((b : ℝ) + 1) * ((9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M)) := by
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  obtain ⟨hT1, hT2, he_le, hTeq⟩ := logReduceLoop_spec S P b hS1 hSb
  set T := (logReduceLoop S P b).1
  set e := (logReduceLoop S P b).2
  have hlog2_err := logSmallFP_error (2 ^ (P + 1)) M P
    (Nat.pow_le_pow_right (by norm_num) (by omega)) (le_refl _)
  have h2_div : ((2 ^ (P + 1) : ℕ) : ℝ) / (2 : ℝ) ^ P = 2 := by
    push_cast; rw [pow_succ]; field_simp [ne_of_gt h2P]
  rw [h2_div] at hlog2_err
  have hlogT_err := logSmallFP_error T M P hT1 hT2
  -- Reduction error `|log(S / 2^P) - (e * log 2 + log(T / 2^P))| ≤ 2^{-P}`
  have hred_err : |Real.log ((S : ℝ) / (2 : ℝ) ^ P) - ((e : ℝ) * Real.log 2 + Real.log ((T : ℝ) / (2 : ℝ) ^ P))| ≤
      (2 : ℝ)⁻¹ ^ P := by
    have hsplit : Real.log ((S : ℝ) / (2 : ℝ) ^ P) =
        (e : ℝ) * Real.log 2 + Real.log ((S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P) := by
      have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
      have hSpos : (0 : ℝ) < (S : ℝ) := by
        have : 0 < S := lt_of_lt_of_le (by positivity) hS1; exact_mod_cast this
      rw [show (S : ℝ) / (2 : ℝ) ^ P = (2 : ℝ) ^ e * ((S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P) by
          field_simp [ne_of_gt h2e, ne_of_gt h2P],
        Real.log_mul (ne_of_gt h2e) (by positivity), Real.log_pow]
    rw [hsplit]
    have hcancel : (e : ℝ) * Real.log 2 + Real.log ((S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P) -
        ((e : ℝ) * Real.log 2 + Real.log ((T : ℝ) / (2 : ℝ) ^ P)) =
        Real.log ((S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P) - Real.log ((T : ℝ) / (2 : ℝ) ^ P) := by ring
    rw [hcancel]
    have hT_ge1 : 1 ≤ (T : ℝ) / (2 : ℝ) ^ P := by rw [le_div_iff₀ h2P, one_mul]; exact_mod_cast hT1
    have hdiv := nat_div_real_err S (2 ^ e) (by positivity)
    have hSdiv_ge1 : 1 ≤ (S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P := by
      have h1 : (T : ℝ) ≤ (S : ℝ) / (2 : ℝ) ^ e := by rw [hTeq]; push_cast at hdiv; linarith [hdiv.1]
      exact hT_ge1.trans (div_le_div_of_nonneg_right h1 (le_of_lt h2P))
    calc |Real.log ((S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P) - Real.log ((T : ℝ) / (2 : ℝ) ^ P)|
        ≤ |(S : ℝ) / (2 : ℝ) ^ e / (2 : ℝ) ^ P - (T : ℝ) / (2 : ℝ) ^ P| :=
          log_lipschitz_on_ge_one hSdiv_ge1 hT_ge1
      _ ≤ (2 : ℝ)⁻¹ ^ P := by
          rw [hTeq, abs_sub_comm]
          have h1 := nat_div_fp_round_err S (2 ^ e) P (by positivity)
          simpa using h1
  have heR : (e : ℝ) ≤ (b : ℝ) := by exact_mod_cast he_le
  unfold logFP
  dsimp only
  have hcast : ((e * logSmallFP (2 ^ (P + 1)) M P + logSmallFP T M P : ℕ) : ℝ) / (2 : ℝ) ^ P =
      (e : ℝ) * ((logSmallFP (2 ^ (P + 1)) M P : ℝ) / (2 : ℝ) ^ P) +
      (logSmallFP T M P : ℝ) / (2 : ℝ) ^ P := by push_cast; ring
  rw [hcast]
  have halg : (e : ℝ) * ((logSmallFP (2 ^ (P + 1)) M P : ℝ) / (2 : ℝ) ^ P) +
      (logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log ((S : ℝ) / (2 : ℝ) ^ P) =
      (e : ℝ) * ((logSmallFP (2 ^ (P + 1)) M P : ℝ) / (2 : ℝ) ^ P - Real.log 2) +
      ((logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log ((T : ℝ) / (2 : ℝ) ^ P)) -
      (Real.log ((S : ℝ) / (2 : ℝ) ^ P) - ((e : ℝ) * Real.log 2 + Real.log ((T : ℝ) / (2 : ℝ) ^ P))) := by ring
  rw [halg]
  have herr_nn : 0 ≤ (9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M) := by positivity
  calc _ ≤ |(e : ℝ) * ((logSmallFP (2 ^ (P + 1)) M P : ℝ) / (2 : ℝ) ^ P - Real.log 2) +
            ((logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log ((T : ℝ) / (2 : ℝ) ^ P))| +
           |Real.log ((S : ℝ) / (2 : ℝ) ^ P) - ((e : ℝ) * Real.log 2 + Real.log ((T : ℝ) / (2 : ℝ) ^ P))| :=
          abs_sub _ _
    _ ≤ (|(e : ℝ) * ((logSmallFP (2 ^ (P + 1)) M P : ℝ) / (2 : ℝ) ^ P - Real.log 2)| +
         |(logSmallFP T M P : ℝ) / (2 : ℝ) ^ P - Real.log ((T : ℝ) / (2 : ℝ) ^ P)|) +
        (2 : ℝ)⁻¹ ^ P := add_le_add (abs_add_le _ _) hred_err
    _ ≤ ((b : ℝ) * ((9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M)) +
         ((9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M))) + (2 : ℝ)⁻¹ ^ P := by
          gcongr
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul heR hlog2_err (abs_nonneg _) (Nat.cast_nonneg _)
    _ = (2 : ℝ)⁻¹ ^ P + ((b : ℝ) + 1) * ((9 * (M : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * M)) := by ring

/-! ## 3. Pure Unsigned Fixed-Point Action-Score Evaluation & Greedy Recovery -/

/-- Canonical fixed-point parameters derived purely from `(k, b)`:
- cutoff `H = k + b + 6`
- halving shift `m = Nat.log 2 (2 * H) + 1` (so `2 * H ≤ 2^m`)
- exp Taylor pairs `N_exp = k + b + 16`
- log odd-power terms `M_log = k + b + 10`
- uniform binary precision `P = 3 * (k + b) + 30`. -/
def fpH (k b : ℕ) : ℕ := k + b + 6
def fpShift (k b : ℕ) : ℕ := Nat.log 2 (2 * fpH k b) + 1
def fpExpPairs (k b : ℕ) : ℕ := k + b + 16
def fpLogTerms (k b : ℕ) : ℕ := k + b + 10
def fpPrec (k b : ℕ) : ℕ := 3 * (k + b) + 30

/-- Quantize a nonnegative rational `x_j` into unsigned fixed-point `Y_j ≈ (2^k - 1) * x_j * 2^P`. -/
def quantizeY (k P : ℕ) (xj : ℚ) : ℕ :=
  ((2 ^ k - 1) * xj.num.toNat * 2 ^ P) / xj.den

/-- Pure unsigned `ℕ` fixed-point unscaled action score `scoreFP ≈ log(∑ w_pj exp((2^k - 1) x_j)) * 2^P`. -/
def evalActionScoreFP {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (Y : Fin n → ℕ) (k b : ℕ) (p : Fin r) : ℕ :=
  let P := fpPrec k b
  let H := fpH k b
  let mShift := fpShift k b
  let Nexp := fpExpPairs k b
  let Mlog := fpLogTerms k b
  let aFP := (List.finRange n).foldl
    (fun acc j => if 0 < G.weight p j then max acc (Y j) else acc) 0
  let sApprox := (List.finRange n).foldl (fun acc j =>
    let w := G.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
    else acc) 0
  let sClip := max (2 ^ P) (min (2 ^ (P + b)) sApprox)
  aFP + logFP sClip b Mlog P

/-- Pure unsigned `ℕ` argmax over `G.nextP a` (breaks ties by smallest index). -/
def argmaxNatFin {r : ℕ} (s : Finset (Fin r)) (hs : s.Nonempty) (f : Fin r → ℕ) :
    {p : Fin r // p ∈ s ∧ ∀ q ∈ s, f q ≤ f p} :=
  let m : ℕ := (s.image f).max' (hs.image f)
  let best := s.filter (fun p => f p = m)
  have hbest_ne : best.Nonempty := by
    have hm : m ∈ s.image f := Finset.max'_mem (s.image f) (hs.image f)
    obtain ⟨p, hp_s, hp_eq⟩ := Finset.mem_image.mp hm
    exact ⟨p, Finset.mem_filter.mpr ⟨hp_s, hp_eq⟩⟩
  let p0 := best.min' hbest_ne
  have hp0_mem : p0 ∈ best := Finset.min'_mem best hbest_ne
  ⟨p0, (Finset.mem_filter.mp hp0_mem).1, fun q hq => by
    rw [(Finset.mem_filter.mp hp0_mem).2]
    exact Finset.le_max' (s.image f) (f q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)⟩

/-- Pure unsigned `ℕ` argmin over `G.nextT i` (breaks ties by smallest index). -/
def argminNatFin {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) (f : Fin m → ℕ) :
    {a : Fin m // a ∈ s ∧ ∀ b ∈ s, f a ≤ f b} :=
  let mv : ℕ := (s.image f).min' (hs.image f)
  let best := s.filter (fun a => f a = mv)
  have hbest_ne : best.Nonempty := by
    have hm : mv ∈ s.image f := Finset.min'_mem (s.image f) (hs.image f)
    obtain ⟨a, ha_s, ha_eq⟩ := Finset.mem_image.mp hm
    exact ⟨a, Finset.mem_filter.mpr ⟨ha_s, ha_eq⟩⟩
  let a0 := best.min' hbest_ne
  have ha0_mem : a0 ∈ best := Finset.min'_mem best hbest_ne
  ⟨a0, (Finset.mem_filter.mp ha0_mem).1, fun b hb => by
    rw [(Finset.mem_filter.mp ha0_mem).2]
    exact Finset.min'_le (s.image f) (f b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)⟩

/-- Greedy strategy recovery directly from unsigned fixed-point scores `scoreFP : Fin r → ℕ`. -/
def greedyRecoverFP {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (scoreFP : Fin r → ℕ) (k b : ℕ) :
    GreedyPair G (fun p => (2 : ℝ)⁻¹ ^ k * ((scoreFP p : ℝ) / (2 : ℝ) ^ (fpPrec k b))) :=
  let tFun : Fin m → Fin r := fun a => (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreFP).val
  let sFun : Fin n → Fin m := fun i => (argminNatFin (G.nextT i) (G.nextT_nonempty i) (fun a => scoreFP (tFun a))).val
  { s := ⟨sFun, fun i => (argminNatFin (G.nextT i) (G.nextT_nonempty i) (fun a => scoreFP (tFun a))).property.1⟩
    t := ⟨tFun, fun a => (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreFP).property.1⟩
    max_t := fun a p hp => by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (argmaxNatFin (G.nextP a) (G.nextP_nonempty a) scoreFP).property.2 p hp
    min_s := fun i a ha => by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (argminNatFin (G.nextT i) (G.nextT_nonempty i) (fun c => scoreFP (tFun c))).property.2 a ha }

/-! ### Proof of `evalActionScoreFP_error` -/

private lemma foldl_max_pos {n : ℕ} (w Y : Fin n → ℕ) (hw : 0 < ∑ j : Fin n, w j) :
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

private lemma foldl_add_finRange {n : ℕ} (f : Fin n → ℕ) :
    (List.finRange n).foldl (fun acc j => acc + f j) 0 = ∑ j : Fin n, f j := by
  have hgen : ∀ (l : List (Fin n)) (init : ℕ),
      l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hgen, zero_add]
  rw [← Fin.sum_univ_def]

private lemma logSumExp_lipschitz_inf {n : ℕ} (w : Fin n → ℕ) (y1 y2 : Fin n → ℝ) (ε : ℝ)
    (hw : 0 < ∑ j : Fin n, w j) (_hε : 0 ≤ ε)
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

private lemma two_pow_gt_linear (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

/-- Core accuracy theorem: `evalActionScoreFP` approximates `G.actionScore x δ p`
within `δ^2 / 4`, matching the exact hypothesis required by `gameSaddleRecovery`! -/
theorem evalActionScoreFP_error {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (k b : ℕ) (p : Fin r)
    (hx0 : ∀ j, 0 ≤ (x j : ℝ))
    (hM : ∑ j : Fin n, G.weight p j ≤ 2 ^ b) :
    let δ : ℝ := (2 : ℝ)⁻¹ ^ k
    let P := fpPrec k b
    let Y : Fin n → ℕ := fun j => quantizeY k P (x j)
    |G.actionScore (fun j => (x j : ℝ)) δ p -
      δ * ((evalActionScoreFP G Y k b p : ℝ) / (2 : ℝ) ^ P)| ≤ δ ^ 2 / 4 := by
  intro δ P Y
  set H := fpH k b
  set mShift := fpShift k b
  set Nexp := fpExpPairs k b
  set Mlog := fpLogTerms k b
  set W : ℝ := (2 : ℝ) ^ b
  have h2P : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
  have hW1 : (1 : ℝ) ≤ W := one_le_pow₀ (by norm_num)
  have hδ_pos : 0 < δ := by positivity
  -- Exact real exponents `y j = (1 - δ) * x j / δ = (2^k - 1) * x j`
  let yR : Fin n → ℝ := fun j => (1 - δ) * (x j : ℝ) / δ
  let yFP : Fin n → ℝ := fun j => (Y j : ℝ) / (2 : ℝ) ^ P
  have hyR_eq : ∀ j, yR j = ((2 ^ k - 1 : ℕ) : ℝ) * (x j : ℝ) := by
    intro j
    dsimp only [yR, δ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [inv_pow, div_inv_eq_mul]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2k]
  -- Quantization error `|yR j - yFP j| ≤ 2^{-P}`
  have hquant : ∀ j : Fin n, |yR j - yFP j| ≤ (2 : ℝ)⁻¹ ^ P := by
    intro j
    rw [hyR_eq j]
    have hxj_nn : (0 : ℚ) ≤ x j := by exact_mod_cast hx0 j
    have hnum_nn : 0 ≤ (x j).num := Rat.num_nonneg.mpr hxj_nn
    have htoNat : ((x j).num.toNat : ℝ) = ((x j).num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hexact : ((((2 ^ k - 1) * (x j).num.toNat * 2 ^ P : ℕ) : ℝ) / ((x j).den : ℝ)) / (2 : ℝ) ^ P =
        ((2 ^ k - 1 : ℕ) : ℝ) * (x j : ℝ) := by
      rw [Rat.cast_def, ← htoNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt h2P, show ((x j).den : ℝ) ≠ 0 by exact_mod_cast (x j).pos.ne']
    dsimp only [yFP, Y, quantizeY]
    rw [← hexact, abs_sub_comm]
    exact nat_div_fp_round_err ((2 ^ k - 1) * (x j).num.toNat * 2 ^ P) (x j).den P (x j).pos
  -- Apply `finite_precision_logSumExp_error` to `yFP` with `q = k + 2`
  set aFP := (List.finRange n).foldl
    (fun acc j => if 0 < G.weight p j then max acc (Y j) else acc) 0
  obtain ⟨ha_maxN, ha_attN⟩ := foldl_max_pos (G.weight p) Y (G.weight_pos p)
  have ha_max : ∀ j, 0 < G.weight p j → yFP j ≤ (aFP : ℝ) / (2 : ℝ) ^ P := fun j hw =>
    div_le_div_of_nonneg_right (by exact_mod_cast ha_maxN j hw) (le_of_lt h2P)
  have ha_att : ∃ j, 0 < G.weight p j ∧ yFP j = (aFP : ℝ) / (2 : ℝ) ^ P := by
    obtain ⟨j0, hj0, hjeq⟩ := ha_attN
    exact ⟨j0, hj0, by dsimp only [yFP]; rw [hjeq]⟩
  -- Cutoff `W * exp(-H) ≤ 2^{-(k + 6)}`
  have hcut : W * Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 4) := by
    have hexp_inv : Real.exp (-1) ≤ (2 : ℝ)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexp_H : Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ H := by
      have : Real.exp (-(H : ℝ)) = (Real.exp (-1)) ^ H := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_inv H
    calc W * Real.exp (-(H : ℝ))
        ≤ (2 : ℝ) ^ b * (2 : ℝ)⁻¹ ^ H := mul_le_mul_of_nonneg_left hexp_H (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k + 2 + 4) := by
          dsimp only [H, fpH]
          rw [show k + b + 6 = b + (k + 2 + 4) by omega, pow_add (2 : ℝ)⁻¹, ← mul_assoc,
            ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
  -- Exp approximation accuracy for kept indices (use exact value on zero-weight indices)
  let eApprox : Fin n → ℝ := fun j =>
    if 0 < G.weight p j then (expNegFP (aFP - Y j) mShift Nexp P : ℝ) / (2 : ℝ) ^ P
    else Real.exp (yFP j - (aFP : ℝ) / (2 : ℝ) ^ P)
  have h2m_ge : 2 * H ≤ 2 ^ mShift := by
    dsimp only [mShift, fpShift]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (2 * H))
  have h2m_le : 2 ^ mShift ≤ 4 * H := by
    change 2 ^ (Nat.log 2 (2 * H) + 1) ≤ 4 * H
    rw [pow_succ]
    have hlog : 2 ^ Nat.log 2 (2 * H) ≤ 2 * H := Nat.pow_log_le_self 2 (by change 2 * (k + b + 6) ≠ 0; omega)
    omega
  have h4H_le : 4 * H ≤ 2 ^ (k + b + 8) := by
    have h1 := two_pow_gt_linear (k + b + 5)
    have h2 : 2 ^ (k + b + 8) = 8 * 2 ^ (k + b + 5) := by
      rw [show k + b + 8 = 3 + (k + b + 5) by omega, pow_add]; norm_num
    change 4 * (k + b + 6) ≤ 2 ^ (k + b + 8); omega
  have h4N_le : 4 * Nexp + 2 ≤ 2 ^ (k + b + 8) := by
    have h1 := two_pow_gt_linear (k + b + 6)
    have h2 : 2 ^ (k + b + 8) = 4 * 2 ^ (k + b + 6) := by
      rw [show k + b + 8 = 2 + (k + b + 6) by omega, pow_add]; norm_num
    change 4 * (k + b + 16) + 2 ≤ 2 ^ (k + b + 8)
    have h3 := two_pow_gt_linear (k + b + 5)
    have h4 : 2 ^ (k + b + 6) = 2 * 2 ^ (k + b + 5) := by rw [pow_succ]; ring
    have h5 : 16 ≤ 2 ^ (k + b + 5) := (by norm_num : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hexp_acc : ∀ j, -(H : ℝ) ≤ yFP j - (aFP : ℝ) / (2 : ℝ) ^ P →
      |eApprox j - Real.exp (yFP j - (aFP : ℝ) / (2 : ℝ) ^ P)| ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 4) / W := by
    intro j hj
    dsimp only [eApprox]
    split_ifs with hwj
    · have hYle : Y j ≤ aFP := ha_maxN j hwj
      have hU_le : aFP - Y j ≤ H * 2 ^ P := by
        have hdiff : yFP j - (aFP : ℝ) / (2 : ℝ) ^ P = -(((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P) := by
          dsimp only [yFP]; rw [Nat.cast_sub hYle]; ring
        rw [hdiff] at hj
        have h1 : ((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P ≤ (H : ℝ) := by linarith
        rw [div_le_iff₀ h2P] at h1
        exact_mod_cast h1
      have hU_half : (aFP - Y j) / 2 ^ mShift ≤ 2 ^ P / 2 := by
        have hP_pos : 1 ≤ P := by change 1 ≤ 3 * (k + b) + 30; omega
        have h2P_even : 2 * (2 ^ P / 2) = 2 ^ P := by
          have hpow : 2 ^ P = 2 * 2 ^ (P - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hP_pos]
            rw [pow_succ, mul_comm]
          rw [hpow, Nat.mul_div_cancel_left _ (by norm_num)]
        have hmul : aFP - Y j ≤ (2 ^ P / 2) * 2 ^ mShift := by
          calc aFP - Y j ≤ H * 2 ^ P := hU_le
            _ = H * (2 * (2 ^ P / 2)) := by rw [h2P_even]
            _ = (2 ^ P / 2) * (2 * H) := by ring
            _ ≤ (2 ^ P / 2) * 2 ^ mShift := Nat.mul_le_mul_left _ h2m_ge
        exact Nat.div_le_of_le_mul (by rwa [mul_comm])
      have herr := expNegFP_error (aFP - Y j) mShift Nexp P hU_half (by dsimp only [Nexp, fpExpPairs]; omega)
      have hdiff : yFP j - (aFP : ℝ) / (2 : ℝ) ^ P = -(((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P) := by
        dsimp only [yFP]; rw [Nat.cast_sub hYle]; ring
      rw [hdiff]
      have h2mR : (2 : ℝ) ^ mShift ≤ (2 : ℝ) ^ (k + b + 8) := by
        have h : ((2 ^ mShift : ℕ) : ℝ) ≤ ((2 ^ (k + b + 8) : ℕ) : ℝ) :=
          Nat.cast_le.mpr (h2m_le.trans h4H_le)
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
      have h4NR : 4 * (Nexp : ℝ) + 2 ≤ (2 : ℝ) ^ (k + b + 8) := by
        have h : ((4 * Nexp + 2 : ℕ) : ℝ) ≤ ((2 ^ (k + b + 8) : ℕ) : ℝ) :=
          Nat.cast_le.mpr h4N_le
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      have hP_eq : P = (2 * (k + b) + 16) + (k + b + 14) := by change 3 * (k + b) + 30 = _; omega
      have h2N_eq : 2 * Nexp = (k + b + 8) + (k + b + 24) := by change 2 * (k + b + 16) = _; omega
      have h2Pinv_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := pow_nonneg (by norm_num) P
      have h2Ninv_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * Nexp) := pow_nonneg (by norm_num) (2 * Nexp)
      have h2k8_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (k + b + 8) := pow_nonneg (by norm_num) (k + b + 8)
      have h4N_nn : (0 : ℝ) ≤ 4 * (Nexp : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) Nexp]
      have hterm1 : (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P) ≤ (2 : ℝ)⁻¹ ^ (k + b + 7) := by
        calc (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P)
            ≤ (2 : ℝ) ^ (k + b + 8) * ((2 : ℝ) ^ (k + b + 8) * (2 : ℝ)⁻¹ ^ P) :=
              mul_le_mul h2mR (mul_le_mul_of_nonneg_right h4NR h2Pinv_nn) (mul_nonneg h4N_nn h2Pinv_nn) h2k8_nn
          _ = (2 : ℝ) ^ (2 * (k + b) + 16) * (2 : ℝ)⁻¹ ^ P := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega
          _ = (2 : ℝ)⁻¹ ^ (k + b + 14) := by
              rw [hP_eq, pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
          _ ≤ (2 : ℝ)⁻¹ ^ (k + b + 7) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hterm2 : (2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp) ≤ (2 : ℝ)⁻¹ ^ (k + b + 7) := by
        calc (2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp)
            ≤ (2 : ℝ) ^ (k + b + 8) * (2 : ℝ)⁻¹ ^ (2 * Nexp) :=
              mul_le_mul_of_nonneg_right h2mR h2Ninv_nn
          _ = (2 : ℝ)⁻¹ ^ (k + b + 24) := by
              rw [h2N_eq, pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
          _ ≤ (2 : ℝ)⁻¹ ^ (k + b + 7) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hsum_bound : (2 : ℝ)⁻¹ ^ (k + b + 7) + (2 : ℝ)⁻¹ ^ (k + b + 7) = (2 : ℝ)⁻¹ ^ (k + 2 + 4) / W := by
        dsimp only [W]
        rw [div_eq_mul_inv, ← inv_pow, ← pow_add, show k + b + 7 = (k + 2 + 4 + b) + 1 by omega, pow_succ]
        ring
      calc _ ≤ (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Nexp)) := herr
        _ = (2 : ℝ) ^ mShift * ((4 * (Nexp : ℝ) + 2) * (2 : ℝ)⁻¹ ^ P) +
            (2 : ℝ) ^ mShift * (2 : ℝ)⁻¹ ^ (2 * Nexp) := by ring
        _ ≤ (2 : ℝ)⁻¹ ^ (k + b + 7) + (2 : ℝ)⁻¹ ^ (k + b + 7) := add_le_add hterm1 hterm2
        _ = (2 : ℝ)⁻¹ ^ (k + 2 + 4) / W := hsum_bound
    · simp only [sub_self, abs_zero]; positivity
  -- Identify `sApprox` and `sClip` with the real counterparts
  let kept := Finset.univ.filter (fun j : Fin n => -(H : ℝ) ≤ yFP j - (aFP : ℝ) / (2 : ℝ) ^ P)
  set sApproxN := (List.finRange n).foldl (fun acc j =>
    let w := G.weight p j
    if 0 < w then
      let U := aFP - Y j
      if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
    else acc) 0
  set sClipN := max (2 ^ P) (min (2 ^ (P + b)) sApproxN)
  have hsApprox_eq : (sApproxN : ℝ) / (2 : ℝ) ^ P = ∑ j ∈ kept, (G.weight p j : ℝ) * eApprox j := by
    have hfold : sApproxN = ∑ j : Fin n,
        (if 0 < G.weight p j then if aFP - Y j ≤ H * 2 ^ P then G.weight p j * expNegFP (aFP - Y j) mShift Nexp P else 0 else 0) := by
      have hstep := foldl_add_finRange (fun j : Fin n =>
        if 0 < G.weight p j then if aFP - Y j ≤ H * 2 ^ P then G.weight p j * expNegFP (aFP - Y j) mShift Nexp P else 0 else 0)
      rw [← hstep]
      have hgen : ∀ (l : List (Fin n)) (init : ℕ),
          l.foldl (fun acc j =>
            let w := G.weight p j
            if 0 < w then
              let U := aFP - Y j
              if U ≤ H * 2 ^ P then acc + w * expNegFP U mShift Nexp P else acc
            else acc) init =
          l.foldl (fun acc j =>
            acc + (if 0 < G.weight p j then if aFP - Y j ≤ H * 2 ^ P then G.weight p j * expNegFP (aFP - Y j) mShift Nexp P else 0 else 0)) init := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro init
          simp only [List.foldl_cons]
          split_ifs
          · exact ih _
          · simp only [add_zero]; exact ih _
          · simp only [add_zero]; exact ih _
      exact hgen (List.finRange n) 0
    rw [hfold, Nat.cast_sum, Finset.sum_div, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hwj : 0 < G.weight p j
    · have hYle : Y j ≤ aFP := ha_maxN j hwj
      have hiff : aFP - Y j ≤ H * 2 ^ P ↔ -(H : ℝ) ≤ yFP j - (aFP : ℝ) / (2 : ℝ) ^ P := by
        have hdiff : yFP j - (aFP : ℝ) / (2 : ℝ) ^ P = -(((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P) := by
          dsimp only [yFP]; rw [Nat.cast_sub hYle]; ring
        rw [hdiff]
        constructor
        · intro h
          have hR : ((aFP - Y j : ℕ) : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ P := by exact_mod_cast h
          have : ((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P ≤ (H : ℝ) := (div_le_iff₀ h2P).mpr hR
          linarith
        · intro h
          have hR : ((aFP - Y j : ℕ) : ℝ) / (2 : ℝ) ^ P ≤ (H : ℝ) := by linarith
          have hR2 : ((aFP - Y j : ℕ) : ℝ) ≤ (H : ℝ) * (2 : ℝ) ^ P := (div_le_iff₀ h2P).mp hR
          exact_mod_cast hR2
      dsimp only [eApprox]
      by_cases hU : aFP - Y j ≤ H * 2 ^ P
      · have hU' := hiff.mp hU
        simp only [hwj, hU, hU', ↓reduceIte, Nat.cast_mul, mul_div_assoc]
      · have hU' : ¬(-(H : ℝ) ≤ yFP j - (aFP : ℝ) / (2 : ℝ) ^ P) := fun h => hU (hiff.mpr h)
        simp only [hwj, hU, hU', ↓reduceIte, Nat.cast_zero, zero_div]
    · have hw0 : G.weight p j = 0 := Nat.eq_zero_of_not_pos hwj
      simp [hw0]
  have hsClip_eq : (sClipN : ℝ) / (2 : ℝ) ^ P = max 1 (min W (∑ j ∈ kept, (G.weight p j : ℝ) * eApprox j)) := by
    rw [← hsApprox_eq]
    have hdiv_min : ∀ a c : ℕ, ((min a c : ℕ) : ℝ) / (2 : ℝ) ^ P = min ((a : ℝ) / (2 : ℝ) ^ P) ((c : ℝ) / (2 : ℝ) ^ P) := by
      intro a c
      rcases le_total a c with hle | hle
      · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
      · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
    have hdiv_max : ∀ a c : ℕ, ((max a c : ℕ) : ℝ) / (2 : ℝ) ^ P = max ((a : ℝ) / (2 : ℝ) ^ P) ((c : ℝ) / (2 : ℝ) ^ P) := by
      intro a c
      rcases le_total a c with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right (by exact_mod_cast hle) (le_of_lt h2P))]
    dsimp only [sClipN, W]
    rw [hdiv_max, hdiv_min, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      div_self (ne_of_gt h2P), pow_add, mul_div_cancel_left₀ _ (ne_of_gt h2P)]
  -- Log approximation error `|logFP sClipN b Mlog P / 2^P - log sClip| ≤ 2^{-(k + 4)}`
  have hsClip_ge : 2 ^ P ≤ sClipN := le_max_left _ _
  have hsClip_le : sClipN ≤ 2 ^ (P + b) :=
    max_le (Nat.pow_le_pow_right (by norm_num) (by omega)) (min_le_left _ _)
  have hlog_acc : |(logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P -
      Real.log (max 1 (min W (∑ j ∈ kept, (G.weight p j : ℝ) * eApprox j)))| ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 2) := by
    rw [← hsClip_eq]
    have hle := logFP_error sClipN b Mlog P hsClip_ge hsClip_le
    have hb1 : b + 1 ≤ 2 ^ (b + 1) := two_pow_gt_linear b |>.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h9M : 9 * Mlog ≤ 2 ^ (k + b + 10) := by
      have h1 := two_pow_gt_linear (k + b + 6)
      have h2 : 2 ^ (k + b + 10) = 16 * 2 ^ (k + b + 6) := by
        rw [show k + b + 10 = 4 + (k + b + 6) by omega, pow_add]; norm_num
      dsimp only [Mlog, fpLogTerms]; omega
    have htermA : (2 : ℝ)⁻¹ ^ P ≤ (2 : ℝ)⁻¹ ^ (k + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [P, fpPrec]; omega)
    have h2Pinv_nn' : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ P := pow_nonneg (by norm_num) P
    have h2Minv_nn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 * Mlog) := pow_nonneg (by norm_num) (2 * Mlog)
    have h2b1_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (b + 1) := pow_nonneg (by norm_num) (b + 1)
    have h9M_nn : (0 : ℝ) ≤ 9 * (Mlog : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) Mlog]
    have hP_eq2 : P = (k + 2 * b + 11) + (2 * k + b + 19) := by change 3 * (k + b) + 30 = _; omega
    have h2M_eq : 2 * Mlog = (b + 1) + (2 * k + b + 19) := by change 2 * (k + b + 10) = _; omega
    have hb1R : (b : ℝ) + 1 ≤ (2 : ℝ) ^ (b + 1) := by
      have h : ((b + 1 : ℕ) : ℝ) ≤ ((2 ^ (b + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hb1
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using h
    have h9MR : 9 * (Mlog : ℝ) ≤ (2 : ℝ) ^ (k + b + 10) := by
      have h : ((9 * Mlog : ℕ) : ℝ) ≤ ((2 ^ (k + b + 10) : ℕ) : ℝ) := Nat.cast_le.mpr h9M
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
    have htermB : ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P) ≤ (2 : ℝ)⁻¹ ^ (k + 6) := by
      calc ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P)
          ≤ (2 : ℝ) ^ (b + 1) * ((2 : ℝ) ^ (k + b + 10) * (2 : ℝ)⁻¹ ^ P) :=
            mul_le_mul hb1R (mul_le_mul_of_nonneg_right h9MR h2Pinv_nn') (mul_nonneg h9M_nn h2Pinv_nn') h2b1_nn
        _ = (2 : ℝ) ^ (k + 2 * b + 11) * (2 : ℝ)⁻¹ ^ P := by
            rw [← mul_assoc, ← pow_add]; congr 2; omega
        _ = (2 : ℝ)⁻¹ ^ (2 * k + b + 19) := by
            rw [hP_eq2, pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 6) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htermC : ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog) ≤ (2 : ℝ)⁻¹ ^ (k + 6) := by
      calc ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog)
          ≤ (2 : ℝ) ^ (b + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog) :=
            mul_le_mul_of_nonneg_right hb1R h2Minv_nn
        _ = (2 : ℝ)⁻¹ ^ (2 * k + b + 19) := by
            rw [h2M_eq, pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        _ ≤ (2 : ℝ)⁻¹ ^ (k + 6) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : (2 : ℝ)⁻¹ ^ (k + 6) + ((2 : ℝ)⁻¹ ^ (k + 6) + (2 : ℝ)⁻¹ ^ (k + 6)) ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 2) := by
      rw [show k + 6 = (k + 2 + 2) + 2 by omega, pow_add]
      have hnn : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 2) := pow_nonneg (by norm_num) _
      have hsq : ((2 : ℝ)⁻¹) ^ 2 = (1 : ℝ) / 4 := by norm_num
      rw [hsq]; linarith
    calc _ ≤ (2 : ℝ)⁻¹ ^ P + ((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (2 * Mlog)) := hle
      _ = (2 : ℝ)⁻¹ ^ P + (((b : ℝ) + 1) * ((9 * (Mlog : ℝ)) * (2 : ℝ)⁻¹ ^ P) +
          ((b : ℝ) + 1) * (2 : ℝ)⁻¹ ^ (2 * Mlog)) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 6) + ((2 : ℝ)⁻¹ ^ (k + 6) + (2 : ℝ)⁻¹ ^ (k + 6)) :=
          add_le_add htermA (add_le_add htermB htermC)
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 2 + 2) := h3
  -- Combine `finite_precision_logSumExp_error` on `yFP` with `logSumExp_lipschitz_inf` on `yR vs yFP`
  have hMR : (∑ j : Fin n, (G.weight p j : ℝ)) ≤ W := by
    have h := (Nat.cast_le (α := ℝ)).mpr hM
    simpa only [W, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using h
  have hlse := finite_precision_logSumExp_error (G.weight p) yFP W (H : ℝ) ((aFP : ℝ) / (2 : ℝ) ^ P)
    (k + 2) eApprox ((logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P)
    hW1 (G.weight_pos p) hMR ha_max ha_att hcut hexp_acc hlog_acc
  have hlip := logSumExp_lipschitz_inf (G.weight p) yR yFP ((2 : ℝ)⁻¹ ^ P) (G.weight_pos p)
    (pow_nonneg (by norm_num) P) hquant
  have hscore_cast : ((evalActionScoreFP G Y k b p : ℝ) / (2 : ℝ) ^ P) =
      (aFP : ℝ) / (2 : ℝ) ^ P + (logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P := by
    unfold evalActionScoreFP; push_cast; ring
  rw [hscore_cast]
  unfold Game.actionScore
  rw [← mul_sub, abs_mul, abs_of_pos hδ_pos]
  have htotal : |Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)) -
      ((aFP : ℝ) / (2 : ℝ) ^ P + (logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P)| ≤ (2 : ℝ)⁻¹ ^ (k + 2) := by
    have hP_le : (2 : ℝ)⁻¹ ^ P ≤ (2 : ℝ)⁻¹ ^ (k + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp only [P, fpPrec]; omega)
    calc _ = |(Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yR j)) -
               Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j))) -
              (((aFP : ℝ) / (2 : ℝ) ^ P + (logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P) -
               Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp (yFP j)))| := by ring_nf
      _ ≤ _ := abs_sub _ _
      _ ≤ (2 : ℝ)⁻¹ ^ P + (2 : ℝ)⁻¹ ^ (k + 2 + 1) := add_le_add hlip hlse
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 3) + (2 : ℝ)⁻¹ ^ (k + 3) := add_le_add hP_le (le_refl _)
      _ = (2 : ℝ)⁻¹ ^ (k + 2) := by rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; ring
  calc δ * |Real.log (∑ j : Fin n, (G.weight p j : ℝ) * Real.exp ((1 - δ) * (x j : ℝ) / δ)) -
          ((aFP : ℝ) / (2 : ℝ) ^ P + (logFP sClipN b Mlog P : ℝ) / (2 : ℝ) ^ P)|
      ≤ δ * (2 : ℝ)⁻¹ ^ (k + 2) := mul_le_mul_of_nonneg_left htotal (le_of_lt hδ_pos)
    _ = δ ^ 2 / 4 := by dsimp only [δ]; rw [pow_add]; ring

/-! ## 4. Fast Exact End-to-End Solver (Fixed-Point Recovery + Faddeev-LeVerrier Charpoly) -/

/-- Exact characteristic polynomial of the reachable submatrix from state `i` computed via
polynomial-time Faddeev-LeVerrier (`faddeevCharpoly`). -/
def stateValuePolyFaddeev {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) : List ℤ :=
  let reach := reachableFinsetComp M i
  let reachList := reach.sort (· ≤ ·)
  let m := reachList.length
  let subA : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun r c => (M (reachList.get r) (reachList.get c) : ℤ)
  faddeevCharpoly subA

/-- Fast, polynomial-bit-time computable exact solver for integer-weight entropy games:
1. Pure unsigned `ℕ` fixed-point greedy recovery (`evalActionScoreFP` + `greedyRecoverFP`),
2. `n`-step BFS reachability (`reachableFinsetComp`) + Faddeev-LeVerrier (`faddeevCharpoly`). -/
def solveIntGameFast {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) : ExactGameSolution G :=
  let b := canonicalBitWidth G
  let k := canonicalDyadicK G
  let P := fpPrec k b
  let Y : Fin n → ℕ := fun j => quantizeY k P (x j)
  let scoreFP : Fin r → ℕ := fun p => evalActionScoreFP G Y k b p
  let ga := greedyRecoverFP G scoreFP k b
  let M := G.roundMatrix ga.s ga.t
  { despotPolicy := ga.s
    tribunePolicy := ga.t
    valuePolyCoeffs := fun i => stateValuePolyFaddeev M i }

/-- End-to-end mathematical correctness of `solveIntGameFast`:
for ANY valid contraction-oracle vector `x`, `solveIntGameFast G x` outputs:
1. Simultaneously optimal positional strategies `(s*, t*)` against ALL history-dependent opponents;
2. Exact monic integer characteristic polynomials of degree `≤ n` whose maximum real root is
   the exact growth-rate value `stateRadius M i` for every initial state `i`. -/
theorem polyListToPoly_stateValuePolyFaddeev {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℕ) (i : Fin n) :
    polyListToPoly (stateValuePolyFaddeev M i) = polyListToPoly (reachableCharpolyCoeffs M i) := by
  let _ := Classical.decEq (Fin n)
  let verts := reachableListComp M i
  let U := reachableFinsetComp M i
  let A_fin : Matrix (Fin verts.length) (Fin verts.length) ℤ :=
    Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
  have h1 : polyListToPoly (stateValuePolyFaddeev M i) = A_fin.charpoly :=
    polyListToPoly_faddeevCharpoly A_fin
  have h2 : polyListToPoly (reachableCharpolyCoeffs M i) = (reachableSubmatrixInt M i).charpoly :=
    reachableCharpolyCoeffs_eq_charpoly M i
  have hU_eq : U = reachSet (fun a b => 0 < M a b) i := reachableFinsetComp_eq_reachSet M i
  have hmem : ∀ x : Fin n, x ∈ verts ↔ x ∈ U := fun x => Finset.mem_sort (· ≤ ·)
  have hnodup : verts.Nodup := Finset.sort_nodup U (· ≤ ·)
  let e1 : Fin verts.length ≃ {a // a ∈ U} :=
    { toFun := fun r => ⟨verts.get r, (hmem _).mp (List.get_mem verts r)⟩
      invFun := fun a =>
        ⟨verts.idxOf a.val, List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property)⟩
      left_inv := fun r => by ext; exact List.Nodup.idxOf_getElem hnodup r.val r.isLt
      right_inv := fun a => by
        ext; simp [List.get_eq_getElem, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property))] }
  let e2 : {a // a ∈ U} ≃ {a // a ∈ reachSet (fun u v => 0 < M u v) i} :=
    Equiv.subtypeEquivRight (fun a => by rw [hU_eq])
  let e : Fin verts.length ≃ {a // a ∈ reachSet (fun u v => 0 < M u v) i} := e1.trans e2
  have hre : Matrix.reindex e e A_fin = reachableSubmatrixInt M i := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, A_fin, Matrix.of_apply,
      reachableSubmatrixInt, e, Equiv.symm_trans_apply]
    have hval : ∀ x : {v // v ∈ reachSet (fun u v => 0 < M u v) i},
        verts.get (e1.symm (e2.symm x)) = x.val := fun x =>
      congrArg Subtype.val (e1.apply_symm_apply (e2.symm x))
    rw [hval a, hval b]
  rw [h1, h2, ← hre]
  exact (Matrix.charpoly_reindex e A_fin).symm

theorem solveIntGameFast_correct {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (hvalid : ValidContractionAnswer G x) :
    let sol := solveIntGameFast G x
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
      (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius M i)) := by
  set b := canonicalBitWidth G
  set Wnat := canonicalRowBound G
  set k := canonicalDyadicK G
  set P := fpPrec k b
  set δ : ℝ := (2 : ℝ)⁻¹ ^ k
  set B : ℝ := (b : ℝ) + 1
  have hW1 : 1 ≤ Wnat := Nat.one_le_pow b 2 (by norm_num)
  have hWR : (1 : ℝ) ≤ (Wnat : ℝ) := by exact_mod_cast hW1
  have hWb : (Wnat : ℝ) ≤ (2 : ℝ) ^ b := by
    dsimp only [Wnat, canonicalRowBound, b]; push_cast; exact le_refl _
  have hrow : ∀ p : Fin r, ∑ j : Fin n, G.weight p j ≤ Wnat :=
    fun p => rowSum_le_two_pow_explicitSize G p
  have hMR : ∀ p : Fin r, ∑ j : Fin n, (G.weight p j : ℝ) ≤ (Wnat : ℝ) :=
    fun p => by exact_mod_cast hrow p
  obtain ⟨hk2, hlogW, _, hsmall⟩ := explicit_poly_dyadic_sufficient n b (Wnat : ℝ) hWR hWb
  have hd_pos : 0 < δ := by positivity
  have hd_quarter : δ ≤ 1 / 4 := by
    calc δ = (2 : ℝ)⁻¹ ^ k := rfl
      _ ≤ (2 : ℝ)⁻¹ ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk2
      _ = 1 / 4 := by norm_num
  have hB0 : 0 ≤ B := (Real.log_nonneg hWR).trans hlogW
  have hm : ∀ p, ∃ j, 0 < G.weight p j := by
    intro p; by_contra! h
    have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp := G.weight_pos p; simp [hz] at hp
  let xR : Fin n → ℝ := fun j => (x j : ℝ)
  let Y : Fin n → ℕ := fun j => quantizeY k P (x j)
  let scoreFP : Fin r → ℕ := fun p => evalActionScoreFP G Y k b p
  let g := Classical.choice (greedy_exists G (G.actionScore xR δ))
  let ga := greedyRecoverFP G scoreFP k b
  have he : ∀ p : Fin r,
      |G.actionScore xR δ p - δ * ((scoreFP p : ℝ) / (2 : ℝ) ^ P)| ≤ δ ^ 2 / 4 := fun p =>
    evalActionScoreFP_error G x k b p (fun j => (hvalid.1 j).1) (hrow p)
  have hsep : ∀ s t s' t' i, G.logPayoff s t i ≠ G.logPayoff s' t' i →
      separationGap n (Wnat : ℝ) ≤ |G.logPayoff s t i - G.logPayoff s' t' i| := by
    intro s t s' t' i hne
    simpa [Fintype.card_fin] using game_logPayoff_separation G (Wnat : ℝ) hWR hMR s t s' t' i hne
  have hsaddle := gameSaddleRecovery g ga xR δ (spectralError n B (Wnat : ℝ) δ)
    (separationGap n (Wnat : ℝ)) he hvalid.2 G.logPayoff
    (fun s t hr i => by
      unfold Game.logPayoff
      simpa [Fintype.card_fin] using statewiseSpectralUpper (radiusLaws_inst (Fin n)) (G.roundMatrix s t) xR B (Wnat : ℝ) δ
        hB0 hWR hd_pos hd_quarter (fun j => (hvalid.1 j).2) (fun j => hm (t.val (s.val j))) hr i)
    (fun s t hr i => by
      unfold Game.logPayoff
      simpa [Fintype.card_fin] using statewiseSpectralLower (radiusLaws_inst (Fin n)) (G.roundMatrix s t) xR B (Wnat : ℝ) δ
        hB0 hWR hd_pos hd_quarter (fun j => (hvalid.1 j).1) (fun j => hm (t.val (s.val j)))
        (fun j => hMR (t.val (s.val j))) hr i)
    hsmall hsep
  have hhist := positional_saddle_optimal_against_history G ga.s ga.t hsaddle
  set M := G.roundMatrix ga.s ga.t
  have hpos_M : ∀ a : Fin n, ∃ j : Fin n, 0 < M a j := fun a => hm (ga.t.val (ga.s.val a))
  have hpay_eq : ∀ i : Fin n,
      historyPayoff G (DespotPolicy.toHistory ga.s) (TribunePolicy.toHistory ga.t) i = stateRadius M i := by
    intro i
    rw [historyPayoff_positional]
  dsimp only [solveIntGameFast]
  refine ⟨⟨fun τ i => by rw [← hpay_eq i]; exact hhist.1 τ i,
           fun σ i => by rw [← hpay_eq i]; exact hhist.2 σ i⟩, ?_⟩
  intro i
  have hspec := stateRadius_is_max_real_root_comp M i
  have hpoly_eq := polyListToPoly_stateValuePolyFaddeev M i
  dsimp only at hspec ⊢
  rw [hpoly_eq]
  exact hspec

end EntropyGames.TM2.BitPolyDyadic
