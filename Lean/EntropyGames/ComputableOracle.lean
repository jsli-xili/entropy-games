import EntropyGames.ExactValueAndComplexity
import EntropyGames.FinitePrecisionOracle
import EntropyGames.HistoryDeterminacy
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-! ## Computable rational `exp(-u)` for `u ≥ 0` -/

/-- Truncated Taylor series for `exp(-z)` of order `n`. -/
def expNegSmallRat (z : ℚ) (n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range n, (-z) ^ m / (m.factorial : ℚ)

/-- Computable rational approximation of `exp(-u)` for `u ≥ 0` to accuracy `2^(-prec)`
using argument reduction `u / K ∈ [0, 1/2]` with `K = 2 * (⌊u⌋ + 1)` and `n = prec + ⌈log₂ K⌉ + 2`. -/
def expNegRat (u : ℚ) (prec : ℕ) : ℚ :=
  let K : ℕ := 2 * (u.num.toNat / u.den + 1)
  let z : ℚ := u / (K : ℚ)
  let n : ℕ := prec + Nat.log 2 K + 2
  let y : ℚ := max 0 (min 1 (expNegSmallRat z n))
  y ^ K

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (K : ℕ) :
    |a ^ K - b ^ K| ≤ (K : ℝ) * |a - b| := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 : a ^ (K + 1) - b ^ (K + 1) = a * (a ^ K - b ^ K) + (a - b) * b ^ K := by
      rw [pow_succ', pow_succ']; ring
    rw [h1]
    have haK : |a| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
    have hbK : |b ^ K| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hb0 K)]
      exact pow_le_one₀ hb0 hb1
    calc |a * (a ^ K - b ^ K) + (a - b) * b ^ K|
        ≤ |a * (a ^ K - b ^ K)| + |(a - b) * b ^ K| := abs_add_le _ _
      _ = |a| * |a ^ K - b ^ K| + |a - b| * |b ^ K| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((K : ℝ) * |a - b|) + |a - b| * 1 := by
          gcongr
      _ = ((K + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma expNegSmallRat_error {z : ℚ} {n : ℕ}
    (hz0 : 0 ≤ (z : ℝ)) (hz1 : (z : ℝ) ≤ 1 / 2) (hn : 2 ≤ n) :
    |Real.exp (-(z : ℝ)) - (expNegSmallRat z n : ℝ)| ≤ (2 : ℝ)⁻¹ ^ n := by
  have hcast : (expNegSmallRat z n : ℝ) =
      ∑ m ∈ Finset.range n, (-(z : ℝ)) ^ m / (m.factorial : ℝ) := by
    unfold expNegSmallRat
    push_cast
    rfl
  rw [hcast]
  have hbound := Real.exp_bound (x := -(z : ℝ)) (by rw [abs_neg, abs_of_nonneg hz0]; linarith) (Nat.lt_of_lt_of_le (by norm_num) hn)
  have hfac_ge : (n + 1 : ℝ) ≤ (n.factorial : ℝ) * (n : ℝ) := by
    have h2 : 2 ≤ n.factorial := by
      have : 2 = Nat.factorial 2 := by decide
      rw [this]
      exact Nat.factorial_le hn
    have h2R : (2 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast h2
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hratio_le1 : ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) ≤ 1 := by
    have hden_pos : (0 : ℝ) < (n.factorial : ℝ) * (n : ℝ) := by
      have : 0 < n.factorial := Nat.factorial_pos n
      positivity
    rw [div_le_one hden_pos]
    simpa [Nat.succ_eq_add_one] using hfac_ge
  have habs_z : |-(z : ℝ)| ≤ (2 : ℝ)⁻¹ := by
    rw [abs_neg, abs_of_nonneg hz0]; norm_num; linarith
  calc |Real.exp (-(z : ℝ)) - ∑ m ∈ Finset.range n, (-(z : ℝ)) ^ m / (m.factorial : ℝ)|
      ≤ |-(z : ℝ)| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) := hbound
    _ ≤ (2 : ℝ)⁻¹ ^ n * 1 := by
        apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs_z n) hratio_le1
          (by positivity) (by positivity)
    _ = (2 : ℝ)⁻¹ ^ n := mul_one _

/-- Accuracy guarantee for `expNegRat`: for any rational `u ≥ 0` and any `prec : ℕ`,
`|(expNegRat u prec : ℝ) - Real.exp (-(u : ℝ))| ≤ 2^(-prec)`. -/
theorem expNegRat_error (u : ℚ) (prec : ℕ) (hu : 0 ≤ u) :
    |(expNegRat u prec : ℝ) - Real.exp (-(u : ℝ))| ≤ (2 : ℝ)⁻¹ ^ prec := by
  set K : ℕ := 2 * (u.num.toNat / u.den + 1)
  set z : ℚ := u / (K : ℚ)
  set n : ℕ := prec + Nat.log 2 K + 2
  set y : ℚ := max 0 (min 1 (expNegSmallRat z n))
  have hK_pos : 0 < K := Nat.mul_pos (by norm_num) (Nat.succ_pos _)
  have hK_posR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have hu_le_halfK : (u : ℝ) ≤ (K : ℝ) / 2 := by
    have hnum_nonneg : 0 ≤ u.num := Rat.num_nonneg.mpr hu
    have htoNat : (u.num.toNat : ℝ) = (u.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hdiv_lt : u.num.toNat < u.den * (u.num.toNat / u.den + 1) := by
      have hdm := Nat.div_add_mod u.num.toNat u.den
      have hmod := Nat.mod_lt u.num.toNat u.pos
      nlinarith
    have hdivR : (u.num.toNat : ℝ) < (u.den : ℝ) * ((u.num.toNat / u.den + 1 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_lt
    have hden_pos : (0 : ℝ) < (u.den : ℝ) := Nat.cast_pos.mpr u.pos
    rw [Rat.cast_def, ← htoNat]
    have hK_eq : (K : ℝ) / 2 = ((u.num.toNat / u.den + 1 : ℕ) : ℝ) := by
      dsimp only [K]; push_cast; ring
    rw [hK_eq, div_le_iff₀ hden_pos]
    linarith
  have hz0 : 0 ≤ (z : ℝ) := by
    dsimp only [z]; rw [Rat.cast_div, Rat.cast_natCast]; exact div_nonneg huR (le_of_lt hK_posR)
  have hz1 : (z : ℝ) ≤ 1 / 2 := by
    dsimp only [z]; rw [Rat.cast_div, Rat.cast_natCast]
    rw [div_le_iff₀ hK_posR]; linarith
  have hexp_small := expNegSmallRat_error (n := n) hz0 hz1 (by omega)
  have hy0 : 0 ≤ (y : ℝ) := by dsimp only [y]; exact_mod_cast le_max_left (0 : ℚ) _
  have hy1 : (y : ℝ) ≤ 1 := by
    dsimp only [y]
    have : (max 0 (min 1 (expNegSmallRat z n)) : ℚ) ≤ 1 :=
      max_le (by norm_num) (min_le_left _ _)
    exact_mod_cast this
  have hez0 : 0 ≤ Real.exp (-(z : ℝ)) := le_of_lt (Real.exp_pos _)
  have hez1 : Real.exp (-(z : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hy_err : |(y : ℝ) - Real.exp (-(z : ℝ))| ≤ (2 : ℝ)⁻¹ ^ n := by
    have hclip : |(y : ℝ) - Real.exp (-(z : ℝ))| ≤
        |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| := by
      dsimp only [y]
      rw [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one]
      rw [abs_le]
      have h1 := (abs_le.mp (le_rfl : |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| ≤ _)).1
      have h2 := (abs_le.mp (le_rfl : |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| ≤ _)).2
      constructor
      · have hmin : min 1 (expNegSmallRat z n : ℝ) ≥ Real.exp (-(z : ℝ)) -
            |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| := by
          apply le_min
          · linarith [abs_nonneg ((expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ)))]
          · linarith
        linarith [le_max_right (0 : ℝ) (min 1 (expNegSmallRat z n : ℝ))]
      · have hmin : min 1 (expNegSmallRat z n : ℝ) ≤ Real.exp (-(z : ℝ)) +
            |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| :=
          (min_le_right _ _).trans (by linarith)
        have hmax : max 0 (min 1 (expNegSmallRat z n : ℝ)) ≤ Real.exp (-(z : ℝ)) +
            |(expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ))| := by
          apply max_le
          · linarith [abs_nonneg ((expNegSmallRat z n : ℝ) - Real.exp (-(z : ℝ)))]
          · exact hmin
        linarith
    exact hclip.trans (by rw [abs_sub_comm]; exact hexp_small)
  have hpow_exp : (Real.exp (-(z : ℝ))) ^ K = Real.exp (-(u : ℝ)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp only [z]
    rw [Rat.cast_div, Rat.cast_natCast]
    field_simp [ne_of_gt hK_posR]
  have hK_lt : (K : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) K)
  change |(y ^ K : ℚ) - Real.exp (-(u : ℝ))| ≤ (2 : ℝ)⁻¹ ^ prec
  rw [Rat.cast_pow, ← hpow_exp]
  calc |(y : ℝ) ^ K - (Real.exp (-(z : ℝ))) ^ K|
      ≤ (K : ℝ) * |(y : ℝ) - Real.exp (-(z : ℝ))| := abs_pow_sub_pow_le hy0 hy1 hez0 hez1 K
    _ ≤ (2 : ℝ) ^ (Nat.log 2 K + 1) * (2 : ℝ)⁻¹ ^ n :=
        mul_le_mul hK_lt hy_err (abs_nonneg _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ prec := by
        dsimp only [n]
        rw [show prec + Nat.log 2 K + 2 = (Nat.log 2 K + 1) + (prec + 1) by omega,
          pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-! ## Computable rational `log(s)` for `s ≥ 1` -/

/-- Truncated odd-power series for `log(t)` on `t ∈ [1, 2]` via `v = (t - 1) / (t + 1) ∈ [0, 1/3]`. -/
def logSmallRat (t : ℚ) (N : ℕ) : ℚ :=
  let v : ℚ := (t - 1) / (t + 1)
  2 * ∑ r ∈ Finset.range N, v ^ (2 * r + 1) / (2 * r + 1 : ℚ)

/-- Computable rational approximation of `log(s)` for `s ≥ 1` to accuracy `2^(-prec)`
via halving `s = 2^m * t` with `t ∈ [1, 2]`. -/
def logRat (s : ℚ) (prec : ℕ) : ℚ :=
  let m : ℕ := Nat.log 2 (s.num.toNat / s.den)
  let t : ℚ := s / ((2 : ℚ) ^ m)
  let N : ℕ := prec + Nat.log 2 (m + 1) + 2
  (m : ℚ) * logSmallRat 2 N + logSmallRat t N

private lemma logSmallRat_error {t : ℚ} {N : ℕ}
    (ht1 : 1 ≤ (t : ℝ)) (ht2 : (t : ℝ) ≤ 2) :
    |Real.log (t : ℝ) - (logSmallRat t N : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (2 * N) := by
  let x : ℝ := ((t : ℝ) - 1) / ((t : ℝ) + 1)
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx3 : x ≤ 1 / 3 := by
    dsimp only [x]
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (t : ℝ) + 1)]
    linarith
  have hx_abs : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hlog_eq : Real.log (1 + x) - Real.log (1 - x) = Real.log (t : ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    dsimp only [x]
    field_simp [show (t : ℝ) + 1 ≠ 0 by linarith]
    ring
  have hhas := Real.hasSum_log_sub_log_of_abs_lt_one hx_abs
  rw [hlog_eq] at hhas
  have hcast : (logSmallRat t N : ℝ) =
      ∑ r ∈ Finset.range N, (2 : ℝ) * (1 / (2 * (r : ℝ) + 1)) * x ^ (2 * r + 1) := by
    unfold logSmallRat
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp only [x]
    ring
  rw [hcast]
  -- Express remainder `log t - partialSum` as the `tsum` over `r ≥ N`
  have hsumm : Summable (fun r : ℕ => (2 : ℝ) * (1 / (2 * (r : ℝ) + 1)) * x ^ (2 * r + 1)) :=
    hhas.summable
  have htail_eq : Real.log (t : ℝ) -
      ∑ r ∈ Finset.range N, (2 : ℝ) * (1 / (2 * (r : ℝ) + 1)) * x ^ (2 * r + 1) =
      ∑' k : ℕ, (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1) := by
    rw [← hhas.tsum_eq, ← Summable.sum_add_tsum_nat_add N hsumm]
    ring
  rw [htail_eq]
  have hterm_nonneg : ∀ k : ℕ,
      0 ≤ (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1) := fun k => by
    positivity
  have hterm_le : ∀ k : ℕ,
      (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1) ≤
      (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * ((9 : ℝ)⁻¹) ^ k := by
    intro k
    have hinv_le : (1 : ℝ) / (2 * ((k + N : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hx_pow : x ^ (2 * (k + N) + 1) ≤ (3 : ℝ)⁻¹ ^ (2 * (k + N) + 1) :=
      pow_le_pow_left₀ hx0 (by norm_num; linarith) _
    have hpow_split : (3 : ℝ)⁻¹ ^ (2 * (k + N) + 1) =
        (3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ (2 * N) * ((9 : ℝ)⁻¹) ^ k := by
      rw [show 2 * (k + N) + 1 = 1 + 2 * N + 2 * k by omega, pow_add, pow_add, pow_one]
      have h39 : ((3 : ℝ)⁻¹) ^ (2 * k) = ((9 : ℝ)⁻¹) ^ k := by
        rw [pow_mul]; norm_num
      rw [h39]
    calc (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1)
        ≤ 2 * 1 * (3 : ℝ)⁻¹ ^ (2 * (k + N) + 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hx_pow
            (by positivity) (by norm_num)
      _ = (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * ((9 : ℝ)⁻¹) ^ k := by
          rw [hpow_split]; ring
  have hgeom_summ : Summable (fun k : ℕ => (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * ((9 : ℝ)⁻¹) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail_summ : Summable (fun k : ℕ =>
      (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1)) :=
    (summable_nat_add_iff N).mpr hsumm
  have htsum_nonneg : 0 ≤ ∑' k : ℕ,
      (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1) :=
    tsum_nonneg hterm_nonneg
  rw [abs_of_nonneg htsum_nonneg]
  calc ∑' k : ℕ, (2 : ℝ) * (1 / (2 * ((k + N : ℕ) : ℝ) + 1)) * x ^ (2 * (k + N) + 1)
      ≤ ∑' k : ℕ, (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * ((9 : ℝ)⁻¹) ^ k :=
        htail_summ.tsum_le_tsum hterm_le hgeom_summ
    _ = (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * ∑' k : ℕ, ((9 : ℝ)⁻¹) ^ k := tsum_mul_left
    _ = (2 / 3) * (3 : ℝ)⁻¹ ^ (2 * N) * (1 - (9 : ℝ)⁻¹)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = (3 / 4) * (3 : ℝ)⁻¹ ^ (2 * N) := by ring
    _ ≤ 1 * (2 : ℝ)⁻¹ ^ (2 * N) := by
        apply mul_le_mul (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
    _ = (2 : ℝ)⁻¹ ^ (2 * N) := one_mul _

/-- Accuracy guarantee for `logRat`: for any rational `s ≥ 1` and any `prec : ℕ`,
`|(logRat s prec : ℝ) - Real.log (s : ℝ)| ≤ 2^(-prec)`. -/
theorem logRat_error (s : ℚ) (prec : ℕ) (hs : 1 ≤ s) :
    |(logRat s prec : ℝ) - Real.log (s : ℝ)| ≤ (2 : ℝ)⁻¹ ^ prec := by
  set m : ℕ := Nat.log 2 (s.num.toNat / s.den)
  set t : ℚ := s / ((2 : ℚ) ^ m)
  set N : ℕ := prec + Nat.log 2 (m + 1) + 2
  have hsR : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have hnum_nonneg : 0 ≤ s.num := Rat.num_nonneg.mpr (by linarith)
  have hfloor_pos : 1 ≤ s.num.toNat / s.den := by
    have hden_le_num : s.den ≤ s.num.toNat := by
      have hs1 : (1 : ℚ) ≤ s := hs
      have h1 : (s.den : ℤ) ≤ s.num := by
        have := (Rat.le_iff 1 s).mp hs1
        simpa using this
      omega
    exact (Nat.le_div_iff_mul_le s.pos).mpr (by simpa using hden_le_num)
  have ht1 : 1 ≤ (t : ℝ) := by
    dsimp only [t]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, one_le_div (by positivity)]
    have h2m_le : 2 ^ m ≤ s.num.toNat / s.den := Nat.pow_log_le_self 2 (by omega)
    have hmul : 2 ^ m * s.den ≤ s.num.toNat :=
      (Nat.le_div_iff_mul_le s.pos).mp h2m_le
    have hmulR : (2 : ℝ) ^ m * (s.den : ℝ) ≤ (s.num.toNat : ℝ) := by exact_mod_cast hmul
    have htoNat : (s.num.toNat : ℝ) = (s.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    rw [Rat.cast_def, ← htoNat, le_div_iff₀ (Nat.cast_pos.mpr s.pos)]
    exact hmulR
  have ht2 : (t : ℝ) ≤ 2 := by
    dsimp only [t]
    rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, div_le_iff₀ (by positivity)]
    have hlt : s.num.toNat / s.den < 2 ^ (m + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (s.num.toNat / s.den)
    have hnum_lt : s.num.toNat < 2 ^ (m + 1) * s.den := by
      have := Nat.div_add_mod s.num.toNat s.den
      have hmod := Nat.mod_lt s.num.toNat s.pos
      have : s.num.toNat / s.den + 1 ≤ 2 ^ (m + 1) := hlt
      nlinarith
    have hnumR : (s.num.toNat : ℝ) < (2 : ℝ) ^ (m + 1) * (s.den : ℝ) := by exact_mod_cast hnum_lt
    have htoNat : (s.num.toNat : ℝ) = (s.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    rw [Rat.cast_def, ← htoNat, div_le_iff₀ (Nat.cast_pos.mpr s.pos)]
    rw [pow_succ'] at hnumR
    linarith
  have hlog_split : Real.log (s : ℝ) = (m : ℝ) * Real.log 2 + Real.log (t : ℝ) := by
    have hs_eq : (s : ℝ) = (2 : ℝ) ^ m * (t : ℝ) := by
      dsimp only [t]; rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      field_simp [show (2 : ℝ) ^ m ≠ 0 by positivity]
    rw [hs_eq, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  have herr2 : |Real.log 2 - (logSmallRat 2 N : ℝ)| ≤ (2 : ℝ)⁻¹ ^ (2 * N) := by
    simpa using logSmallRat_error (t := 2) (N := N) (by norm_num) (by norm_num)
  have herrt := logSmallRat_error (N := N) ht1 ht2
  change |((m : ℚ) * logSmallRat 2 N + logSmallRat t N : ℚ) - Real.log (s : ℝ)| ≤ (2 : ℝ)⁻¹ ^ prec
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, hlog_split]
  have hdiff : ((m : ℝ) * (logSmallRat 2 N : ℝ) + (logSmallRat t N : ℝ)) -
      ((m : ℝ) * Real.log 2 + Real.log (t : ℝ)) =
      (m : ℝ) * ((logSmallRat 2 N : ℝ) - Real.log 2) + ((logSmallRat t N : ℝ) - Real.log (t : ℝ)) := by
    ring
  rw [hdiff]
  have hm_lt : ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) := by
    exact_mod_cast le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (m + 1))
  calc |(m : ℝ) * ((logSmallRat 2 N : ℝ) - Real.log 2) + ((logSmallRat t N : ℝ) - Real.log (t : ℝ))|
      ≤ |(m : ℝ) * ((logSmallRat 2 N : ℝ) - Real.log 2)| + |(logSmallRat t N : ℝ) - Real.log (t : ℝ)| :=
        abs_add_le _ _
    _ = (m : ℝ) * |Real.log 2 - (logSmallRat 2 N : ℝ)| + |Real.log (t : ℝ) - (logSmallRat t N : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m), abs_sub_comm (logSmallRat 2 N : ℝ),
          abs_sub_comm (logSmallRat t N : ℝ)]
    _ ≤ (m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * N) + (2 : ℝ)⁻¹ ^ (2 * N) := by
        gcongr
    _ = ((m + 1 : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * N) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) * (2 : ℝ)⁻¹ ^ (2 * N) :=
        mul_le_mul_of_nonneg_right hm_lt (by positivity)
    _ ≤ (2 : ℝ)⁻¹ ^ prec := by
        have hle : (Nat.log 2 (m + 1) + 1) + prec ≤ 2 * N := by dsimp only [N]; omega
        calc (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) * (2 : ℝ)⁻¹ ^ (2 * N)
            ≤ (2 : ℝ) ^ (Nat.log 2 (m + 1) + 1) * (2 : ℝ)⁻¹ ^ ((Nat.log 2 (m + 1) + 1) + prec) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) hle) (by positivity)
          _ = (2 : ℝ)⁻¹ ^ prec := by
              rw [pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]

/-! ## Computable finite-precision action-score evaluator and greedy strategy recovery -/

/-- Computable maximum of `y : D → ℚ` over `{j | 0 < m j}` for `m : D → ℕ` with positive sum. -/
def maxPosWeightArg {D : Type*} [Fintype D] [DecidableEq D]
    (m : D → ℕ) (y : D → ℚ) (hm : 0 < ∑ j : D, m j) : ℚ :=
  let supp := Finset.univ.filter (fun j : D => 0 < m j)
  have hne : supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ j : D, m j = 0 := by
      intro j
      by_contra hnz
      have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hnz⟩
      rw [h] at this
      exact Finset.notMem_empty j this
    simp [hz] at hm
  (supp.image y).max' (hne.image y)

/-- Fully computable finite-precision rational action-score evaluator (Section 4.1 of the paper).
Takes rational `x : D → ℚ`, dyadic exponent `k : ℕ` (`δ = 2^(-k)`), and integer row-sum bound
`Wnat : ℕ` (`1 ≤ Wnat`, `∀ p, ∑ j, G.weight p j ≤ Wnat`), and returns a rational `ca p : ℚ`
satisfying `|G.actionScore x δ p - ca p| ≤ δ^2 / 4`. -/
def evalActionScoreRat {D T P : Type*} [Fintype D] [DecidableEq D]
    (G : Game D T P) (x : D → ℚ) (k Wnat : ℕ) (p : P) : ℚ :=
  let δ : ℚ := (2 : ℚ)⁻¹ ^ k
  let y : D → ℚ := fun j => (1 - δ) * x j / δ
  let a : ℚ := maxPosWeightArg (G.weight p) y (G.weight_pos p)
  let logW : ℕ := Nat.log 2 Wnat + 1
  let Hnat : ℕ := k + logW + 6
  let H : ℚ := (Hnat : ℚ)
  let expPrec : ℕ := k + logW + 5
  let kept := Finset.univ.filter (fun j : D => -H ≤ y j - a)
  let sApprox : ℚ := ∑ j ∈ kept, (G.weight p j : ℚ) * expNegRat (a - y j) expPrec
  let sClip : ℚ := max 1 (min (Wnat : ℚ) sApprox)
  let logApprox : ℚ := logRat sClip (k + 3)
  δ * (a + logApprox)

/-- Exact error bound for the fully computable evaluator `evalActionScoreRat`:
for `k ≥ 2`, `1 ≤ Wnat`, and `∀ j, ∑ G.weight p j ≤ Wnat`,
`|G.actionScore (fun i => (x i : ℝ)) (2^(-k)) p - (evalActionScoreRat G x k Wnat p : ℝ)| ≤ (2^(-k))^2 / 4`. -/
theorem evalActionScoreRat_error {D T P : Type*} [Fintype D] [DecidableEq D]
    (G : Game D T P) (x : D → ℚ) (k Wnat : ℕ) (p : P)
    (hW1 : 1 ≤ Wnat)
    (hM : ∑ j : D, G.weight p j ≤ Wnat) :
    |G.actionScore (fun i => (x i : ℝ)) ((2 : ℝ)⁻¹ ^ k) p -
      (evalActionScoreRat G x k Wnat p : ℝ)| ≤ ((2 : ℝ)⁻¹ ^ k) ^ 2 / 4 := by
  let δQ : ℚ := (2 : ℚ)⁻¹ ^ k
  let δR : ℝ := (2 : ℝ)⁻¹ ^ k
  let yQ : D → ℚ := fun j => (1 - δQ) * x j / δQ
  let yR : D → ℝ := fun j => (1 - δR) * (x j : ℝ) / δR
  have hy_cast : ∀ j, (yQ j : ℝ) = yR j := fun j => by
    dsimp only [yQ, yR, δQ, δR]; push_cast; rfl
  let aQ : ℚ := maxPosWeightArg (G.weight p) yQ (G.weight_pos p)
  let aR : ℝ := (aQ : ℝ)
  let logW : ℕ := Nat.log 2 Wnat + 1
  let Hnat : ℕ := k + logW + 6
  let H : ℚ := (Hnat : ℚ)
  let expPrec : ℕ := k + logW + 5
  have hWR : (1 : ℝ) ≤ (Wnat : ℝ) := by exact_mod_cast hW1
  have hW_lt : (Wnat : ℝ) < (2 : ℝ) ^ logW := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) Wnat
  have hMR : (∑ j : D, (G.weight p j : ℝ)) ≤ (Wnat : ℝ) := by exact_mod_cast hM
  -- Properties of `aQ = maxPosWeightArg`
  let supp := Finset.univ.filter (fun j : D => 0 < G.weight p j)
  have hne : supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ j : D, G.weight p j = 0 := by
      intro j; by_contra hnz
      have : j ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hnz⟩
      rw [h] at this; exact Finset.notMem_empty j this
    have hp := G.weight_pos p; simp [hz] at hp
  have ha_max : ∀ j, 0 < G.weight p j → yR j ≤ aR := by
    intro j hj
    have hmem : yQ j ∈ supp.image yQ :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩
    have hleQ : yQ j ≤ aQ := Finset.le_max' (supp.image yQ) (yQ j) hmem
    rw [← hy_cast j]; dsimp only [aR]; exact_mod_cast hleQ
  have ha_att : ∃ j, 0 < G.weight p j ∧ yR j = aR := by
    have hmem : aQ ∈ supp.image yQ := Finset.max'_mem (supp.image yQ) (hne.image yQ)
    obtain ⟨j, hj_supp, hj_eq⟩ := Finset.mem_image.mp hmem
    exact ⟨j, (Finset.mem_filter.mp hj_supp).2, by rw [← hy_cast j, hj_eq]⟩
  -- Cutoff bound: `W * exp(-H) ≤ 2^{-(k+5)}`
  have hcut : (Wnat : ℝ) * Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ (k + 5) := by
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hexp_le : Real.exp (-(H : ℝ)) ≤ (2 : ℝ)⁻¹ ^ Hnat := by
      have h1 : (2 : ℝ) ^ Hnat ≤ Real.exp (Hnat : ℝ) := by
        calc (2 : ℝ) ^ Hnat ≤ (Real.exp 1) ^ Hnat := pow_le_pow_left₀ (by norm_num) h2_le_e Hnat
          _ = Real.exp (Hnat : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have h2 : (Real.exp (Hnat : ℝ))⁻¹ ≤ ((2 : ℝ) ^ Hnat)⁻¹ := inv_anti₀ (by positivity) h1
      rw [← Real.exp_neg, ← inv_pow] at h2
      simpa [H] using h2
    calc (Wnat : ℝ) * Real.exp (-(H : ℝ))
        ≤ (2 : ℝ) ^ logW * (2 : ℝ)⁻¹ ^ Hnat :=
          mul_le_mul (le_of_lt hW_lt) hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ (k + 6) := by
          have hH : Hnat = logW + (k + 6) := by dsimp only [Hnat]; omega
          rw [hH, pow_add (2 : ℝ)⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, one_mul]
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 5) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  -- Per-term `expNegRat` bound on retained terms (for `m j = 0` it cancels; handle `a - y j ≥ 0`!)
  -- Wait: if `m j = 0`, `a - y j` could be `< 0`! We only need `expNegRat` for `y j ≤ a`,
  -- OR observe that for `j` with `0 < m j`, `y j ≤ a` holds, and for `m j = 0`, `m j * eApprox j = 0`!
  -- To apply `finite_precision_logSumExp_error`, define `eApproxR j := if 0 < G.weight p j then (expNegRat (aQ - yQ j) expPrec : ℝ) else Real.exp (yR j - aR)`!
  let eApproxR : D → ℝ := fun j =>
    if 0 < G.weight p j then (expNegRat (aQ - yQ j) expPrec : ℝ) else Real.exp (yR j - aR)
  have hexp : ∀ j, -(H : ℝ) ≤ yR j - aR →
      |eApproxR j - Real.exp (yR j - aR)| ≤ (2 : ℝ)⁻¹ ^ (k + 1 + 4) / (Wnat : ℝ) := by
    intro j _
    by_cases hpos : 0 < G.weight p j
    · dsimp only [eApproxR]
      simp only [hpos, ↓reduceIte]
      have hu : 0 ≤ aQ - yQ j := by
        have := ha_max j hpos
        rw [← hy_cast j] at this
        have : (yQ j : ℝ) ≤ (aQ : ℝ) := this
        have hleQ : yQ j ≤ aQ := by exact_mod_cast this
        linarith
      have herr := expNegRat_error (aQ - yQ j) expPrec hu
      have harg : -((aQ - yQ j : ℚ) : ℝ) = yR j - aR := by
        rw [Rat.cast_sub, hy_cast j]; ring
      rw [harg] at herr
      refine herr.trans ?_
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < (Wnat : ℝ))]
      calc (2 : ℝ)⁻¹ ^ expPrec * (Wnat : ℝ)
          ≤ (2 : ℝ)⁻¹ ^ expPrec * (2 : ℝ) ^ logW :=
            mul_le_mul_of_nonneg_left (le_of_lt hW_lt) (by positivity)
        _ = (2 : ℝ)⁻¹ ^ (k + 1 + 4) := by
            dsimp only [expPrec]
            rw [show k + logW + 5 = (k + 1 + 4) + logW by omega,
              pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, mul_one]
    · dsimp only [eApproxR]
      simp only [hpos, ↓reduceIte, sub_self, abs_zero]
      positivity
  -- Show the clipped sum matches `sClip` in `evalActionScoreRat`
  let keptQ := Finset.univ.filter (fun j : D => -H ≤ yQ j - aQ)
  let keptR := Finset.univ.filter (fun j : D => -(H : ℝ) ≤ yR j - aR)
  have hkept_eq : keptQ = keptR := by
    ext j
    simp only [keptQ, keptR, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hy_cast j]
    dsimp only [aR]
    constructor <;> intro h
    · exact_mod_cast h
    · exact_mod_cast h
  let sApproxQ : ℚ := ∑ j ∈ keptQ, (G.weight p j : ℚ) * expNegRat (aQ - yQ j) expPrec
  let sApproxR : ℝ := ∑ j ∈ keptR, (G.weight p j : ℝ) * eApproxR j
  have hsApprox_eq : (sApproxQ : ℝ) = sApproxR := by
    dsimp only [sApproxQ, sApproxR]
    rw [hkept_eq, Rat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Rat.cast_mul, Rat.cast_natCast]
    by_cases hpos : 0 < G.weight p j
    · simp [eApproxR, hpos]
    · have hz : G.weight p j = 0 := by omega
      simp [hz]
  let sClipQ : ℚ := max 1 (min (Wnat : ℚ) sApproxQ)
  let sClipR : ℝ := max 1 (min (Wnat : ℝ) sApproxR)
  have hsClip_eq : (sClipQ : ℝ) = sClipR := by
    dsimp only [sClipQ, sClipR]
    rw [Rat.cast_max, Rat.cast_min, Rat.cast_one, Rat.cast_natCast, hsApprox_eq]
  have hsClipQ_ge1 : (1 : ℚ) ≤ sClipQ := le_max_left _ _
  have hlog_err : |(logRat sClipQ (k + 3) : ℝ) - Real.log sClipR| ≤ (2 : ℝ)⁻¹ ^ (k + 1 + 2) := by
    rw [← hsClip_eq]
    simpa [show k + 1 + 2 = k + 3 by omega] using logRat_error sClipQ (k + 3) hsClipQ_ge1
  have hmain := finite_precision_logSumExp_error (G.weight p) yR (Wnat : ℝ) (H : ℝ) aR (k + 1)
    eApproxR (logRat sClipQ (k + 3) : ℝ) hWR (G.weight_pos p) hMR ha_max ha_att hcut hexp hlog_err
  have hcast_eval : (evalActionScoreRat G x k Wnat p : ℝ) =
      δR * (aR + (logRat sClipQ (k + 3) : ℝ)) := by
    unfold evalActionScoreRat
    simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat]
    rfl
  rw [hcast_eval]
  unfold Game.actionScore
  change |δR * Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp (yR j)) -
      δR * (aR + (logRat sClipQ (k + 3) : ℝ))| ≤ δR ^ 2 / 4
  rw [← mul_sub, abs_mul, abs_of_pos (show 0 < δR by positivity), abs_sub_comm]
  calc δR * |(aR + (logRat sClipQ (k + 3) : ℝ)) -
          Real.log (∑ j : D, (G.weight p j : ℝ) * Real.exp (yR j))|
      ≤ δR * (2 : ℝ)⁻¹ ^ (k + 1 + 1) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = δR ^ 2 / 4 := by
        dsimp only [δR]
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]
        ring

/-! ## Fully computable greedy strategy recovery on `Fin` state spaces -/

/-- Computable argmax of `f : α → ℚ` over a nonempty `Finset α` via a `LinearOrder α`
(breaks ties deterministically by taking the smallest index achieving the maximum). -/
def argmaxFinset {α : Type*} [LinearOrder α] (s : Finset α) (hs : s.Nonempty) (f : α → ℚ) :
    {a : α // a ∈ s ∧ ∀ b ∈ s, f b ≤ f a} :=
  let m : ℚ := (s.image f).max' (hs.image f)
  let best := s.filter (fun a => f a = m)
  have hbest_ne : best.Nonempty := by
    have hm : m ∈ s.image f := Finset.max'_mem (s.image f) (hs.image f)
    obtain ⟨a, ha_s, ha_eq⟩ := Finset.mem_image.mp hm
    exact ⟨a, Finset.mem_filter.mpr ⟨ha_s, ha_eq⟩⟩
  let a0 := best.min' hbest_ne
  have ha0_mem : a0 ∈ best := Finset.min'_mem best hbest_ne
  ⟨a0, (Finset.mem_filter.mp ha0_mem).1, fun b hb => by
    rw [(Finset.mem_filter.mp ha0_mem).2]
    exact Finset.le_max' (s.image f) (f b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)⟩

/-- Computable argmin of `f : α → ℚ` over a nonempty `Finset α` via a `LinearOrder α`. -/
def argminFinset {α : Type*} [LinearOrder α] (s : Finset α) (hs : s.Nonempty) (f : α → ℚ) :
    {a : α // a ∈ s ∧ ∀ b ∈ s, f a ≤ f b} :=
  let m : ℚ := (s.image f).min' (hs.image f)
  let best := s.filter (fun a => f a = m)
  have hbest_ne : best.Nonempty := by
    have hm : m ∈ s.image f := Finset.min'_mem (s.image f) (hs.image f)
    obtain ⟨a, ha_s, ha_eq⟩ := Finset.mem_image.mp hm
    exact ⟨a, Finset.mem_filter.mpr ⟨ha_s, ha_eq⟩⟩
  let a0 := best.min' hbest_ne
  have ha0_mem : a0 ∈ best := Finset.min'_mem best hbest_ne
  ⟨a0, (Finset.mem_filter.mp ha0_mem).1, fun b hb => by
    rw [(Finset.mem_filter.mp ha0_mem).2]
    exact Finset.min'_le (s.image f) (f b) (Finset.mem_image.mpr ⟨b, hb, rfl⟩)⟩

/-- Fully computable greedy strategy recovery from rational action scores `ca : P → ℚ`
(zero `Classical.choice`!). -/
def greedyRecoverComputable {D T P : Type*} [Fintype D] [LinearOrder T] [LinearOrder P]
    (G : Game D T P) (ca : P → ℚ) : GreedyPair G (fun p => (ca p : ℝ)) :=
  let tFun : T → P := fun a => (argmaxFinset (G.nextP a) (G.nextP_nonempty a) ca).val
  let sFun : D → T := fun i => (argminFinset (G.nextT i) (G.nextT_nonempty i) (fun a => ca (tFun a))).val
  { s := ⟨sFun, fun i => (argminFinset (G.nextT i) (G.nextT_nonempty i) (fun a => ca (tFun a))).property.1⟩
    t := ⟨tFun, fun a => (argmaxFinset (G.nextP a) (G.nextP_nonempty a) ca).property.1⟩
    max_t := fun a p hp => by
      exact_mod_cast (argmaxFinset (G.nextP a) (G.nextP_nonempty a) ca).property.2 p hp
    min_s := fun i a ha => by
      exact_mod_cast (argminFinset (G.nextT i) (G.nextT_nonempty i) (fun b => ca (tFun b))).property.2 a ha }

/-- End-to-end computable recovery theorem:
given a finite entropy game `G`, a bit-width `b` with `∀ p, ∑ j, G.weight p j ≤ Wnat ≤ 2^b`,
and a rational approximate fixed point `x : D → ℚ` in `[0, b+1]^D` with residual `≤ δ^2 / 2`
at `δ = 2^(-polyDyadicK n b)`, the FULLY COMPUTABLE function
`greedyRecoverComputable G (evalActionScoreRat G x (polyDyadicK n b) Wnat)`
outputs positional strategies `(s*, t*)` that are **simultaneously optimal at every initial state
against ALL history-dependent opponents**! -/
theorem computable_recovery_optimal_against_history
    {D T P : Type*} [Fintype D] [Fintype P] [DecidableEq D] [LinearOrder T] [LinearOrder P]
    (G : Game D T P) (x : D → ℚ) (Wnat b : ℕ)
    (hW1 : 1 ≤ Wnat) (hWb : (Wnat : ℝ) ≤ (2 : ℝ) ^ b)
    (hM : ∀ p, ∑ j : D, G.weight p j ≤ Wnat)
    (hx : ∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b : ℝ) + 1)
    (hf : ∀ i, |G.discounted (fun j => (x j : ℝ)) ((2 : ℝ)⁻¹ ^ polyDyadicK (Fintype.card D) b) i -
      (x i : ℝ)| ≤ ((2 : ℝ)⁻¹ ^ polyDyadicK (Fintype.card D) b) ^ 2 / 2) :
    let k := polyDyadicK (Fintype.card D) b
    let ga := greedyRecoverComputable G (evalActionScoreRat G x k Wnat)
    (∀ (τ : TribuneHistoryStrategy G) (i : D),
      historyPayoff G (DespotPolicy.toHistory ga.s) τ i ≤
      historyPayoff G (DespotPolicy.toHistory ga.s) (TribunePolicy.toHistory ga.t) i) ∧
    (∀ (σ : DespotHistoryStrategy G) (i : D),
      historyPayoff G (DespotPolicy.toHistory ga.s) (TribunePolicy.toHistory ga.t) i ≤
      historyPayoff G σ (TribunePolicy.toHistory ga.t) i) := by
  let n := Fintype.card D
  let k := polyDyadicK n b
  let δ : ℝ := (2 : ℝ)⁻¹ ^ k
  let B : ℝ := (b : ℝ) + 1
  have hWR : (1 : ℝ) ≤ (Wnat : ℝ) := by exact_mod_cast hW1
  have hMR : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ (Wnat : ℝ) := fun p => by exact_mod_cast hM p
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
  let xR : D → ℝ := fun j => (x j : ℝ)
  let g := Classical.choice (greedy_exists G (G.actionScore xR δ))
  let ga := greedyRecoverComputable G (evalActionScoreRat G x k Wnat)
  have hsaddle := gameSaddleRecovery g ga xR δ (spectralError n B (Wnat : ℝ) δ)
    (separationGap n (Wnat : ℝ))
    (fun p => evalActionScoreRat_error G x k Wnat p hW1 (hM p))
    hf G.logPayoff
    (fun s t hr i => statewiseSpectralUpper (radiusLaws_inst D) (G.roundMatrix s t) xR B (Wnat : ℝ) δ
      hB0 hWR hd_pos hd_quarter (fun j => (hx j).2) (fun j => hm (t.val (s.val j))) hr i)
    (fun s t hr i => statewiseSpectralLower (radiusLaws_inst D) (G.roundMatrix s t) xR B (Wnat : ℝ) δ
      hB0 hWR hd_pos hd_quarter (fun j => (hx j).1) (fun j => hm (t.val (s.val j)))
      (fun j => hMR (t.val (s.val j))) hr i)
    hsmall (game_logPayoff_separation G (Wnat : ℝ) hWR hMR)
  exact positional_saddle_optimal_against_history G ga.s ga.t hsaddle

end EntropyGames
