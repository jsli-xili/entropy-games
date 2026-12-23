import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Initial analytic lemmas for the statewise spectral comparison.
The path lemmas do not assert the graph-theoretic simple-path bound.
The diagonal row identity is expressed for a single finite row. -/

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

theorem pathUpper (x : ℕ → ℝ) (c : ℝ) (k : ℕ)
    (h : ∀ j < k, x (j + 1) - x j ≤ c) :
    x k ≤ x 0 + (k : ℝ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprefix := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have hlast := h k (Nat.lt_succ_self k)
    rw [Nat.cast_succ]
    linarith

theorem pathLower (x : ℕ → ℝ) (c : ℝ) (k : ℕ)
    (h : ∀ j < k, x j - x (j + 1) ≤ c) :
    x 0 - (k : ℝ) * c ≤ x k := by
  have hh : ∀ j < k, -x (j + 1) - (-x j) ≤ c := by
    intro j hj
    have := h j hj
    linarith
  have hh' := pathUpper (fun j => -x j) c k hh
  linarith

theorem lowerRowMargin (x δ : ℝ) (hx : 0 ≤ x)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 4) :
    Real.exp (x - δ) - δ / 4 ≥ Real.exp (x - 2 * δ) := by
  have hbase : (1 / 2 : ℝ) ≤ Real.exp (x - 2 * δ) := by
    have h := Real.add_one_le_exp (x - 2 * δ)
    linarith
  have hstep : 1 + δ ≤ Real.exp δ := by
    simpa [add_comm] using Real.add_one_le_exp δ
  have hmul := mul_le_mul_of_nonneg_left hstep
    (le_of_lt (Real.exp_pos (x - 2 * δ)))
  have hmul' := mul_le_mul_of_nonneg_right hbase hd
  have heq : Real.exp (x - δ) =
      Real.exp (x - 2 * δ) * Real.exp δ := by
    rw [← Real.exp_add]
    congr 1; ring
  rw [heq]
  nlinarith

/-- Row-sum identity for the diagonal similarity, for a single row. -/
theorem diagonalRowIdentity {ι : Type*}
    (J : Finset ι) (m x : ι → ℝ) (xi δ : ℝ)
    (hd : δ ≠ 0)
    (hpos : 0 < ∑ j ∈ J, m j * Real.exp ((1 - δ) * x j / δ)) :
    (∑ j ∈ J, m j *
      Real.exp (((1 - δ) * x j - (1 - δ) * xi) / δ)) =
      Real.exp (xi + (δ * Real.log
        (∑ j ∈ J, m j * Real.exp ((1 - δ) * x j / δ)) - xi) / δ) := by
  let S : ℝ := ∑ j ∈ J, m j * Real.exp ((1 - δ) * x j / δ)
  have hS : 0 < S := hpos
  have heq : xi + (δ * Real.log S - xi) / δ =
      Real.log S - (1 - δ) * xi / δ := by
    field_simp [hd]; ring
  change (∑ j ∈ J, m j *
    Real.exp (((1 - δ) * x j - (1 - δ) * xi) / δ)) =
      Real.exp (xi + (δ * Real.log S - xi) / δ)
  rw [heq, Real.exp_sub, Real.exp_log hS]
  calc
    _ = ∑ j ∈ J, (m j * Real.exp ((1 - δ) * x j / δ)) /
        Real.exp ((1 - δ) * xi / δ) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show ((1 - δ) * x j - (1 - δ) * xi) / δ =
        (1 - δ) * x j / δ - (1 - δ) * xi / δ by ring]
      rw [Real.exp_sub]
      ring
    _ = S / Real.exp ((1 - δ) * xi / δ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, S]

end EntropyGames
