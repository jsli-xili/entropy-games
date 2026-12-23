import EntropyGames.ResidualBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

noncomputable def tiltedEntry {I : Type*} (M : I → I → ℕ)
    (x : I → ℝ) (δ : ℝ) (i j : I) : ℝ :=
  (M i j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x i) / δ)

noncomputable def matrixDiscounted {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (δ : ℝ) (i : I) : ℝ :=
  δ * Real.log (∑ j : I, (M i j : ℝ) * Real.exp ((1 - δ) * x j / δ))

theorem tilted_nonneg {I : Type*} (M : I → I → ℕ) (x : I → ℝ)
    (δ : ℝ) (i j : I) : 0 ≤ tiltedEntry M x δ i j := by
  unfold tiltedEntry
  positivity

theorem matrixRowIdentity {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (δ : ℝ) (i : I) (hd : δ ≠ 0)
    (hm : ∃ j, 0 < M i j) :
    (∑ j : I, tiltedEntry M x δ i j) =
      Real.exp (x i + (matrixDiscounted M x δ i - x i) / δ) := by
  classical
  obtain ⟨j, hj⟩ := hm
  have hj' : 0 < (M i j : ℝ) := by exact_mod_cast hj
  have hp : 0 < (M i j : ℝ) * Real.exp ((1 - δ) * x j / δ) :=
    mul_pos hj' (Real.exp_pos _)
  have hsum : (M i j : ℝ) * Real.exp ((1 - δ) * x j / δ) ≤
      ∑ a : I, (M i a : ℝ) * Real.exp ((1 - δ) * x a / δ) := by
    exact Finset.single_le_sum (f := fun a : I => (M i a : ℝ) * Real.exp ((1 - δ) * x a / δ))
      (fun a _ => by positivity) (Finset.mem_univ j)
  exact diagonalRowIdentity Finset.univ (fun j => (M i j : ℝ))
    x (x i) δ hd (lt_of_lt_of_le hp hsum)

theorem matrixUpperRows {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hm : ∀ i, ∃ j, 0 < M i j)
    (hr : ∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) :
    ∀ i, (∑ j : I, tiltedEntry M x δ i j) ≤ Real.exp (x i + δ) := by
  intro i
  rw [matrixRowIdentity M x δ i (ne_of_gt hd) (hm i)]
  apply Real.exp_le_exp.mpr
  have h : (matrixDiscounted M x δ i - x i) / δ ≤ δ := by
    apply (div_le_iff₀ hd).2
    have := hr i
    nlinarith
  linarith

theorem matrixLowerRows {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (δ : ℝ) (hd : 0 < δ)
    (hm : ∀ i, ∃ j, 0 < M i j)
    (hr : ∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) :
    ∀ i, Real.exp (x i - δ) ≤ ∑ j : I, tiltedEntry M x δ i j := by
  intro i
  rw [matrixRowIdentity M x δ i (ne_of_gt hd) (hm i)]
  apply Real.exp_le_exp.mpr
  have h : -δ ≤ (matrixDiscounted M x δ i - x i) / δ := by
    apply (le_div_iff₀ hd).2
    have := hr i
    nlinarith
  linarith

theorem upperEdgeBound {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (δ B : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hB : 0 ≤ B) (hx : ∀ i, x i ≤ B)
    (hrow : ∀ i, (∑ j : I, tiltedEntry M x δ i j) ≤ Real.exp (x i + δ))
    (i j : I) (hedge : 0 < M i j) :
    x j - x i ≤ 2 * δ * (B + 1) := by
  classical
  have hm : (1 : ℝ) ≤ (M i j : ℝ) := by exact_mod_cast (show 1 ≤ M i j by omega)
  have h1 : Real.exp (((1 - δ) * x j - (1 - δ) * x i) / δ) ≤ tiltedEntry M x δ i j := by
    unfold tiltedEntry
    have hh := mul_le_mul_of_nonneg_right hm (le_of_lt (Real.exp_pos (((1 - δ) * x j - (1 - δ) * x i) / δ)))
    simpa using hh
  have h2 : tiltedEntry M x δ i j ≤ ∑ a : I, tiltedEntry M x δ i a :=
    Finset.single_le_sum (fun a _ => tilted_nonneg M x δ i a) (Finset.mem_univ j)
  have h3 := Real.exp_le_exp.mp (h1.trans (h2.trans (hrow i)))
  have h4 := (div_le_iff₀ hd).mp h3
  have h5 : (1 - δ) * (x j - x i) ≤ δ * (B + δ) := by
    have hh := mul_le_mul_of_nonneg_left (hx i) (le_of_lt hd)
    nlinarith
  have hc : 0 < 1 - δ := by linarith
  have h6 : δ * (B + δ) ≤ (1 - δ) * (2 * δ * (B + 1)) := by
    have hδ : 0 ≤ δ := le_of_lt hd
    have hA : 0 ≤ B + 1 := by linarith
    have h7 : δ * (B + δ) ≤ δ * (B + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hδ
    have h8 : δ * (B + 1) ≤ (1 - δ) * (2 * δ * (B + 1)) := by
      have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - δ) by linarith)
        (mul_nonneg hδ hA)
      nlinarith
    exact h7.trans h8
  exact le_of_mul_le_mul_left (h5.trans h6) hc

end EntropyGames
