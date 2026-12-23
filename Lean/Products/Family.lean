import Products.Radius

/-! For arbitrary nonnegative rational matrices the infinity norm
    bound is equivalent to one common row-sum bound. Empty products
    and matrices with zero rows are allowed. -/
namespace Products
set_option autoImplicit false
open scoped Matrix.Norms.Operator
variable {S A : Type} [Fintype S] [DecidableEq S] (M : A → Mat S)

def Nonneg := ∀ a i j, 0 ≤ M a i j
def word (w : List A) := (w.map M).prod
def Uniform := ∃ C : ℝ, ∀ w : List A, ‖cx (word M w)‖ ≤ C

theorem word_nn (hn : Nonneg M) (w : List A) (i j : S) :
    0 ≤ word M w i j := by
  induction w generalizing i with
  | nil => simp [word,Matrix.one_apply];split <;> norm_num
  | cons a w ih =>
    change 0 ≤ (M a * word M w) i j
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hn a i k) (ih k)

theorem uniform_iff (hn : Nonneg M) :
    Uniform M ↔ ∃ C : ℝ, ∀ w i, rowSum (word M w) i ≤ C := by
  have he (w : List A) (i : S) :
      rowSum (word M w) i = ∑ j, ((word M w).map (Rat.castHom ℝ)) i j := by
    simp [rowSum]
  have hb (w : List A) (i j : S) : 0 ≤ ((word M w).map (Rat.castHom ℝ)) i j := by
    change (0:ℝ) ≤ (word M w i j : ℝ)
    exact_mod_cast word_nn M hn w i j
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun w i => ?_⟩
    rw [he]
    exact (EntropyGames.row_sum_le_linfty_norm_map_ofReal _ (hb w) i).trans (hC w)
  · rintro ⟨C,hC⟩
    refine ⟨max C 0,fun w => ?_⟩
    apply EntropyGames.linfty_norm_map_ofReal_le _ (hb w) _ (le_max_right _ _)
    intro i
    rw [← he]
    exact (hC w i).trans (le_max_left _ _)

def Restricted := (∀ a i j, M a i j = 0 ∨ M a i j = 1/2) ∧
  ∀ u : List A, 0 < u.length →
    PowerBounded (word M u) ∧ spectralRadius ℂ (cx (word M u)) = 1

theorem restricted_nn (h : Restricted M) : Nonneg M := by
  intro a i j
  rcases h.1 a i j with e | e
  · rw [e]
  · rw [e];norm_num

end Products
