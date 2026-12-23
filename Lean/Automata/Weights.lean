import Automata.Grid

/-! A finite linear representation with two output columns. The two
    coefficients for a word share every initial and transition factor. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

def Coeff (x : ℚ) := 0 ≤ x ∧ Grid x

theorem Coeff.zero : Coeff 0 := ⟨le_rfl,Grid.zero⟩
theorem Coeff.one : Coeff 1 := ⟨zero_le_one,Grid.one⟩
theorem Coeff.add {x y : ℚ} (hx : Coeff x) (hy : Coeff y) : Coeff (x+y) :=
  ⟨add_nonneg hx.1 hy.1,hx.2.add hy.2⟩
theorem Coeff.mul {x y : ℚ} (hx : Coeff x) (hy : Coeff y) : Coeff (x*y) :=
  ⟨mul_nonneg hx.1 hy.1,hx.2.mul hy.2⟩
theorem Coeff.sum (f : Q → ℚ) (h : ∀ i, Coeff (f i)) : Coeff (∑ i, f i) :=
  ⟨Finset.sum_nonneg (fun i _ => (h i).1),Grid.sum f (fun i => (h i).2)⟩
theorem Coeff.scale {x : ℚ} (hx : Coeff x) (k : ℕ) : Coeff (x/2^k) :=
  ⟨div_nonneg hx.1 (by positivity),hx.2.div_pow k⟩
theorem Coeff.complement {x : ℚ} (hx : Coeff x) (h : x ≤ 1) : Coeff (1-x) :=
  ⟨sub_nonneg.mpr h,Grid.one.sub hx.2⟩

structure Weights (Q A : Type) where
  initial : Q → ℚ
  step : A → Q → Q → ℚ
  out : Bool → Q → ℚ
  iniOK : ∀ i, Coeff (initial i)
  stepOK : ∀ a i j, Coeff (step a i j)
  outOK : ∀ b i, Coeff (out b i)

variable (W : Weights Q A)

def col (b : Bool) : List A → Q → ℚ
  | [], i => W.out b i
  | a::w, i => ∑ j, W.step a i j * col b w j

def value (b : Bool) (w : List A) := ∑ i, W.initial i * col W b w i

theorem col_ok (b : Bool) (w : List A) (i : Q) : Coeff (col W b w i) := by
  induction w generalizing i with
  | nil => exact W.outOK b i
  | cons a w ih =>
    rw [col]
    exact Coeff.sum _ fun j => (W.stepOK a i j).mul (ih j)

theorem value_ok (b : Bool) (w : List A) : Coeff (value W b w) :=
  Coeff.sum _ fun i => (W.iniOK i).mul (col_ok W b w i)

structure Small : Prop where
  initial : (∑ i, W.initial i) ≤ 1
  step : ∀ a i, (∑ j, W.step a i j) ≤ 1
  out : ∀ i, W.out true i + W.out false i ≤ 1

theorem col_le (h : Small W) (w : List A) (i : Q) :
    col W true w i + col W false w i ≤ 1 := by
  induction w generalizing i with
  | nil => exact h.out i
  | cons a w ih =>
    rw [col,col,← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum ?_) (h.step a i)
    intro j _
    rw [← mul_add]
    exact mul_le_of_le_one_right (W.stepOK a i j).1 (ih j)

theorem value_le (h : Small W) (w : List A) :
    value W true w + value W false w ≤ 1 := by
  unfold value
  rw [← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum ?_) h.initial
  intro j _
  rw [← mul_add]
  exact mul_le_of_le_one_right (W.iniOK j).1 (col_le W h w j)

def shrink (k : ℕ) : Weights Q A where
  initial i := W.initial i / 2^k
  step a i j := W.step a i j / 2^k
  out b i := W.out b i / 2^k
  iniOK i := (W.iniOK i).scale k
  stepOK a i j := (W.stepOK a i j).scale k
  outOK b i := (W.outOK b i).scale k

theorem shrink_col (k : ℕ) (b : Bool) (w : List A) (i : Q) :
    col (shrink W k) b w i = col W b w i / (2^k)^(w.length+1) := by
  induction w generalizing i with
  | nil => simp [col,shrink]
  | cons a w ih =>
    rw [col,col,List.length_cons,pow_succ' _ (w.length+1)]
    simp only [ih]
    simp only [shrink,div_mul_div_comm]
    simp only [div_eq_mul_inv,Finset.sum_mul]

theorem shrink_value (k : ℕ) (b : Bool) (w : List A) :
    value (shrink W k) b w = value W b w / (2^k)^(w.length+2) := by
  unfold value
  rw [pow_succ' _ (w.length+1)]
  simp only [shrink_col]
  simp only [shrink,div_mul_div_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul]

end TrialMachine
