import Automata.Phase

/-! Arbitrarily many local events can label one transition of a finite
    control. The matrix for a label is computed by finite products. -/
namespace TrialMachine
open AppendixTrials
open Sum
set_option autoImplicit false
variable {K : Type} [Fintype K] [DecidableEq K]

def emit : List (Event K) → Phase K → Phase K → ℚ
  | [], i, j => spot i j
  | a::w, i, j => ∑ k, move a i k * emit w k j

theorem emit_ok (w : List (Event K)) (i j : Phase K) : Coeff (emit w i j) := by
  induction w generalizing i with
  | nil => exact spot_ok _ _
  | cons a w ih => exact Coeff.sum _ fun k => (move_ok a i k).mul (ih k)

def readEvents : List (Event K) → Port → Phase K → ℚ
  | [], o, i => finish o i
  | a::w, o, i => ∑ j, move a i j * readEvents w o j

theorem read_append (v w : List (Event K)) (o : Port) (i : Phase K) :
    readEvents (v++w) o i = ∑ j, emit v i j * readEvents w o j := by
  induction v generalizing i with
  | nil => exact (spot_sum _ _).symm
  | cons a v ih =>
    rw [List.cons_append,readEvents]
    simp only [ih,emit,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]

theorem read_score (v : List (Event K)) (o : Port) (i : Phase K) :
    (readEvents v o i : ℝ) = score (interp v) o i := by
  induction v generalizing i with
  | nil =>
    change (finish o i : ℝ) = score initialTape o i
    simp [score,finish,amount_start];split <;> norm_num
  | cons a w ih => exact move_score a i _ _ o ih

def seeds (v : List (Event K)) (j : Phase K) :=
  emit v (inl false) j + emit v (inl true) j + emit v (inr fun _ => false) j

theorem seeds_ok (v : List (Event K)) (j : Phase K) : Coeff (seeds v j) :=
  ((emit_ok _ _ _).add (emit_ok _ _ _)).add (emit_ok _ _ _)

def startEval (v w : List (Event K)) (o : Port) :=
  ∑ j, seeds v j * readEvents w o j

theorem start_score (v w : List (Event K)) (o : Port) :
    (startEval v w o : ℝ) =
      score (interp (v++w)) o (inl false) + score (interp (v++w)) o (inl true) +
        score (interp (v++w)) o (inr fun _ => false) := by
  simp only [startEval,seeds,add_mul,Finset.sum_add_distrib,← read_append,
    Rat.cast_add,read_score]

omit [Fintype K] in
theorem opens (slots : List K) (w : List (Event K)) (i : K) :
    (interp (slots.map Event.openSlot ++ w)).pending i =
      if i ∈ slots then (0,0) else (interp w).pending i := by
  induction slots with
  | nil => simp
  | cons k slots ih =>
    rw [List.map_cons,List.cons_append]
    change Function.update (interp (slots.map Event.openSlot ++ w)).pending k (0,0) i = _
    by_cases he : i = k
    · subst i;simp
    · rw [Function.update_of_ne he,ih];simp [he]

def result (v w : List (Event K)) : Record :=
  ((interp (v++w)).n,(interp (v++w)).done)

theorem start_formula (slots : List K) (hs : ∀ i, i ∈ slots) (w : List (Event K)) :
    let v := slots.map Event.openSlot
    let r := result v w
    (startEval v w (some true) : ℝ) = (weights r.2).1 ∧
    (startEval v w (some false) : ℝ) = (weights r.2).2 ∧
    (startEval v w none : ℝ) = charge r.1 * (weights r.2).1 := by
  simp [result,start_score,score,port,amount,leftScore,rightScore,opens,hs,both,chosen,select,
    show charge 0 = 1 by norm_num [charge]]

end TrialMachine
