import Automata.Tracks

/-! At each separator the unfinished track either continues or chooses
    exactly the record just read. Used tracks cannot mark a second time. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

theorem finish_segment (x : Track) (b : Bool) (v : List A) :
    slice D x b (v.map some) = eval D v (fun i => last D i b x) := by
  simpa only [List.append_nil,col,listW] using read_segment D x b v []

theorem finish_before (b : Bool) (v : List A) :
    slice D before b (v.map some) = if b then s D v else u D v := by
  rw [finish_segment]
  cases b <;> rfl

theorem finish_other (b : Bool) (v : List A) :
    slice D other b (v.map some) = if b then 0 else t D v := by
  rw [finish_segment]
  cases b
  · rfl
  · exact eval_zero D v

theorem finish_used (c b : Bool) (v : List A) :
    slice D (used c) b (v.map some) = if c = b then s D v else 0 := by
  rw [finish_segment]
  by_cases he : c = b
  · subst c; simp [last,s]
  · simp [last,he,eval_zero]

theorem split_before (b : Bool) (v : List A) (w : List (Option A)) :
    slice D before b (v.map some ++ none::w) =
      s D v * slice D before b w + (s D v * slice D (used true) b w +
        u D v * slice D (used false) b w) := by
  rw [read_segment]
  have he (i : Q) : col (listW D) b (none::w) (before,i) =
      D.out true i * slice D before b w + (D.out true i * slice D (used true) b w +
        D.marked i * slice D (used false) b w) := by
    rw [read_sep,Fintype.sum_option,Fintype.sum_option,Fintype.sum_bool]
    simp [link,before,used]
  simp only [he,eval_add,eval_mul]
  rfl

theorem split_other (b : Bool) (v : List A) (w : List (Option A)) :
    slice D other b (v.map some ++ none::w) = t D v * slice D other b w := by
  rw [read_segment]
  have he (i : Q) : col (listW D) b (none::w) (other,i) =
      D.out false i * slice D other b w := by
    rw [read_sep,Fintype.sum_option,Fintype.sum_option,Fintype.sum_bool]
    simp [link,other]
  simp only [he,eval_mul]
  rfl

theorem split_used (c b : Bool) (v : List A) (w : List (Option A)) :
    slice D (used c) b (v.map some ++ none::w) = s D v * slice D (used c) b w := by
  rw [read_segment]
  have he (i : Q) : col (listW D) b (none::w) (used c,i) =
      D.out true i * slice D (used c) b w := by
    rw [read_sep,Fintype.sum_option,Fintype.sum_option,Fintype.sum_bool]
    cases c <;> simp [link,used]
  simp only [he,eval_mul]
  rfl

end TrialMachine
