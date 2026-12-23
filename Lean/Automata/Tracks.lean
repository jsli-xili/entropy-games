import Automata.Record

/-! Finite control for lists of records. The first track may mark a record
    for either output. Once a mark has been made the corresponding track
    can only multiply by s. The independent track multiplies by t. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

abbrev Track := Option (Option Bool)
abbrev before : Track := none
abbrev other : Track := some none
abbrev used (b : Bool) : Track := some (some b)

def link (i : Q) : Track → Track → ℚ
  | none, none => D.out true i
  | none, some (some true) => D.out true i
  | none, some (some false) => D.marked i
  | some none, some none => D.out false i
  | some (some b), some (some c) => if c = b then D.out true i else 0
  | _, _ => 0

def last (i : Q) (b : Bool) : Track → ℚ
  | none => if b then D.out true i else D.marked i
  | some none => if b then 0 else D.out false i
  | some (some c) => if c = b then D.out true i else 0

omit [Fintype Q] in
theorem link_ok (i : Q) (x y : Track) : Coeff (link D i x y) := by
  unfold link
  split <;> first | exact D.outOK _ _ | exact D.markedOK _ | exact Coeff.zero
                  | split <;> first | exact D.outOK _ _ | exact Coeff.zero

omit [Fintype Q] in
theorem last_ok (i : Q) (b : Bool) (x : Track) : Coeff (last D i b x) := by
  unfold last
  split <;> split <;> first | exact D.outOK _ _ | exact D.markedOK _ | exact Coeff.zero

def listW : Weights (Track × Q) (Option A) where
  initial x := if x.1 = before ∨ x.1 = other then D.initial x.2 else 0
  step a x y :=
    match a with
    | some a => if y.1 = x.1 then D.step a x.2 y.2 else 0
    | none => link D x.2 x.1 y.1 * D.initial y.2
  out b x := last D x.2 b x.1
  iniOK x := by split; exact D.iniOK _;exact Coeff.zero
  stepOK a x y := by
    cases a with
    | none => exact (link_ok D _ _ _).mul (D.iniOK _)
    | some a =>
      dsimp only
      split;exact D.stepOK _ _ _;exact Coeff.zero
  outOK b x := last_ok D _ _ _

def slice (x : Track) (b : Bool) (w : List (Option A)) :=
  ∑ i, D.initial i * col (listW D) b w (x,i)

theorem total_slices (b : Bool) (w : List (Option A)) :
    value (listW D) b w = slice D before b w + slice D other b w := by
  rw [value,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_option]
  simp [listW,before,other,slice]

theorem read_letter (a : A) (b : Bool) (w : List (Option A)) (x : Track) (i : Q) :
    col (listW D) b (some a :: w) (x,i) =
      ∑ j, D.step a i j * col (listW D) b w (x,j) := by
  rw [col,Fintype.sum_prod_type]
  have aux (y : Track) :
      (∑ j, (listW D).step (some a) (x,i) (y,j) * col (listW D) b w (y,j)) =
        if y = x then ∑ j, D.step a i j * col (listW D) b w (x,j) else 0 := by
    by_cases hy : y = x
    · subst y; simp [listW]
    · simp [listW,hy]
  simp only [aux]
  exact Finset.sum_ite_eq' _ _ _ |>.trans (ite_eq_left (Finset.mem_univ _))

theorem read_segment (x : Track) (b : Bool) (v : List A) (w : List (Option A)) :
    slice D x b (v.map some ++ w) =
      eval D v (fun i => col (listW D) b w (x,i)) := by
  have he (i : Q) : col (listW D) b (v.map some ++ w) (x,i) =
      forward D (fun j => col (listW D) b w (x,j)) v i := by
    induction v generalizing i with
    | nil => rfl
    | cons a v ih => rw [List.map_cons,List.cons_append,read_letter,forward];simp only [ih]
  simp only [slice,eval,he]

theorem read_sep (x : Track) (i : Q) (b : Bool) (w : List (Option A)) :
    col (listW D) b (none::w) (x,i) = ∑ y, link D i x y * slice D y b w := by
  rw [col,Fintype.sum_prod_type]
  simp only [listW,slice,Finset.mul_sum,mul_assoc]

end TrialMachine
