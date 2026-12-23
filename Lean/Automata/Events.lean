import Automata.Record

/-! A finite set of slots permits overlapping unary comparisons. Begin
    a check with openSlot and charge the two fields independently.
    The semantic interpreter below folds from right to left. Its
    unbounded counters are absent from the finite representation. -/
namespace TrialMachine
open AppendixTrials
open Sum
set_option autoImplicit false
variable {K : Type} [Fintype K] [DecidableEq K]

inductive Event (K : Type)
  | input
  | tick (i : K) (side : Bool)
  | openSlot (i : K)

abbrev Field := ℕ × ℕ

structure Tape (K : Type) where
  n : ℕ
  pending : K → Field
  done : List Field

def initialTape : Tape K := ⟨0,fun _ => (0,0),[]⟩

def inc (b : Bool) (p : Field) : Field :=
  if b then (p.1+1,p.2) else (p.1,p.2+1)

def applyEvent : Event K → Tape K → Tape K
  | .input, z => {z with n := z.n+1}
  | .tick i b, z => {z with pending := Function.update z.pending i (inc b (z.pending i))}
  | .openSlot i, z => ⟨z.n,Function.update z.pending i (0,0),z.pending i :: z.done⟩

def interp (w : List (Event K)) : Tape K := w.foldr applyEvent initialTape

def select (b : Bool) (p : Field) := if b then p.1 else p.2

noncomputable def both (p : Field) := charge p.1 * charge p.2
noncomputable def chosen (b : Bool) (p : Field) := charge (select b p) ^ 2

noncomputable def leftScore (z : Tape K) :=
  (weights z.done).1 * ∏ i, both (z.pending i)

noncomputable def rightScore (z : Tape K) (f : K → Bool) :=
  (weights z.done).2 * ∏ i, chosen (f i) (z.pending i)

theorem charge_succ (n : ℕ) : charge (n+1) = charge n / 2 := by
  unfold charge
  rw [pow_succ]
  field_simp

theorem prod_point (g : K → Field) (f : K → Field → ℝ) (i : K) (p : Field) :
    (∏ j, f j (Function.update g i p j)) =
      f i p * ∏ j ∈ Finset.univ.erase i, f j (g j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem selected_point (z : Tape K) (f : K → Bool) (i : K) (b : Bool) :
    rightScore z (Function.update f i b) = (weights z.done).2 *
      (chosen b (z.pending i) * ∏ j ∈ Finset.univ.erase i, chosen (f j) (z.pending j)) := by
  unfold rightScore
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),Function.update_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem left_tick (z : Tape K) (i : K) (b : Bool) :
    leftScore (applyEvent (.tick i b) z) = leftScore z / 2 := by
  simp only [leftScore,applyEvent]
  rw [prod_point z.pending (fun _ => both) i,
    ← Finset.mul_prod_erase _ (fun j => both (z.pending j)) (Finset.mem_univ i)]
  cases b <;> simp [both,inc,charge_succ] <;> ring

theorem right_tick (z : Tape K) (i : K) (b : Bool) (f : K → Bool) :
    rightScore (applyEvent (.tick i b) z) f =
      if f i = b then rightScore z f / 4 else rightScore z f := by
  simp only [rightScore,applyEvent]
  rw [prod_point z.pending (fun j => chosen (f j)) i,
    ← Finset.mul_prod_erase _ (fun j => chosen (f j) (z.pending j)) (Finset.mem_univ i)]
  cases b <;> cases he : f i <;> simp [inc,chosen,select,charge_succ] <;> ring

theorem left_open (z : Tape K) (i : K) :
    leftScore (applyEvent (.openSlot i) z) = leftScore z := by
  simp only [leftScore,applyEvent]
  rw [prod_point z.pending (fun _ => both) i,
    ← Finset.mul_prod_erase _ (fun j => both (z.pending j)) (Finset.mem_univ i)]
  simp only [weights,List.map_cons,List.prod_cons,both]
  norm_num [charge]
  ring

theorem right_open (z : Tape K) (i : K) (f : K → Bool) :
    rightScore (applyEvent (.openSlot i) z) f =
      (rightScore z (Function.update f i true) + rightScore z (Function.update f i false)) / 2 := by
  rw [selected_point,selected_point]
  simp only [rightScore,applyEvent]
  rw [prod_point z.pending (fun j => chosen (f j)) i]
  simp only [weights,List.map_cons,List.prod_cons,chosen,select]
  norm_num [charge]
  ring

end TrialMachine
