import Clocked.Number

/-! Uniform successor lists for both actions. The fixed tables have
    no dependence on the input. The only variable indices are decoded
    by division and remainder by the strictly positive period x + 1. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
noncomputable section
variable {S : Type} [Fintype S] (C : Plan S) (m : Mode) (x : ℕ)

def homeId (r : Fin 3) :=
  if 0 < x then place x (C.root true r) x else place x (C.root false r) x

def additional : Mode → ℕ
  | .amplify => homeId C x 2
  | .deposit => smallId (some false)

def topRow (a : Bool) : Option Bool → List ℕ
  | none => [homeId C x 0,homeId C x 1] ++ if a then [additional C x m] else []
  | some _ => [smallId (some false),smallId (some true)]

def targetId (t : ℕ) : Target S → ℕ
  | inl b => smallId b
  | inr (q,none) => place x q t
  | inr (q,some false) => place x q (t-1)
  | inr (q,some true) => place x q x

def body (t : ℕ) (p : Target S × Target S) := [targetId x t p.1,targetId x t p.2]

def regRow (a : Bool) (t : ℕ) (s : S) :=
  if 0 < t then body x t (C.pair s true a) else body x t (C.pair s false a)

def pickRow {U : Type} [Fintype U] (f : U → List ℕ) (j : ℕ) :=
  (List.ofFn fun i => f ((Fintype.equivFin U).symm i)).getD j []

def row (a : Bool) (j : ℕ) :=
  if j < small then pickRow (topRow C m x a) j
  else pickRow (regRow C x a ((j-small) % (x+1))) ((j-small) / (x+1))

theorem select_row {U : Type} [Fintype U] (f : U → List ℕ) (u : U) :
    pickRow f (Fintype.equivFin U u).val = f u := by
  simp [pickRow,List.getD]

theorem row_top (a : Bool) (b : Option Bool) :
    row C m x a (smallId b) = topRow C m x a b := by
  rw [row,ite_eq_left (show smallId b < small from (Fintype.equivFin _ b).isLt)]
  exact select_row _ _

theorem row_reg (a : Bool) (s : S) (t : Time x) :
    row C m x a (place x s t.val) = regRow C x a t.val s := by
  have h : ¬ place x s t.val < small := Nat.not_lt.mpr (Nat.le_add_right _ _)
  rw [row,ite_eq_right h,place,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt t.isLt,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt t.isLt,
    zero_add]
  exact select_row _ _

theorem home_rank (r : Fin 3) : rank (home C x r) = homeId C x r := by
  rw [home,rank_tag]
  by_cases h : 0 < x <;> simp [homeId,h,full]

theorem additional_rank : rank (extra C x m) = additional C x m := by
  cases m
  · exact home_rank C x 2
  · exact rank_small x _

theorem send_rank (t : Time x) (p : Target S) :
    rank (sendTo x t p) = targetId x t.val p := by
  rcases p with b | ⟨s,_ | (_ | _)⟩
  · exact rank_small x b
  · exact rank_tag x s t
  · exact rank_tag x s (lower x t)
  · exact rank_tag x s (full x)

variable [DecidableEq S]

theorem row_edges (h : Sound C x m) (a : Bool) (i : Vertex S x) :
    row C m x a (rank i) = edges (wires C x h) i a := by
  rcases i with (_ | b) | ⟨s,t⟩
  · cases a <;> simp [rank_small,row_top,topRow,edges,wires,routes,home_rank,additional_rank]
  · simp [rank_small,row_top,topRow,edges,wires,routes]
  · rw [rank_tag,row_reg]
    by_cases ht : 0 < t.val <;> simp [regRow,ht,edges,wires,routes,send_rank,body]

end

end Clocked
