import Clocked.Primitive

/-! A primitive recursive output function, with exact equality to the
    dense code used by the semantic certificates. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Primrec
noncomputable section
variable {S : Type} [Fintype S] (C : Plan S) (m : Mode)

def rowsOf (x : ℕ) (a : Bool) := (List.range (size S x)).map (row C m x a)

def tableGraph (x : ℕ) : Graph :=
  (size S x,homeId C x 0,List.ofFn fun a => rowsOf C m x (twoBits a))

def output (x : ℕ) : ℕ := CounterCompiler.finish (tableGraph C m x)

theorem rows_pr (a : Bool) : Primrec (fun x => rowsOf C m x a) :=
  list_map (list_range.comp (size_pr S)) (row_pr C m a)

theorem table_pr : Primrec (tableGraph C m) :=
  (size_pr S).pair ((home_pr C 0).pair
    (tab_pr (f:=fun x a => rowsOf C m x (twoBits a)) fun a => rows_pr C m (twoBits a)))

theorem output_pr : Primrec (output C m) := finish_pr.comp (table_pr C m)

variable [DecidableEq S] (x : ℕ) (h : Sound C x m)

theorem row_table (a : Bool) : rowsOf C m x a =
    List.ofFn fun j : Number (Vertex S x) =>
      edges (wires C x h) (enumeration (Vertex S x) j) a := by
  apply List.ext_getElem
  · simp only [rowsOf,List.length_map,List.length_range,List.length_ofFn,size_eq]
  intro k hk hk'
  simp only [rowsOf,List.getElem_map,List.getElem_range,List.getElem_ofFn,← row_edges,
    rank,Equiv.symm_apply_apply]

theorem table_eq :
    tableGraph C m x = graph (wires C x h) (home C x 0) := by
  unfold tableGraph graph
  exact congrArg₂ Prod.mk (size_eq (S:=S) x).symm
    (congrArg₂ Prod.mk (home_rank C x 0).symm (congrArg List.ofFn
      (funext fun a => row_table C m x h (twoBits a))))

theorem output_eq :
    readTable (output C m x) = dense (wireGame (wires C x h)) (home C x 0) := by
  rw [output,table_eq C m x h,readTable,CounterCompiler.finish,Encodable.encodek]
  exact expand_graph _ _

end

end Clocked
