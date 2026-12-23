import Universal.Bridge
import Universal.Edges

/-! Factor the table encoders through numbered successor lists
    and identify the expanded tables with their dense encodings. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

open EntropyGames.Blind
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]
  [Encodable Q] [Encodable A] (P : PFA Q A) (hp : Dyadic P)

def adjacency (m : Mode) : Graph :=
  graph (machine (augment P) (demoSource P hp) m)
    (gate (augment P) (demoSource P hp) (augment P).start 0)

theorem adjacency_spec (m : Mode) : expand (adjacency P hp m) = toTable P hp m :=
  expand_graph _ _

def finish (g : Graph) := Encodable.encode (expand g)
theorem finish_pr : Primrec finish := Primrec.encode.comp expand_pr

attribute [local instance] workCode frontEq multiEq

variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  [Encodable I] [Encodable X] (M : Machine I X A) (i : I)

def rateGraph : Graph :=
  adjacency (strictPFA (unary M i)) (unary_automata M i).1 .amplify

def boundGraph : Graph :=
  adjacency (valuePFA (unary M i)) (unary_automata M i).2.1 .deposit

theorem finish_rate : finish (rateGraph M i) = Encodable.encode (outputTables M i).1 :=
  congrArg Encodable.encode (adjacency_spec (strictPFA (unary M i)) (unary_automata M i).1 .amplify)

theorem finish_bound : finish (boundGraph M i) = Encodable.encode (outputTables M i).2 :=
  congrArg Encodable.encode (adjacency_spec (valuePFA (unary M i)) (unary_automata M i).2.1 .deposit)

def rateRows (x : ℕ) := rateGraph (program (inputProgram x)) 0
def boundRows (x : ℕ) := boundGraph (program (inputProgram x)) 0

theorem strict_factor : strictMap = finish ∘ rateRows := by
  funext x;exact (finish_rate (program (inputProgram x)) 0).symm

theorem bound_factor : boundMap = finish ∘ boundRows := by
  funext x;exact (finish_bound (program (inputProgram x)) 0).symm

end CounterCompiler
