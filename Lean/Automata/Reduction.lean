import Automata.Endpoint
import Automata.UnarySound
import Automata.Table

/-! Typed reduction from positive unary input. The two outputs are
    actual dense tables. Correctness does not assert a Primrec or
    Computable instance for the map between arbitrary input codes. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

variable (i : I) [Fintype I] [Fintype X] [DecidableEq X] [Fintype A]

theorem unary_automata :
    Dyadic (strictPFA (unary M i)) ∧ Dyadic (valuePFA (unary M i)) ∧
    ((∃ w, 4/5 < accept (strictPFA (unary M i)) w) ↔ ∃ n, acceptsInput M i n) ∧
    (ValueOne (valuePFA (unary M i)) ↔ ∀ N : ℕ, ∃ n, acceptsInput M i n ∧ N < n) ∧
    ∀ w, accept (valuePFA (unary M i)) w < 1 := by
  simpa only [input_exact] using counter_automata (unary M i)

theorem unary_arenas :
    RateTarget (∃ n, acceptsInput M i n) ∧
    BoundTarget (∃ N : ℕ, ∀ n, acceptsInput M i n → n ≤ N) := by
  simpa only [input_exact] using counter_arenas (unary M i)

variable [Encodable I] [Encodable X] [Encodable A]

abbrev Work (I X : Type) := PC I (Option (Option X)) × Phase (Option I)

local instance workCode : Encodable (Work I X) := by
  unfold Work PC Phase; infer_instance

def eqFromCode (T : Type) [Encodable T] : DecidableEq T :=
  fun x y => decidable_of_iff (Encodable.encode x = Encodable.encode y)
    Encodable.encode_injective.eq_iff

local instance frontEq [Encodable (Work I X)] : DecidableEq (Option (State (Work I X))) :=
  eqFromCode _
local instance multiEq [Encodable (Work I X)] : DecidableEq (Option (State (Track × Work I X))) :=
  eqFromCode _

def outputTables : Code × Code :=
  (toTable (strictPFA (unary M i)) (unary_automata M i).1 .amplify,
   toTable (valuePFA (unary M i)) (unary_automata M i).2.1 .deposit)

theorem output_spec :
    ((∃ u, exceeds (outputTables M i).1 u) ↔ ∃ n, acceptsInput M i n) ∧
    ((∃ c, ∀ u, boundedBy ((outputTables M i).2,c) u) ↔
      ∃ N : ℕ, ∀ n, acceptsInput M i n → n ≤ N) := by
  obtain ⟨ha,hb,hc,hv,_⟩ := unary_automata M i
  unfold outputTables
  constructor
  · exact (table_strict _ ha).trans hc
  · refine (table_bounded _ hb).trans ?_
    rw [hv]
    push Not
    rfl

end TrialMachine
