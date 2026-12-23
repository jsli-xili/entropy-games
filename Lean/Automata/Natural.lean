import Automata.Index

/-! Natural-number encodings for the two decision predicates.
    The primitive recursive reductions use the clocked construction
    in Clocked.Complete. -/
namespace TrialMachine
open EntropyGames.Blind Primrec
set_option autoImplicit false

def inputProgram (x : ℕ) : Program := (Encodable.decode x).getD default
def readTable (y : ℕ) : Code := (Encodable.decode y).getD default
def inputSemantics (p : Program) (n : ℕ) := acceptsInput (program p) 0 n
def indexed (x n : ℕ) := inputSemantics (inputProgram x) n

theorem unpack_input (p : Program) (j : ℕ) :
    indexed (Encodable.encode p) j ↔ inputSemantics p j := by
  rw [indexed,inputProgram,Encodable.encodek]
  rfl

def strictMap (x : ℕ) : ℕ :=
  Encodable.encode (outputTables (program (inputProgram x)) 0).1

def boundMap (x : ℕ) : ℕ :=
  Encodable.encode (outputTables (program (inputProgram x)) 0).2

def rateTest (y u : ℕ) := exceeds (readTable y) u
def boundTest (yc : ℕ × ℕ) (u : ℕ) := boundedBy (readTable yc.1,yc.2) u

theorem readTable_pr : Primrec readTable :=
  option_getD_default.comp Primrec.decode

theorem rateTest_pr : PrimrecRel rateTest :=
  exceeds_pr.comp (readTable_pr.comp fst) snd

theorem boundTest_pr : PrimrecRel boundTest :=
  boundedBy_pr.comp ((readTable_pr.comp (fst.comp fst)).pair (snd.comp fst)) snd

theorem natural_spec (x : ℕ) :
    ((∃ u, rateTest (strictMap x) u) ↔ ∃ n, indexed x n) ∧
    ((∃ c, ∀ u, boundTest (boundMap x,c) u) ↔ ∃ N, ∀ n, indexed x n → n ≤ N) := by
  simp only [rateTest,boundTest,strictMap,boundMap,readTable,Encodable.encodek,Option.getD_some]
  exact output_spec (program (inputProgram x)) 0

theorem natural_certificates (x : ℕ) :
    RateCertificate (readTable (strictMap x)) (∃ n, indexed x n) ∧
    BoundCertificate (readTable (boundMap x)) (∃ N, ∀ n, indexed x n → n ≤ N) := by
  simp only [strictMap,boundMap,readTable,Encodable.encodek,Option.getD_some]
  exact certified_tables (program (inputProgram x)) 0

theorem packed_spec {k n m : ℕ} (M : Machine (Fin (k+1)) (Fin (n+1)) (Fin m))
    (hc : M.counters = List.finRange (k+1)) :
    let x := Encodable.encode (pack M)
    ((∃ u, rateTest (strictMap x) u) ↔ ∃ j, acceptsInput M 0 j) ∧
    ((∃ c, ∀ u, boundTest (boundMap x,c) u) ↔ ∃ N, ∀ j, acceptsInput M 0 j → j ≤ N) := by
  have h (j : ℕ) : indexed (Encodable.encode (pack M)) j ↔ acceptsInput M 0 j := by
    rw [unpack_input]
    exact iff_of_eq (congrArg (fun Z : Machine (Fin (k+1)) (Fin (n+1)) (Fin m) =>
      acceptsInput Z 0 j) (program_roundtrip M hc))
  simpa only [h] using natural_spec (Encodable.encode (pack M))

end TrialMachine
