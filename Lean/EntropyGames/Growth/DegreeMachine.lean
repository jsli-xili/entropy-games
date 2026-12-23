import EntropyGames.Growth.ChainBits
import EntropyGames.TM2.BitPolyFearnleySolver

/-!
# A time- and space-bounded machine for the critical-chain stage

The work tape receives the game, a marked set, and a starting state. It computes
the approximation and the round matrix internally. The mask is a parameter:
the last theorem specializes it to the critical blocks for the given start.
This stage does not yet compute that spectral mask.
-/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolySolver TM2.BitPolyDyadic
open TM2.BitPolyFearnleySolver TM2.BitStackTM Fearnley
set_option autoImplicit false

variable {n m r : ℕ}

def internalInput (G : Game (Fin n) (Fin m) (Fin r)) : BundledOracleInput :=
  ⟨n,m,r,G,fearnleyContractionAnswerPoly G⟩

def recover (x : Word) : Word := x ++ fearnleyOracleIntBits x

theorem recover_poly {k : ℕ} {x : Env k → Word} (hx : BitPoly x) :
    BitPoly (fun v => recover (x v)) :=
  BitPoly.append hx (BitPolyFearnleySolver.BitPoly.fearnleyOracleIntBits hx)

theorem recover_eq (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    recover (encodeIntGame G) = encodeBundledOracleInput (internalInput G) := by
  unfold recover
  rw [fearnleyOracleIntBits_eq hn hm hr G]
  rfl

def markedQuery (G : Game (Fin n) (Fin m) (Fin r)) (labels : Word) (i : Fin n) :=
  packPair (encodeIntGame G) (packPair labels (List.replicate i.val true))

def markedRun (bits : Word) : Word :=
  let x := recover (unpackFst bits)
  let q := unpackSnd bits
  packPair (entropyGameSolverBits x) (degreeBits x (unpackFst q) (unpackSnd q))

theorem markedRun_poly : BitPoly (fun v : Env 1 => markedRun (v 0)) := by
  have hv := BitPoly.proj (m := 1) 0
  have hx := recover_poly (BitPoly.unpackFst hv)
  have hq := BitPoly.unpackSnd hv
  exact BitPoly.packPair (BitPoly.comp1 entropyGameSolverBits_bitPoly hx)
    (BitPoly.comp3 degreeBits_poly hx (BitPoly.unpackFst hq) (BitPoly.unpackSnd hq))

theorem markedRun_spec (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) (P : Fin n → Prop) (labels : Word)
    (hmask : Models labels P) (i : Fin n) :
    let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
    let A := G.roundMatrix s.despotPolicy s.tribunePolicy
    markedRun (markedQuery G labels i) =
      packPair (encodeExactSolution s) (List.replicate (degree (arc A) P i) true) := by
  intro s A
  have hv : ValidContractionAnswer (internalInput G).game (internalInput G).oracleVec :=
    fearnleyContractionAnswerPoly_valid hn G
  simp only [markedRun,markedQuery,unpackFst_packPair,unpackSnd_packPair]
  have ho : entropyGameSolverBits (recover (encodeIntGame G)) = encodeExactSolution s :=
    monolithicIntSolverBits_correct hn hm hr G
  rw [ho,recover_eq hn hm hr G]
  have hg : GraphInput (encodeBundledOracleInput (internalInput G)) (arc A) :=
    bundled_graph (internalInput G) hv
  have hi : (List.replicate i.val true).length < n := by simp [i.isLt]
  have he : (⟨(List.replicate i.val true).length,hi⟩ : Fin n) = i := Fin.ext (List.length_replicate ..)
  rw [degreeBits_spec hg hmask _ hi,he]

def Realizes (M : FiniteAlphabetMachine) (c d : ℕ) (x y : Word) : Prop :=
  Nonempty (TM2OutputsInTimeSpace M.tm (x.map M.inputAlphabet.invFun)
    (some (y.map M.outputAlphabet.invFun)) (c * (x.length+1)^d) (c * (x.length+1)^d))

theorem machine_of_unary {f : Word → Word} (hf : BitPoly (fun v : Env 1 => f (v 0))) :
    ∃ (M : FiniteAlphabetMachine) (c d : ℕ), ∀ x, Realizes M c d x (f x) := by
  obtain ⟨M,c,d,h⟩ := bitPoly_soundness_time_space hf
  exact ⟨M,c,d,fun x => h x _ _ (le_refl _) (le_refl _)⟩

theorem marked_machine :
    ∃ (M : FiniteAlphabetMachine) (c d : ℕ),
      ∀ {n m r : ℕ}, 0 < n → 0 < m → 0 < r →
      ∀ (G : Game (Fin n) (Fin m) (Fin r)) (i : Fin n),
      let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
      let A := G.roundMatrix s.despotPolicy s.tribunePolicy
      let labels := mask (criticalAt A i)
      matrixDegree A i < n ∧
        Realizes M c d (markedQuery G labels i)
          (packPair (encodeExactSolution s) (List.replicate (matrixDegree A i) true)) := by
  obtain ⟨M,c,d,h⟩ := machine_of_unary (f := markedRun) markedRun_poly
  refine ⟨M,c,d,?_⟩
  intro n m r hn hm hr G i s A labels
  refine ⟨matrixDegree_lt A i,?_⟩
  have hh := h (markedQuery G labels i)
  rw [markedRun_spec hn hm hr G _ labels (mask_models (criticalAt A i)) i] at hh
  exact hh

end EntropyGames.Growth
