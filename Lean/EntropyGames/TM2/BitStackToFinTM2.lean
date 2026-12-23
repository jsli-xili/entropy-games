/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitPolySoundness

/-!
# Finite-stack realization of polynomial-time bitstring functions

Translate the stack model to Mathlib's `Turing.FinTM2`.
-/
namespace EntropyGames.TM2

/-- A concrete finite-alphabet `Turing.FinTM2` machine over binary input and output alphabets,
with finite alphabets on every stack. -/
structure FiniteAlphabetMachine where
  tm : Turing.FinTM2
  finiteStackAlphabet : ∀ k, Fintype (tm.Γ k)
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

namespace BitStackTM

open BitPolyAlgebra

/-- Bundle `toFinTM2 M` as a `FiniteAlphabetMachine` with finite alphabets on ALL stacks. -/
def toFiniteAlphabetMachine (M : BitStackMachine) : FiniteAlphabetMachine where
  tm := toFinTM2 M
  finiteStackAlphabet := fun _ => inferInstance
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool

/-- Unconditional structural bridge: every `CleanPolyTM f` is realized in
polynomial `Turing.TM2OutputsInTime` steps by a `FiniteAlphabetMachine`. -/
theorem cleanPolyTM_to_polyBitTM2 {f : List Bool → List Bool} (hf : CleanPolyTM f) :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f x).map M.outputAlphabet.invFun))
          T) := by
  obtain ⟨M, C, D, hM⟩ := cleanPolyTM_to_finTM2 hf
  refine ⟨toFiniteAlphabetMachine M, C, D, fun x T hT => ?_⟩
  simpa [toFiniteAlphabetMachine, Equiv.refl] using hM x T hT

/-- Unconditional Cobham soundness theorem into `FiniteAlphabetMachine`:
every unary `BitPoly` function is realized in polynomial `Turing.TM2OutputsInTime`
steps by a finite-alphabet Mathlib `Turing.FinTM2`. -/
theorem bitPoly_soundness_unconditional
    {f : (Fin 1 → List Bool) → List Bool} (hf : BitPoly f) :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
        Nonempty (Turing.TM2OutputsInTime M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f ![x]).map M.outputAlphabet.invFun))
          T) :=
  cleanPolyTM_to_polyBitTM2 (BitPoly.toCleanPolyTM_unary cleanPolyTMClosures hf)

end BitStackTM
end EntropyGames.TM2
