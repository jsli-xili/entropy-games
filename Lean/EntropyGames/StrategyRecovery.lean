import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact policy recovery from approximate action scores and separated log-payoffs.
This file is an initial formalization of the algebraic part of Section 4.
The statewise spectral comparison and external algorithm are not proved here. -/

namespace EntropyGames
set_option autoImplicit false

theorem upperResidual
    (c cApprox g gApprox x δ : ℝ)
    (hc : |c - cApprox| ≤ δ ^ 2 / 4)
    (hg : |g - gApprox| ≤ δ ^ 2 / 4)
    (hchoice : cApprox ≤ gApprox)
    (hfixed : |g - x| ≤ δ ^ 2 / 2) :
    c ≤ x + δ ^ 2 := by
  have h₁ := (abs_le.mp hc).2
  have h₂ := (abs_le.mp hg).1
  have h₃ := (abs_le.mp hfixed).2
  linarith

theorem lowerResidual
    (c cApprox g gApprox x δ : ℝ)
    (hc : |c - cApprox| ≤ δ ^ 2 / 4)
    (hg : |g - gApprox| ≤ δ ^ 2 / 4)
    (hchoice : gApprox ≤ cApprox)
    (hfixed : |g - x| ≤ δ ^ 2 / 2) :
    x - δ ^ 2 ≤ c := by
  have h₁ := (abs_le.mp hc).1
  have h₂ := (abs_le.mp hg).2
  have h₃ := (abs_le.mp hfixed).1
  linarith

theorem separatedLe
    (a b x E gap : ℝ)
    (hu : a ≤ x + E)
    (hl : x - E ≤ b)
    (hsmall : 2 * E < gap)
    (hsep : a ≠ b → gap ≤ |a - b|) :
    a ≤ b := by
  by_contra hn
  have hba : b < a := lt_of_not_ge hn
  have hs := hsep (ne_of_gt hba)
  rw [abs_of_pos (sub_pos.mpr hba)] at hs
  linarith

/-- Statewise saddle inequalities for the positional policy space.
The payoff is the logarithmic growth rate. Spectral estimates and separation
are explicit hypotheses, not claimed to have been formalized in this file. -/
theorem positionalSaddle
    {S T I : Type*} (V : S → T → I → ℝ)
    (sh : S) (th : T) (x : I → ℝ) (E gap : ℝ)
    (hu : ∀ t i, V sh t i ≤ x i + E)
    (hl : ∀ s i, x i - E ≤ V s th i)
    (hsmall : 2 * E < gap)
    (hsep : ∀ s t s' t' i, V s t i ≠ V s' t' i →
      gap ≤ |V s t i - V s' t' i|) :
    (∀ t i, V sh t i ≤ V sh th i) ∧
    (∀ s i, V sh th i ≤ V s th i) := by
  have hcross : ∀ s t i, V sh t i ≤ V s th i := by
    intro s t i
    exact separatedLe (V sh t i) (V s th i) (x i) E gap
      (hu t i) (hl s i) hsmall (hsep sh t s th i)
  exact ⟨fun t i => hcross sh t i, fun s i => hcross s th i⟩

end EntropyGames
