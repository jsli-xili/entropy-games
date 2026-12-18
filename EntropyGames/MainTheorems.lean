import EntropyGames.GameModel
import EntropyGames.SpectralComparison

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- Lemma 2 of the paper, with the classical matrix radius laws as premises. -/
theorem spectral_comparison {I : Type*} [Fintype I] (laws : RadiusLaws I)
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ i, 1 ≤ (∑ j : I, (M i j : ℝ)) ∧ (∑ j : I, (M i j : ℝ)) ≤ W) :
    ((∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) →
      ∀ i, Real.log (stateRadius M i) ≤ x i + spectralError (Fintype.card I) B W δ) ∧
    ((∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) →
      ∀ i, x i - spectralError (Fintype.card I) B W δ ≤ Real.log (stateRadius M i)) := by
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  have hm : ∀ a, ∃ b, 0 < M a b := by
    intro a
    by_contra! h
    have hz : ∀ b, M a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hrow := (hM a).1
    simp [hz] at hrow
    linarith
  exact ⟨fun hr i => statewiseSpectralUpper laws M x B W δ hB0 hW hd hd'
      (fun j => (hx j).2) hm hr i,
    fun hr i => statewiseSpectralLower laws M x B W δ hB0 hW hd hd'
      (fun j => (hx j).1) hm (fun j => (hM j).2) hr i⟩

noncomputable def Game.discounted {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (δ : ℝ) (i : D) : ℝ :=
  (Classical.choice (greedy_exists G (G.actionScore x δ))).value i

noncomputable def Game.logPayoff {D T P : Type*} [Fintype D]
    (G : Game D T P) (s : G.DespotPolicy) (t : G.TribunePolicy) (i : D) : ℝ :=
  Real.log (stateRadius (G.roundMatrix s t) i)

noncomputable def separationGap (n : ℕ) (W : ℝ) : ℝ :=
  1 / (W * (2 * W) ^ (2 * n ^ 2))

/-- Strategy-recovery part of Theorem 1: a sufficiently accurate discounted
fixed point yields statewise optimal legal positional policies. The matrix
radius laws and eigenvalue separation are explicit mathematical premises. -/
theorem optimal_positional_from_approx {D T P : Type*} [Fintype D]
    (G : Game D T P) (laws : RadiusLaws D) (x : D → ℝ)
    (B W δ : ℝ) (ca : P → ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (he : ∀ p, |G.actionScore x δ p - ca p| ≤ δ ^ 2 / 4)
    (hf : ∀ i, |G.discounted x δ i - x i| ≤ δ ^ 2 / 2)
    (hsmall : 2 * spectralError (Fintype.card D) B W δ < separationGap (Fintype.card D) W)
    (hsep : ∀ s t s' t' i, G.logPayoff s t i ≠ G.logPayoff s' t' i →
      separationGap (Fintype.card D) W ≤ |G.logPayoff s t i - G.logPayoff s' t' i|) :
    ∃ (s : G.DespotPolicy) (t : G.TribunePolicy),
      (∀ t' i, G.logPayoff s t' i ≤ G.logPayoff s t i) ∧
      (∀ s' i, G.logPayoff s t i ≤ G.logPayoff s' t i) := by
  let g := Classical.choice (greedy_exists G (G.actionScore x δ))
  let ga := Classical.choice (greedy_exists G ca)
  let E := spectralError (Fintype.card D) B W δ
  let gap := separationGap (Fintype.card D) W
  have hB0 : 0 ≤ B := (Real.log_nonneg hW).trans hB
  have hm : ∀ p, ∃ j, 0 < G.weight p j := by
    intro p
    by_contra! h
    have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp := G.weight_pos p
    simp [hz] at hp
  have hsU : ∀ s t,
      (∀ i, G.actionScore x δ (t.val (s.val i)) ≤ x i + δ ^ 2) →
      ∀ i, G.logPayoff s t i ≤ x i + E := by
    intro s t hr i
    exact statewiseSpectralUpper laws (G.roundMatrix s t) x B W δ hB0 hW hd hd'
      (fun j => (hx j).2) (fun j => hm (t.val (s.val j))) hr i
  have hsL : ∀ s t,
      (∀ i, x i - δ ^ 2 ≤ G.actionScore x δ (t.val (s.val i))) →
      ∀ i, x i - E ≤ G.logPayoff s t i := by
    intro s t hr i
    exact statewiseSpectralLower laws (G.roundMatrix s t) x B W δ hB0 hW hd hd'
      (fun j => (hx j).1) (fun j => hm (t.val (s.val j)))
      (fun j => hM (t.val (s.val j))) hr i
  have hfixed : ∀ i, |g.value i - x i| ≤ δ ^ 2 / 2 := hf
  exact ⟨ga.s, ga.t, gameSaddleRecovery g ga x δ E gap he hfixed
    G.logPayoff hsU hsL hsmall hsep⟩

end EntropyGames
