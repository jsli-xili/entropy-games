import EntropyGames

namespace EntropyGames.Verification
open scoped BigOperators
set_option autoImplicit false

-- Paper constants and semantic definitions.
example (n : ℕ) (B W δ : ℝ) :
    spectralError n B W δ = 2 * (n : ℝ) * δ * (B + Real.log (4 * W / δ) + 2) := rfl

example (W δ : ℝ) :
    cutHeight W δ = 2 * δ * Real.log (4 * W / δ) := rfl

example (n : ℕ) (W : ℝ) :
    separationGap n W = 1 / (W * (2 * W) ^ (2 * n ^ 2)) := rfl

example {I : Type*} [Fintype I] (M : I → I → ℕ) (i : I) :
    stateRadius M i = principalRadius (fun a b => (M a b : ℝ))
      (reachSet (fun a b => 0 < M a b) i) := rfl

example {D T P : Type*} [Fintype D] (G : Game D T P)
    (s : G.DespotPolicy) (t : G.TribunePolicy) (i j : D) :
    G.roundMatrix s t i j = G.weight (t.val (s.val i)) j := rfl

-- Lemma 2: both inequalities, with the original error constant and domain.
example {I : Type*} [Fintype I] (laws : RadiusLaws I)
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hW : 1 ≤ W) (hB : Real.log W ≤ B)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ B)
    (hM : ∀ i, 1 ≤ (∑ j : I, (M i j : ℝ)) ∧ (∑ j : I, (M i j : ℝ)) ≤ W) :
    ((∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) →
      ∀ i, Real.log (stateRadius M i) ≤ x i + spectralError (Fintype.card I) B W δ) ∧
    ((∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) →
      ∀ i, x i - spectralError (Fintype.card I) B W δ ≤ Real.log (stateRadius M i)) :=
  spectral_comparison laws M x B W δ hW hB hd hd' hx hM

-- Theorem 1 (policy recovery): legal policies and simultaneous statewise saddle inequalities.
example {D T P : Type*} [Fintype D]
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
      (∀ s' i, G.logPayoff s t i ≤ G.logPayoff s' t i) :=
  optimal_positional_from_approx G laws x B W δ ca hW hB hd hd' hx hM he hf hsmall hsep

end EntropyGames.Verification
