import EntropyGames.StrategyRecovery
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- Finite entropy game with nonempty successor sets and positive row mass. -/
structure Game (D T P : Type*) [Fintype D] where
  nextT : D → Finset T
  nextP : T → Finset P
  weight : P → D → ℕ
  nextT_nonempty : ∀ i, (nextT i).Nonempty
  nextP_nonempty : ∀ t, (nextP t).Nonempty
  weight_pos : ∀ p, 0 < ∑ j : D, weight p j

def Game.DespotPolicy {D T P : Type*} [Fintype D] (G : Game D T P) :=
  {s : D → T // ∀ i, s i ∈ G.nextT i}

def Game.TribunePolicy {D T P : Type*} [Fintype D] (G : Game D T P) :=
  {t : T → P // ∀ a, t a ∈ G.nextP a}

def Game.roundMatrix {D T P : Type*} [Fintype D] (G : Game D T P)
    (s : G.DespotPolicy) (t : G.TribunePolicy) : D → D → ℕ :=
  fun i j => G.weight (t.val (s.val i)) j

noncomputable def Game.actionScore {D T P : Type*} [Fintype D]
    (G : Game D T P) (x : D → ℝ) (δ : ℝ) (p : P) : ℝ :=
  δ * Real.log (∑ j : D, (G.weight p j : ℝ) *
    Real.exp ((1 - δ) * x j / δ))

/-- A maximizing choice at each Tribune state, followed by a minimizing
choice at each Despot state, for a given vector of People's action scores. -/
structure GreedyPair {D T P : Type*} [Fintype D] (G : Game D T P)
    (c : P → ℝ) where
  s : G.DespotPolicy
  t : G.TribunePolicy
  max_t : ∀ a p, p ∈ G.nextP a → c p ≤ c (t.val a)
  min_s : ∀ i a, a ∈ G.nextT i → c (t.val (s.val i)) ≤ c (t.val a)

theorem greedy_exists {D T P : Type*} [Fintype D] (G : Game D T P)
    (c : P → ℝ) : Nonempty (GreedyPair G c) := by
  classical
  have ht : ∀ a, ∃ p ∈ G.nextP a, ∀ q ∈ G.nextP a, c q ≤ c p := by
    intro a
    exact Finset.exists_max_image (G.nextP a) c (G.nextP_nonempty a)
  choose t htmem htmax using ht
  have hs : ∀ i, ∃ a ∈ G.nextT i, ∀ b ∈ G.nextT i,
      c (t a) ≤ c (t b) := by
    intro i
    exact Finset.exists_min_image (G.nextT i) (fun a => c (t a))
      (G.nextT_nonempty i)
  choose s hsmem hsmin using hs
  exact ⟨⟨⟨s, hsmem⟩, ⟨t, htmem⟩, htmax, hsmin⟩⟩

def GreedyPair.value {D T P : Type*} [Fintype D] {G : Game D T P}
    {c : P → ℝ} (g : GreedyPair G c) (i : D) : ℝ :=
  c (g.t.val (g.s.val i))

theorem greedyValueError {D T P : Type*} [Fintype D] {G : Game D T P}
    {c ca : P → ℝ} (g : GreedyPair G c) (ga : GreedyPair G ca)
    (e : ℝ) (he : ∀ p, |c p - ca p| ≤ e) (i : D) :
    |g.value i - ga.value i| ≤ e := by
  have h₁ := g.min_s i (ga.s.val i) (ga.s.property i)
  have h₂ := ga.max_t (ga.s.val i) (g.t.val (ga.s.val i))
    (g.t.property (ga.s.val i))
  have h₃ := (abs_le.mp (he (g.t.val (ga.s.val i)))).2
  have h₄ := ga.min_s i (g.s.val i) (g.s.property i)
  have h₅ := g.max_t (g.s.val i) (ga.t.val (g.s.val i))
    (ga.t.property (g.s.val i))
  have h₆ := (abs_le.mp (he (ga.t.val (g.s.val i)))).1
  unfold GreedyPair.value
  apply abs_le.mpr
  constructor <;> linarith

/-- The selected policies satisfy the paper's two one-sided discounted
residual inequalities against every legal positional opponent. -/
theorem greedyResidualRecovery {D T P : Type*} [Fintype D] {G : Game D T P}
    {c ca : P → ℝ} (g : GreedyPair G c) (ga : GreedyPair G ca)
    (x : D → ℝ) (δ : ℝ)
    (he : ∀ p, |c p - ca p| ≤ δ ^ 2 / 4)
    (hf : ∀ i, |g.value i - x i| ≤ δ ^ 2 / 2) :
    (∀ (t : G.TribunePolicy) i, c (t.val (ga.s.val i)) ≤ x i + δ ^ 2) ∧
    (∀ (s : G.DespotPolicy) i, x i - δ ^ 2 ≤ c (ga.t.val (s.val i))) := by
  constructor
  · intro t i
    apply upperResidual (c (t.val (ga.s.val i))) (ca (t.val (ga.s.val i)))
      (g.value i) (ga.value i) (x i) δ
      (he _) (greedyValueError g ga (δ ^ 2 / 4) he i) _ (hf i)
    exact ga.max_t (ga.s.val i) (t.val (ga.s.val i)) (t.property (ga.s.val i))
  · intro s i
    apply lowerResidual (c (ga.t.val (s.val i))) (ca (ga.t.val (s.val i)))
      (g.value i) (ga.value i) (x i) δ
      (he _) (greedyValueError g ga (δ ^ 2 / 4) he i) _ (hf i)
    exact ga.min_s i (s.val i) (s.property i)

/-- The finite game recovery theorem, with the two spectral implications
and separation estimate as explicit mathematical hypotheses. -/
theorem gameSaddleRecovery {D T P : Type*} [Fintype D] {G : Game D T P}
    {c ca : P → ℝ} (g : GreedyPair G c) (ga : GreedyPair G ca)
    (x : D → ℝ) (δ E gap : ℝ)
    (he : ∀ p, |c p - ca p| ≤ δ ^ 2 / 4)
    (hf : ∀ i, |g.value i - x i| ≤ δ ^ 2 / 2)
    (V : G.DespotPolicy → G.TribunePolicy → D → ℝ)
    (spectralUpper : ∀ s t,
      (∀ i, c (t.val (s.val i)) ≤ x i + δ ^ 2) →
      ∀ i, V s t i ≤ x i + E)
    (spectralLower : ∀ s t,
      (∀ i, x i - δ ^ 2 ≤ c (t.val (s.val i))) →
      ∀ i, x i - E ≤ V s t i)
    (hsmall : 2 * E < gap)
    (hsep : ∀ s t s' t' i, V s t i ≠ V s' t' i →
      gap ≤ |V s t i - V s' t' i|) :
    (∀ t i, V ga.s t i ≤ V ga.s ga.t i) ∧
    (∀ s i, V ga.s ga.t i ≤ V s ga.t i) := by
  have hr := greedyResidualRecovery g ga x δ he hf
  exact positionalSaddle V ga.s ga.t x E gap
    (fun t => spectralUpper ga.s t (hr.1 t))
    (fun s => spectralLower s ga.t (hr.2 s)) hsmall hsep

end EntropyGames
