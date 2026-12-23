import EntropyGames.Fearnley.ContractionReduction

/-!
# Fearnley Sections 3.1–3.2: Bets, Bettors, Potential $\Phi$, Balanced Points (Lemma 3.1), and Recovery (Lemma 3.2)

Formalizes Sections 3.1 and 3.2 of John Fearnley,
*How OpenAI Solved the $L_\infty$-Norm Contraction Problem in Polynomial Time* (`arXiv:2612.02217v1`):

1. **Bets & Bettors (Section 3.1)**:
   - `Bet N d`: `(coord : Fin d, halfVal : Fin (N / 2), sign : Sign)` representing $(i, a, \sigma)$
     with even $a = 2(\text{halfVal} + 1) \in [N]$; exact cardinality $2 d \lfloor N / 2 \rfloor$.
   - `ThresholdRule N d D` and `Bettor N d D`: ordered 4-tuples of bets with either default
     threshold $1$ or dynamic threshold rule $(j, b_t)$; exact cardinality $q^4 (1 + D q)$.
   - `betScore`, `betScoreQ`, `bettorMaxScore`, `bettorMaxScoreQ`, `bettorPayoff`.
2. **Exact Even-Parity Threshold Rounding & Potential $\Phi$ (Section 3.2)**:
   - `bettorPotentialQ` ($U_B(x) = \max(0, M_B(x) - \tau_B)$) and `PhiQ` ($\Phi(x) = \sum_B w_B U_B(x)$).
   - `roundToGridAt`: for any $u \in [1, N]^d \cap \mathbb{Q}^d$ and threshold $t \in [0, 1) \cap \mathbb{Q}$,
     rounds each coordinate $u_i$ to its odd or even integer neighbor using the parity-aligned
     threshold $t$. Because all bet anchors $a$ are even, every bet score $s_b(z(t))$ is comonotonic
     with $s_b(u)$, yielding the exact integral identity $\mathbb{E}_t[\Phi(z(t))] = \Phi(u)$ over
     the $\le d + 1$ breakpoint intervals.
   - Consequently, `exists_grid_le_PhiQ` guarantees that for any $u \in [1, N]^d \cap \mathbb{Q}^d$,
     one of the $\le d + 1$ explicit rounded grid points $x \in G_{N, d}$ satisfies $\Phi(x) \le \Phi(u)$.
3. **Lemma 3.1 (`grid_minimizer_of_PhiQ_isBalanced`)**:
   - Every grid minimizer $x \in G_{N, d}$ of $\Phi$ is also a box minimizer over $[1, N]^d \cap \mathbb{Q}^d$,
     and moving by $\pm 1/2$ in direction $v$ proves $\sum_B w_B \cdot \text{payoff}(B, \tau_B, x, v) \le 0$
     for every $v \in \{+, -\}^d$.
4. **Lemma 3.2 (`recoverEven_eq_hidden`, `multiSolHV_recover_from_dist_one`)**:
   - From any $y \in G_{N, d}$ with $\|y - h\|_\infty \le 1$ and $h$ even, a single oracle query $f(y)$
     recovers $h$ exactly (or finds a solution with $V(y) = \text{true}$ in Multi-solution $L_\infty$-HV).
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

set_option autoImplicit false

/-! ## 1. Bets, Threshold Rules, and Bettors (Section 3.1) -/

/-- A bet $b = (i, a, \sigma)$ on $G_{N, d}$, where `evenVal = 2 * (halfVal + 1)` ranges over all
even integers in $\{1, \dots, N\}$. -/
@[ext]
structure Bet (N d : ℕ) where
  coord : Fin d
  halfVal : Fin (N / 2)
  sign : Sign
  deriving DecidableEq

/-- The even anchor $a = 2(\text{halfVal} + 1) \in \{2, 4, \dots, 2\lfloor N/2 \rfloor\}$. -/
def Bet.evenVal {N d : ℕ} (b : Bet N d) : ℕ :=
  2 * (b.halfVal.val + 1)

theorem Bet.evenVal_even {N d : ℕ} (b : Bet N d) : Even b.evenVal :=
  ⟨b.halfVal.val + 1, by unfold Bet.evenVal; omega⟩

theorem Bet.evenVal_ge_two {N d : ℕ} (b : Bet N d) : 2 ≤ b.evenVal := by
  unfold Bet.evenVal; omega

theorem Bet.evenVal_le_N {N d : ℕ} (b : Bet N d) : b.evenVal ≤ N := by
  unfold Bet.evenVal; have := b.halfVal.isLt; omega

/-- Construct a `Bet` from an even value $a \in [1, N]$. -/
def Bet.mkEven {N d : ℕ} (i : Fin d) (a : ℕ) (ha1 : 1 ≤ a) (haN : a ≤ N) (heven : Even a)
    (s : Sign) : Bet N d :=
  ⟨i, ⟨a / 2 - 1, by obtain ⟨m, hm⟩ := heven; omega⟩, s⟩

theorem Bet.mkEven_evenVal {N d : ℕ} (i : Fin d) (a : ℕ) (ha1 : 1 ≤ a) (haN : a ≤ N)
    (heven : Even a) (s : Sign) :
    (Bet.mkEven i a ha1 haN heven s).evenVal = a := by
  unfold Bet.mkEven Bet.evenVal
  dsimp only
  obtain ⟨m, hm⟩ := heven
  omega

instance instFintypeBet (N d : ℕ) : Fintype (Bet N d) :=
  Fintype.ofEquiv (Fin d × Fin (N / 2) × Sign)
    { toFun := fun ⟨i, k, s⟩ => ⟨i, k, s⟩
      invFun := fun b => ⟨b.coord, b.halfVal, b.sign⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

theorem card_bet (N d : ℕ) : Fintype.card (Bet N d) = 2 * d * (N / 2) := by
  have heq : Bet N d ≃ Fin d × Fin (N / 2) × Sign :=
    { toFun := fun b => ⟨b.coord, b.halfVal, b.sign⟩
      invFun := fun ⟨i, k, s⟩ => ⟨i, k, s⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.card_congr heq]
  simp [Fintype.card_prod]
  ring

/-- Threshold update rule for a bettor in a depth-$D$ recursive execution. -/
inductive ThresholdRule (N d D : ℕ) where
  | default : ThresholdRule N d D
  | dynamic (depth : Fin D) (threshBet : Bet N d) : ThresholdRule N d D
  deriving DecidableEq

instance instFintypeThresholdRule (N d D : ℕ) : Fintype (ThresholdRule N d D) :=
  Fintype.ofEquiv (Unit ⊕ (Fin D × Bet N d))
    { toFun := fun
        | Sum.inl () => ThresholdRule.default
        | Sum.inr (j, b) => ThresholdRule.dynamic j b
      invFun := fun
        | ThresholdRule.default => Sum.inl ()
        | ThresholdRule.dynamic j b => Sum.inr (j, b)
      left_inv := fun
        | Sum.inl () => rfl
        | Sum.inr (_, _) => rfl
      right_inv := fun
        | ThresholdRule.default => rfl
        | ThresholdRule.dynamic _ _ => rfl }

theorem card_thresholdRule (N d D : ℕ) :
    Fintype.card (ThresholdRule N d D) = 1 + D * Fintype.card (Bet N d) := by
  have heq : ThresholdRule N d D ≃ Unit ⊕ (Fin D × Bet N d) :=
    { toFun := fun
        | ThresholdRule.default => Sum.inl ()
        | ThresholdRule.dynamic j b => Sum.inr (j, b)
      invFun := fun
        | Sum.inl () => ThresholdRule.default
        | Sum.inr (j, b) => ThresholdRule.dynamic j b
      left_inv := fun
        | ThresholdRule.default => rfl
        | ThresholdRule.dynamic _ _ => rfl
      right_inv := fun
        | Sum.inl () => rfl
        | Sum.inr (_, _) => rfl }
  rw [Fintype.card_congr heq]
  simp [Fintype.card_sum, Fintype.card_prod]

/-- A bettor $B \in \mathcal{B}$: an ordered 4-tuple of bets (repeats allowed) plus a threshold rule. -/
@[ext]
structure Bettor (N d D : ℕ) where
  bets : Fin 4 → Bet N d
  rule : ThresholdRule N d D
  deriving DecidableEq

instance instFintypeBettor (N d D : ℕ) : Fintype (Bettor N d D) :=
  Fintype.ofEquiv ((Fin 4 → Bet N d) × ThresholdRule N d D)
    { toFun := fun ⟨bs, r⟩ => ⟨bs, r⟩
      invFun := fun B => ⟨B.bets, B.rule⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem card_bettor (N d D : ℕ) :
    Fintype.card (Bettor N d D) =
      (Fintype.card (Bet N d)) ^ 4 * (1 + D * Fintype.card (Bet N d)) := by
  have heq : Bettor N d D ≃ (Fin 4 → Bet N d) × ThresholdRule N d D :=
    { toFun := fun B => ⟨B.bets, B.rule⟩
      invFun := fun ⟨bs, r⟩ => ⟨bs, r⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, card_thresholdRule]

/-! ## 2. Scores, Payoffs, and Potential $\Phi$ -/

/-- Score $s_b(x)$ of a bet $b = (i, a, \sigma)$ at a rational point $x \in \mathbb{Q}^d$:
$a - x_i$ if $\sigma = +$, else $x_i - a$. -/
def betScoreQ {N d : ℕ} (b : Bet N d) (x : Fin d → ℚ) : ℚ :=
  if b.sign then (b.evenVal : ℚ) - x b.coord else x b.coord - (b.evenVal : ℚ)

/-- Integer score $s_b(x) \in \mathbb{Z}$ at a grid point $x : \text{Fin } d \to \mathbb{N}$. -/
def betScore {N d : ℕ} (b : Bet N d) (x : Fin d → ℕ) : ℤ :=
  if b.sign then (b.evenVal : ℤ) - (x b.coord : ℤ) else (x b.coord : ℤ) - (b.evenVal : ℤ)

/-- Embed an integer grid point $x : \text{Fin } d \to \mathbb{N}$ into $\mathbb{Q}^d$. -/
def gridToQ {d : ℕ} (x : Fin d → ℕ) : Fin d → ℚ :=
  fun i => (x i : ℚ)

theorem betScoreQ_gridToQ {N d : ℕ} (b : Bet N d) (x : Fin d → ℕ) :
    betScoreQ b (gridToQ x) = (betScore b x : ℚ) := by
  unfold betScoreQ betScore gridToQ
  split_ifs <;> push_cast <;> rfl

/-- Maximum score $M_B(x) = \max_{k \in \text{Fin } 4} s_{B_k}(x)$ over $\mathbb{Q}^d$. -/
def bettorMaxScoreQ {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℚ) : ℚ :=
  max (max (betScoreQ (B.bets 0) x) (betScoreQ (B.bets 1) x))
      (max (betScoreQ (B.bets 2) x) (betScoreQ (B.bets 3) x))

/-- Integer maximum score $M_B(x) \in \mathbb{Z}$ at a grid point $x$. -/
def bettorMaxScore {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℕ) : ℤ :=
  max (max (betScore (B.bets 0) x) (betScore (B.bets 1) x))
      (max (betScore (B.bets 2) x) (betScore (B.bets 3) x))

theorem bettorMaxScoreQ_gridToQ {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℕ) :
    bettorMaxScoreQ B (gridToQ x) = (bettorMaxScore B x : ℚ) := by
  unfold bettorMaxScoreQ bettorMaxScore
  simp only [betScoreQ_gridToQ]
  push_cast
  rfl

theorem betScoreQ_le_bettorMaxScoreQ {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℚ) (k : Fin 4) :
    betScoreQ (B.bets k) x ≤ bettorMaxScoreQ B x := by
  unfold bettorMaxScoreQ
  fin_cases k
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem bettorMaxScoreQ_le_iff {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℚ) (M : ℚ) :
    bettorMaxScoreQ B x ≤ M ↔ ∀ k : Fin 4, betScoreQ (B.bets k) x ≤ M := by
  constructor
  · intro h k; exact le_trans (betScoreQ_le_bettorMaxScoreQ B x k) h
  · intro h
    unfold bettorMaxScoreQ
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem exists_argmax_betScoreQ {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℚ) :
    ∃ k : Fin 4, betScoreQ (B.bets k) x = bettorMaxScoreQ B x := by
  unfold bettorMaxScoreQ
  rcases max_choice (max (betScoreQ (B.bets 0) x) (betScoreQ (B.bets 1) x))
      (max (betScoreQ (B.bets 2) x) (betScoreQ (B.bets 3) x)) with h | h <;> rw [h]
  · rcases max_choice (betScoreQ (B.bets 0) x) (betScoreQ (B.bets 1) x) with h1 | h1
    · exact ⟨0, h1.symm⟩
    · exact ⟨1, h1.symm⟩
  · rcases max_choice (betScoreQ (B.bets 2) x) (betScoreQ (B.bets 3) x) with h2 | h2
    · exact ⟨2, h2.symm⟩
    · exact ⟨3, h2.symm⟩

theorem betScore_le_bettorMaxScore {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℕ) (k : Fin 4) :
    betScore (B.bets k) x ≤ bettorMaxScore B x := by
  have h := betScoreQ_le_bettorMaxScoreQ B (gridToQ x) k
  rw [betScoreQ_gridToQ, bettorMaxScoreQ_gridToQ] at h
  exact_mod_cast h

theorem bettorMaxScore_le_iff {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℕ) (M : ℤ) :
    bettorMaxScore B x ≤ M ↔ ∀ k : Fin 4, betScore (B.bets k) x ≤ M := by
  have h := bettorMaxScoreQ_le_iff B (gridToQ x) (M : ℚ)
  simp only [bettorMaxScoreQ_gridToQ, betScoreQ_gridToQ] at h
  exact_mod_cast h

theorem exists_argmax_betScore {N d D : ℕ} (B : Bettor N d D) (x : Fin d → ℕ) :
    ∃ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x := by
  obtain ⟨k, hk⟩ := exists_argmax_betScoreQ B (gridToQ x)
  rw [betScoreQ_gridToQ, bettorMaxScoreQ_gridToQ] at hk
  exact ⟨k, by exact_mod_cast hk⟩

/-- Single-bet payoff: $+1$ if `v b.coord = b.sign`, else $-1$. -/
def betPayoff {N d : ℕ} (b : Bet N d) (v : Fin d → Sign) : ℤ :=
  if v b.coord = b.sign then 1 else -1

/-- Bettor payoff on grid point $x$ under threshold $\tau$ and feedback $v \in \{+, -\}^d$:
- Let $M = M_B(x)$ and $P(B) = \{k \in \text{Fin } 4 : s_{B_k}(x) = M\}$.
- Let $L = \min_{k \in P(B)} \text{betPayoff}(B_k, v) \in \{-1, +1\}$ (so $L = +1$ iff every
  maximizing bet agrees with $v$).
- Payoff is $L$ if $M > \tau$; $\min(L, 0)$ if $M = \tau$; and $0$ if $M < \tau$. -/
def bettorPayoff {N d D : ℕ} (B : Bettor N d D) (τ : ℤ) (x : Fin d → ℕ) (v : Fin d → Sign) : ℤ :=
  let M := bettorMaxScore B x
  let allAgree : Bool :=
    decide (∀ k : Fin 4, betScore (B.bets k) x = M → v (B.bets k).coord = (B.bets k).sign)
  if M > τ then
    if allAgree then 1 else -1
  else if M = τ then
    if allAgree then 0 else -1
  else
    0

theorem bettorPayoff_abs_le_one {N d D : ℕ} (B : Bettor N d D) (τ : ℤ) (x : Fin d → ℕ)
    (v : Fin d → Sign) :
    -1 ≤ bettorPayoff B τ x v ∧ bettorPayoff B τ x v ≤ 1 := by
  unfold bettorPayoff
  dsimp only
  split_ifs <;> omega

/-- Individual bettor potential $U_B(\tau, x) = \max(0, M_B(x) - \tau)$ over $\mathbb{Q}^d$. -/
def bettorPotentialQ {N d D : ℕ} (B : Bettor N d D) (τ : ℤ) (x : Fin d → ℚ) : ℚ :=
  max 0 (bettorMaxScoreQ B x - (τ : ℚ))

/-- Aggregate potential $\Phi(x) = \sum_{B \in \mathcal{B}} w_B U_B(\tau_B, x)$ over $\mathbb{Q}^d$. -/
def PhiQ {N d D : ℕ} (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (x : Fin d → ℚ) : ℚ :=
  ∑ B : Bettor N d D, w B * bettorPotentialQ B (τ B) x

/-- Continuous box $[1, N]^d \cap \mathbb{Q}^d$. -/
def InBoxQ (N d : ℕ) (x : Fin d → ℚ) : Prop :=
  ∀ i : Fin d, (1 : ℚ) ≤ x i ∧ x i ≤ (N : ℚ)

theorem gridToQ_mem_inBoxQ {N d : ℕ} {x : Fin d → ℕ} (hx : InGrid N d x) :
    InBoxQ N d (gridToQ x) := by
  intro i
  obtain ⟨h1, h2⟩ := hx i
  unfold gridToQ
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A grid point $x \in G_{N, d}$ is **balanced** for weights $w$ and thresholds $\tau$ if
$\sum_{B \in \mathcal{B}} w_B \cdot \text{payoff}(B, \tau_B, x, v) \le 0$ for every $v \in \{+, -\}^d$. -/
def IsBalanced {N d D : ℕ} (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (x : Fin d → ℕ) : Prop :=
  ∀ v : Fin d → Sign, ∑ B : Bettor N d D, w B * (bettorPayoff B (τ B) x v : ℚ) ≤ 0

/-! ## 3. Lemma 3.1 (Part A): Continuous-Box Minimizer in $G_{N, d}$ is Balanced -/

/-- Half-step perturbation $x' \in [1, N]^d \cap \mathbb{Q}^d$ of an integer point $x \in G_{N, d}$
in direction $v \in \{+, -\}^d$, clamped at the box boundary $[1, N]^d$. -/
def halfStepQ {d : ℕ} (N : ℕ) (x : Fin d → ℕ) (v : Fin d → Sign) : Fin d → ℚ :=
  fun i =>
    if v i then
      if x i < N then (x i : ℚ) + (1 / 2 : ℚ) else (x i : ℚ)
    else
      if 1 < x i then (x i : ℚ) - (1 / 2 : ℚ) else (x i : ℚ)

theorem halfStepQ_mem_inBoxQ {N d : ℕ} {x : Fin d → ℕ} (hx : InGrid N d x) (v : Fin d → Sign) :
    InBoxQ N d (halfStepQ N x v) := by
  intro i
  obtain ⟨h1, h2⟩ := hx i
  unfold halfStepQ
  split_ifs with hv hlt hgt
  · have hlt' : (x i : ℚ) + 1 ≤ (N : ℚ) := by exact_mod_cast hlt
    have h1' : (1 : ℚ) ≤ (x i : ℚ) := by exact_mod_cast h1
    constructor <;> linarith
  · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have hgt' : (2 : ℚ) ≤ (x i : ℚ) := by exact_mod_cast hgt
    have h2' : (x i : ℚ) ≤ (N : ℚ) := by exact_mod_cast h2
    constructor <;> linarith
  · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem betScoreQ_halfStepQ_le {N d : ℕ} (b : Bet N d) (x : Fin d → ℕ) (v : Fin d → Sign) :
    betScoreQ b (halfStepQ N x v) ≤ (betScore b x : ℚ) + (1 / 2 : ℚ) := by
  unfold betScoreQ betScore halfStepQ
  cases hb : b.sign <;> cases hv : v b.coord <;> simp only [hb, hv, Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> push_cast <;> linarith
  · split_ifs <;> push_cast <;> linarith
  · split_ifs <;> push_cast <;> linarith
  · split_ifs <;> push_cast <;> linarith

theorem betScoreQ_halfStepQ_agree_eq {N d : ℕ} (b : Bet N d) (x : Fin d → ℕ) (v : Fin d → Sign)
    (hagree : v b.coord = b.sign) (hpos : 1 ≤ betScore b x) :
    betScoreQ b (halfStepQ N x v) = (betScore b x : ℚ) - (1 / 2 : ℚ) := by
  have ha2 : 2 ≤ b.evenVal := b.evenVal_ge_two
  have haN : b.evenVal ≤ N := b.evenVal_le_N
  unfold betScoreQ betScore halfStepQ at *
  cases hb : b.sign
  · rw [hb] at hagree hpos
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
    rw [hagree]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hgt : 1 < x b.coord := by omega
    rw [if_pos hgt]
    push_cast
    ring
  · rw [hb] at hagree hpos
    simp only [hb, ↓reduceIte] at hpos ⊢
    rw [hagree]
    simp only [↓reduceIte]
    have hlt : x b.coord < N := by omega
    rw [if_pos hlt]
    push_cast
    ring

/-- Key per-bettor inequality for Lemma 3.1:
$U_B(\tau, x') \le U_B(\tau, x) - \frac{1}{2} \cdot \text{payoff}(B, \tau, x, v)$
for every bettor $B$ with $\tau \ge 1$. -/
theorem bettorPotentialQ_halfStepQ_le {N d D : ℕ} (B : Bettor N d D) (τ : ℤ) (hτ : 1 ≤ τ)
    (x : Fin d → ℕ) (v : Fin d → Sign) :
    bettorPotentialQ B τ (halfStepQ N x v) ≤
      bettorPotentialQ B τ (gridToQ x) - (1 / 2 : ℚ) * (bettorPayoff B τ x v : ℚ) := by
  set M := bettorMaxScore B x
  have hM_le_half : bettorMaxScoreQ B (halfStepQ N x v) ≤ (M : ℚ) + (1 / 2 : ℚ) := by
    rw [bettorMaxScoreQ_le_iff]
    intro k
    have hk1 := betScoreQ_halfStepQ_le (B.bets k) x v
    have hk2 : (betScore (B.bets k) x : ℚ) ≤ (M : ℚ) := by
      exact_mod_cast betScore_le_bettorMaxScore B x k
    linarith
  unfold bettorPotentialQ bettorPayoff
  dsimp only
  rw [bettorMaxScoreQ_gridToQ]
  by_cases hgt : M > τ
  · rw [if_pos hgt]
    have hMτ : (τ : ℚ) < (M : ℚ) := by exact_mod_cast hgt
    have hRHS : max (0 : ℚ) ((M : ℚ) - (τ : ℚ)) = (M : ℚ) - (τ : ℚ) := max_eq_right (by linarith)
    rw [hRHS]
    by_cases hall : ∀ k : Fin 4, betScore (B.bets k) x = M → v (B.bets k).coord = (B.bets k).sign
    · rw [decide_eq_true hall, if_pos rfl]
      have hM_drop : bettorMaxScoreQ B (halfStepQ N x v) ≤ (M : ℚ) - (1 / 2 : ℚ) := by
        rw [bettorMaxScoreQ_le_iff]
        intro k
        have hle := betScore_le_bettorMaxScore B x k
        by_cases heq : betScore (B.bets k) x = M
        · have hagree := hall k heq
          have hpos : 1 ≤ betScore (B.bets k) x := by omega
          rw [betScoreQ_halfStepQ_agree_eq (B.bets k) x v hagree hpos, heq]
        · have hlt : betScore (B.bets k) x ≤ M - 1 := by omega
          have h1 := betScoreQ_halfStepQ_le (B.bets k) x v
          have h2 : (betScore (B.bets k) x : ℚ) ≤ (M : ℚ) - 1 := by exact_mod_cast hlt
          linarith
      have hM1 : (τ : ℚ) + 1 ≤ (M : ℚ) := by exact_mod_cast (show τ + 1 ≤ M by omega)
      apply max_le
      · push_cast; linarith
      · push_cast; linarith
    · rw [decide_eq_false hall, if_neg Bool.false_ne_true]
      apply max_le
      · push_cast; linarith
      · push_cast; linarith
  · rw [if_neg hgt]
    by_cases heq : M = τ
    · rw [if_pos heq]
      have hMτ : (M : ℚ) = (τ : ℚ) := by exact_mod_cast heq
      rw [hMτ, sub_self, max_self]
      by_cases hall : ∀ k : Fin 4, betScore (B.bets k) x = M → v (B.bets k).coord = (B.bets k).sign
      · rw [decide_eq_true hall, if_pos rfl]
        have hM_drop : bettorMaxScoreQ B (halfStepQ N x v) ≤ (M : ℚ) - (1 / 2 : ℚ) := by
          rw [bettorMaxScoreQ_le_iff]
          intro k
          have hle := betScore_le_bettorMaxScore B x k
          by_cases heqk : betScore (B.bets k) x = M
          · have hagree := hall k heqk
            have hpos : 1 ≤ betScore (B.bets k) x := by omega
            rw [betScoreQ_halfStepQ_agree_eq (B.bets k) x v hagree hpos, heqk]
          · have hlt : betScore (B.bets k) x ≤ M - 1 := by omega
            have h1 := betScoreQ_halfStepQ_le (B.bets k) x v
            have h2 : (betScore (B.bets k) x : ℚ) ≤ (M : ℚ) - 1 := by exact_mod_cast hlt
            linarith
        apply max_le
        · push_cast; linarith
        · push_cast; linarith
      · rw [decide_eq_false hall, if_neg Bool.false_ne_true]
        apply max_le
        · push_cast; linarith
        · push_cast; linarith
    · rw [if_neg heq]
      have hlt : M ≤ τ - 1 := by omega
      have hltQ : (M : ℚ) ≤ (τ : ℚ) - 1 := by exact_mod_cast hlt
      have hRHS : max (0 : ℚ) ((M : ℚ) - (τ : ℚ)) = 0 := max_eq_left (by linarith)
      rw [hRHS]
      apply max_le
      · push_cast; linarith
      · push_cast; linarith

/-- **Lemma 3.1 (Box-Minimizer Form)**:
If $x \in G_{N, d}$ minimizes `PhiQ w τ` over $[1, N]^d \cap \mathbb{Q}^d$ (with $w_B \ge 0$ and
$\tau_B \ge 1$ for all $B$), then $x$ is balanced. -/
theorem box_minimizer_of_PhiQ_isBalanced {N d D : ℕ}
    (w : Bettor N d D → ℚ) (hw : ∀ B, 0 ≤ w B)
    (τ : Bettor N d D → ℤ) (hτ : ∀ B, 1 ≤ τ B)
    (x : Fin d → ℕ) (hx : InGrid N d x)
    (hmin : ∀ y : Fin d → ℚ, InBoxQ N d y → PhiQ w τ (gridToQ x) ≤ PhiQ w τ y) :
    IsBalanced w τ x := by
  intro v
  have hy : InBoxQ N d (halfStepQ N x v) := halfStepQ_mem_inBoxQ hx v
  have hle := hmin (halfStepQ N x v) hy
  have hsum : PhiQ w τ (halfStepQ N x v) ≤
      PhiQ w τ (gridToQ x) - (1 / 2 : ℚ) * ∑ B : Bettor N d D, w B * (bettorPayoff B (τ B) x v : ℚ) := by
    unfold PhiQ
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro B _
    have hB := bettorPotentialQ_halfStepQ_le B (τ B) (hτ B) x v
    have hmul := mul_le_mul_of_nonneg_left hB (hw B)
    linarith
  linarith

/-! ## 4. Exact Even-Parity Threshold Rounding: $\min_{G_{N,d}} \Phi = \inf_{[1,N]^d} \Phi$ -/

/-- Parity-aligned threshold rounding of a single coordinate $u \in [1, N] \cap \mathbb{Q}$ at
threshold $t \in [0, 1) \cap \mathbb{Q}$.
Write $m = \lfloor u \rfloor$ and $f = u - m \in [0, 1)$:
- If $m$ is even, return $m + 1$ (odd) when $t < f$, else $m$ (even).
- If $m$ is odd, return $m$ (odd) when $t < 1 - f$, else $m + 1$ (even). -/
def roundCoordAt (u t : ℚ) : ℕ :=
  let m : ℕ := ⌊u⌋₊
  let f : ℚ := u - (m : ℚ)
  if Even m then
    if t < f then m + 1 else m
  else
    if t < 1 - f then m else m + 1

/-- Coordinate-wise parity-aligned threshold rounding $z(t) \in G_{N, d}$ of $u \in [1, N]^d \cap \mathbb{Q}^d$. -/
def roundGridAt {d : ℕ} (u : Fin d → ℚ) (t : ℚ) : Fin d → ℕ :=
  fun i => roundCoordAt (u i) t

theorem roundGridAt_mem_inGrid {N d : ℕ} {u : Fin d → ℚ} (hu : InBoxQ N d u)
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    InGrid N d (roundGridAt u t) := by
  intro i
  obtain ⟨h1, hN⟩ := hu i
  unfold roundGridAt roundCoordAt
  dsimp only
  have hm1 : 1 ≤ ⌊u i⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hmN : ⌊u i⌋₊ ≤ N := Nat.floor_le_of_le (by exact_mod_cast hN)
  have hf0 : 0 ≤ u i - (⌊u i⌋₊ : ℚ) := sub_nonneg.mpr (Nat.floor_le (by linarith))
  have hf1 : u i - (⌊u i⌋₊ : ℚ) < 1 := by
    have := Nat.lt_floor_add_one (u i)
    linarith
  split_ifs with heven htf htf2
  · constructor
    · omega
    · by_contra hgt
      have hm_eq : ⌊u i⌋₊ = N := by omega
      rw [hm_eq] at htf
      linarith
  · exact ⟨hm1, hmN⟩
  · exact ⟨hm1, hmN⟩
  · constructor
    · omega
    · by_contra hgt
      have hm_eq : ⌊u i⌋₊ = N := by omega
      rw [hm_eq] at htf2
      linarith

/-- The exact indicator representation of `betScore b (roundGridAt u t)` in terms of
$k = \lfloor s_b(u) \rfloor \in \mathbb{Z}$ and $r = s_b(u) - k \in [0, 1)$:
- if `Even k`: `betScore b (roundGridAt u t) = k + (if t < r then 1 else 0)`;
- if `¬ Even k`: `betScore b (roundGridAt u t) = k + (if 1 - r ≤ t then 1 else 0)`. -/
theorem betScore_roundGridAt_eq {N d : ℕ} (b : Bet N d) (u : Fin d → ℚ) (hu : 0 ≤ u b.coord)
    (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let k : ℤ := ⌊betScoreQ b u⌋
    let r : ℚ := betScoreQ b u - (k : ℚ)
    betScore b (roundGridAt u t) =
      if Even k then
        k + (if t < r then 1 else 0)
      else
        k + (if 1 - r ≤ t then 1 else 0) := by
  dsimp only
  set m : ℕ := ⌊u b.coord⌋₊
  set f : ℚ := u b.coord - (m : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le hu)
  have hf1 : f < 1 := by
    have := Nat.lt_floor_add_one (u b.coord)
    linarith
  have hu_eq : u b.coord = (m : ℚ) + f := by linarith
  have ha_even : Even (b.evenVal : ℤ) := by
    obtain ⟨c, hc⟩ := b.evenVal_even
    exact ⟨(c : ℤ), by exact_mod_cast hc⟩
  unfold betScore betScoreQ roundGridAt roundCoordAt
  dsimp only
  cases hb : b.sign
  · -- b.sign = false: s_b(u) = u_i - a = (m - a) + f
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hfloor : ⌊u b.coord - (b.evenVal : ℚ)⌋ = (m : ℤ) - (b.evenVal : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfloor]
    have hr : u b.coord - (b.evenVal : ℚ) - (((m : ℤ) - (b.evenVal : ℤ) : ℤ) : ℚ) = f := by
      push_cast; linarith
    rw [hr]
    by_cases hm : Even m
    · have hk : Even ((m : ℤ) - (b.evenVal : ℤ)) := by
        obtain ⟨c1, hc1⟩ := hm
        obtain ⟨c2, hc2⟩ := ha_even
        exact ⟨(c1 : ℤ) - c2, by omega⟩
      rw [if_pos hm, if_pos hk]
      split_ifs <;> push_cast <;> omega
    · have hk : ¬ Even ((m : ℤ) - (b.evenVal : ℤ)) := by
        intro ⟨c, hc⟩
        obtain ⟨c2, hc2⟩ := ha_even
        apply hm
        refine ⟨(c + c2).toNat, ?_⟩
        omega
      rw [if_neg hm, if_neg hk]
      by_cases htf : t < 1 - f
      · rw [if_pos htf, if_neg (not_le.mpr htf)]; omega
      · rw [if_neg htf, if_pos (not_lt.mp htf)]; push_cast; omega
  · -- b.sign = true: s_b(u) = a - u_i = (a - m) - f
    simp only [hb, ↓reduceIte]
    by_cases hfzero : f = 0
    · -- Exact integer u_i = m
      have hu_m : u b.coord = (m : ℚ) := by linarith
      have hfloor : ⌊(b.evenVal : ℚ) - u b.coord⌋ = (b.evenVal : ℤ) - (m : ℤ) := by
        rw [hu_m, Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfloor]
      have hr : (b.evenVal : ℚ) - u b.coord - (((b.evenVal : ℤ) - (m : ℤ) : ℤ) : ℚ) = 0 := by
        rw [hu_m]; push_cast; ring
      rw [hr, hu_m]
      simp only [Nat.floor_natCast, sub_self]
      have hnot1 : ¬ (t < 0) := not_lt.mpr ht0
      have hnot2 : ¬ (1 - (0 : ℚ) ≤ t) := by linarith
      have hlt1 : t < 1 - (0 : ℚ) := by linarith
      by_cases hm : Even m
      · have hk : Even ((b.evenVal : ℤ) - (m : ℤ)) := by
          obtain ⟨c1, hc1⟩ := ha_even
          obtain ⟨c2, hc2⟩ := hm
          exact ⟨c1 - (c2 : ℤ), by omega⟩
        rw [if_pos hm, if_pos hk, if_neg hnot1, if_neg hnot1]; omega
      · have hk : ¬ Even ((b.evenVal : ℤ) - (m : ℤ)) := by
          intro ⟨c, hc⟩
          obtain ⟨c1, hc1⟩ := ha_even
          apply hm
          refine ⟨(c1 - c).toNat, ?_⟩
          omega
        rw [if_neg hm, if_neg hk, if_pos hlt1, if_neg hnot2]; omega
    · -- Fractional f ∈ (0, 1)
      have hfpos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hfzero)
      have hfloor : ⌊(b.evenVal : ℚ) - u b.coord⌋ = (b.evenVal : ℤ) - (m : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [hfloor]
      have hr : (b.evenVal : ℚ) - u b.coord -
          (((b.evenVal : ℤ) - (m : ℤ) - 1 : ℤ) : ℚ) = 1 - f := by
        push_cast; linarith
      rw [hr]
      by_cases hm : Even m
      · have hk : ¬ Even ((b.evenVal : ℤ) - (m : ℤ) - 1) := by
          intro ⟨c, hc⟩
          obtain ⟨c1, hc1⟩ := ha_even
          obtain ⟨c2, hc2⟩ := hm
          omega
        rw [if_pos hm, if_neg hk]
        have h1mr : 1 - (1 - f) = f := by ring
        rw [h1mr]
        by_cases htf : t < f
        · rw [if_pos htf, if_neg (not_le.mpr htf)]; push_cast; omega
        · rw [if_neg htf, if_pos (not_lt.mp htf)]; push_cast; omega
      · have hk : Even ((b.evenVal : ℤ) - (m : ℤ) - 1) := by
          obtain ⟨c1, hc1⟩ := ha_even
          have hodd : Odd m := Nat.not_even_iff_odd.mp hm
          obtain ⟨c2, hc2⟩ := hodd
          exact ⟨c1 - (c2 : ℤ) - 1, by omega⟩
        rw [if_neg hm, if_pos hk]
        split_ifs <;> push_cast <;> omega

/-- Comonotonicity of even-anchor bet scores under parity-aligned threshold rounding:
if $s_{b_1}(u) \le s_{b_2}(u)$, then $s_{b_1}(z(t)) \le s_{b_2}(z(t))$ for every $t \in [0, 1)$. -/
theorem betScore_roundGridAt_mono {N d : ℕ} (b1 b2 : Bet N d) (u : Fin d → ℚ)
    (hu : ∀ i, 0 ≤ u i) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hle : betScoreQ b1 u ≤ betScoreQ b2 u) :
    betScore b1 (roundGridAt u t) ≤ betScore b2 (roundGridAt u t) := by
  rw [betScore_roundGridAt_eq b1 u (hu b1.coord) t ht0 ht1,
      betScore_roundGridAt_eq b2 u (hu b2.coord) t ht0 ht1]
  set k1 : ℤ := ⌊betScoreQ b1 u⌋
  set k2 : ℤ := ⌊betScoreQ b2 u⌋
  set r1 : ℚ := betScoreQ b1 u - (k1 : ℚ)
  set r2 : ℚ := betScoreQ b2 u - (k2 : ℚ)
  have hk_le : k1 ≤ k2 := Int.floor_mono hle
  by_cases hlt : k1 < k2
  · split_ifs <;> omega
  · have hkeq : k1 = k2 := le_antisymm hk_le (not_lt.mp hlt)
    have hr_le : r1 ≤ r2 := by
      show betScoreQ b1 u - (k1 : ℚ) ≤ betScoreQ b2 u - (k2 : ℚ)
      rw [hkeq]; linarith
    rw [hkeq]
    by_cases hev : Even k2
    · rw [if_pos hev, if_pos hev]
      split_ifs with h1 h2
      · omega
      · linarith
      · omega
      · omega
    · rw [if_neg hev, if_neg hev]
      split_ifs with h1 h2
      · omega
      · linarith
      · omega
      · omega

/-- Exact per-bettor potential formula at $z(t)$:
for every $B$, writing $k = \lfloor U_B(\tau, u) \rfloor$ and $r = U_B(\tau, u) - k \in [0, 1)$,
the rounded potential $U_B(\tau, z(t))$ is a 1-step indicator with exact integral $U_B(\tau, u)$! -/
theorem bettorPotentialQ_roundGridAt_eq {N d D : ℕ} (B : Bettor N d D) (τ : ℤ)
    (u : Fin d → ℚ) (hu : ∀ i, 0 ≤ u i) (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    let M := bettorMaxScoreQ B u
    let k : ℤ := ⌊M⌋
    let r : ℚ := M - (k : ℚ)
    bettorPotentialQ B τ (gridToQ (roundGridAt u t)) =
      if M ≤ (τ : ℚ) then
        0
      else if Even k then
        ((k - τ : ℤ) : ℚ) + (if t < r then 1 else 0)
      else
        ((k - τ : ℤ) : ℚ) + (if 1 - r ≤ t then 1 else 0) := by
  dsimp only
  obtain ⟨kStar, hkStar⟩ := exists_argmax_betScoreQ B u
  have hmax_eq : bettorMaxScore B (roundGridAt u t) = betScore (B.bets kStar) (roundGridAt u t) := by
    apply le_antisymm
    · rw [bettorMaxScore_le_iff]
      intro j
      apply betScore_roundGridAt_mono (B.bets j) (B.bets kStar) u hu t ht0 ht1
      rw [hkStar]
      exact betScoreQ_le_bettorMaxScoreQ B u j
    · exact betScore_le_bettorMaxScore B (roundGridAt u t) kStar
  unfold bettorPotentialQ
  rw [bettorMaxScoreQ_gridToQ, hmax_eq,
      betScore_roundGridAt_eq (B.bets kStar) u (hu (B.bets kStar).coord) t ht0 ht1, hkStar]
  set M := bettorMaxScoreQ B u
  set k : ℤ := ⌊M⌋
  set r : ℚ := M - (k : ℚ)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le M)
  have hr1 : r < 1 := by
    have := Int.lt_floor_add_one M
    linarith
  by_cases hle : M ≤ (τ : ℚ)
  · rw [if_pos hle]
    have hk_le : k ≤ τ := Int.floor_le_iff.mpr (by linarith)
    by_cases hkeq : k = τ
    · have hr0' : r = 0 := by
        have hM_ge : (τ : ℚ) ≤ M := by rw [← hkeq]; exact Int.floor_le M
        have hr_def : r = M - (k : ℚ) := rfl
        rw [hkeq] at hr_def
        linarith
      rw [hkeq, hr0']
      have hnot1 : ¬ (t < 0) := not_lt.mpr ht0
      have hnot2 : ¬ (1 - (0 : ℚ) ≤ t) := by linarith
      split_ifs <;> simp_all
    · have hk_lt : k ≤ τ - 1 := by omega
      have hk_ltQ : (k : ℚ) ≤ (τ : ℚ) - 1 := by exact_mod_cast hk_lt
      apply max_eq_left
      split_ifs <;> push_cast <;> linarith
  · rw [if_neg hle]
    have hgt : (τ : ℚ) < M := not_le.mp hle
    have hk_ge : τ ≤ k := Int.le_floor.mpr (le_of_lt hgt)
    have hk_geQ : (τ : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk_ge
    split_ifs <;> (
      rw [max_eq_right]
      · push_cast; ring
      · push_cast; linarith)

/-- Breakpoint threshold $p_i \in [0, 1]$ for coordinate $i$ of $u \in \mathbb{Q}^d$:
$f_i$ if $\lfloor u_i \rfloor$ is even, and $1 - f_i$ if $\lfloor u_i \rfloor$ is odd. -/
def coordBreakpoint (u : ℚ) : ℚ :=
  let m : ℕ := ⌊u⌋₊
  let f : ℚ := u - (m : ℚ)
  if Even m then f else 1 - f

theorem coordBreakpoint_mem (u : ℚ) (hu : 0 ≤ u) :
    0 ≤ coordBreakpoint u ∧ coordBreakpoint u ≤ 1 := by
  unfold coordBreakpoint
  dsimp only
  have hf0 : 0 ≤ u - (⌊u⌋₊ : ℚ) := sub_nonneg.mpr (Nat.floor_le hu)
  have hf1 : u - (⌊u⌋₊ : ℚ) < 1 := by
    have := Nat.lt_floor_add_one u
    linarith
  split_ifs <;> constructor <;> linarith

/-- The sorted list of breakpoints in $[0, 1]$ for $u \in [1, N]^d \cap \mathbb{Q}^d$:
includes $0$, $1$, and `coordBreakpoint (u i)` for all $i \in \text{Fin } d$. -/
def sortedBreakpoints {d : ℕ} (u : Fin d → ℚ) : List ℚ :=
  (([0, 1] ++ (List.finRange d).map (fun i => coordBreakpoint (u i))).mergeSort (· ≤ ·))

/-- Evaluate a step function `g : ℚ → ℚ` over the intervals `[a, b)` of a sorted list `L`
by taking the midpoint `(a + b) / 2` weighted by `b - a`. -/
def stepIntegral (g : ℚ → ℚ) : List ℚ → ℚ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) * g ((a + b) / 2) + stepIntegral g (b :: rest)

theorem stepIntegral_add (g1 g2 : ℚ → ℚ) (L : List ℚ) :
    stepIntegral (fun t => g1 t + g2 t) L = stepIntegral g1 L + stepIntegral g2 L := by
  match L with
  | [] => simp [stepIntegral]
  | [_] => simp [stepIntegral]
  | a :: b :: rest =>
    simp only [stepIntegral, stepIntegral_add g1 g2 (b :: rest)]
    ring

theorem stepIntegral_mul_const (c : ℚ) (g : ℚ → ℚ) (L : List ℚ) :
    stepIntegral (fun t => c * g t) L = c * stepIntegral g L := by
  match L with
  | [] => simp [stepIntegral]
  | [_] => simp [stepIntegral]
  | a :: b :: rest =>
    simp only [stepIntegral, stepIntegral_mul_const c g (b :: rest)]
    ring

theorem stepIntegral_const (c : ℚ) (a : ℚ) (L : List ℚ) :
    stepIntegral (fun _ => c) (a :: L) = c * ((a :: L).getLast (List.cons_ne_nil a L) - a) := by
  induction L generalizing a with
  | nil => simp [stepIntegral]
  | cons b rest ih =>
    simp only [stepIntegral, ih b, List.getLast_cons (List.cons_ne_nil b rest)]
    ring

theorem stepIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ → ℚ) (L : List ℚ) :
    stepIntegral (fun t => ∑ i ∈ s, f i t) L = ∑ i ∈ s, stepIntegral (f i) L := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    match L with
    | [] => rfl
    | [_] => rfl
    | a :: b :: rest =>
      have h := stepIntegral_const 0 a (b :: rest)
      simpa using h
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [stepIntegral_add, ih]

/-- For a sorted list `a :: L` containing `r` with `a ≤ r ≤ last`, the step integral of
`t ↦ if t < r then 1 else 0` equals `r - a`. -/
theorem stepIntegral_ind_lt (r : ℚ) :
    ∀ (a : ℚ) (L : List ℚ),
      (a :: L).Pairwise (· ≤ ·) → r ∈ (a :: L) →
      stepIntegral (fun t => if t < r then (1 : ℚ) else 0) (a :: L) = r - a
  | a, [], _, hr => by
    simp only [List.mem_singleton] at hr
    simp [stepIntegral, hr]
  | a, b :: rest, hpair, hr => by
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hrest : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    simp only [stepIntegral]
    by_cases har : r = a
    · subst har
      have hmid : ¬ ((r + b) / 2 < r) := by linarith
      rw [if_neg hmid]
      -- Since r ≤ b ≤ all elements of b :: rest, every subsequent midpoint is ≥ b ≥ r
      have hzero : ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) → r ≤ x →
          stepIntegral (fun t => if t < r then (1 : ℚ) else 0) (x :: M) = 0 := by
        intro x M
        induction M generalizing x with
        | nil => intros; simp [stepIntegral]
        | cons y N ih =>
          intro hp hrx
          have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
          have hmid' : ¬ ((x + y) / 2 < r) := by linarith
          simp only [stepIntegral, if_neg hmid', ih y (List.pairwise_cons.mp hp).2 (le_trans hrx hxy)]
          ring
      rw [hzero b rest hrest hab]
      ring
    · have hr_rest : r ∈ b :: rest := by
        rcases List.mem_cons.mp hr with rfl | h
        · exact absurd rfl har
        · exact h
      have hrb : b ≤ r := by
        rcases List.mem_cons.mp hr_rest with rfl | h
        · exact le_refl _
        · exact (List.pairwise_cons.mp hrest).1 r h
      have ih := stepIntegral_ind_lt r b rest hrest hr_rest
      rw [ih]
      by_cases hlt : a < b
      · have hmid : (a + b) / 2 < r := by linarith
        rw [if_pos hmid]; ring
      · have heq : a = b := le_antisymm hab (not_lt.mp hlt)
        rw [heq]; ring

/-- For a sorted list `a :: L` containing `c` with `a ≤ c ≤ last`, the step integral of
`t ↦ if c ≤ t then 1 else 0` equals `last - c`. -/
theorem stepIntegral_ind_ge (c : ℚ) :
    ∀ (a : ℚ) (L : List ℚ),
      (a :: L).Pairwise (· ≤ ·) → c ∈ (a :: L) →
      stepIntegral (fun t => if c ≤ t then (1 : ℚ) else 0) (a :: L) =
        (a :: L).getLast (List.cons_ne_nil a L) - c := by
  intro a L hpair hc
  have hsum : stepIntegral (fun t => (if t < c then (1 : ℚ) else 0) + (if c ≤ t then (1 : ℚ) else 0)) (a :: L) =
      stepIntegral (fun _ => (1 : ℚ)) (a :: L) := by
    congr 1; funext t; split_ifs with h1 h2 <;> linarith
  rw [stepIntegral_add, stepIntegral_ind_lt c a L hpair hc, stepIntegral_const] at hsum
  linarith

/-- If a sorted list `L` has `0` as head and `1` as last element, and `g` is bounded below by `m`
at every midpoint `(a + b)/2` of non-degenerate intervals `a < b` in `L`, then
`m ≤ stepIntegral g L`. Contrapositively, some midpoint `t ∈ [0, 1)` of a non-degenerate
interval in `L` satisfies `g t ≤ stepIntegral g L`! -/
theorem exists_midpoint_le_stepIntegral (g : ℚ → ℚ) :
    ∀ (a : ℚ) (L : List ℚ),
      (a :: L).Pairwise (· ≤ ·) →
      a < (a :: L).getLast (List.cons_ne_nil a L) →
      ∃ t : ℚ, a ≤ t ∧ t < (a :: L).getLast (List.cons_ne_nil a L) ∧
        ((a :: L).getLast (List.cons_ne_nil a L) - a) * g t ≤ stepIntegral g (a :: L)
  | a, [], _, hlt => by simp at hlt
  | a, [b], hpair, hlt => by
    simp only [List.getLast_cons_cons, List.getLast_singleton, stepIntegral] at hlt ⊢
    refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
    linarith
  | a, b :: c :: rest, hpair, hlt => by
    have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
    have hrest : (b :: c :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
    have hlast_eq : (a :: b :: c :: rest).getLast (List.cons_ne_nil a (b :: c :: rest)) =
        (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest)) := rfl
    rw [hlast_eq] at hlt ⊢
    set last := (b :: c :: rest).getLast (List.cons_ne_nil b (c :: rest))
    have hbl : b ≤ last := by
      have hmem : last ∈ b :: c :: rest := List.getLast_mem (List.cons_ne_nil b (c :: rest))
      rcases List.mem_cons.mp hmem with h | h
      · exact le_of_eq h.symm
      · exact (List.pairwise_cons.mp hrest).1 last h
    have hstep_split : stepIntegral g (a :: b :: c :: rest) =
        (b - a) * g ((a + b) / 2) + stepIntegral g (b :: c :: rest) := rfl
    by_cases hbl_lt : b < last
    · obtain ⟨t2, ht2a, ht2b, ht2⟩ := exists_midpoint_le_stepIntegral g b (c :: rest) hrest hbl_lt
      by_cases hab_lt : a < b
      · by_cases hcmp : g ((a + b) / 2) ≤ g t2
        · refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
          rw [hstep_split]
          have h1 : (last - b) * g ((a + b) / 2) ≤ (last - b) * g t2 :=
            mul_le_mul_of_nonneg_left hcmp (by linarith)
          linarith
        · refine ⟨t2, by linarith, ht2b, ?_⟩
          rw [hstep_split]
          have h1 : (b - a) * g t2 ≤ (b - a) * g ((a + b) / 2) :=
            mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hcmp)) (by linarith)
          linarith
      · have hab_eq : a = b := le_antisymm hab (not_lt.mp hab_lt)
        refine ⟨t2, by linarith, ht2b, ?_⟩
        rw [hstep_split, hab_eq]
        linarith
    · have hbl_eq : b = last := le_antisymm hbl (not_lt.mp hbl_lt)
      have hab_lt : a < b := by linarith
      refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
      rw [hstep_split]
      have hrest_zero : ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) →
          (x :: M).getLast (List.cons_ne_nil x M) = x → stepIntegral g (x :: M) = 0 := by
        intro x M
        induction M generalizing x with
        | nil => intros; simp [stepIntegral]
        | cons y N ih =>
          intro hp hl
          have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
          have hyl : y ≤ (y :: N).getLast (List.cons_ne_nil y N) := by
            have hm := List.getLast_mem (List.cons_ne_nil y N)
            rcases List.mem_cons.mp hm with h | h
            · exact le_of_eq h.symm
            · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 _ h
          have hxy_eq : x = y := by
            have : (y :: N).getLast (List.cons_ne_nil y N) = x := hl
            linarith
          simp only [stepIntegral, hxy_eq, sub_self, zero_mul, zero_add]
          exact ih y (List.pairwise_cons.mp hp).2 (by simpa [List.getLast_cons (List.cons_ne_nil y N), hxy_eq] using hl)
      rw [hrest_zero b (c :: rest) hrest hbl_eq.symm, hbl_eq]
      linarith

/-- Every bettor's fractional breakpoint (`r` if `Even k`, `1 - r` if `¬ Even k`) appears in
`sortedBreakpoints u`! -/
theorem bettor_breakpoint_mem_sortedBreakpoints {N d D : ℕ} (B : Bettor N d D)
    (u : Fin d → ℚ) (hu : ∀ i, 0 ≤ u i) :
    let M := bettorMaxScoreQ B u
    let k : ℤ := ⌊M⌋
    let r : ℚ := M - (k : ℚ)
    (Even k → r ∈ sortedBreakpoints u) ∧ (¬ Even k → 1 - r ∈ sortedBreakpoints u) := by
  dsimp only
  obtain ⟨kStar, hkStar⟩ := exists_argmax_betScoreQ B u
  set b := B.bets kStar
  set m : ℕ := ⌊u b.coord⌋₊
  set f : ℚ := u b.coord - (m : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Nat.floor_le (hu b.coord))
  have hf1 : f < 1 := by have := Nat.lt_floor_add_one (u b.coord); linarith
  have ha_even : Even (b.evenVal : ℤ) := by
    obtain ⟨c, hc⟩ := b.evenVal_even; exact ⟨(c : ℤ), by exact_mod_cast hc⟩
  have hmem_bp : coordBreakpoint (u b.coord) ∈ sortedBreakpoints u := by
    unfold sortedBreakpoints
    rw [List.mem_mergeSort]
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨b.coord, List.mem_finRange b.coord, rfl⟩
  have hmem_0 : (0 : ℚ) ∈ sortedBreakpoints u := by
    unfold sortedBreakpoints; rw [List.mem_mergeSort]; simp
  have hmem_1 : (1 : ℚ) ∈ sortedBreakpoints u := by
    unfold sortedBreakpoints; rw [List.mem_mergeSort]; simp
  rw [← hkStar]
  unfold betScoreQ
  unfold coordBreakpoint at hmem_bp
  dsimp only at hmem_bp ⊢
  cases hb : b.sign
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hfloor : ⌊u b.coord - (b.evenVal : ℚ)⌋ = (m : ℤ) - (b.evenVal : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [hfloor]
    have hr : u b.coord - (b.evenVal : ℚ) - (((m : ℤ) - (b.evenVal : ℤ) : ℤ) : ℚ) = f := by
      push_cast; linarith
    rw [hr]
    by_cases hm : Even m
    · rw [if_pos hm] at hmem_bp
      have hk : Even ((m : ℤ) - (b.evenVal : ℤ)) := by
        obtain ⟨c1, hc1⟩ := hm; obtain ⟨c2, hc2⟩ := ha_even; exact ⟨(c1 : ℤ) - c2, by omega⟩
      exact ⟨fun _ => hmem_bp, fun h => absurd hk h⟩
    · rw [if_neg hm] at hmem_bp
      have hk : ¬ Even ((m : ℤ) - (b.evenVal : ℤ)) := by
        intro ⟨c, hc⟩; obtain ⟨c2, hc2⟩ := ha_even; apply hm; refine ⟨(c + c2).toNat, ?_⟩; omega
      exact ⟨fun h => absurd h hk, fun _ => hmem_bp⟩
  · simp only [hb, ↓reduceIte]
    by_cases hfzero : f = 0
    · have hu_m : u b.coord = (m : ℚ) := by linarith
      have hfloor : ⌊(b.evenVal : ℚ) - u b.coord⌋ = (b.evenVal : ℤ) - (m : ℤ) := by
        rw [hu_m, Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hfloor]
      have hr : (b.evenVal : ℚ) - u b.coord - (((b.evenVal : ℤ) - (m : ℤ) : ℤ) : ℚ) = 0 := by
        rw [hu_m]; push_cast; ring
      rw [hr]
      exact ⟨fun _ => hmem_0, fun _ => by norm_num; exact hmem_1⟩
    · have hfpos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hfzero)
      have hfloor : ⌊(b.evenVal : ℚ) - u b.coord⌋ = (b.evenVal : ℤ) - (m : ℤ) - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hfloor]
      have hr : (b.evenVal : ℚ) - u b.coord -
          (((b.evenVal : ℤ) - (m : ℤ) - 1 : ℤ) : ℚ) = 1 - f := by
        push_cast; linarith
      rw [hr]
      by_cases hm : Even m
      · rw [if_pos hm] at hmem_bp
        have hk : ¬ Even ((b.evenVal : ℤ) - (m : ℤ) - 1) := by
          intro ⟨c, hc⟩; obtain ⟨c1, hc1⟩ := ha_even; obtain ⟨c2, hc2⟩ := hm; omega
        exact ⟨fun h => absurd h hk, fun _ => by simpa [sub_sub_cancel] using hmem_bp⟩
      · rw [if_neg hm] at hmem_bp
        have hk : Even ((b.evenVal : ℤ) - (m : ℤ) - 1) := by
          obtain ⟨c1, hc1⟩ := ha_even
          obtain ⟨c2, hc2⟩ := Nat.not_even_iff_odd.mp hm
          exact ⟨c1 - (c2 : ℤ) - 1, by omega⟩
        exact ⟨fun _ => hmem_bp, fun h => absurd hk h⟩

/-- **Exact Integral Identity for Parity-Aligned Rounding**:
For any $u \in [1, N]^d \cap \mathbb{Q}^d$, the step integral of `t ↦ PhiQ w τ (gridToQ (roundGridAt u t))`
over `sortedBreakpoints u` equals `PhiQ w τ u`! -/
theorem stepIntegral_PhiQ_roundGridAt {N d D : ℕ}
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (u : Fin d → ℚ) (hu : InBoxQ N d u) :
    stepIntegral (fun t => PhiQ w τ (gridToQ (roundGridAt u t))) (sortedBreakpoints u) =
      PhiQ w τ u := by
  have hu0 : ∀ i, 0 ≤ u i := fun i => by linarith [(hu i).1]
  set L := sortedBreakpoints u
  have hpair : L.Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total a b with h | h
        · simp [h]
        · simp [h])
      ([0, 1] ++ (List.finRange d).map (fun i => coordBreakpoint (u i)))
    exact hp.imp (fun h => of_decide_eq_true h)
  have hmem_all : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    unfold L sortedBreakpoints at hx
    rw [List.mem_mergeSort] at hx
    rcases List.mem_append.mp hx with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> constructor <;> norm_num
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact coordBreakpoint_mem (u i) (hu0 i)
  have hmem0 : (0 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
  have hmem1 : (1 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
  have hne : L ≠ [] := List.ne_nil_of_mem hmem0
  cases hL : L with
  | nil => exact absurd hL hne
  | cons a rest =>
    rw [hL] at hpair hmem_all hmem0 hmem1
    have ha0 : a = 0 := by
      have h1 := (hmem_all a (List.mem_cons_self ..)).1
      have h2 : a ≤ 0 := by
        rcases List.mem_cons.mp hmem0 with h | h
        · exact le_of_eq h.symm
        · exact (List.pairwise_cons.mp hpair).1 0 h
      linarith
    have hlast1 : (a :: rest).getLast (List.cons_ne_nil a rest) = 1 := by
      have hmem_last : (a :: rest).getLast (List.cons_ne_nil a rest) ∈ a :: rest :=
        List.getLast_mem (List.cons_ne_nil a rest)
      have h1 := (hmem_all _ hmem_last).2
      have h2 : 1 ≤ (a :: rest).getLast (List.cons_ne_nil a rest) := by
        -- every element in a sorted list is ≤ getLast
        have hle_last : ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) →
            ∀ y ∈ (x :: M), y ≤ (x :: M).getLast (List.cons_ne_nil x M) := by
          intro x M
          induction M generalizing x with
          | nil =>
            intro _ y hy; simp only [List.mem_singleton] at hy; simp [hy]
          | cons z N ih =>
            intro hp y hy
            rw [List.getLast_cons (List.cons_ne_nil z N)]
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_trans ((List.pairwise_cons.mp hp).1 z (List.mem_cons_self ..))
                (ih z (List.pairwise_cons.mp hp).2 z (List.mem_cons_self ..))
            · exact ih z (List.pairwise_cons.mp hp).2 y hy'
        exact hle_last a rest hpair 1 hmem1
      linarith
    -- Reduce to per-bettor equality via linearity of stepIntegral
    unfold PhiQ
    rw [stepIntegral_sum]
    apply Finset.sum_congr rfl
    intro B _
    rw [stepIntegral_mul_const]
    congr 1
    -- Show stepIntegral (bettorPotentialQ B (τ B) (gridToQ (roundGridAt u ·))) (a :: rest) = bettorPotentialQ B (τ B) u
    have hstep_eq : ∀ (g1 g2 : ℚ → ℚ),
        (∀ t, 0 ≤ t → t < 1 → g1 t = g2 t) →
        ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) →
          (∀ z ∈ (x :: M), 0 ≤ z ∧ z ≤ 1) →
          stepIntegral g1 (x :: M) = stepIntegral g2 (x :: M) := by
      intro g1 g2 hg x M
      induction M generalizing x with
      | nil => intros; simp [stepIntegral]
      | cons y N ih =>
        intro hp hm
        have hxy : x ≤ y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
        have hx0 := (hm x (List.mem_cons_self ..)).1
        have hy1 := (hm y (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        simp only [stepIntegral]
        rw [ih y (List.pairwise_cons.mp hp).2 (fun z hz => hm z (List.mem_cons_of_mem _ hz))]
        by_cases hlt : x < y
        · rw [hg ((x + y) / 2) (by linarith) (by linarith)]
        · have heq : x = y := le_antisymm hxy (not_lt.mp hlt)
          rw [heq]; ring
    set M := bettorMaxScoreQ B u
    set k : ℤ := ⌊M⌋
    set r : ℚ := M - (k : ℚ)
    rw [hstep_eq _ _ (fun t ht0 ht1 => bettorPotentialQ_roundGridAt_eq B (τ B) u hu0 t ht0 ht1) a rest hpair hmem_all]
    unfold bettorPotentialQ
    by_cases hle : M ≤ (τ B : ℚ)
    · have hle' : bettorMaxScoreQ B u ≤ (τ B : ℚ) := hle
      simp only [hle', ↓reduceIte]
      rw [max_eq_left (by linarith)]
      have h := stepIntegral_const 0 a rest
      simpa using h
    · have hle' : ¬ bettorMaxScoreQ B u ≤ (τ B : ℚ) := hle
      simp only [hle', ↓reduceIte]
      rw [max_eq_right (by linarith)]
      have hbp := bettor_breakpoint_mem_sortedBreakpoints B u hu0
      dsimp only at hbp
      rw [show sortedBreakpoints u = a :: rest from hL] at hbp
      by_cases hev : Even k
      · have hev' : Even ⌊bettorMaxScoreQ B u⌋ := hev
        simp only [hev', ↓reduceIte]
        rw [stepIntegral_add, stepIntegral_const, stepIntegral_ind_lt r a rest hpair (hbp.1 hev)]
        rw [hlast1, ha0]
        have : M - (τ B : ℚ) = ((k - τ B : ℤ) : ℚ) + r := by
          show M - (τ B : ℚ) = ((k - τ B : ℤ) : ℚ) + (M - (k : ℚ))
          push_cast; ring
        linarith
      · have hev' : ¬ Even ⌊bettorMaxScoreQ B u⌋ := hev
        simp only [hev', ↓reduceIte]
        rw [stepIntegral_add, stepIntegral_const, stepIntegral_ind_ge (1 - r) a rest hpair (hbp.2 hev)]
        rw [hlast1, ha0]
        have : M - (τ B : ℚ) = ((k - τ B : ℤ) : ℚ) + r := by
          show M - (τ B : ℚ) = ((k - τ B : ℤ) : ℚ) + (M - (k : ℚ))
          push_cast; ring
        linarith

/-- **Exact Integer Grid Rounding Theorem (`exists_grid_le_PhiQ`)**:
For every $u \in [1, N]^d \cap \mathbb{Q}^d$, there exists an integer grid point $x \in G_{N, d}$
with `PhiQ w τ (gridToQ x) ≤ PhiQ w τ u` (in fact, one of the $\le d + 1$ threshold-rounded
points `roundGridAt u t`). -/
theorem exists_grid_le_PhiQ {N d D : ℕ}
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (u : Fin d → ℚ) (hu : InBoxQ N d u) :
    ∃ x : Fin d → ℕ, InGrid N d x ∧ PhiQ w τ (gridToQ x) ≤ PhiQ w τ u := by
  have hu0 : ∀ i, 0 ≤ u i := fun i => by linarith [(hu i).1]
  set L := sortedBreakpoints u
  have hpair : L.Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total a b with h | h
        · simp [h]
        · simp [h])
      ([0, 1] ++ (List.finRange d).map (fun i => coordBreakpoint (u i)))
    exact hp.imp (fun h => of_decide_eq_true h)
  have hmem_all : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    unfold L sortedBreakpoints at hx
    rw [List.mem_mergeSort] at hx
    rcases List.mem_append.mp hx with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> constructor <;> norm_num
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact coordBreakpoint_mem (u i) (hu0 i)
  have hmem0 : (0 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
  have hmem1 : (1 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
  cases hL : L with
  | nil => exact absurd hL (List.ne_nil_of_mem hmem0)
  | cons a rest =>
    rw [hL] at hpair hmem_all hmem0 hmem1
    have ha0 : a = 0 := by
      have h1 := (hmem_all a (List.mem_cons_self ..)).1
      have h2 : a ≤ 0 := by
        rcases List.mem_cons.mp hmem0 with h | h
        · exact le_of_eq h.symm
        · exact (List.pairwise_cons.mp hpair).1 0 h
      linarith
    have hlast1 : (a :: rest).getLast (List.cons_ne_nil a rest) = 1 := by
      have hmem_last := List.getLast_mem (List.cons_ne_nil a rest)
      have h1 := (hmem_all _ hmem_last).2
      have h2 : 1 ≤ (a :: rest).getLast (List.cons_ne_nil a rest) := by
        have hle_last : ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) →
            ∀ y ∈ (x :: M), y ≤ (x :: M).getLast (List.cons_ne_nil x M) := by
          intro x M
          induction M generalizing x with
          | nil => intro _ y hy; simp only [List.mem_singleton] at hy; simp [hy]
          | cons z N ih =>
            intro hp y hy
            rw [List.getLast_cons (List.cons_ne_nil z N)]
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact le_trans ((List.pairwise_cons.mp hp).1 z (List.mem_cons_self ..))
                (ih z (List.pairwise_cons.mp hp).2 z (List.mem_cons_self ..))
            · exact ih z (List.pairwise_cons.mp hp).2 y hy'
        exact hle_last a rest hpair 1 hmem1
      linarith
    have hlt : a < (a :: rest).getLast (List.cons_ne_nil a rest) := by rw [hlast1, ha0]; norm_num
    obtain ⟨t, ht0, ht1, htle⟩ := exists_midpoint_le_stepIntegral
      (fun t => PhiQ w τ (gridToQ (roundGridAt u t))) a rest hpair hlt
    rw [hlast1] at ht1 htle
    rw [ha0] at ht0 htle
    have hint := stepIntegral_PhiQ_roundGridAt w τ u hu
    rw [show sortedBreakpoints u = a :: rest from hL, ha0] at hint
    refine ⟨roundGridAt u t, roundGridAt_mem_inGrid hu ht0 ht1, ?_⟩
    linarith

/-- **Fearnley Lemma 3.1 (Full Grid-Minimizer Form)**:
Any integer grid point $x \in G_{N, d}$ that minimizes $\Phi$ over the finite grid $G_{N, d}$
is a balanced point ($\forall v \in \{+, -\}^d,\, \sum_B w_B \cdot \text{payoff}(B, \tau_B, x, v) \le 0$). -/
theorem grid_minimizer_of_PhiQ_isBalanced {N d D : ℕ}
    (w : Bettor N d D → ℚ) (hw : ∀ B, 0 ≤ w B)
    (τ : Bettor N d D → ℤ) (hτ : ∀ B, 1 ≤ τ B)
    (x : Fin d → ℕ) (hx : InGrid N d x)
    (hmin : ∀ y : Fin d → ℕ, InGrid N d y → PhiQ w τ (gridToQ x) ≤ PhiQ w τ (gridToQ y)) :
    IsBalanced w τ x := by
  apply box_minimizer_of_PhiQ_isBalanced w hw τ hτ x hx
  intro u hu
  obtain ⟨y, hyGrid, hyLe⟩ := exists_grid_le_PhiQ w τ u hu
  exact le_trans (hmin y hyGrid) hyLe

/-! ## 5. Lemma 3.2: Single-Query Recovery of Even $h$ from $\|y - h\|_\infty \le 1$ -/

/-- Recover an even hidden vector $h$ from a point $y \in G_{N, d}$ with $\|y - h\|_\infty \le 1$
and its oracle feedback $v = f(y)$: keep even coordinates, and step odd coordinates by $\pm 1$
according to $v_i$. -/
def recoverEven {d : ℕ} (y : Fin d → ℕ) (v : Fin d → Sign) : Fin d → ℕ :=
  fun i =>
    if Even (y i) then y i
    else if v i then y i + 1 else y i - 1

/-- **Fearnley Lemma 3.2**:
If $h \in G_{N, d}$ has all coordinates even, $\|y - h\|_\infty \le 1$, and $f(y)$ satisfies
`IsLInfOracleAt h f y`, then `recoverEven y (f y) = h`. -/
theorem recoverEven_eq_hidden {d : ℕ} (h y : Fin d → ℕ) (f : (Fin d → ℕ) → Fin d → Sign)
    (heven : ∀ i : Fin d, Even (h i))
    (hdist : gridLInfDist y h ≤ 1)
    (horacle : IsLInfOracleAt h f y) :
    recoverEven y (f y) = h := by
  funext i
  have hdi : natDist (y i) (h i) ≤ 1 := le_trans (natDist_le_gridLInfDist y h i) hdist
  unfold recoverEven
  by_cases hyi : Even (y i)
  · rw [if_pos hyi]
    obtain ⟨a, ha⟩ := hyi
    obtain ⟨b, hb⟩ := heven i
    unfold natDist at hdi
    split_ifs at hdi <;> omega
  · rw [if_neg hyi]
    obtain ⟨b, hb⟩ := heven i
    have hodd : Odd (y i) := Nat.not_even_iff_odd.mp hyi
    obtain ⟨a, ha⟩ := hodd
    have hdi_eq : natDist (y i) (h i) = 1 := by
      unfold natDist at hdi ⊢
      split_ifs at hdi ⊢ <;> omega
    have hmax_eq : natDist (y i) (h i) = gridLInfDist y h := by
      have hle := natDist_le_gridLInfDist y h i
      omega
    obtain ⟨hle_sign, hgt_sign⟩ := horacle i hmax_eq
    by_cases hcmp : y i ≤ h i
    · rw [hle_sign hcmp, if_pos rfl]
      unfold natDist at hdi_eq
      rw [if_pos hcmp] at hdi_eq
      omega
    · have hgt : h i < y i := Nat.lt_of_not_le hcmp
      rw [hgt_sign hgt, if_neg Bool.false_ne_true]
      unfold natDist at hdi_eq
      rw [if_neg hcmp] at hdi_eq
      omega

/-- **Lemma 3.2 (Multi-solution $L_\infty$-HV Form)**:
Given `y ∈ G_{N, d}` with `gridLInfDist y h ≤ 1` for the hidden even vector `h` of a `MultiSolHV`
instance `(f, V)`, either `V y = true` or `V (recoverEven y (f y)) = true`. -/
theorem multiSolHV_recover_from_dist_one {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (h : Fin d → ℕ)
    (hhGrid : InGrid N d h)
    (hheven : ∀ i : Fin d, Even (h i))
    (hVh : V h = true)
    (horacle : ∀ x : Fin d → ℕ, InGrid N d x → V x = false → IsLInfOracleAt h f x)
    (y : Fin d → ℕ) (hy : InGrid N d y) (hdist : gridLInfDist y h ≤ 1) :
    let out := if V y then y else recoverEven y (f y)
    InGrid N d out ∧ V out = true := by
  dsimp only
  cases hVy : V y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hrec : recoverEven y (f y) = h :=
      recoverEven_eq_hidden h y f hheven hdist (horacle y hy hVy)
    rw [hrec]
    exact ⟨hhGrid, hVh⟩
  · simp only [↓reduceIte]
    exact ⟨hy, hVy⟩

end Fearnley
end EntropyGames
