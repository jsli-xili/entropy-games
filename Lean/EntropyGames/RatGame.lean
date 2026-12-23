import EntropyGames.HistoryDeterminacy
import Mathlib.Data.Nat.Log

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- Finite entropy game with nonnegative rational edge weights and positive row mass. -/
structure RatGame (D T P : Type*) [Fintype D] [Fintype P] where
  nextT : D → Finset T
  nextP : T → Finset P
  weight : P → D → ℚ
  nextT_nonempty : ∀ i, (nextT i).Nonempty
  nextP_nonempty : ∀ t, (nextP t).Nonempty
  weight_nonneg : ∀ p j, 0 ≤ weight p j
  weight_pos : ∀ p, 0 < ∑ j : D, weight p j

/-- Computable product of all edge-weight denominators. -/
def RatGame.commonDenom {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) : ℕ :=
  ∏ p : P, ∏ j : D, (G.weight p j).den

theorem RatGame.commonDenom_pos {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) : 0 < G.commonDenom := by
  unfold RatGame.commonDenom
  exact Finset.prod_pos fun p _ => Finset.prod_pos fun j _ => (G.weight p j).pos

theorem RatGame.den_dvd_commonDenom {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) (p : P) (j : D) :
    (G.weight p j).den ∣ G.commonDenom := by
  unfold RatGame.commonDenom
  have h1 : (G.weight p j).den ∣ ∏ j' : D, (G.weight p j').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have h2 : (∏ j' : D, (G.weight p j').den) ∣ ∏ p' : P, ∏ j' : D, (G.weight p' j').den :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
  exact h1.trans h2

/-- The bit length of `G.commonDenom` is at most the sum of the bit lengths of the
individual input denominators (paper Section 1, p. 2). -/
theorem RatGame.commonDenom_bitLength {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) :
    Nat.log 2 G.commonDenom ≤ ∑ p : P, ∑ j : D, (Nat.log 2 (G.weight p j).den + 1) := by
  have hle : G.commonDenom ≤ 2 ^ (∑ p : P, ∑ j : D, (Nat.log 2 (G.weight p j).den + 1)) := by
    unfold RatGame.commonDenom
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun p _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    exact le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) (G.weight p j).den)
  have hlt : G.commonDenom < 2 ^ ((∑ p : P, ∑ j : D, (Nat.log 2 (G.weight p j).den + 1)) + 1) := by
    rw [pow_succ]
    have hpos : 0 < 2 ^ (∑ p : P, ∑ j : D, (Nat.log 2 (G.weight p j).den + 1)) := by positivity
    omega
  exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.ne_of_gt G.commonDenom_pos) hlt)

/-- Computable reduction from a rational-weight entropy game `G` to an integer-weight
entropy game `G.toIntGame` by clearing the common denominator `G.commonDenom`. -/
def RatGame.toIntGame {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) : Game D T P where
  nextT := G.nextT
  nextP := G.nextP
  weight := fun p j => (G.weight p j).num.toNat * (G.commonDenom / (G.weight p j).den)
  nextT_nonempty := G.nextT_nonempty
  nextP_nonempty := G.nextP_nonempty
  weight_pos := fun p => by
    by_contra! h
    have hz : ∀ j : D, (G.weight p j).num.toNat * (G.commonDenom / (G.weight p j).den) = 0 := by
      intro j
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans h)
    have hq0 : ∀ j : D, G.weight p j = 0 := by
      intro j
      have hdvd := G.den_dvd_commonDenom p j
      have hdiv_pos : 0 < G.commonDenom / (G.weight p j).den := by
        obtain ⟨k, hk⟩ := hdvd
        have hk_pos : 0 < k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, mul_zero] at hk
          exact Nat.ne_of_gt G.commonDenom_pos hk
        rw [hk, Nat.mul_div_cancel_left _ (G.weight p j).pos]
        exact hk_pos
      have hnum0 : (G.weight p j).num.toNat = 0 :=
        (Nat.mul_eq_zero.mp (hz j)).resolve_right (Nat.ne_of_gt hdiv_pos)
      have hnum_nonneg : 0 ≤ (G.weight p j).num := Rat.num_nonneg.mpr (G.weight_nonneg p j)
      have hnum_eq0 : (G.weight p j).num = 0 := by omega
      exact Rat.num_eq_zero.mp hnum_eq0
    have hpos := G.weight_pos p
    simp [hq0] at hpos

/-- Exact real-valued weight identity for `G.toIntGame`:
`(G.toIntGame.weight p j : ℝ) = (G.commonDenom : ℝ) * (G.weight p j : ℝ)`. -/
theorem RatGame.toIntGame_weight_eq {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) (p : P) (j : D) :
    (G.toIntGame.weight p j : ℝ) = (G.commonDenom : ℝ) * (G.weight p j : ℝ) := by
  have hdvd := G.den_dvd_commonDenom p j
  have hden_pos : (0 : ℝ) < ((G.weight p j).den : ℝ) := Nat.cast_pos.mpr (G.weight p j).pos
  have hnum_nonneg : 0 ≤ (G.weight p j).num := Rat.num_nonneg.mpr (G.weight_nonneg p j)
  have htoNat : ((G.weight p j).num.toNat : ℝ) = ((G.weight p j).num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
  have hdiv : ((G.commonDenom / (G.weight p j).den : ℕ) : ℝ) =
      (G.commonDenom : ℝ) / ((G.weight p j).den : ℝ) := by
    rw [Nat.cast_div hdvd (ne_of_gt hden_pos)]
  change (((G.weight p j).num.toNat * (G.commonDenom / (G.weight p j).den) : ℕ) : ℝ) =
    (G.commonDenom : ℝ) * (G.weight p j : ℝ)
  rw [Nat.cast_mul, htoNat, hdiv, Rat.cast_def]
  field_simp [ne_of_gt hden_pos]

/-- History-dependent total weight `R_i^k(σ, τ)` for a rational-weight entropy game `G`. -/
def ratHistoryWeight {D T P : Type*} [Fintype D] [Fintype P] (G : RatGame D T P)
    (σ : DespotHistoryStrategy G.toIntGame) (τ : TribuneHistoryStrategy G.toIntGame) :
    ℕ → List D → D → ℝ
  | 0, _, _ => 1
  | k + 1, h, i =>
    let t := (σ h i).val
    let p := (τ h i t).val
    ∑ j : D, (G.weight p j : ℝ) * ratHistoryWeight G σ τ k (h ++ [i]) j

/-- Growth-rate payoff `V_i^{σ, τ}` for a rational-weight entropy game `G`. -/
noncomputable def ratHistoryPayoff {D T P : Type*} [Fintype D] [Fintype P] (G : RatGame D T P)
    (σ : DespotHistoryStrategy G.toIntGame) (τ : TribuneHistoryStrategy G.toIntGame) (i : D) : ℝ :=
  Filter.limsup (fun k : ℕ => (ratHistoryWeight G σ τ k [] i) ^ ((k : ℝ)⁻¹)) Filter.atTop

theorem ratHistoryWeight_eq_div_pow {D T P : Type*} [Fintype D] [Fintype P] (G : RatGame D T P)
    (σ : DespotHistoryStrategy G.toIntGame) (τ : TribuneHistoryStrategy G.toIntGame)
    (k : ℕ) (h : List D) (i : D) :
    ratHistoryWeight G σ τ k h i =
      historyWeight G.toIntGame σ τ k h i / (G.commonDenom : ℝ) ^ k := by
  have hK : (G.commonDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt G.commonDenom_pos)
  induction k generalizing h i with
  | zero =>
    simp [ratHistoryWeight, historyWeight]
  | succ k ih =>
    unfold ratHistoryWeight historyWeight
    set t := (σ h i).val
    set p := (τ h i t).val
    have hsum : ∑ j : D, (G.weight p j : ℝ) * ratHistoryWeight G σ τ k (h ++ [i]) j =
        (∑ j : D, (G.toIntGame.weight p j : ℝ) *
          historyWeight G.toIntGame σ τ k (h ++ [i]) j) / (G.commonDenom : ℝ) ^ (k + 1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih (h ++ [i]) j, G.toIntGame_weight_eq p j, pow_succ']
      field_simp [hK]
    exact hsum

/-- Clearing denominators scales every history-dependent growth-rate payoff by `G.commonDenom`. -/
theorem ratHistoryPayoff_eq_div {D T P : Type*} [Fintype D] [Fintype P] (G : RatGame D T P)
    (σ : DespotHistoryStrategy G.toIntGame) (τ : TribuneHistoryStrategy G.toIntGame) (i : D) :
    ratHistoryPayoff G σ τ i =
      historyPayoff G.toIntGame σ τ i / (G.commonDenom : ℝ) := by
  unfold ratHistoryPayoff historyPayoff
  have hK_pos : (0 : ℝ) < (G.commonDenom : ℝ) := Nat.cast_pos.mpr G.commonDenom_pos
  have hK_inv_pos : (0 : ℝ) < ((G.commonDenom : ℝ)⁻¹) := inv_pos.mpr hK_pos
  let f : ℕ → ℝ := fun k => (historyWeight G.toIntGame σ τ k [] i) ^ ((k : ℝ)⁻¹)
  let g : ℕ → ℝ := fun k => (ratHistoryWeight G σ τ k [] i) ^ ((k : ℝ)⁻¹)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, g k = ((G.commonDenom : ℝ)⁻¹) * f k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [g, f]
    rw [ratHistoryWeight_eq_div_pow, div_eq_mul_inv,
      Real.mul_rpow (historyWeight_nonneg G.toIntGame σ τ k [] i) (by positivity)]
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hK_pos), mul_inv_cancel₀ hk0, Real.rpow_one, mul_comm]
  rw [Filter.limsup_congr hev, div_eq_inv_mul]
  -- Pull positive constant `(G.commonDenom : ℝ)⁻¹` out of `limsup`
  let W : ℝ := max 1 (∑ p : P, ∑ j : D, (G.toIntGame.weight p j : ℝ))
  have hM : ∀ p, (∑ j : D, (G.toIntGame.weight p j : ℝ)) ≤ W := fun p =>
    le_trans (Finset.single_le_sum (f := fun q => ∑ j : D, (G.toIntGame.weight q j : ℝ))
      (fun q _ => Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)) (Finset.mem_univ p))
      (le_max_right 1 _)
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
    refine ⟨W, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc f k ≤ (W ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (historyWeight_nonneg G.toIntGame σ τ k [] i)
            (historyWeight_le_pow G.toIntGame σ τ W (by positivity) hM k [] i) (by positivity)
      _ = W := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_inv_cancel₀ hk0, Real.rpow_one]
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun k =>
      Real.rpow_nonneg (historyWeight_nonneg G.toIntGame σ τ k [] i) _)
  -- Prove `limsup (c * f) = c * limsup f` directly via antisymmetry for `c > 0`
  let c : ℝ := (G.commonDenom : ℝ)⁻¹
  have hbdd_cf : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k => c * f k) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨c * M, ?_⟩
    rw [Filter.eventually_map] at hM ⊢
    filter_upwards [hM] with k hk
    exact mul_le_mul_of_nonneg_left hk (le_of_lt hK_inv_pos)
  have hcobdd_cf : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun k => c * f k) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun k =>
      mul_nonneg (le_of_lt hK_inv_pos) (Real.rpow_nonneg (historyWeight_nonneg G.toIntGame σ τ k [] i) _))
  apply le_antisymm
  · rw [Filter.limsup_le_iff hcobdd_cf hbdd_cf]
    intro b hb
    have hdiv : Filter.limsup f Filter.atTop < b / c := (lt_div_iff₀ hK_inv_pos).mpr (by linarith)
    have hev_f := Filter.eventually_lt_of_limsup_lt hdiv hbdd
    filter_upwards [hev_f] with k hk
    have := mul_lt_mul_of_pos_left hk hK_inv_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hK_inv_pos)] at this
  · have hle : Filter.limsup f Filter.atTop ≤ (Filter.limsup (fun k => c * f k) Filter.atTop) / c := by
      rw [Filter.limsup_le_iff hcobdd hbdd]
      intro b hb
      have hmul : Filter.limsup (fun k => c * f k) Filter.atTop < c * b := by
        have := (div_lt_iff₀ hK_inv_pos).mp hb
        linarith
      have hev_cf := Filter.eventually_lt_of_limsup_lt hmul hbdd_cf
      filter_upwards [hev_cf] with k hk
      exact lt_of_mul_lt_mul_left hk (le_of_lt hK_inv_pos)
    exact (mul_comm _ _).trans_le ((le_div_iff₀ hK_inv_pos).mp hle)

/-- Exact rational-to-integer reduction for history-dependent optimality:
any positional saddle `(s, t)` of `G.toIntGame` is simultaneously optimal against
ALL history-dependent opponents in the rational-weight game `G`, with exact growth-rate
value `stateRadius (G.toIntGame.roundMatrix s t) i / G.commonDenom`. -/
theorem ratGame_optimal_from_intGame {D T P : Type*} [Fintype D] [Fintype P]
    (G : RatGame D T P) (s : G.toIntGame.DespotPolicy) (t : G.toIntGame.TribunePolicy)
    (hsaddle : (∀ t' : G.toIntGame.TribunePolicy, ∀ i,
                  G.toIntGame.logPayoff s t' i ≤ G.toIntGame.logPayoff s t i) ∧
               (∀ s' : G.toIntGame.DespotPolicy, ∀ i,
                  G.toIntGame.logPayoff s t i ≤ G.toIntGame.logPayoff s' t i)) :
    (∀ (τ : TribuneHistoryStrategy G.toIntGame) (i : D),
      ratHistoryPayoff G (DespotPolicy.toHistory s) τ i ≤
      ratHistoryPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i) ∧
    (∀ (σ : DespotHistoryStrategy G.toIntGame) (i : D),
      ratHistoryPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i ≤
      ratHistoryPayoff G σ (TribunePolicy.toHistory t) i) ∧
    (∀ i : D,
      ratHistoryPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i =
      stateRadius (G.toIntGame.roundMatrix s t) i / (G.commonDenom : ℝ)) := by
  have hhist := positional_saddle_optimal_against_history G.toIntGame s t hsaddle
  have hK_pos : (0 : ℝ) < (G.commonDenom : ℝ) := Nat.cast_pos.mpr G.commonDenom_pos
  refine ⟨?_, ?_, ?_⟩
  · intro τ i
    rw [ratHistoryPayoff_eq_div, ratHistoryPayoff_eq_div]
    exact div_le_div_of_nonneg_right (hhist.1 τ i) (le_of_lt hK_pos)
  · intro σ i
    rw [ratHistoryPayoff_eq_div, ratHistoryPayoff_eq_div]
    exact div_le_div_of_nonneg_right (hhist.2 σ i) (le_of_lt hK_pos)
  · intro i
    rw [ratHistoryPayoff_eq_div, historyPayoff_positional]

end EntropyGames
