import EntropyGames.DiscountedOperator
import EntropyGames.PayoffSemantics

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-- A history-dependent strategy for Despot chooses a legal Tribune successor
given the history of previously visited Despot states and the current state. -/
def DespotHistoryStrategy {D T P : Type*} [Fintype D] (G : Game D T P) :=
  List D → (i : D) → {t : T // t ∈ G.nextT i}

/-- A history-dependent strategy for Tribune chooses a legal People successor
given the history of previously visited Despot states, the current Despot state,
and Despot's chosen Tribune state. -/
def TribuneHistoryStrategy {D T P : Type*} [Fintype D] (G : Game D T P) :=
  List D → (i : D) → (t : T) → {p : P // p ∈ G.nextP t}

/-- Lift a positional Despot policy to a history-dependent strategy. -/
def DespotPolicy.toHistory {D T P : Type*} [Fintype D] {G : Game D T P}
    (s : G.DespotPolicy) : DespotHistoryStrategy G :=
  fun _ i => ⟨s.val i, s.property i⟩

/-- Lift a positional Tribune policy to a history-dependent strategy. -/
def TribunePolicy.toHistory {D T P : Type*} [Fintype D] {G : Game D T P}
    (t : G.TribunePolicy) : TribuneHistoryStrategy G :=
  fun _ _ a => ⟨t.val a, t.property a⟩

/-- Total weight `R_i^k(σ, τ)` of all length-`k` round histories consistent with
history-dependent strategies `(σ, τ)` starting at state `i` with prefix history `h`. -/
def historyWeight {D T P : Type*} [Fintype D] (G : Game D T P)
    (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G) :
    ℕ → List D → D → ℝ
  | 0, _, _ => 1
  | k + 1, h, i =>
    let t := (σ h i).val
    let p := (τ h i t).val
    ∑ j : D, (G.weight p j : ℝ) * historyWeight G σ τ k (h ++ [i]) j

/-- Growth-rate payoff `V_i^{σ, τ} = limsup_{k→∞} (R_i^k(σ, τ))^(1/k)` for
arbitrary history-dependent strategies `(σ, τ)`. -/
noncomputable def historyPayoff {D T P : Type*} [Fintype D] (G : Game D T P)
    (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G) (i : D) : ℝ :=
  Filter.limsup (fun k : ℕ => (historyWeight G σ τ k [] i) ^ ((k : ℝ)⁻¹)) Filter.atTop

theorem historyWeight_nonneg {D T P : Type*} [Fintype D] (G : Game D T P)
    (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G)
    (k : ℕ) (h : List D) (i : D) :
    0 ≤ historyWeight G σ τ k h i := by
  induction k generalizing h i with
  | zero => simp [historyWeight]
  | succ k ih =>
    unfold historyWeight
    exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (ih _ _)

theorem historyWeight_ge_one {D T P : Type*} [Fintype D] (G : Game D T P)
    (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G)
    (k : ℕ) (h : List D) (i : D) :
    1 ≤ historyWeight G σ τ k h i := by
  induction k generalizing h i with
  | zero => simp [historyWeight]
  | succ k ih =>
    unfold historyWeight
    have hpos : 1 ≤ ∑ j : D, G.weight (τ h i (σ h i).val).val j := G.weight_pos _
    have h1 : (1 : ℝ) ≤ ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) := by
      exact_mod_cast hpos
    calc (1 : ℝ) ≤ ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) := h1
      _ = ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) * 1 := by simp
      _ ≤ ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) *
            historyWeight G σ τ k (h ++ [i]) j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih (h ++ [i]) j) (Nat.cast_nonneg _)

theorem historyWeight_le_pow {D T P : Type*} [Fintype D] (G : Game D T P)
    (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G)
    (W : ℝ) (hW : 0 ≤ W) (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (k : ℕ) (h : List D) (i : D) :
    historyWeight G σ τ k h i ≤ W ^ k := by
  induction k generalizing h i with
  | zero => simp [historyWeight]
  | succ k ih =>
    unfold historyWeight
    calc ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) *
            historyWeight G σ τ k (h ++ [i]) j
        ≤ ∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ) * W ^ k :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih (h ++ [i]) j) (Nat.cast_nonneg _)
      _ = (∑ j : D, (G.weight (τ h i (σ h i).val).val j : ℝ)) * W ^ k := by
          rw [← Finset.sum_mul]
      _ ≤ W * W ^ k := mul_le_mul_of_nonneg_right (hM _) (pow_nonneg hW k)
      _ = W ^ (k + 1) := by rw [pow_succ']

theorem historyWeight_positional {D T P : Type*} [Fintype D] (G : Game D T P)
    (s : G.DespotPolicy) (t : G.TribunePolicy) (k : ℕ) (h : List D) (i : D) :
    historyWeight G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) k h i =
      roundHistoryWeight (G.roundMatrix s t) k i := by
  induction k generalizing h i with
  | zero => rfl
  | succ k ih =>
    unfold historyWeight roundHistoryWeight
    apply Finset.sum_congr rfl
    intro j _
    rw [ih (h ++ [i]) j]
    rfl

theorem historyPayoff_positional {D T P : Type*} [Fintype D] (G : Game D T P)
    (s : G.DespotPolicy) (t : G.TribunePolicy) (i : D) :
    historyPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i =
      stateRadius (G.roundMatrix s t) i := by
  unfold historyPayoff
  have hm : ∀ a, ∃ b, 0 < G.roundMatrix s t a b := by
    intro a
    by_contra! h
    have hz : ∀ b, G.roundMatrix s t a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hp := G.weight_pos (t.val (s.val a))
    simp [Game.roundMatrix] at hz
    simp [hz] at hp
  have hcongr : (fun k : ℕ => (historyWeight G (DespotPolicy.toHistory s)
      (TribunePolicy.toHistory t) k [] i) ^ ((k : ℝ)⁻¹)) =
      (fun k : ℕ => (roundHistoryWeight (G.roundMatrix s t) k i) ^ ((k : ℝ)⁻¹)) := by
    funext k
    rw [historyWeight_positional]
  rw [hcongr]
  exact limsup_roundHistoryWeight_eq_stateRadius (G.roundMatrix s t) hm i

/-- One-player restriction of `G` with Despot fixed to positional policy `s`. -/
def Game.fixDespot {D T P : Type*} [Fintype D] (G : Game D T P)
    (s : G.DespotPolicy) : Game D T P where
  nextT := fun i => {s.val i}
  nextP := G.nextP
  weight := G.weight
  nextT_nonempty := fun i => Finset.singleton_nonempty (s.val i)
  nextP_nonempty := G.nextP_nonempty
  weight_pos := G.weight_pos

/-- One-player restriction of `G` with Tribune fixed to positional policy `t`. -/
def Game.fixTribune {D T P : Type*} [Fintype D] (G : Game D T P)
    (t : G.TribunePolicy) : Game D T P where
  nextT := G.nextT
  nextP := fun a => {t.val a}
  weight := G.weight
  nextT_nonempty := G.nextT_nonempty
  nextP_nonempty := fun a => Finset.singleton_nonempty (t.val a)
  weight_pos := G.weight_pos

private lemma tendsto_const_rpow_inv {C : ℝ} (hC : 0 < C) :
    Filter.Tendsto (fun k : ℕ => C ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun k : ℕ => ((k : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_const_nhds (x := C)).rpow h0 (Or.inl (ne_of_gt hC))
  rwa [Real.rpow_zero] at h1

private lemma limsup_le_of_mul_pow_le {f : ℕ → ℝ} {C r : ℝ}
    (hC : 0 < C) (hr : 0 < r)
    (hf0 : ∀ k, 0 ≤ f k)
    (hbound : ∀ k, f k ≤ C * r ^ k) :
    Filter.limsup (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)) Filter.atTop ≤ r := by
  let g : ℕ → ℝ := fun k => C ^ ((k : ℝ)⁻¹) * r
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds r) := by
    have h := (tendsto_const_rpow_inv hC).mul_const r
    rwa [one_mul] at h
  have hle : ∀ᶠ k : ℕ in Filter.atTop, (f k) ^ ((k : ℝ)⁻¹) ≤ g k := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (f k) ^ ((k : ℝ)⁻¹)
        ≤ (C * r ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hf0 k) (hbound k) (by positivity)
      _ = C ^ ((k : ℝ)⁻¹) * (r ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.mul_rpow (le_of_lt hC) (pow_nonneg (le_of_lt hr) k)
      _ = C ^ ((k : ℝ)⁻¹) * r := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr),
            mul_inv_cancel₀ hk0, Real.rpow_one]
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun k => Real.rpow_nonneg (hf0 k) _)
  calc Filter.limsup (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)) Filter.atTop
      ≤ Filter.limsup g Filter.atTop :=
        Filter.limsup_le_limsup hle hcobdd hg_tendsto.isBoundedUnder_le
    _ = r := hg_tendsto.limsup_eq

private lemma le_limsup_of_mul_pow_le {f : ℕ → ℝ} {C r : ℝ}
    (hC : 0 < C) (hr : 0 < r)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)))
    (hbound : ∀ k, C * r ^ k ≤ f k) :
    r ≤ Filter.limsup (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)) Filter.atTop := by
  let g : ℕ → ℝ := fun k => C ^ ((k : ℝ)⁻¹) * r
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds r) := by
    have h := (tendsto_const_rpow_inv hC).mul_const r
    rwa [one_mul] at h
  have hle : ∀ᶠ k : ℕ in Filter.atTop, g k ≤ (f k) ^ ((k : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc g k = C ^ ((k : ℝ)⁻¹) * (r ^ k) ^ ((k : ℝ)⁻¹) := by
          dsimp only [g]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr),
            mul_inv_cancel₀ hk0, Real.rpow_one]
      _ = (C * r ^ k) ^ ((k : ℝ)⁻¹) :=
          (Real.mul_rpow (le_of_lt hC) (pow_nonneg (le_of_lt hr) k)).symm
      _ ≤ (f k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (hbound k) (by positivity)
  calc r = Filter.limsup g Filter.atTop := hg_tendsto.limsup_eq.symm
    _ ≤ Filter.limsup (fun k : ℕ => (f k) ^ ((k : ℝ)⁻¹)) Filter.atTop :=
        Filter.limsup_le_limsup hle hg_tendsto.isCoboundedUnder_le hbdd

private lemma log_le_two_mul_sqrt' {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt ht)]
    rw [Real.log_pow]; norm_num
  linarith

private lemma singleRow_edge_bound {D : Type*} [Fintype D]
    (m : D → ℕ) (x : D → ℝ) (δ B : ℝ) (a b : D)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4) (hB : 0 ≤ B) (hxa : x a ≤ B)
    (hrow : ∑ j : D, (m j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ) ≤
      Real.exp (x a + δ))
    (hedge : 0 < m b) :
    x b - x a ≤ 2 * δ * (B + 1) := by
  have hm : (1 : ℝ) ≤ (m b : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hedge)
  have h1 : Real.exp (((1 - δ) * x b - (1 - δ) * x a) / δ) ≤
      (m b : ℝ) * Real.exp (((1 - δ) * x b - (1 - δ) * x a) / δ) := by
    have := mul_le_mul_of_nonneg_right hm (le_of_lt (Real.exp_pos (((1 - δ) * x b - (1 - δ) * x a) / δ)))
    simpa using this
  have h2 : (m b : ℝ) * Real.exp (((1 - δ) * x b - (1 - δ) * x a) / δ) ≤
      ∑ j : D, (m j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ) :=
    Finset.single_le_sum (f := fun j => (m j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ))
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.exp_pos _)))
      (Finset.mem_univ b)
  have h3 := Real.exp_le_exp.mp (h1.trans (h2.trans hrow))
  have h4 := (div_le_iff₀ hd).mp h3
  have h5 : (1 - δ) * (x b - x a) ≤ δ * (B + δ) := by
    have hh := mul_le_mul_of_nonneg_left hxa (le_of_lt hd)
    nlinarith
  have hc : 0 < 1 - δ := by linarith
  have h6 : δ * (B + δ) ≤ (1 - δ) * (2 * δ * (B + 1)) := by
    have h7 : δ * (B + δ) ≤ δ * (B + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hd)
    have h8 : δ * (B + 1) ≤ (1 - δ) * (2 * δ * (B + 1)) := by
      have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - δ) by linarith)
        (mul_nonneg (le_of_lt hd) (by linarith : 0 ≤ B + 1))
      nlinarith
    exact h7.trans h8
  exact le_of_mul_le_mul_left (h5.trans h6) hc

/-- One-player positional determinacy for Tribune (Despot fixes positional `s`):
for any history-dependent Tribune strategy `τ`, if `t` is a positional best response to `s`,
then `historyPayoff G s.toHistory τ i ≤ stateRadius (G.roundMatrix s t) i`. -/
theorem historyPayoff_le_of_positional_bestResponse {D T P : Type*} [Fintype D] [Fintype P]
    (G : Game D T P) (s : G.DespotPolicy) (t : G.TribunePolicy)
    (ht_best : ∀ t' : G.TribunePolicy, ∀ i, G.logPayoff s t' i ≤ G.logPayoff s t i)
    (τ : TribuneHistoryStrategy G) (i : D) :
    historyPayoff G (DespotPolicy.toHistory s) τ i ≤ stateRadius (G.roundMatrix s t) i := by
  classical
  let W : ℝ := max 1 (∑ p : P, ∑ j : D, (G.weight p j : ℝ))
  have hW : 1 ≤ W := le_max_left _ _
  have hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W := by
    intro p
    refine le_trans ?_ (le_max_right 1 _)
    exact Finset.single_le_sum (f := fun q => ∑ j : D, (G.weight q j : ℝ))
      (fun q _ => Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)) (Finset.mem_univ p)
  let B : ℝ := Real.log W
  have hB0 : 0 ≤ B := Real.log_nonneg hW
  have hm_all : ∀ p, ∃ j, 0 < G.weight p j := by
    intro p
    by_contra! h
    have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp := G.weight_pos p
    simp [hz] at hp
  suffices hε : ∀ ε : ℝ, 0 < ε →
      historyPayoff G (DespotPolicy.toHistory s) τ i ≤
        Real.exp (G.logPayoff s t i + ε) by
    have hrho_pos : 0 < stateRadius (G.roundMatrix s t) i := by
      have := stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s t)
        (fun a => hm_all (t.val (s.val a))) i
      linarith
    have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (G.logPayoff s t i + ((n : ℝ) + 1)⁻¹))
        Filter.atTop (nhds (stateRadius (G.roundMatrix s t) i)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        apply tendsto_inv_atTop_zero.comp
        exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      have h1 := (tendsto_const_nhds (x := G.logPayoff s t i)).add h0
      rw [add_zero] at h1
      have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
      rwa [Function.comp_def, show Real.exp (G.logPayoff s t i) = stateRadius (G.roundMatrix s t) i
        from Real.exp_log hrho_pos] at h2
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => hε _ (by positivity))
  intro ε hε_pos
  let n : ℕ := Fintype.card D
  let C : ℝ := 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) + 2 * (n : ℝ) * (B + 1) + 2
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) + 2 * (n : ℝ) * (B + 1) := by positivity
    linarith
  let δ : ℝ := min (1 / 4) ((ε / C) ^ 2)
  have hd_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hd1 : δ ≤ 1 := by linarith
  have hsqrt_le : Real.sqrt δ ≤ ε / C := by
    have := Real.sqrt_le_sqrt (min_le_right (1 / 4) ((ε / C) ^ 2))
    rwa [Real.sqrt_sq (by positivity)] at this
  have hd_le_sqrt : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
      _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1) (Real.sqrt_nonneg _)
      _ = Real.sqrt δ := mul_one _
  have hlog_bound : δ * Real.log (4 * W / δ) ≤ 4 * Real.sqrt W * Real.sqrt δ := by
    have h1 := log_le_two_mul_sqrt' (show 0 < 4 * W / δ by positivity)
    have h2 : Real.sqrt (4 * W / δ) = 2 * Real.sqrt W / Real.sqrt δ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
    have hsimp : δ * (2 * (2 * Real.sqrt W / Real.sqrt δ)) = 4 * Real.sqrt W * Real.sqrt δ := by
      have hne : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp [hne]; rw [Real.sq_sqrt (le_of_lt hd_pos)]; ring
    linarith
  have herr_small : spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) + δ ≤ ε := by
    have hE : spectralError n B W δ ≤ 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) * Real.sqrt δ := by
      unfold spectralError
      have h1 : 2 * (n : ℝ) * δ * (B + Real.log (4 * W / δ) + 2) =
          2 * (n : ℝ) * ((B + 2) * δ + δ * Real.log (4 * W / δ)) := by ring
      rw [h1, mul_assoc (2 * (n : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha : (B + 2) * δ ≤ (B + 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left hd_le_sqrt (by linarith)
      linarith
    have hpath_le : ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) ≤
        2 * (n : ℝ) * (B + 1) * Real.sqrt δ := by
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      calc ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1))
          ≤ (n : ℝ) * (2 * δ * (B + 1)) := mul_le_mul_of_nonneg_right hn1 (by positivity)
        _ = 2 * (n : ℝ) * (B + 1) * δ := by ring
        _ ≤ 2 * (n : ℝ) * (B + 1) * Real.sqrt δ :=
            mul_le_mul_of_nonneg_left hd_le_sqrt (by positivity)
    have htot : spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) + δ ≤
        C * Real.sqrt δ := by
      dsimp only [C]; nlinarith [Real.sqrt_nonneg δ]
    calc spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) + δ
        ≤ C * Real.sqrt δ := htot
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC_pos)
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  obtain ⟨x, ⟨hx_box, hx_fp⟩, _⟩ :=
    exists_unique_discounted_fixedPoint (G.fixDespot s) B W δ hW le_rfl hd_pos hd1 hM
  let g1 := Classical.choice (greedy_exists (G.fixDespot s) ((G.fixDespot s).actionScore x δ))
  have hg1_s : ∀ a, g1.s.val a = s.val a := fun a => Finset.mem_singleton.mp (g1.s.property a)
  have hact_le : ∀ a, ∀ p ∈ G.nextP (s.val a), G.actionScore x δ p ≤ x a := by
    intro a p hp
    have h1 := g1.max_t (s.val a) p hp
    have h2 : (G.fixDespot s).actionScore x δ (g1.t.val (s.val a)) = x a := by
      have hfp := hx_fp a
      unfold Game.discounted GreedyPair.value at hfp
      rw [hg1_s a] at hfp
      exact hfp
    exact h1.trans_eq h2
  let t_δ : G.TribunePolicy := ⟨g1.t.val, g1.t.property⟩
  have hlower_res : ∀ a, x a - δ ^ 2 ≤ matrixDiscounted (G.roundMatrix s t_δ) x δ a := by
    intro a
    have hfp := hx_fp a
    unfold Game.discounted GreedyPair.value at hfp
    rw [hg1_s a] at hfp
    have heq : matrixDiscounted (G.roundMatrix s t_δ) x δ a = x a := hfp
    rw [heq]; nlinarith
  have hx_le_logPayoff : x i - spectralError n B W δ ≤ G.logPayoff s t i := by
    have h1 := (spectral_comparison_unconditional (G.roundMatrix s t_δ) x B W δ hW le_rfl
      hd_pos hd_quarter hx_box (fun a => ⟨by exact_mod_cast (G.weight_pos _ : 1 ≤ _), hM _⟩)).2
      hlower_res i
    exact h1.trans (ht_best t_δ i)
  have hrow_all : ∀ a, ∀ p ∈ G.nextP (s.val a),
      ∑ j : D, (G.weight p j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ) ≤
        Real.exp (x a + δ) := by
    intro a p hp
    have hid := matrixRowIdentity (fun _ j => G.weight p j) x δ a (ne_of_gt hd_pos) (hm_all p)
    change ∑ j : D, (G.weight p j : ℝ) * Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ) =
      Real.exp (x a + (G.actionScore x δ p - x a) / δ) at hid
    rw [hid]
    apply Real.exp_le_exp.mpr
    have hdiv : (G.actionScore x δ p - x a) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hact_le a p hp]) (le_of_lt hd_pos)
    linarith
  let rel : D → D → Prop := fun a b => ∃ p ∈ G.nextP (s.val a), 0 < G.weight p b
  let U := reachSet rel i
  have hpot : ∀ a ∈ U, x a ≤ x i + ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) := by
    intro a ha
    have hreach : Reachable rel i a := (mem_reachSet rel i a).mp ha
    exact reachablePotential x (2 * δ * (B + 1)) (by positivity)
      (fun u v ⟨p, hp, hpos⟩ =>
        singleRow_edge_bound (G.weight p) x δ B u v hd_pos hd_quarter hB0 (hx_box u).2
          (hrow_all u p hp) hpos)
      hreach
  -- Exponential potential `v a = exp((1 - δ) * x a / δ)` and growth rate `r`
  let v : D → ℝ := fun a => Real.exp ((1 - δ) * x a / δ)
  let r : ℝ := Real.exp (x i + ((n - 1 : ℕ) : ℝ) * (2 * δ * (B + 1)) + δ)
  have hv_ge1 : ∀ a, 1 ≤ v a := fun a =>
    Real.one_le_exp (div_nonneg (mul_nonneg (by linarith) (hx_box a).1) (le_of_lt hd_pos))
  have hstep_v : ∀ a ∈ U, ∀ p ∈ G.nextP (s.val a),
      ∑ j : D, (G.weight p j : ℝ) * v j ≤ r * v a := by
    intro a ha p hp
    have hr_row := hrow_all a p hp
    have hmul := mul_le_mul_of_nonneg_right hr_row (le_of_lt (Real.exp_pos ((1 - δ) * x a / δ)))
    rw [Finset.sum_mul] at hmul
    have hlhs : ∑ j : D, (G.weight p j : ℝ) *
        Real.exp (((1 - δ) * x j - (1 - δ) * x a) / δ) *
        Real.exp ((1 - δ) * x a / δ) = ∑ j : D, (G.weight p j : ℝ) * v j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hlhs] at hmul
    have hrhs : Real.exp (x a + δ) * v a ≤ r * v a := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      apply Real.exp_le_exp.mpr
      linarith [hpot a ha]
    exact hmul.trans hrhs
  -- 3-line induction on `k`: `historyWeight G s.toHistory τ k h a ≤ v a * r ^ k` for all `a ∈ U`
  have hind : ∀ k : ℕ, ∀ (h : List D) (a : D), a ∈ U →
      historyWeight G (DespotPolicy.toHistory s) τ k h a ≤ v a * r ^ k := by
    intro k
    induction k with
    | zero =>
      intro h a _
      simp [historyWeight, hv_ge1 a]
    | succ k ih =>
      intro h a ha
      unfold historyWeight
      set p := (τ h a (DespotPolicy.toHistory s h a).val).val
      have hp : p ∈ G.nextP (s.val a) := (τ h a (DespotPolicy.toHistory s h a).val).property
      calc ∑ j : D, (G.weight p j : ℝ) *
              historyWeight G (DespotPolicy.toHistory s) τ k (h ++ [a]) j
          ≤ ∑ j : D, (G.weight p j : ℝ) * (v j * r ^ k) := by
            apply Finset.sum_le_sum
            intro j _
            by_cases hz : G.weight p j = 0
            · simp [hz]
            · have hjU : j ∈ U :=
                reachSet_closed rel i ha ⟨p, hp, Nat.pos_of_ne_zero hz⟩
              exact mul_le_mul_of_nonneg_left (ih (h ++ [a]) j hjU) (Nat.cast_nonneg _)
        _ = (∑ j : D, (G.weight p j : ℝ) * v j) * r ^ k := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ (r * v a) * r ^ k := mul_le_mul_of_nonneg_right (hstep_v a ha p hp) (by positivity)
        _ = v a * r ^ (k + 1) := by rw [pow_succ']; ring
  have hiU : i ∈ U := (mem_reachSet rel i i).mpr (reachable_refl rel i)
  have hpay_le_r : historyPayoff G (DespotPolicy.toHistory s) τ i ≤ r :=
    limsup_le_of_mul_pow_le (Real.exp_pos _) (Real.exp_pos _)
      (fun k => historyWeight_nonneg G _ _ k [] i)
      (fun k => hind k [] i hiU)
  refine hpay_le_r.trans ?_
  apply Real.exp_le_exp.mpr
  linarith [hx_le_logPayoff, herr_small]

/-- One-player positional determinacy for Despot (Tribune fixes positional `t`):
for any history-dependent Despot strategy `σ`, if `s` is a positional best response to `t`,
then `stateRadius (G.roundMatrix s t) i ≤ historyPayoff G σ t.toHistory i`. -/
theorem historyPayoff_ge_of_positional_bestResponse {D T P : Type*} [Fintype D] [Fintype P]
    (G : Game D T P) (s : G.DespotPolicy) (t : G.TribunePolicy)
    (hs_best : ∀ s' : G.DespotPolicy, ∀ i, G.logPayoff s t i ≤ G.logPayoff s' t i)
    (σ : DespotHistoryStrategy G) (i : D) :
    stateRadius (G.roundMatrix s t) i ≤ historyPayoff G σ (TribunePolicy.toHistory t) i := by
  classical
  let W : ℝ := max 1 (∑ p : P, ∑ j : D, (G.weight p j : ℝ))
  have hW : 1 ≤ W := le_max_left _ _
  have hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W := by
    intro p
    refine le_trans ?_ (le_max_right 1 _)
    exact Finset.single_le_sum (f := fun q => ∑ j : D, (G.weight q j : ℝ))
      (fun q _ => Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _)) (Finset.mem_univ p)
  let B : ℝ := Real.log W
  have hB0 : 0 ≤ B := Real.log_nonneg hW
  have hm_all : ∀ p, ∃ j, 0 < G.weight p j := by
    intro p
    by_contra! h
    have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp := G.weight_pos p
    simp [hz] at hp
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (historyWeight G σ (TribunePolicy.toHistory t) k [] i) ^ ((k : ℝ)⁻¹)) := by
    refine ⟨W, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (historyWeight G σ (TribunePolicy.toHistory t) k [] i) ^ ((k : ℝ)⁻¹)
        ≤ (W ^ k) ^ ((k : ℝ)⁻¹) :=
          Real.rpow_le_rpow (historyWeight_nonneg G _ _ k [] i)
            (historyWeight_le_pow G _ _ W (by linarith) hM k [] i) (by positivity)
      _ = W := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
            mul_inv_cancel₀ hk0, Real.rpow_one]
  suffices hε : ∀ ε : ℝ, 0 < ε →
      Real.exp (G.logPayoff s t i - ε) ≤
        historyPayoff G σ (TribunePolicy.toHistory t) i by
    have hrho_pos : 0 < stateRadius (G.roundMatrix s t) i := by
      have := stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s t)
        (fun a => hm_all (t.val (s.val a))) i
      linarith
    have hlim : Filter.Tendsto (fun n : ℕ => Real.exp (G.logPayoff s t i - ((n : ℝ) + 1)⁻¹))
        Filter.atTop (nhds (stateRadius (G.roundMatrix s t) i)) := by
      have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
        apply tendsto_inv_atTop_zero.comp
        exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      have h1 := (tendsto_const_nhds (x := G.logPayoff s t i)).sub h0
      rw [sub_zero] at h1
      have h2 := Real.continuous_exp.continuousAt.tendsto.comp h1
      rwa [Function.comp_def, show Real.exp (G.logPayoff s t i) = stateRadius (G.roundMatrix s t) i
        from Real.exp_log hrho_pos] at h2
    exact le_of_tendsto hlim (Filter.Eventually.of_forall fun n => hε _ (by positivity))
  intro ε hε_pos
  let n : ℕ := Fintype.card D
  let C : ℝ := 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) + 8 * (n : ℝ) * Real.sqrt W + 3
  have hC_pos : 0 < C := by
    have : 0 ≤ 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) + 8 * (n : ℝ) * Real.sqrt W := by positivity
    linarith
  let δ : ℝ := min (1 / 4) ((ε / C) ^ 2)
  have hd_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hd_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hd1 : δ ≤ 1 := by linarith
  have hsqrt_le : Real.sqrt δ ≤ ε / C := by
    have := Real.sqrt_le_sqrt (min_le_right (1 / 4) ((ε / C) ^ 2))
    rwa [Real.sqrt_sq (by positivity)] at this
  have hd_le_sqrt : δ ≤ Real.sqrt δ := by
    calc δ = Real.sqrt δ * Real.sqrt δ := (Real.mul_self_sqrt (le_of_lt hd_pos)).symm
      _ ≤ Real.sqrt δ * 1 := mul_le_mul_of_nonneg_left
          (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd1) (Real.sqrt_nonneg _)
      _ = Real.sqrt δ := mul_one _
  have hlog_bound : δ * Real.log (4 * W / δ) ≤ 4 * Real.sqrt W * Real.sqrt δ := by
    have h1 := log_le_two_mul_sqrt' (show 0 < 4 * W / δ by positivity)
    have h2 : Real.sqrt (4 * W / δ) = 2 * Real.sqrt W / Real.sqrt δ := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [h2] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
    have hsimp : δ * (2 * (2 * Real.sqrt W / Real.sqrt δ)) = 4 * Real.sqrt W * Real.sqrt δ := by
      have hne : Real.sqrt δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
      field_simp [hne]; rw [Real.sq_sqrt (le_of_lt hd_pos)]; ring
    linarith
  have herr_small : spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * cutHeight W δ + 2 * δ ≤ ε := by
    have hE : spectralError n B W δ ≤ 2 * (n : ℝ) * (B + 2 + 4 * Real.sqrt W) * Real.sqrt δ := by
      unfold spectralError
      have h1 : 2 * (n : ℝ) * δ * (B + Real.log (4 * W / δ) + 2) =
          2 * (n : ℝ) * ((B + 2) * δ + δ * Real.log (4 * W / δ)) := by ring
      rw [h1, mul_assoc (2 * (n : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have ha : (B + 2) * δ ≤ (B + 2) * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left hd_le_sqrt (by linarith)
      linarith
    have hcut_le : ((n - 1 : ℕ) : ℝ) * cutHeight W δ ≤ 8 * (n : ℝ) * Real.sqrt W * Real.sqrt δ := by
      have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hcut0 : 0 ≤ cutHeight W δ :=
        mul_nonneg (by positivity) (cutLog_nonneg W δ hW hd_pos hd_quarter)
      calc ((n - 1 : ℕ) : ℝ) * cutHeight W δ
          ≤ (n : ℝ) * cutHeight W δ := mul_le_mul_of_nonneg_right hn1 hcut0
        _ = 2 * (n : ℝ) * (δ * Real.log (4 * W / δ)) := by unfold cutHeight; ring
        _ ≤ 2 * (n : ℝ) * (4 * Real.sqrt W * Real.sqrt δ) :=
            mul_le_mul_of_nonneg_left hlog_bound (by positivity)
        _ = 8 * (n : ℝ) * Real.sqrt W * Real.sqrt δ := by ring
    have htot : spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * cutHeight W δ + 2 * δ ≤
        C * Real.sqrt δ := by
      dsimp only [C]; nlinarith [Real.sqrt_nonneg δ]
    calc spectralError n B W δ + ((n - 1 : ℕ) : ℝ) * cutHeight W δ + 2 * δ
        ≤ C * Real.sqrt δ := htot
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hC_pos)
      _ = ε := mul_div_cancel₀ _ (ne_of_gt hC_pos)
  -- Fixed point `y` of the one-player game `G.fixTribune t`
  obtain ⟨y, ⟨hy_box, hy_fp⟩, _⟩ :=
    exists_unique_discounted_fixedPoint (G.fixTribune t) B W δ hW le_rfl hd_pos hd1 hM
  let g2 := Classical.choice (greedy_exists (G.fixTribune t) ((G.fixTribune t).actionScore y δ))
  have hg2_t : ∀ a, g2.t.val a = t.val a := fun a => Finset.mem_singleton.mp (g2.t.property a)
  have hact_ge : ∀ a, ∀ u ∈ G.nextT a, y a ≤ G.actionScore y δ (t.val u) := by
    intro a u hu
    have h1 := g2.min_s a u hu
    rw [hg2_t u, hg2_t (g2.s.val a)] at h1
    have h2 : (G.fixTribune t).actionScore y δ (t.val (g2.s.val a)) = y a := by
      have hfp := hy_fp a
      unfold Game.discounted GreedyPair.value at hfp
      rw [hg2_t (g2.s.val a)] at hfp
      exact hfp
    exact h2.symm.trans_le h1
  let s_δ : G.DespotPolicy := ⟨g2.s.val, g2.s.property⟩
  have hupper_res : ∀ a, matrixDiscounted (G.roundMatrix s_δ t) y δ a ≤ y a + δ ^ 2 := by
    intro a
    have hfp := hy_fp a
    unfold Game.discounted GreedyPair.value at hfp
    rw [hg2_t (g2.s.val a)] at hfp
    have heq : matrixDiscounted (G.roundMatrix s_δ t) y δ a = y a := hfp
    rw [heq]; nlinarith
  have hlogPayoff_le_y : G.logPayoff s t i ≤ y i + spectralError n B W δ := by
    have h1 := (spectral_comparison_unconditional (G.roundMatrix s_δ t) y B W δ hW le_rfl
      hd_pos hd_quarter hy_box (fun a => ⟨by exact_mod_cast (G.weight_pos _ : 1 ≤ _), hM _⟩)).1
      hupper_res i
    exact (hs_best s_δ i).trans h1
  -- Filtered reachable set `S` keeping transitions where `y` drops by at most `cutHeight W δ`
  let rel : D → D → Prop := fun a b =>
    (∃ u ∈ G.nextT a, 0 < G.weight (t.val u) b) ∧ y a - cutHeight W δ ≤ y b
  let S := reachSet rel i
  have hpot : ∀ a ∈ S, y i - ((n - 1 : ℕ) : ℝ) * cutHeight W δ ≤ y a := by
    intro a ha
    have hreach : Reachable rel i a := (mem_reachSet rel i a).mp ha
    have hneg := reachablePotential (fun u => -y u) (cutHeight W δ)
      (mul_nonneg (by positivity) (cutLog_nonneg W δ hW hd_pos hd_quarter))
      (fun u v ⟨_, hdrop⟩ => by linarith) hreach
    linarith
  -- Restricted lower row inequality for every `a ∈ S` and EVERY legal Despot move `u ∈ G.nextT a`
  have hrow_S : ∀ a ∈ S, ∀ u ∈ G.nextT a,
      Real.exp (y a - 2 * δ) ≤
        ∑ b ∈ S, (G.weight (t.val u) b : ℝ) *
          Real.exp (((1 - δ) * y b - (1 - δ) * y a) / δ) := by
    intro a ha u hu
    let Mp : D → D → ℕ := fun _ j => G.weight (t.val u) j
    have hfull : Real.exp (y a - δ) ≤ ∑ j : D, tiltedEntry Mp y δ a j := by
      have hid := matrixRowIdentity Mp y δ a (ne_of_gt hd_pos) (hm_all (t.val u))
      rw [hid]
      apply Real.exp_le_exp.mpr
      have hdiv : 0 ≤ (G.actionScore y δ (t.val u) - y a) / δ :=
        div_nonneg (by linarith [hact_ge a u hu]) (le_of_lt hd_pos)
      change y a - δ ≤ y a + (G.actionScore y δ (t.val u) - y a) / δ
      linarith
    have hcut : ∀ b, b ∉ S → 0 < Mp a b → y b < y a - cutHeight W δ := by
      intro b hb hpos
      by_contra! hge
      exact hb (reachSet_closed rel i ha ⟨⟨u, hu, hpos⟩, hge⟩)
    exact restrictedLowerRows Mp y W δ hW hd_pos hd_quarter S a (hy_box a).1 (hM (t.val u))
      hfull hcut
  -- Exponential potential `v a = exp((1 - δ) * y a / δ)` and growth rate `r`
  let v : D → ℝ := fun a => Real.exp ((1 - δ) * y a / δ)
  let vmax : ℝ := Real.exp ((1 - δ) * B / δ)
  let r : ℝ := Real.exp (y i - ((n - 1 : ℕ) : ℝ) * cutHeight W δ - 2 * δ)
  have hv_le_max : ∀ a, v a ≤ vmax := fun a =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hy_box a).2 (by linarith)) (le_of_lt hd_pos))
  have hstep_v : ∀ a ∈ S, ∀ u ∈ G.nextT a,
      r * v a ≤ ∑ b ∈ S, (G.weight (t.val u) b : ℝ) * v b := by
    intro a ha u hu
    have hr_row := hrow_S a ha u hu
    have hmul := mul_le_mul_of_nonneg_right hr_row (le_of_lt (Real.exp_pos ((1 - δ) * y a / δ)))
    rw [Finset.sum_mul] at hmul
    have hrhs : ∑ b ∈ S, (G.weight (t.val u) b : ℝ) *
        Real.exp (((1 - δ) * y b - (1 - δ) * y a) / δ) *
        Real.exp ((1 - δ) * y a / δ) = ∑ b ∈ S, (G.weight (t.val u) b : ℝ) * v b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hrhs] at hmul
    have hlhs : r * v a ≤ Real.exp (y a - 2 * δ) * v a := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      apply Real.exp_le_exp.mpr
      linarith [hpot a ha]
    exact hlhs.trans hmul
  -- 3-line induction on `k`: `(v a / vmax) * r ^ k ≤ historyWeight G σ t.toHistory k h a` for `a ∈ S`
  have hind : ∀ k : ℕ, ∀ (h : List D) (a : D), a ∈ S →
      (v a / vmax) * r ^ k ≤ historyWeight G σ (TribunePolicy.toHistory t) k h a := by
    intro k
    induction k with
    | zero =>
      intro h a _
      simp only [historyWeight, pow_zero, mul_one]
      exact (div_le_one (Real.exp_pos _)).mpr (hv_le_max a)
    | succ k ih =>
      intro h a ha
      unfold historyWeight
      set u := (σ h a).val
      have hu : u ∈ G.nextT a := (σ h a).property
      have hterm : ∀ j : D, 0 ≤ (G.weight (t.val u) j : ℝ) *
          historyWeight G σ (TribunePolicy.toHistory t) k (h ++ [a]) j := fun j =>
        mul_nonneg (Nat.cast_nonneg _) (historyWeight_nonneg G _ _ k _ _)
      calc (v a / vmax) * r ^ (k + 1)
          = (r * v a) * (r ^ k / vmax) := by rw [pow_succ']; ring
        _ ≤ (∑ b ∈ S, (G.weight (t.val u) b : ℝ) * v b) * (r ^ k / vmax) :=
            mul_le_mul_of_nonneg_right (hstep_v a ha u hu) (by positivity)
        _ = ∑ b ∈ S, (G.weight (t.val u) b : ℝ) * ((v b / vmax) * r ^ k) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _; ring
        _ ≤ ∑ b ∈ S, (G.weight (t.val u) b : ℝ) *
              historyWeight G σ (TribunePolicy.toHistory t) k (h ++ [a]) b :=
            Finset.sum_le_sum fun b hb =>
              mul_le_mul_of_nonneg_left (ih (h ++ [a]) b hb) (Nat.cast_nonneg _)
        _ ≤ ∑ j : D, (G.weight (t.val u) j : ℝ) *
              historyWeight G σ (TribunePolicy.toHistory t) k (h ++ [a]) j :=
            Finset.sum_le_univ_sum_of_nonneg hterm
  have hiS : i ∈ S := (mem_reachSet rel i i).mpr (reachable_refl rel i)
  have hr_le_pay : r ≤ historyPayoff G σ (TribunePolicy.toHistory t) i :=
    le_limsup_of_mul_pow_le (div_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
      hbdd (fun k => hind k [] i hiS)
  refine le_trans ?_ hr_le_pay
  apply Real.exp_le_exp.mpr
  linarith [hlogPayoff_le_y, herr_small]

/-- Full history-dependent optimality of any positional saddle:
if `(s, t)` is a statewise positional saddle of `G`, then `s` and `t` are
simultaneously optimal at every initial state against ALL history-dependent opponents! -/
theorem positional_saddle_optimal_against_history {D T P : Type*} [Fintype D] [Fintype P]
    (G : Game D T P) (s : G.DespotPolicy) (t : G.TribunePolicy)
    (hsaddle : (∀ t' : G.TribunePolicy, ∀ i, G.logPayoff s t' i ≤ G.logPayoff s t i) ∧
               (∀ s' : G.DespotPolicy, ∀ i, G.logPayoff s t i ≤ G.logPayoff s' t i)) :
    (∀ (τ : TribuneHistoryStrategy G) (i : D),
      historyPayoff G (DespotPolicy.toHistory s) τ i ≤
      historyPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i) ∧
    (∀ (σ : DespotHistoryStrategy G) (i : D),
      historyPayoff G (DespotPolicy.toHistory s) (TribunePolicy.toHistory t) i ≤
      historyPayoff G σ (TribunePolicy.toHistory t) i) := by
  constructor
  · intro τ i
    rw [historyPayoff_positional]
    exact historyPayoff_le_of_positional_bestResponse G s t hsaddle.1 τ i
  · intro σ i
    rw [historyPayoff_positional]
    exact historyPayoff_ge_of_positional_bestResponse G s t hsaddle.2 σ i

end EntropyGames
