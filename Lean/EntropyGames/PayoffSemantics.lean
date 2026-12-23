import EntropyGames.MainTheorems
import EntropyGames.MatrixRadiusLaws
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator

/-- Total weight `R_i^k(M)` of all length-`k` paths starting at state `i`
under the nonnegative integer round matrix `M`. -/
def roundHistoryWeight {I : Type*} [Fintype I] (M : I → I → ℕ) : ℕ → I → ℝ
  | 0, _ => 1
  | k + 1, i => ∑ j : I, (M i j : ℝ) * roundHistoryWeight M k j

private lemma submatrix_real_pow_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → I → ℕ) (S : Finset I) (k : ℕ)
    (a b : {x // x ∈ S}) :
    0 ≤ ((Matrix.of fun u v : {x // x ∈ S} => (M u.val v.val : ℝ)) ^ k) a b := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero]
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun c _ =>
      mul_nonneg (ih a c) (Nat.cast_nonneg _)

private lemma submatrix_complex_pow_eq_ofReal {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → I → ℕ) (S : Finset I) (k : ℕ)
    (a b : {x // x ∈ S}) :
    ((Matrix.of fun u v : {x // x ∈ S} => (M u.val v.val : ℂ)) ^ k) a b =
      (((Matrix.of fun u v : {x // x ∈ S} => (M u.val v.val : ℝ)) ^ k) a b : ℂ) := by
  induction k generalizing a b with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [ih a c, Complex.ofReal_mul]
    simp

/-- For every state `a` in the reachable set `U = reachSet (fun u v => 0 < M u v) i`,
the length-`k` history weight `roundHistoryWeight M k a` equals the `a`-th row sum of `M[U]^k`. -/
theorem roundHistoryWeight_eq_submatrix_rowSum {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → I → ℕ) (i : I) (k : ℕ) :
    let U := reachSet (fun u v => 0 < M u v) i
    let B : Matrix {x // x ∈ U} {x // x ∈ U} ℝ :=
      Matrix.of fun u v => (M u.val v.val : ℝ)
    ∀ a : {x // x ∈ U}, roundHistoryWeight M k a.val = ∑ b : {x // x ∈ U}, (B ^ k) a b := by
  intro U B
  induction k with
  | zero =>
    intro a
    simp [roundHistoryWeight, Matrix.one_apply]
  | succ k ih =>
    intro a
    rw [roundHistoryWeight, pow_succ']
    have hsum_eq : ∑ j : I, (M a.val j : ℝ) * roundHistoryWeight M k j =
        ∑ c : {x // x ∈ U}, (M a.val c.val : ℝ) * roundHistoryWeight M k c.val := by
      rw [← Finset.sum_subtype U (fun _ => Iff.rfl)
        (fun j => (M a.val j : ℝ) * roundHistoryWeight M k j)]
      symm
      apply Finset.sum_subset (Finset.subset_univ U)
      intro j _ hjU
      by_cases hz : M a.val j = 0
      · simp [hz]
      · exfalso
        exact hjU (reachSet_closed (fun u v => 0 < M u v) i a.property (Nat.pos_of_ne_zero hz))
    rw [hsum_eq]
    calc ∑ c : {x // x ∈ U}, (M a.val c.val : ℝ) * roundHistoryWeight M k c.val
        = ∑ c : {x // x ∈ U}, B a c * ∑ b : {x // x ∈ U}, (B ^ k) c b := by
          apply Finset.sum_congr rfl
          intro c _
          rw [ih c]; rfl
      _ = ∑ c : {x // x ∈ U}, ∑ b : {x // x ∈ U}, B a c * (B ^ k) c b := by
          apply Finset.sum_congr rfl
          intro c _; rw [Finset.mul_sum]
      _ = ∑ b : {x // x ∈ U}, ∑ c : {x // x ∈ U}, B a c * (B ^ k) c b :=
          Finset.sum_comm
      _ = ∑ b : {x // x ∈ U}, (B * B ^ k) a b := by
          apply Finset.sum_congr rfl
          intro b _; rw [Matrix.mul_apply]

private lemma submatrix_pow_ge_one_of_path {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → I → ℕ) (i : I) :
    let U := reachSet (fun u v => 0 < M u v) i
    let B : Matrix {x // x ∈ U} {x // x ∈ U} ℝ :=
      Matrix.of fun u v => (M u.val v.val : ℝ)
    letI : Quiver I := relationQuiver (fun u v => 0 < M u v)
    ∀ (a : {x // x ∈ U}) (bv : I) (hbv : bv ∈ U) (p : Quiver.Path a.val bv),
      1 ≤ (B ^ p.length) a ⟨bv, hbv⟩ := by
  intro U B
  let _ : Quiver I := relationQuiver (fun u v => 0 < M u v)
  intro a bv hbv p
  induction p with
  | nil =>
    simp
  | @cons mid dst p e ih =>
    have hmid_reach : Reachable (fun u v => 0 < M u v) i mid := by
      have ha_reach : Reachable (fun u v => 0 < M u v) i a.val := (mem_reachSet _ _ _).mp a.property
      obtain ⟨pa⟩ := ha_reach
      exact ⟨pa.comp p⟩
    have hmid_mem : mid ∈ U := (mem_reachSet _ _ _).mpr hmid_reach
    have hih : 1 ≤ (B ^ p.length) a ⟨mid, hmid_mem⟩ := ih hmid_mem
    have hedge : (1 : ℝ) ≤ B ⟨mid, hmid_mem⟩ ⟨dst, hbv⟩ := by
      have hpos : 0 < M mid dst := e.down
      change (1 : ℝ) ≤ (M mid dst : ℝ)
      exact_mod_cast (Nat.succ_le_of_lt hpos)
    rw [Quiver.Path.length_cons, pow_succ, Matrix.mul_apply]
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (B ^ p.length) a ⟨mid, hmid_mem⟩ * B ⟨mid, hmid_mem⟩ ⟨dst, hbv⟩ :=
          mul_le_mul hih hedge (by norm_num) (by linarith)
      _ ≤ ∑ c : {x // x ∈ U}, (B ^ p.length) a c * B c ⟨dst, hbv⟩ :=
          Finset.single_le_sum (f := fun c : {x // x ∈ U} => (B ^ p.length) a c * B c ⟨dst, hbv⟩)
            (fun c _ => mul_nonneg (submatrix_real_pow_nonneg M U p.length a c) (Nat.cast_nonneg _))
            (Finset.mem_univ (⟨mid, hmid_mem⟩ : {x // x ∈ U}))

private lemma submatrix_rowSum_ge_one {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → I → ℕ) (hm : ∀ a, ∃ b, 0 < M a b) (i : I) (k : ℕ) :
    let U := reachSet (fun u v => 0 < M u v) i
    let B : Matrix {x // x ∈ U} {x // x ∈ U} ℝ :=
      Matrix.of fun u v => (M u.val v.val : ℝ)
    ∀ a : {x // x ∈ U}, 1 ≤ ∑ b : {x // x ∈ U}, (B ^ k) a b := by
  intro U B
  induction k with
  | zero =>
    intro a; simp [Matrix.one_apply]
  | succ k ih =>
    intro a
    obtain ⟨b0, hb0⟩ := hm a.val
    have hb0_mem : b0 ∈ U := reachSet_closed (fun u v => 0 < M u v) i a.property hb0
    rw [pow_succ']
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ B a ⟨b0, hb0_mem⟩ * ∑ b : {x // x ∈ U}, (B ^ k) ⟨b0, hb0_mem⟩ b := by
          apply mul_le_mul (by exact_mod_cast (Nat.succ_le_of_lt hb0)) (ih ⟨b0, hb0_mem⟩)
            (by norm_num) (Nat.cast_nonneg _)
      _ ≤ ∑ c : {x // x ∈ U}, B a c * ∑ b : {x // x ∈ U}, (B ^ k) c b :=
          Finset.single_le_sum (f := fun c : {x // x ∈ U} => B a c * ∑ b : {x // x ∈ U}, (B ^ k) c b)
            (fun c _ => mul_nonneg (Nat.cast_nonneg _)
              (Finset.sum_nonneg fun b _ => submatrix_real_pow_nonneg M U k c b))
            (Finset.mem_univ (⟨b0, hb0_mem⟩ : {x // x ∈ U}))
      _ = ∑ c : {x // x ∈ U}, ∑ b : {x // x ∈ U}, B a c * (B ^ k) c b := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
      _ = ∑ b : {x // x ∈ U}, ∑ c : {x // x ∈ U}, B a c * (B ^ k) c b := Finset.sum_comm
      _ = ∑ b : {x // x ∈ U}, (B * B ^ k) a b := by
          apply Finset.sum_congr rfl; intro b _; rw [Matrix.mul_apply]

/-- Equation (1) of the paper: for any nonnegative integer matrix `M` with positive row sums,
the exponential growth rate `limsup_{k→∞} (R_i^k(M))^(1/k)` equals `stateRadius M i`. -/
theorem limsup_roundHistoryWeight_eq_stateRadius {I : Type*} [Fintype I]
    (M : I → I → ℕ) (hm : ∀ a, ∃ b, 0 < M a b) (i : I) :
    Filter.limsup (fun k : ℕ => (roundHistoryWeight M k i) ^ ((k : ℝ)⁻¹)) Filter.atTop =
      stateRadius M i := by
  classical
  let U := reachSet (fun u v => 0 < M u v) i
  let B : Matrix {x // x ∈ U} {x // x ∈ U} ℝ :=
    Matrix.of fun u v => (M u.val v.val : ℝ)
  let BC : Matrix {x // x ∈ U} {x // x ∈ U} ℂ :=
    Matrix.of fun u v => (M u.val v.val : ℂ)
  have hiU : i ∈ U := (mem_reachSet (fun u v => 0 < M u v) i i).mpr
    (reachable_refl (fun u v => 0 < M u v) i)
  let iU : {x // x ∈ U} := ⟨i, hiU⟩
  have hneU : (Finset.univ : Finset {x // x ∈ U}).Nonempty := ⟨iU, Finset.mem_univ _⟩
  let f : ℕ → ℝ := fun k => (roundHistoryWeight M k i) ^ ((k : ℝ)⁻¹)
  let g : ℕ → ℝ := fun k => (‖BC ^ k‖₊ : ℝ) ^ ((k : ℝ)⁻¹)
  -- Norm of `BC ^ k` equals the maximum row sum of `B ^ k`
  have hnorm_eq : ∀ k : ℕ, ‖BC ^ k‖ =
      ((Finset.univ.sup (fun a : {x // x ∈ U} =>
        ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) : NNReal) : ℝ) := fun k => by
    rw [Matrix.linfty_opNorm_def]
  have hrow_norm : ∀ k (a : {x // x ∈ U}),
      ((∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊ : NNReal) : ℝ) = ∑ b : {x // x ∈ U}, (B ^ k) a b := by
    intro k a
    rw [NNReal.coe_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [coe_nnnorm, submatrix_complex_pow_eq_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (submatrix_real_pow_nonneg M U k a b)]
  -- Gelfand's formula: `g k → stateRadius M i`
  have hstate_eq : stateRadius M i = (spectralRadius ℂ BC).toReal := rfl
  have hg_tendsto : Filter.Tendsto g Filter.atTop (nhds (stateRadius M i)) := by
    rw [hstate_eq]
    have hgel := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius BC
    have hfin : spectralRadius ℂ BC ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnnorm BC) ENNReal.coe_lt_top)
    have htoReal := (ENNReal.continuousAt_toReal hfin).tendsto.comp hgel
    refine htoReal.congr (fun k => ?_)
    dsimp only [Function.comp_def, g]
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    simp only [one_div]
  -- `1 ≤ stateRadius M i` and `1 ≤ g k`
  have hg_ge1 : ∀ k : ℕ, 1 ≤ g k := by
    intro k
    have h1 : (1 : ℝ) ≤ ‖BC ^ k‖ := by
      rw [hnorm_eq k]
      have hle := Finset.le_sup (f := fun a : {x // x ∈ U} =>
        ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) (Finset.mem_univ iU)
      have hleR : ((∑ b : {x // x ∈ U}, ‖(BC ^ k) iU b‖₊ : NNReal) : ℝ) ≤
          ((Finset.univ.sup (fun a : {x // x ∈ U} =>
            ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) : NNReal) : ℝ) := by exact_mod_cast hle
      rw [hrow_norm k iU] at hleR
      exact (submatrix_rowSum_ge_one M hm i k iU).trans hleR
    dsimp only [g]
    rw [coe_nnnorm]
    exact Real.one_le_rpow h1 (by positivity)
  have hf_ge1 : ∀ k : ℕ, 1 ≤ f k := by
    intro k
    have h1 : 1 ≤ roundHistoryWeight M k i := by
      rw [roundHistoryWeight_eq_submatrix_rowSum M i k iU]
      exact submatrix_rowSum_ge_one M hm i k iU
    exact Real.one_le_rpow h1 (by positivity)
  have hf_le_g : ∀ k : ℕ, f k ≤ g k := by
    intro k
    have h1 : roundHistoryWeight M k i ≤ ‖BC ^ k‖ := by
      rw [roundHistoryWeight_eq_submatrix_rowSum M i k iU, hnorm_eq k, ← hrow_norm k iU]
      exact_mod_cast Finset.le_sup (f := fun a : {x // x ∈ U} =>
        ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) (Finset.mem_univ iU)
    have h0 : 0 ≤ roundHistoryWeight M k i := by
      rw [roundHistoryWeight_eq_submatrix_rowSum M i k iU]
      exact Finset.sum_nonneg fun b _ => submatrix_real_pow_nonneg M U k iU b
    dsimp only [f, g]
    rw [coe_nnnorm]
    exact Real.rpow_le_rpow h0 h1 (by positivity)
  have hrho_ge1 : 1 ≤ stateRadius M i :=
    ge_of_tendsto hg_tendsto (Filter.Eventually.of_forall hg_ge1)
  have hg_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g :=
    hg_tendsto.isBoundedUnder_le
  have hf_bdd_above : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f := by
    obtain ⟨C, hC⟩ := hg_bdd_above
    refine ⟨C, ?_⟩
    rw [Filter.eventually_map] at hC ⊢
    filter_upwards [hC] with k hk
    exact (hf_le_g k).trans hk
  have hf_cobdd_below : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun k => hf_ge1 k)
  -- Prove `limsup f = stateRadius M i` by antisymmetry
  apply le_antisymm
  · -- Upper bound: `limsup f ≤ limsup g = stateRadius M i`
    calc Filter.limsup f Filter.atTop
        ≤ Filter.limsup g Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hf_le_g)
            hf_cobdd_below hg_bdd_above
      _ = stateRadius M i := hg_tendsto.limsup_eq
  · -- Lower bound: `stateRadius M i ≤ limsup f`
    let _ : Quiver I := relationQuiver (fun u v => 0 < M u v)
    have hpath_exists : ∀ u : {x // x ∈ U}, ∃ p : Quiver.Path i u.val, True := by
      intro u
      have hr : Reachable (fun u v => 0 < M u v) i u.val := (mem_reachSet _ _ _).mp u.property
      obtain ⟨p⟩ := hr
      exact ⟨p, trivial⟩
    choose path _ using hpath_exists
    let d : {x // x ∈ U} → ℕ := fun u => (path u).length
    let Dmax : ℕ := Finset.univ.sup d
    -- Key inequality: for any `k ≥ 1`, there is `u` with `f (d u + k) ≥ (g k) ^ (k / (Dmax + k))`
    have hstep : ∀ k : ℕ, 1 ≤ k → ∃ u : {x // x ∈ U},
        (g k) ^ ((k : ℝ) / ((Dmax + k : ℕ) : ℝ)) ≤ f (d u + k) := by
      intro k hk
      obtain ⟨u, _, hu_max⟩ := Finset.exists_max_image Finset.univ
        (fun a : {x // x ∈ U} => ∑ b : {x // x ∈ U}, (B ^ k) a b) hneU
      refine ⟨u, ?_⟩
      have hnorm_le_u : ‖BC ^ k‖ ≤ ∑ b : {x // x ∈ U}, (B ^ k) u b := by
        rw [hnorm_eq k]
        have hsup_le : Finset.univ.sup (fun a : {x // x ∈ U} =>
            ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) ≤
            ∑ b : {x // x ∈ U}, ‖(BC ^ k) u b‖₊ := by
          apply Finset.sup_le
          intro a _
          have := hu_max a (Finset.mem_univ a)
          rw [← hrow_norm k a, ← hrow_norm k u] at this
          exact_mod_cast this
        have hsupR : ((Finset.univ.sup (fun a : {x // x ∈ U} =>
            ∑ b : {x // x ∈ U}, ‖(BC ^ k) a b‖₊) : NNReal) : ℝ) ≤
            ((∑ b : {x // x ∈ U}, ‖(BC ^ k) u b‖₊ : NNReal) : ℝ) := by exact_mod_cast hsup_le
        rwa [hrow_norm k u] at hsupR
      have hweight_ge : ∑ b : {x // x ∈ U}, (B ^ k) u b ≤ roundHistoryWeight M (d u + k) i := by
        rw [roundHistoryWeight_eq_submatrix_rowSum M i (d u + k) iU, pow_add]
        have h1 : 1 ≤ (B ^ (d u)) iU u :=
          submatrix_pow_ge_one_of_path M i iU u.val u.property (path u)
        calc ∑ b : {x // x ∈ U}, (B ^ k) u b
            = 1 * ∑ b : {x // x ∈ U}, (B ^ k) u b := (one_mul _).symm
          _ ≤ (B ^ (d u)) iU u * ∑ b : {x // x ∈ U}, (B ^ k) u b :=
              mul_le_mul_of_nonneg_right h1
                (Finset.sum_nonneg fun b _ => submatrix_real_pow_nonneg M U k u b)
          _ ≤ ∑ c : {x // x ∈ U}, (B ^ (d u)) iU c * ∑ b : {x // x ∈ U}, (B ^ k) c b :=
              Finset.single_le_sum
                (fun c _ => mul_nonneg (submatrix_real_pow_nonneg M U (d u) iU c)
                  (Finset.sum_nonneg fun b _ => submatrix_real_pow_nonneg M U k c b))
                (Finset.mem_univ u)
          _ = ∑ c : {x // x ∈ U}, ∑ b : {x // x ∈ U}, (B ^ (d u)) iU c * (B ^ k) c b := by
              apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
          _ = ∑ b : {x // x ∈ U}, ∑ c : {x // x ∈ U}, (B ^ (d u)) iU c * (B ^ k) c b :=
              Finset.sum_comm
          _ = ∑ b : {x // x ∈ U}, (B ^ (d u) * B ^ k) iU b := by
              apply Finset.sum_congr rfl; intro b _; rw [Matrix.mul_apply]
      have hdu_le : d u ≤ Dmax := Finset.le_sup (Finset.mem_univ u)
      have hratio : (k : ℝ) / ((Dmax + k : ℕ) : ℝ) ≤ (k : ℝ) / ((d u + k : ℕ) : ℝ) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg k) (by positivity)
        exact_mod_cast Nat.add_le_add_right hdu_le k
      calc (g k) ^ ((k : ℝ) / ((Dmax + k : ℕ) : ℝ))
          ≤ (g k) ^ ((k : ℝ) / ((d u + k : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (hg_ge1 k) hratio
        _ = (‖BC ^ k‖) ^ (((d u + k : ℕ) : ℝ)⁻¹) := by
            dsimp only [g]
            rw [coe_nnnorm, ← Real.rpow_mul (norm_nonneg _)]
            congr 1
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hk0]
        _ ≤ (roundHistoryWeight M (d u + k) i) ^ (((d u + k : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow (norm_nonneg _) (hnorm_le_u.trans hweight_ge) (by positivity)
    -- Show `(g k) ^ (k / (Dmax + k)) → stateRadius M i`
    have hratio_tendsto : Filter.Tendsto (fun k : ℕ => (k : ℝ) / ((Dmax + k : ℕ) : ℝ))
        Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - (Dmax : ℝ) / ((Dmax : ℝ) + (k : ℝ)))
          Filter.atTop (nhds (1 - 0)) := by
        apply Filter.Tendsto.const_sub
        apply tendsto_const_nhds.div_atTop
        exact Filter.tendsto_atTop_add_const_left Filter.atTop (Dmax : ℝ) tendsto_natCast_atTop_atTop
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hpos : (Dmax : ℝ) + (k : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_add]
      field_simp [hpos]
      ring
    have hlower_tendsto : Filter.Tendsto
        (fun k : ℕ => (g k) ^ ((k : ℝ) / ((Dmax + k : ℕ) : ℝ)))
        Filter.atTop (nhds (stateRadius M i)) := by
      have h := hg_tendsto.rpow hratio_tendsto (Or.inl (by linarith))
      rwa [Real.rpow_one] at h
    -- Conclude `stateRadius M i ≤ limsup f`
    apply le_of_forall_lt_imp_le_of_dense
    intro r hr
    apply Filter.le_limsup_of_frequently_le _ hf_bdd_above
    rw [Filter.frequently_atTop]
    intro N
    have hev : ∀ᶠ k : ℕ in Filter.atTop, r < (g k) ^ ((k : ℝ) / ((Dmax + k : ℕ) : ℝ)) :=
      hlower_tendsto.eventually (lt_mem_nhds hr)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K, hK⟩ := hev
    let k := max (max N 1) K
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) (le_max_left _ K)
    have hkN : N ≤ k := le_trans (le_max_left N 1) (le_max_left _ K)
    have hkK : K ≤ k := le_max_right _ K
    obtain ⟨u, hu⟩ := hstep k hk1
    exact ⟨d u + k, by omega, le_of_lt (lt_of_lt_of_le (hK k hkK) hu)⟩

/-- Equation (1) directly for the game's `logPayoff`. -/
theorem game_logPayoff_eq_log_limsup {D T P : Type*} [Fintype D]
    (G : Game D T P) (s : G.DespotPolicy) (t : G.TribunePolicy) (i : D) :
    G.logPayoff s t i =
      Real.log (Filter.limsup
        (fun k : ℕ => (roundHistoryWeight (G.roundMatrix s t) k i) ^ ((k : ℝ)⁻¹))
        Filter.atTop) := by
  have hm : ∀ a, ∃ b, 0 < G.roundMatrix s t a b := by
    intro a
    by_contra! h
    have hz : ∀ b, G.roundMatrix s t a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hp := G.weight_pos (t.val (s.val a))
    simp [Game.roundMatrix] at hz
    simp [hz] at hp
  rw [limsup_roundHistoryWeight_eq_stateRadius (G.roundMatrix s t) hm i]
  rfl

/-- Scaling a nonnegative integer matrix by a positive integer `K` scales its
statewise spectral radius by `K`. -/
theorem stateRadius_scale {I : Type*} [Fintype I]
    (M : I → I → ℕ) (K : ℕ) (hK : 0 < K) (i : I) :
    stateRadius (fun a b => K * M a b) i = (K : ℝ) * stateRadius M i := by
  classical
  have hrel : (fun a b => 0 < K * M a b) = (fun a b => 0 < M a b) := by
    funext a b
    exact propext ⟨fun h => Nat.pos_of_mul_pos_left h, fun h => Nat.mul_pos hK h⟩
  have hU : reachSet (fun a b => 0 < K * M a b) i = reachSet (fun a b => 0 < M a b) i := by
    rw [hrel]
  unfold stateRadius principalRadius
  rw [hU]
  set U := reachSet (fun a b => 0 < M a b) i
  let A : Matrix {x // x ∈ U} {x // x ∈ U} ℂ := Matrix.of fun u v => (M u.val v.val : ℂ)
  let KA : Matrix {x // x ∈ U} {x // x ∈ U} ℂ :=
    Matrix.of fun u v => ((K * M u.val v.val : ℕ) : ℂ)
  have hKA_eq : KA = ((K : ℂ)) • A := by
    ext u v
    simp [KA, A]
  have hpow : ∀ k : ℕ, ‖KA ^ k‖₊ = (K : NNReal) ^ k * ‖A ^ k‖₊ := by
    intro k
    rw [hKA_eq, smul_pow, nnnorm_smul, nnnorm_pow, Complex.nnnorm_natCast]
  have hgelA := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius A
  have hgelKA := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius KA
  have hfinA : spectralRadius ℂ A ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnnorm A) ENNReal.coe_lt_top)
  have hfinKA : spectralRadius ℂ KA ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnnorm KA) ENNReal.coe_lt_top)
  have htA : Filter.Tendsto (fun k : ℕ => (‖A ^ k‖₊ : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds (spectralRadius ℂ A).toReal) := by
    refine ((ENNReal.continuousAt_toReal hfinA).tendsto.comp hgelA).congr (fun k => ?_)
    dsimp only [Function.comp_def]
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    simp only [one_div]
  have htKA : Filter.Tendsto (fun k : ℕ => (‖KA ^ k‖₊ : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds (spectralRadius ℂ KA).toReal) := by
    refine ((ENNReal.continuousAt_toReal hfinKA).tendsto.comp hgelKA).congr (fun k => ?_)
    dsimp only [Function.comp_def]
    rw [← ENNReal.toReal_rpow, ENNReal.coe_toReal]
    simp only [one_div]
  have htKA' : Filter.Tendsto (fun k : ℕ => (‖KA ^ k‖₊ : ℝ) ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds ((K : ℝ) * (spectralRadius ℂ A).toReal)) := by
    refine (htA.const_mul (K : ℝ)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [hpow k, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg K),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  exact tendsto_nhds_unique htKA htKA'

/-- Scaling all weights of a finite entropy game by a positive integer `K`
(modeling clearing a common denominator for rational-weight entropy games). -/
def Game.scale {D T P : Type*} [Fintype D] (G : Game D T P) (K : ℕ) (hK : 0 < K) :
    Game D T P where
  nextT := G.nextT
  nextP := G.nextP
  weight := fun p j => K * G.weight p j
  nextT_nonempty := G.nextT_nonempty
  nextP_nonempty := G.nextP_nonempty
  weight_pos := fun p => by
    rw [← Finset.mul_sum]
    exact Nat.mul_pos hK (G.weight_pos p)

/-- Scaling a game's weights by `K > 0` shifts every `logPayoff` by `log K`. -/
theorem scaledGame_logPayoff {D T P : Type*} [Fintype D]
    (G : Game D T P) (K : ℕ) (hK : 0 < K)
    (s : G.DespotPolicy) (t : G.TribunePolicy) (i : D) :
    (G.scale K hK).logPayoff s t i = Real.log (K : ℝ) + G.logPayoff s t i := by
  unfold Game.logPayoff
  change Real.log (stateRadius (fun a b => K * G.roundMatrix s t a b) i) =
    Real.log (K : ℝ) + Real.log (stateRadius (G.roundMatrix s t) i)
  rw [stateRadius_scale (G.roundMatrix s t) K hK i]
  have hm : ∀ a, ∃ b, 0 < G.roundMatrix s t a b := by
    intro a
    by_contra! h
    have hz : ∀ b, G.roundMatrix s t a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hp := G.weight_pos (t.val (s.val a))
    simp [Game.roundMatrix] at hz
    simp [hz] at hp
  have hrho_ge1 : (1 : ℝ) ≤ stateRadius (G.roundMatrix s t) i :=
    stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s t) hm i
  exact Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)) (by linarith)

/-- Scaling all weights by a positive common denominator preserves the exact set of
simultaneously optimal positional strategies. -/
theorem scaledGame_optimal_iff {D T P : Type*} [Fintype D]
    (G : Game D T P) (K : ℕ) (hK : 0 < K)
    (s : G.DespotPolicy) (t : G.TribunePolicy) :
    ((∀ t' : G.TribunePolicy, ∀ i,
        (G.scale K hK).logPayoff s t' i ≤ (G.scale K hK).logPayoff s t i) ∧
     (∀ s' : G.DespotPolicy, ∀ i,
        (G.scale K hK).logPayoff s t i ≤ (G.scale K hK).logPayoff s' t i)) ↔
    ((∀ t' : G.TribunePolicy, ∀ i, G.logPayoff s t' i ≤ G.logPayoff s t i) ∧
     (∀ s' : G.DespotPolicy, ∀ i, G.logPayoff s t i ≤ G.logPayoff s' t i)) := by
  constructor <;> intro ⟨h1, h2⟩ <;> constructor
  · intro t' i
    have := h1 t' i
    rw [scaledGame_logPayoff G K hK s t' i, scaledGame_logPayoff G K hK s t i] at this
    linarith
  · intro s' i
    have := h2 s' i
    rw [scaledGame_logPayoff G K hK s t i, scaledGame_logPayoff G K hK s' t i] at this
    linarith
  · intro t' i
    rw [scaledGame_logPayoff G K hK s t' i, scaledGame_logPayoff G K hK s t i]
    linarith [h1 t' i]
  · intro s' i
    rw [scaledGame_logPayoff G K hK s t i, scaledGame_logPayoff G K hK s' t i]
    linarith [h2 s' i]

end EntropyGames
