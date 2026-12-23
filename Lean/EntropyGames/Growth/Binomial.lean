import EntropyGames.Growth.LevelComparison
import Mathlib.Analysis.SpecialFunctions.Choose

/-! Finite arrays in the binomial basis. The highest nonzero coefficient controls the sign. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical Topology

noncomputable def binEval (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  ∑ q ∈ Finset.range N, u q * (k.choose q : ℝ)

def Leading (N : ℕ) (u : ℕ → ℝ) (d : ℕ) :=
  d < N ∧ 0 < u d ∧ ∀ q < N, d < q → u q = 0

def LexNonneg (N : ℕ) (u : ℕ → ℝ) :=
  (∀ q < N, u q = 0) ∨ ∃ d, Leading N u d

theorem bin_shift (N : ℕ) (u : ℕ → ℝ) (hu : u N = 0) (k : ℕ) :
    binEval N u (k+1) = binEval N (fun q => u q + u (q+1)) k := by
  let f q := u q * ((k+1).choose q : ℝ) - u q * (k.choose q : ℝ)
  have h₀ : f 0 = 0 := by simp [f]
  have h₁ (q) : f (q+1) = u (q+1) * (k.choose q : ℝ) := by
    simp only [f,Nat.choose_succ_succ,Nat.cast_add]
    ring
  have hh : ∑ q ∈ Finset.range N, f q = ∑ q ∈ Finset.range N, u (q+1) * (k.choose q : ℝ) := by
    calc
      _ = ∑ q ∈ Finset.range (N+1), f q := by simp [Finset.sum_range_succ,f,hu]
      _ = _ := by simp [Finset.sum_range_succ',h₀,h₁]
  simp only [f,Finset.sum_sub_distrib] at hh
  unfold binEval
  simp only [add_mul,Finset.sum_add_distrib]
  linarith

private theorem choose_ratio (q d : ℕ) (h : q ≤ d) :
    Tendsto (fun k : ℕ => (k.choose q : ℝ) / (k:ℝ)^d) atTop
      (𝓝 (if q = d then 1 / (q.factorial:ℝ) else 0)) := by
  have hp : ∀ᶠ k : ℕ in atTop, 0 < (k:ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact_mod_cast (show 0 < k by omega)
  have he := (isEquivalent_choose q).div
    (Asymptotics.IsEquivalent.refl (u := fun k : ℕ => (k:ℝ)^d))
  apply he.tendsto_nhds_iff.mpr
  rcases h.eq_or_lt with heq | hlt
  · subst d
    simp only [↓reduceIte]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with k hk
    dsimp
    field_simp
  simp only [hlt.ne,↓reduceIte]
  have hh := (tendsto_pow_atTop (α := ℝ) (show d-q ≠ 0 by omega)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz := hh.inv_tendsto_atTop.const_mul (1/(q.factorial:ℝ))
  rw [mul_zero] at hz
  refine hz.congr' ?_
  filter_upwards [hp] with k hk
  dsimp
  conv_rhs => rhs; rw [← Nat.add_sub_of_le h,pow_add]
  field_simp

theorem bin_limit {N d : ℕ} {u : ℕ → ℝ} (h : Leading N u d) :
    Tendsto (fun k => binEval N u k / (k:ℝ)^d) atTop (𝓝 (u d / (d.factorial:ℝ))) := by
  let v (q : ℕ) := if q = d then u d / (d.factorial:ℝ) else 0
  have hv : ∑ q ∈ Finset.range N, v q = u d / (d.factorial:ℝ) := by
    simp [v,h.1]
  rw [← hv]
  simp only [binEval,Finset.sum_div,mul_div_assoc]
  apply tendsto_finsetSum
  intro q hq
  by_cases he : q ≤ d
  · have hh := (choose_ratio q d he).const_mul (u q)
    by_cases eq : q = d
    · subst q; simpa [v,div_eq_mul_inv] using hh
    simpa [v,eq] using hh
  have hz := h.2.2 q (Finset.mem_range.mp hq) (lt_of_not_ge he)
  simp [hz,v,ne_of_gt (lt_of_not_ge he)]

theorem eventual_bin_sign {N : ℕ} {u : ℕ → ℝ} (h : LexNonneg N u) :
    ∀ᶠ k in atTop, 0 ≤ binEval N u k := by
  rcases h with hz | ⟨d,hd⟩
  · exact Eventually.of_forall fun k => (Finset.sum_nonneg fun q hq => by
      rw [hz q (Finset.mem_range.mp hq),zero_mul])
  have hp := hd.2.1
  have hh := (bin_limit hd).eventually (lt_mem_nhds
    (show 0 < u d / (d.factorial:ℝ) by positivity))
  filter_upwards [hh] with k hk
  by_contra! hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hn.le (by positivity))) hk

variable {D : Type} [Fintype D] {r : D → ℝ} {d : D → ℕ} {N : ℕ} {u : D → ℕ → ℝ}

noncomputable def binVector (N : ℕ) (r : D → ℝ) (u : D → ℕ → ℝ) (k : ℕ) (i : D) :=
  binEval N (u i) k * r i ^ k

theorem bin_fits (hr : ∀ i, 0 < r i) (hu : ∀ i, Leading N (u i) (d i)) :
    ∃ B : ℝ, ∀ C ≥ B, 0 < C → Fits r d C (binVector N r u) := by
  let a i := u i (d i) / ((d i).factorial:ℝ)
  have hp i : 0 < a i := by
    have hh := (hu i).2.1
    unfold a
    positivity
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => max (a i + 1) (2 / a i))).bddAbove
  refine ⟨B,?_⟩
  intro C hC hc
  unfold Fits
  rw [eventually_all]
  intro i
  have hmax : max (a i + 1) (2 / a i) ≤ C := (hB (Set.mem_range_self i)).trans hC
  obtain ⟨hi,hj⟩ := max_le_iff.mp hmax
  have hm := (div_le_iff₀ (hp i)).mp hj
  have ht : Tendsto (fun k => binEval N (u i) k / (k:ℝ)^(d i)) atTop (𝓝 (a i)) :=
    bin_limit (hu i)
  filter_upwards [ht.eventually (lt_mem_nhds (show a i/2 < a i by linarith [hp i])),
    ht.eventually (gt_mem_nhds (show a i < C by linarith)),eventually_ge_atTop 1] with k hl hh hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hpow := pow_pos hk' (d i)
  have hl' := (lt_div_iff₀ hpow).mp hl
  have hh' := (div_lt_iff₀ hpow).mp hh
  have hlow : (k:ℝ)^d i ≤ C * binEval N (u i) k := by
    linarith only [mul_le_mul_of_nonneg_right hm hpow.le,mul_lt_mul_of_pos_left hl' hc]
  unfold binVector profile
  rw [← mul_assoc C,← mul_assoc C]
  exact ⟨mul_le_mul_of_nonneg_right hlow (pow_pos (hr i) k).le,
    mul_le_mul_of_nonneg_right hh'.le (pow_pos (hr i) k).le⟩

end EntropyGames.Growth
