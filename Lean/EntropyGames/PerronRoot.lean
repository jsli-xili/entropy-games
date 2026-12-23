import EntropyGames.MatrixRadiusLaws
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator NNReal ENNReal
open Filter Topology

/-- If `z ∈ resolventSet ℂ A` and `λ₀ ∈ spectrum ℂ A`, then `1 ≤ ‖z - λ₀‖ * ‖resolvent A z‖`. -/
theorem one_le_dist_mul_norm_resolvent {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} {z lam : ℂ}
    (hz : z ∈ resolventSet ℂ a) (hlam : lam ∈ spectrum ℂ a) :
    1 ≤ ‖z - lam‖ * ‖resolvent a z‖ := by
  by_contra hlt
  push Not at hlt
  have hnorm : ‖(z - lam) • resolvent a z‖ < 1 := by
    rwa [norm_smul]
  have hu1 : IsUnit (1 - (z - lam) • resolvent a z) :=
    isUnit_one_sub_of_norm_lt_one hnorm
  have hu2 : IsUnit (algebraMap ℂ A z - a) := hz
  have hprod : IsUnit ((algebraMap ℂ A z - a) * (1 - (z - lam) • resolvent a z)) :=
    hu2.mul hu1
  have hmul : (algebraMap ℂ A z - a) * resolvent a z = 1 := by
    rw [resolvent, Ring.mul_inverse_cancel _ hu2]
  have heq : (algebraMap ℂ A z - a) * (1 - (z - lam) • resolvent a z) =
      algebraMap ℂ A lam - a := by
    rw [mul_sub, mul_one, mul_smul_comm, hmul, ← Algebra.algebraMap_eq_smul_one, map_sub]
    abel
  rw [heq] at hprod
  exact hlam hprod

/-- For `‖z‖ > (spectralRadius ℂ a).toReal`, the series `∑' k, (z ^ (k + 1))⁻¹ • a ^ k`
is summable and equals `resolvent a z`. -/
theorem hasSum_resolvent_of_spectralRadius_lt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (a : A) {z : ℂ}
    (hfin : spectralRadius ℂ a ≠ ⊤)
    (hz : (spectralRadius ℂ a).toReal < ‖z‖) :
    HasSum (fun k : ℕ => (z ^ (k + 1))⁻¹ • a ^ k) (resolvent a z) := by
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt ENNReal.toReal_nonneg hz
  have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
  set r : ℝ := (spectralRadius ℂ a).toReal
  set q : ℝ := (r + ‖z‖) / 2
  have hrq : r < q := by dsimp [q]; linarith
  have hqz : q < ‖z‖ := by dsimp [q]; linarith
  have hq0 : 0 < q := lt_of_le_of_lt ENNReal.toReal_nonneg hrq
  have hgelfand := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a
  have hltE : spectralRadius ℂ a < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_lt_ofReal_iff hq0 |>.mpr hrq
  have hev : ∀ᶠ k : ℕ in atTop,
      (‖a ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ)) < ENNReal.ofReal q :=
    hgelfand.eventually (gt_mem_nhds hltE)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have hbound : ∀ k ≥ max N 1, ‖(z ^ (k + 1))⁻¹ • a ^ k‖ ≤ ‖z‖⁻¹ * (q / ‖z‖) ^ k := by
    intro k hk
    have hkN : N ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := hN k hkN
    have hpowE : (‖a ^ k‖₊ : ℝ≥0∞) ≤ (ENNReal.ofReal q) ^ k := by
      have hle := ENNReal.rpow_le_rpow (le_of_lt h1) (le_of_lt hkpos)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hkpos), ENNReal.rpow_one,
        ENNReal.rpow_natCast] at hle
      exact hle
    have hpowR : ‖a ^ k‖ ≤ q ^ k := by
      have := ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hpowE
      simpa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (le_of_lt hq0)] using this
    rw [norm_smul, norm_inv, norm_pow, pow_succ', mul_inv, mul_assoc]
    have hle : ‖z‖⁻¹ * ((‖z‖ ^ k)⁻¹ * ‖a ^ k‖) ≤ ‖z‖⁻¹ * ((‖z‖ ^ k)⁻¹ * q ^ k) := by
      gcongr
    have hrew : (‖z‖ ^ k)⁻¹ * q ^ k = (q / ‖z‖) ^ k := by
      rw [← inv_pow, ← mul_pow, inv_mul_eq_div]
    rwa [hrew] at hle
  have hgeom : Summable (fun k : ℕ => ‖z‖⁻¹ * (q / ‖z‖) ^ k) :=
    (summable_geometric_of_lt_one (div_nonneg (le_of_lt hq0) (le_of_lt hzpos))
      ((div_lt_one hzpos).mpr hqz)).mul_left _
  have hsumm : Summable (fun k : ℕ => (z ^ (k + 1))⁻¹ • a ^ k) := by
    refine Summable.of_norm_bounded_eventually_nat (g := fun k => ‖z‖⁻¹ * (q / ‖z‖) ^ k) hgeom ?_
    exact Filter.eventually_atTop.mpr ⟨max N 1, hbound⟩
  set S : A := ∑' k : ℕ, (z ^ (k + 1))⁻¹ • a ^ k
  have hS : HasSum (fun k : ℕ => (z ^ (k + 1))⁻¹ • a ^ k) S := hsumm.hasSum
  have htend_zero : Tendsto (fun k : ℕ => (z ^ k)⁻¹ • a ^ k) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun k : ℕ => ‖(z ^ k)⁻¹ • a ^ k‖) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun k => (q / ‖z‖) ^ k) ?_ ?_
      · refine Filter.eventually_atTop.mpr ⟨max N 1, fun k hk => ?_⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hb := hbound k hk
        rw [norm_smul, norm_inv, norm_pow, pow_succ', mul_inv, mul_assoc] at hb
        rw [norm_smul, norm_inv, norm_pow]
        exact le_of_mul_le_mul_left hb (inv_pos.mpr hzpos)
      · exact tendsto_pow_atTop_nhds_zero_of_lt_one
          (div_nonneg (le_of_lt hq0) (le_of_lt hzpos)) ((div_lt_one hzpos).mpr hqz)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  have hmul_eq : (algebraMap ℂ A z - a) * S = 1 := by
    have hpartial : Tendsto (fun n : ℕ =>
        (algebraMap ℂ A z - a) * ∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k)
        atTop (𝓝 ((algebraMap ℂ A z - a) * S)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hS.tendsto_sum_nat
    have htele : ∀ n : ℕ,
        (algebraMap ℂ A z - a) * ∑ k ∈ Finset.range n, (z ^ (k + 1))⁻¹ • a ^ k =
          1 - (z ^ n)⁻¹ • a ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have hterm : (algebraMap ℂ A z - a) * ((z ^ (n + 1))⁻¹ • a ^ n) =
            (z ^ n)⁻¹ • a ^ n - (z ^ (n + 1))⁻¹ • a ^ (n + 1) := by
          have hz_mul : z * (z ^ (n + 1))⁻¹ = (z ^ n)⁻¹ := by
            rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hzne, one_mul]
          rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            smul_smul, hz_mul, mul_smul_comm, ← pow_succ']
        rw [hterm]
        abel
    have hlim1 : Tendsto (fun n : ℕ => 1 - (z ^ n)⁻¹ • a ^ n) atTop (𝓝 (1 - (0 : A))) :=
      tendsto_const_nhds.sub htend_zero
    simp only [sub_zero] at hlim1
    have hlim2 : Tendsto (fun n : ℕ => 1 - (z ^ n)⁻¹ • a ^ n)
        atTop (𝓝 ((algebraMap ℂ A z - a) * S)) := by
      simpa only [htele] using hpartial
    exact tendsto_nhds_unique hlim2 hlim1
  have hzmem : z ∈ resolventSet ℂ a := by
    apply spectrum.mem_resolventSet_of_spectralRadius_lt
    rw [← ENNReal.ofReal_toReal hfin]
    have hcoe : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; rfl
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff hzpos).mpr hz
  have hSeq : S = resolvent a z := by
    rw [resolvent]
    have hu : IsUnit (algebraMap ℂ A z - a) := hzmem
    calc
      S = 1 * S := (one_mul S).symm
      _ = (Ring.inverse (algebraMap ℂ A z - a) * (algebraMap ℂ A z - a)) * S := by
        rw [Ring.inverse_mul_cancel _ hu]
      _ = Ring.inverse (algebraMap ℂ A z - a) * ((algebraMap ℂ A z - a) * S) := mul_assoc _ _ _
      _ = Ring.inverse (algebraMap ℂ A z - a) := by rw [hmul_eq, mul_one]
  rwa [hSeq] at hS

/-- Entrywise domination of the resolvent of a nonnegative real matrix: for `‖z‖ > ρ(M)`,
`‖(resolvent M z) i j‖ ≤ ‖(resolvent M ‖z‖) i j‖`. -/
theorem norm_resolvent_entry_le {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) {z : ℂ}
    (hz : (spectralRadius ℂ (B.map Complex.ofReal)).toReal < ‖z‖) (i j : n) :
    ‖resolvent (B.map Complex.ofReal) z i j‖ ≤
      ‖resolvent (B.map Complex.ofReal) (‖z‖ : ℂ) i j‖ := by
  let M : Matrix n n ℂ := B.map Complex.ofReal
  have hcomplete : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hfin : spectralRadius ℂ M ≠ ⊤ := spectralRadius_ne_top_matrix M
  have hz' : (spectralRadius ℂ M).toReal < ‖(‖z‖ : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)] using hz
  have hSz := hasSum_resolvent_of_spectralRadius_lt M hfin hz
  have hSr := hasSum_resolvent_of_spectralRadius_lt M hfin hz'
  have hBpow_nonneg : ∀ k : ℕ, ∀ a b : n, 0 ≤ (B ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hB c b)
  have hMpow : ∀ k : ℕ, M ^ k = (B ^ k).map Complex.ofReal := by
    intro k
    induction k with
    | zero => ext a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext a b
      simp [M, Matrix.mul_apply, Matrix.map_apply]
  have heval_cont : Continuous (fun X : Matrix n n ℂ => X i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hSz_ij : HasSum (fun k : ℕ => ((z ^ (k + 1))⁻¹ • (M ^ k)) i j) (resolvent M z i j) :=
    hSz.map (AddMonoidHom.mk' (fun X : Matrix n n ℂ => X i j) (fun _ _ => rfl)) heval_cont
  have hSr_ij : HasSum (fun k : ℕ => (((‖z‖ : ℂ) ^ (k + 1))⁻¹ • (M ^ k)) i j)
      (resolvent M (‖z‖ : ℂ) i j) :=
    hSr.map (AddMonoidHom.mk' (fun X : Matrix n n ℂ => X i j) (fun _ _ => rfl)) heval_cont
  have hterm_norm : ∀ k : ℕ,
      ‖((z ^ (k + 1))⁻¹ • (M ^ k)) i j‖ = (‖z‖ ^ (k + 1))⁻¹ * (B ^ k) i j := by
    intro k
    rw [Matrix.smul_apply, hMpow k, Matrix.map_apply, smul_eq_mul, norm_mul, norm_inv,
      norm_pow, Complex.norm_real, Real.norm_of_nonneg (hBpow_nonneg k i j)]
  have hterm_real : ∀ k : ℕ,
      (((‖z‖ : ℂ) ^ (k + 1))⁻¹ • (M ^ k)) i j =
        (((‖z‖ ^ (k + 1))⁻¹ * (B ^ k) i j : ℝ) : ℂ) := by
    intro k
    rw [Matrix.smul_apply, hMpow k, Matrix.map_apply, smul_eq_mul]
    push_cast
    rfl
  have hSr_real : HasSum (fun k : ℕ => (‖z‖ ^ (k + 1))⁻¹ * (B ^ k) i j)
      (resolvent M (‖z‖ : ℂ) i j).re := by
    have hre := hSr_ij.map Complex.reAddGroupHom Complex.continuous_re
    convert hre using 1
    · ext k
      change (‖z‖ ^ (k + 1))⁻¹ * (B ^ k) i j = ((((‖z‖ : ℂ) ^ (k + 1))⁻¹ • (M ^ k)) i j).re
      rw [hterm_real k, Complex.ofReal_re]
    · rfl
  have hnorm_sum : HasSum (fun k : ℕ => ‖((z ^ (k + 1))⁻¹ • (M ^ k)) i j‖)
      (resolvent M (‖z‖ : ℂ) i j).re := by
    convert hSr_real using 1
    ext k
    exact hterm_norm k
  have hle_re : ‖resolvent M z i j‖ ≤ (resolvent M (‖z‖ : ℂ) i j).re := by
    rw [← hSz_ij.tsum_eq, ← hnorm_sum.tsum_eq]
    exact norm_tsum_le_tsum_norm hnorm_sum.summable
  exact hle_re.trans (Complex.re_le_norm _)

/-- Operator-norm domination of the resolvent of a nonnegative matrix:
`‖resolvent M z‖ ≤ ‖resolvent M ‖z‖‖` for `‖z‖ > ρ(M)`. -/
theorem norm_resolvent_le_real {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) {z : ℂ}
    (hz : (spectralRadius ℂ (B.map Complex.ofReal)).toReal < ‖z‖) :
    ‖resolvent (B.map Complex.ofReal) z‖ ≤ ‖resolvent (B.map Complex.ofReal) (‖z‖ : ℂ)‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  have hsup :
      (Finset.univ.sup fun i : n => ∑ j : n, ‖resolvent (B.map Complex.ofReal) z i j‖₊) ≤
      (Finset.univ.sup fun i : n => ∑ j : n, ‖resolvent (B.map Complex.ofReal) (‖z‖ : ℂ) i j‖₊) := by
    refine Finset.sup_le fun i _ => ?_
    refine le_trans ?_ (Finset.le_sup (f := fun i : n =>
        ∑ j : n, ‖resolvent (B.map Complex.ofReal) (‖z‖ : ℂ) i j‖₊) (Finset.mem_univ i))
    refine Finset.sum_le_sum fun j _ => ?_
    exact_mod_cast norm_resolvent_entry_le B hB hz i j
  exact_mod_cast hsup

/-- Weak Perron–Frobenius theorem: the spectral radius of a nonempty finite nonnegative real
matrix belongs to its complex spectrum. -/
theorem spectralRadius_mem_spectrum_of_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (B : Matrix n n ℝ) (hB : ∀ i j, 0 ≤ B i j) :
    ((spectralRadius ℂ (B.map Complex.ofReal)).toReal : ℂ) ∈
      spectrum ℂ (B.map Complex.ofReal) := by
  let M : Matrix n n ℂ := B.map Complex.ofReal
  have hcomplete : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  have hfin : spectralRadius ℂ M ≠ ⊤ := spectralRadius_ne_top_matrix M
  set r : ℝ := (spectralRadius ℂ M).toReal
  obtain ⟨lam, hlam_mem, hlam_norm⟩ := spectrum.exists_nnnorm_eq_spectralRadius M
  have hlam_abs : ‖lam‖ = r := by
    have := congrArg ENNReal.toReal hlam_norm
    simpa [r] using this
  by_cases hr0 : r = 0
  · have hlam0 : lam = 0 := norm_eq_zero.mp (hlam_abs.trans hr0)
    simpa [hr0, hlam0] using hlam_mem
  have hrpos : 0 < r := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
  by_contra hnot
  have hres : (r : ℂ) ∈ resolventSet ℂ M := by
    simpa [spectrum, M] using hnot
  have hcont : ContinuousAt (fun w : ℂ => ‖resolvent M w‖) (r : ℂ) :=
    continuous_norm.continuousAt.comp (spectrum.hasDerivAt_resolvent_const_left hres).continuousAt
  let seqR : ℕ → ℝ := fun k => (1 + 1 / ((k : ℝ) + 1)) * r
  have hseqR_tend : Tendsto (fun k : ℕ => (seqR k : ℂ)) atTop (𝓝 (r : ℂ)) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto seqR atTop (𝓝 r) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).mul_const r
      simpa [seqR] using this
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h2
  have hnorm_tend : Tendsto (fun k : ℕ => ‖resolvent M (seqR k : ℂ)‖)
      atTop (𝓝 ‖resolvent M (r : ℂ)‖) :=
    hcont.tendsto.comp hseqR_tend
  have hbound_top : ∀ᶠ k : ℕ in atTop,
      ‖resolvent M (seqR k : ℂ)‖ ≤ ‖resolvent M (r : ℂ)‖ + 1 :=
    hnorm_tend.eventually (Iic_mem_nhds (lt_add_one _))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hbound_top
  obtain ⟨m, hm⟩ := exists_nat_gt (r * (‖resolvent M (r : ℂ)‖ + 1))
  let k : ℕ := max K m
  have hkK : K ≤ k := le_max_left K m
  have hkm : m ≤ k := le_max_right K m
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let z : ℂ := ((1 + 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * lam
  have hz_norm : ‖z‖ = seqR k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hlam_abs]
  have hz_gt : r < ‖z‖ := by
    rw [hz_norm]
    dsimp [seqR]
    have h1 : (1 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by
      linarith [one_div_pos.mpr hkpos]
    nlinarith
  have hz_res : z ∈ resolventSet ℂ M := by
    apply spectrum.mem_resolventSet_of_spectralRadius_lt
    rw [← ENNReal.ofReal_toReal hfin]
    have hcoe : (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ := by
      rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z)]; rfl
    rw [hcoe]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hrpos hz_gt)).mpr hz_gt
  have hdist : ‖z - lam‖ = r / ((k : ℝ) + 1) := by
    have hsub : z - lam = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * lam := by
      dsimp [z]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hlam_abs]
    ring
  have hlower := one_le_dist_mul_norm_resolvent hz_res hlam_mem
  have hdom : ‖resolvent M z‖ ≤ ‖resolvent M (seqR k : ℂ)‖ := by
    have := norm_resolvent_le_real B hB hz_gt
    rwa [hz_norm] at this
  have hupper : ‖resolvent M (seqR k : ℂ)‖ ≤ ‖resolvent M (r : ℂ)‖ + 1 := hK k hkK
  have hcomb : 1 ≤ (r / ((k : ℝ) + 1)) * (‖resolvent M (r : ℂ)‖ + 1) := by
    rw [hdist] at hlower
    exact hlower.trans (mul_le_mul_of_nonneg_left (hdom.trans hupper) (by positivity))
  have hcontra : (k : ℝ) + 1 ≤ r * (‖resolvent M (r : ℂ)‖ + 1) := by
    have h1 := mul_le_mul_of_nonneg_left hcomb (le_of_lt hkpos)
    have h2 : ((k : ℝ) + 1) * (r / ((k : ℝ) + 1) * (‖resolvent M (r : ℂ)‖ + 1)) =
        r * (‖resolvent M (r : ℂ)‖ + 1) := by
      field_simp [ne_of_gt hkpos]
    linarith
  have hmle : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkm
  linarith

/-- For any finite nonnegative integer matrix `M` and vertex `i`, `stateRadius M i` is a root
of the complex characteristic polynomial of the reachable principal submatrix `M[U]`. -/
theorem stateRadius_isRoot_charpoly {I : Type*} [Fintype I]
    (M : I → I → ℕ) (i : I) :
    letI := Classical.decEq I
    let U := reachSet (fun a b => 0 < M a b) i
    (Matrix.charpoly (submatrixC (fun a b => (M a b : ℝ)) U)).IsRoot
      (stateRadius M i : ℂ) := by
  classical
  let U := reachSet (fun a b => 0 < M a b) i
  have : Nonempty {a // a ∈ U} := ⟨⟨i, (mem_reachSet _ i i).2 (reachable_refl _ i)⟩⟩
  have hmem : ((spectralRadius ℂ ((submatrixR (fun a b => (M a b : ℝ)) U).map Complex.ofReal)).toReal : ℂ) ∈
      spectrum ℂ ((submatrixR (fun a b => (M a b : ℝ)) U).map Complex.ofReal) :=
    spectralRadius_mem_spectrum_of_nonneg (submatrixR (fun a b => (M a b : ℝ)) U)
      (fun a b => Nat.cast_nonneg _)
  have heq : (submatrixR (fun a b => (M a b : ℝ)) U).map Complex.ofReal =
      submatrixC (fun a b => (M a b : ℝ)) U := rfl
  rw [heq] at hmem
  have hrad : stateRadius M i =
      (spectralRadius ℂ (submatrixC (fun a b => (M a b : ℝ)) U)).toReal :=
    principalRadius_eq_submatrixC (fun a b => (M a b : ℝ)) U
  rw [hrad]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem

end EntropyGames
