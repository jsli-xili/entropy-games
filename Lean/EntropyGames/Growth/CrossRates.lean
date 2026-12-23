import EntropyGames.Growth.Compare
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exponential gaps absorb every fixed power of the horizon, uniformly over finite menus. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical
variable {D T P : Type} [Fintype D] [Fintype T] [Fintype P]
variable {R : RatGame D T P} {r : D → ℝ} {d : D → ℕ} {U : ℕ → D → ℝ} {C : ℝ}

def Fits (r : D → ℝ) (d : D → ℕ) (C : ℝ) (U : ℕ → D → ℝ) :=
  ∀ᶠ k in atTop, ∀ i, profile r d k i ≤ C * U k i ∧ U k i ≤ C * profile r d k i

omit [Fintype D] in
theorem dominates {a b Z w : ℝ} (ha : 0 < a) (hab : a < b) (hw : 0 < w) (q : ℕ) :
    ∀ᶠ k : ℕ in atTop, Z * ((k:ℝ)^q * a^k) ≤ w * b^k := by
  have hb := ha.trans hab
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one q
    (div_nonneg ha.le hb.le) ((div_lt_one hb).mpr hab)
  have hh := (ht.const_mul Z).eventually (gt_mem_nhds
    (show Z * 0 < w by simpa))
  filter_upwards [hh] with k hk
  change Z * ((k:ℝ)^q * (a/b)^k) < w at hk
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ (pow_pos hb _)] at hk
  exact hk.le

theorem common_ratio (hr : ∀ i, 0 < r i) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ i j, r j < r i → r j < η * r i := by
  let f (p : D × D) := if r p.2 < r p.1 then r p.2 / r p.1 else 0
  let S := insert 0 (Finset.univ.image f)
  have hs : S.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let a := S.max' hs
  have h₁ : a < 1 := by
    have ha : a ∈ S := Finset.max'_mem _ _
    rcases Finset.mem_insert.mp ha with hx | hx
    · rw [hx]; norm_num
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hx
    rw [← hp]
    unfold f
    split
    · exact (div_lt_one (hr _)).mpr (by assumption)
    · norm_num
  have h₀ : 0 ≤ a := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  refine ⟨(a+1)/2,by linarith,by linarith,?_⟩
  intro i j h
  have hij : f (i,j) ≤ a := Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem f (Finset.mem_univ (i,j))))
  simp only [f,h,↓reduceIte] at hij
  exact (div_lt_iff₀ (hr _)).mp (by linarith)

omit [Fintype D] in
theorem fits_min (hr : ∀ i, 0 < r i) (hC : 0 < C) (hu : Fits r d C U) :
    ∀ᶠ k in atTop, ∀ i, r i ^ k ≤ C * U k i ∧ 0 < U k i := by
  filter_upwards [hu,eventually_ge_atTop 1] with k h hk i
  have hpow := one_le_pow₀ (n := d i) (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have hp := pow_pos (hr i) k
  have hi : r i ^ k ≤ C * U k i := by
    have hh := mul_le_mul_of_nonneg_right hpow hp.le
    rw [one_mul] at hh
    exact hh.trans (h i).1
  exact ⟨hi,pos_of_mul_pos_right (hp.trans_le hi) hC.le⟩

omit [Fintype D] in
theorem cross_upper (hr : ∀ i, 0 < r i) (hC : 0 < C) (hu : Fits r d C U)
    {η : ℝ} (i j : D) (h : r j < η * r i) {w : ℝ} (hw : 0 ≤ w) :
    ∀ᶠ k in atTop, w * U k j ≤ η^k * U (k+1) i := by
  have he : 0 < η := pos_of_mul_pos_left ((hr j).trans h) (hr i).le
  have hh := dominates (Z := C*w*C) (hr j) h (hr i) (d j)
  have hs := (tendsto_add_atTop_nat 1).eventually (fits_min hr hC hu)
  filter_upwards [hu,hh,hs] with k hk hdom hl
  apply le_of_mul_le_mul_left _ hC
  rw [mul_pow] at hdom
  have hl' := (hl i).1
  rw [pow_succ] at hl'
  have hj := (hk j).2
  unfold profile at hj
  linarith only [hdom,mul_le_mul_of_nonneg_left hj (mul_nonneg hC.le hw),
    mul_le_mul_of_nonneg_left hl' (pow_pos he k).le]

omit [Fintype D] in
theorem cross_lower (hr : ∀ i, 0 < r i) (hC : 0 < C) (hu : Fits r d C U)
    (i j : D) (h : r i < r j) {w : ℝ} (hw : 0 < w) :
    ∀ᶠ k in atTop, U (k+1) i ≤ w * U k j := by
  have hh := dominates (Z := C*C*2^(d i)*r i) (hr i) h hw (d i)
  have hs := (tendsto_add_atTop_nat 1).eventually hu
  filter_upwards [fits_min hr hC hu,hh,hs,eventually_ge_atTop 1] with k hk hdom hl hk1
  apply le_of_mul_le_mul_left _ hC
  have hl' := (hl i).2
  unfold profile at hl'
  push_cast at hl'
  rw [pow_succ (r i)] at hl'
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk1
  have h₂ := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ k+1)
    (show (k:ℝ)+1 ≤ 2*k by linarith) (d i)
  rw [mul_pow] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (mul_nonneg hC.le hC.le) (pow_pos (hr i) (k+1)).le)
  rw [pow_succ (r i)] at h₃
  linarith only [mul_le_mul_of_nonneg_left hl' hC.le,h₃,hdom,
    mul_le_mul_of_nonneg_left (hk j).1 hw.le]

end EntropyGames.Growth
