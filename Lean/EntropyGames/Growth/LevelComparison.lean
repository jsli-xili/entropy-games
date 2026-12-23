import EntropyGames.Growth.CrossRates
import EntropyGames.Growth.RateLevels

/-! Glue equal-rate estimates without assuming inequalities on discarded rows. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical
variable {D T P : Type} [Fintype D] [Fintype T] [Fintype P]
variable {R : RatGame D T P} {r : D → ℝ} {d : D → ℕ} {U : ℕ → D → ℝ} {C : ℝ}

def retained (R : RatGame D T P) (r : D → ℝ) (i : D) (p : P) :=
  ∀ j, 0 < R.weight p j → r j ≤ r i

noncomputable def sameRate (r : D → ℝ) (i : D) (z : D → ℝ) (j : D) :=
  if r j = r i then z j else 0

structure LevelComparison (R : RatGame D T P)
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy)
    (r : D → ℝ) (d : D → ℕ) where
  upper : ℕ → D → ℝ
  lower : ℕ → D → ℝ
  C : ℝ
  pos : 0 < C
  upper_fit : Fits r d C upper
  lower_fit : Fits r d C lower
  upper_step : ∀ᶠ k in atTop, ∀ i, ∀ p ∈ R.nextP (s.val i),
    row R p (sameRate r i (upper k)) ≤ upper (k+1) i
  lower_step : ∀ᶠ k in atTop, ∀ i, ∀ a ∈ R.nextT i,
    retained R r i (t.val a) → lower (k+1) i ≤ row R (t.val a) (sameRate r i (lower k))

omit [Fintype T] in
theorem upper_lift (hr : ∀ i, 0 < r i) (hC : 0 < C) (hu : Fits r d C U)
    {η : ℝ} (hp : 0 < η) (hη : ∀ i j, r j < r i → r j < η * r i)
    (i : D) (p : P) (h : retained R r i p) :
    ∀ᶠ k in atTop, row R p (U k) ≤ row R p (sameRate r i (U k)) +
      (Fintype.card D:ℝ) * η^k * U (k+1) i := by
  have hpos := (tendsto_add_atTop_nat 1).eventually (fits_min hr hC hu)
  have small : ∀ᶠ k in atTop, ∀ j, (R.weight p j:ℝ) * U k j ≤
      (R.weight p j:ℝ) * sameRate r i (U k) j + η^k * U (k+1) i := by
    rw [eventually_all]
    intro j
    by_cases he : r j = r i
    · filter_upwards [hpos] with k hk
      simp only [sameRate,he,↓reduceIte]
      exact le_add_of_nonneg_right (mul_nonneg (pow_pos hp _).le (hk i).2.le)
    by_cases hw : 0 < R.weight p j
    · have hw' : (0:ℝ) ≤ R.weight p j := by exact_mod_cast hw.le
      filter_upwards [cross_upper hr hC hu i j (hη _ _ ((h j hw).lt_of_ne he)) hw'] with k hk
      simpa [sameRate,he] using hk
    · have hz := le_antisymm (not_lt.mp hw) (R.weight_nonneg p j)
      filter_upwards [hpos] with k hk
      simpa [hz] using mul_nonneg (pow_pos hp k).le (hk i).2.le
  filter_upwards [small] with k hk
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hk j)
  simpa [row,Finset.sum_add_distrib,mul_assoc] using hh

omit [Fintype T] in
theorem lower_lift (hr : ∀ i, 0 < r i) (hC : 0 < C) (hu : Fits r d C U)
    (i : D) (p : P) :
    ∀ᶠ k in atTop, (retained R r i p → U (k+1) i ≤ row R p (sameRate r i (U k))) →
      U (k+1) i ≤ row R p (U k) := by
  by_cases h : retained R r i p
  · filter_upwards [fits_min hr hC hu] with k hk hl
    refine (hl h).trans (Finset.sum_le_sum ?_)
    intro j _
    apply mul_le_mul_of_nonneg_left _ (show (0:ℝ) ≤ R.weight p j by exact_mod_cast R.weight_nonneg p j)
    unfold sameRate
    split
    · exact le_rfl
    exact (hk j).2.le
  unfold retained at h
  push Not at h
  obtain ⟨j,hw,hh⟩ := h
  have hp : (0:ℝ) < R.weight p j := by exact_mod_cast hw
  filter_upwards [fits_min hr hC hu,cross_lower hr hC hu i j hh hp] with k hk hl _
  exact hl.trans (Finset.single_le_sum (f := fun a => (R.weight p a:ℝ) * U k a)
    (fun a _ => mul_nonneg (by exact_mod_cast R.weight_nonneg p a) (hk a).2.le)
    (Finset.mem_univ j))

variable {s : R.toIntGame.DespotPolicy} {t : R.toIntGame.TribunePolicy}

omit [Fintype T] in
theorem tail_of_levels (hr : ∀ i, 0 < r i)
    (safe : ∀ i, ∀ p ∈ R.nextP (s.val i), retained R r i p)
    (w : LevelComparison R s t r d) : Nonempty (TailComparison R s t r d) := by
  obtain ⟨η,hη,he,hs⟩ := common_ratio hr
  let H : ℝ := Fintype.card D
  have up : ∀ᶠ k in atTop, ∀ i, ∀ p ∈ R.nextP (s.val i),
      row R p (w.upper k) ≤ (1+H*η^k)*w.upper (k+1) i := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro p hp
    filter_upwards [w.upper_step,upper_lift hr w.pos w.upper_fit hη hs i p (safe i p hp)]
      with k hk ha
    unfold H
    linarith [hk i p hp]
  have lo : ∀ᶠ k in atTop, ∀ i, ∀ a ∈ R.nextT i,
      w.lower (k+1) i ≤ row R (t.val a) (w.lower k) := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro a ha
    filter_upwards [w.lower_step,lower_lift (R := R) hr w.pos w.lower_fit i (t.val a)]
      with k hk hb
    exact hb (hk i a ha)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (up.and (lo.and (w.upper_fit.and
    (w.lower_fit.and (fits_min hr w.pos w.upper_fit)))))
  exact ⟨⟨N,w.upper,w.lower,H,η,w.C,Nat.cast_nonneg _,hη.le,he,w.pos,
    fun k hk => (hN k hk).1,fun k hk => (hN k hk).2.1,
    fun k hk i => ⟨((hN k hk).2.2.2.2 i).2,((hN k hk).2.2.1 i).2⟩,
    fun k hk i => ((hN k hk).2.2.2.1 i).1⟩⟩

variable {n m l : ℕ} (hn : 0 < n) (G : RatGame (Fin n) (Fin m) (Fin l))

noncomputable def levelRate (i : Fin n) :=
  stateRadius (fineMatrix hn G.toIntGame) i / (G.commonDenom:ℝ)

theorem safe_upper (i : Fin n) (p : Fin l)
    (hp : p ∈ G.nextP ((fineSolution hn G.toIntGame).despotPolicy.val i)) :
    retained G (levelRate hn G) i p := by
  intro j hj
  have hK : (0:ℝ) < G.commonDenom := by exact_mod_cast G.commonDenom_pos
  have hpos : (0:ℝ) < (G.toIntGame.weight p j:ℝ) := by
    rw [G.toIntGame_weight_eq]
    exact mul_pos hK (by exact_mod_cast hj)
  exact div_le_div_of_nonneg_right
    (upper_rate_edge G.toIntGame hn i p hp j (Nat.cast_pos.mp hpos)) hK.le

theorem uniform_of_levels :
    let S := fineSolution hn G.toIntGame
    let d := matrixDegree (fineMatrix hn G.toIntGame)
    LevelComparison G S.despotPolicy S.tribunePolicy (levelRate hn G) d →
      UniformOrder G S.despotPolicy S.tribunePolicy (levelRate hn G) d := by
  intro S d w
  have hr : ∀ i, 0 < levelRate hn G i := fun i => (fine_roots hn G i).1
  obtain ⟨tail⟩ := tail_of_levels hr (safe_upper hn G) w
  exact uniform_of_tail hr tail

end EntropyGames.Growth
