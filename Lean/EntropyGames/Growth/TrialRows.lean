import EntropyGames.Growth.Charges
import EntropyGames.Growth.Family

/-! Transfer the two auxiliary discounted equations to the original rational rows. -/
namespace EntropyGames.Growth
open Filter
open scoped Classical
set_option autoImplicit false
variable {n b : ℕ} {δ B L t : ℝ} {A D : Fin n → Fin n → ℕ}
  {x : Fin n → ℝ} (h : Scale n b δ B L t)

variable {m l : ℕ} (G : RatGame (Fin n) (Fin m) (Fin l))
variable {r : Fin n → ℝ}

theorem score_row (a : Fin l) (ξ : ℝ) (i : Fin n) (q : ℕ) (hd : 0 < δ) :
    (∑ j, (G.toIntGame.weight a j:ℝ) * amp (stateRadius A i) (x j) δ L ξ q) =
      Real.exp ((G.toIntGame.actionScore x δ a - x i)/δ) *
        (Real.exp (x i) * column A x δ L ξ i q) := by
  let M : Fin n → Fin n → ℕ := fun _ => G.toIntGame.weight a
  have hm : ∃ j, 0 < M i j := by
    by_contra! hf
    have hz : ∀ j, M i j = 0 := fun j => Nat.eq_zero_of_le_zero (hf j)
    have hp : 0 < ∑ j, M i j := G.toIntGame.weight_pos a
    simp [hz] at hp
  have hh := matrixRowIdentity M x δ i hd.ne' hm
  change (∑ j, tiltedEntry M x δ i j) =
    Real.exp (x i + (G.toIntGame.actionScore x δ a - x i)/δ) at hh
  rw [Real.exp_add,mul_comm (Real.exp (x i))] at hh
  rw [← mul_assoc,← hh,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold tiltedEntry M column amp
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem row_mask (a : Fin l) (z : Fin n → ℝ) (i : Fin n) :
    (G.commonDenom:ℝ) * row G a (sameRate r i z) =
      ∑ j, (G.toIntGame.weight a j:ℝ) * sameRate r i z j := by
  unfold row
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [G.toIntGame_weight_eq,mul_assoc]

variable (w : Window A x b δ B L t) (hr : ∀ i, (G.commonDenom:ℝ) * r i = stateRadius A i)
include h w hr

theorem upper_trial (i : Fin n) (a : Fin l)
    (ha : G.toIntGame.actionScore x δ a ≤ x i) (q : ℕ) :
    0 ≤ gap G r (column A x δ L t) i a q := by
  have hK : (0:ℝ) < G.commonDenom := by exact_mod_cast G.commonDenom_pos
  unfold gap
  rw [sub_nonneg]
  apply le_of_mul_le_mul_left _ hK
  rw [row_mask,← mul_assoc,hr]
  refine le_trans (b := ∑ j, (G.toIntGame.weight a j:ℝ) *
    amp (stateRadius A i) (x j) δ L t q) ?_ ?_
  · apply Finset.sum_le_sum
    intro j _
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    by_cases he : r j = r i
    · have hh : stateRadius A j = stateRadius A i := by rw [← hr,← hr,he]
      simp [sameRate,he,column,hh]
    simp only [sameRate,he,↓reduceIte]
    exact (Real.exp_pos _).le
  rw [score_row G _ _ _ _ h.pos]
  have he := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ha) h.pos.le)
  have hp : 0 ≤ column A x δ L t i q := (Real.exp_pos _).le
  exact (mul_le_of_le_one_left (mul_nonneg (Real.exp_pos _).le hp) he).trans
    (upper_charge h w i q)

theorem lower_trial (i : Fin n) (a : Fin l)
    (keep : retained G r i a) (ha : x i ≤ G.toIntGame.actionScore x δ a) (q : ℕ) :
    -((∑ j, (G.toIntGame.weight a j:ℝ)) + Real.exp B) / (G.commonDenom:ℝ) ≤
      -gap G r (column A x δ L 0) i a q := by
  let z := fun j => column A x δ L 0 j q
  have hK : (0:ℝ) < G.commonDenom := by exact_mod_cast G.commonDenom_pos
  have hs : (∑ j, (G.toIntGame.weight a j:ℝ) * amp (stateRadius A i) (x j) δ L 0 q) ≤
      (G.commonDenom:ℝ)*row G a (sameRate r i z) + ∑ j, (G.toIntGame.weight a j:ℝ) := by
    rw [row_mask,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    by_cases hp : 0 < G.weight a j
    · rcases (keep j hp).lt_or_eq with lt | eq
      · have hl : stateRadius A j < stateRadius A i := by
          rw [← hr,← hr]
          exact mul_lt_mul_of_pos_left lt hK
        simp only [sameRate,lt.ne,↓reduceIte,mul_zero,zero_add]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (lower_edge_amp h w i j hl q)
      have hh : stateRadius A j = stateRadius A i := by rw [← hr,← hr,eq]
      simp only [sameRate,eq,↓reduceIte,z,column,hh]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    have hz := le_antisymm (not_lt.mp hp) (G.weight_nonneg a j)
    simp [G.toIntGame_weight_eq,hz]
  rw [score_row G _ _ _ _ h.pos] at hs
  have he := Real.one_le_exp_iff.mpr (div_nonneg (sub_nonneg.mpr ha) h.pos.le)
  have hp : 0 ≤ column A x δ L 0 i q := (Real.exp_pos _).le
  have hm := (le_mul_of_one_le_left (mul_nonneg (Real.exp_pos (x i)).le hp) he).trans hs
  unfold gap
  rw [div_le_iff₀ hK,mul_comm _ (G.commonDenom:ℝ),mul_neg,mul_sub,← mul_assoc,hr]
  unfold z at hm
  linarith only [hm,lower_charge h w i q]

end EntropyGames.Growth
