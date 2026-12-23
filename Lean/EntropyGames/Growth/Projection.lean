import EntropyGames.Growth.Coefficients
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Erasing bounded errors in a finite system of linear inequalities.
    Project onto the functions bounded along a fixed ultrafilter. Subtracting this
    projection preserves divergent positive functions and kills bounded ones. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical Topology

noncomputable def largeFilter : Ultrafilter ℝ := Ultrafilter.of atTop

def boundedSpace : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ C : ℝ, ∀ᶠ x in largeFilter, |f x| ≤ C}
  zero_mem' := ⟨0,Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro f g ⟨A,hA⟩ ⟨B,hB⟩
    refine ⟨A+B,?_⟩
    filter_upwards [hA,hB] with x hx hy
    exact (abs_add_le (f x) (g x)).trans (add_le_add hx hy)
  smul_mem' := by
    rintro a f ⟨A,hA⟩
    refine ⟨|a| * A,?_⟩
    filter_upwards [hA] with x hx
    change |a*f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem erase_bounded :
    ∃ P : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      (∀ f : ℝ → ℝ, (∃ C, ∀ᶠ x in atTop, |f x| ≤ C) → P f = 0) ∧
      (∀ f : ℝ → ℝ, (∃ C, ∀ᶠ x in atTop, C ≤ f x) →
        ∀ᶠ x in largeFilter, 0 ≤ P f x) ∧
      ∀ f : ℝ → ℝ, Tendsto f atTop atTop → ∀ᶠ x in largeFilter, 0 < P f x := by
  let S := boundedSpace
  obtain ⟨Q,hQ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := LinearMap.id - S.subtype.comp Q
  have kill (f : ℝ → ℝ) (hf : f ∈ S) : P f = 0 := by
    have he : Q f = (⟨f,hf⟩ : S) := DFunLike.congr_fun hQ ⟨f,hf⟩
    change f - (Q f).val = 0
    rw [he]; exact sub_self _
  have sub : (largeFilter : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  have pos (f : ℝ → ℝ) (h : Tendsto f largeFilter atTop) :
      ∀ᶠ x in largeFilter, 0 < P f x := by
    obtain ⟨A,ha⟩ := (Q f).property
    filter_upwards [ha,h.eventually (eventually_gt_atTop A)] with x hx hy
    exact sub_pos.mpr ((le_abs_self _).trans_lt (hx.trans_lt hy))
  refine ⟨P,?_,?_,fun f hf => pos f (hf.mono_left sub)⟩
  · rintro f ⟨C,hC⟩
    exact kill f ⟨C,hC.filter_mono sub⟩
  rintro f ⟨C,hC⟩
  by_cases hb : f ∈ S
  · rw [kill f hb]
    exact Eventually.of_forall fun _ => le_rfl
  suffices ht : Tendsto f largeFilter atTop from (pos f ht).mono fun _ hx => hx.le
  apply tendsto_atTop.2
  intro B
  apply Ultrafilter.frequently_iff_eventually.mp
  intro hn
  apply hb
  refine ⟨max (-C) B,?_⟩
  filter_upwards [hn,hC.filter_mono sub] with x hx hy
  exact abs_le.mpr ⟨by linarith [le_max_left (-C) B],
    (lt_of_not_ge hx).le.trans (le_max_right _ _)⟩

end EntropyGames.Growth
