import Clocked.Results
import EntropyGames.Blind.Powers

/-! A maximum principle for a single exceptional row. A bound at the
    designated start extends to every state, including the unreachable
    ones. No change to the underlying encoding is required. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

variable {S : Type} [Fintype S] [DecidableEq S] (W : Wiring S) (i : S)

def AllRows {S A : Type} [Fintype S] [DecidableEq S] (G : Arena S A) :=
  ∃ C : ℝ, ∀ j w, mass G j w ≤ C * 2^w.length

theorem transfer_z (v : List Bool) (hv : 0 < entry (wireGame W) v i W.z)
    (C : ℝ) (w : List Bool)
    (h : mass (wireGame W) i (v++w) ≤ C*2^(v.length+w.length)) :
    (play W w W.z : ℝ) ≤ C * 2^v.length / entry (wireGame W) v i W.z := by
  have ht : mass (wireGame W) W.z w ≤ C * 2^v.length / entry (wireGame W) v i W.z *
      2^w.length := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm (mass _ _ _),mul_assoc,← pow_add]
    exact (mass_step _ v w i W.z).trans h
  simp only [mass,play_total,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] at ht
  rw [mul_comm] at ht
  exact le_of_mul_le_mul_right ht (by positivity)

omit [Fintype S] in
theorem propagate {C : ℝ} (a : Bool) (w : List Bool)
    (hz : (play W (a::w) W.z : ℝ) ≤ C)
    (ih : ∀ j, (play W w j : ℝ) ≤ C) (j : S) :
    (play W (a::w) j : ℝ) ≤ C := by
  by_cases he : j = W.z
  · exact he.symm ▸ hz
  simp only [play,step,he,false_and,ite_false,add_zero,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  linarith [ih (W.pair j a).1,ih (W.pair j a).2]

theorem starts (hs : Sparse W i) :
    Bounded (wireGame W) i ↔ AllRows (wireGame W) := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (bounded_words _ _).mp h
    obtain ⟨v,hv⟩ := hs.1
    let D := (c:ℝ) * 2^v.length / entry (wireGame W) v i W.z
    have hz (w : List Bool) : (play W w W.z : ℝ) ≤ D := by
      apply transfer_z W i v hv
      rw [← List.length_append]
      unfold mass
      exact_mod_cast (show total (wireGame W) i (v++w) ≤ (c:ℚ)*2^(v++w).length from hc _)
    have hall (w : List Bool) (j : S) : (play W w j : ℝ) ≤ D := by
      induction w generalizing j with
      | nil => exact hz []
      | cons a w ih => exact propagate W a w (hz _) ih j
    refine ⟨D,fun j w => ?_⟩
    simp only [mass,play_total,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hall w j) (by positivity)
  · rintro ⟨C,hC⟩
    refine ⟨C,fun k _ => ?_⟩
    obtain ⟨w,rfl,hw⟩ := H_word (wireGame W) i k
    rw [← hw,div_le_iff₀ (by positivity)]
    exact hC _ _

end Products
