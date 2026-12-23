import EntropyGames.Growth.Escape
import EntropyGames.Growth.ChainUpper

/-! Every critical component on an attained chain contributes to the lower bound. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}
variable {b : ℕ} {δ B L t : ℝ} {A : Fin n → Fin n → ℕ} {x : Fin n → ℝ}
variable (h : Scale n b δ B L t) (e : Equilibrium A x b δ B)

include h e

theorem reachable_excess {i a : Fin n} (p : Reachable (arc A) i a) :
    Real.exp (x a) ≤ stateRadius A i + Real.exp (-L + 3*t/4) := by
  have hp : 0 < stateRadius A i := by linarith [rate_one e i]
  have hn := h.np
  have hd := h.pos
  have hl := h.Lpos
  have hu := upper_by_height h e i n a n p
    (by simpa using Finset.card_le_univ (reachSet (arc A) a))
    (fun k hk => hasChain_lt _ _ a k hk)
  have hy : x a - Real.log (stateRadius A i) ≤ δ * ((n:ℝ)*2*L) := by
    have hh := mul_nonneg hn.le (show 0 ≤ L-t by linarith [h.length,h.tp])
    linarith [mul_nonneg hd.le hh,mul_pos hd hl]
  have he := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.log (stateRadius A i) - x a)) (Real.exp_pos (x a)).le
  rw [← Real.exp_add,add_sub_cancel,Real.exp_log hp] at he
  have hbound := (mul_le_mul_of_nonneg_left hy (Real.exp_pos (x a)).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (e.box a).2) (by positivity))
  have hs : Real.exp B * (δ * ((n:ℝ)*2*L)) ≤ Real.exp (-L + 3*t/4) := by
    have h₂ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hL : L ≤ Real.exp (t/2) := by
      exact (Real.exp_log hl).symm.le.trans (Real.exp_le_exp.mpr h.logL)
    have hm := mul_le_mul h.mass h₂ (by norm_num) (Real.exp_pos _).le
    have hm' := mul_le_mul hm hL hl.le (by positivity)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm' hd.le)
      (Real.exp_pos B).le).trans ?_
    rw [← h.expL,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [h.small.1,h.small.2.1]
  linarith

theorem critical_base {i j : Fin n} (hc : criticalAt A i j) :
    Real.log (stateRadius A i) ≤ x j + δ*(t/50) := by
  let S := component A j
  have hS : S.Nonempty := ⟨j,own A j⟩
  have hl : principalRadius (tiltedEntry A x δ) S ≤ Real.exp (x j + δ*(t/50)) := by
    apply principalRadius_upper _ _ _ hS (tilted_nonneg _ _ _)
    intro a ha
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun k _ _ => tilted_nonneg A x δ a k)).trans ?_
    rw [e.balance,Real.exp_le_exp]
    exact path_bound h e ((mem_component _ _ _).mp ha).1
  rw [principalRadius_similarity _ _ _ _ h.pos.ne'] at hl
  change blockRadius A j ≤ _ at hl
  unfold criticalAt at hc
  rw [hc] at hl
  exact (Real.log_le_iff_le_exp (by linarith [rate_one e i])).mpr hl

theorem lower_by_chain {i : Fin n} (q : ℕ) (j : Fin n)
    (hj : Reachable (arc A) i j) (hc : Chain (arc A) (criticalAt A i) q j) :
    Real.log (stateRadius A i) + δ * ((q:ℝ)*(L-t) - t/50) ≤ x j := by
  induction q generalizing j with
  | zero =>
    have hu := critical_base h e (i := i) (j := j) hc
    push_cast
    linarith
  | succ q ih =>
    obtain ⟨hj',k,hk,hq⟩ := hc
    have hstep := escape_cost h e hk (by
      intro a ha
      unfold criticalAt at hj'
      rw [hj']
      exact reachable_excess h e (trans hj ((mem_component _ _ _).mp ha).1))
    push_cast
    linarith [ih k (trans hj hk.1) hq]

theorem discount_lower (i : Fin n) :
    Real.log (stateRadius A i) + δ * ((matrixDegree A i:ℝ)*L - (n:ℝ)*t) ≤ x i := by
  obtain ⟨j,hj,hc⟩ := (matrixDegree_maximal A i).1
  have hh : (matrixDegree A i:ℝ) + 1 ≤ n := by exact_mod_cast matrixDegree_lt A i
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh h.tp.le) h.pos.le
  linarith [path_bound h e hj,lower_by_chain h e _ j hj hc,mul_pos h.pos h.tp]

end EntropyGames.Growth
