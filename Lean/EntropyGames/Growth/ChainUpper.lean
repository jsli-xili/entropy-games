import EntropyGames.Growth.ExitUpper

/-! Count only the critical components traversed while following heavy exits. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}
variable {b : ℕ} {δ B L t : ℝ} {A : Fin n → Fin n → ℕ} {x : Fin n → ℝ}
variable (h : Scale n b δ B L t) (e : Equilibrium A x b δ B)

include h e

theorem upper_by_height (i : Fin n) (l : ℕ) (j : Fin n) (H : ℕ)
    (hj : Reachable (arc A) i j) (hl : (reachSet (arc A) j).card ≤ l)
    (cap : ∀ k, HasChain (arc A) (criticalAt A i) j k → k+1 ≤ H) :
    x j ≤ Real.log (stateRadius A i) + δ * ((H:ℝ)*L - L + l*t) := by
  induction l generalizing j H with
  | zero =>
    have hc := Finset.card_pos.mpr (reachSet_nonempty (arc A) j)
    omega
  | succ l ih =>
    have hlt := mul_nonneg (Nat.cast_nonneg (α := ℝ) l) h.tp.le
    have hdt := mul_le_mul_of_nonneg_left h.small.1 h.pos.le
    have hd := h.pos
    push_cast
    rcases (block_le hj).lt_or_eq with sub | crit
    · by_cases hc : ∀ a ∈ component A j, Real.log (stateRadius A i) - δ*L ≤ x a
      · obtain ⟨k,hk,hx⟩ := exit_upper h e j 0 (fun a ha => small_drop h e sub (hc a ha))
        have hp := rank_drop hk
        have hc' := ih k H (trans hj hk.1) (by omega) (by
          rintro q ⟨z,hz,hq⟩
          exact cap q ⟨z,trans hk.1 hz,hq⟩)
        linarith
      push Not at hc
      obtain ⟨a,ha,hx⟩ := hc
      have hu := path_bound h e ((mem_component _ _ _).mp ha).2
      have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) H) h.Lpos.le
      linarith [mul_nonneg hd.le hlt,mul_nonneg hd.le h₁]
    · have hH : 0+1 ≤ H := cap 0 ⟨j,reachable_refl _ _,crit⟩
      cases H with
      | zero => omega
      | succ H =>
        push_cast
        by_cases hc : ∀ a ∈ component A j, Real.log (stateRadius A i) + δ ≤ x a
        · obtain ⟨k,hk,hx⟩ := exit_upper h e j L (fun a ha => by
            rw [crit]
            exact large_drop h e (hc a ha))
          have hp := rank_drop hk
          have hc' := ih k H (trans hj hk.1) (by omega) (by
            rintro q ⟨z,hz,hq⟩
            have hjz : Strict (arc A) j z := ⟨trans hk.1 hz,fun hb => hk.2 (trans hz hb)⟩
            exact Nat.le_of_succ_le_succ (cap (q+1) ⟨j,reachable_refl _ _,crit,z,hjz,hq⟩))
          linarith
        push Not at hc
        obtain ⟨a,ha,hx⟩ := hc
        have hu := path_bound h e ((mem_component _ _ _).mp ha).2
        have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) H) h.Lpos.le
        linarith [mul_nonneg hd.le hlt,mul_nonneg hd.le h₁]

theorem discount_upper (i : Fin n) :
    x i ≤ Real.log (stateRadius A i) + δ * ((matrixDegree A i:ℝ)*L + n*t) := by
  have hu := upper_by_height h e i n i (matrixDegree A i+1) (reachable_refl _ _)
    (by simpa using Finset.card_le_univ (reachSet (arc A) i))
    (fun k hk => Nat.succ_le_succ ((matrixDegree_maximal A i).2 k hk))
  push_cast at hu
  linarith

end EntropyGames.Growth
