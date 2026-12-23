import EntropyGames.Growth.Defect
import EntropyGames.Growth.ExitUpper

/-! Propagate log defect up to and including the first edge leaving a component. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}
variable {b : ℕ} {δ B L t : ℝ} {A : Fin n → Fin n → ℕ} {x : Fin n → ℝ}
variable (h : Scale n b δ B L t) (e : Equilibrium A x b δ B)

theorem first_exit (R : Fin n → Fin n → Prop) (S : Finset (Fin n)) {z k : Fin n}
    (hp : Reachable R z k) (hk : k ∉ S) :
    ∃ c ∉ S, Reachable (fun a b => a ∈ S ∧ R a b) z c ∧ Reachable R c k := by
  let Q := fun a b => a ∈ S ∧ R a b
  have hh : Reachable Q z k ∨ ∃ c ∉ S, Reachable Q z c ∧ Reachable R c k := by
    clear hk
    let _ : Quiver (Fin n) := relationQuiver R
    obtain ⟨p⟩ := hp
    induction p with
    | nil => exact Or.inl (reachable_refl _ _)
    | @cons a b p f ih =>
      rcases ih with ha | ⟨c,hc,hzc,hca⟩
      · by_cases hs : a ∈ S
        · exact Or.inl (reachable_step ha ⟨hs,f.down⟩)
        exact Or.inr ⟨a,hs,ha,reachable_step (reachable_refl _ _) f.down⟩
      · exact Or.inr ⟨c,hc,hzc,reachable_step hca f.down⟩
  exact hh.elim (fun h => ⟨k,hk,h,reachable_refl _ _⟩) id

include h e
theorem escape_cost {j k : Fin n} (p : Strict (arc A) j k)
    (hr : ∀ a ∈ component A j, Real.exp (x a) ≤
      blockRadius A j + Real.exp (-L + 3*t/4)) :
    x k + δ*(L-t) ≤ x j := by
  let S := component A j
  let T := tiltedEntry A x δ
  have hd := h.pos
  have hb : 0 ≤ B := by linarith [h.B1]
  have hr' : ∀ a ∈ S, ∑ c, T a c ≤ principalRadius T S + Real.exp (-L + 3*t/4) := by
    intro a ha
    unfold T
    rw [e.balance,principalRadius_similarity _ _ _ _ hd.ne']
    exact hr a ha
  have hu : ∀ a ∈ S, ∑ c, T a c ≤ Real.exp B := by
    intro a _
    rw [show (∑ c, T a c) = _ from e.balance a,Real.exp_le_exp]
    exact (e.box a).2
  obtain ⟨d,dp,⟨z,hz,hdz⟩,ho,he⟩ := defect_control T S (tilted_nonneg A x δ) ⟨j,own A j⟩
    (Real.exp_pos _) (Real.one_le_exp_iff.mpr hb) hr' hu
  let y a := Real.log (d a) + (1-δ)*x a/δ
  let Q := fun a c => a ∈ S ∧ arc A a c
  have hedge (a c : Fin n) (ha : Q a c) : y c - y a ≤ 2*B := by
    have hw : (1:ℝ) ≤ A a c := by exact_mod_cast (show 1 ≤ A a c from ha.2)
    have h₂ : (2:ℝ) ≤ Real.exp B := by linarith [h.B1,Real.add_one_le_exp B]
    have h1 := mul_le_mul_of_nonneg_right hw
      (Real.exp_pos (((1-δ)*x c-(1-δ)*x a)/δ)).le
    rw [one_mul] at h1
    have h2 := (mul_le_mul_of_nonneg_right h1 (dp c).le).trans (he a ha.1 c)
    have h3 := h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le) (dp a).le)
    rw [← Real.exp_log (dp c),← Real.exp_log (dp a),← Real.exp_add,
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp,sub_div] at h3
    unfold y
    linarith
  obtain ⟨hjz,hzj⟩ := (mem_component _ _ _).mp hz
  obtain ⟨c,hc,hzc,hck⟩ := first_exit (arc A) S (trans hzj p.1)
    (fun hmem => p.2 ((mem_component _ _ _).mp hmem).2)
  have hy := reachablePotential y _ (show 0 ≤ 2*B by linarith) hedge hzc
  rw [Fintype.card_fin] at hy
  have hlen : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hlog : 0 ≤ Real.log (d c) := Real.log_nonneg (ho c hc)
  unfold y at hy
  rw [hdz,Real.log_exp] at hy
  have hquot : ((1-δ)*x c - (1-δ)*x z) / δ ≤ -L + 4*t/5 := by
    rw [sub_div]
    linarith [mul_le_mul_of_nonneg_right hlen hb,h.nB,h.tp]
  rw [div_le_iff₀ hd] at hquot
  have hdiff := mul_le_mul_of_nonneg_left
    (show x c - x z ≤ t/100 by linarith [(e.box c).2,(e.box z).1,h.small.2.1,h.tp]) hd.le
  linarith [path_bound h e hjz,path_bound h e hck,mul_pos hd h.tp]

end EntropyGames.Growth
