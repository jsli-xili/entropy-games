import EntropyGames.Blind.Words

/-! A one-step estimate separates paths still in the starting component from exits. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q]
variable (G : Arena Q A)

open scoped Classical

noncomputable def mask (i j : Q) := if Via G j i then (1:ℝ) else 0

theorem mask_nn (i j : Q) : 0 ≤ mask G i j := by unfold mask; split <;> norm_num

noncomputable def inside (i : Q) (p w : List A) :=
  ∑ j, entry G p i j * (mask G i j * mass G j w)

@[simp] theorem inside_start (i : Q) (w : List A) : inside G i [] w = mass G i w := by
  simp [inside]
  simp [mask,via_self]

theorem inside_split (i : Q) (p w : List A) (a : A) :
    inside G i (p++[a]) w =
      ∑ j, entry G p i j * ∑ k, entry G [a] j k * (mask G i k * mass G k w) := by
  simp only [inside,entry_append,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem inside_step (i : Q) (p w : List A) (a : A) {C M : ℝ}
    (hc : 0 ≤ C) (hm : ∀ j, mass G j [a] ≤ M)
    (exit : ∀ j, Via G i j → ¬Via G j i → mass G j w ≤ C) :
    inside G i p (a::w) ≤ inside G i (p++[a]) w + inside G i p [] * (M*C) := by
  have hrow (j : Q) (hj : Via G i j) :
      mask G i j * mass G j (a::w) ≤
        (∑ k, entry G [a] j k * (mask G i k * mass G k w)) + (mask G i j * mass G j []) * (M*C) := by
    by_cases hr : Via G j i
    · rw [show mask G i j = 1 by simp [mask,hr],mass_nil,one_mul,one_mul,one_mul,mass_cons]
      have hh := mul_le_mul_of_nonneg_right (hm j) hc
      rw [mass_sum,Finset.sum_mul] at hh
      refine le_trans ?_ (add_le_add le_rfl hh)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases he : Via G j k
      · rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (entry_nn G _ _ _)
        by_cases hk : Via G k i
        · simpa [mask,hk] using le_add_of_nonneg_right (a := mass G k w) hc
        simpa [mask,hk] using exit k (via_trans G hj he) hk
      simp [zero_of_not_via G he]
    · rw [show mask G i j = 0 by simp [mask,hr],zero_mul,zero_mul,zero_mul,add_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (entry_nn G _ _ _)
        (mul_nonneg (mask_nn G _ _) (mass_pos G _ _).le)
  rw [inside_split]
  unfold inside
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : Via G i j
  · rw [mul_assoc (entry G p i j) (mask G i j * mass G j []),← mul_add]
    exact mul_le_mul_of_nonneg_left (hrow j hj) (entry_nn G _ _ _)
  simp [zero_of_not_via G hj]

theorem inside_bound (i : Q) {b : ℝ} (hb : 0 < b) (hw : ¬Witness G i b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p, inside G i p [] ≤ K*b^p.length := by
  have ex (j : Q) : ∃ c : ℝ, ∀ p : List A,
      entry G p i j * (mask G i j * mass G j []) ≤ c*b^p.length := by
    by_cases h : Via G j i
    · obtain ⟨v,hv⟩ := h
      refine ⟨b^v.length / entry G v j i, ?_⟩
      intro p
      have hdiag : entry G (p++v) i i ≤ b^(p++v).length := by
        by_cases hp : (p++v).length = 0
        · simp [List.length_eq_zero_iff.mp hp]
        exact le_of_not_gt fun ht => hw ⟨i,via_self G i,p++v,Nat.pos_of_ne_zero hp,ht⟩
      rw [List.length_append,pow_add] at hdiag
      have hx := (entry_step G p v i j i).trans hdiag
      have hm : mask G i j = 1 := by simp [mask,show Via G j i from ⟨v,hv⟩]
      rw [hm,mass_nil,one_mul,mul_one,div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm (b^v.length)]
      exact hx
    exact ⟨0,by simp [mask,h]⟩
  obtain ⟨C,hC,h⟩ := uniform_constant ex (by
    intro j c d hcd hv p
    exact (hv p).trans (mul_le_mul_of_nonneg_right hcd (pow_pos hb _).le))
  refine ⟨∑ _ : Q, C,Finset.sum_nonneg fun _ _ => by linarith,?_⟩
  intro p
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => h j p

end EntropyGames.Blind
