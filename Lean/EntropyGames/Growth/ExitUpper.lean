import EntropyGames.Growth.DiscountScale

/-! A large excess over a component radius forces a sufficiently heavy exit. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}
variable {b : ℕ} {δ B L t : ℝ} {A : Fin n → Fin n → ℕ} {x : Fin n → ℝ}
variable (h : Scale n b δ B L t) (e : Equilibrium A x b δ B)

theorem own (A : Fin n → Fin n → ℕ) (i : Fin n) : i ∈ component A i :=
  (mem_component _ _ _).mpr ⟨reachable_refl _ _,reachable_refl _ _⟩

theorem block_le {i j : Fin n} (p : Reachable (arc A) i j) :
    blockRadius A j ≤ stateRadius A i := by
  apply principalRadius_mono (fun a b => (A a b : ℝ)) _ (reachSet (arc A) i)
    (fun _ _ => Nat.cast_nonneg _)
  exact fun k hk => (mem_reachSet _ _ _).mpr (trans p ((mem_component _ _ _).mp hk).1)

include h e

theorem exit_upper (j : Fin n) (s : ℝ)
    (excess : ∀ a ∈ component A j,
      blockRadius A j + Real.exp (-s - t/8) ≤ Real.exp (x a)) :
    ∃ k, Strict (arc A) j k ∧ x j ≤ x k + δ*(s+t) := by
  let S := component A j
  let T := tiltedEntry A x δ
  have hS : S.Nonempty := ⟨j,own A j⟩
  obtain ⟨a,ha,hm⟩ := S.exists_min_image (fun a => ∑ k ∈ S, T a k) hS
  have ha' : ∑ k ∈ S, T a k ≤ blockRadius A j := by
    have hu := principalRadius_lower T S _ hS (tilted_nonneg _ _ _) hm
    unfold T at hu
    rw [principalRadius_similarity A x δ S h.pos.ne'] at hu
    exact hu
  have heavy : ∃ k ∉ S, Real.exp (-s - t/4) ≤ T a k := by
    by_contra! hf
    let c := Real.exp (-s - t/4)
    have hc : 0 < c := Real.exp_pos _
    have hl : ∑ k ∈ Sᶜ, T a k ≤ (n:ℝ) * c := calc
      _ ≤ ∑ _k ∈ Sᶜ, c := Finset.sum_le_sum fun k hk => (hf k (Finset.mem_compl.mp hk)).le
      _ ≤ ∑ _k : Fin n, c := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => hc.le)
      _ = _ := by simp
    have hc' : (n:ℝ) * c < Real.exp (-s - t/8) := by
      refine (mul_le_mul_of_nonneg_right h.mass hc.le).trans_lt ?_
      unfold c
      rw [← Real.exp_add, Real.exp_lt_exp]
      linarith [h.tp]
    have he : (∑ k ∈ S, T a k) + (∑ k ∈ Sᶜ, T a k) = Real.exp (x a) :=
      (Finset.sum_add_sum_compl S (T a)).trans (e.balance a)
    linarith [excess a ha]
  obtain ⟨k,hk,hw⟩ := heavy
  have hak : arc A a k := by
    by_contra hn
    have hz : A a k = 0 := Nat.eq_zero_of_not_pos hn
    simp [T,tiltedEntry,hz] at hw
    exact (Real.exp_pos _).not_ge hw
  have hjk := reachable_step ((mem_component _ _ _).mp ha).1 hak
  refine ⟨k,⟨hjk,fun v => hk ((mem_component _ _ _).mpr ⟨hjk,v⟩)⟩,?_⟩
  have hW : (A a k : ℝ) ≤ Real.exp B := by
    have hv : A a k ≤ 2^b := (Finset.single_le_sum (f := A a)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (e.rows a)
    have hv' : (A a k : ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hv
    rw [h.expB]
    linarith [Nat.cast_nonneg (α := ℝ) (A a k)]
  have hex := hw.trans (mul_le_mul_of_nonneg_right hW (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,add_comm B,← sub_le_iff_le_add,le_div_iff₀ h.pos] at hex
  have hb : x a - x k + B ≤ t/10 := by linarith [(e.box a).2,(e.box k).1,h.small.2.1,h.tp]
  linarith [path_bound h e ((mem_component _ _ _).mp ha).2,
    mul_le_mul_of_nonneg_left hb h.pos.le,mul_pos h.pos h.tp]

omit h in
theorem rate_one (i : Fin n) : 1 ≤ stateRadius A i :=
  stateRadius_ge_one (radiusLaws_inst _) A e.live i

theorem small_drop {i j : Fin n} (hs : blockRadius A j < stateRadius A i)
    {y : ℝ} (hy : Real.log (stateRadius A i) - δ*L ≤ y) :
    blockRadius A j + Real.exp (-(0:ℝ)-t/8) ≤ Real.exp y := by
  have hr : 0 < stateRadius A i := by linarith [rate_one e i]
  have he : stateRadius A i * (-δ*L+1) ≤ Real.exp y := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hr.le).trans ?_
    rw [← Real.exp_log hr,← Real.exp_add,Real.exp_le_exp]
    linarith
  have hd : stateRadius A i * δ * L ≤ Real.exp (-(0:ℝ)-t/8) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h.rate e.rows i) h.pos.le) h.Lpos.le).trans ?_
    conv_lhs => rw [← h.expL,← Real.exp_add,← Real.exp_log h.Lpos,← Real.exp_add]
    rw [Real.exp_le_exp, Real.exp_log h.Lpos]
    linarith [h.length,h.tp,h.logL,h.small.2.1]
  have hl : 2 * Real.exp (-(0:ℝ)-t/8) ≤ Real.exp (-(t/10)) := by
    refine (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ Real.exp 1 by
      linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [h.small.1]
  linarith [h.separated e.rows i j hs]

theorem large_drop {i : Fin n} {y : ℝ} (hy : Real.log (stateRadius A i) + δ ≤ y) :
    stateRadius A i + Real.exp (-L-t/8) ≤ Real.exp y := by
  have hr := rate_one e i
  have hp : 0 < stateRadius A i := by linarith
  have he : stateRadius A i * (δ+1) ≤ Real.exp y := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le).trans ?_
    rw [← Real.exp_log hp,← Real.exp_add,Real.exp_le_exp]
    exact hy
  have hd : Real.exp (-L-t/8) ≤ δ := by
    rw [← h.expL,Real.exp_le_exp]
    linarith [h.tp]
  linarith [mul_le_mul_of_nonneg_right hr h.pos.le]

end EntropyGames.Growth
