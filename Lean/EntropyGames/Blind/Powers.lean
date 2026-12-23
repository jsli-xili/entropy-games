import EntropyGames.Blind.Reduction

/-! Restrict row estimates to the states reachable from the designated
    start. The word in the all-start sum is common to every row. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {S : Type} [Fintype S] [DecidableEq S] (G : Arena S Bool) (i : S)

theorem reachable_estimate {p : List Bool → Prop} (C : ℝ)
    (h : ∀ j, Via G i j → ∃ v : List Bool, 0 < entry G v i j ∧
      ∀ w, p w → mass G i (v++w) ≤ C*2^(v.length+w.length)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, Via G i j → ∀ w, p w → mass G j w ≤ D*2^w.length := by
  refine uniform_constant (p:=fun j D =>
    Via G i j → ∀ w, p w → mass G j w ≤ D*2^w.length) ?_ ?_
  · intro j
    by_cases hj : Via G i j
    · obtain ⟨v,hv,hb⟩ := h j hj
      refine ⟨C*2^v.length / entry G v i j,fun _ w hw => ?_⟩
      rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm (mass _ _ _),mul_assoc,← pow_add]
      exact (mass_step G v w i j).trans (hb w hw)
    · exact ⟨1,fun hv => (hj hv).elim⟩
  · intro j a b hab ha hj w hw
    exact (ha hj w hw).trans (mul_le_mul_of_nonneg_right hab (by positivity))

theorem all_starts (T : Finset S) (ht : ∀ j, j ∈ T ↔ Via G i j) :
    Bounded G i ↔ ∃ D : ℝ, ∀ w, (∑ j ∈ T, mass G j w) ≤ D*2^w.length := by
  constructor
  · rw [bounded_words]
    rintro ⟨c,hc⟩
    have h (w : List Bool) : mass G i w ≤ (c:ℝ)*2^w.length := by
      unfold mass
      exact_mod_cast (show total G i w ≤ (c:ℚ)*2^w.length from hc w)
    obtain ⟨D,_,hd⟩ := reachable_estimate G i (p:=fun _ => True) c (by
      rintro j ⟨v,hv⟩
      exact ⟨v,hv,fun w _ => by simpa using h (v++w)⟩)
    refine ⟨T.card*D,fun w => ?_⟩
    rw [mul_assoc]
    simpa using Finset.sum_le_sum (s:=T) (fun j hj => hd j ((ht j).mp hj) w trivial)
  · rintro ⟨D,hd⟩
    refine ⟨D,fun k _ => ?_⟩
    obtain ⟨w,rfl,hw⟩ := H_word G i k
    rw [← hw,div_le_iff₀ (by positivity)]
    exact (Finset.single_le_sum (f:=fun j => mass G j w)
      (fun j _ => (mass_pos G j w).le) ((ht i).mpr (via_self G i))).trans (hd w)

theorem cycle_product (u : List Bool) (hu : 0 < u.length) (n : ℕ) :
    product G (prefixWord (cycle u hu) (u.length*n)) = product G u ^ n := by
  induction n with
  | zero => simp [prefixWord,product]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,cycle_prefix,pow_succ',← ih]
    simp [product]

theorem power_rows (h : PeriodicBound G i) (u : List Bool) (hu : 0 < u.length) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ j, Via G i j → ∀ n : ℕ,
      ((∑ k, (product G u ^ n) j k : ℚ) : ℝ) ≤ D*2^(u.length*n) := by
  have hs (j : S) : ∃ D : ℝ, Via G i j → ∀ n : ℕ,
      ((∑ k, (product G u ^ n) j k : ℚ) : ℝ) ≤ D*2^(u.length*n) := by
    by_cases hj : Via G i j
    · obtain ⟨v,hv⟩ := hj
      obtain ⟨C,hc⟩ := h _ (lasso_periodic v u hu)
      refine ⟨(C:ℝ)*2^v.length / entry G v i j,fun _ n => ?_⟩
      rw [← cycle_product G u hu n]
      let w := prefixWord (cycle u hu) (u.length*n)
      change mass G j w ≤ _
      rw [div_mul_eq_mul_div,le_div_iff₀ hv,mul_comm (mass _ _ _),mul_assoc,← pow_add]
      apply (mass_step G v w i j).trans
      have hh := hc (v.length+u.length*n)
      rw [prepend_prefix] at hh
      unfold mass w
      exact_mod_cast hh
    · exact ⟨1,fun hv => (hj hv).elim⟩
  exact uniform_constant hs (fun _ _ _ hab ha hj n =>
    (ha hj n).trans (mul_le_mul_of_nonneg_right hab (by positivity)))

end EntropyGames.Blind
