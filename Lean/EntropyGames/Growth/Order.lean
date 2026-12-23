import EntropyGames.Growth.ChainLower

/-! Separation of adjacent degrees at the polynomially encoded discount. -/
namespace EntropyGames.Growth
set_option autoImplicit false
variable {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (hn : 0 < n)

theorem fine_scale :
    let b := canonicalBitWidth G
    let L := Real.log (1 / fineDelta hn G)
    Scale n b (fineDelta hn G) (Real.log (2 * (2:ℝ)^b)) L (L / (6*n)) := by
  intro b L
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hb : 1 ≤ b := by unfold b canonicalBitWidth; omega
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h₂ : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  refine ⟨by exact_mod_cast hn,?_,Real.exp_log (by positivity),(fine_valid hn G).1,rfl,?_,?_⟩
  · rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    nlinarith
  · have h := (fine_valid hn G).2.2.1
    rw [Real.log_pow] at h
    push_cast at h
    rw [le_div_iff₀ (by positivity)]
    unfold b L
    linarith
  · field_simp

/-- At fixed exponential rate the centres of consecutive intervals are δL apart.
    The radius is at most δL/6. -/
theorem degree_window (p : Fin n → Fin r) :
    let δ := fineDelta hn G
    let L := Real.log (1/δ)
    ∃ x, FixedRows G p δ x ∧ ∀ i,
      |x i - Real.log (stateRadius (rows G p) i) -
        (matrixDegree (rows G p) i : ℝ)*δ*L| ≤ δ*(L/6) := by
  intro δ L
  let b := canonicalBitWidth G
  let B := Real.log (2 * (2:ℝ)^b)
  let W : ℝ := (2:ℝ)^b
  have hs := fine_scale G hn
  have hd : 0 < δ := (fine_valid hn G).1
  have hd1 : δ ≤ 1 := by unfold δ; linarith [(fine_valid hn G).2.1]
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hB : Real.log W ≤ B := Real.log_le_log (by linarith)
    (show W ≤ 2*W by linarith)
  have hrow (i : Fin n) : ∑ j, ((oneRow G p).weight i j : ℝ) ≤ W := by
    change (∑ j, (G.weight (p i) j : ℝ)) ≤ (2:ℝ)^b
    exact_mod_cast rowSum_le_two_pow_explicitSize G (p i)
  obtain ⟨x,⟨box,hx⟩,_⟩ := exists_unique_discounted_fixedPoint
    (oneRow G p) B W δ hW hB hd hd1 hrow
  have hf : FixedRows G p δ x := by
    intro i
    let a := Classical.choice (greedy_exists (oneRow G p) ((oneRow G p).actionScore x δ))
    have h₁ : a.s.val i = i := Finset.mem_singleton.mp (a.s.property i)
    have h₂ : a.t.val i = i := Finset.mem_singleton.mp (a.t.property i)
    have hh : (oneRow G p).actionScore x δ (a.t.val (a.s.val i)) = x i := hx i
    rw [h₁,h₂] at hh
    exact hh
  have live (i : Fin n) : ∃ j, 0 < rows G p i j := by
    by_contra! hh
    have hz : ∀ j, rows G p i j = 0 := fun j => Nat.eq_zero_of_le_zero (hh j)
    have hp : 0 < ∑ j, rows G p i j := G.weight_pos (p i)
    simp [hz] at hp
  have e : Equilibrium (rows G p) x b δ B := by
    refine ⟨fun i => rowSum_le_two_pow_explicitSize G (p i),live,box,?_⟩
    intro i
    have he : matrixDiscounted (rows G p) x δ i = x i := hf i
    rw [matrixRowIdentity _ _ _ _ hd.ne' (live i),he]
    simp
  refine ⟨x,hf,fun i => abs_le.mpr ?_⟩
  have hu := discount_upper hs e i
  have hl := discount_lower hs e i
  have he : (n:ℝ)*(L/(6*n)) = L/6 := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
  dsimp only [L,δ] at he ⊢
  rw [he] at hu hl
  constructor <;> linarith

private theorem degree_le {δ L y z a : ℝ} {j k : ℕ}
    (hd : 0 < δ) (hl : 4 ≤ L) (hgap : y ≤ z + 2*δ)
    (hy : |y-a-j*δ*L| ≤ δ*(L/6)) (hz : |z-a-k*δ*L| ≤ δ*(L/6)) : j ≤ k := by
  by_contra! hf
  have h₁ : (k:ℝ) + 1 ≤ j := by exact_mod_cast hf
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hd.le (show 0 ≤ L by linarith))
  linarith [mul_le_mul_of_nonneg_left hl hd.le,(abs_le.mp hy).1,(abs_le.mp hz).2]

theorem compare_order
    (p : Fin n → Fin r) (hp : upperLegal G (fineSolution hn G).despotPolicy p)
    (s : G.DespotPolicy) (i : Fin n) :
    OrderLE (rows G p) (G.roundMatrix s (fineSolution hn G).tribunePolicy) i := by
  have hle := rate_rows G hn p hp s i
  rcases (hle.1.trans hle.2).lt_or_eq with lt | eq
  · exact Or.inl lt
  refine Or.inr ⟨eq,?_⟩
  let q := fun j => (fineSolution hn G).tribunePolicy.val (s.val j)
  obtain ⟨u,hu,ub⟩ := degree_window G hn p
  obtain ⟨v,hv,vb⟩ := degree_window G hn q
  have hgap := fixed_pair_gap G hn p hp s u v hu hv i
  have hs := fine_scale G hn
  have hx := ub i
  rw [eq] at hx
  exact degree_le hs.pos (by linarith [hs.length,hs.small.1]) hgap hx (vb i)

theorem sandwich
    (p : Fin n → Fin r) (hp : upperLegal G (fineSolution hn G).despotPolicy p)
    (s : G.DespotPolicy) (i : Fin n) :
    OrderLE (rows G p) (fineMatrix hn G) i ∧
    OrderLE (fineMatrix hn G) (G.roundMatrix s (fineSolution hn G).tribunePolicy) i := by
  let sol := fineSolution hn G
  exact ⟨compare_order G hn p hp sol.despotPolicy i,
    compare_order G hn (fun j => sol.tribunePolicy.val (sol.despotPolicy.val j))
      (fun j => sol.tribunePolicy.property _) s i⟩

end EntropyGames.Growth
