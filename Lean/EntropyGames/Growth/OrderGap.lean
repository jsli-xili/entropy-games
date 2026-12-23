import EntropyGames.Growth.RowOrder

/-! Comparison of orders. The analytic expansion is an explicit premise of
    the conditional degree comparison, never an input to the machine. -/
namespace EntropyGames.Growth
set_option autoImplicit false
variable {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (hn : 0 < n)

def oneRow (p : Fin n → Fin r) : Game (Fin n) (Fin n) (Fin n) where
  nextT i := {i}
  nextP i := {i}
  weight := rows G p
  nextT_nonempty _ := Finset.singleton_nonempty _
  nextP_nonempty _ := Finset.singleton_nonempty _
  weight_pos i := G.weight_pos (p i)

theorem fixedRows_exists (p : Fin n → Fin r) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ y, FixedRows G p δ y := by
  let W : ℝ := canonicalRowBound G
  have hW : 1 ≤ W := by
    unfold W canonicalRowBound
    exact_mod_cast (Nat.one_le_pow (canonicalBitWidth G) 2 (by norm_num))
  have hrow (i : Fin n) : ∑ j, ((oneRow G p).weight i j : ℝ) ≤ W := by
    change (∑ j, (G.weight (p i) j : ℝ)) ≤ (canonicalRowBound G : ℝ)
    exact_mod_cast rowSum_le_two_pow_explicitSize G (p i)
  obtain ⟨y,⟨_,hy⟩,_⟩ := exists_unique_discounted_fixedPoint
    (oneRow G p) (Real.log W) W δ hW (le_refl _) hd hd' hrow
  refine ⟨y,?_⟩
  intro i
  let a := Classical.choice (greedy_exists (oneRow G p) ((oneRow G p).actionScore y δ))
  have hs : a.s.val i = i := Finset.mem_singleton.mp (a.s.property i)
  have ht : a.t.val i = i := Finset.mem_singleton.mp (a.t.property i)
  have h : (oneRow G p).actionScore y δ (a.t.val (a.s.val i)) = y i := hy i
  rw [hs,ht] at h
  exact h

noncomputable def errorLog (G : Game (Fin n) (Fin m) (Fin r)) :=
  Real.log ((2 * (2:ℝ)^canonicalBitWidth G) ^ (12*n^3))

theorem correction_margin :
    let L := Real.log (1 / fineDelta hn G)
    2 + 8 * errorLog G < L - Real.log L := by
  intro L
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hK : 6 ≤ errorLog G := by
    have h : 1 ≤ (2:ℝ)^canonicalBitWidth G := one_le_pow₀ (by norm_num)
    have hb := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith : (2:ℝ) ≤ 2 * 2^canonicalBitWidth G)
    have hn' : 1 ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hn)
    unfold errorLog
    rw [Real.log_pow]; push_cast
    nlinarith
  have hL : 100 * errorLog G ≤ L := (fine_valid hn G).2.2.1
  have hp : 0 < L := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < L/2)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith

/-- The manuscript's discounted expansion, for one choice of rows. -/
def Expansion (p : Fin n → Fin r) (y : Fin n → ℝ) : Prop :=
  let δ := fineDelta hn G
  let L := Real.log (1/δ)
  ∀ i, |y i - Real.log (stateRadius (rows G p) i) -
    (matrixDegree (rows G p) i : ℝ) * δ * (L - Real.log L)| ≤ 4 * δ * errorLog G

def OrderLE (A B : Fin n → Fin n → ℕ) (i : Fin n) : Prop :=
  stateRadius A i < stateRadius B i ∨
    (stateRadius A i = stateRadius B i ∧ matrixDegree A i ≤ matrixDegree B i)

private theorem scalar_degree {K δ L u v a : ℝ} {j k : ℕ}
    (hd : 0 < δ) (hK : 0 ≤ K) (hL : 2 + 8*K < L) (huv : u ≤ v + 2*δ)
    (hu : |u-a-j*δ*L| ≤ 4*δ*K) (hv : |v-a-k*δ*L| ≤ 4*δ*K) : j ≤ k := by
  by_contra! hn
  have hi : (k:ℝ) + 1 ≤ j := by exact_mod_cast hn
  have hpos : 0 < L := by linarith
  have h := mul_le_mul_of_nonneg_right hi (mul_pos hd hpos).le
  have h' := mul_lt_mul_of_pos_left hL hd
  linarith [(abs_le.mp hu).1,(abs_le.mp hv).2]

/-- Only the analytic estimate is required here. The fixed points, discount
    margin and the independent-row comparison of rates are provided above. -/
theorem compare_of_expansion
    (expansion : ∀ p y, FixedRows G p (fineDelta hn G) y → Expansion G hn p y)
    (p : Fin n → Fin r) (hp : upperLegal G (fineSolution hn G).despotPolicy p)
    (s : G.DespotPolicy) (i : Fin n) :
    OrderLE (rows G p) (G.roundMatrix s (fineSolution hn G).tribunePolicy) i := by
  have hle := rate_rows G hn p hp s i
  rcases (hle.1.trans hle.2).lt_or_eq with lt | eq
  · exact Or.inl lt
  refine Or.inr ⟨eq,?_⟩
  let q := fun j => (fineSolution hn G).tribunePolicy.val (s.val j)
  have hd := (fine_valid hn G).1
  have hd1 : fineDelta hn G ≤ 1 := by linarith [(fine_valid hn G).2.1]
  obtain ⟨u,hu⟩ := fixedRows_exists G p _ hd hd1
  obtain ⟨v,hv⟩ := fixedRows_exists G q _ hd hd1
  have hgap := fixed_pair_gap G hn p hp s u v hu hv i
  have hK : 0 ≤ errorLog G := by
    apply Real.log_nonneg
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
  have hx := expansion p u hu i
  rw [eq] at hx
  exact scalar_degree hd hK (correction_margin G hn) hgap hx (expansion q v hv i)

theorem sandwich_of_expansion
    (expansion : ∀ p y, FixedRows G p (fineDelta hn G) y → Expansion G hn p y)
    (p : Fin n → Fin r) (hp : upperLegal G (fineSolution hn G).despotPolicy p)
    (s : G.DespotPolicy) (i : Fin n) :
    OrderLE (rows G p) (fineMatrix hn G) i ∧
    OrderLE (fineMatrix hn G) (G.roundMatrix s (fineSolution hn G).tribunePolicy) i := by
  let sol := fineSolution hn G
  exact ⟨compare_of_expansion G hn expansion p hp sol.despotPolicy i,
    compare_of_expansion G hn expansion (fun j => sol.tribunePolicy.val (sol.despotPolicy.val j))
      (fun j => sol.tribunePolicy.property _) s i⟩

end EntropyGames.Growth
