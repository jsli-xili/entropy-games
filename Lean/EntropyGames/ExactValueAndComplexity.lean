import EntropyGames.FinitePrecisionOracle

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator
open Polynomial

/-- The integer principal submatrix on the reachable set from `i`. -/
noncomputable def reachableSubmatrixInt {I : Type*} [Fintype I]
    (M : I → I → ℕ) (i : I) :
    Matrix {a // a ∈ reachSet (fun u v => 0 < M u v) i}
           {a // a ∈ reachSet (fun u v => 0 < M u v) i} ℤ :=
  Matrix.of fun a b => (M a.val b.val : ℤ)

/-- Section 4.3 exact algebraic value characterization:
for any nonnegative integer matrix `M` with positive row sums, `stateRadius M i` is
the largest real root of the monic integer characteristic polynomial of `M[U]`
(which has degree `≤ Fintype.card I`). -/
theorem stateRadius_is_max_real_root_charpoly {I : Type*} [Fintype I]
    (M : I → I → ℕ) (i : I) :
    letI := Classical.decEq I
    let p : ℤ[X] := (reachableSubmatrixInt M i).charpoly
    p.Monic ∧
    p.natDegree ≤ Fintype.card I ∧
    (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius M i : ℂ) ∧
    (∀ r : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (r : ℂ) → r ≤ stateRadius M i) := by
  classical
  set U := reachSet (fun u v => 0 < M u v) i
  set A_int : Matrix {a // a ∈ U} {a // a ∈ U} ℤ := reachableSubmatrixInt M i
  set A_C : Matrix {a // a ∈ U} {a // a ∈ U} ℂ :=
    Matrix.of fun a b => (M a.val b.val : ℂ)
  have hmap : A_int.map (Int.castRingHom ℂ) = A_C := by
    ext a b
    simp [A_int, A_C, reachableSubmatrixInt]
  have hchar : A_int.charpoly.map (Int.castRingHom ℂ) = A_C.charpoly := by
    rw [← Matrix.charpoly_map, hmap]
  refine ⟨Matrix.charpoly_monic A_int, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe]
    exact Finset.card_le_univ U
  · rw [hchar]
    exact stateRadius_isRoot_charpoly M i
  · intro r hr
    rw [hchar] at hr
    have hmem : (r : ℂ) ∈ spectrum ℂ A_C :=
      (Matrix.mem_spectrum_iff_isRoot_charpoly (A := A_C) (r := (r : ℂ))).mpr hr
    have hle : (‖(r : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ A_C := by
      unfold spectralRadius
      have hqmem : (r : ℂ) ∈ quasispectrum ℂ A_C := by
        rw [quasispectrum_eq_spectrum_union_zero]
        exact Or.inl hmem
      exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ A_C) => (‖k‖₊ : ENNReal)) (r : ℂ) hqmem
    have hfin : spectralRadius ℂ A_C ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (spectralRadius_le_nnnorm A_C) ENNReal.coe_lt_top)
    have hnorm : ‖(r : ℂ)‖ ≤ (spectralRadius ℂ A_C).toReal := by
      have h1 := ENNReal.toReal_mono hfin hle
      simpa [ENNReal.coe_toReal] using h1
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    exact (le_abs_self r).trans hnorm

/-- Uniqueness of the game value: any two simultaneously optimal positional
strategy pairs achieve the exact same `logPayoff` and `stateRadius` at every initial state. -/
theorem optimal_saddle_value_unique {D T P : Type*} [Fintype D]
    (G : Game D T P)
    (s₁ s₂ : G.DespotPolicy) (t₁ t₂ : G.TribunePolicy)
    (h₁ : (∀ t' i, G.logPayoff s₁ t' i ≤ G.logPayoff s₁ t₁ i) ∧
          (∀ s' i, G.logPayoff s₁ t₁ i ≤ G.logPayoff s' t₁ i))
    (h₂ : (∀ t' i, G.logPayoff s₂ t' i ≤ G.logPayoff s₂ t₂ i) ∧
          (∀ s' i, G.logPayoff s₂ t₂ i ≤ G.logPayoff s' t₂ i)) :
    (∀ i, G.logPayoff s₁ t₁ i = G.logPayoff s₂ t₂ i) ∧
    (∀ i, stateRadius (G.roundMatrix s₁ t₁) i = stateRadius (G.roundMatrix s₂ t₂) i) := by
  have hlog : ∀ i, G.logPayoff s₁ t₁ i = G.logPayoff s₂ t₂ i := by
    intro i
    have h12 : G.logPayoff s₁ t₁ i ≤ G.logPayoff s₂ t₂ i :=
      (h₁.2 s₂ i).trans (h₂.1 t₁ i)
    have h21 : G.logPayoff s₂ t₂ i ≤ G.logPayoff s₁ t₁ i :=
      (h₂.2 s₁ i).trans (h₁.1 t₂ i)
    exact le_antisymm h12 h21
  refine ⟨hlog, fun i => ?_⟩
  have hm : ∀ (s : G.DespotPolicy) (t : G.TribunePolicy) (a : D),
      ∃ b, 0 < G.roundMatrix s t a b := by
    intro s t a
    by_contra! h
    have hz : ∀ b, G.roundMatrix s t a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hp := G.weight_pos (t.val (s.val a))
    simp [Game.roundMatrix] at hz
    simp [hz] at hp
  have hp1 : 0 < stateRadius (G.roundMatrix s₁ t₁) i := by
    have := stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s₁ t₁) (hm s₁ t₁) i
    linarith
  have hp2 : 0 < stateRadius (G.roundMatrix s₂ t₂) i := by
    have := stateRadius_ge_one (radiusLaws_inst D) (G.roundMatrix s₂ t₂) (hm s₂ t₂) i
    linarith
  have heq : Real.log (stateRadius (G.roundMatrix s₁ t₁) i) =
      Real.log (stateRadius (G.roundMatrix s₂ t₂) i) := hlog i
  exact (Real.log_injOn_pos hp1 hp2) heq

/-- Explicit polynomial-bit-length dyadic exponent `k(n, b) = 4 n^2 (b + 1) + 2 b + 2 n + 10`
for games with `n` Despot states and row-sum bound `W ≤ 2^b`. -/
def polyDyadicK (n b : ℕ) : ℕ :=
  4 * n ^ 2 * (b + 1) + 2 * b + 2 * n + 10

private lemma nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    omega

/-- Explicit polynomial bit-length guarantee (Section 4.1 of the paper):
for any `W ∈ [1, 2^b]` and `B = (b : ℝ) + 1`, the explicit `O(n^2 b)` exponent
`k = polyDyadicK n b` satisfies `2 ≤ k`, `Real.log W ≤ B`, the rational test
`4 n 2^(-k) (2B + k + 4) < separationGap n W`, and `2 * spectralError n B W (2^(-k)) < separationGap n W`. -/
theorem explicit_poly_dyadic_sufficient (n b : ℕ) (W : ℝ)
    (hW1 : 1 ≤ W) (hWb : W ≤ (2 : ℝ) ^ b) :
    let k := polyDyadicK n b
    let B : ℝ := (b : ℝ) + 1
    2 ≤ k ∧
    Real.log W ≤ B ∧
    4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) < separationGap n W ∧
    2 * spectralError n B W ((2 : ℝ)⁻¹ ^ k) < separationGap n W := by
  intro k B
  have hk2 : 2 ≤ k := by dsimp only [k, polyDyadicK]; omega
  have hlogW : Real.log W ≤ B := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h1 : Real.log W ≤ Real.log ((2 : ℝ) ^ b) :=
      Real.log_le_log (by linarith) hWb
    rw [Real.log_pow] at h1
    have h2 : (b : ℝ) * Real.log 2 ≤ (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)
      linarith
    dsimp only [B]
    linarith
  -- Bound `W * (2W)^(2n^2) ≤ 2^M` where `M = b + 2 * n^2 * (b + 1)`
  let M : ℕ := b + 2 * n ^ 2 * (b + 1)
  have hgap_lower : (2 : ℝ)⁻¹ ^ M ≤ separationGap n W := by
    unfold separationGap
    have h2W : 2 * W ≤ (2 : ℝ) ^ (b + 1) := by
      rw [pow_succ']
      linarith
    have hdenom : W * (2 * W) ^ (2 * n ^ 2) ≤ (2 : ℝ) ^ M := by
      calc W * (2 * W) ^ (2 * n ^ 2)
          ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ (b + 1)) ^ (2 * n ^ 2) :=
            mul_le_mul hWb (pow_le_pow_left₀ (by linarith) h2W _) (by positivity) (by positivity)
        _ = (2 : ℝ) ^ b * (2 : ℝ) ^ ((b + 1) * (2 * n ^ 2)) := by rw [← pow_mul]
        _ = (2 : ℝ) ^ (b + (b + 1) * (2 * n ^ 2)) := by rw [← pow_add]
        _ = (2 : ℝ) ^ M := by congr 1; dsimp only [M]; ring
    rw [inv_pow, one_div]
    exact inv_anti₀ (by positivity) hdenom
  -- Show in `ℕ` that `4 * n * (2 * (b + 1) + k + 4) < 2 ^ (k - M)`
  have hnat_strict : 4 * n * (2 * (b + 1) + k + 4) < 2 ^ (k - M) := by
    have hk_eq : k = 2 * M + 2 * n + 10 := by
      dsimp only [k, polyDyadicK, M]; ring
    have hsub : k - M = M + 2 * n + 10 := by omega
    rw [hsub]
    have h4n : 4 * n ≤ 2 ^ (n + 2) := by
      have h := nat_le_two_pow n
      have : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
      omega
    have hlin : 2 * (b + 1) + k + 4 ≤ 2 ^ (M + n + 6) := by
      have hM : M ≤ 2 ^ M := nat_le_two_pow M
      have hn : n ≤ 2 ^ n := nat_le_two_pow n
      have hbM : b ≤ M := by dsimp only [M]; omega
      have hsum_le : 2 * (b + 1) + k + 4 ≤ 4 * M + 2 * n + 16 := by omega
      have h1 : 4 * M ≤ 2 ^ (M + n + 4) := by
        calc 4 * M ≤ 4 * 2 ^ M := Nat.mul_le_mul_left 4 hM
          _ = 2 ^ (M + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ (M + n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 2 * n ≤ 2 ^ (M + n + 4) := by
        calc 2 * n ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hn
          _ = 2 ^ (n + 1) := by rw [pow_add]; ring
          _ ≤ 2 ^ (M + n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 16 ≤ 2 ^ (M + n + 4) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (M + n + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : 3 * 2 ^ (M + n + 4) ≤ 2 ^ (M + n + 6) := by
        have : 2 ^ (M + n + 6) = 4 * 2 ^ (M + n + 4) := by rw [pow_add]; ring
        omega
      omega
    calc 4 * n * (2 * (b + 1) + k + 4)
        ≤ 2 ^ (n + 2) * 2 ^ (M + n + 6) := Nat.mul_le_mul h4n hlin
      _ = 2 ^ (M + 2 * n + 8) := by rw [← pow_add]; congr 1; omega
      _ < 2 ^ (M + 2 * n + 10) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hM_le_k : M ≤ k := by dsimp only [k, polyDyadicK, M]; nlinarith
  have htest : 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) < separationGap n W := by
    have hnatR : (4 * (n : ℝ)) * (2 * ((b : ℝ) + 1) + (k : ℝ) + 4) < (2 : ℝ) ^ (k - M) := by
      exact_mod_cast hnat_strict
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hdiv : 4 * (n : ℝ) * (2 : ℝ)⁻¹ ^ k * (2 * B + (k : ℝ) + 4) < (2 : ℝ)⁻¹ ^ M := by
      dsimp only [B]
      rw [inv_pow, inv_pow]
      have hlhs : 4 * (n : ℝ) * ((2 : ℝ) ^ k)⁻¹ * (2 * ((b : ℝ) + 1) + (k : ℝ) + 4) =
          (4 * (n : ℝ) * (2 * ((b : ℝ) + 1) + (k : ℝ) + 4)) / (2 : ℝ) ^ k := by ring
      rw [hlhs, div_lt_iff₀ h2k_pos]
      have hpow_eq : ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ k = (2 : ℝ) ^ (k - M) := by
        have hadd : (2 : ℝ) ^ k = (2 : ℝ) ^ M * (2 : ℝ) ^ (k - M) := by
          rw [← pow_add, Nat.add_sub_of_le hM_le_k]
        rw [hadd, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [hpow_eq]
      exact hnatR
    exact lt_of_lt_of_le hdiv hgap_lower
  exact ⟨hk2, hlogW, htest, rational_dyadic_test_implies_hsmall n k B W hW1 hlogW htest⟩

end EntropyGames
