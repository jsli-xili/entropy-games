import EntropyGames.TM2.BitPolyDyadicMath

/- Computable conversion from the largest-root
   representation to an isolating interval. It is separate from the FinTM2
   output specification of the rate solver. -/
namespace EntropyGames.Isolation
open Polynomial TM2.BitPolyDyadic
set_option autoImplicit false

/-- The endpoints always lie strictly on opposite sides of the target. -/
def bracket (cmp : ℚ → Ordering) (b : ℕ) : ℕ → ℚ × ℚ
  | 0 => (-(2 * 2^b), 2 * 2^b)
  | k+1 =>
    let (l,u) := bracket cmp b k
    let m := (l+u)/2
    match cmp m with
    | .lt => (l,m)
    | .eq => ((l+m)/2,(m+u)/2)
    | .gt => (m,u)

def steps (b n : ℕ) := b + 3 + (b+1) * (2 * n^2)

def Correct (cmp : ℚ → Ordering) (x : ℝ) : Prop :=
  ∀ q, (cmp q = .lt → x < (q : ℝ)) ∧ (cmp q = .eq → x = (q : ℝ)) ∧
    (cmp q = .gt → (q : ℝ) < x)

theorem bracket_spec (cmp : ℚ → Ordering) (x : ℝ) (b k : ℕ)
    (hc : Correct cmp x) (hx : |x| ≤ (2 : ℝ)^b) :
    let v := bracket cmp b k
    (v.1 : ℝ) < x ∧ x < (v.2 : ℝ) ∧
      ((v.2 : ℝ) - (v.1 : ℝ)) * 2^k = 4 * (2 : ℝ)^b := by
  induction k with
  | zero =>
    simp only [bracket]
    push_cast
    have hpos : (0 : ℝ) < 2^b := by positivity
    have ha := abs_le.mp hx
    exact ⟨by linarith, by linarith, by ring⟩
  | succ k ih =>
    rw [bracket]
    generalize bracket cmp b k = lu at ih ⊢
    obtain ⟨l,u⟩ := lu
    dsimp only at ih ⊢
    have h := hc ((l+u)/2)
    split <;> rename_i he
    · have hm := h.1 he
      dsimp only
      push_cast at hm ⊢
      exact ⟨ih.1, hm, by rw [pow_succ, ← ih.2.2]; ring⟩
    · have hm := h.2.1 he
      dsimp only
      push_cast at hm ⊢
      exact ⟨by linarith [ih.1], by linarith [ih.2.1], by rw [pow_succ, ← ih.2.2]; ring⟩
    · have hm := h.2.2 he
      dsimp only
      push_cast at hm ⊢
      exact ⟨hm, ih.2.1, by rw [pow_succ, ← ih.2.2]; ring⟩

def Isolates (p : ℤ[X]) (x : ℝ) (v : ℚ × ℚ) : Prop :=
  (p.map (Int.castRingHom ℂ)).IsRoot (x : ℂ) ∧
  (v.1 : ℝ) < x ∧ x < (v.2 : ℝ) ∧
  ∀ y : ℝ, (v.1 : ℝ) ≤ y → y ≤ (v.2 : ℝ) →
    (p.map (Int.castRingHom ℂ)).IsRoot (y : ℂ) → y = x

theorem isolate (p : ℤ[X]) (x : ℝ) (cmp : ℚ → Ordering) (n b : ℕ)
    (hp : p.Monic) (hd : p.natDegree ≤ n)
    (hx : (p.map (Int.castRingHom ℂ)).IsRoot (x : ℂ))
    (hbound : ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ (2 : ℝ)^b)
    (hc : Correct cmp x) :
    Isolates p x (bracket cmp b (steps b n)) := by
  have habs : |x| ≤ (2 : ℝ)^b := by simpa using hbound _ hx
  obtain ⟨hl, hu, hw⟩ := bracket_spec cmp x b (steps b n) hc habs
  refine ⟨hx, hl, hu, ?_⟩
  intro y hyl hyu hy
  by_contra hne
  have h1 : (1 : ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have hs := int_poly_root_separation hp hp hd hd h1 hx hy hbound hbound
    (fun h => hne (Complex.ofReal_injective h.symm))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs
  let v := bracket cmp b (steps b n)
  have hdiff : |x - y| < (v.2 : ℝ) - v.1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hden : (0 : ℝ) < (2 * 2^b)^(2*n^2) := by positivity
  have hgt := (div_lt_iff₀ hden).mp (hs.trans_lt hdiff)
  have heq : (2 : ℝ)^steps b n = 8 * 2^b * (2 * 2^b)^(2*n^2) := by
    rw [steps, pow_add, pow_mul, pow_succ, pow_add]
    ring
  change ((v.2 : ℝ) - v.1) * 2^steps b n = 4 * 2^b at hw
  rw [heq] at hw
  have hgt' := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < 2^b by positivity)
  linarith only [hw, hgt', h1]

def unscale (K : ℕ) (v : ℚ × ℚ) : ℚ × ℚ := (v.1 / K, v.2 / K)

theorem root_rescale (p : ℤ[X]) (K : ℕ) (x : ℝ) :
    ((p.comp (C (K : ℤ) * X)).map (Int.castRingHom ℂ)).IsRoot (x : ℂ) ↔
      (p.map (Int.castRingHom ℂ)).IsRoot ((K * x : ℝ) : ℂ) := by
  simp [Polynomial.IsRoot, Polynomial.map_comp, Polynomial.eval_comp]

theorem unscale_spec (p : ℤ[X]) (x : ℝ) (v : ℚ × ℚ) (K : ℕ) (hk : 0 < K)
    (h : Isolates p x v) :
    Isolates (p.comp (C (K : ℤ) * X)) (x / K) (unscale K v) := by
  have hK : (0 : ℝ) < K := by exact_mod_cast hk
  obtain ⟨hr,hl,hu,hs⟩ := h
  unfold Isolates unscale
  dsimp only
  rw [root_rescale, mul_div_cancel₀ _ hK.ne']
  push_cast
  refine ⟨hr, (div_lt_div_iff_of_pos_right hK).mpr hl,
    (div_lt_div_iff_of_pos_right hK).mpr hu, ?_⟩
  intro y hy1 hy2 hy
  rw [root_rescale] at hy
  apply (eq_div_iff hK.ne').mpr
  rw [mul_comm]
  apply hs _ _ _ hy
  · rw [mul_comm]; exact (div_le_iff₀ hK).mp hy1
  · rw [mul_comm]; exact (le_div_iff₀ hK).mp hy2

variable {n m r : ℕ}

theorem steps_bound (G : Game (Fin n) (Fin m) (Fin r)) :
    steps (canonicalBitWidth G) n ≤ 8 * (explicitIntGameSize G + 1)^3 := by
  let L := explicitIntGameSize G
  have hn : n ≤ L := (explicitIntGameSize_dominates G).1
  have hmul := Nat.mul_le_mul_left (2 * L + 1 + 1)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hn 2))
  change 2 * L + 1 + 3 + (2 * L + 1 + 1) * (2 * n^2) ≤ 8 * (L + 1)^3
  nlinarith [Nat.zero_le (L^3)]

def interval (G : Game (Fin n) (Fin m) (Fin r))
    (M : Fin n → Fin n → ℕ) (i : Fin n) : ℚ × ℚ :=
  bracket (compareStateRadiusRat M i (canonicalRowBound G))
    (canonicalBitWidth G) (steps (canonicalBitWidth G) n)

theorem interval_spec (G : Game (Fin n) (Fin m) (Fin r))
    (s : G.DespotPolicy) (t : G.TribunePolicy) (i : Fin n) :
    let M := G.roundMatrix s t
    Isolates (polyListToPoly (stateValuePolyFaddeev M i)) (stateRadius M i)
      (interval G M i) := by
  classical
  intro M
  have hpos : ∀ a, ∃ j, 0 < M a j := by
    intro a
    by_contra! h
    have hz : ∀ j, M a j = 0 := fun j => Nat.eq_zero_of_le_zero (h j)
    have hp : 0 < ∑ j, M a j := G.weight_pos (t.val (s.val a))
    simp [hz] at hp
  have hrow : ∀ a, ∑ j, M a j ≤ canonicalRowBound G :=
    fun a => rowSum_le_two_pow_explicitSize G (t.val (s.val a))
  have hW : 1 ≤ canonicalRowBound G := Nat.one_le_pow _ 2 (by norm_num)
  obtain ⟨hp,hd,hx,_⟩ := stateRadius_is_max_real_root_comp M i
  rw [polyListToPoly_stateValuePolyFaddeev M i]
  apply isolate _ _ _ n (canonicalBitWidth G) hp hd hx
  · rw [reachableCharpolyCoeffs_eq_charpoly]
    let U := reachSet (fun a b => 0 < M a b) i
    apply charpoly_root_norm_le M U _ (by positivity)
    intro a _
    have hh : (∑ j, (M a j : ℝ)) ≤ (canonicalRowBound G : ℝ) := by exact_mod_cast hrow a
    simp only [canonicalRowBound, Nat.cast_pow, Nat.cast_ofNat] at hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ => Nat.cast_nonneg _)).trans hh
  · intro q
    obtain ⟨hl,he,hg⟩ := compareStateRadiusRat_correct M i (canonicalRowBound G) q hW hpos hrow
    exact ⟨hl.mp,he.mp,hg.mp⟩

theorem rational_interval_spec (R : RatGame (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (i : Fin n) :
    let G := R.toIntGame
    let sol := solveIntGameFast G x
    let M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    let p := polyListToPoly (sol.valuePolyCoeffs i)
    Isolates (p.comp (C (R.commonDenom : ℤ) * X)) (stateRadius M i / R.commonDenom)
      (unscale R.commonDenom (interval G M i)) := by
  intro G sol M p
  exact unscale_spec p _ _ _ R.commonDenom_pos (interval_spec G sol.despotPolicy sol.tribunePolicy i)

end EntropyGames.Isolation
