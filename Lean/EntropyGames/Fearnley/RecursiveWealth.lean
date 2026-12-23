import EntropyGames.Fearnley.HiddenVectorCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fearnley Sections 3.3–3.4 & 3.6: Recursive Bettor-Wealth Algorithm and Correctness Proof

Formalizes Sections 3.3, 3.4, and 3.6 of John Fearnley,
*How OpenAI Solved the $L_\infty$-Norm Contraction Problem in Polynomial Time* (`arXiv:2612.02217v1`):

1. **Algorithm Parameters (Section 3.6)**:
   - `cFrac = 1 / 2^14`, `innerRounds = 2^19 + 1` (odd),
   - `recDepth d = 4 * (Nat.log2 (2 * d) + 1) + 1` (odd, satisfies $(5/4)^D > 2d$),
   - `outerRounds N d D` (odd, $\ge \text{innerRounds}$ and $> 3 \cdot 1024 \cdot \ln(1 + |\mathcal{B}|)$).
2. **Coordinate-Wise Median & Lemmas 3.3–3.4**:
   - `listMedian`, `coordMedian`, `coordMedian_mem_inGrid`,
   - **Lemma 3.3** (`correctBet_wins_modFeedback`): if $\|y - h\|_\infty \le t'$ and a correct bet $b$
     has score $s_b(x) \ge t'$, then $b$ wins under modified feedback $v'$.
   - **Lemma 3.4** (`coordMedian_succeeds_of_majority`): if strictly more than half of the child
     return points satisfy $\|y^k - h\|_\infty \le t$, then their coordinate-wise median does too.
3. **Recursive Bettor-Wealth Algorithm & Wealth Conservation (Section 3.3)**:
   - `recSolve` parameterized by any balanced-point finder `balOracle`,
   - `recSolve_wealth_pos`, `recSolve_totalWealth_le`, `recSolve_inGrid`.
4. **Proof-Tracked Distribution Boost, Lemma 3.5, Lemma 3.6, and Main Theorem (Section 3.4)**:
   - `boostDist` (boosts top $1/5$ mass by $4\times$, renormalized by $8/5$),
   - **Lemma 3.5** (`base_case_succeeds`): every base-case call succeeds because $(5/4)^D > 2d$,
   - **Lemma 3.6** (`failing_call_weighted_log_return`): every failing call achieves
     $\sum_B \pi_B(C) \ln(1 + \frac{c}{2} m_B(C)) \ge \frac{1}{1024} T_C$,
   - **Main Theorem** (`recSolve_top_dist_le_one`): the top-level call returns $y \in G_{N, d}$
     with $\|y - h\|_\infty \le 1$, which together with Lemma 3.2 recovers $h$ in one query.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

set_option autoImplicit false

/-! ## 1. Algorithm Parameters (Section 3.6) -/

/-- Child wealth fraction $c = 2^{-14} = 1 / 16384$. -/
def cFrac : ℚ := 1 / 16384

/-- Inner recursion round count $r = 2^{19} + 1 = 524289$ (odd). -/
def innerRounds : ℕ := 524289

/-- Recursion depth $D = 4 (\lfloor \log_2(2d) \rfloor + 1) + 1$ (odd, $O(\log d)$). -/
def recDepth (d : ℕ) : ℕ := 4 * (Nat.log2 (2 * d) + 1) + 1

/-- Outer (root) round count $r_0$, odd, $\ge r$, and $> 3 \cdot 1024 \cdot (\lfloor \log_2(1 + |\mathcal{B}|) \rfloor + 1)$. -/
def outerRounds (N d D : ℕ) : ℕ :=
  max innerRounds (2 * (3 * 1024 * (Nat.log2 (1 + Fintype.card (Bettor N d D)) + 1)) + 1)

theorem recDepth_odd (d : ℕ) : Odd (recDepth d) :=
  ⟨2 * (Nat.log2 (2 * d) + 1), by unfold recDepth; omega⟩

theorem recDepth_pos (d : ℕ) : 0 < recDepth d := by
  unfold recDepth; omega

theorem innerRounds_odd : Odd innerRounds := ⟨262144, by unfold innerRounds; omega⟩

theorem outerRounds_odd (N d D : ℕ) : Odd (outerRounds N d D) := by
  unfold outerRounds
  rcases max_choice innerRounds
      (2 * (3 * 1024 * (Nat.log2 (1 + Fintype.card (Bettor N d D)) + 1)) + 1) with h | h <;> rw [h]
  · exact innerRounds_odd
  · exact ⟨3 * 1024 * (Nat.log2 (1 + Fintype.card (Bettor N d D)) + 1), by omega⟩

theorem innerRounds_le_outerRounds (N d D : ℕ) : innerRounds ≤ outerRounds N d D :=
  le_max_left _ _

/-- Key depth inequality: $(5/4)^{\mathrm{recDepth}\, d} > 2d$ (in fact $> 2d$ for all $d \ge 1$,
and even $(5/2) \cdot (25/16)^m > 2d$ where $\mathrm{recDepth}\, d = 2m + 1$). -/
theorem recDepth_pow_gt (d : ℕ) :
    (2 * d : ℚ) < (5 / 2 : ℚ) * ((25 / 16 : ℚ) ^ (recDepth d / 2)) := by
  have hk : recDepth d / 2 = 2 * (Nat.log2 (2 * d) + 1) := by unfold recDepth; omega
  rw [hk, pow_mul]
  have hbase : (2 : ℚ) ≤ (25 / 16 : ℚ) ^ 2 := by norm_num
  have hpow : (2 : ℚ) ^ (Nat.log2 (2 * d) + 1) ≤ ((25 / 16 : ℚ) ^ 2) ^ (Nat.log2 (2 * d) + 1) :=
    pow_le_pow_left₀ (by norm_num) hbase _
  have hlog : 2 * d < 2 ^ (Nat.log2 (2 * d) + 1) := by
    by_cases hd : 2 * d = 0
    · rw [hd]; positivity
    · exact Nat.lt_log2_self
  have hlogQ : (2 * d : ℚ) < (2 : ℚ) ^ (Nat.log2 (2 * d) + 1) := by exact_mod_cast hlog
  have hpos : (0 : ℚ) < ((25 / 16 : ℚ) ^ 2) ^ (Nat.log2 (2 * d) + 1) := by positivity
  linarith

/-- Key outer-rounds inequality: $(r_0 : \mathbb{R}) / 1024 > 3 \cdot \ln(1 + |\mathcal{B}|)$. -/
theorem outerRounds_gt_three_log (N d D : ℕ) :
    3 * Real.log (1 + (Fintype.card (Bettor N d D) : ℝ)) < (outerRounds N d D : ℝ) / 1024 := by
  set M := Fintype.card (Bettor N d D)
  have hlt : 1 + M < 2 ^ (Nat.log2 (1 + M) + 1) :=
    Nat.lt_log2_self
  have hltR : (1 : ℝ) + (M : ℝ) < (2 : ℝ) ^ (Nat.log2 (1 + M) + 1) := by exact_mod_cast hlt
  have hlog1 : Real.log (1 + (M : ℝ)) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 (1 + M) + 1)) :=
    Real.log_le_log (by positivity) (le_of_lt hltR)
  rw [Real.log_pow] at hlog1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlog3 : Real.log (1 + (M : ℝ)) ≤ (Nat.log2 (1 + M) + 1 : ℕ) := by
    have hnn : (0 : ℝ) ≤ (Nat.log2 (1 + M) + 1 : ℕ) := Nat.cast_nonneg _
    nlinarith
  have hge : 2 * (3 * 1024 * (Nat.log2 (1 + M) + 1)) + 1 ≤ outerRounds N d D :=
    le_max_right _ _
  have hgeR : (2 * (3 * 1024 * (Nat.log2 (1 + M) + 1)) + 1 : ℝ) ≤ (outerRounds N d D : ℝ) := by
    exact_mod_cast hge
  push_cast at hlog3 hgeR
  linarith

/-! ## 2. Coordinate-Wise Median & Lemmas 3.3–3.4 -/

/-- Median of a list of natural numbers: the element at index `xs.length / 2` in the sorted list. -/
def listMedian (xs : List ℕ) : ℕ :=
  (xs.mergeSort (fun a b => decide (a ≤ b))).getD (xs.length / 2) 1

/-- Coordinate-wise median of a list of grid points. -/
def coordMedian {d : ℕ} (xs : List (Fin d → ℕ)) : Fin d → ℕ :=
  fun i => listMedian (xs.map (fun x => x i))

private theorem mergeSort_nat_pairwise (xs : List ℕ) :
    (xs.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
  have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by rcases le_total a b with h | h <;> simp [h])
    xs
  exact hp.imp (fun h => of_decide_eq_true h)

private theorem pairwise_getElem_le {L : List ℕ} (hp : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≤ j) :
    L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

private theorem countP_le_of_forall_ge {L : List ℕ} (p : ℕ → Bool) (k : ℕ)
    (hk : k ≤ L.length) (h : ∀ j (hj : j < L.length), k ≤ j → p L[j] = false) :
    L.countP p ≤ k := by
  induction L generalizing k with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons] at hk
    cases k with
    | zero =>
      have h0 : p a = false := h 0 (by simp) (Nat.zero_le 0)
      have hrest : rest.countP p ≤ 0 := ih 0 (Nat.zero_le _) (fun j hj _ => h (j + 1) (by simpa using hj) (Nat.zero_le _))
      simp only [List.countP_cons, h0, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact hrest
    | succ k' =>
      have hrest : rest.countP p ≤ k' :=
        ih k' (by omega) (fun j hj hjk => h (j + 1) (by simpa using hj) (by omega))
      simp only [List.countP_cons]
      cases p a <;> simp <;> omega

private theorem countP_le_of_forall_le {L : List ℕ} (p : ℕ → Bool) (k : ℕ)
    (hk : k < L.length) (h : ∀ j (hj : j < L.length), j ≤ k → p L[j] = false) :
    L.countP p ≤ L.length - (k + 1) := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    simp only [List.length_cons] at hk ⊢
    have h0 : p a = false := h 0 (by simp) (Nat.zero_le k)
    simp only [List.countP_cons, h0, Bool.false_eq_true, ↓reduceIte, add_zero]
    cases k with
    | zero =>
      have := List.countP_le_length (p := p) (l := rest)
      omega
    | succ k' =>
      have hrest := ih k' (by omega) (fun j hj hjk => h (j + 1) (by simpa using hj) (by omega))
      omega

/-- If strictly more than `xs.length / 2` elements of `xs` are `≤ hi`, then `listMedian xs ≤ hi`. -/
theorem listMedian_le_of_countP {xs : List ℕ} (hne : xs ≠ []) (hi : ℕ)
    (hcnt : xs.length / 2 < xs.countP (fun a => decide (a ≤ hi))) :
    listMedian xs ≤ hi := by
  set S := xs.mergeSort (fun a b => decide (a ≤ b))
  have hlen : S.length = xs.length := List.length_mergeSort _
  have hperm : S.Perm xs := List.mergeSort_perm xs _
  have hcntS : S.countP (fun a => decide (a ≤ hi)) = xs.countP (fun a => decide (a ≤ hi)) :=
    hperm.countP_eq _
  have hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hne
  have hidx : xs.length / 2 < S.length := by omega
  have hmed : listMedian xs = S[xs.length / 2]'hidx := by
    unfold listMedian
    change S.getD (xs.length / 2) 1 = S[xs.length / 2]'hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  rw [hmed]
  by_contra hgt
  have hgt' : hi < S[xs.length / 2]'hidx := Nat.lt_of_not_le hgt
  have hp := mergeSort_nat_pairwise xs
  have hle := countP_le_of_forall_ge (L := S) (fun a => decide (a ≤ hi)) (xs.length / 2) (by omega)
    (fun j hj hjk => by
      have hSJ : S[xs.length / 2]'hidx ≤ S[j]'hj := pairwise_getElem_le hp hidx hj hjk
      exact decide_eq_false (by omega))
  omega

/-- If strictly more than `xs.length / 2` elements of `xs` are `≥ lo`, then `lo ≤ listMedian xs`. -/
theorem le_listMedian_of_countP {xs : List ℕ} (hne : xs ≠ []) (lo : ℕ)
    (hcnt : xs.length / 2 < xs.countP (fun a => decide (lo ≤ a))) :
    lo ≤ listMedian xs := by
  set S := xs.mergeSort (fun a b => decide (a ≤ b))
  have hlen : S.length = xs.length := List.length_mergeSort _
  have hperm : S.Perm xs := List.mergeSort_perm xs _
  have hcntS : S.countP (fun a => decide (lo ≤ a)) = xs.countP (fun a => decide (lo ≤ a)) :=
    hperm.countP_eq _
  have hpos : 0 < xs.length := List.length_pos_iff_ne_nil.mpr hne
  have hidx : xs.length / 2 < S.length := by omega
  have hmed : listMedian xs = S[xs.length / 2]'hidx := by
    unfold listMedian
    change S.getD (xs.length / 2) 1 = S[xs.length / 2]'hidx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rfl
  rw [hmed]
  by_contra hlt
  have hlt' : S[xs.length / 2]'hidx < lo := Nat.lt_of_not_le hlt
  have hp := mergeSort_nat_pairwise xs
  have hle := countP_le_of_forall_le (L := S) (fun a => decide (lo ≤ a)) (xs.length / 2) hidx
    (fun j hj hjk => by
      have hSJ : S[j]'hj ≤ S[xs.length / 2]'hidx := pairwise_getElem_le hp hj hidx hjk
      exact decide_eq_false (by omega))
  omega

/-- Coordinate-wise median of a nonempty list of grid points remains in $G_{N, d}$. -/
theorem coordMedian_mem_inGrid {N d : ℕ} {xs : List (Fin d → ℕ)} (hne : xs ≠ [])
    (hxs : ∀ x ∈ xs, InGrid N d x) :
    InGrid N d (coordMedian xs) := by
  intro i
  set ys := xs.map (fun x => x i)
  have hyne : ys ≠ [] := by simp [ys, hne]
  have hpos : 0 < ys.length := List.length_pos_iff_ne_nil.mpr hyne
  constructor
  · apply le_listMedian_of_countP hyne 1
    have hall : ys.countP (fun a => decide (1 ≤ a)) = ys.length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true (hxs x hx i).1
    omega
  · apply listMedian_le_of_countP hyne N
    have hall : ys.countP (fun a => decide (a ≤ N)) = ys.length := by
      rw [List.countP_eq_length]
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact decide_eq_true (hxs x hx i).2
    omega

/-- **Fearnley Lemma 3.4**:
If strictly more than half of the points in `xs` satisfy $\|y - h\|_\infty \le t$, then
`coordMedian xs` also satisfies $\|\mathrm{coordMedian}(xs) - h\|_\infty \le t$. -/
theorem coordMedian_succeeds_of_majority {d : ℕ} {xs : List (Fin d → ℕ)} (hne : xs ≠ [])
    (h : Fin d → ℕ) (t : ℕ)
    (hmaj : xs.length / 2 < xs.countP (fun y => decide (gridLInfDist y h ≤ t))) :
    gridLInfDist (coordMedian xs) h ≤ t := by
  rw [gridLInfDist_le_iff]
  intro i
  set ys := xs.map (fun x => x i)
  have hyne : ys ≠ [] := by simp [ys, hne]
  have hylen : ys.length = xs.length := List.length_map ..
  have hle_hi : listMedian ys ≤ h i + t := by
    apply listMedian_le_of_countP hyne (h i + t)
    rw [hylen]
    have hmono : xs.countP (fun y => decide (gridLInfDist y h ≤ t)) ≤
        ys.countP (fun a => decide (a ≤ h i + t)) := by
      rw [List.countP_map]
      apply List.countP_mono_left
      intro y _ hy
      have hdi := le_trans (natDist_le_gridLInfDist y h i) (of_decide_eq_true hy)
      unfold natDist at hdi
      dsimp only [Function.comp_def]
      exact decide_eq_true (by split_ifs at hdi <;> omega)
    omega
  have hge_lo : h i - t ≤ listMedian ys := by
    apply le_listMedian_of_countP hyne (h i - t)
    rw [hylen]
    have hmono : xs.countP (fun y => decide (gridLInfDist y h ≤ t)) ≤
        ys.countP (fun a => decide (h i - t ≤ a)) := by
      rw [List.countP_map]
      apply List.countP_mono_left
      intro y _ hy
      have hdi := le_trans (natDist_le_gridLInfDist y h i) (of_decide_eq_true hy)
      unfold natDist at hdi
      dsimp only [Function.comp_def]
      exact decide_eq_true (by split_ifs at hdi <;> omega)
    omega
  unfold coordMedian natDist
  change (if listMedian ys ≤ h i then h i - listMedian ys else listMedian ys - h i) ≤ t
  split_ifs <;> omega

/-- Modified feedback $v'$ constructed by parent call from proposal $x$, child return $y$, and
oracle feedback $v = f(y)$: `+` if $y_i > x_i$, `-` if $y_i < x_i$, and $v_i$ if $y_i = x_i$. -/
def modFeedback {d : ℕ} (x y : Fin d → ℕ) (v : Fin d → Sign) : Fin d → Sign :=
  fun i => if x i < y i then true else if y i < x i then false else v i

/-- **Fearnley Lemma 3.3**:
If $y$ satisfies $\|y - h\|_\infty \le t'$ (with $t' \ge 1$) and `IsLInfOracleAt h f y`,
then any correct bet $b = (i, h_i, \sigma)$ with score $s_b(x) \ge t'$ wins under the
modified feedback $v' = \mathrm{modFeedback}\, x\, y\, (f\, y)$. -/
theorem correctBet_wins_modFeedback {N d : ℕ} (h x y : Fin d → ℕ)
    (f : (Fin d → ℕ) → Fin d → Sign) (t' : ℕ) (ht' : 1 ≤ t')
    (hdist : gridLInfDist y h ≤ t') (horacle : IsLInfOracleAt h f y)
    (b : Bet N d) (hcorr : b.evenVal = h b.coord) (hscore : (t' : ℤ) ≤ betScore b x) :
    modFeedback x y (f y) b.coord = b.sign := by
  have hdi : natDist (y b.coord) (h b.coord) ≤ t' :=
    le_trans (natDist_le_gridLInfDist y h b.coord) hdist
  unfold betScore at hscore
  rw [hcorr] at hscore
  unfold modFeedback
  cases hb : b.sign
  · -- b.sign = false: x_i - h_i ≥ t', so y_i ≤ h_i + t' ≤ x_i
    rw [hb] at hscore
    simp only [Bool.false_eq_true, ↓reduceIte] at hscore
    have hyl : y b.coord ≤ h b.coord + t' := by
      unfold natDist at hdi; split_ifs at hdi <;> omega
    have hnotgt : ¬ x b.coord < y b.coord := by omega
    rw [if_neg hnotgt]
    by_cases hlt : y b.coord < x b.coord
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have hyeq : y b.coord = h b.coord + t' := by omega
      have hnat : natDist (y b.coord) (h b.coord) = t' := by
        unfold natDist; rw [if_neg (by omega)]; omega
      have hmax : natDist (y b.coord) (h b.coord) = gridLInfDist y h := by
        have := natDist_le_gridLInfDist y h b.coord; omega
      exact (horacle b.coord hmax).2 (by omega)
  · -- b.sign = true: h_i - x_i ≥ t', so y_i ≥ h_i - t' ≥ x_i
    rw [hb] at hscore
    simp only [↓reduceIte] at hscore
    have hyg : h b.coord ≤ y b.coord + t' := by
      unfold natDist at hdi; split_ifs at hdi <;> omega
    by_cases hgt : x b.coord < y b.coord
    · rw [if_pos hgt]
    · rw [if_neg hgt]
      have hnotlt : ¬ y b.coord < x b.coord := by omega
      rw [if_neg hnotlt]
      have hyeq : y b.coord + t' = h b.coord := by omega
      have hnat : natDist (y b.coord) (h b.coord) = t' := by
        unfold natDist; rw [if_pos (by omega)]; omega
      have hmax : natDist (y b.coord) (h b.coord) = gridLInfDist y h := by
        have := natDist_le_gridLInfDist y h b.coord; omega
      exact (horacle b.coord hmax).1 (by omega)

/-! ## 3. Recursive Bettor-Wealth Algorithm & Wealth Conservation (Section 3.3) -/

/-- Threshold update when recursing from depth `j` to `j + 1` with proposal `x`:
bettors with rule `dynamic j b_t` get threshold `max 1 (betScore b_t x)`. -/
def updateThresholds {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ) (τ : Bettor N d D → ℤ) :
    Bettor N d D → ℤ :=
  fun B =>
    match B.rule with
    | ThresholdRule.default => τ B
    | ThresholdRule.dynamic dep bt =>
      if dep.val = j then max 1 (betScore bt x) else τ B

theorem updateThresholds_ge_one {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ) (τ : Bettor N d D → ℤ)
    (hτ : ∀ B, 1 ≤ τ B) (B : Bettor N d D) :
    1 ≤ updateThresholds j x τ B := by
  unfold updateThresholds
  cases h : B.rule with
  | default => exact hτ B
  | dynamic dep bt =>
    dsimp only
    split_ifs
    · exact le_max_left _ _
    · exact hτ B

/-- Initial thresholds at the root (depth 0): `1` for `default`, `N` for `dynamic`. -/
def initThresholds (N d D : ℕ) : Bettor N d D → ℤ :=
  fun B =>
    match B.rule with
    | ThresholdRule.default => 1
    | ThresholdRule.dynamic _ _ => (N : ℤ)

theorem initThresholds_ge_one {N d D : ℕ} (hN : 1 ≤ N) (B : Bettor N d D) :
    1 ≤ initThresholds N d D B := by
  unfold initThresholds
  cases B.rule with
  | default => dsimp only; omega
  | dynamic _ _ => dsimp only; exact_mod_cast hN

/-- Wealth update at the end of a round with proposal `x`, modified feedback `v'`,
and child return wealth `wRet`. -/
def roundWealthUpdate {N d D : ℕ} (τ : Bettor N d D → ℤ) (x : Fin d → ℕ) (v' : Fin d → Sign)
    (w wRet : Bettor N d D → ℚ) : Bettor N d D → ℚ :=
  fun B => (1 - cFrac) * w B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) + wRet B

/-- One recursive call of Fearnley's algorithm at remaining depth `rem` (current depth `j = D - rem`),
given ancestor proposals `anc`, current weights `w`, and thresholds `τ`.
Returns `(y, wOut)` where `y` is the coordinate-wise median of child returns (or of `anc` at `rem = 0`). -/
def recSolve {N d D : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign)
    (balOracle : (Bettor N d D → ℚ) → (Bettor N d D → ℤ) → (Fin d → ℕ)) :
    (rem : ℕ) → List (Fin d → ℕ) → (Bettor N d D → ℚ) → (Bettor N d D → ℤ) →
      (Fin d → ℕ) × (Bettor N d D → ℚ)
  | 0, anc, w, _ => (coordMedian anc, w)
  | rem + 1, anc, w, τ =>
    let j := D - (rem + 1)
    let K := if j = 0 then outerRounds N d D else innerRounds
    let rec loop (k : ℕ) (wCur : Bettor N d D → ℚ) (ysRev : List (Fin d → ℕ)) :
        (Fin d → ℕ) × (Bettor N d D → ℚ) :=
      match k with
      | 0 => (coordMedian ysRev.reverse, wCur)
      | k' + 1 =>
        let x := balOracle wCur τ
        let wChild : Bettor N d D → ℚ := fun B => cFrac * wCur B
        let τChild := updateThresholds j x τ
        let (y, wRet) := recSolve f balOracle rem (anc ++ [x]) wChild τChild
        let v' := modFeedback x y (f y)
        let wNext := roundWealthUpdate τ x v' wCur wRet
        loop k' wNext (y :: ysRev)
    loop K w []

/-- A balanced-point oracle is valid if for every nonnegative weight vector `w` and thresholds `τ ≥ 1`,
it returns a balanced grid point `x ∈ G_{N, d}`. -/
def IsValidBalOracle {N d D : ℕ}
    (balOracle : (Bettor N d D → ℚ) → (Bettor N d D → ℤ) → (Fin d → ℕ)) : Prop :=
  ∀ (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ),
    (∀ B, 0 ≤ w B) → (∀ B, 1 ≤ τ B) →
    InGrid N d (balOracle w τ) ∧ IsBalanced w τ (balOracle w τ)

/-- Simultaneous invariants of `recSolve`:
1. Output grid point is in $G_{N, d}$ (whenever `rem > 0` or `anc ≠ []`);
2. Returned wealth is strictly positive (if input wealth is strictly positive);
3. Total wealth is non-increasing ($\sum_B w^{\text{out}}_B \le \sum_B w^{\text{in}}_B$). -/
theorem recSolve_invariants {N d D : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign)
    (balOracle : (Bettor N d D → ℚ) → (Bettor N d D → ℤ) → (Fin d → ℕ))
    (hbal : IsValidBalOracle balOracle) :
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ),
      (∀ x ∈ anc, InGrid N d x) →
      (rem = 0 → anc ≠ []) →
      (∀ B, 0 < w B) →
      (∀ B, 1 ≤ τ B) →
      let res := recSolve f balOracle rem anc w τ
      InGrid N d res.1 ∧
      (∀ B, 0 < res.2 B) ∧
      (∑ B : Bettor N d D, res.2 B) ≤ ∑ B : Bettor N d D, w B
  | 0, anc, w, τ, hanc, hne, hw, _ => by
    rw [recSolve]
    exact ⟨coordMedian_mem_inGrid (hne rfl) hanc, hw, le_refl _⟩
  | rem + 1, anc, w, τ, hanc, _, hw, hτ => by
    rw [recSolve]
    dsimp only
    set j := D - (rem + 1)
    set K := if j = 0 then outerRounds N d D else innerRounds
    have hKpos : 0 < K := by
      dsimp only [K]; split_ifs
      · exact lt_of_lt_of_le (by unfold innerRounds; omega) (innerRounds_le_outerRounds N d D)
      · unfold innerRounds; omega
    -- Induction on the loop counter k
    suffices hloop : ∀ (k : ℕ) (wCur : Bettor N d D → ℚ) (ysRev : List (Fin d → ℕ)),
        (k = 0 → ysRev ≠ []) →
        (∀ y ∈ ysRev, InGrid N d y) →
        (∀ B, 0 < wCur B) →
        let res := recSolve.loop f balOracle rem anc τ j k wCur ysRev
        InGrid N d res.1 ∧
        (∀ B, 0 < res.2 B) ∧
        (∑ B : Bettor N d D, res.2 B) ≤ ∑ B : Bettor N d D, wCur B by
      exact hloop K w [] (fun h => absurd h (by omega)) (by simp) hw
    intro k
    induction k with
    | zero =>
      intro wCur ysRev hne hys hwCur
      rw [recSolve.loop]
      have hrev_ne : ysRev.reverse ≠ [] := by simp [hne rfl]
      refine ⟨coordMedian_mem_inGrid hrev_ne (fun y hy => hys y (List.mem_reverse.mp hy)),
              hwCur, le_refl _⟩
    | succ k' ih =>
      intro wCur ysRev _ hys hwCur
      rw [recSolve.loop]
      dsimp only
      set x := balOracle wCur τ
      have ⟨hxGrid, hxBal⟩ := hbal wCur τ (fun B => le_of_lt (hwCur B)) hτ
      set wChild : Bettor N d D → ℚ := fun B => cFrac * wCur B
      set τChild := updateThresholds j x τ
      have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
      have hchild := recSolve_invariants f balOracle hbal rem (anc ++ [x]) wChild τChild
        (fun z hz => by
          rcases List.mem_append.mp hz with h | h
          · exact hanc z h
          · simp only [List.mem_singleton] at h; rw [h]; exact hxGrid)
        (fun _ => by simp)
        (fun B => mul_pos hcpos (hwCur B))
        (updateThresholds_ge_one j x τ hτ)
      set resC := recSolve f balOracle rem (anc ++ [x]) wChild τChild
      obtain ⟨hyGrid, hwRetPos, hwRetSum⟩ := hchild
      set v' := modFeedback x resC.1 (f resC.1)
      set wNext := roundWealthUpdate τ x v' wCur resC.2
      have hwNextPos : ∀ B, 0 < wNext B := by
        intro B
        unfold wNext roundWealthUpdate
        have hpay := (bettorPayoff_abs_le_one B (τ B) x v').1
        have hpayQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hpay
        have h1 : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
        have h2 : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
        have h3 : 0 < (1 - cFrac) * wCur B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) :=
          mul_pos (mul_pos h1 (hwCur B)) h2
        linarith [hwRetPos B]
      have hwNextSum : ∑ B : Bettor N d D, wNext B ≤ ∑ B : Bettor N d D, wCur B := by
        unfold wNext roundWealthUpdate
        rw [Finset.sum_add_distrib]
        have hsplit : ∑ B : Bettor N d D,
            (1 - cFrac) * wCur B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) =
            (1 - cFrac) * (∑ B, wCur B) +
            ((1 - cFrac) / 16) * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro B _; ring
        rw [hsplit]
        have hbal_le : ∑ B : Bettor N d D, wCur B * (bettorPayoff B (τ B) x v' : ℚ) ≤ 0 := hxBal v'
        have h1mc : (0 : ℚ) ≤ (1 - cFrac) / 16 := by unfold cFrac; norm_num
        have hneg : ((1 - cFrac) / 16) * ∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h1mc hbal_le
        have hret : ∑ B, resC.2 B ≤ cFrac * ∑ B, wCur B := by
          have : ∑ B, wChild B = cFrac * ∑ B, wCur B := by
            unfold wChild; rw [Finset.mul_sum]
          linarith
        linarith
      have hrec := ih wNext (resC.1 :: ysRev) (fun _ => List.cons_ne_nil _ _)
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hyGrid
          · exact hys y hy')
        hwNextPos
      exact ⟨hrec.1, hrec.2.1, le_trans hrec.2.2 hwNextSum⟩

/-! ## 4. Proof-Tracked Distribution Boost & Lemma 3.5 (Section 3.4) -/

/-- Signed coordinate $u = (i, \sigma) \in [d] \times \{-, +\}$. -/
abbrev SignedCoord (d : ℕ) := Fin d × Sign

/-- The correct bet $b_u = (i, h_i, \sigma)$ for a signed coordinate $u = (i, \sigma)$ relative
to an even hidden vector $h \in G_{N, d}$. -/
def correctBet {N d : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (u : SignedCoord d) : Bet N d :=
  Bet.mkEven u.1 (h u.1) (hhGrid u.1).1 (hhGrid u.1).2 (hheven u.1) u.2

theorem correctBet_evenVal {N d : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (u : SignedCoord d) :
    (correctBet h hhGrid hheven u).evenVal = h u.1 :=
  Bet.mkEven_evenVal _ _ _ _ _ _

/-- Score of signed coordinate $u$ at point $x$ relative to $h$: $s_{b_u}(x) \in \mathbb{Z}$. -/
def signedScore {d : ℕ} (h x : Fin d → ℕ) (u : SignedCoord d) : ℤ :=
  if u.2 then (h u.1 : ℤ) - (x u.1 : ℤ) else (x u.1 : ℤ) - (h u.1 : ℤ)

theorem betScore_correctBet {N d : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (x : Fin d → ℕ) (u : SignedCoord d) :
    betScore (correctBet h hhGrid hheven u) x = signedScore h x u := by
  unfold betScore signedScore
  rw [correctBet_evenVal]
  rfl

/-- Probability distribution on `SignedCoord d`. -/
def IsProbDist {d : ℕ} (p : SignedCoord d → ℚ) : Prop :=
  (∀ u, 0 ≤ p u) ∧ (∑ u : SignedCoord d, p u) = 1

/-- Uniform distribution on `SignedCoord d` (when $0 < d$). -/
def uniformDist (d : ℕ) : SignedCoord d → ℚ :=
  fun _ => 1 / (2 * d : ℚ)

theorem uniformDist_isProbDist {d : ℕ} (hd : 0 < d) : IsProbDist (uniformDist d) := by
  refine ⟨fun _ => by unfold uniformDist; positivity, ?_⟩
  unfold uniformDist
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- Allocate up to budget `b` across a list `L` of distinct signed coordinates, returning the
allocation function `a : SignedCoord d → ℚ`. -/
def allocTop {d : ℕ} (p : SignedCoord d → ℚ) : List (SignedCoord d) → ℚ → SignedCoord d → ℚ
  | [], _, _ => 0
  | u :: rest, b, w =>
    let a := min (p u) b
    if w = u then a else allocTop p rest (b - a) w

theorem allocTop_bounds {d : ℕ} (p : SignedCoord d → ℚ) (hp : ∀ u, 0 ≤ p u) :
    ∀ (L : List (SignedCoord d)) (b : ℚ) (_hb : 0 ≤ b) (w : SignedCoord d),
      0 ≤ allocTop p L b w ∧ allocTop p L b w ≤ p w
  | [], _, _, w => ⟨le_refl 0, hp w⟩
  | u :: rest, b, hb, w => by
    unfold allocTop
    dsimp only
    split_ifs with hwu
    · subst hwu
      exact ⟨le_min (hp w) hb, min_le_left _ _⟩
    · exact allocTop_bounds p hp rest (b - min (p u) b) (by linarith [min_le_right (p u) b]) w

theorem allocTop_sum {d : ℕ} (p : SignedCoord d → ℚ) (hp : ∀ u, 0 ≤ p u) :
    ∀ (L : List (SignedCoord d)) (_hnd : L.Nodup) (b : ℚ) (_hb : 0 ≤ b),
      (L.map (allocTop p L b)).sum = min ((L.map p).sum) b
  | [], _, b, hb => by simp [min_eq_left hb]
  | u :: rest, hnd, b, hb => by
    obtain ⟨hu_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hrest_eq : rest.map (allocTop p (u :: rest) b) =
        rest.map (allocTop p rest (b - min (p u) b)) := by
      apply List.map_congr_left
      intro w hw
      conv_lhs => unfold allocTop
      dsimp only
      rw [if_neg (fun h => hu_not (by rw [← h]; exact hw))]
    simp only [List.map_cons, List.sum_cons]
    rw [hrest_eq, allocTop_sum p hp rest hrest_nd (b - min (p u) b) (by linarith [min_le_right (p u) b])]
    have hu_val : allocTop p (u :: rest) b u = min (p u) b := by
      unfold allocTop; simp
    rw [hu_val]
    by_cases hpb : p u ≤ b
    · rw [min_eq_left hpb]
      rcases le_total (rest.map p).sum (b - p u) with h | h
      · rw [min_eq_left h, min_eq_left (by linarith)]
      · rw [min_eq_right h, min_eq_right (by linarith)]; ring
    · have hbp : b ≤ p u := le_of_lt (not_le.mp hpb)
      rw [min_eq_right hbp, sub_self]
      have hrest_nn : 0 ≤ (rest.map p).sum := by
        apply List.sum_nonneg
        intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact hp w
      rw [min_eq_right hrest_nn, min_eq_right (by linarith)]
      ring

theorem allocTop_full_of_prefix_le {d : ℕ} (p : SignedCoord d → ℚ) (hp : ∀ u, 0 ≤ p u) :
    ∀ (L : List (SignedCoord d)) (_hnd : L.Nodup) (b : ℚ) (_hb : 0 ≤ b)
      (u : SignedCoord d) (_hu : u ∈ L)
      (_hpref : ∀ (L1 L2 : List (SignedCoord d)), L = L1 ++ u :: L2 → (L1.map p).sum + p u ≤ b),
      allocTop p L b u = p u
  | [], _, _, _, _, hu, _ => absurd hu (List.not_mem_nil)
  | v :: rest, hnd, b, hb, u, hu, hpref => by
    obtain ⟨hv_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    unfold allocTop
    dsimp only
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      have h0 := hpref [] rest rfl
      simp only [List.map_nil, List.sum_nil, zero_add] at h0
      exact min_eq_left h0
    · rw [if_neg huv]
      have hu_rest : u ∈ rest := by
        rcases List.mem_cons.mp hu with rfl | h
        · exact absurd rfl huv
        · exact h
      -- Show p v ≤ b because v appears before u in L
      obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hu_rest
      have hfull := hpref (v :: L1) L2 (by simp [hsplit])
      simp only [List.map_cons, List.sum_cons] at hfull
      have hL1_nn : 0 ≤ (L1.map p).sum := List.sum_nonneg (fun x hx => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; exact hp w)
      have hpv_le : p v ≤ b := by linarith [hp u]
      rw [min_eq_left hpv_le]
      apply allocTop_full_of_prefix_le p hp rest hrest_nd (b - p v) (by linarith) u hu_rest
      intro M1 M2 hM
      have hfull2 := hpref (v :: M1) M2 (by simp [hM])
      simp only [List.map_cons, List.sum_cons] at hfull2
      linarith

/-- Sorted enumeration of all $2d$ signed coordinates in non-increasing order of `signedScore h x`. -/
noncomputable def sortedSignedCoords {d : ℕ} (h x : Fin d → ℕ) : List (SignedCoord d) :=
  ((Finset.univ : Finset (SignedCoord d)).toList).mergeSort
    (fun u v => decide (signedScore h x v ≤ signedScore h x u))

theorem sortedSignedCoords_nodup {d : ℕ} (h x : Fin d → ℕ) :
    (sortedSignedCoords h x).Nodup := by
  unfold sortedSignedCoords
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

theorem sortedSignedCoords_mem {d : ℕ} (h x : Fin d → ℕ) (u : SignedCoord d) :
    u ∈ sortedSignedCoords h x := by
  unfold sortedSignedCoords
  rw [List.mem_mergeSort]
  exact Finset.mem_toList.mpr (Finset.mem_univ u)

theorem sortedSignedCoords_pairwise {d : ℕ} (h x : Fin d → ℕ) :
    (sortedSignedCoords h x).Pairwise (fun u v => signedScore h x v ≤ signedScore h x u) := by
  unfold sortedSignedCoords
  have hp := List.pairwise_mergeSort
    (le := fun u v : SignedCoord d => decide (signedScore h x v ≤ signedScore h x u))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
    (fun a b => by rcases le_total (signedScore h x b) (signedScore h x a) with h | h <;> simp [h])
    (Finset.univ : Finset (SignedCoord d)).toList
  exact hp.imp (fun h => of_decide_eq_true h)

/-- Boosted probability distribution $p'(u) = (p(u) + 3 a(u)) / (8/5)$, where $a(u)$ allocates
budget $1/5$ greedily in non-increasing order of `signedScore h x`. -/
noncomputable def boostDist {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) : SignedCoord d → ℚ :=
  let a := allocTop p (sortedSignedCoords h x) (1 / 5 : ℚ)
  fun u => (p u + 3 * a u) / (8 / 5 : ℚ)

theorem boostDist_isProbDist {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) (hp : IsProbDist p) :
    IsProbDist (boostDist h x p) := by
  set L := sortedSignedCoords h x
  have hnd : L.Nodup := sortedSignedCoords_nodup h x
  have hmem : ∀ u : SignedCoord d, u ∈ L := sortedSignedCoords_mem h x
  have hsum_eq : ∀ (g : SignedCoord d → ℚ), (L.map g).sum = ∑ u : SignedCoord d, g u := by
    intro g
    have hperm : L.Perm (Finset.univ : Finset (SignedCoord d)).toList :=
      List.mergeSort_perm _ _
    rw [(hperm.map g).sum_eq]
    simpa [Finset.sum_map_toList] using (Finset.sum_toList (Finset.univ : Finset (SignedCoord d)) g)
  constructor
  · intro u
    unfold boostDist
    have ha := (allocTop_bounds p hp.1 L (1 / 5) (by norm_num) u).1
    have hpu := hp.1 u
    linarith
  · unfold boostDist
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2]
    rw [← hsum_eq (allocTop p L (1 / 5)), allocTop_sum p hp.1 L hnd (1 / 5) (by norm_num)]
    rw [hsum_eq p, hp.2, min_eq_right (by norm_num : (1 / 5 : ℚ) ≤ 1)]
    norm_num

theorem boostDist_le {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) (hp : IsProbDist p)
    (u : SignedCoord d) :
    boostDist h x p u ≤ (5 / 2 : ℚ) * p u := by
  unfold boostDist
  have ha := (allocTop_bounds p hp.1 (sortedSignedCoords h x) (1 / 5) (by norm_num) u).2
  linarith

theorem boostDist_ge {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) (hp : IsProbDist p)
    (u : SignedCoord d) :
    (5 / 8 : ℚ) * p u ≤ boostDist h x p u := by
  unfold boostDist
  have ha := (allocTop_bounds p hp.1 (sortedSignedCoords h x) (1 / 5) (by norm_num) u).1
  linarith

/-- If `signedScore h x u > t` and total probability mass of coordinates with score `> t` is `≤ 1/5`,
then `u` receives full boost: `boostDist h x p u = (5 / 2) * p u`. -/
theorem boostDist_eq_of_high_score {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ)
    (hp : IsProbDist p) (t : ℤ) (u : SignedCoord d)
    (hgt : t < signedScore h x u)
    (hmass : (∑ w ∈ (Finset.univ : Finset (SignedCoord d)).filter (fun w => t < signedScore h x w), p w) ≤ 1 / 5) :
    boostDist h x p u = (5 / 2 : ℚ) * p u := by
  set L := sortedSignedCoords h x
  have hnd : L.Nodup := sortedSignedCoords_nodup h x
  have hpw : L.Pairwise (fun a b => signedScore h x b ≤ signedScore h x a) :=
    sortedSignedCoords_pairwise h x
  have ha_eq : allocTop p L (1 / 5) u = p u := by
    apply allocTop_full_of_prefix_le p hp.1 L hnd (1 / 5) (by norm_num) u (sortedSignedCoords_mem h x u)
    intro L1 L2 hsplit
    rw [hsplit] at hnd hpw
    have hL1_nd : (L1 ++ [u]).Nodup :=
      hnd.sublist (List.Sublist.append_left (List.Sublist.cons_cons u (List.nil_sublist L2)) L1)
    have hsub : (L1 ++ [u]).toFinset ⊆
        (Finset.univ : Finset (SignedCoord d)).filter (fun w => t < signedScore h x w) := by
      intro w hw
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ w, ?_⟩
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw1 | rfl
      · have hrel : signedScore h x u ≤ signedScore h x w :=
          (List.pairwise_append.mp hpw).2.2 w hw1 u (List.mem_cons_self ..)
        omega
      · exact hgt
    have hsum1 : (L1.map p).sum + p u = ∑ w ∈ (L1 ++ [u]).toFinset, p w := by
      rw [List.sum_toFinset _ hL1_nd]
      simp [List.map_append]
    rw [hsum1]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w)) hmass
  unfold boostDist
  rw [ha_eq]
  ring

/-- **Fearnley Lemma 3.5 (Base-Case Always Succeeds)**:
Given an odd-length list `anc` of $D = \mathrm{recDepth}\, d$ ancestor proposals, targets
`t_0 ≤ t_1 ≤ ... ≤ t_{D-1} ≤ tBase`, and distributions `p_0, ..., p_D` starting at `uniformDist d`
where each step boosts `p_k` at `anc[k]` and satisfies Eq. (1)
`∑_{w : s_w(anc[k]) > t_k} p_k(w) ≤ 1/5`, the median `coordMedian anc` satisfies
`gridLInfDist (coordMedian anc) h ≤ tBase`. -/
theorem base_case_succeeds {d : ℕ} (hd : 0 < d) (h : Fin d → ℕ)
    (anc : List (Fin d → ℕ)) (hlen : anc.length = recDepth d)
    (targets : Fin (recDepth d) → ℕ) (tBase : ℕ)
    (ht_mono : ∀ k : Fin (recDepth d), targets k ≤ tBase)
    (dists : Fin (recDepth d + 1) → SignedCoord d → ℚ)
    (hd0 : dists 0 = uniformDist d)
    (hd_step : ∀ k : Fin (recDepth d),
      dists k.succ = boostDist h (anc[k.val]'(by omega)) (dists k.castSucc))
    (heq1 : ∀ k : Fin (recDepth d),
      (∑ w ∈ (Finset.univ : Finset (SignedCoord d)).filter
        (fun w => (targets k : ℤ) < signedScore h (anc[k.val]'(by omega)) w),
        dists k.castSucc w) ≤ 1 / 5) :
    gridLInfDist (coordMedian anc) h ≤ tBase := by
  have hprob : ∀ k : Fin (recDepth d + 1), IsProbDist (dists k) := by
    intro ⟨k, hk⟩
    induction k with
    | zero =>
      change IsProbDist (dists 0)
      rw [hd0]; exact uniformDist_isProbDist hd
    | succ k ih =>
      have hk' : k < recDepth d := by omega
      have hstep := hd_step ⟨k, hk'⟩
      change IsProbDist (dists ⟨k + 1, hk⟩)
      rw [show (⟨k + 1, hk⟩ : Fin (recDepth d + 1)) = (⟨k, hk'⟩ : Fin (recDepth d)).succ from rfl, hstep]
      exact boostDist_isProbDist h _ _ (ih (by omega))
  by_contra hfail
  have hgt : tBase < gridLInfDist (coordMedian anc) h := Nat.lt_of_not_le hfail
  -- Pick a coordinate i achieving natDist > tBase
  have hex : ∃ i : Fin d, tBase < natDist (coordMedian anc i) (h i) := by
    by_contra hall
    push_neg at hall
    have : gridLInfDist (coordMedian anc) h ≤ tBase := (gridLInfDist_le_iff _ _ _).mpr hall
    omega
  obtain ⟨i, hi⟩ := hex
  have hne : anc ≠ [] := by
    intro hempty; rw [hempty] at hlen; have := recDepth_pos d; simp at hlen; omega
  set ys := anc.map (fun x => x i)
  have hyne : ys ≠ [] := by simp [ys, hne]
  have hylen : ys.length = recDepth d := by simp [ys, hlen]
  -- Determine the failing signed coordinate u = (i, σ)
  have hcount_compl : ∀ (L : List ℕ) (q : ℕ → Bool),
      L.countP q + L.countP (fun a => !q a) = L.length := by
    intro L q
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.countP_cons, List.length_cons]
      cases q a <;> simp <;> omega
  have hu_ex : ∃ σ : Sign,
      recDepth d / 2 < anc.countP (fun x => decide ((tBase : ℤ) < signedScore h x (i, σ))) := by
    have hi' : tBase < natDist (listMedian ys) (h i) := hi
    by_cases hlt : listMedian ys < h i
    · have hlt2 : listMedian ys + tBase < h i := by
        unfold natDist at hi'; rw [if_pos (le_of_lt hlt)] at hi'; omega
      refine ⟨true, ?_⟩
      have hnot_ge : ¬ (ys.length / 2 < ys.countP (fun a => decide (h i - tBase ≤ a))) := by
        intro hcnt
        have := le_listMedian_of_countP hyne (h i - tBase) hcnt
        omega
      have hcomp : ys.countP (fun a => decide (h i - tBase ≤ a)) +
          ys.countP (fun a => decide (a < h i - tBase)) = ys.length := by
        have := hcount_compl ys (fun a => decide (h i - tBase ≤ a))
        have hEq : ys.countP (fun a => !decide (h i - tBase ≤ a)) =
            ys.countP (fun a => decide (a < h i - tBase)) := by
          apply List.countP_congr; intro a _; simp; omega
        omega
      obtain ⟨m, hm⟩ := recDepth_odd d
      have hcnt_lt : recDepth d / 2 < ys.countP (fun a => decide (a < h i - tBase)) := by omega
      have hmap_eq : ys.countP (fun a => decide (a < h i - tBase)) =
          anc.countP (fun x => decide ((tBase : ℤ) < signedScore h x (i, true))) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro x _
        simp only [Function.comp_def, signedScore, ↓reduceIte, decide_eq_true_eq]
        omega
      omega
    · have hgt2 : h i + tBase < listMedian ys := by
        unfold natDist at hi'
        by_cases heq : listMedian ys = h i
        · rw [if_pos (le_of_eq heq)] at hi'; omega
        · rw [if_neg (by omega)] at hi'; omega
      refine ⟨false, ?_⟩
      have hnot_le : ¬ (ys.length / 2 < ys.countP (fun a => decide (a ≤ h i + tBase))) := by
        intro hcnt
        have := listMedian_le_of_countP hyne (h i + tBase) hcnt
        omega
      have hcomp : ys.countP (fun a => decide (a ≤ h i + tBase)) +
          ys.countP (fun a => decide (h i + tBase < a)) = ys.length := by
        have := hcount_compl ys (fun a => decide (a ≤ h i + tBase))
        have hEq : ys.countP (fun a => !decide (a ≤ h i + tBase)) =
            ys.countP (fun a => decide (h i + tBase < a)) := by
          apply List.countP_congr; intro a _; simp [Nat.not_le]
        omega
      obtain ⟨m, hm⟩ := recDepth_odd d
      have hcnt_gt : recDepth d / 2 < ys.countP (fun a => decide (h i + tBase < a)) := by omega
      have hmap_eq : ys.countP (fun a => decide (h i + tBase < a)) =
          anc.countP (fun x => decide ((tBase : ℤ) < signedScore h x (i, false))) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro x _
        simp only [Function.comp_def, signedScore, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega
      omega
  obtain ⟨σ, hmaj⟩ := hu_ex
  set u : SignedCoord d := (i, σ)
  -- Track dists k u from k = 0 to k = recDepth d:
  -- Each boosted step multiplies by 5/2; each other step multiplies by ≥ 5/8.
  set boostSet : Finset (Fin (recDepth d)) :=
    Finset.univ.filter (fun k => (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)
  have hcard_boost : recDepth d / 2 < boostSet.card := by
    have hcount_eq : anc.countP (fun x => decide ((tBase : ℤ) < signedScore h x u)) = boostSet.card := by
      have hanc_eq : anc = (List.finRange (recDepth d)).map (fun k => anc[k.val]'(by omega)) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro idx h1 h2; simp
      conv_lhs => rw [hanc_eq]
      rw [List.countP_map, List.countP_eq_length_filter]
      dsimp only [Function.comp_def]
      have hnd : ((List.finRange (recDepth d)).filter
          (fun k => decide ((tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u))).Nodup :=
        (List.nodup_finRange _).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext k
      simp [boostSet, List.mem_toFinset]
    omega
  -- Prove by induction on n ≤ recDepth d that:
  -- dists ⟨n, _⟩ u ≥ (1 / (2d)) * (5/2)^(#boosted < n) * (5/8)^(n - #boosted < n)
  have hgrow : ∀ (n : ℕ) (hn : n ≤ recDepth d),
      let bCnt := (Finset.univ.filter (fun k : Fin (recDepth d) =>
        k.val < n ∧ (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)).card
      (1 / (2 * d : ℚ)) * (5 / 2 : ℚ) ^ bCnt * (5 / 8 : ℚ) ^ (n - bCnt) ≤
        dists ⟨n, by omega⟩ u := by
    intro n
    induction n with
    | zero =>
      intro hn
      dsimp only
      have hzero : (Finset.univ.filter (fun k : Fin (recDepth d) =>
          k.val < 0 ∧ (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)).card = 0 := by
        simp
      rw [hzero]
      simp only [pow_zero, mul_one, Nat.sub_zero]
      change (1 / (2 * d : ℚ)) ≤ dists 0 u
      rw [hd0]; rfl
    | succ n ih =>
      intro hn
      dsimp only
      set S_prev := Finset.univ.filter (fun k : Fin (recDepth d) =>
        k.val < n ∧ (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)
      set S_cur := Finset.univ.filter (fun k : Fin (recDepth d) =>
        k.val < n + 1 ∧ (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)
      have hih := ih (by omega)
      dsimp only at hih
      set k0 : Fin (recDepth d) := ⟨n, by omega⟩
      have hstep := hd_step k0
      have hS_le : S_prev.card ≤ n := by
        have hsub : S_prev ⊆ Finset.univ.filter (fun k : Fin (recDepth d) => k.val < n) := by
          intro k hk; simp only [S_prev, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk.1
        have hcard_lt : (Finset.univ.filter (fun k : Fin (recDepth d) => k.val < n)).card = n := by
          trans (Finset.range n).card
          · apply Finset.card_bij (fun k _ => k.val)
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact Finset.mem_range.mpr hk
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm
              have hm' := Finset.mem_range.mp hm
              exact ⟨⟨m, by omega⟩, by simp [hm'], rfl⟩
          · exact Finset.card_range n
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_lt)
      change _ ≤ dists k0.succ u
      rw [hstep]
      by_cases hboo : (tBase : ℤ) < signedScore h (anc[n]'(by omega)) u
      · -- Boosted step!
        have hS_eq : S_cur = insert k0 S_prev := by
          ext k; simp only [S_cur, S_prev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hk1, hk2⟩
            by_cases hkn : k.val = n
            · left; exact Fin.ext hkn
            · right; exact ⟨by omega, hk2⟩
          · rintro (rfl | ⟨hk1, hk2⟩)
            · exact ⟨by simp [k0], hboo⟩
            · exact ⟨by omega, hk2⟩
        have hk0_not : k0 ∉ S_prev := by simp [S_prev, k0]
        have hcard_eq : S_cur.card = S_prev.card + 1 := by
          rw [hS_eq, Finset.card_insert_of_notMem hk0_not]
        rw [hcard_eq, show n + 1 - (S_prev.card + 1) = n - S_prev.card by omega]
        have ht_gt : (targets k0 : ℤ) < signedScore h (anc[k0.val]'(by omega)) u := by
          have := ht_mono k0
          change (targets k0 : ℤ) < signedScore h (anc[n]'(by omega)) u
          omega
        rw [boostDist_eq_of_high_score h _ (dists k0.castSucc) (hprob k0.castSucc) (targets k0) u ht_gt (heq1 k0)]
        have hmul := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℚ) ≤ 5 / 2)
        calc (1 / (2 * d : ℚ)) * (5 / 2 : ℚ) ^ (S_prev.card + 1) * (5 / 8 : ℚ) ^ (n - S_prev.card)
            = (5 / 2 : ℚ) * ((1 / (2 * d : ℚ)) * (5 / 2 : ℚ) ^ S_prev.card * (5 / 8 : ℚ) ^ (n - S_prev.card)) := by
              rw [pow_succ]; ring
          _ ≤ (5 / 2 : ℚ) * dists k0.castSucc u := hmul
      · -- Non-boosted step: ≥ 5/8
        have hS_eq : S_cur = S_prev := by
          ext k; simp only [S_cur, S_prev, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hk1, hk2⟩
            refine ⟨?_, hk2⟩
            by_contra hge
            have hkn : k.val = n := by omega
            have : anc[k.val]'(by omega) = anc[n]'(by omega) := by congr 1
            rw [this] at hk2
            exact hboo hk2
          · intro ⟨hk1, hk2⟩; exact ⟨by omega, hk2⟩
        rw [hS_eq, show n + 1 - S_prev.card = (n - S_prev.card) + 1 by omega]
        have hge := boostDist_ge h (anc[k0.val]'(by omega)) (dists k0.castSucc) (hprob k0.castSucc) u
        have hmul := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℚ) ≤ 5 / 8)
        calc (1 / (2 * d : ℚ)) * (5 / 2 : ℚ) ^ S_prev.card * (5 / 8 : ℚ) ^ (n - S_prev.card + 1)
            = (5 / 8 : ℚ) * ((1 / (2 * d : ℚ)) * (5 / 2 : ℚ) ^ S_prev.card * (5 / 8 : ℚ) ^ (n - S_prev.card)) := by
              rw [pow_succ]; ring
          _ ≤ (5 / 8 : ℚ) * dists k0.castSucc u := hmul
          _ ≤ boostDist h _ (dists k0.castSucc) u := hge
  have hfinal := hgrow (recDepth d) (le_refl _)
  dsimp only at hfinal
  have hS_all : (Finset.univ.filter (fun k : Fin (recDepth d) =>
      k.val < recDepth d ∧ (tBase : ℤ) < signedScore h (anc[k.val]'(by omega)) u)) = boostSet := by
    ext k; simp [boostSet, k.isLt]
  rw [hS_all] at hfinal
  -- Since boostSet.card ≥ m + 1 where recDepth d = 2m + 1, (5/2)^b * (5/8)^(D - b) ≥ (5/2) * (25/16)^m
  set m := recDepth d / 2
  have hD_eq : recDepth d = 2 * m + 1 := by
    obtain ⟨k, hk⟩ := recDepth_odd d; omega
  have hb_ge : m + 1 ≤ boostSet.card := by omega
  have hb_le : boostSet.card ≤ 2 * m + 1 := by
    have := Finset.card_le_univ boostSet
    rw [Fintype.card_fin] at this; omega
  have hpow_ge : (5 / 2 : ℚ) * (25 / 16 : ℚ) ^ m ≤
      (5 / 2 : ℚ) ^ boostSet.card * (5 / 8 : ℚ) ^ (recDepth d - boostSet.card) := by
    set e := boostSet.card - (m + 1)
    have h1 : boostSet.card = (m + 1) + e := by omega
    have h2 : recDepth d - boostSet.card = m - e := by omega
    rw [h2, h1]
    have h4 : (5 / 2 : ℚ) ^ ((m + 1) + e) * (5 / 8 : ℚ) ^ (m - e) =
        (5 / 2 : ℚ) * ((5 / 2 : ℚ) * (5 / 8 : ℚ)) ^ (m - e) * ((5 / 2 : ℚ) ^ 2) ^ e := by
      have hm_eq : m + 1 + e = 1 + (m - e) + 2 * e := by omega
      rw [hm_eq, pow_add, pow_add, pow_one, pow_mul, mul_pow]
      ring
    rw [h4]
    have h16 : (5 / 2 : ℚ) * (5 / 8 : ℚ) = 25 / 16 := by norm_num
    rw [h16]
    have hge_pow : (25 / 16 : ℚ) ^ e ≤ ((5 / 2 : ℚ) ^ 2) ^ e :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) e
    have hprod : (25 / 16 : ℚ) ^ m = (25 / 16 : ℚ) ^ (m - e) * (25 / 16 : ℚ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hprod]
    have hnn : (0 : ℚ) ≤ (5 / 2 : ℚ) * (25 / 16 : ℚ) ^ (m - e) := by positivity
    nlinarith
  have hd_pos : (0 : ℚ) < (2 * d : ℚ) := by positivity
  have hgt1 : (1 : ℚ) < (1 / (2 * d : ℚ)) * ((5 / 2 : ℚ) * (25 / 16 : ℚ) ^ m) := by
    have := recDepth_pow_gt d
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hd_pos]
    linarith
  have hle1 : dists ⟨recDepth d, by omega⟩ u ≤ 1 := by
    have hlast := hprob ⟨recDepth d, by omega⟩
    rw [← hlast.2]
    exact Finset.single_le_sum (fun w _ => hlast.1 w) (Finset.mem_univ u)
  have hfinal2 : (1 / (2 * d : ℚ)) * ((5 / 2 : ℚ) * (25 / 16 : ℚ) ^ m) ≤
      dists ⟨recDepth d, by omega⟩ u := by
    have hnn : (0 : ℚ) ≤ 1 / (2 * d : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_left hpow_ge hnn
    linarith
  linarith

/-! ## 5. Pivots, Proof Weights, and Lemma 3.6 (Section 3.4) -/

/-- A signed coordinate $u$ is a **pivot** for `(p, h, x)` if
$\sum_{w : s_w > s_u} p(w) < 1/5$ and $\sum_{w : s_w \ge s_u} p(w) \ge 3/16$. -/
def IsPivot {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) (u : SignedCoord d) : Prop :=
  (∑ w ∈ Finset.univ.filter (fun w => signedScore h x u < signedScore h x w), p w) < 1 / 5 ∧
  (3 / 16 : ℚ) ≤ ∑ w ∈ Finset.univ.filter (fun w => signedScore h x u ≤ signedScore h x w), p w

/-- The finite set of all pivots for `(p, h, x)`. -/
noncomputable def pivotSet {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ) :
    Finset (SignedCoord d) := by
  classical
  exact Finset.univ.filter (fun u => IsPivot h x p u)

/-- In any heavy round ($\sum_{w : s_w > t} p(w) > 1/5$), every pivot $u$ satisfies $s_u > t$,
AND the total $p$-mass of `pivotSet` is at least $1/5 - 3/16 = 1/80$! -/
theorem pivotSet_properties {d : ℕ} (h x : Fin d → ℕ) (p : SignedCoord d → ℚ)
    (hp : IsProbDist p) (t : ℤ)
    (hheavy : (1 / 5 : ℚ) < ∑ w ∈ Finset.univ.filter (fun w => t < signedScore h x w), p w) :
    (∀ u ∈ pivotSet h x p, t < signedScore h x u) ∧
    (1 / 80 : ℚ) ≤ ∑ u ∈ pivotSet h x p, p u := by
  classical
  constructor
  · intro u hu
    rw [pivotSet, Finset.mem_filter] at hu
    by_contra hle
    have hsub : Finset.univ.filter (fun w => t < signedScore h x w) ⊆
        Finset.univ.filter (fun w => signedScore h x u < signedScore h x w) := by
      intro w hw; rw [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ w, by omega⟩
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w)
    linarith [hu.2.1]
  · -- Partition Finset.univ into A = {u : ∑_{w > u} p(w) < 1/5} and its complement.
    -- Let B = {u : ∑_{w ≥ u} p(w) < 3/16}. Then pivotSet = A \ B, and B ⊆ A!
    -- Show ∑_{u ∈ A} p(u) ≥ 1/5 and ∑_{u ∈ B} p(u) < 3/16, so ∑_{u ∈ A \ B} p(u) ≥ 1/5 - 3/16 = 1/80!
    set A := Finset.univ.filter (fun u : SignedCoord d =>
      (∑ w ∈ Finset.univ.filter (fun w => signedScore h x u < signedScore h x w), p w) < 1 / 5)
    set B := Finset.univ.filter (fun u : SignedCoord d =>
      (∑ w ∈ Finset.univ.filter (fun w => signedScore h x u ≤ signedScore h x w), p w) < 3 / 16)
    have hBA : B ⊆ A := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ u, ?_⟩
      have hsub : Finset.univ.filter (fun w => signedScore h x u < signedScore h x w) ⊆
          Finset.univ.filter (fun w => signedScore h x u ≤ signedScore h x w) := by
        intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact le_of_lt hw
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w)
      linarith
    have hpiv_eq : pivotSet h x p = A \ B := by
      ext u; simp [pivotSet, A, B, IsPivot]
    -- Show ∑_{u ∈ A} p(u) ≥ 1/5:
    -- If A = univ, sum is 1 ≥ 1/5. Else pick u0 ∉ A maximizing signedScore h x u0.
    -- Then {w : s_w > s_{u0}} ⊆ A, so ∑_{u ∈ A} p(u) ≥ ∑_{w > u0} p(w) ≥ 1/5!
    have hA_ge : (1 / 5 : ℚ) ≤ ∑ u ∈ A, p u := by
      by_cases hAc : (Finset.univ \ A).Nonempty
      · obtain ⟨u0, hu0_mem, hu0_max⟩ :=
          Finset.exists_max_image (Finset.univ \ A) (signedScore h x) hAc
        have hsub : Finset.univ.filter (fun w => signedScore h x u0 < signedScore h x w) ⊆ A := by
          intro w hw
          by_contra hwA
          have hw_mem : w ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwA⟩
          have hle := hu0_max w hw_mem
          rw [Finset.mem_filter] at hw
          omega
        have hu0_notA : u0 ∉ A := (Finset.mem_sdiff.mp hu0_mem).2
        have hge : (1 / 5 : ℚ) ≤
            ∑ w ∈ Finset.univ.filter (fun w => signedScore h x u0 < signedScore h x w), p w := by
          by_contra hlt
          exact hu0_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ u0, not_le.mp hlt⟩)
        exact le_trans hge (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w))
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hAc
        have hA_univ : A = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ A) hAc
        rw [hA_univ, hp.2]; norm_num
    -- Show ∑_{u ∈ B} p(u) ≤ 3/16:
    -- If B is empty, sum is 0 ≤ 3/16. Else pick u1 ∈ B minimizing signedScore h x u1.
    -- Then B ⊆ {w : s_w ≥ s_{u1}}, so ∑_{u ∈ B} p(u) ≤ ∑_{w ≥ u1} p(w) < 3/16!
    have hB_le : ∑ u ∈ B, p u ≤ 3 / 16 := by
      by_cases hBe : B.Nonempty
      · obtain ⟨u1, hu1_mem, hu1_min⟩ :=
          Finset.exists_min_image B (signedScore h x) hBe
        have hsub : B ⊆ Finset.univ.filter (fun w => signedScore h x u1 ≤ signedScore h x w) := by
          intro w hw
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ w, hu1_min w hw⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => hp.1 w)
        have hu1_lt := (Finset.mem_filter.mp hu1_mem).2
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hBe
        rw [hBe, Finset.sum_empty]; norm_num
    rw [hpiv_eq]
    have hsd := Finset.sum_sdiff (f := p) hBA
    linarith

/-- Probability `q_B(p)` that 4 independent draws from `p` (mapped to `correctBet h`) produce `B.bets`. -/
def bettorTupleProb {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (p : SignedCoord d → ℚ) (B : Bettor N d D) : ℚ :=
  ∏ k : Fin 4,
    if (B.bets k).evenVal = h (B.bets k).coord then
      p ((B.bets k).coord, (B.bets k).sign)
    else
      0

theorem bettorTupleProb_nonneg {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (p : SignedCoord d → ℚ) (hp : ∀ u, 0 ≤ p u) (B : Bettor N d D) :
    0 ≤ bettorTupleProb h hhGrid hheven p B := by
  unfold bettorTupleProb
  apply Finset.prod_nonneg
  intro k _
  split_ifs
  · exact hp _
  · exact le_refl 0

/-- Summing `bettorTupleProb` over all bettors with a fixed threshold rule `R` gives `1`
(whenever `p` is a probability distribution on `SignedCoord d`). -/
theorem sum_bettorTupleProb_fixedRule {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (p : SignedCoord d → ℚ) (hp : IsProbDist p)
    (R : ThresholdRule N d D) :
    ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
      bettorTupleProb h hhGrid hheven p B = 1 := by
  -- Biject the filter with (Fin 4 → Bet N d)
  have hbij : ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = R),
        bettorTupleProb h hhGrid hheven p B =
      ∑ bs : Fin 4 → Bet N d,
        ∏ k : Fin 4, if (bs k).evenVal = h (bs k).coord then p ((bs k).coord, (bs k).sign) else 0 := by
    apply Finset.sum_bij (fun B _ => B.bets)
    · intro _ _; exact Finset.mem_univ _
    · intro B1 hB1 B2 hB2 heq
      rw [Finset.mem_filter] at hB1 hB2
      exact Bettor.ext heq (hB1.2.trans hB2.2.symm)
    · intro bs _
      exact ⟨⟨bs, R⟩, by simp, rfl⟩
    · intro B _; rfl
  rw [hbij]
  have hprod : (∑ bs : Fin 4 → Bet N d,
        ∏ k : Fin 4, if (bs k).evenVal = h (bs k).coord then p ((bs k).coord, (bs k).sign) else 0) =
      ∏ _k : Fin 4, ∑ b : Bet N d, if b.evenVal = h b.coord then p (b.coord, b.sign) else 0 :=
    (Fintype.prod_sum (fun (_ : Fin 4) (b : Bet N d) =>
      if b.evenVal = h b.coord then p (b.coord, b.sign) else 0)).symm
  rw [hprod]
  have hone : (∑ b : Bet N d, if b.evenVal = h b.coord then p (b.coord, b.sign) else 0) = 1 := by
    rw [← Finset.sum_filter, ← hp.2]
    symm
    apply Finset.sum_bij (fun u _ => correctBet h hhGrid hheven u)
    · intro u _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, correctBet_evenVal h hhGrid hheven u⟩
    · intro u1 _ u2 _ heq
      have h1 : (correctBet h hhGrid hheven u1).coord = (correctBet h hhGrid hheven u2).coord :=
        congrArg Bet.coord heq
      have h2 : (correctBet h hhGrid hheven u1).sign = (correctBet h hhGrid hheven u2).sign :=
        congrArg Bet.sign heq
      exact Prod.ext h1 h2
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨(b.coord, b.sign), Finset.mem_univ _, ?_⟩
      ext
      · rfl
      · have h1 : 2 * ((correctBet h hhGrid hheven (b.coord, b.sign)).halfVal.val + 1) = h b.coord :=
          correctBet_evenVal h hhGrid hheven (b.coord, b.sign)
        have h2 : 2 * (b.halfVal.val + 1) = h b.coord := hb.2
        omega
      · rfl
    · intro u _; rfl
  rw [hone]; simp

/-- Proof weight $\pi_B(j, R, p)$ for a call at depth `j` with active rule `R` and distribution `p`. -/
def proofWeight {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (j : ℕ) (R : ThresholdRule N d D) (p : SignedCoord d → ℚ) (B : Bettor N d D) : ℚ :=
  if B.rule = R then
    bettorTupleProb h hhGrid hheven p B
  else
    match B.rule with
    | ThresholdRule.default => 0
    | ThresholdRule.dynamic dep bt =>
      if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
        bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
      else
        0

theorem proofWeight_nonneg {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (j : ℕ) (R : ThresholdRule N d D) (p : SignedCoord d → ℚ)
    (hp : ∀ u, 0 ≤ p u) (B : Bettor N d D) :
    0 ≤ proofWeight h hhGrid hheven j R p B := by
  unfold proofWeight
  split_ifs
  · exact bettorTupleProb_nonneg h hhGrid hheven p hp B
  · cases B.rule with
    | default => exact le_refl 0
    | dynamic dep bt =>
      dsimp only
      split_ifs
      · exact mul_nonneg (mul_nonneg (bettorTupleProb_nonneg h hhGrid hheven p hp B) (hp _))
          (by positivity)
      · exact le_refl 0

/-- Total proof weight $\sum_{B \in \mathcal{B}} \pi_B(j, R, p) \le 3$. -/
theorem sum_proofWeight_le_three {N d D : ℕ} (h : Fin d → ℕ) (hhGrid : InGrid N d h)
    (hheven : ∀ i, Even (h i)) (j : ℕ) (R : ThresholdRule N d D) (p : SignedCoord d → ℚ)
    (hp : IsProbDist p) :
    ∑ B : Bettor N d D, proofWeight h hhGrid hheven j R p B ≤ 3 := by
  classical
  -- Split into B.rule = R (sum ≤ 1) and dynamic rules with dep ≥ j (sum ≤ ∑_{k=0}^{D-1} (1/2)^k ≤ 2)
  have hle : ∀ B : Bettor N d D,
      proofWeight h hhGrid hheven j R p B ≤
        (if B.rule = R then bettorTupleProb h hhGrid hheven p B else 0) +
        (match B.rule with
         | ThresholdRule.default => 0
         | ThresholdRule.dynamic dep bt =>
           if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
             bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
           else 0) := by
    intro B
    unfold proofWeight
    split_ifs with hR
    · have hnn : 0 ≤ (match B.rule with
         | ThresholdRule.default => (0 : ℚ)
         | ThresholdRule.dynamic dep bt =>
           if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
             bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
           else 0) := by
        cases B.rule with
        | default => exact le_refl 0
        | dynamic dep bt =>
          dsimp only
          split_ifs
          · exact mul_nonneg (mul_nonneg (bettorTupleProb_nonneg h hhGrid hheven p hp.1 B) (hp.1 _)) (by positivity)
          · exact le_refl 0
      linarith
    · linarith
  have hsum_le : ∑ B : Bettor N d D, proofWeight h hhGrid hheven j R p B ≤
      ∑ B : Bettor N d D,
        ((if B.rule = R then bettorTupleProb h hhGrid hheven p B else 0) +
          (match B.rule with
           | ThresholdRule.default => (0 : ℚ)
           | ThresholdRule.dynamic dep bt =>
             if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
               bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
             else 0)) :=
    Finset.sum_le_sum (fun B _ => hle B)
  rw [Finset.sum_add_distrib] at hsum_le
  have hpart1 : (∑ B : Bettor N d D, if B.rule = R then bettorTupleProb h hhGrid hheven p B else 0) = 1 := by
    rw [← Finset.sum_filter]
    exact sum_bettorTupleProb_fixedRule h hhGrid hheven p hp R
  -- Group part 2 by (dep : Fin D) and (u : SignedCoord d)
  have hpart2 : (∑ B : Bettor N d D,
      match B.rule with
      | ThresholdRule.default => (0 : ℚ)
      | ThresholdRule.dynamic dep bt =>
        if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
          bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
        else 0) ≤ 2 := by
    -- Sum over dep : Fin D with j ≤ dep.val and u : SignedCoord d
    have hEq : (∑ B : Bettor N d D,
        match B.rule with
        | ThresholdRule.default => (0 : ℚ)
        | ThresholdRule.dynamic dep bt =>
          if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
            bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
          else 0) =
        ∑ dep ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
          ((1 / 2 : ℚ) ^ (dep.val - j)) *
          ∑ u : SignedCoord d, p u *
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
              (fun B => B.rule = ThresholdRule.dynamic dep (correctBet h hhGrid hheven u)),
              bettorTupleProb h hhGrid hheven p B := by
      have hstep1 : ∀ B : Bettor N d D,
          (match B.rule with
          | ThresholdRule.default => (0 : ℚ)
          | ThresholdRule.dynamic dep bt =>
            if j ≤ dep.val ∧ bt.evenVal = h bt.coord then
              bettorTupleProb h hhGrid hheven p B * p (bt.coord, bt.sign) * ((1 / 2 : ℚ) ^ (dep.val - j))
            else 0) =
          ∑ dep : Fin D, ∑ u : SignedCoord d,
            if j ≤ dep.val ∧ B.rule = ThresholdRule.dynamic dep (correctBet h hhGrid hheven u) then
              bettorTupleProb h hhGrid hheven p B * p u * ((1 / 2 : ℚ) ^ (dep.val - j))
            else 0 := by
        intro B
        cases hB : B.rule with
        | default => simp
        | dynamic dep bt =>
          dsimp only
          by_cases hcond : j ≤ dep.val ∧ bt.evenVal = h bt.coord
          · rw [if_pos hcond]
            have hbt_eq : bt = correctBet h hhGrid hheven (bt.coord, bt.sign) := by
              ext
              · rfl
              · have h1 : 2 * ((correctBet h hhGrid hheven (bt.coord, bt.sign)).halfVal.val + 1) = h bt.coord :=
                  correctBet_evenVal h hhGrid hheven (bt.coord, bt.sign)
                have h2 : 2 * (bt.halfVal.val + 1) = h bt.coord := hcond.2
                omega
              · rfl
            rw [Finset.sum_eq_single dep]
            · rw [Finset.sum_eq_single (bt.coord, bt.sign)]
              · rw [if_pos ⟨hcond.1, congrArg (ThresholdRule.dynamic dep) hbt_eq⟩]
              · intro u _ hne
                rw [if_neg]
                intro ⟨_, heq⟩
                injection heq with _ hbe
                have h1 : bt.coord = (correctBet h hhGrid hheven u).coord := congrArg Bet.coord hbe
                have h2 : bt.sign = (correctBet h hhGrid hheven u).sign := congrArg Bet.sign hbe
                exact hne (Prod.ext h1.symm h2.symm)
              · intro habs; exact absurd (Finset.mem_univ _) habs
            · intro dep' _ hne
              apply Finset.sum_eq_zero; intro u _
              rw [if_neg]; intro ⟨_, heq⟩; injection heq with hde _; exact hne hde.symm
            · intro habs; exact absurd (Finset.mem_univ _) habs
          · rw [if_neg hcond]
            symm
            apply Finset.sum_eq_zero; intro dep' _
            apply Finset.sum_eq_zero; intro u _
            rw [if_neg]
            intro ⟨hjd, heq⟩
            injection heq with hde hbe
            subst hde; subst hbe
            exact hcond ⟨hjd, correctBet_evenVal h hhGrid hheven u⟩
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Bettor N d D)))]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro dep _
      by_cases hjd : j ≤ dep.val
      · rw [if_pos hjd, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro B _
        by_cases hR : B.rule = ThresholdRule.dynamic dep (correctBet h hhGrid hheven u)
        · simp [hjd, hR]; ring
        · simp [hjd, hR]
      · rw [if_neg hjd]
        apply Finset.sum_eq_zero; intro u _
        apply Finset.sum_eq_zero; intro B _
        simp [hjd]
    rw [hEq]
    have hsimp : ∀ dep : Fin D,
        (∑ u : SignedCoord d, p u *
          ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
            (fun B => B.rule = ThresholdRule.dynamic dep (correctBet h hhGrid hheven u)),
            bettorTupleProb h hhGrid hheven p B) = 1 := by
      intro dep
      simp_rw [sum_bettorTupleProb_fixedRule h hhGrid hheven p hp, mul_one, hp.2]
    simp_rw [hsimp, mul_one]
    -- ∑_{dep : Fin D, j ≤ dep} (1/2)^(dep - j) ≤ ∑_{k < D} (1/2)^k ≤ 2
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k ≤ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hexact : ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k = 2 - 2 * (1 / 2 : ℚ) ^ n := by
          clear ih
          induction n with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]; ring
        rw [hexact]; have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ n := by positivity
        linarith
    have hsub_sum : (∑ dep ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
        (1 / 2 : ℚ) ^ (dep.val - j)) ≤ ∑ k ∈ Finset.range D, (1 / 2 : ℚ) ^ k := by
      have hinj : ∀ a ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
          ∀ b ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
          a.val - j = b.val - j → a = b := by
        intro a ha b hb heq
        rw [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
      have hmaps : ∀ a ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
          a.val - j ∈ Finset.range D := by
        intro a _; exact Finset.mem_range.mpr (by omega)
      have himg : (∑ dep ∈ (Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val),
          (1 / 2 : ℚ) ^ (dep.val - j)) =
          ∑ k ∈ ((Finset.univ : Finset (Fin D)).filter (fun dep => j ≤ dep.val)).image (fun dep => dep.val - j),
            (1 / 2 : ℚ) ^ k :=
        (Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)).symm
      rw [himg]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        exact hmaps a ha
      · intro k _ _; positivity
    exact le_trans hsub_sum (hgeom D)
  linarith

/-! ## 6. Elementary Real-Log Inequalities for Lemma 3.6 -/

theorem log_one_add_payoff_ge (g : ℤ) (hg1 : -1 ≤ g) (hg2 : g ≤ 1) :
    (g : ℝ) / 16 - 1 / 240 ≤ Real.log (1 + (g : ℝ) / 16) := by
  have hcase : g = -1 ∨ g = 0 ∨ g = 1 := by omega
  rcases hcase with rfl | rfl | rfl
  · have hpos : (0 : ℝ) < 1 + ((-1 : ℤ) : ℝ) / 16 := by norm_num
    have h := Real.one_sub_inv_le_log_of_pos hpos
    norm_num at h ⊢; linarith
  · norm_num
  · have hpos : (0 : ℝ) < 1 + ((1 : ℤ) : ℝ) / 16 := by norm_num
    have h := Real.one_sub_inv_le_log_of_pos hpos
    norm_num at h ⊢; linarith

theorem log_one_sub_cFrac_ge :
    (-1 / 16383 : ℝ) ≤ Real.log (1 - (cFrac : ℝ)) := by
  unfold cFrac
  have hpos : (0 : ℝ) < 1 - (1 / 16384 : ℝ) := by norm_num
  have h := Real.one_sub_inv_le_log_of_pos hpos
  norm_num at h ⊢
  linarith

theorem log_cFrac_div_two_ge :
    (-15 : ℝ) ≤ Real.log ((cFrac : ℝ) / 2) := by
  unfold cFrac
  push_cast
  have heq : (1 / 16384 : ℝ) / 2 = ((2 : ℝ) ^ 15)⁻¹ := by norm_num
  rw [heq, Real.log_inv, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  push_cast
  linarith

end Fearnley
end EntropyGames
