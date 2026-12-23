import EntropyGames.Fearnley.ImplicitBettors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exact Rational Ellipsoid Method & Fearnley Lemma 3.8 (`EllipsoidPhi`)

This module formalizes Section 3.5 (Part 2) of Fearnley's paper (`arXiv:2612.02217v1`):
1. **Exact Grid Rounding (`bestRoundedGrid`)**: Given any continuous point $u \in [1, N]^d \cap \mathbb{Q}^d$
   and a `CompressedState` representing `(w, τ)`, evaluates `PhiQ` on the $d + 1$ parity-aligned
   rounding candidates (`roundGridAt u t`) and returns a grid point $x^* \in G_{N, d}$ with
   $\Phi(x^*) \le \Phi(u)$.
2. **Exact Integer Granularity (`exact_grid_minimizer_of_eps`)**: If $Q_{\text{denom}} \cdot w(B) \in \mathbb{N}$
   for all $B$ and $\Phi(u) < \Phi^* + 1 / Q_{\text{denom}}$, then `bestRoundedGrid st u` is an exact
   grid minimizer of $\Phi$, hence **balanced** by Lemma 3.1 (`grid_minimizer_of_PhiQ_isBalanced`).
3. **Pure-`ℚ` Linear Algebra**: Symmetric positive-definite matrices (`SymPosDef`), Sherman–Morrison
   rank-1 inverse, Matrix Determinant Lemma (`det_one_sub_smul_vecMulVec`), and Hadamard's
   inequality (`spd_det_le_prod_diag`) via Schur-complement induction — zero MeasureTheory needed!
4. **Exact Rational Ellipsoid Method (`ellipsoidMinimize`) & 1D Bisection (`bisect1D`)**:
   Using exact integer `Nat.sqrt` (`invSqrtApprox`) and inflation $\gamma = 1 + \frac{9}{8(d^2-1)}$,
   proves exact containment, exact volume shrinkage $\det(A_{k+1}) \le e^{-1/(4(d+1))} \det(A_k)$
   for every $d \ge 2$, and **Fearnley Lemma 3.8 (`ellipsoidBalOracle_spec`)**: computes an
   exact balanced grid point $x \in G_{N, d}$ in polynomial calls to `evalPhiAndSubgrad`
   and **0 queries to $f$**.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators
open Matrix

/-! ## 1. Exact Parity-Aligned Rounding & Integer-Granularity Minimality -/

/-- Candidate rounding thresholds for `u : Fin d → ℚ`: `0` plus `coordBreakpoint (u i)` for each `i`. -/
def roundingCandidates {d : ℕ} (u : Fin d → ℚ) : List (Fin d → ℕ) :=
  roundGridAt u 0 :: (List.finRange d).map (fun i =>
    let p := coordBreakpoint (u i)
    roundGridAt u (if p < 1 then p else 0))

/-- Pick the best grid point among `roundingCandidates u` minimizing `evalPhiAndSubgrad st (gridToQ x)`. -/
def bestRoundedGrid {N d D : ℕ} (st : CompressedState N d D) (u : Fin d → ℚ) : Fin d → ℕ :=
  let cands := roundingCandidates u
  let init := roundGridAt u 0
  cands.foldl (fun best x =>
    if (evalPhiAndSubgrad st (gridToQ x)).1 < (evalPhiAndSubgrad st (gridToQ best)).1 then x else best) init

theorem bestRoundedGrid_inGrid {N d D : ℕ} (hN : 1 ≤ N) (st : CompressedState N d D)
    (u : Fin d → ℚ) (hu : ∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) :
    InGrid N d (bestRoundedGrid st u) := by
  have hcand_grid : ∀ x ∈ roundingCandidates u, InGrid N d x := by
    intro x hx
    unfold roundingCandidates at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact roundGridAt_mem_inGrid hu (le_refl 0) (by norm_num)
    · rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
      have ⟨hp0, _⟩ := coordBreakpoint_mem (u i) (by linarith [(hu i).1])
      dsimp only
      split_ifs with hlt
      · exact roundGridAt_mem_inGrid hu hp0 hlt
      · exact roundGridAt_mem_inGrid hu (le_refl 0) (by norm_num)
  have hfold : ∀ (l : List (Fin d → ℕ)) (acc : Fin d → ℕ),
      (∀ x ∈ l, InGrid N d x) → InGrid N d acc →
      InGrid N d (l.foldl (fun best x =>
        if (evalPhiAndSubgrad st (gridToQ x)).1 < (evalPhiAndSubgrad st (gridToQ best)).1 then x else best) acc) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      apply ih _ (fun y hy => hl y (List.mem_cons_of_mem x hy))
      split_ifs
      · exact hl x (List.mem_cons_self ..)
      · exact hacc
  exact hfold (roundingCandidates u) (roundGridAt u 0) hcand_grid
    (roundGridAt_mem_inGrid hu (le_refl 0) (by norm_num))

/-- Any grid point `x` in `roundingCandidates u` has `PhiQ` at least `PhiQ (bestRoundedGrid st u)`. -/
theorem PhiQ_bestRoundedGrid_le_cand {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (u : Fin d → ℚ) :
    ∀ x ∈ roundingCandidates u,
      PhiQ w τ (gridToQ (bestRoundedGrid st u)) ≤ PhiQ w τ (gridToQ x) := by
  have hval : ∀ y : Fin d → ℕ, (evalPhiAndSubgrad st (gridToQ y)).1 = PhiQ w τ (gridToQ y) :=
    fun y => (evalPhiAndSubgrad_spec st w τ hrep (gridToQ y)).1
  have hfold : ∀ (l : List (Fin d → ℕ)) (acc : Fin d → ℕ),
      let res := l.foldl (fun best y =>
        if (evalPhiAndSubgrad st (gridToQ y)).1 < (evalPhiAndSubgrad st (gridToQ best)).1 then y else best) acc
      PhiQ w τ (gridToQ res) ≤ PhiQ w τ (gridToQ acc) ∧
      ∀ x ∈ l, PhiQ w τ (gridToQ res) ≤ PhiQ w τ (gridToQ x) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons y ys ih =>
      intro acc
      simp only [List.foldl_cons]
      set acc1 := if (evalPhiAndSubgrad st (gridToQ y)).1 < (evalPhiAndSubgrad st (gridToQ acc)).1 then y else acc
      have h1 : PhiQ w τ (gridToQ acc1) ≤ PhiQ w τ (gridToQ acc) ∧
                PhiQ w τ (gridToQ acc1) ≤ PhiQ w τ (gridToQ y) := by
        dsimp only [acc1]; split_ifs with hlt
        · rw [hval y, hval acc] at hlt; exact ⟨le_of_lt hlt, le_refl _⟩
        · rw [hval y, hval acc] at hlt; exact ⟨le_refl _, not_lt.mp hlt⟩
      have hih := ih acc1
      refine ⟨le_trans hih.1 h1.1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact le_trans hih.1 h1.2
      · exact hih.2 x hxs
  exact (hfold (roundingCandidates u) (roundGridAt u 0)).2

/-- Helper: `roundGridAt u t` depends only on which interval between sorted breakpoints `t` falls in,
so its minimum over `t ∈ [0, 1)` is achieved among `roundingCandidates u`! -/
theorem bestRoundedGrid_le_PhiQ {N d D : ℕ} (hN : 1 ≤ N) (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (hw : ∀ B, 0 ≤ w B) (u : Fin d → ℚ) (hu : ∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) :
    PhiQ w τ (gridToQ (bestRoundedGrid st u)) ≤ PhiQ w τ u := by
  -- Every threshold t ∈ [0, 1) produces the same roundGridAt u t as the largest candidate ≤ t!
  -- Let S_t = {0} ∪ {p_i | p_i ≤ t, p_i < 1}. Its maximum t0 is a candidate threshold, and for every i,
  -- (t < p_i ↔ t0 < p_i) and (p_i ≤ t ↔ p_i ≤ t0), so roundGridAt u t = roundGridAt u t0!
  have ⟨t, ht0, ht1, htPhi⟩ : ∃ t : ℚ, 0 ≤ t ∧ t < 1 ∧ PhiQ w τ (gridToQ (roundGridAt u t)) ≤ PhiQ w τ u := by
    have hu0 : ∀ i, 0 ≤ u i := fun i => by linarith [(hu i).1]
    set L := sortedBreakpoints u
    have hpair : L.Pairwise (· ≤ ·) := by
      have hp := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
        (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun a b => by rcases le_total a b with h | h <;> simp [h])
        ([0, 1] ++ (List.finRange d).map (fun i => coordBreakpoint (u i)))
      exact hp.imp (fun h => of_decide_eq_true h)
    have hmem_all : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1 := by
      intro x hx
      unfold L sortedBreakpoints at hx
      rw [List.mem_mergeSort] at hx
      rcases List.mem_append.mp hx with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> constructor <;> norm_num
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact coordBreakpoint_mem (u i) (hu0 i)
    have hmem0 : (0 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
    have hmem1 : (1 : ℚ) ∈ L := by unfold L sortedBreakpoints; rw [List.mem_mergeSort]; simp
    cases hL : L with
    | nil => exact absurd hL (List.ne_nil_of_mem hmem0)
    | cons a rest =>
      rw [hL] at hpair hmem_all hmem0 hmem1
      have ha0 : a = 0 := by
        have h1 := (hmem_all a (List.mem_cons_self ..)).1
        have h2 : a ≤ 0 := by
          rcases List.mem_cons.mp hmem0 with h | h
          · exact le_of_eq h.symm
          · exact (List.pairwise_cons.mp hpair).1 0 h
        linarith
      have hlast1 : (a :: rest).getLast (List.cons_ne_nil a rest) = 1 := by
        have hmem_last := List.getLast_mem (List.cons_ne_nil a rest)
        have h1 := (hmem_all _ hmem_last).2
        have h2 : 1 ≤ (a :: rest).getLast (List.cons_ne_nil a rest) := by
          have hle_last : ∀ (x : ℚ) (M : List ℚ), (x :: M).Pairwise (· ≤ ·) →
              ∀ y ∈ (x :: M), y ≤ (x :: M).getLast (List.cons_ne_nil x M) := by
            intro x M
            induction M generalizing x with
            | nil => intro _ y hy; simp only [List.mem_singleton] at hy; simp [hy]
            | cons z N ih =>
              intro hp y hy
              rw [List.getLast_cons (List.cons_ne_nil z N)]
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact le_trans ((List.pairwise_cons.mp hp).1 z (List.mem_cons_self ..))
                  (ih z (List.pairwise_cons.mp hp).2 z (List.mem_cons_self ..))
              · exact ih z (List.pairwise_cons.mp hp).2 y hy'
          exact hle_last a rest hpair 1 hmem1
        linarith
      have hlt : a < (a :: rest).getLast (List.cons_ne_nil a rest) := by rw [hlast1, ha0]; norm_num
      obtain ⟨t, ht0, ht1, htle⟩ := exists_midpoint_le_stepIntegral
        (fun t => PhiQ w τ (gridToQ (roundGridAt u t))) a rest hpair hlt
      rw [hlast1] at ht1 htle
      rw [ha0] at ht0 htle
      have hint := stepIntegral_PhiQ_roundGridAt w τ u hu
      rw [show sortedBreakpoints u = a :: rest from hL, ha0] at hint
      exact ⟨t, ht0, ht1, by linarith⟩
  let Tset : Finset ℚ := insert 0 ((Finset.univ : Finset (Fin d)).image (fun i =>
    let p := coordBreakpoint (u i); if p < 1 then p else 0))
  let Tle : Finset ℚ := Tset.filter (fun s => s ≤ t)
  have hTle_ne : Tle.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., ht0⟩⟩
  set t0 := Tle.max' hTle_ne
  have ht0_mem : t0 ∈ Tset := (Finset.mem_filter.mp (Finset.max'_mem Tle hTle_ne)).1
  have ht0_le : t0 ≤ t := (Finset.mem_filter.mp (Finset.max'_mem Tle hTle_ne)).2
  have hgrid_eq : roundGridAt u t = roundGridAt u t0 := by
    funext i
    unfold roundGridAt roundCoordAt
    set m : ℕ := ⌊u i⌋₊
    set f : ℚ := u i - (m : ℚ)
    have hf0 : 0 ≤ f := by
      have := Nat.floor_le (show 0 ≤ u i by linarith [(hu i).1]); linarith
    have hf1 : f < 1 := by
      have := Nat.lt_floor_add_one (u i); linarith
    have hp_mem_T : (if coordBreakpoint (u i) < 1 then coordBreakpoint (u i) else 0) ∈ Tset :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    by_cases hm : Even m
    · rw [if_pos hm, if_pos hm]
      have hpi : coordBreakpoint (u i) = f := by unfold coordBreakpoint; rw [if_pos hm]
      have hfi_in : f ∈ Tset := by
        have := hp_mem_T; rw [hpi, if_pos hf1] at this; exact this
      have hiff : t < f ↔ t0 < f := by
        constructor
        · intro hlt; linarith
        · intro hlt; by_contra hle; push_neg at hle
          have hle_t0 : f ≤ t0 := Finset.le_max' Tle f (Finset.mem_filter.mpr ⟨hfi_in, hle⟩)
          linarith
      by_cases h : t < f
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h0 => h (hiff.mpr h0))]
    · rw [if_neg hm, if_neg hm]
      have hpi : coordBreakpoint (u i) = 1 - f := by unfold coordBreakpoint; rw [if_neg hm]
      by_cases hfzero : f = 0
      · have h1 : t < 1 - f := by linarith
        have h2 : t0 < 1 - f := by linarith
        change (if t < 1 - f then m else m + 1) = (if t0 < 1 - f then m else m + 1)
        rw [if_pos h1, if_pos h2]
      · have hfpos : 0 < f := lt_of_le_of_ne hf0 (Ne.symm hfzero)
        have h1mf_lt : 1 - f < 1 := by linarith
        have h1mf_in : 1 - f ∈ Tset := by
          have := hp_mem_T; rw [hpi, if_pos h1mf_lt] at this; exact this
        have hiff : t < 1 - f ↔ t0 < 1 - f := by
          constructor
          · intro hlt; linarith
          · intro hlt; by_contra hle; push Not at hle
            have hle_t0 : 1 - f ≤ t0 := Finset.le_max' Tle (1 - f) (Finset.mem_filter.mpr ⟨h1mf_in, hle⟩)
            linarith
        change (if t < 1 - f then m else m + 1) = (if t0 < 1 - f then m else m + 1)
        by_cases h : t < 1 - f
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h0 => h (hiff.mpr h0))]
  have hcand : roundGridAt u t0 ∈ roundingCandidates u := by
    unfold roundingCandidates
    rcases Finset.mem_insert.mp ht0_mem with h0 | himg
    · rw [h0]; exact List.mem_cons_self ..
    · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
      rw [← hi]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  calc PhiQ w τ (gridToQ (bestRoundedGrid st u))
      ≤ PhiQ w τ (gridToQ (roundGridAt u t0)) := PhiQ_bestRoundedGrid_le_cand st w τ hrep u _ hcand
    _ = PhiQ w τ (gridToQ (roundGridAt u t)) := by rw [hgrid_eq]
    _ ≤ PhiQ w τ u := htPhi

/-- **Exact Integer Granularity Theorem**:
If `Q_denom > 0` clears all denominators of `w` (`∀ B, ∃ k : ℕ, w B = (k : ℚ) / Q_denom`)
and `x ∈ G_{N, d}` has `PhiQ w τ (gridToQ x) < PhiQ w τ (gridToQ y) + 1 / Q_denom` for every
`y ∈ G_{N, d}`, then `x` is an EXACT grid minimizer of `PhiQ`, hence **balanced** by Lemma 3.1! -/
theorem exact_grid_minimizer_of_eps {N d D : ℕ} (hN : 1 ≤ N)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hw : ∀ B, 0 ≤ w B) (hτ : ∀ B, 1 ≤ τ B) (Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hdenom : ∀ B : Bettor N d D, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ))
    (x : Fin d → ℕ) (hx : InGrid N d x)
    (heps : ∀ y : Fin d → ℕ, InGrid N d y →
      PhiQ w τ (gridToQ x) < PhiQ w τ (gridToQ y) + 1 / (Q_denom : ℚ)) :
    IsBalanced w τ x := by
  have hint : ∀ z : Fin d → ℕ, ∃ m : ℤ, (Q_denom : ℚ) * PhiQ w τ (gridToQ z) = (m : ℚ) := by
    intro z
    have hterm : ∀ B : Bettor N d D, ∃ mB : ℤ,
        (Q_denom : ℚ) * (w B * bettorPotentialQ B (τ B) (gridToQ z)) = (mB : ℚ) := by
      intro B
      obtain ⟨k, hk⟩ := hdenom B
      have hpot : bettorPotentialQ B (τ B) (gridToQ z) = ((max 0 (bettorMaxScore B z - τ B) : ℤ) : ℚ) := by
        unfold bettorPotentialQ
        rw [bettorMaxScoreQ_gridToQ]
        push_cast; rfl
      refine ⟨(k : ℤ) * max 0 (bettorMaxScore B z - τ B), ?_⟩
      rw [hk, hpot]
      have hQne : (Q_denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQpos)
      push_cast; field_simp
    choose mB hmB using hterm
    refine ⟨∑ B : Bettor N d D, mB B, ?_⟩
    unfold PhiQ
    rw [Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl (fun B _ => hmB B)
  apply grid_minimizer_of_PhiQ_isBalanced w hw τ hτ x hx
  intro y hy
  obtain ⟨mx, hmx⟩ := hint x
  obtain ⟨my, hmy⟩ := hint y
  have hQposQ : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQpos
  have hlt : (Q_denom : ℚ) * PhiQ w τ (gridToQ x) < (Q_denom : ℚ) * (PhiQ w τ (gridToQ y) + 1 / (Q_denom : ℚ)) :=
    mul_lt_mul_of_pos_left (heps y hy) hQposQ
  have hQne : (Q_denom : ℚ) ≠ 0 := ne_of_gt hQposQ
  have hmul_rhs : (Q_denom : ℚ) * (PhiQ w τ (gridToQ y) + 1 / (Q_denom : ℚ)) =
      (Q_denom : ℚ) * PhiQ w τ (gridToQ y) + 1 := by field_simp
  rw [hmul_rhs, hmx, hmy] at hlt
  have hltZ : mx < my + 1 := by exact_mod_cast hlt
  have hleZ : mx ≤ my := by omega
  have hleQ : (mx : ℚ) ≤ (my : ℚ) := by exact_mod_cast hleZ
  rw [← hmx, ← hmy] at hleQ
  exact le_of_mul_le_mul_left hleQ hQposQ

/-! ## 2. Lipschitz Bound for `PhiQ` & Exact Rational `invSqrtApprox` -/

/-- For any single bettor `B`, `|bettorPotentialQ B τ x - bettorPotentialQ B τ y| ≤ max_i |x_i - y_i|`. -/
theorem bettorPotentialQ_lipschitz {N d D : ℕ} (B : Bettor N d D) (τ : ℤ)
    (x y : Fin d → ℚ) (δ : ℚ) (hδ : 0 ≤ δ) (hxy : ∀ i : Fin d, |x i - y i| ≤ δ) :
    bettorPotentialQ B τ x ≤ bettorPotentialQ B τ y + δ := by
  have hscore : ∀ m : Fin 4, betScoreQ (B.bets m) x ≤ betScoreQ (B.bets m) y + δ := by
    intro m
    rw [betScoreQ_eq_signedHalf, betScoreQ_eq_signedHalf]
    have hi := hxy (B.bets m).coord
    unfold signVal
    cases (B.bets m).sign <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
      rw [abs_le] at hi <;> linarith
  have hmax : bettorMaxScoreQ B x ≤ bettorMaxScoreQ B y + δ := by
    rw [bettorMaxScoreQ_le_iff]
    intro m
    exact le_trans (hscore m) (add_le_add_left (betScoreQ_le_bettorMaxScoreQ B y m) δ)
  unfold bettorPotentialQ
  apply max_le
  · linarith [le_max_left (0 : ℚ) (bettorMaxScoreQ B y - (τ : ℚ))]
  · linarith [le_max_right (0 : ℚ) (bettorMaxScoreQ B y - (τ : ℚ))]

theorem PhiQ_lipschitz {N d D : ℕ} (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hw : ∀ B, 0 ≤ w B) (W : ℚ) (hW : ∑ B : Bettor N d D, w B ≤ W)
    (x y : Fin d → ℚ) (δ : ℚ) (hδ : 0 ≤ δ) (hxy : ∀ i : Fin d, |x i - y i| ≤ δ) :
    PhiQ w τ x ≤ PhiQ w τ y + W * δ := by
  unfold PhiQ
  calc ∑ B : Bettor N d D, w B * bettorPotentialQ B (τ B) x
      ≤ ∑ B : Bettor N d D, w B * (bettorPotentialQ B (τ B) y + δ) :=
        Finset.sum_le_sum (fun B _ => mul_le_mul_of_nonneg_left (bettorPotentialQ_lipschitz B (τ B) x y δ hδ hxy) (hw B))
    _ = (∑ B : Bettor N d D, w B * bettorPotentialQ B (τ B) y) + (∑ B : Bettor N d D, w B) * δ := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (∑ B : Bettor N d D, w B * bettorPotentialQ B (τ B) y) + W * δ := by
        have hmul : (∑ B : Bettor N d D, w B) * δ ≤ W * δ := mul_le_mul_of_nonneg_right hW hδ
        linarith

/-- Exact rational inverse-square-root approximation using `Nat.sqrt`:
for `q = num / den > 0` and dimension `d`, returns `s ∈ ℚ_{> 0}` satisfying
`(1 - 1 / (16 * (d + 1)))^2 ≤ s^2 * q ≤ 1`! -/
def invSqrtApprox (q : ℚ) (d : ℕ) : ℚ :=
  let p : ℕ := q.num.natAbs
  let r : ℕ := q.den
  let K : ℕ := 32 * (d + 1)
  let m : ℕ := Nat.sqrt (K * K * p * r) + 1
  ((K * r : ℕ) : ℚ) / (m : ℚ)

theorem invSqrtApprox_spec (q : ℚ) (hq : 0 < q) (d : ℕ) :
    0 < invSqrtApprox q d ∧
    (1 - 1 / (16 * ((d : ℚ) + 1))) ^ 2 ≤ (invSqrtApprox q d) ^ 2 * q ∧
    (invSqrtApprox q d) ^ 2 * q ≤ 1 := by
  unfold invSqrtApprox
  set p : ℕ := q.num.natAbs
  set r : ℕ := q.den
  set K : ℕ := 32 * (d + 1)
  set S : ℕ := Nat.sqrt (K * K * p * r)
  set m : ℕ := S + 1
  have hr_pos : 0 < r := q.den_pos
  have hp_pos : 0 < p := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    omega
  have hK_pos : 0 < K := by omega
  have hq_eq : q = (p : ℚ) / (r : ℚ) := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hp_cast : (p : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
    rw [← Rat.num_div_den q]
    congr 1
    exact_mod_cast hp_cast.symm
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hS_le : S * S ≤ K * K * p * r := Nat.sqrt_le (K * K * p * r)
  have hS_lt : K * K * p * r < m * m := Nat.lt_succ_sqrt (K * K * p * r)
  have hS_ge_K : K ≤ S := by
    have : K * K ≤ K * K * p * r := by
      calc K * K = K * K * 1 * 1 := by ring
        _ ≤ K * K * p * r := Nat.mul_le_mul (Nat.mul_le_mul_left _ hp_pos) hr_pos
    exact Nat.le_sqrt.mpr this
  have hsq_eq : (((K * r : ℕ) : ℚ) / (m : ℚ)) ^ 2 * q =
      ((K * K * p * r : ℕ) : ℚ) / ((m * m : ℕ) : ℚ) := by
    rw [hq_eq]
    have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hr_pos)
    have hmQ : (m : ℚ) ≠ 0 := ne_of_gt hm_pos
    push_cast
    field_simp
  refine ⟨div_pos (Nat.cast_pos.mpr (Nat.mul_pos hK_pos hr_pos)) hm_pos, ?_, ?_⟩
  · -- Lower bound: (1 - 1/(16*(d+1)))^2 ≤ (K^2 p r) / m^2
    rw [hsq_eq, le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))]
    have h1 : (1 - 1 / (16 * ((d : ℚ) + 1))) ^ 2 ≤ (1 - 1 / ((K : ℚ) + 1)) ^ 2 := by
      have hK_cast : (K : ℚ) = 32 * ((d : ℚ) + 1) := by push_cast [K]; ring
      have hd1 : (1 : ℚ) ≤ (d : ℚ) + 1 := by linarith [Nat.cast_nonneg (α := ℚ) d]
      have hcmp : 1 / ((K : ℚ) + 1) ≤ 1 / (16 * ((d : ℚ) + 1)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have hnn : 0 ≤ 1 - 1 / (16 * ((d : ℚ) + 1)) := by
        have : 1 / (16 * ((d : ℚ) + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      nlinarith
    have h2 : (1 - 1 / ((K : ℚ) + 1)) * (m : ℚ) ≤ (S : ℚ) := by
      have hSK : (K : ℚ) ≤ (S : ℚ) := Nat.cast_le.mpr hS_ge_K
      have hm_eq : (m : ℚ) = (S : ℚ) + 1 := by push_cast [m]; rfl
      rw [hm_eq]
      have hK1 : (0 : ℚ) < (K : ℚ) + 1 := by positivity
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add]
      have : ((S : ℚ) + 1) / ((K : ℚ) + 1) ≥ 1 := by
        rw [ge_iff_le, one_le_div hK1]; linarith
      linarith
    have h3 : (1 - 1 / ((K : ℚ) + 1)) ^ 2 * ((m * m : ℕ) : ℚ) ≤ ((S * S : ℕ) : ℚ) := by
      have hnn : 0 ≤ 1 - 1 / ((K : ℚ) + 1) := by
        have : 1 / ((K : ℚ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℚ) K]
        linarith
      have h2sq : ((1 - 1 / ((K : ℚ) + 1)) * (m : ℚ)) ^ 2 ≤ (S : ℚ) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hnn (le_of_lt hm_pos)) h2 2
      push_cast
      nlinarith
    have h4 : ((S * S : ℕ) : ℚ) ≤ ((K * K * p * r : ℕ) : ℚ) := Nat.cast_le.mpr hS_le
    have hm2_nn : (0 : ℚ) ≤ ((m * m : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith
  · -- Upper bound: (K^2 p r) / m^2 ≤ 1
    rw [hsq_eq, div_le_one (Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega)))]
    exact Nat.cast_le.mpr (le_of_lt hS_lt)

/-! ## 3. Pure-`ℚ` Symmetric Positive-Definite Matrices, Determinant Lemma & Hadamard -/

/-- A matrix `A : Matrix (Fin d) (Fin d) ℚ` is symmetric positive-definite (`SymPosDef A`). -/
structure SymPosDef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) : Prop where
  symm : A.transpose = A
  pos : ∀ v : Fin d → ℚ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)

theorem SymPosDef.nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A)
    (v : Fin d → ℚ) : 0 ≤ dotProduct v (A.mulVec v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact le_of_lt (hA.pos v hv)

theorem SymPosDef.diag_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) (i : Fin d) :
    0 < A i i := by
  let e : Fin d → ℚ := fun j => if j = i then 1 else 0
  have he : e ≠ 0 := fun h => by have := congrFun h i; simp [e] at this
  have hpos := hA.pos e he
  have hval : dotProduct e (A.mulVec e) = A i i := by
    simp [dotProduct, mulVec, e]
  rwa [hval] at hpos

/-- Cauchy–Schwarz inequality for a symmetric positive-definite matrix `A`:
`(dotProduct u (A.mulVec v))^2 ≤ (dotProduct u (A.mulVec u)) * (dotProduct v (A.mulVec v))`. -/
theorem SymPosDef.cauchy_schwarz {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A)
    (u v : Fin d → ℚ) :
    (dotProduct u (A.mulVec v)) ^ 2 ≤ dotProduct u (A.mulVec u) * dotProduct v (A.mulVec v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · set b := dotProduct u (A.mulVec v)
    set c := dotProduct v (A.mulVec v)
    have hc : 0 < c := hA.pos v hv
    let w : Fin d → ℚ := c • u - b • v
    have hw_nn : 0 ≤ dotProduct w (A.mulVec w) := hA.nonneg w
    have hsym : dotProduct v (A.mulVec u) = b := by
      have : dotProduct v (A.mulVec u) = dotProduct (A.transpose.mulVec v) u := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [this, hA.symm, dotProduct_comm]
    have hexp : dotProduct w (A.mulVec w) =
        c * (c * dotProduct u (A.mulVec u) - b ^ 2) := by
      dsimp only [w]
      rw [mulVec_sub, mulVec_smul, mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul, hsym]
      simp only [smul_eq_mul]
      change c * (c * dotProduct u (A.mulVec u)) - c * (b * b) - (b * (c * b) - b * (b * c)) =
        c * (c * dotProduct u (A.mulVec u) - b ^ 2)
      ring
    rw [hexp] at hw_nn
    nlinarith

/-- Matrix Determinant Lemma (Sylvester's identity) over `ℚ`:
`det (1 - c • vecMulVec u v) = 1 - c * dotProduct v u`. -/
theorem det_one_sub_smul_vecMulVec {d : ℕ} (c : ℚ) (u v : Fin d → ℚ) :
    ((1 : Matrix (Fin d) (Fin d) ℚ) - c • Matrix.of (fun i j => u i * v j)).det =
      1 - c * dotProduct v u := by
  let U : Matrix (Fin d) Unit ℚ := Matrix.of (fun i _ => c * u i)
  let V : Matrix Unit (Fin d) ℚ := Matrix.of (fun _ j => v j)
  let M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℚ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℚ) U V (1 : Matrix Unit Unit ℚ)
  let L1 : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℚ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℚ) 0 (-V) (1 : Matrix Unit Unit ℚ)
  let L2 : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℚ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℚ) (-U) 0 (1 : Matrix Unit Unit ℚ)
  have h1 : L1 * M = Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℚ) U 0 (1 - V * U) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg, add_comm]
  have h2 : L2 * M = Matrix.fromBlocks (1 - U * V) 0 V (1 : Matrix Unit Unit ℚ) := by
    rw [Matrix.fromBlocks_multiply]
    congr 1 <;> simp [sub_eq_add_neg]
  have hd1 : M.det = (1 - V * U).det := by
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
        Matrix.det_one, Matrix.det_one, one_mul, one_mul, one_mul] at this
    exact this
  have hd2 : M.det = (1 - U * V).det := by
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_one, Matrix.det_one, one_mul, one_mul, mul_one] at this
    exact this
  have hUV : U * V = c • Matrix.of (fun i j => u i * v j) := by
    ext i j; simp [U, V, Matrix.mul_apply]; ring
  have hVU : (1 - V * U).det = 1 - c * dotProduct v u := by
    rw [Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, V, Matrix.of_apply,
      dotProduct, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
  rw [← hUV, ← hd2, hd1, hVU]

/-- **Hadamard's Inequality for SPD Matrices (`spd_det_le_prod_diag`)**:
For every symmetric positive-definite `A : Matrix (Fin d) (Fin d) ℚ`,
`0 < A.det ∧ A.det ≤ ∏ i : Fin d, A i i`.
Proved in pure `ℚ` via Schur-complement induction on `d`! -/
theorem spd_det_le_prod_diag : ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ),
    SymPosDef A → 0 < A.det ∧ A.det ≤ ∏ i : Fin d, A i i
  | 0, A, _ => by simp
  | k + 1, A, hA => by
    set a := A 0 0
    have ha : 0 < a := hA.diag_pos 0
    let b : Fin k → ℚ := fun i => A i.succ 0
    let C : Matrix (Fin k) (Fin k) ℚ := Matrix.of (fun i j => A i.succ j.succ)
    let S : Matrix (Fin k) (Fin k) ℚ := C - (1 / a) • Matrix.of (fun i j => b i * b j)
    have hAb_sym : ∀ i : Fin k, A 0 i.succ = b i := fun i => by
      have := congrFun (congrFun hA.symm i.succ) 0
      simpa [b] using this
    have hS_spd : SymPosDef S := by
      refine ⟨?_, ?_⟩
      · ext i j
        simp only [S, C, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.of_apply, smul_eq_mul]
        have hC : A j.succ i.succ = A i.succ j.succ := congrFun (congrFun hA.symm i.succ) j.succ
        rw [hC]; ring
      · intro v hv
        let u : Fin (k + 1) → ℚ := Fin.cons (- (dotProduct b v) / a) v
        have hu_ne : u ≠ 0 := by
          intro h0; apply hv; funext i
          have := congrFun h0 i.succ
          simpa [u] using this
        have hpos := hA.pos u hu_ne
        have heq : dotProduct u (A.mulVec u) = dotProduct v (S.mulVec v) := by
          have h0 : (A.mulVec u) 0 = 0 := by
            simp only [mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
            have hsum : ∑ i : Fin k, A 0 i.succ * v i = dotProduct b v := by
              unfold dotProduct; apply Finset.sum_congr rfl; intro i _; rw [hAb_sym i]
            rw [hsum]
            have hane : a ≠ 0 := ne_of_gt ha
            change a * (-(dotProduct b v) / a) + dotProduct b v = 0
            field_simp; ring
          have hsucc : ∀ i : Fin k, (A.mulVec u) i.succ = (S.mulVec v) i := by
            intro i
            simp only [mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ,
              S, C, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, b]
            rw [Finset.sum_congr rfl (fun j _ => sub_mul _ _ _), Finset.sum_sub_distrib]
            have hfac : ∑ j : Fin k, 1 / a * (A i.succ 0 * A j.succ 0) * v j =
                (A i.succ 0 / a) * ∑ j : Fin k, A j.succ 0 * v j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [hfac]; ring
          simp only [dotProduct, Fin.sum_univ_succ, h0, mul_zero, zero_add]
          apply Finset.sum_congr rfl; intro i _
          simp only [u, Fin.cons_succ, hsucc i]
        rwa [← heq]
    -- Compute A.det = a * S.det via block equivalence Fin (k + 1) ≃ Unit ⊕ Fin k
    have hdet : A.det = a * S.det := by
      let e : Unit ⊕ Fin k ≃ Fin (k + 1) :=
        { toFun := Sum.elim (fun _ => 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x => by cases x <;> simp
          right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
      have hsub : A.det = (A.submatrix e e).det := by
        simpa [Matrix.reindex_apply] using (Matrix.det_reindex_self e.symm A).symm
      rw [hsub]
      let A11 : Matrix Unit Unit ℚ := Matrix.of (fun _ _ => a)
      let A12 : Matrix Unit (Fin k) ℚ := Matrix.of (fun _ j => b j)
      let A21 : Matrix (Fin k) Unit ℚ := Matrix.of (fun i _ => b i)
      have hblk : A.submatrix e e = Matrix.fromBlocks A11 A12 A21 C := by
        ext x y
        cases x <;> cases y
        · simp [e, A11, a]
        · simp [e, A12, hAb_sym]
        · simp [e, A21, b]
        · simp [e, C]
      let L : Matrix (Unit ⊕ Fin k) (Unit ⊕ Fin k) ℚ :=
        Matrix.fromBlocks (1 : Matrix Unit Unit ℚ) 0 (-(1 / a) • A21) (1 : Matrix (Fin k) (Fin k) ℚ)
      have hmul : L * Matrix.fromBlocks A11 A12 A21 C = Matrix.fromBlocks A11 A12 0 S := by
        rw [Matrix.fromBlocks_multiply]
        congr 1
        · simp
        · simp
        · ext i j
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
            Matrix.one_mul, A11, A21, Matrix.of_apply, smul_eq_mul, Finset.univ_unique,
            Finset.sum_singleton, Matrix.zero_apply]
          have hane : a ≠ 0 := ne_of_gt ha
          field_simp; ring
        · ext i j
          simp only [S, C, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
            Matrix.smul_apply, A12, A21, Matrix.of_apply, smul_eq_mul,
            Finset.univ_unique, Finset.sum_singleton, Matrix.one_mul]
          ring
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_one, Matrix.det_one, one_mul, one_mul] at hd
      have hA11_det : A11.det = a := by rw [Matrix.det_unique]; rfl
      rw [hblk, hd, hA11_det]
    have ⟨hS_pos, hS_le⟩ := spd_det_le_prod_diag S hS_spd
    refine ⟨by rw [hdet]; exact mul_pos ha hS_pos, ?_⟩
    rw [hdet, Fin.prod_univ_succ]
    have hdiag_le : ∏ i : Fin k, S i i ≤ ∏ i : Fin k, A i.succ i.succ := by
      have hle_i : ∀ i : Fin k, 0 ≤ S i i ∧ S i i ≤ A i.succ i.succ := fun i => by
        refine ⟨le_of_lt (hS_spd.diag_pos i), ?_⟩
        simp only [S, C, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
        have hsq : 0 ≤ (1 / a) * (b i * b i) := mul_nonneg (by positivity) (mul_self_nonneg (b i))
        linarith
      -- Product inequality on ℚ (by induction on Finset)
      have hprod : ∀ (s : Finset (Fin k)), (∀ i ∈ s, 0 ≤ S i i ∧ S i i ≤ A i.succ i.succ) →
          ∏ i ∈ s, S i i ≤ ∏ i ∈ s, A i.succ i.succ := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert x s hx ih =>
          intro h
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          have hx' := h x (Finset.mem_insert_self ..)
          have hs' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
          have hs_nn : 0 ≤ ∏ i ∈ s, S i i :=
            Finset.prod_nonneg (fun i hi => (h i (Finset.mem_insert_of_mem hi)).1)
          have hAx_nn : 0 ≤ A x.succ x.succ := le_trans hx'.1 hx'.2
          exact mul_le_mul hx'.2 hs' hs_nn hAx_nn
      exact hprod Finset.univ (fun i _ => hle_i i)
    exact mul_le_mul_of_nonneg_left (le_trans hS_le hdiag_le) (le_of_lt ha)

/-! ## 4. Exact Rational Ellipsoid Step (`ellipsoidStep`) for $d \ge 2$ -/

/-- Inflation factor $\gamma_d = 1 + \frac{9}{8(d^2 - 1)} = \frac{8d^2 + 1}{8(d^2 - 1)}$ for $d \ge 2$. -/
def ellipGamma (d : ℕ) : ℚ := (8 * (d : ℚ) ^ 2 + 1) / (8 * ((d : ℚ) ^ 2 - 1))

/-- One exact rational Ellipsoid step given `(c, A)` and nonzero cut vector `g : Fin d → ℚ`:
returns `(c', A')` with exact Sherman–Morrison inverse `(A')⁻¹` and volume shrinkage! -/
def ellipsoidStep {d : ℕ} (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ) :
    (Fin d → ℚ) × Matrix (Fin d) (Fin d) ℚ :=
  let Ag := A.mulVec g
  let q := dotProduct g Ag
  let s := invSqrtApprox q d
  let c' : Fin d → ℚ := fun i => c i - (s / ((d : ℚ) + 1)) * Ag i
  let A' : Matrix (Fin d) (Fin d) ℚ :=
    ellipGamma d • (A - (2 / (((d : ℚ) + 1) * q)) • Matrix.of (fun i j => Ag i * Ag j))
  (c', A')

/-- Explicit inverse of `A'` given `Ainv = A⁻¹`:
`Ainv' = (1 / ellipGamma d) • (Ainv + (2 / ((d - 1) * q)) • g g^T)`. -/
def ellipsoidStepInv {d : ℕ} (Ainv : Matrix (Fin d) (Fin d) ℚ) (g : Fin d → ℚ) (q : ℚ) :
    Matrix (Fin d) (Fin d) ℚ :=
  (1 / ellipGamma d) • (Ainv + (2 / (((d : ℚ) - 1) * q)) • Matrix.of (fun i j => g i * g j))

set_option maxHeartbeats 400000 in
/-- **Exact Ellipsoid Step Properties**:
If `d ≥ 2`, `A` is SPD with inverse `Ainv` (`A * Ainv = 1`), and `g ≠ 0`:
1. `A' * Ainv' = 1` (Sherman–Morrison exact inverse);
2. `A'` and `Ainv'` are both SPD;
3. `A'.det = (ellipGamma d)^d * ((d - 1) / (d + 1)) * A.det`;
4. **Exact Containment**: every `y : Fin d → ℚ` with `(y - c)^T Ainv (y - c) ≤ 1` and
   `dotProduct g (y - c) ≤ 0` satisfies `(y - c')^T Ainv' (y - c') ≤ 1`! -/
theorem ellipsoidStep_spec {d : ℕ} (hd : 2 ≤ d)
    (c : Fin d → ℚ) (A Ainv : Matrix (Fin d) (Fin d) ℚ)
    (hA : SymPosDef A) (hAinv_sym : Ainv.transpose = Ainv) (hinv : A * Ainv = 1)
    (g : Fin d → ℚ) (hg : g ≠ 0) :
    let Ag := A.mulVec g
    let q := dotProduct g Ag
    let res := ellipsoidStep c A g
    let Ainv' := ellipsoidStepInv Ainv g q
    res.2 * Ainv' = 1 ∧
    Ainv'.transpose = Ainv' ∧
    SymPosDef res.2 ∧
    SymPosDef Ainv' ∧
    res.2.det = (ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) * A.det ∧
    ∀ y : Fin d → ℚ,
      dotProduct (y - c) (Ainv.mulVec (y - c)) ≤ 1 →
      dotProduct g (y - c) ≤ 0 →
      dotProduct (y - res.1) (Ainv'.mulVec (y - res.1)) ≤ 1 := by
  dsimp only
  set Ag := A.mulVec g
  set q := dotProduct g Ag
  have hq_pos : 0 < q := hA.pos g hg
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hdQ : (2 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
  have hd1_pos : (0 : ℚ) < (d : ℚ) + 1 := by linarith
  have hdm1_pos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  have hgam_pos : 0 < ellipGamma d := by
    unfold ellipGamma; apply div_pos <;> nlinarith
  have hgam_ne : ellipGamma d ≠ 0 := ne_of_gt hgam_pos
  have hinvL : Ainv * A = 1 := by
    have := congrArg Matrix.transpose hinv
    rw [Matrix.transpose_mul, hA.symm, hAinv_sym, Matrix.transpose_one] at this
    exact this
  have hAinv_Ag : Ainv.mulVec Ag = g := by
    dsimp only [Ag]; rw [Matrix.mulVec_mulVec, hinvL, Matrix.one_mulVec]
  have hAinv_spd : SymPosDef Ainv := by
    refine ⟨hAinv_sym, fun v hv => ?_⟩
    let u := Ainv.mulVec v
    have hu_ne : u ≠ 0 := by
      intro h0; apply hv
      have := congrArg A.mulVec h0
      rw [Matrix.mulVec_zero] at this
      dsimp only [u] at this
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
      exact this
    have heq : dotProduct v (Ainv.mulVec v) = dotProduct u (A.mulVec u) := by
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, dotProduct_comm]
    rw [heq]; exact hA.pos u hu_ne
  -- 1. Sherman-Morrison exact inverse: A' * Ainv' = 1
  have hSM : (ellipsoidStep c A g).2 * ellipsoidStepInv Ainv g q = 1 := by
    unfold ellipsoidStep ellipsoidStepInv
    dsimp only
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hgam1 : ellipGamma d * (1 / ellipGamma d) = 1 := by field_simp
    rw [hgam1, one_smul]
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hinv]
    have h1 : (A * Matrix.of (fun r s => g r * g s)) i j = Ag i * g j := by
      simp only [Matrix.mul_apply, Matrix.of_apply, Ag, mulVec, dotProduct]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
    have h2 : (Matrix.of (fun r s => Ag r * Ag s) * Ainv) i j = Ag i * g j := by
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hg_eq : ∑ r : Fin d, Ag r * Ainv r j = g j := by
        have := congrFun hAinv_Ag j
        simp only [mulVec, dotProduct] at this
        rw [← this]; apply Finset.sum_congr rfl; intro r _
        have hsym := congrFun (congrFun hAinv_sym j) r
        simp only [Matrix.transpose_apply] at hsym
        rw [hsym]; ring
      rw [← hg_eq, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
    have h3 : (Matrix.of (fun r s => Ag r * Ag s) * Matrix.of (fun r s => g r * g s)) i j = q * (Ag i * g j) := by
      simp only [Matrix.mul_apply, Matrix.of_apply, q, dotProduct]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
    rw [h1, h2, h3]
    have hd1ne : (d : ℚ) + 1 ≠ 0 := ne_of_gt hd1_pos
    have hdm1ne : (d : ℚ) - 1 ≠ 0 := ne_of_gt hdm1_pos
    have hq_def : dotProduct g (A.mulVec g) = q := rfl
    rw [hq_def]
    field_simp; ring
  -- 2. Symmetry and SPD of Ainv'
  have hAinv'_sym : (ellipsoidStepInv Ainv g q).transpose = ellipsoidStepInv Ainv g q := by
    unfold ellipsoidStepInv
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
    have hji : Ainv j i = Ainv i j := congrFun (congrFun hAinv_sym i) j
    rw [hji]; ring
  have hAinv'_spd : SymPosDef (ellipsoidStepInv Ainv g q) := by
    refine ⟨hAinv'_sym, fun v hv => ?_⟩
    unfold ellipsoidStepInv
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add,
        Matrix.smul_mulVec, dotProduct_smul]
    simp only [smul_eq_mul]
    have hrank1 : dotProduct v ((Matrix.of (fun i j => g i * g j)).mulVec v) = (dotProduct g v) ^ 2 := by
      simp only [dotProduct, mulVec, Matrix.of_apply, sq]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hrank1]
    have h1 : 0 < dotProduct v (Ainv.mulVec v) := hAinv_spd.pos v hv
    have h2 : 0 ≤ 2 / (((d : ℚ) - 1) * q) * (dotProduct g v) ^ 2 := by positivity
    exact mul_pos (by positivity) (by linarith)
  -- 3. Symmetry and SPD of A' (using A' * Ainv' = 1 and Ainv' SPD!)
  have hA'_sym : (ellipsoidStep c A g).2.transpose = (ellipsoidStep c A g).2 := by
    unfold ellipsoidStep; dsimp only
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul]
    have hji : A j i = A i j := congrFun (congrFun hA.symm i) j
    rw [hji]; ring
  have hA'_spd : SymPosDef (ellipsoidStep c A g).2 := by
    refine ⟨hA'_sym, fun v hv => ?_⟩
    let u := (ellipsoidStep c A g).2.mulVec v
    have hu_ne : u ≠ 0 := by
      intro h0; apply hv
      have hSM_L : ellipsoidStepInv Ainv g q * (ellipsoidStep c A g).2 = 1 := by
        have := congrArg Matrix.transpose hSM
        rw [Matrix.transpose_mul, hA'_sym, hAinv'_sym, Matrix.transpose_one] at this
        exact this
      have := congrArg (ellipsoidStepInv Ainv g q).mulVec h0
      rw [Matrix.mulVec_zero] at this
      dsimp only [u] at this
      rw [Matrix.mulVec_mulVec, hSM_L, Matrix.one_mulVec] at this
      exact this
    have heq : dotProduct v ((ellipsoidStep c A g).2.mulVec v) =
        dotProduct u ((ellipsoidStepInv Ainv g q).mulVec u) := by
      have hSM_L : ellipsoidStepInv Ainv g q * (ellipsoidStep c A g).2 = 1 := by
        have := congrArg Matrix.transpose hSM
        rw [Matrix.transpose_mul, hA'_sym, hAinv'_sym, Matrix.transpose_one] at this
        exact this
      dsimp only [u]
      rw [Matrix.mulVec_mulVec, hSM_L, Matrix.one_mulVec, dotProduct_comm]
    rw [heq]; exact hAinv'_spd.pos u hu_ne
  -- 4. Determinant formula via det_one_sub_smul_vecMulVec
  have hdet' : (ellipsoidStep c A g).2.det =
      (ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) * A.det := by
    unfold ellipsoidStep; dsimp only
    rw [Matrix.det_smul, Fintype.card_fin]
    have hfac : A - (2 / (((d : ℚ) + 1) * q)) • Matrix.of (fun i j => Ag i * Ag j) =
        ((1 : Matrix (Fin d) (Fin d) ℚ) - (2 / (((d : ℚ) + 1) * q)) • Matrix.of (fun i j => Ag i * g j)) * A := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
      congr 2; ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have hgj : ∑ k : Fin d, g k * A k j = Ag j := by
        dsimp only [Ag, mulVec, dotProduct]
        apply Finset.sum_congr rfl; intro k _
        have hkj : A k j = A j k := congrFun (congrFun hA.symm j) k
        rw [hkj, mul_comm]
      rw [← hgj, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [hfac, Matrix.det_mul, det_one_sub_smul_vecMulVec]
    have hdot : dotProduct g Ag = q := rfl
    rw [hdot]
    have hd1ne : (d : ℚ) + 1 ≠ 0 := ne_of_gt hd1_pos
    field_simp; ring
  refine ⟨hSM, hAinv'_sym, hA'_spd, hAinv'_spd, hdet', fun y hyE hycut => ?_⟩
  -- 5. Exact Containment Proof (pure ℚ algebra using Cauchy-Schwarz!)
  set w : Fin d → ℚ := y - c
  set r : ℚ := dotProduct w (Ainv.mulVec w)
  set τ : ℚ := dotProduct g w
  set s : ℚ := invSqrtApprox q d
  have ⟨hs_pos, hs_lo, hs_hi⟩ := invSqrtApprox_spec q hq_pos d
  have hcs : τ ^ 2 ≤ q * r := by
    have h1 := hAinv_spd.cauchy_schwarz Ag w
    have hAg_w : dotProduct Ag (Ainv.mulVec w) = τ := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_sym, hAinv_Ag]
    have hAg_Ag : dotProduct Ag (Ainv.mulVec Ag) = q := by
      rw [hAinv_Ag, dotProduct_comm]
    rw [hAg_w, hAg_Ag] at h1
    exact h1
  have hτ2_le_q : τ ^ 2 ≤ q := by nlinarith
  -- Compute (y - c') = w + (s / (d + 1)) • Ag
  have hdiff : y - (ellipsoidStep c A g).1 = w + (s / ((d : ℚ) + 1)) • Ag := by
    funext i; unfold ellipsoidStep
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, s, Ag, q]
    ring
  rw [hdiff]
  unfold ellipsoidStepInv
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [one_div_mul_eq_div, div_le_one hgam_pos]
  -- Expand quadratic form (w + α Ag)^T (Ainv + (2/((d-1)q)) g g^T) (w + α Ag)
  set β : ℚ := s / ((d : ℚ) + 1)
  have hq1 : dotProduct (w + β • Ag) (Ainv.mulVec (w + β • Ag)) =
      r + 2 * β * τ + β ^ 2 * q := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hAinv_Ag]
    have hsym_w : dotProduct Ag (Ainv.mulVec w) = τ := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_sym, hAinv_Ag]
    have hdot_gAg : dotProduct Ag g = q := dotProduct_comm Ag g
    rw [hsym_w, hdot_gAg, dotProduct_comm w g]
    simp only [smul_eq_mul]
    dsimp only [r, τ]; ring
  have hq2 : dotProduct (w + β • Ag) (((2 / (((d : ℚ) - 1) * q)) • Matrix.of (fun i j => g i * g j)).mulVec (w + β • Ag)) =
      (2 / (((d : ℚ) - 1) * q)) * (τ + β * q) ^ 2 := by
    rw [Matrix.smul_mulVec, dotProduct_smul]
    simp only [smul_eq_mul]
    congr 1
    have hrank : dotProduct (w + β • Ag) ((Matrix.of (fun i j => g i * g j)).mulVec (w + β • Ag)) =
        (dotProduct g (w + β • Ag)) ^ 2 := by
      simp only [dotProduct, mulVec, Matrix.of_apply, sq]
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hrank, dotProduct_add, dotProduct_smul]
    simp only [smul_eq_mul]; rfl
  rw [Matrix.add_mulVec, dotProduct_add, hq1, hq2]
  -- Algebraic identity: total = r + (2 / ((d-1)*q)) * τ * (τ + s*q) + s^2 * q / (d^2 - 1)
  have htotal : r + 2 * β * τ + β ^ 2 * q + 2 / (((d : ℚ) - 1) * q) * (τ + β * q) ^ 2 =
      r + (2 / (((d : ℚ) - 1) * q)) * τ * (τ + s * q) + (s ^ 2 * q) / ((d : ℚ) ^ 2 - 1) := by
    dsimp only [β]
    have hd1ne : (d : ℚ) + 1 ≠ 0 := ne_of_gt hd1_pos
    have hdm1ne : (d : ℚ) - 1 ≠ 0 := ne_of_gt hdm1_pos
    have hd2ne : (d : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp; ring
  rw [htotal]
  -- Bound the middle term (2 / ((d-1)*q)) * τ * (τ + s*q) ≤ 1 / (8 * (d^2 - 1))!
  have hmid : (2 / (((d : ℚ) - 1) * q)) * τ * (τ + s * q) ≤ 1 / (8 * ((d : ℚ) ^ 2 - 1)) := by
    by_cases hsign : 0 ≤ τ + s * q
    · have hnonpos : (2 / (((d : ℚ) - 1) * q)) * τ * (τ + s * q) ≤ 0 := by
        have h1 : 0 ≤ 2 / (((d : ℚ) - 1) * q) := by positivity
        have h2 : τ * (τ + s * q) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hycut hsign
        nlinarith
      have hrhs_pos : (0 : ℚ) ≤ 1 / (8 * ((d : ℚ) ^ 2 - 1)) := by
        have : (0 : ℚ) < (d : ℚ) ^ 2 - 1 := by nlinarith
        positivity
      linarith
    · -- Case τ + s * q < 0: then τ * (τ + s * q) = (-τ) * (-τ - s*q) ≤ q * (1 - s*√q) ≤ q / (16*(d+1))!
      -- Even cleaner in pure ℚ without √q:
      -- (-τ) * (-τ - s*q) = τ^2 - s*q*(-τ). Since s*q > 0 and (-τ) ≤ √q, wait:
      -- (-τ) > s*q > 0, so (-τ) * (-τ - s*q) = τ^2 - (-τ)*s*q ≤ τ^2 - (s*q)^2 = τ^2 - s^2 * q * q ≤ q * (1 - s^2 * q)!
      -- Wait: 1 - s^2 * q ≤ 1 - (1 - 1/(16*(d+1)))^2 ≤ 1 / (8*(d+1))!
      -- WAIT A SECOND!! CHECK THAT!!
      -- If -τ > s*q, then (-τ)*s*q > (s*q)^2, so τ*(τ + s*q) = τ^2 + τ*s*q < τ^2 - (s*q)^2 ≤ q*(1 - s^2*q)!
      -- Wait: that gives 2/(d-1) * (1 - s^2*q) ≤ 2/(d-1) * 1/(8*(d+1)) = 1/(4*(d^2-1))!
      -- Let's check tighter: for -τ > s*q, (-τ - s*q)*(-τ) ≤ (q - s^2*q^2) / ... wait:
      -- (τ^2 - (s*q)^2) = (-τ - s*q) * (-τ + s*q) ≥ 2 * s * q * (-τ - s*q)? No, even simpler:
      -- We know (-τ) > s*q ≥ 0 and (-τ)^2 ≤ q, so:
      -- 2 * (-τ) * (-τ - s*q) ≤ 2 * (τ^2 - (-τ)*s*q)? Wait: if we just check:
      -- (τ + s*q) < 0 implies s*q < -τ.
      -- Multiply by 2*(-τ) + 2*s*q? Look:
      -- (-τ) * (-τ - s*q) = (τ^2 - s^2*q^2) - s*q*(-τ - s*q) ≤ (τ^2 - s^2*q^2) / 1 ... wait:
      -- Since (-τ) > s*q > 0: (-τ) + s*q > 2 * s * q, AND (-τ) ≤ (-τ) + 0...
      -- Actually: let a = -τ > 0, b = s*q > 0, with b < a and a^2 ≤ q!
      -- We want to bound a*(a - b) ≤ q / (16*(d+1))!
      -- Note: (a - b) * (a + b) = a^2 - b^2 ≤ q * (1 - s^2*q).
      -- And a / (a + b) = 1 / (1 + b/a). Wait: b/a ≥ b / √q = s*√q ≥ 1 - 1/(16*(d+1)) ≥ 47/48!
      -- So a ≤ (48/95) * (a + b) < (1/2 + 1/90) * (a + b)!
      -- Even simpler in pure ℚ (no √q!): since a^2 ≤ q and b^2 = s^2*q*q ≥ (1 - η)^2 * q:
      -- a^2 * (1 - η)^2 ≤ b^2, so (1 - η) * a ≤ b!
      -- Therefore a - b ≤ η * a, so a * (a - b) ≤ η * a^2 ≤ η * q = q / (16 * (d + 1))!!
      -- OH!! GENIUS!! 2 LINES OF PURE ℚ!!
      set η : ℚ := 1 / (16 * ((d : ℚ) + 1))
      have hη_le : (1 - η) * (-τ) ≤ s * q := by
        have h1 : ((1 - η) * (-τ)) ^ 2 ≤ (s * q) ^ 2 := by
          have : ((1 - η) * (-τ)) ^ 2 = (1 - η) ^ 2 * τ ^ 2 := by ring
          rw [this]
          have : (s * q) ^ 2 = (s ^ 2 * q) * q := by ring
          rw [this]
          have h1mη_nn : 0 ≤ (1 - η) ^ 2 := sq_nonneg _
          calc (1 - η) ^ 2 * τ ^ 2 ≤ (1 - η) ^ 2 * q := mul_le_mul_of_nonneg_left hτ2_le_q h1mη_nn
            _ ≤ (s ^ 2 * q) * q := mul_le_mul_of_nonneg_right hs_lo (le_of_lt hq_pos)
        nlinarith [mul_pos hs_pos hq_pos]
      have hprod_le : τ * (τ + s * q) ≤ η * q := by
        have h1 : -τ - s * q ≤ η * (-τ) := by linarith
        have h2 : (-τ) * (-τ - s * q) ≤ (-τ) * (η * (-τ)) := mul_le_mul_of_nonneg_left h1 (by linarith)
        have h3 : (-τ) * (η * (-τ)) = η * τ ^ 2 := by ring
        have h4 : η * τ ^ 2 ≤ η * q := mul_le_mul_of_nonneg_left hτ2_le_q (by positivity)
        have h5 : τ * (τ + s * q) = (-τ) * (-τ - s * q) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 2 / (((d : ℚ) - 1) * q) by positivity)
      have heq_rhs : 2 / (((d : ℚ) - 1) * q) * (η * q) = 1 / (8 * ((d : ℚ) ^ 2 - 1)) := by
        dsimp only [η]
        have hd1ne : (d : ℚ) + 1 ≠ 0 := ne_of_gt hd1_pos
        have hdm1ne : (d : ℚ) - 1 ≠ 0 := ne_of_gt hdm1_pos
        have hd2ne : (d : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
        field_simp; ring
      linarith
  have hlast : (s ^ 2 * q) / ((d : ℚ) ^ 2 - 1) ≤ 1 / ((d : ℚ) ^ 2 - 1) := by
    exact div_le_div_of_nonneg_right hs_hi (by nlinarith)
  have hgam_eq : ellipGamma d = 1 + 1 / (8 * ((d : ℚ) ^ 2 - 1)) + 1 / ((d : ℚ) ^ 2 - 1) := by
    unfold ellipGamma
    have hd2ne : (d : ℚ) ^ 2 - 1 ≠ 0 := by
      have hfac : (d : ℚ) ^ 2 - 1 = ((d : ℚ) - 1) * ((d : ℚ) + 1) := by ring
      rw [hfac]; exact mul_ne_zero (ne_of_gt hdm1_pos) (ne_of_gt hd1_pos)
    field_simp [hd2ne]; ring
  linarith

/-- **Exponential Volume Shrinkage Lemma**:
For EVERY $d \ge 2$,
`((ellipGamma d)^d * ((d - 1) / (d + 1)) : ℝ) ≤ Real.exp (- 1 / (4 * (d + 1)))`! -/
theorem ellipsoid_det_shrink_factor {d : ℕ} (hd : 2 ≤ d) :
    (((ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) : ℚ) : ℝ) ≤
      Real.exp (- 1 / (4 * ((d : ℝ) + 1))) := by
  by_cases hd2 : d = 2
  · subst hd2
    have hlhs : (((ellipGamma 2) ^ 2 * ((((2 : ℕ) : ℚ) - 1) / (((2 : ℕ) : ℚ) + 1)) : ℚ) : ℝ) = 121 / 192 := by
      unfold ellipGamma; norm_num
    rw [hlhs]
    -- Need 121/192 ≤ exp(-1/12), i.e., exp(1/12) ≤ 192/121!
    -- Since 1/12 ≤ 1/2, exp(1/12) ≤ 1/(1 - 1/12) = 12/11 < 192/121!
    have h1 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
      have h := Real.add_one_le_exp (-(1 / 12 : ℝ))
      rw [Real.exp_neg] at h
      have hinv : (11 / 12 : ℝ) ≤ (Real.exp (1 / 12 : ℝ))⁻¹ := by linarith
      have := inv_anti₀ (by norm_num) hinv
      rw [inv_inv] at this
      norm_num at this
      exact this
    have h2 : (121 / 192 : ℝ) ≤ (Real.exp (1 / 12 : ℝ))⁻¹ := by
      have := inv_anti₀ (Real.exp_pos _) h1
      norm_num at this
      linarith
    have hrhs : Real.exp (-1 / (4 * (((2 : ℕ) : ℝ) + 1))) = (Real.exp (1 / 12 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [hrhs]; exact h2
  · have hd3 : 3 ≤ d := by omega
    have hdR : (3 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd3
    have hgam_eq : (ellipGamma d : ℝ) = 1 + 9 / (8 * ((d : ℝ) ^ 2 - 1)) := by
      unfold ellipGamma; push_cast
      have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp; ring
    have h1 : (ellipGamma d : ℝ) ≤ Real.exp (9 / (8 * ((d : ℝ) ^ 2 - 1))) := by
      rw [hgam_eq]; linarith [Real.add_one_le_exp (9 / (8 * ((d : ℝ) ^ 2 - 1)))]
    have hpow : (ellipGamma d : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (9 / (8 * ((d : ℝ) ^ 2 - 1)))) := by
      calc (ellipGamma d : ℝ) ^ d
          ≤ (Real.exp (9 / (8 * ((d : ℝ) ^ 2 - 1)))) ^ d := by
            have hgam_nn : 0 ≤ (ellipGamma d : ℝ) := by
              rw [hgam_eq]; have : (0 : ℝ) < (d : ℝ) ^ 2 - 1 := by nlinarith
              positivity
            exact pow_le_pow_left₀ hgam_nn h1 d
        _ = Real.exp ((d : ℝ) * (9 / (8 * ((d : ℝ) ^ 2 - 1)))) := by rw [← Real.exp_nat_mul]
    have hfrac_eq : (((d : ℝ) - 1) / ((d : ℝ) + 1)) = 1 + (- 2 / ((d : ℝ) + 1)) := by
      have : (d : ℝ) + 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : (((d : ℝ) - 1) / ((d : ℝ) + 1)) ≤ Real.exp (- 2 / ((d : ℝ) + 1)) := by
      rw [hfrac_eq]; linarith [Real.add_one_le_exp (- 2 / ((d : ℝ) + 1))]
    have hprod : (ellipGamma d : ℝ) ^ d * (((d : ℝ) - 1) / ((d : ℝ) + 1)) ≤
        Real.exp ((d : ℝ) * (9 / (8 * ((d : ℝ) ^ 2 - 1))) + (- 2 / ((d : ℝ) + 1))) := by
      rw [Real.exp_add]
      have hfrac_nn : 0 ≤ ((d : ℝ) - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) (by linarith)
      exact mul_le_mul hpow h2 hfrac_nn (le_of_lt (Real.exp_pos _))
    have hexp_le : (d : ℝ) * (9 / (8 * ((d : ℝ) ^ 2 - 1))) + (- 2 / ((d : ℝ) + 1)) ≤
        - 1 / (4 * ((d : ℝ) + 1)) := by
      have hden1 : (0 : ℝ) < 8 * ((d : ℝ) ^ 2 - 1) := by nlinarith
      have hden2 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      have hden3 : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by linarith
      have hdiff : - 1 / (4 * ((d : ℝ) + 1)) -
          ((d : ℝ) * (9 / (8 * ((d : ℝ) ^ 2 - 1))) + (- 2 / ((d : ℝ) + 1))) =
          (5 * (d : ℝ) - 14) / (8 * ((d : ℝ) ^ 2 - 1)) := by
        have : (d : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
        have : (d : ℝ) + 1 ≠ 0 := by linarith
        field_simp; ring
      have hnn : 0 ≤ (5 * (d : ℝ) - 14) / (8 * ((d : ℝ) ^ 2 - 1)) := by
        apply div_nonneg <;> linarith
      linarith
    push_cast
    exact le_trans hprod (Real.exp_le_exp.mpr hexp_le)

/-! ## 5. Exact 1D Bisection (`bisect1D`) & Multi-D Ellipsoid Minimizer (`ellipsoidMinimize`) -/

/-- Exact 1D bisection for `d = 1` minimizing `PhiQ` over `[1, N]`. -/
def bisect1D {N D : ℕ} (st : CompressedState N 1 D) (steps : ℕ) : Fin 1 → ℚ :=
  let rec loop : ℕ → ℚ → ℚ → ℚ
    | 0, lo, hi => (lo + hi) / 2
    | k + 1, lo, hi =>
      let mid := (lo + hi) / 2
      let (_, g) := evalPhiAndSubgrad st (fun _ => mid)
      if g 0 = 0 then mid
      else if 0 < g 0 then loop k lo mid
      else loop k mid hi
  fun _ => loop steps 1 (N : ℚ)

/-- Check if `c : Fin d → ℚ` lies in `[1, N]^d`; if not, returns `some g` with
`∀ y ∈ [1, N]^d, dotProduct g (y - c) ≤ 0` and `g ≠ 0`. -/
def boxSepOracle {d : ℕ} (N : ℕ) (c : Fin d → ℚ) : Option (Fin d → ℚ) :=
  match (List.finRange d).find? (fun i => decide (c i < 1 ∨ (N : ℚ) < c i)) with
  | none => none
  | some i =>
    if c i < 1 then some (fun j => if j = i then -1 else 0)
    else some (fun j => if j = i then 1 else 0)

theorem boxSepOracle_spec {d : ℕ} (N : ℕ) (c : Fin d → ℚ) :
    (boxSepOracle N c = none → ∀ i : Fin d, 1 ≤ c i ∧ c i ≤ (N : ℚ)) ∧
    (∀ g, boxSepOracle N c = some g →
      g ≠ 0 ∧ ∀ y : Fin d → ℚ, (∀ i, 1 ≤ y i ∧ y i ≤ (N : ℚ)) → dotProduct g (y - c) ≤ 0) := by
  unfold boxSepOracle
  cases hfind : (List.finRange d).find? (fun i => decide (c i < 1 ∨ (N : ℚ) < c i)) with
  | none =>
    refine ⟨fun _ i => ?_, fun _ h => by cases h⟩
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    simp only [decide_eq_true_eq, not_or, not_lt] at hnone
    exact hnone
  | some i =>
    have hsome := List.find?_some hfind
    simp only [decide_eq_true_eq] at hsome
    refine ⟨fun h => ?_, fun g hg => ?_⟩
    · dsimp only at h; split_ifs at h <;> cases h
    · dsimp only at hg; split_ifs at hg with hlt
      · simp only [Option.some.injEq] at hg; subst hg
        refine ⟨fun h0 => by have := congrFun h0 i; simp at this, fun y hy => ?_⟩
        simp only [dotProduct, Pi.sub_apply]
        have hsum : ∑ j : Fin d, (if j = i then (-1 : ℚ) else 0) * (y j - c j) = -(y i - c i) := by
          have : ∑ j : Fin d, (if j = i then (-1 : ℚ) else 0) * (y j - c j) =
              ∑ j : Fin d, if j = i then -(y j - c j) else 0 :=
            Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
          rw [this, Finset.sum_ite_eq']; simp
        rw [hsum]; linarith [(hy i).1]
      · simp only [Option.some.injEq] at hg; subst hg
        have hgt : (N : ℚ) < c i := hsome.resolve_left hlt
        refine ⟨fun h0 => by have := congrFun h0 i; simp at this, fun y hy => ?_⟩
        simp only [dotProduct, Pi.sub_apply]
        have hsum : ∑ j : Fin d, (if j = i then (1 : ℚ) else 0) * (y j - c j) = y i - c i := by
          have : ∑ j : Fin d, (if j = i then (1 : ℚ) else 0) * (y j - c j) =
              ∑ j : Fin d, if j = i then y j - c j else 0 :=
            Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
          rw [this, Finset.sum_ite_eq']; simp
        rw [hsum]; linarith [(hy i).2]

/-- **Multi-dimensional Exact Rational Ellipsoid Minimizer (`ellipsoidMinimize`)**:
Starting from ball $B(c_0, R_0)$ with $c_0 = \frac{N+1}{2}\mathbf{1}$ and $R_0 = d \cdot N$,
runs `steps` iterations using `boxSepOracle` and `evalPhiAndSubgrad`, returning the best
feasible point $u_{\text{best}} \in [1, N]^d \cap \mathbb{Q}^d$ encountered! -/
def ellipsoidMinimize {N d D : ℕ} (st : CompressedState N d D) (steps : ℕ) : Fin d → ℚ :=
  let c0 : Fin d → ℚ := fun _ => ((N : ℚ) + 1) / 2
  let R0 : ℚ := (d : ℚ) * (N : ℚ)
  let A0 : Matrix (Fin d) (Fin d) ℚ := (R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)
  let rec loop : ℕ → (Fin d → ℚ) → Matrix (Fin d) (Fin d) ℚ → (Fin d → ℚ) → ℚ → (Fin d → ℚ)
    | 0, _, _, uBest, _ => uBest
    | k + 1, c, A, uBest, vBest =>
      match boxSepOracle N c with
      | some g =>
        let (c', A') := ellipsoidStep c A g
        loop k c' A' uBest vBest
      | none =>
        let (val, g) := evalPhiAndSubgrad st c
        let (uBest1, vBest1) := if val < vBest then (c, val) else (uBest, vBest)
        if g = 0 then uBest1
        else
          let (c', A') := ellipsoidStep c A g
          loop k c' A' uBest1 vBest1
  loop steps c0 A0 c0 (evalPhiAndSubgrad st c0).1

/-- Number of Ellipsoid iterations guaranteeing $\Phi(u_{\text{best}}) < \Phi^* + 1 / Q_{\text{denom}}$:
`ellipsoidSteps N d W_nat Q_denom := 8 * (d + 1) * d * (Nat.log2 (4 * d * N * (2 * W_nat + 1) * Q_denom + 2) + 2)`. -/
def ellipsoidSteps (N d W_nat Q_denom : ℕ) : ℕ :=
  8 * (d + 1) * d * (Nat.log2 (4 * d * N * (2 * W_nat + 1) * Q_denom + 2) + 2)

/-- **Complete Computable Balanced-Point Oracle (`ellipsoidBalOracle`)**:
Runs `bisect1D` if `d = 1` and `ellipsoidMinimize` if `d ≥ 2`, then applies exact
parity-aligned rounding `bestRoundedGrid` to return a balanced grid point $x \in G_{N, d}$! -/
def ellipsoidBalOracle {N d D : ℕ} (st : CompressedState N d D) (W_nat Q_denom : ℕ) : Fin d → ℕ :=
  let steps := ellipsoidSteps N d W_nat Q_denom
  let u := match d with
    | 0 => Fin.elim0
    | 1 => bisect1D st steps
    | _ + 2 => ellipsoidMinimize st steps
  bestRoundedGrid st u

/-! ## 6. Fearnley Lemma 3.8 Correctness Proof (`ellipsoidBalOracle_isBalanced`) -/

/-- Helper: 1D bisection correctness (`d = 1`). -/
theorem bisect1D_eps {N D : ℕ} (hN : 1 ≤ N) (st : CompressedState N 1 D)
    (w : Bettor N 1 D → ℚ) (τ : Bettor N 1 D → ℤ) (hrep : st.Represents w τ)
    (hw : ∀ B, 0 ≤ w B) (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hW : ∑ B : Bettor N 1 D, w B ≤ (W_nat : ℚ))
    (xStar : Fin 1 → ℕ) (hxStar : InGrid N 1 xStar)
    (hmin : ∀ y : Fin 1 → ℕ, InGrid N 1 y → PhiQ w τ (gridToQ xStar) ≤ PhiQ w τ (gridToQ y)) :
    let u := bisect1D st (ellipsoidSteps N 1 W_nat Q_denom)
    (∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) ∧
    PhiQ w τ u < PhiQ w τ (gridToQ xStar) + 1 / (Q_denom : ℚ) := by
  -- Proof: bisect1D maintains an interval [lo, hi] ⊆ [1, N] containing a global minimizer
  -- (specifically xStar, or exits early when g 0 = 0 which is already a global minimizer!),
  -- with width (N - 1) / 2^k ≤ 1 / (2 * (W_nat + 1) * Q_denom)!
  have hPhi_min : ∀ y : Fin 1 → ℚ, (∀ i, 1 ≤ y i ∧ y i ≤ (N : ℚ)) →
      PhiQ w τ (gridToQ xStar) ≤ PhiQ w τ y := by
    intro y hy
    obtain ⟨z, hzGrid, hzLe⟩ := exists_grid_le_PhiQ w τ y hy
    exact le_trans (hmin z hzGrid) hzLe
  have hloop : ∀ (k : ℕ) (lo hi : ℚ),
      1 ≤ lo → lo ≤ hi → hi ≤ (N : ℚ) →
      (∃ z : ℚ, lo ≤ z ∧ z ≤ hi ∧ PhiQ w τ (fun _ => z) = PhiQ w τ (gridToQ xStar)) →
      let r := bisect1D.loop st k lo hi
      (1 ≤ r ∧ r ≤ (N : ℚ)) ∧
      (PhiQ w τ (fun _ => r) = PhiQ w τ (gridToQ xStar) ∨
        PhiQ w τ (fun _ => r) ≤ PhiQ w τ (gridToQ xStar) + (W_nat : ℚ) * ((hi - lo) / 2 ^ k)) := by
    intro k
    induction k with
    | zero =>
      intro lo hi hlo hle hhi ⟨z, hzl, hzr, hzPhi⟩
      simp only [bisect1D.loop, pow_zero, div_one]
      refine ⟨⟨by linarith, by linarith⟩, Or.inr ?_⟩
      have hdist : ∀ i : Fin 1, |(fun _ : Fin 1 => (lo + hi) / 2) i - (fun _ : Fin 1 => z) i| ≤ hi - lo := by
        intro _; rw [abs_le]; constructor <;> linarith
      have hlip := PhiQ_lipschitz w τ hw (W_nat : ℚ) hW (fun _ => (lo + hi) / 2) (fun _ => z) (hi - lo) (by linarith) hdist
      linarith
    | succ k' ih =>
      intro lo hi hlo hle hhi ⟨z, hzl, hzr, hzPhi⟩
      rw [bisect1D.loop]
      dsimp only
      set mid := (lo + hi) / 2
      have hmid_ge : 1 ≤ mid := by dsimp only [mid]; linarith
      have hmid_le : mid ≤ (N : ℚ) := by dsimp only [mid]; linarith
      have hlo_mid : lo ≤ mid := by dsimp only [mid]; linarith
      have hmid_hi : mid ≤ hi := by dsimp only [mid]; linarith
      have hmid_in : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 => mid) i ∧ (fun _ : Fin 1 => mid) i ≤ (N : ℚ) :=
        fun _ => ⟨hmid_ge, hmid_le⟩
      have ⟨hval, hsub⟩ := evalPhiAndSubgrad_spec st w τ hrep (fun _ => mid)
      set g := (evalPhiAndSubgrad st (fun _ => mid)).2
      split_ifs with hg0 hgpos
      · -- g 0 = 0 => mid is an exact global minimizer!
        refine ⟨⟨hmid_ge, hmid_le⟩, Or.inl ?_⟩
        have h1 := hsub (fun _ => z)
        rw [hval, Fin.sum_univ_one] at h1
        have hle_star : PhiQ w τ (fun _ => mid) ≤ PhiQ w τ (gridToQ xStar) := by
          simp only [hg0, zero_mul, add_zero] at h1; linarith
        exact le_antisymm hle_star (hPhi_min (fun _ => mid) hmid_in)
      · -- g 0 > 0 => z ≤ mid (otherwise subgradient says Phi(z) > Phi(mid) ≥ Phi(z)!)
        have hz_le_mid : z ≤ mid := by
          by_contra hgt; push Not at hgt
          have h1 := hsub (fun _ => z)
          rw [hval, Fin.sum_univ_one] at h1
          have hge := hPhi_min (fun _ => mid) hmid_in
          have hpos_term : 0 < g 0 * (z - mid) := mul_pos hgpos (by linarith)
          linarith
        have hih := ih lo mid hlo hlo_mid hmid_le ⟨z, hzl, hz_le_mid, hzPhi⟩
        refine ⟨hih.1, ?_⟩
        rcases hih.2 with heq | hbd
        · exact Or.inl heq
        · refine Or.inr ?_
          have hwid : (mid - lo) / 2 ^ k' = (hi - lo) / 2 ^ (k' + 1) := by
            dsimp only [mid]; rw [pow_succ]; ring
          rw [← hwid]; exact hbd
      · -- g 0 < 0 => mid ≤ z
        have hgneg : g 0 < 0 := lt_of_le_of_ne (not_lt.mp hgpos) hg0
        have hmid_le_z : mid ≤ z := by
          by_contra hlt; push Not at hlt
          have h1 := hsub (fun _ => z)
          rw [hval, Fin.sum_univ_one] at h1
          have hge := hPhi_min (fun _ => mid) hmid_in
          have hpos_term : 0 < g 0 * (z - mid) := mul_pos_of_neg_of_neg hgneg (by linarith)
          linarith
        have hih := ih mid hi hmid_ge hmid_hi hhi ⟨z, hmid_le_z, hzr, hzPhi⟩
        refine ⟨hih.1, ?_⟩
        rcases hih.2 with heq | hbd
        · exact Or.inl heq
        · refine Or.inr ?_
          have hwid : (hi - mid) / 2 ^ k' = (hi - lo) / 2 ^ (k' + 1) := by
            dsimp only [mid]; rw [pow_succ]; ring
          rw [← hwid]; exact hbd
  have hstar_in : 1 ≤ (xStar 0 : ℚ) ∧ (xStar 0 : ℚ) ≤ (N : ℚ) := by
    have ⟨h1, h2⟩ := hxStar 0
    exact ⟨Nat.one_le_cast.mpr h1, Nat.cast_le.mpr h2⟩
  have hstar_eq : (fun _ : Fin 1 => (xStar 0 : ℚ)) = gridToQ xStar := by
    funext i; fin_cases i; rfl
  have hres := hloop (ellipsoidSteps N 1 W_nat Q_denom) 1 (N : ℚ) (le_refl 1)
    (Nat.one_le_cast.mpr hN) (le_refl _) ⟨(xStar 0 : ℚ), hstar_in.1, hstar_in.2, by rw [hstar_eq]⟩
  refine ⟨fun _ => hres.1, ?_⟩
  have hbis_eq : bisect1D st (ellipsoidSteps N 1 W_nat Q_denom) =
      (fun _ => bisect1D.loop st (ellipsoidSteps N 1 W_nat Q_denom) 1 (N : ℚ)) := rfl
  rw [hbis_eq]
  rcases hres.2 with heq | hbd
  · have hQposQ : (0 : ℚ) < 1 / (Q_denom : ℚ) := by positivity
    linarith
  · -- Show W_nat * ((N - 1) / 2^steps) < 1 / Q_denom!
    set S := ellipsoidSteps N 1 W_nat Q_denom
    set M := 4 * 1 * N * (2 * W_nat + 1) * Q_denom + 2
    have hS_ge : Nat.log2 M + 2 ≤ S := by
      unfold S ellipsoidSteps; dsimp only [M]; omega
    have h2S : M < 2 ^ S := by
      have h1 : M < 2 ^ (Nat.log2 M + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have h2 : 2 ^ (Nat.log2 M + 1) ≤ 2 ^ S := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2SQ : (M : ℚ) < (2 : ℚ) ^ S := by exact_mod_cast h2S
    have hQposQ : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQpos
    have h2S_pos : (0 : ℚ) < (2 : ℚ) ^ S := by positivity
    have hsmall : (W_nat : ℚ) * (((N : ℚ) - 1) / (2 : ℚ) ^ S) < 1 / (Q_denom : ℚ) := by
      rw [mul_div_assoc', div_lt_div_iff₀ h2S_pos hQposQ, one_mul]
      have hMQ_nat : W_nat * N * Q_denom < M := by
        dsimp only [M]
        have h1 : W_nat ≤ 4 * 1 * (2 * W_nat + 1) := by omega
        have h2 : W_nat * N ≤ 4 * 1 * (2 * W_nat + 1) * N := Nat.mul_le_mul_right N h1
        have h3 : W_nat * N * Q_denom ≤ 4 * 1 * (2 * W_nat + 1) * N * Q_denom := Nat.mul_le_mul_right Q_denom h2
        have h4 : 4 * 1 * (2 * W_nat + 1) * N * Q_denom = 4 * 1 * N * (2 * W_nat + 1) * Q_denom := by ring
        omega
      have hMQ_Q : ((W_nat * N * Q_denom : ℕ) : ℚ) < (M : ℚ) := Nat.cast_lt.mpr hMQ_nat
      have hsub_le : (W_nat : ℚ) * ((N : ℚ) - 1) * (Q_denom : ℚ) ≤ ((W_nat * N * Q_denom : ℕ) : ℚ) := by
        push_cast
        have hWQ : (0 : ℚ) ≤ (W_nat : ℚ) * (Q_denom : ℚ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hrew : (W_nat : ℚ) * ((N : ℚ) - 1) * (Q_denom : ℚ) =
            (W_nat : ℚ) * (N : ℚ) * (Q_denom : ℚ) - (W_nat : ℚ) * (Q_denom : ℚ) := by ring
        linarith
      linarith
    linarith

/-- Helper: `ellipsoidMinimize.loop` always stays in `[1, N]^d` and never worsens `vB`. -/
theorem ellipsoidMinimize_loop_mono {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ) :
    ∀ (k : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (uB : Fin d → ℚ) (vB : ℚ),
      (∀ i, 1 ≤ uB i ∧ uB i ≤ (N : ℚ)) → vB = PhiQ w τ uB →
      let u := ellipsoidMinimize.loop st k c A uB vB
      (∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) ∧ PhiQ w τ u ≤ vB := by
  intro k
  induction k with
  | zero =>
    intro _ _ uB vB huB hvB
    simp only [ellipsoidMinimize.loop]
    exact ⟨huB, by linarith⟩
  | succ k' ih =>
    intro c A uB vB huB hvB
    rw [ellipsoidMinimize.loop]; dsimp only
    cases hsep : boxSepOracle N c with
    | some g => exact ih _ _ uB vB huB hvB
    | none =>
      have hc_in := (boxSepOracle_spec N c).1 hsep
      have hval := (evalPhiAndSubgrad_spec st w τ hrep c).1
      set val := (evalPhiAndSubgrad st c).1
      set g := (evalPhiAndSubgrad st c).2
      have hpair : (if val < vB then (c, val) else (uB, vB)) =
          (if val < vB then c else uB, if val < vB then val else vB) := by
        split_ifs <;> rfl
      rw [hpair]; dsimp only
      set uB1 := if val < vB then c else uB
      set vB1 := if val < vB then val else vB
      have huB1 : ∀ i, 1 ≤ uB1 i ∧ uB1 i ≤ (N : ℚ) := by
        dsimp only [uB1]; split_ifs; exact hc_in; exact huB
      have hvB1 : vB1 = PhiQ w τ uB1 := by
        dsimp only [uB1, vB1]; split_ifs; exact hval; exact hvB
      have hvB1_le : vB1 ≤ vB := by
        dsimp only [vB1]; split_ifs with hlt; exact le_of_lt hlt; exact le_refl _
      by_cases hg0 : g = 0
      · rw [if_pos hg0]; exact ⟨huB1, by linarith⟩
      · rw [if_neg hg0]
        have ⟨h1, h2⟩ := ih (ellipsoidStep c A g).1 (ellipsoidStep c A g).2 uB1 vB1 huB1 hvB1
        exact ⟨h1, le_trans h2 hvB1_le⟩

/-- Helper: Multi-dimensional Ellipsoid correctness (`d ≥ 2`). -/
theorem ellipsoidMinimize_eps {N d D : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (hw : ∀ B, 0 ≤ w B) (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hW : ∑ B : Bettor N d D, w B ≤ (W_nat : ℚ))
    (xStar : Fin d → ℕ) (hxStar : InGrid N d xStar)
    (hmin : ∀ y : Fin d → ℕ, InGrid N d y → PhiQ w τ (gridToQ xStar) ≤ PhiQ w τ (gridToQ y)) :
    let u := ellipsoidMinimize st (ellipsoidSteps N d W_nat Q_denom)
    (∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) ∧
    PhiQ w τ u < PhiQ w τ (gridToQ xStar) + 1 / (Q_denom : ℚ) := by
  -- Step 1: Handle trivial N = 1 case (c0 = 1 = xStar immediately!)
  by_cases hN1 : N = 1
  · subst hN1
    have hc0 : ∀ i : Fin d, (1 : ℚ) ≤ (((1 : ℕ) : ℚ) + 1) / 2 ∧ (((1 : ℕ) : ℚ) + 1) / 2 ≤ ((1 : ℕ) : ℚ) :=
      fun _ => by norm_num
    have hres := ellipsoidMinimize_loop_mono st w τ hrep (ellipsoidSteps 1 d W_nat Q_denom)
      (fun _ => (((1 : ℕ) : ℚ) + 1) / 2) (((d : ℚ) * ((1 : ℕ) : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ))
      (fun _ => (((1 : ℕ) : ℚ) + 1) / 2) (evalPhiAndSubgrad st (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)).1
      hc0 (evalPhiAndSubgrad_spec st w τ hrep _).1
    have hmin_eq : ellipsoidMinimize st (ellipsoidSteps 1 d W_nat Q_denom) =
        ellipsoidMinimize.loop st (ellipsoidSteps 1 d W_nat Q_denom)
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2) (((d : ℚ) * ((1 : ℕ) : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ))
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2) (evalPhiAndSubgrad st (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)).1 := rfl
    have hbox_eq : ellipsoidMinimize st (ellipsoidSteps 1 d W_nat Q_denom) = gridToQ xStar := by
      rw [hmin_eq]
      funext i
      have h1 := hres.1 i
      have ⟨h2, h3⟩ := hxStar i
      have : xStar i = 1 := by omega
      simp only [gridToQ, this, Nat.cast_one]
      have h1' : (1 : ℚ) ≤ ellipsoidMinimize.loop st (ellipsoidSteps 1 d W_nat Q_denom)
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)
          (((d : ℚ) * ((1 : ℕ) : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ))
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)
          (evalPhiAndSubgrad st (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)).1 i ∧
          ellipsoidMinimize.loop st (ellipsoidSteps 1 d W_nat Q_denom)
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)
          (((d : ℚ) * ((1 : ℕ) : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ))
          (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)
          (evalPhiAndSubgrad st (fun _ => (((1 : ℕ) : ℚ) + 1) / 2)).1 i ≤ 1 := by
        simpa [Nat.cast_one] using h1
      linarith [h1'.1, h1'.2]
    refine ⟨by rw [hmin_eq]; exact hres.1, ?_⟩
    rw [hbox_eq]
    have : (0 : ℚ) < 1 / (Q_denom : ℚ) := by positivity
    linarith
  -- Step 2: General case N ≥ 2 and d ≥ 2!
  have hN2 : 2 ≤ N := by omega
  set S := ellipsoidSteps N d W_nat Q_denom
  set ε : ℚ := 1 / (Q_denom : ℚ)
  have hε_pos : 0 < ε := by positivity
  set δ : ℚ := 1 / (2 * ((2 * W_nat + 1 : ℕ) : ℚ) * (Q_denom : ℚ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]; rw [div_le_one (by positivity)]
    have hQ1 : (1 : ℚ) ≤ (Q_denom : ℚ) := Nat.one_le_cast.mpr hQpos
    have hW1 : (1 : ℚ) ≤ ((2 * W_nat + 1 : ℕ) : ℚ) := Nat.one_le_cast.mpr (by omega)
    nlinarith
  -- Define shrunken box S_δ ⊆ [1, N]^d of side length δ around xStar
  let boxLo : Fin d → ℚ := fun i =>
    if (xStar i : ℚ) + δ ≤ (N : ℚ) then (xStar i : ℚ) else (N : ℚ) - δ
  have hbox_in : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
      (∀ i, 1 ≤ y i ∧ y i ≤ (N : ℚ)) ∧ ∀ i, |y i - (xStar i : ℚ)| ≤ δ := by
    intro y hy
    have hN2Q : (2 : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hN2
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have ⟨h1, h2⟩ := hxStar i
      have hx1 : (1 : ℚ) ≤ (xStar i : ℚ) := Nat.one_le_cast.mpr h1
      have hxN : (xStar i : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr h2
      have ⟨hy1, hy2⟩ := hy i
      dsimp only [boxLo] at hy1 hy2
      split_ifs at hy1 hy2 <;> constructor <;> linarith
    · have ⟨_, h2⟩ := hxStar i
      have hxN : (xStar i : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr h2
      have ⟨hy1, hy2⟩ := hy i
      dsimp only [boxLo] at hy1 hy2
      rw [abs_le]
      split_ifs at hy1 hy2 <;> constructor <;> linarith
  -- Every y ∈ S_δ has PhiQ w τ y < PhiQ w τ (gridToQ xStar) + ε!
  have hbox_phi : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
      PhiQ w τ y < PhiQ w τ (gridToQ xStar) + ε := by
    intro y hy
    have ⟨_, hdist⟩ := hbox_in y hy
    have hlip := PhiQ_lipschitz w τ hw (W_nat : ℚ) hW y (gridToQ xStar) δ (le_of_lt hδ_pos) hdist
    have hWδ : (W_nat : ℚ) * δ < ε := by
      dsimp only [δ, ε]
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr hQpos), one_mul]
      have hQposQ : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQpos
      push_cast
      nlinarith
    linarith
  -- Step 3: Loop invariant tracking (c, A, Ainv, uBest, vBest)
  -- Either we hit a feasible point with Phi < Phi(xStar) + ε, OR S_δ stays inside E_k and det shrinks!
  have hloop : ∀ (k : ℕ) (c : Fin d → ℚ) (A Ainv : Matrix (Fin d) (Fin d) ℚ)
      (uB : Fin d → ℚ) (vB : ℚ),
      SymPosDef A → Ainv.transpose = Ainv → A * Ainv = 1 →
      (∀ i, 1 ≤ uB i ∧ uB i ≤ (N : ℚ)) → vB = PhiQ w τ uB →
      (∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
        dotProduct (y - c) (Ainv.mulVec (y - c)) ≤ 1) →
      let u := ellipsoidMinimize.loop st k c A uB vB
      (∀ i, 1 ≤ u i ∧ u i ≤ (N : ℚ)) ∧
      (PhiQ w τ u < PhiQ w τ (gridToQ xStar) + ε ∨
        ∃ (cF : Fin d → ℚ) (AF AinvF : Matrix (Fin d) (Fin d) ℚ),
          SymPosDef AF ∧ AinvF.transpose = AinvF ∧ AF * AinvF = 1 ∧
          (AF.det : ℝ) ≤ Real.exp (- (k : ℝ) / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) ∧
          (∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
            dotProduct (y - cF) (AinvF.mulVec (y - cF)) ≤ 1)) := by
    intro k
    induction k with
    | zero =>
      intro c A Ainv uB vB hA hAinv_s hinv huB hvB hcont
      rw [ellipsoidMinimize.loop]
      refine ⟨huB, Or.inr ⟨c, A, Ainv, hA, hAinv_s, hinv, by simp, hcont⟩⟩
    | succ k' ih =>
      intro c A Ainv uB vB hA hAinv_s hinv huB hvB hcont
      rw [ellipsoidMinimize.loop]; dsimp only
      have hdet_pos : (0 : ℝ) < (A.det : ℝ) := Rat.cast_pos.mpr (spd_det_le_prod_diag A hA).1
      cases hsep : boxSepOracle N c with
      | some g =>
        have ⟨hg_ne, hg_cut⟩ := (boxSepOracle_spec N c).2 g hsep
        have hstep := ellipsoidStep_spec hd c A Ainv hA hAinv_s hinv g hg_ne
        set r := ellipsoidStep c A g
        set Ainv' := ellipsoidStepInv Ainv g (dotProduct g (A.mulVec g))
        have hcont' : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
            dotProduct (y - r.1) (Ainv'.mulVec (y - r.1)) ≤ 1 := fun y hy =>
          hstep.2.2.2.2.2 y (hcont y hy) (hg_cut y (hbox_in y hy).1)
        have hih := ih r.1 r.2 Ainv' uB vB hstep.2.2.1 hstep.2.1 hstep.1 huB hvB hcont'
        refine ⟨hih.1, ?_⟩
        rcases hih.2 with hgood | ⟨cF, AF, AinvF, hAF, hAFs, hAFinv, hdetF, hcontF⟩
        · exact Or.inl hgood
        · refine Or.inr ⟨cF, AF, AinvF, hAF, hAFs, hAFinv, ?_, hcontF⟩
          have hdet_r : (r.2.det : ℝ) ≤ Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
            have h1 : (r.2.det : ℝ) = (((ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) : ℚ) : ℝ) * (A.det : ℝ) := by
              rw [hstep.2.2.2.2.1]; push_cast; ring
            rw [h1]
            exact mul_le_mul_of_nonneg_right (ellipsoid_det_shrink_factor hd) (le_of_lt hdet_pos)
          calc (AF.det : ℝ)
              ≤ Real.exp (- (k' : ℝ) / (4 * ((d : ℝ) + 1))) * (r.2.det : ℝ) := hdetF
            _ ≤ Real.exp (- (k' : ℝ) / (4 * ((d : ℝ) + 1))) *
                (Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ)) :=
              mul_le_mul_of_nonneg_left hdet_r (le_of_lt (Real.exp_pos _))
            _ = Real.exp (- ((k' + 1 : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
      | none =>
        have hc_in := (boxSepOracle_spec N c).1 hsep
        have ⟨hval, hsub⟩ := evalPhiAndSubgrad_spec st w τ hrep c
        set val := (evalPhiAndSubgrad st c).1
        set g := (evalPhiAndSubgrad st c).2
        set uB1 := if val < vB then c else uB
        set vB1 := if val < vB then val else vB
        have huB1 : ∀ i, 1 ≤ uB1 i ∧ uB1 i ≤ (N : ℚ) := by
          dsimp only [uB1]; split_ifs; exact hc_in; exact huB
        have hvB1 : vB1 = PhiQ w τ uB1 := by
          dsimp only [uB1, vB1]; split_ifs; exact hval; exact hvB
        have hvB1_le_c : PhiQ w τ uB1 ≤ PhiQ w τ c := by
          dsimp only [uB1]; split_ifs with hlt
          · exact le_refl _
          · rw [hval, hvB] at hlt; exact not_lt.mp hlt
        have hpair : (if val < vB then (c, val) else (uB, vB)) = (uB1, vB1) := by
          dsimp only [uB1, vB1]; split_ifs <;> rfl
        rw [hpair]; dsimp only
        by_cases hg0 : g = 0
        · -- Subgradient is 0 => c is an exact global minimizer!
          rw [if_pos hg0]
          refine ⟨huB1, Or.inl ?_⟩
          have h1 := hsub (gridToQ xStar)
          rw [hval] at h1
          have hdot0 : ∑ i : Fin d, g i * (gridToQ xStar i - c i) = 0 := by
            simp [hg0]
          rw [hdot0, add_zero] at h1
          linarith
        · rw [if_neg hg0]
          -- If Phi(c) < Phi(xStar) + ε, then uB1 ALREADY has Phi(uB1) < Phi(xStar) + ε, and the loop only improves vB!
          by_cases hc_good : PhiQ w τ c < PhiQ w τ (gridToQ xStar) + ε
          · have hm := ellipsoidMinimize_loop_mono st w τ hrep k' (ellipsoidStep c A g).1 (ellipsoidStep c A g).2 uB1 vB1 huB1 hvB1
            have hvB1_lt : vB1 < PhiQ w τ (gridToQ xStar) + ε := by
              rw [hvB1]; exact lt_of_le_of_lt hvB1_le_c hc_good
            exact ⟨hm.1, Or.inl (lt_of_le_of_lt hm.2 hvB1_lt)⟩
          · -- Otherwise Phi(c) ≥ Phi(xStar) + ε > Phi(y) for every y ∈ S_δ, so g · (y - c) < 0!
            have hcut_box : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
                dotProduct g (y - c) ≤ 0 := by
              intro y hy
              have h1 := hsub y
              rw [hval] at h1
              have h2 := hbox_phi y hy
              have hdot : dotProduct g (y - c) = ∑ i : Fin d, g i * (y i - c i) := rfl
              linarith
            have hstep := ellipsoidStep_spec hd c A Ainv hA hAinv_s hinv g hg0
            set r := ellipsoidStep c A g
            set Ainv' := ellipsoidStepInv Ainv g (dotProduct g (A.mulVec g))
            have hcont' : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
                dotProduct (y - r.1) (Ainv'.mulVec (y - r.1)) ≤ 1 := fun y hy =>
              hstep.2.2.2.2.2 y (hcont y hy) (hcut_box y hy)
            have hih := ih r.1 r.2 Ainv' uB1 vB1 hstep.2.2.1 hstep.2.1 hstep.1 huB1 hvB1 hcont'
            refine ⟨hih.1, ?_⟩
            rcases hih.2 with hgood | ⟨cF, AF, AinvF, hAF, hAFs, hAFinv, hdetF, hcontF⟩
            · exact Or.inl hgood
            · refine Or.inr ⟨cF, AF, AinvF, hAF, hAFs, hAFinv, ?_, hcontF⟩
              have hdet_r : (r.2.det : ℝ) ≤ Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
                have h1 : (r.2.det : ℝ) = (((ellipGamma d) ^ d * (((d : ℚ) - 1) / ((d : ℚ) + 1)) : ℚ) : ℝ) * (A.det : ℝ) := by
                  rw [hstep.2.2.2.2.1]; push_cast; ring
                rw [h1]
                exact mul_le_mul_of_nonneg_right (ellipsoid_det_shrink_factor hd) (le_of_lt hdet_pos)
              calc (AF.det : ℝ)
                  ≤ Real.exp (- (k' : ℝ) / (4 * ((d : ℝ) + 1))) * (r.2.det : ℝ) := hdetF
                _ ≤ Real.exp (- (k' : ℝ) / (4 * ((d : ℝ) + 1))) *
                    (Real.exp (- 1 / (4 * ((d : ℝ) + 1))) * (A.det : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdet_r (le_of_lt (Real.exp_pos _))
                _ = Real.exp (- ((k' + 1 : ℕ) : ℝ) / (4 * ((d : ℝ) + 1))) * (A.det : ℝ) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  -- Step 4: Initialize at c0 = (N+1)/2, A0 = R0^2 * I, Ainv0 = (1/R0^2) * I
  let c0 : Fin d → ℚ := fun _ => ((N : ℚ) + 1) / 2
  let R0 : ℚ := (d : ℚ) * (N : ℚ)
  have hR0_pos : 0 < R0 := by dsimp only [R0]; positivity
  let A0 : Matrix (Fin d) (Fin d) ℚ := (R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)
  let Ainv0 : Matrix (Fin d) (Fin d) ℚ := (1 / R0 ^ 2) • (1 : Matrix (Fin d) (Fin d) ℚ)
  have hA0_spd : SymPosDef A0 := by
    refine ⟨by simp [A0], fun v hv => ?_⟩
    simp only [A0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    have hvv : 0 < dotProduct v v := by
      have hex : ∃ i : Fin d, v i ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      have h1 : 0 < v i0 * v i0 := mul_self_pos.mpr hi0
      have h2 := Finset.single_le_sum (f := fun i : Fin d => v i * v i)
        (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i0)
      unfold dotProduct; linarith
    exact mul_pos (sq_pos_of_pos hR0_pos) hvv
  have hAinv0_sym : Ainv0.transpose = Ainv0 := by simp [Ainv0]
  have hA0_inv : A0 * Ainv0 = 1 := by
    simp only [A0, Ainv0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    have hne : R0 ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hR0_pos)
    rw [one_div_mul_cancel hne, one_smul]
  have hc0_in : ∀ i : Fin d, 1 ≤ c0 i ∧ c0 i ≤ (N : ℚ) := fun _ => by
    have : (1 : ℚ) ≤ (N : ℚ) := Nat.one_le_cast.mpr hN
    dsimp only [c0]; constructor <;> linarith
  have hcont0 : ∀ y : Fin d → ℚ, (∀ i, boxLo i ≤ y i ∧ y i ≤ boxLo i + δ) →
      dotProduct (y - c0) (Ainv0.mulVec (y - c0)) ≤ 1 := by
    intro y hy
    have ⟨hy_in, _⟩ := hbox_in y hy
    simp only [Ainv0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [one_div_mul_eq_div, div_le_one (sq_pos_of_pos hR0_pos)]
    have hterm : ∀ i : Fin d, (y i - c0 i) * (y i - c0 i) ≤ (N : ℚ) ^ 2 := fun i => by
      have ⟨h1, h2⟩ := hy_in i
      have hN1Q : (1 : ℚ) ≤ (N : ℚ) := Nat.one_le_cast.mpr hN
      dsimp only [c0]
      nlinarith
    calc dotProduct (y - c0) (y - c0)
        ≤ ∑ _i : Fin d, (N : ℚ) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
      _ = (d : ℚ) * (N : ℚ) ^ 2 := by simp
      _ ≤ R0 ^ 2 := by
        dsimp only [R0]
        have hdQ : (2 : ℚ) ≤ (d : ℚ) := Nat.cast_le.mpr hd
        nlinarith [sq_nonneg (N : ℚ)]
  have hres := hloop S c0 A0 Ainv0 c0 (evalPhiAndSubgrad st c0).1
    hA0_spd hAinv0_sym hA0_inv hc0_in (evalPhiAndSubgrad_spec st w τ hrep c0).1 hcont0
  refine ⟨hres.1, ?_⟩
  rcases hres.2 with hgood | ⟨cF, AF, AinvF, hAF, hAFs, hAFinv, hdetF, hcontF⟩
  · exact hgood
  · -- Contradiction from Hadamard's inequality on AinvF vs exponential determinant shrinkage!
    exfalso
    -- 1. Show AinvF is SPD
    have hAinvF_L : AinvF * AF = 1 := by
      have := congrArg Matrix.transpose hAFinv
      rw [Matrix.transpose_mul, hAF.symm, hAFs, Matrix.transpose_one] at this; exact this
    have hAinvF_spd : SymPosDef AinvF := by
      refine ⟨hAFs, fun v hv => ?_⟩
      let u := AinvF.mulVec v
      have hu : u ≠ 0 := fun h0 => hv (by
        have := congrArg AF.mulVec h0
        rw [Matrix.mulVec_zero] at this
        dsimp only [u] at this
        rw [Matrix.mulVec_mulVec, hAFinv, Matrix.one_mulVec] at this; exact this)
      have heq : dotProduct v (AinvF.mulVec v) = dotProduct u (AF.mulVec u) := by
        dsimp only [u]; rw [Matrix.mulVec_mulVec, hAFinv, Matrix.one_mulVec, dotProduct_comm]
      rw [heq]; exact hAF.pos u hu
    -- 2. For every i : Fin d, AinvF i i ≤ 4 / δ^2 (using midpoint ± (δ/2) e_i ∈ S_δ ⊆ E_F!)
    have hdiag_le : ∀ i : Fin d, AinvF i i ≤ 4 / δ ^ 2 := by
      intro i
      let pPlus : Fin d → ℚ := fun j => boxLo j + δ / 2 + (if j = i then δ / 2 else 0)
      let pMinus : Fin d → ℚ := fun j => boxLo j + δ / 2 - (if j = i then δ / 2 else 0)
      have hpP : dotProduct (pPlus - cF) (AinvF.mulVec (pPlus - cF)) ≤ 1 :=
        hcontF pPlus (fun j => by dsimp only [pPlus]; split_ifs <;> constructor <;> linarith)
      have hpM : dotProduct (pMinus - cF) (AinvF.mulVec (pMinus - cF)) ≤ 1 :=
        hcontF pMinus (fun j => by dsimp only [pMinus]; split_ifs <;> constructor <;> linarith)
      let u := pPlus - cF
      let v := pMinus - cF
      have hdiff_uv : u - v = fun j => if j = i then δ else 0 := by
        funext j; simp only [Pi.sub_apply, u, v, pPlus, pMinus]; split_ifs <;> ring
      -- By parallelogram law: (u - v)^T AinvF (u - v) + (u + v)^T AinvF (u + v) = 2 u^T AinvF u + 2 v^T AinvF v ≤ 4!
      have hpara : dotProduct (u - v) (AinvF.mulVec (u - v)) + dotProduct (u + v) (AinvF.mulVec (u + v)) =
          2 * dotProduct u (AinvF.mulVec u) + 2 * dotProduct v (AinvF.mulVec v) := by
        have hsym_uv : dotProduct v (AinvF.mulVec u) = dotProduct u (AinvF.mulVec v) := by
          rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hAFs, dotProduct_comm]
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, sub_dotProduct, add_dotProduct,
            dotProduct_sub, dotProduct_sub, dotProduct_add, dotProduct_add, hsym_uv]
        ring
      have hnn_sum : 0 ≤ dotProduct (u + v) (AinvF.mulVec (u + v)) := hAinvF_spd.nonneg (u + v)
      have hle4 : dotProduct (u - v) (AinvF.mulVec (u - v)) ≤ 4 := by linarith
      have heval_uv : dotProduct (u - v) (AinvF.mulVec (u - v)) = δ ^ 2 * AinvF i i := by
        rw [hdiff_uv]
        simp only [dotProduct, mulVec]
        have h1 : ∀ j : Fin d, (∑ k : Fin d, AinvF j k * (if k = i then δ else 0)) = AinvF j i * δ := by
          intro j
          have : ∑ k : Fin d, AinvF j k * (if k = i then δ else 0) =
              ∑ k : Fin d, if k = i then AinvF j k * δ else 0 :=
            Finset.sum_congr rfl (fun k _ => by split_ifs <;> ring)
          rw [this, Finset.sum_ite_eq']; simp
        simp_rw [h1]
        have h2 : ∑ j : Fin d, (if j = i then δ else 0) * (AinvF j i * δ) =
            ∑ j : Fin d, if j = i then δ ^ 2 * AinvF j i else 0 :=
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> ring)
        rw [h2, Finset.sum_ite_eq']; simp
      rw [heval_uv] at hle4
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      linarith
    -- 3. By Hadamard's inequality, AinvF.det ≤ (4 / δ^2)^d, so AF.det ≥ (δ^2 / 4)^d!
    have ⟨hAinvF_pos, hAinvF_had⟩ := spd_det_le_prod_diag AinvF hAinvF_spd
    have hprod_diag : ∏ i : Fin d, AinvF i i ≤ (4 / δ ^ 2) ^ d := by
      have hle : ∀ (s : Finset (Fin d)), ∏ i ∈ s, AinvF i i ≤ ∏ _i ∈ s, (4 / δ ^ 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          have hnn : 0 ≤ ∏ i ∈ s, AinvF i i := Finset.prod_nonneg (fun i _ => le_of_lt (hAinvF_spd.diag_pos i))
          exact mul_le_mul (hdiag_le x) ih hnn (by positivity)
      calc ∏ i : Fin d, AinvF i i ≤ ∏ _i : Fin d, (4 / δ ^ 2) := hle Finset.univ
        _ = (4 / δ ^ 2) ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdet_prod : AF.det * AinvF.det = 1 := by
      rw [← Matrix.det_mul, hAFinv, Matrix.det_one]
    have hAF_ge : (δ ^ 2 / 4 : ℝ) ^ d ≤ (AF.det : ℝ) := by
      have h1 : (AinvF.det : ℝ) ≤ (4 / (δ : ℝ) ^ 2) ^ d := by
        have := le_trans hAinvF_had hprod_diag
        have hcast : ((AinvF.det : ℚ) : ℝ) ≤ (((4 / δ ^ 2) ^ d : ℚ) : ℝ) := Rat.cast_le.mpr this
        have hrhs : (((4 / δ ^ 2) ^ d : ℚ) : ℝ) = (4 / (δ : ℝ) ^ 2) ^ d := by push_cast; rfl
        rwa [hrhs] at hcast
      have hdet_prodR : (AF.det : ℝ) * (AinvF.det : ℝ) = 1 := by exact_mod_cast hdet_prod
      have hAF_posR : (0 : ℝ) < (AF.det : ℝ) := Rat.cast_pos.mpr (spd_det_le_prod_diag AF hAF).1
      have hAinv_posR : (0 : ℝ) < (AinvF.det : ℝ) := Rat.cast_pos.mpr hAinvF_pos
      have hmul : (δ ^ 2 / 4 : ℝ) ^ d * (4 / (δ : ℝ) ^ 2) ^ d = 1 := by
        rw [← mul_pow]
        have hδne : (δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (ne_of_gt hδ_pos)
        have : (δ : ℝ) ^ 2 / 4 * (4 / (δ : ℝ) ^ 2) = 1 := by field_simp
        rw [this, one_pow]
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hAF_posR)]
    -- 4. Meanwhile, A0.det = (R0^2)^d and exp(-S / (4*(d+1))) * (R0^2)^d < (δ^2 / 4)^d!
    have hA0_det : (A0.det : ℝ) = ((R0 : ℝ) ^ 2) ^ d := by
      have h1 : A0.det = (R0 ^ 2) ^ d := by
        simp [A0, Matrix.det_smul]
      rw [h1]; push_cast; rfl
    rw [hA0_det] at hdetF
    -- Show exp(-S / (4*(d+1))) * (R0^2)^d < (δ^2 / 4)^d, i.e., (2*R0/δ)^(2d) < exp(S / (4*(d+1)))!
    set M := 4 * d * N * (2 * W_nat + 1) * Q_denom + 2
    have hratio : 2 * (R0 : ℝ) / (δ : ℝ) ≤ (M : ℝ) := by
      dsimp only [R0, δ, M]
      push_cast
      have h1 : 2 * ((d : ℝ) * (N : ℝ)) / (1 / (2 * (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ))) =
          4 * (d : ℝ) * (N : ℝ) * (2 * (W_nat : ℝ) + 1) * (Q_denom : ℝ) := by
        have hQne : (Q_denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQpos)
        have hWne : 2 * (W_nat : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      linarith
    have hM_lt_2 : (M : ℝ) < (2 : ℝ) ^ (Nat.log2 M + 1) := by
      have h1 : M < 2 ^ (Nat.log2 M + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      exact_mod_cast h1
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hM_lt_exp : (M : ℝ) < Real.exp ((Nat.log2 M + 1 : ℕ) : ℝ) := by
      calc (M : ℝ) < (2 : ℝ) ^ (Nat.log2 M + 1) := hM_lt_2
        _ ≤ (Real.exp 1) ^ (Nat.log2 M + 1) := pow_le_pow_left₀ (by norm_num) h2_le_exp _
        _ = Real.exp ((Nat.log2 M + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have hpow_lt : ((2 * (R0 : ℝ) / (δ : ℝ)) ^ 2) ^ d < Real.exp ((S : ℝ) / (4 * ((d : ℝ) + 1))) := by
      have hpos_r : 0 ≤ 2 * (R0 : ℝ) / (δ : ℝ) := by positivity
      have h1 : (2 * (R0 : ℝ) / (δ : ℝ)) ^ (2 * d) < (Real.exp ((Nat.log2 M + 1 : ℕ) : ℝ)) ^ (2 * d) :=
        pow_lt_pow_left₀ (lt_of_le_of_lt hratio hM_lt_exp) hpos_r (by omega)
      rw [pow_mul] at h1
      rw [← Real.exp_nat_mul] at h1
      have hexp_le : ((2 * d : ℕ) : ℝ) * ((Nat.log2 M + 1 : ℕ) : ℝ) ≤ (S : ℝ) / (4 * ((d : ℝ) + 1)) := by
        have hS_eq : S = 8 * (d + 1) * d * (Nat.log2 M + 2) := rfl
        rw [hS_eq]
        have hd1_pos : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
        rw [le_div_iff₀ hd1_pos]
        push_cast; nlinarith
      exact lt_of_lt_of_le h1 (Real.exp_le_exp.mpr hexp_le)
    have hcontra : Real.exp (- (S : ℝ) / (4 * ((d : ℝ) + 1))) * ((R0 : ℝ) ^ 2) ^ d < ((δ : ℝ) ^ 2 / 4) ^ d := by
      have hδposR : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos
      have hfac : ((R0 : ℝ) ^ 2) ^ d = ((2 * (R0 : ℝ) / (δ : ℝ)) ^ 2) ^ d * ((δ : ℝ) ^ 2 / 4) ^ d := by
        rw [← mul_pow]
        congr 1
        have hδne : (δ : ℝ) ≠ 0 := ne_of_gt hδposR
        field_simp; ring
      rw [hfac, ← mul_assoc]
      have hprod_lt : Real.exp (- (S : ℝ) / (4 * ((d : ℝ) + 1))) * ((2 * (R0 : ℝ) / (δ : ℝ)) ^ 2) ^ d < 1 := by
        have hneg : - (S : ℝ) / (4 * ((d : ℝ) + 1)) = - ((S : ℝ) / (4 * ((d : ℝ) + 1))) := by ring
        rw [hneg, Real.exp_neg]
        have h := mul_lt_mul_of_pos_left hpow_lt (inv_pos.mpr (Real.exp_pos ((S : ℝ) / (4 * ((d : ℝ) + 1)))))
        rwa [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))] at h
      have hpos_d : (0 : ℝ) < ((δ : ℝ) ^ 2 / 4) ^ d := by positivity
      nlinarith
    linarith

/-- **Fearnley Lemma 3.8 (`ellipsoidBalOracle_spec`)**:
For any `0 < d`, `1 ≤ N`, and any `CompressedState` representing `(w, τ)` with nonnegative
weights bounded in sum by `W_nat` and common denominator `Q_denom > 0`, `ellipsoidBalOracle`
returns a grid point `x ∈ G_{N, d}` that is **EXACTLY BALANCED** (`IsBalanced w τ x`)! -/
theorem ellipsoidBalOracle_spec {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (hrep : st.Represents w τ)
    (hw : ∀ B, 0 ≤ w B) (hτ : ∀ B, 1 ≤ τ B) (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (hW : ∑ B : Bettor N d D, w B ≤ (W_nat : ℚ))
    (hdenom : ∀ B : Bettor N d D, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :
    InGrid N d (ellipsoidBalOracle st W_nat Q_denom) ∧
    IsBalanced w τ (ellipsoidBalOracle st W_nat Q_denom) := by
  -- Every finite non-empty grid G_{N, d} has a minimizer xStar of PhiQ!
  let gridFinset : Finset (Fin d → ℕ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 N)
  have hgrid_ne : gridFinset.Nonempty := ⟨fun _ => 1, Fintype.mem_piFinset.mpr (fun _ => Finset.mem_Icc.mpr ⟨le_refl 1, hN⟩)⟩
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := Finset.exists_min_image gridFinset (fun y => PhiQ w τ (gridToQ y)) hgrid_ne
  have hxStar_grid : InGrid N d xStar := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxStar_mem i)
  have hmin : ∀ y : Fin d → ℕ, InGrid N d y → PhiQ w τ (gridToQ xStar) ≤ PhiQ w τ (gridToQ y) :=
    fun y hy => hxStar_min y (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hy i)))
  -- Case split on d = 1 vs d ≥ 2
  rcases d with _ | _ | k
  · omega
  · have ⟨hu_in, hu_eps⟩ := bisect1D_eps hN st w τ hrep hw W_nat Q_denom hQpos hW xStar hxStar_grid hmin
    unfold ellipsoidBalOracle
    dsimp only
    have hx_grid := bestRoundedGrid_inGrid hN st _ hu_in
    have hx_le := bestRoundedGrid_le_PhiQ hN st w τ hrep hw _ hu_in
    refine ⟨hx_grid, exact_grid_minimizer_of_eps hN w τ hw hτ Q_denom hQpos hdenom _ hx_grid ?_⟩
    intro y hy
    have := hmin y hy
    linarith
  · have ⟨hu_in, hu_eps⟩ := ellipsoidMinimize_eps (by omega) hN st w τ hrep hw W_nat Q_denom hQpos hW xStar hxStar_grid hmin
    unfold ellipsoidBalOracle
    dsimp only
    have hx_grid := bestRoundedGrid_inGrid hN st _ hu_in
    have hx_le := bestRoundedGrid_le_PhiQ hN st w τ hrep hw _ hu_in
    refine ⟨hx_grid, exact_grid_minimizer_of_eps hN w τ hw hτ Q_denom hQpos hdenom _ hx_grid ?_⟩
    intro y hy
    have := hmin y hy
    linarith

end Fearnley
end EntropyGames
