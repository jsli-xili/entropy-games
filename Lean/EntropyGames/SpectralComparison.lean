import EntropyGames.MatrixResidual
import EntropyGames.Reachability
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

noncomputable def cutHeight (W δ : ℝ) : ℝ :=
  2 * δ * Real.log (4 * W / δ)

noncomputable def spectralError (n : ℕ) (B W δ : ℝ) : ℝ :=
  2 * (n : ℝ) * δ * (B + Real.log (4 * W / δ) + 2)

theorem cutLog_nonneg (W δ : ℝ) (hW : 1 ≤ W)
    (hd : 0 < δ) (hd' : δ ≤ 1 / 4) :
    0 ≤ Real.log (4 * W / δ) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ hd).mpr
  linarith

theorem discardedMass {I : Type*} [Fintype I] [DecidableEq I] (M : I → I → ℕ)
    (x : I → ℝ) (W δ : ℝ) (hW : 1 ≤ W) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (S : Finset I) (a : I) (hm : (∑ j : I, (M a j : ℝ)) ≤ W)
    (hcut : ∀ b, b ∉ S → 0 < M a b → x b < x a - cutHeight W δ) :
    (∑ b ∈ Finset.univ \ S, tiltedEntry M x δ a b) ≤ δ / 4 := by
  classical
  let L := Real.log (4 * W / δ)
  have hL : 0 ≤ L := cutLog_nonneg W δ hW hd hd'
  have hpoint : ∀ b ∈ Finset.univ \ S,
      tiltedEntry M x δ a b ≤ (M a b : ℝ) * Real.exp (-L) := by
    intro b hb
    by_cases hz : M a b = 0
    · simp [tiltedEntry, hz]
    have hb' : b ∉ S := (Finset.mem_sdiff.mp hb).2
    have hbad := hcut b hb' (Nat.pos_of_ne_zero hz)
    change x b < x a - 2 * δ * L at hbad
    have hγ : 0 ≤ 1 - δ := by linarith
    have hmul := mul_le_mul_of_nonneg_left
      (show x b - x a ≤ -(2 * δ * L) by linarith) hγ
    have hfac := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ 2 * (1 - δ) by linarith)
      (mul_nonneg (le_of_lt hd) hL)
    unfold tiltedEntry
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hd).mpr
    nlinarith
  have hsum : (∑ b ∈ Finset.univ \ S, (M a b : ℝ)) ≤ W := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun b : I => (M a b : ℝ)) (Finset.subset_univ _) ?_) hm
    intro b _ _
    positivity
  have heq : W * Real.exp (-L) = δ / 4 := by
    have hW' : 0 < W := by linarith
    have harg : 0 < 4 * W / δ := by positivity
    dsimp [L]
    rw [Real.exp_neg, Real.exp_log harg]
    field_simp [ne_of_gt hW', ne_of_gt hd]
  calc
    _ ≤ ∑ b ∈ Finset.univ \ S, (M a b : ℝ) * Real.exp (-L) :=
      Finset.sum_le_sum hpoint
    _ = (∑ b ∈ Finset.univ \ S, (M a b : ℝ)) * Real.exp (-L) := by
      rw [Finset.sum_mul]
    _ ≤ W * Real.exp (-L) :=
      mul_le_mul_of_nonneg_right hsum (le_of_lt (Real.exp_pos _))
    _ = δ / 4 := heq

theorem restrictedLowerRows {I : Type*} [Fintype I] (M : I → I → ℕ)
    (x : I → ℝ) (W δ : ℝ) (hW : 1 ≤ W) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (S : Finset I) (a : I) (hx : 0 ≤ x a)
    (hm : (∑ j : I, (M a j : ℝ)) ≤ W)
    (hr : Real.exp (x a - δ) ≤ ∑ j : I, tiltedEntry M x δ a j)
    (hcut : ∀ b, b ∉ S → 0 < M a b → x b < x a - cutHeight W δ) :
    Real.exp (x a - 2 * δ) ≤ ∑ b ∈ S, tiltedEntry M x δ a b := by
  classical
  have hlost := discardedMass M x W δ hW hd hd' S a hm hcut
  have hsplit : (∑ b ∈ Finset.univ \ S, tiltedEntry M x δ a b) +
      (∑ b ∈ S, tiltedEntry M x δ a b) =
      ∑ b : I, tiltedEntry M x δ a b :=
    Finset.sum_sdiff (f := fun b => tiltedEntry M x δ a b) (Finset.subset_univ S)
  have hmargin := lowerRowMargin (x a) δ hx (le_of_lt hd) hd'
  linarith

/-- Spectral radius of a real principal submatrix, computed over the complex field. -/
noncomputable def principalRadius {I : Type*} (A : I → I → ℝ)
    (S : Finset I) : ℝ := by
  classical
  exact (spectralRadius ℂ (Matrix.of fun a b : {i // i ∈ S} =>
    (A a.val b.val : ℂ))).toReal

/-- Standard nonnegative matrix spectral-radius laws used by the paper.
These are mathematical premises of the present formalization. -/
structure RadiusLaws (I : Type*) [Fintype I] : Prop where
  upper : ∀ (A : I → I → ℝ) (S : Finset I) (r : ℝ),
    S.Nonempty → (∀ a b, 0 ≤ A a b) →
    (∀ a ∈ S, (∑ b ∈ S, A a b) ≤ r) → principalRadius A S ≤ r
  lower : ∀ (A : I → I → ℝ) (S : Finset I) (r : ℝ),
    S.Nonempty → (∀ a b, 0 ≤ A a b) →
    (∀ a ∈ S, r ≤ ∑ b ∈ S, A a b) → r ≤ principalRadius A S
  mono : ∀ (A : I → I → ℝ) (S U : Finset I),
    (∀ a b, 0 ≤ A a b) → S ⊆ U → principalRadius A S ≤ principalRadius A U
  similarity : ∀ (M : I → I → ℕ) (x : I → ℝ) (δ : ℝ) (S : Finset I),
    δ ≠ 0 → principalRadius (tiltedEntry M x δ) S =
      principalRadius (fun a b => (M a b : ℝ)) S

noncomputable def stateRadius {I : Type*} [Fintype I] (M : I → I → ℕ) (i : I) : ℝ :=
  principalRadius (fun a b => (M a b : ℝ)) (reachSet (fun a b => 0 < M a b) i)

theorem stateRadius_ge_one {I : Type*} [Fintype I] (laws : RadiusLaws I)
    (M : I → I → ℕ) (hm : ∀ a, ∃ b, 0 < M a b) (i : I) :
    1 ≤ stateRadius M i := by
  classical
  let U := reachSet (fun a b => 0 < M a b) i
  change 1 ≤ principalRadius (fun a b => (M a b : ℝ)) U
  apply laws.lower _ U 1 (reachSet_nonempty _ i) (fun a b => Nat.cast_nonneg _)
  intro a ha
  obtain ⟨b, hb⟩ := hm a
  have hmem : b ∈ U := reachSet_closed (fun a b => 0 < M a b) i ha hb
  have hone : (1 : ℝ) ≤ (M a b : ℝ) := by
    exact_mod_cast (show 1 ≤ M a b by omega)
  exact hone.trans (Finset.single_le_sum (f := fun b : I => (M a b : ℝ))
    (fun b _ => Nat.cast_nonneg _) hmem)

/-- Upper half of the paper's statewise spectral comparison. -/
theorem statewiseSpectralUpper {I : Type*} [Fintype I] (laws : RadiusLaws I)
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hB : 0 ≤ B) (hW : 1 ≤ W) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, x i ≤ B) (hm : ∀ a, ∃ b, 0 < M a b)
    (hr : ∀ i, matrixDiscounted M x δ i ≤ x i + δ ^ 2) (i : I) :
    Real.log (stateRadius M i) ≤ x i + spectralError (Fintype.card I) B W δ := by
  classical
  let n : ℝ := Fintype.card I
  let E := spectralError (Fintype.card I) B W δ
  let U := reachSet (fun a b => 0 < M a b) i
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card I : ℝ)
    have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hcast : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ n := by
    change ((Fintype.card I - 1 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  have hL := cutLog_nonneg W δ hW hd hd'
  have hC : 0 ≤ 2 * δ * (B + 1) := by positivity
  have hrows := matrixUpperRows M x δ hd hm hr
  have hE : n * (2 * δ * (B + 1)) + δ ≤ E := by
    have h1 := mul_le_mul_of_nonneg_right hn (le_of_lt hd)
    have h2 := mul_nonneg (mul_nonneg (le_trans zero_le_one hn) (le_of_lt hd)) hL
    dsimp [E, spectralError, n] at *
    nlinarith
  have hrowU : ∀ a ∈ U, (∑ b ∈ U, tiltedEntry M x δ a b) ≤ Real.exp (x i + E) := by
    intro a ha
    have hp : Reachable (fun a b => 0 < M a b) i a := (mem_reachSet _ i a).mp ha
    have hpath := reachablePotential x (2 * δ * (B + 1)) hC
      (fun a b hab => upperEdgeBound M x δ B hd hd' hB hx hrows a b hab) hp
    have hmul := mul_le_mul_of_nonneg_right hcast hC
    have hxa : x a + δ ≤ x i + E := by linarith
    have hsubset : (∑ b ∈ U, tiltedEntry M x δ a b) ≤ ∑ b : I, tiltedEntry M x δ a b :=
      Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => tiltedEntry M x δ a b)
        (Finset.subset_univ U) (fun b _ _ => tilted_nonneg M x δ a b)
    exact hsubset.trans ((hrows a).trans (Real.exp_le_exp.mpr hxa))
  have hrad := laws.upper (tiltedEntry M x δ) U (Real.exp (x i + E))
    (reachSet_nonempty _ i) (tilted_nonneg M x δ) hrowU
  rw [laws.similarity M x δ U (ne_of_gt hd)] at hrad
  change stateRadius M i ≤ Real.exp (x i + E) at hrad
  have hp : 0 < stateRadius M i :=
    lt_of_lt_of_le zero_lt_one (stateRadius_ge_one laws M hm i)
  calc
    Real.log (stateRadius M i) ≤ Real.log (Real.exp (x i + E)) :=
      Real.log_le_log hp hrad
    _ = x i + E := Real.log_exp _

/-- Lower half of the paper's statewise spectral comparison. -/
theorem statewiseSpectralLower {I : Type*} [Fintype I] (laws : RadiusLaws I)
    (M : I → I → ℕ) (x : I → ℝ) (B W δ : ℝ)
    (hB : 0 ≤ B) (hW : 1 ≤ W) (hd : 0 < δ) (hd' : δ ≤ 1 / 4)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ a, ∃ b, 0 < M a b)
    (hM : ∀ a, (∑ b : I, (M a b : ℝ)) ≤ W)
    (hr : ∀ i, x i - δ ^ 2 ≤ matrixDiscounted M x δ i) (i : I) :
    x i - spectralError (Fintype.card I) B W δ ≤ Real.log (stateRadius M i) := by
  classical
  let n : ℝ := Fintype.card I
  let h := cutHeight W δ
  let E := spectralError (Fintype.card I) B W δ
  let r : I → I → Prop := fun a b => 0 < M a b ∧ x a - h ≤ x b
  let S := reachSet r i
  let U := reachSet (fun a b => 0 < M a b) i
  have hn : 1 ≤ n := by
    change (1 : ℝ) ≤ (Fintype.card I : ℝ)
    have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast (show 1 ≤ Fintype.card I by omega)
  have hcast : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ n := by
    change ((Fintype.card I - 1 : ℕ) : ℝ) ≤ (Fintype.card I : ℝ)
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  have hL := cutLog_nonneg W δ hW hd hd'
  have hh : 0 ≤ h := by unfold h cutHeight; positivity
  have hSU : S ⊆ U := reachSet_mono (fun a b hab => hab.1) i
  have hE : n * h + 2 * δ ≤ E := by
    have h1 := mul_le_mul_of_nonneg_right hn (le_of_lt hd)
    have h2 := mul_nonneg (mul_nonneg (le_trans zero_le_one hn) (le_of_lt hd)) hB
    dsimp [E, spectralError, h, cutHeight, n] at *
    nlinarith
  have hrows := matrixLowerRows M x δ hd hm hr
  have hrowS : ∀ a ∈ S, Real.exp (x i - E) ≤ ∑ b ∈ S, tiltedEntry M x δ a b := by
    intro a ha
    have hp : Reachable r i a := (mem_reachSet r i a).mp ha
    have hpath := reachablePotential (fun a => -x a) h hh
      (fun a b (hab : r a b) => by
        have hrel := hab.2
        linarith) hp
    have hmul := mul_le_mul_of_nonneg_right hcast hh
    have hxa : x i - E ≤ x a - 2 * δ := by linarith
    have hcut : ∀ b, b ∉ S → 0 < M a b → x b < x a - cutHeight W δ := by
      intro b hb hmab
      by_contra! hbad
      exact hb (reachSet_closed r i ha ⟨hmab, hbad⟩)
    exact (Real.exp_le_exp.mpr hxa).trans
      (restrictedLowerRows M x W δ hW hd hd' S a (hx a) (hM a) (hrows a) hcut)
  have hrad := laws.lower (tiltedEntry M x δ) S (Real.exp (x i - E))
    (reachSet_nonempty r i) (tilted_nonneg M x δ) hrowS
  have hmono := laws.mono (tiltedEntry M x δ) S U (tilted_nonneg M x δ) hSU
  have hbound := hrad.trans hmono
  rw [laws.similarity M x δ U (ne_of_gt hd)] at hbound
  change Real.exp (x i - E) ≤ stateRadius M i at hbound
  calc
    x i - E = Real.log (Real.exp (x i - E)) := (Real.log_exp _).symm
    _ ≤ Real.log (stateRadius M i) := Real.log_le_log (Real.exp_pos _) hbound

end EntropyGames
