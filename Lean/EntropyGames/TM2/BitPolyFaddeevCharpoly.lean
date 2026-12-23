import EntropyGames.TM2.BitPolyArith
import EntropyGames.ExactAlgorithm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace EntropyGames
namespace BitPolyFaddeev

set_option autoImplicit false
open scoped BigOperators
open Polynomial Matrix

/-! ## Part 1: Pure Mathematical Faddeev-LeVerrier Algorithm & Correctness

For any `n × n` integer matrix `A : Matrix (Fin n) (Fin n) ℤ`, Faddeev-LeVerrier computes
the exact coefficients of `A.charpoly = X^n + c_1 X^{n-1} + ... + c_n` in `O(n^4)` integer
operations:
- `B_0 = I`, `c_0 = 1`
- For `k = 1, ..., n`:
  - `c_k = -(trace (A * B_{k-1})) / k`  (exact integer division, no remainder!)
  - `B_k = A * B_{k-1} + c_k • I`

We prove `polyListToPoly (faddeevCharpoly A) = A.charpoly` via Cayley-Hamilton and
Jacobi's identity `derivative (A.charpoly) = trace (adjugate (charmatrix A))`. -/

/-- Exact Faddeev-LeVerrier state `(B, revCoeffs)` after `k` steps:
`B` is `B_k` and `revCoeffs` is `[c_k, c_{k-1}, ..., c_0]` (lowest degree first once `k = n`). -/
def faddeevStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    (st : Matrix (Fin n) (Fin n) ℤ × List ℤ) : Matrix (Fin n) (Fin n) ℤ × List ℤ :=
  let P := A * st.1
  let c : ℤ := -(Matrix.trace P) / (k : ℤ)
  (P + c • (1 : Matrix (Fin n) (Fin n) ℤ), c :: st.2)

/-- Run `k` steps of Faddeev-LeVerrier (`step 1, step 2, ..., step k`). -/
def faddeevIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ × List ℤ
  | 0 => (1, [1])
  | k + 1 => faddeevStep A (k + 1) (faddeevIter A k)

/-- Characteristic polynomial coefficients `[c_n, c_{n-1}, ..., c_0]` (lowest degree first)
computed by Faddeev-LeVerrier. -/
def faddeevCharpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : List ℤ :=
  (faddeevIter A n).2

private lemma charpoly_natDegree_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.charpoly.natDegree = n := by
  simp [Matrix.charpoly_natDegree_eq_dim]

private lemma charpoly_coeff_n {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    A.charpoly.coeff n = 1 := by
  have h := (Matrix.charpoly_monic A).coeff_natDegree
  rwa [charpoly_natDegree_fin A] at h

/-- Helper: theoretical Faddeev matrices `B_k` defined directly from `p = A.charpoly`. -/
noncomputable def charB {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : ℕ → Matrix (Fin n) (Fin n) ℤ
  | 0 => 1
  | k + 1 => A * charB A k + (A.charpoly.coeff (n - (k + 1))) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Closed-form polynomial expression for `charB A k`:
`charB A k = ∑ j ∈ range (k + 1), c_{k - j} • A^j`. -/
private lemma charB_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (hk : k ≤ n) :
    charB A k = ∑ j ∈ Finset.range (k + 1),
      (A.charpoly.coeff (n - (k - j))) • A ^ j := by
  induction k with
  | zero =>
    simp [charB, charpoly_coeff_n A]
  | succ k ih =>
    have hk' : k ≤ n := by omega
    rw [charB, ih hk', Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : k + 1 - (j + 1) = k - j := by omega
    rw [hsub, Matrix.mul_smul, ← pow_succ']

/-- `charB A n = 0` by Cayley-Hamilton (`Matrix.aeval_self_charpoly`). -/
private lemma charB_top_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    charB A n = 0 := by
  rw [charB_eq_sum A n le_rfl]
  have hch := Matrix.aeval_self_charpoly A
  have hlt : A.charpoly.natDegree < n + 1 := by rw [charpoly_natDegree_fin A]; omega
  rw [Polynomial.aeval_eq_sum_range' hlt] at hch
  rw [← hch]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hsub : n - (n - j) = j := by omega
  rw [hsub, Algebra.smul_def]

/-- Polynomial matrix `B(X) = ∑ j ∈ range n, X^{n - 1 - j} • charB A j` over `Polynomial ℤ`. -/
noncomputable def charBPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ[X] :=
  ∑ j ∈ Finset.range n, ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A j).map Polynomial.C

/-- Key telescoping identity: `(charmatrix A) * charBPoly A = A.charpoly • 1`. -/
private lemma charmatrix_mul_charBPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    charmatrix A * charBPoly A = A.charpoly • (1 : Matrix (Fin n) (Fin n) ℤ[X]) := by
  by_cases hn : n = 0
  · subst hn; apply Matrix.ext; intro i; exact i.elim0
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hcm : charmatrix A = (Polynomial.X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X]) - A.map Polynomial.C := by
      apply Matrix.ext; intro i j
      by_cases hij : i = j <;> simp [charmatrix, hij]
    rw [hcm, sub_mul, charBPoly, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.range n, ((Polynomial.X : ℤ[X]) • (1 : Matrix (Fin n) (Fin n) ℤ[X])) *
          (((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A j).map Polynomial.C) =
        ∑ j ∈ Finset.range n, ((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← pow_succ']
      congr 2; omega
    have h2 : ∑ j ∈ Finset.range n, (A.map Polynomial.C) *
          (((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A j).map Polynomial.C) =
        ∑ j ∈ Finset.range n, ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) •
          (charB A (j + 1) - (A.charpoly.coeff (n - (j + 1))) • (1 : Matrix (Fin n) (Fin n) ℤ)).map Polynomial.C := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_smul]
      congr 1
      have hAB : A * charB A j = charB A (j + 1) - (A.charpoly.coeff (n - (j + 1))) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
        simp [charB]
      rw [← hAB]
      apply Matrix.ext; intro r c; simp [Matrix.mul_apply]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    have hsplit : ∑ j ∈ Finset.range n,
          (((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C -
           ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) •
             (charB A (j + 1) - (A.charpoly.coeff (n - (j + 1))) • (1 : Matrix (Fin n) (Fin n) ℤ)).map Polynomial.C) =
        (∑ j ∈ Finset.range n,
          (((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C -
           ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A (j + 1)).map Polynomial.C)) +
        ∑ j ∈ Finset.range n,
          ((Polynomial.X : ℤ[X]) ^ (n - 1 - j) * Polynomial.C (A.charpoly.coeff (n - (j + 1)))) •
            (1 : Matrix (Fin n) (Fin n) ℤ[X]) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Matrix.ext; intro r c
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hrc : r = c
      · simp [hrc]; ring
      · simp [hrc]
    rw [hsplit]
    have htele : ∑ j ∈ Finset.range n,
          (((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C -
           ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A (j + 1)).map Polynomial.C) =
        ((Polynomial.X : ℤ[X]) ^ n) • (1 : Matrix (Fin n) (Fin n) ℤ[X]) := by
      have hf : ∀ j ∈ Finset.range n,
          ((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C -
          ((Polynomial.X : ℤ[X]) ^ (n - 1 - j)) • (charB A (j + 1)).map Polynomial.C =
          ((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C -
          ((Polynomial.X : ℤ[X]) ^ (n - (j + 1))) • (charB A (j + 1)).map Polynomial.C := by
        intro j _; rw [Nat.sub_sub, add_comm 1 j]
      rw [Finset.sum_congr rfl hf, Finset.sum_range_sub' (fun j => ((Polynomial.X : ℤ[X]) ^ (n - j)) • (charB A j).map Polynomial.C) n]
      simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_smul, charB_top_eq_zero, charB]
      rw [show (0 : Matrix (Fin n) (Fin n) ℤ).map Polynomial.C = 0 by ext r c; simp, sub_zero]
      congr 1
      apply Matrix.ext; intro r c; by_cases hrc : r = c <;> simp [Matrix.one_apply, hrc]
    rw [htele, ← Finset.sum_smul, ← add_smul]
    congr 1
    have hlt : A.charpoly.natDegree < n + 1 := by rw [charpoly_natDegree_fin A]; omega
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' A.charpoly hlt]
    rw [Finset.sum_range_succ, charpoly_coeff_n A, map_one, one_mul, add_comm]
    congr 1
    rw [← Finset.sum_range_reflect (fun k => Polynomial.C (A.charpoly.coeff k) * (Polynomial.X : ℤ[X]) ^ k) n]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (j + 1) = n - 1 - j := by omega
    rw [hsub, mul_comm]

/-- `charBPoly A = adjugate (charmatrix A)`. -/
private lemma charBPoly_eq_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    charBPoly A = Matrix.adjugate (charmatrix A) := by
  have h1 : charmatrix A * charBPoly A = charmatrix A * Matrix.adjugate (charmatrix A) := by
    rw [charmatrix_mul_charBPoly, Matrix.mul_adjugate, Matrix.charpoly]
  have h2 : Matrix.adjugate (charmatrix A) * (charmatrix A * charBPoly A) =
      Matrix.adjugate (charmatrix A) * (charmatrix A * Matrix.adjugate (charmatrix A)) :=
    congrArg (Matrix.adjugate (charmatrix A) * ·) h1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, ← Matrix.charpoly,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h2
  have hne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  apply Matrix.ext; intro i j
  have hij := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hne hij

/-- Product rule for polynomial derivative over a `Finset`. -/
private lemma derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * Polynomial.derivative (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (Polynomial.derivative (f a)), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- Jacobi's formula for `charmatrix A`: `derivative (A.charpoly) = trace (adjugate (charmatrix A))`. -/
private lemma derivative_charpoly_eq_trace_adjugate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    Polynomial.derivative A.charpoly = Matrix.trace (Matrix.adjugate (charmatrix A)) := by
  rw [Matrix.charpoly, Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Polynomial.derivative (Equiv.Perm.sign σ • ∏ i : Fin n, (charmatrix A) (σ i) i) =
      ∑ i : Fin n, if σ i = i then
        Equiv.Perm.sign σ • ∏ j ∈ Finset.univ.erase i, (charmatrix A) (σ j) j
      else 0 := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast, Polynomial.derivative_C_mul,
      derivative_finset_prod, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hd : Polynomial.derivative ((charmatrix A) (σ i) i) = if σ i = i then 1 else 0 := by
      by_cases h : σ i = i <;> simp [charmatrix, h]
    rw [hd]
    split_ifs with h
    · rw [mul_one, C_eq_intCast, ← zsmul_eq_mul, ← Units.smul_def]
    · simp
  rw [Finset.sum_congr rfl fun σ _ => hterm σ]
  rw [Finset.sum_comm]
  change ∑ i : Fin n, _ = ∑ i : Fin n, (Matrix.adjugate (charmatrix A)) i i
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hfix : σ i = i
  · simp only [hfix, ↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : ((charmatrix A).updateRow i (Pi.single i 1)) (σ i) i = 1 := by
      rw [hfix, Matrix.updateRow_self, Pi.single_eq_same]
    rw [hi, one_mul]
    apply Finset.prod_congr rfl
    intro j hj
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hσne : σ j ≠ i := by
      intro heq
      exact hne (σ.injective (heq.trans hfix.symm))
    rw [Matrix.updateRow_ne hσne]
  · simp only [hfix, ↓reduceIte]
    have hzero : ∏ j : Fin n, ((charmatrix A).updateRow i (Pi.single i 1)) (σ j) j = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm i))
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self]
      have hne : σ.symm i ≠ i := by
        intro heq
        exact hfix (by simpa [heq] using Equiv.apply_symm_apply σ i)
      exact Pi.single_eq_of_ne hne 1
    rw [hzero, smul_zero]

/-- Trace of `charB A j` equals `(n - j) * c_j`. -/
private lemma trace_charB_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (j : ℕ) (hj : j < n) :
    Matrix.trace (charB A j) = ((n - j : ℕ) : ℤ) * A.charpoly.coeff (n - j) := by
  have hder : Polynomial.derivative A.charpoly = Matrix.trace (charBPoly A) := by
    rw [derivative_charpoly_eq_trace_adjugate, charBPoly_eq_adjugate]
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (n - 1 - j)) hder
  rw [Polynomial.coeff_derivative] at hcoeff
  have hidx : n - 1 - j + 1 = n - j := by omega
  rw [hidx, mul_comm] at hcoeff
  have hcast : (((n - 1 - j : ℕ) : ℤ) + 1) = ((n - j : ℕ) : ℤ) := by omega
  rw [hcast] at hcoeff
  rw [hcoeff]
  unfold charBPoly
  rw [Matrix.trace_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.trace_smul, smul_eq_mul]
    rw [show Matrix.trace ((charB A j).map Polynomial.C) = Polynomial.C (Matrix.trace (charB A j)) by
      change ∑ i : Fin n, Polynomial.C (charB A j i i) = Polynomial.C (∑ i : Fin n, charB A j i i)
      rw [map_sum]]
    simp only [Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_C_zero]
  · intro r hr hne
    rw [Finset.mem_range] at hr
    simp only [Matrix.trace_smul, smul_eq_mul]
    rw [show Matrix.trace ((charB A r).map Polynomial.C) = Polynomial.C (Matrix.trace (charB A r)) by
      change ∑ i : Fin n, Polynomial.C (charB A r i i) = Polynomial.C (∑ i : Fin n, charB A r i i)
      rw [map_sum]]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hle
    · have hpos : n - 1 - j - (n - 1 - r) ≠ 0 := by omega
      simp only [Polynomial.coeff_C, hpos, ↓reduceIte]
    · rfl
  · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot

/-- Exact Faddeev-LeVerrier recurrence identity:
`-((k + 1) : ℤ) * c_{k+1} = trace (A * charB A k)` for all `k < n`. -/
theorem faddeev_trace_identity {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (hk : k < n) :
    -((k + 1 : ℕ) : ℤ) * A.charpoly.coeff (n - (k + 1)) = Matrix.trace (A * charB A k) := by
  by_cases htop : k + 1 = n
  · have hBn : charB A (k + 1) = 0 := by rw [htop]; exact charB_top_eq_zero A
    have htr : Matrix.trace (charB A (k + 1)) = 0 := by rw [hBn, Matrix.trace_zero]
    rw [charB, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [smul_eq_mul] at htr
    have hkn : ((k + 1 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast htop
    rw [← hkn] at htr; linarith
  · have hk1 : k + 1 < n := by omega
    have htr := trace_charB_eq A (k + 1) hk1
    rw [charB, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin] at htr
    simp only [smul_eq_mul] at htr
    have hsub : ((n - (k + 1) : ℕ) : ℤ) = (n : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
    rw [hsub] at htr
    linarith

/-- Exact division property: `(k + 1 : ℤ)` divides `-(trace (A * charB A k))`, with quotient `c_{k+1}`. -/
theorem faddeev_div_exact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (hk : k < n) :
    -(Matrix.trace (A * charB A k)) / ((k + 1 : ℕ) : ℤ) = A.charpoly.coeff (n - (k + 1)) := by
  have hid := faddeev_trace_identity A k hk
  have hneg : -(Matrix.trace (A * charB A k)) = ((k + 1 : ℕ) : ℤ) * A.charpoly.coeff (n - (k + 1)) := by
    linarith
  rw [hneg]
  exact Int.mul_ediv_cancel_left _ (by positivity)

/-- `faddeevIter A k` matches `(charB A k, [c_k, ..., c_0])` for every `k ≤ n`. -/
theorem faddeevIter_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) (hk : k ≤ n) :
    faddeevIter A k =
      (charB A k, (List.range (k + 1)).reverse.map (fun j => A.charpoly.coeff (n - j))) := by
  induction k with
  | zero =>
    simp [faddeevIter, charB, charpoly_coeff_n A]
  | succ k ih =>
    have hk' : k < n := by omega
    rw [faddeevIter, ih (by omega), faddeevStep]
    simp only [faddeev_div_exact A k hk', Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [List.range_succ (n := k + 1), List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons]

/-- Length of `faddeevCharpoly A` is `n + 1`. -/
theorem faddeevCharpoly_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (faddeevCharpoly A).length = n + 1 := by
  unfold faddeevCharpoly
  rw [faddeevIter_eq A n le_rfl]
  simp

/-- Main algebraic correctness theorem: `polyListToPoly (faddeevCharpoly A) = A.charpoly`. -/
theorem polyListToPoly_faddeevCharpoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    polyListToPoly (faddeevCharpoly A) = A.charpoly := by
  unfold faddeevCharpoly
  rw [faddeevIter_eq A n le_rfl]
  dsimp only
  have hlist : (List.range (n + 1)).reverse.map (fun j => A.charpoly.coeff (n - j)) =
      (List.range (n + 1)).map (fun d => A.charpoly.coeff d) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_map, List.length_reverse, List.length_range] at hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      congr 1; omega
  rw [hlist]
  have hcoeff : ∀ (l : List ℤ) (d : ℕ), (polyListToPoly l).coeff d = l.getD d 0 := by
    intro l
    induction l with
    | nil => intro d; simp [polyListToPoly]
    | cons a l ih =>
      intro d
      cases d with
      | zero => simp [polyListToPoly]
      | succ d => simp only [polyListToPoly, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_X_mul, zero_add, ih d]; rfl
  ext d
  rw [hcoeff]
  by_cases hd : d < n + 1
  · simp [List.getD_eq_getElem?_getD, hd]
  · have hge : A.charpoly.natDegree < d := by
      rw [charpoly_natDegree_fin A]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hge]
    simp [List.getD_eq_getElem?_getD, show ¬ d < n + 1 by omega]

theorem natAbs_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Entry-size bound for Faddeev-LeVerrier intermediate matrices, products, traces, and coefficients:
if every entry of `A` satisfies `(A i j).natAbs ≤ M`, then by induction every entry of `charB A k`,
every coefficient `c_k`, and `trace (A * charB A k)` are bounded by `((n + 1) ^ 2 * (M + 1)) ^ k`. -/
theorem faddeev_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (M : ℕ)
    (hA : ∀ i j, (A i j).natAbs ≤ M) (k : ℕ) (hk : k ≤ n) :
    (∀ i j, (charB A k i j).natAbs ≤ ((n + 1) ^ 2 * (M + 1)) ^ k) ∧
    (A.charpoly.coeff (n - k)).natAbs ≤ ((n + 1) ^ 2 * (M + 1)) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun i j => ?_, ?_⟩
    · by_cases hij : i = j <;> simp [charB, Matrix.one_apply, hij]
    · simp [charpoly_coeff_n A]
  | succ k ih =>
    have hk' : k < n := by omega
    obtain ⟨hBk, _⟩ := ih (by omega)
    set R := ((n + 1) ^ 2 * (M + 1)) ^ k
    have hP : ∀ i j, ((A * charB A k) i j).natAbs ≤ n * M * R := by
      intro i j
      rw [Matrix.mul_apply]
      calc (∑ r : Fin n, A i r * charB A k r j).natAbs
          ≤ ∑ r : Fin n, (A i r * charB A k r j).natAbs := natAbs_sum_le _ _
        _ = ∑ r : Fin n, (A i r).natAbs * (charB A k r j).natAbs := by
            apply Finset.sum_congr rfl; intro r _; exact Int.natAbs_mul _ _
        _ ≤ ∑ _r : Fin n, M * R :=
            Finset.sum_le_sum fun r _ => Nat.mul_le_mul (hA i r) (hBk r j)
        _ = n * (M * R) := by simp
        _ = n * M * R := by ring
    have htr : (Matrix.trace (A * charB A k)).natAbs ≤ n * (n * M * R) := by
      change (∑ i : Fin n, (A * charB A k) i i).natAbs ≤ n * (n * M * R)
      calc (∑ i : Fin n, (A * charB A k) i i).natAbs
          ≤ ∑ i : Fin n, ((A * charB A k) i i).natAbs := natAbs_sum_le _ _
        _ ≤ ∑ _i : Fin n, n * M * R := Finset.sum_le_sum fun i _ => hP i i
        _ = n * (n * M * R) := by simp
    have hc_le_tr : (A.charpoly.coeff (n - (k + 1))).natAbs ≤ (Matrix.trace (A * charB A k)).natAbs := by
      have hid := faddeev_trace_identity A k hk'
      have hmul : (k + 1) * (A.charpoly.coeff (n - (k + 1))).natAbs = (Matrix.trace (A * charB A k)).natAbs := by
        have h1 := congrArg Int.natAbs hid
        rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h1
        exact h1
      calc (A.charpoly.coeff (n - (k + 1))).natAbs
          ≤ (k + 1) * (A.charpoly.coeff (n - (k + 1))).natAbs := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
        _ = (Matrix.trace (A * charB A k)).natAbs := hmul
    have hc_le : (A.charpoly.coeff (n - (k + 1))).natAbs ≤ n * (n * M * R) :=
      hc_le_tr.trans htr
    have hstep : n * M * R + n * (n * M * R) ≤ ((n + 1) ^ 2 * (M + 1)) ^ (k + 1) := by
      rw [pow_succ']
      have h1 : n * M + n * (n * M) ≤ (n + 1) ^ 2 * (M + 1) := by nlinarith
      have h2 : (n * M + n * (n * M)) * R ≤ (n + 1) ^ 2 * (M + 1) * R :=
        Nat.mul_le_mul_right R h1
      have h3 : n * M * R + n * (n * M * R) = (n * M + n * (n * M)) * R := by ring
      rw [h3]
      exact h2
    refine ⟨fun i j => ?_, hc_le.trans (le_trans (Nat.le_add_left _ _) hstep)⟩
    rw [charB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc ((A * charB A k) i j + A.charpoly.coeff (n - (k + 1)) * (1 : Matrix (Fin n) (Fin n) ℤ) i j).natAbs
        ≤ ((A * charB A k) i j).natAbs + (A.charpoly.coeff (n - (k + 1)) * (1 : Matrix (Fin n) (Fin n) ℤ) i j).natAbs :=
          Int.natAbs_add_le _ _
      _ ≤ n * M * R + (A.charpoly.coeff (n - (k + 1))).natAbs := by
          apply Nat.add_le_add (hP i j)
          rw [Int.natAbs_mul]
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      _ ≤ n * M * R + n * (n * M * R) := Nat.add_le_add_left hc_le _
      _ ≤ ((n + 1) ^ 2 * (M + 1)) ^ (k + 1) := hstep

end BitPolyFaddeev
end EntropyGames
