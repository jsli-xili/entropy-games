import EntropyGames.ComputableOracle
import EntropyGames.EigenvalueSeparation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator
open Polynomial

/-! ## 1. Computable BFS Reachability on `Fin n` -/

/-- One-step forward reachability expansion along positive entries of `M`. -/
def stepReach {n : ℕ} (M : Fin n → Fin n → ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter (fun j => ∃ i ∈ S, 0 < M i j)

/-- Computable reachable vertex set from `i` via `n` iterations of `stepReach`. -/
def reachableFinsetComp {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) : Finset (Fin n) :=
  (stepReach M)^[n] {i}

private lemma subset_stepReach {n : ℕ} (M : Fin n → Fin n → ℕ) (S : Finset (Fin n)) :
    S ⊆ stepReach M S :=
  Finset.subset_union_left

private lemma stepReach_iter_sound {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) :
    ∀ k j, j ∈ (stepReach M)^[k] {i} → Reachable (fun a b => 0 < M a b) i j := by
  intro k
  induction k with
  | zero =>
    intro j hj
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hj
    subst hj
    exact reachable_refl _ j
  | succ k ih =>
    intro j hj
    rw [Function.iterate_succ_apply'] at hj
    simp only [stepReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with hj | ⟨a, ha, hpos⟩
    · exact ih j hj
    · exact reachable_step (ih a ha) hpos

private lemma stepReach_fixed_of_eq {n : ℕ} (M : Fin n → Fin n → ℕ) {S : Finset (Fin n)}
    (h : stepReach M S = S) : ∀ m, (stepReach M)^[m] S = S := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h]

private lemma stepReach_stabilizes {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) :
    stepReach M (reachableFinsetComp M i) = reachableFinsetComp M i := by
  unfold reachableFinsetComp
  by_cases hst : ∃ k ≤ n, stepReach M ((stepReach M)^[k] {i}) = (stepReach M)^[k] {i}
  · obtain ⟨k, hk, hfix⟩ := hst
    have hsplit : (stepReach M)^[n] {i} = (stepReach M)^[n - k] ((stepReach M)^[k] {i}) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    rw [hsplit, stepReach_fixed_of_eq M hfix (n - k), hfix]
  · exfalso
    push Not at hst
    have hcard : ∀ k ≤ n, k + 1 ≤ ((stepReach M)^[k] {i}).card := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hsub : (stepReach M)^[k] {i} ⊆ stepReach M ((stepReach M)^[k] {i}) :=
          subset_stepReach M _
        have hne : (stepReach M)^[k] {i} ≠ stepReach M ((stepReach M)^[k] {i}) :=
          Ne.symm (hst k (by omega))
        have hssub : (stepReach M)^[k] {i} ⊂ stepReach M ((stepReach M)^[k] {i}) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
        have hlt : ((stepReach M)^[k] {i}).card < (stepReach M ((stepReach M)^[k] {i})).card :=
          Finset.card_lt_card hssub
        rw [Function.iterate_succ_apply']
        have := ih (by omega)
        omega
    have hbig := hcard n (le_refl n)
    have hle : ((stepReach M)^[n] {i}).card ≤ n := by
      simpa using Finset.card_le_univ ((stepReach M)^[n] {i})
    omega

/-- Exact specification of `reachableFinsetComp`: membership equals graph reachability. -/
theorem mem_reachableFinsetComp_iff {n : ℕ} (M : Fin n → Fin n → ℕ) (i j : Fin n) :
    j ∈ reachableFinsetComp M i ↔ Reachable (fun a b => 0 < M a b) i j := by
  constructor
  · exact stepReach_iter_sound M i n j
  · intro hpath
    have hi : i ∈ reachableFinsetComp M i := by
      unfold reachableFinsetComp
      have hsub : ∀ k, {i} ⊆ (stepReach M)^[k] {i} := by
        intro k
        induction k with
        | zero => exact Finset.Subset.refl _
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact ih.trans (subset_stepReach M _)
      exact hsub n (Finset.mem_singleton_self i)
    have hclosed : ∀ a b, a ∈ reachableFinsetComp M i → 0 < M a b → b ∈ reachableFinsetComp M i := by
      intro a b ha hpos
      rw [← stepReach_stabilizes M i]
      simp only [stepReach, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Or.inr ⟨a, ha, hpos⟩
    let _ : Quiver (Fin n) := relationQuiver (fun a b => 0 < M a b)
    rcases hpath with ⟨p⟩
    induction p with
    | nil => exact hi
    | cons _ e ih => exact hclosed _ _ ih (PLift.down e)

/-- `reachableFinsetComp` equals the classical `reachSet`. -/
theorem reachableFinsetComp_eq_reachSet {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) :
    reachableFinsetComp M i = reachSet (fun a b => 0 < M a b) i := by
  ext j
  rw [mem_reachableFinsetComp_iff, mem_reachSet]

/-! ## 2. Computable Integer Polynomial Arithmetic & Characteristic Polynomial -/

/-- Computable addition of integer polynomials represented as coefficient lists (lowest degree first). -/
def polyListAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyListAdd p q

/-- Computable negation of a coefficient list. -/
def polyListNeg (p : List ℤ) : List ℤ := p.map (- ·)

/-- Computable subtraction of coefficient lists. -/
def polyListSub (p q : List ℤ) : List ℤ := polyListAdd p (polyListNeg q)

/-- Computable scalar multiplication of a coefficient list. -/
def polyListScale (c : ℤ) (p : List ℤ) : List ℤ := p.map (c * ·)

/-- Computable multiplication of coefficient lists. -/
def polyListMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyListAdd (polyListScale a q) (0 :: polyListMul p q)

/-- Semantic interpretation of a coefficient list as a formal polynomial in `ℤ[X]`. -/
noncomputable def polyListToPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: p => C a + X * polyListToPoly p

private lemma polyListToPoly_add (p q : List ℤ) :
    polyListToPoly (polyListAdd p q) = polyListToPoly p + polyListToPoly q := by
  induction p generalizing q with
  | nil => simp [polyListAdd, polyListToPoly]
  | cons a p ih =>
    cases q with
    | nil => simp [polyListAdd, polyListToPoly]
    | cons b q =>
      simp only [polyListAdd, polyListToPoly, ih q, map_add]
      ring

private lemma polyListToPoly_neg (p : List ℤ) :
    polyListToPoly (polyListNeg p) = -polyListToPoly p := by
  induction p with
  | nil => simp [polyListNeg, polyListToPoly]
  | cons a p ih =>
    simp only [polyListNeg, List.map_cons, polyListToPoly, map_neg]
    rw [show p.map (- ·) = polyListNeg p from rfl, ih]
    ring

private lemma polyListToPoly_sub (p q : List ℤ) :
    polyListToPoly (polyListSub p q) = polyListToPoly p - polyListToPoly q := by
  rw [polyListSub, polyListToPoly_add, polyListToPoly_neg, sub_eq_add_neg]

private lemma polyListToPoly_scale (c : ℤ) (p : List ℤ) :
    polyListToPoly (polyListScale c p) = C c * polyListToPoly p := by
  induction p with
  | nil => simp [polyListScale, polyListToPoly]
  | cons a p ih =>
    simp only [polyListScale, List.map_cons, polyListToPoly, map_mul]
    rw [show p.map (c * ·) = polyListScale c p from rfl, ih]
    ring

private lemma polyListToPoly_mul (p q : List ℤ) :
    polyListToPoly (polyListMul p q) = polyListToPoly p * polyListToPoly q := by
  induction p with
  | nil => simp [polyListMul, polyListToPoly]
  | cons a p ih =>
    simp only [polyListMul, polyListToPoly_add, polyListToPoly_scale, polyListToPoly,
      map_zero, zero_add, ih]
    ring

/-- Computable determinant of a matrix of integer polynomials (represented as `List ℤ`)
via cofactor expansion along row `0`. -/
def polyListDet : {m : ℕ} → Matrix (Fin m) (Fin m) (List ℤ) → List ℤ
  | 0, _ => [1]
  | m + 1, A =>
    (List.finRange (m + 1)).foldl (fun acc j =>
      if j.val % 2 = 0 then
        polyListAdd acc (polyListMul (A 0 j) (polyListDet (Matrix.of fun r c => A r.succ (j.succAbove c))))
      else
        polyListSub acc (polyListMul (A 0 j) (polyListDet (Matrix.of fun r c => A r.succ (j.succAbove c))))) []

private lemma foldl_polyList_eq {α : Type*} (l : List α) (f : α → List ℤ) (P : α → Prop)
    [DecidablePred P] (init : List ℤ) :
    polyListToPoly (l.foldl (fun acc x =>
      if P x then polyListAdd acc (f x) else polyListSub acc (f x)) init) =
    polyListToPoly init + (l.map fun x =>
      if P x then polyListToPoly (f x) else -polyListToPoly (f x)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    by_cases h : P a <;> simp [h, polyListToPoly_add, polyListToPoly_sub, sub_eq_add_neg, add_assoc]

private lemma polyListToPoly_det {m : ℕ} (A : Matrix (Fin m) (Fin m) (List ℤ)) :
    polyListToPoly (polyListDet A) = (A.map polyListToPoly).det := by
  induction m with
  | zero =>
    simp [polyListDet, polyListToPoly, Matrix.det_isEmpty]
  | succ m ih =>
    unfold polyListDet
    rw [foldl_polyList_eq (l := List.finRange (m + 1))
      (f := fun j => polyListMul (A 0 j) (polyListDet (Matrix.of fun r c => A r.succ (j.succAbove c))))
      (P := fun j : Fin (m + 1) => j.val % 2 = 0)]
    simp only [polyListToPoly, zero_add]
    rw [Matrix.det_succ_row_zero]
    rw [← Fin.sum_univ_def]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : (Matrix.of fun r c => A r.succ (j.succAbove c)).map polyListToPoly =
        (A.map polyListToPoly).submatrix Fin.succ j.succAbove := by
      ext r c; rfl
    rw [polyListToPoly_mul, ih, hsub]
    by_cases heven : j.val % 2 = 0
    · have hp : (-1 : ℤ[X]) ^ (j : ℕ) = 1 := by
        obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = 2 * k := ⟨j.val / 2, by omega⟩
        rw [hk, pow_mul]; norm_num
      simp [heven, hp]
    · have hp : (-1 : ℤ[X]) ^ (j : ℕ) = -1 := by
        obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = 2 * k + 1 := ⟨j.val / 2, by omega⟩
        rw [hk, pow_add, pow_mul]; norm_num
      simp [heven, hp]

/-- Computable sorted list of vertices reachable from `i`. -/
def reachableListComp {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) : List (Fin n) :=
  (reachableFinsetComp M i).sort (· ≤ ·)

/-- Computable characteristic polynomial of `M[U]` as a coefficient list `List ℤ`. -/
def reachableCharpolyCoeffs {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) : List ℤ :=
  let verts := reachableListComp M i
  let m := verts.length
  let B : Matrix (Fin m) (Fin m) (List ℤ) :=
    Matrix.of fun r c =>
      let u := verts.get r
      let v := verts.get c
      if r = c then [-(M u v : ℤ), 1] else [-(M u v : ℤ)]
  polyListDet B

/-- `polyListToPoly (reachableCharpolyCoeffs M i)` equals the formal characteristic polynomial
`(reachableSubmatrixInt M i).charpoly`. -/
theorem reachableCharpolyCoeffs_eq_charpoly {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) :
    letI := Classical.decEq (Fin n)
    polyListToPoly (reachableCharpolyCoeffs M i) = (reachableSubmatrixInt M i).charpoly := by
  classical
  let verts := reachableListComp M i
  let U := reachableFinsetComp M i
  have hU_eq : U = reachSet (fun a b => 0 < M a b) i := reachableFinsetComp_eq_reachSet M i
  have hmem : ∀ x : Fin n, x ∈ verts ↔ x ∈ U := fun x => Finset.mem_sort (· ≤ ·)
  have hnodup : verts.Nodup := Finset.sort_nodup U (· ≤ ·)
  let e1 : Fin verts.length ≃ {a // a ∈ U} :=
    { toFun := fun r => ⟨verts.get r, (hmem _).mp (List.get_mem verts r)⟩
      invFun := fun a =>
        ⟨verts.idxOf a.val, List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property)⟩
      left_inv := fun r => by
        ext
        exact List.Nodup.idxOf_getElem hnodup r.val r.isLt
      right_inv := fun a => by
        ext
        simp [List.get_eq_getElem, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property))] }
  let e2 : {a // a ∈ U} ≃ {a // a ∈ reachSet (fun u v => 0 < M u v) i} :=
    Equiv.subtypeEquivRight (fun a => by rw [hU_eq])
  let e : Fin verts.length ≃ {a // a ∈ reachSet (fun u v => 0 < M u v) i} := e1.trans e2
  let A_fin : Matrix (Fin verts.length) (Fin verts.length) ℤ :=
    Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
  have hre : Matrix.reindex e e A_fin = reachableSubmatrixInt M i := by
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, A_fin, Matrix.of_apply,
      reachableSubmatrixInt, e, Equiv.symm_trans_apply]
    have hval : ∀ x : {v // v ∈ reachSet (fun u v => 0 < M u v) i},
        verts.get (e1.symm (e2.symm x)) = x.val := fun x => by
      have := congrArg Subtype.val (e1.apply_symm_apply (e2.symm x))
      simp [e1, e2] at this ⊢
    rw [hval a, hval b]
  have hB_map : (Matrix.of fun r c : Fin verts.length =>
      if r = c then [-(M (verts.get r) (verts.get c) : ℤ), 1]
      else [-(M (verts.get r) (verts.get c) : ℤ)]).map polyListToPoly =
      Matrix.charmatrix A_fin := by
    ext r c
    by_cases hrc : r = c
    · subst hrc
      simp [Matrix.charmatrix, A_fin, polyListToPoly, sub_eq_add_neg, add_comm]
    · simp [Matrix.charmatrix, A_fin, polyListToPoly, hrc]
  unfold reachableCharpolyCoeffs
  rw [polyListToPoly_det, hB_map]
  have hchar_eq : (Matrix.charmatrix A_fin).det = A_fin.charpoly := rfl
  rw [hchar_eq, ← hre]
  convert (Matrix.charpoly_reindex e A_fin).symm

/-- Exact algebraic value theorem for the computable coefficient list `reachableCharpolyCoeffs`:
its polynomial is monic of degree `≤ n`, and `stateRadius M i` is its largest real root. -/
theorem stateRadius_is_max_real_root_comp {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) :
    let p := polyListToPoly (reachableCharpolyCoeffs M i)
    p.Monic ∧
    p.natDegree ≤ n ∧
    (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius M i : ℂ) ∧
    (∀ r : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (r : ℂ) → r ≤ stateRadius M i) := by
  classical
  have h := stateRadius_is_max_real_root_charpoly M i
  rw [← reachableCharpolyCoeffs_eq_charpoly M i] at h
  simpa [Fintype.card_fin] using h

/-! ## 3. Computable M-Matrix Test & Exact Rational Threshold Comparison -/

/-- Computable rational matrix `q * I - M[U]` on `U = reachableFinsetComp M i`. -/
def shiftedRatMatrix {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (q : ℚ) :
    Matrix {a // a ∈ reachableFinsetComp M i} {a // a ∈ reachableFinsetComp M i} ℚ :=
  q • (1 : Matrix _ _ ℚ) - Matrix.of fun a b => (M a.val b.val : ℚ)

/-- Computable M-matrix test: checks whether `q * I - M[U]` is nonsingular with nonnegative inverse
(using the computable adjugate formula `det⁻¹ • adjugate`).
For `q > 0`, this holds if and only if `stateRadius M i < q`. -/
def isMMatrixRat {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (q : ℚ) : Bool :=
  let Q := shiftedRatMatrix M i q
  let detQ := Q.det
  let invQ := detQ⁻¹ • Q.adjugate
  decide (detQ ≠ 0 ∧ ∀ a b, 0 ≤ invQ a b)

/-- Exact characterization of `stateRadius M i < q` via the computable rational M-matrix test. -/
theorem stateRadius_lt_rat_iff {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (q : ℚ)
    (hq : 0 < q) :
    stateRadius M i < (q : ℝ) ↔ isMMatrixRat M i q = true := by
  classical
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set U := reachableFinsetComp M i
  have hU_eq : U = reachSet (fun a b => 0 < M a b) i := reachableFinsetComp_eq_reachSet M i
  have hiU : i ∈ U := by rw [hU_eq, mem_reachSet]; exact reachable_refl _ i
  have hUne : U.Nonempty := ⟨i, hiU⟩
  let A_R : Matrix {a // a ∈ U} {a // a ∈ U} ℝ := Matrix.of fun a b => (M a.val b.val : ℝ)
  let A_C : Matrix {a // a ∈ U} {a // a ∈ U} ℂ := Matrix.of fun a b => (M a.val b.val : ℂ)
  let Q_Q : Matrix {a // a ∈ U} {a // a ∈ U} ℚ := shiftedRatMatrix M i q
  let invQ : Matrix {a // a ∈ U} {a // a ∈ U} ℚ := Q_Q.det⁻¹ • Q_Q.adjugate
  let Q_C : Matrix {a // a ∈ U} {a // a ∈ U} ℂ := Q_Q.map (Rat.cast : ℚ → ℂ)
  have hQC_eq : Q_C = ((q : ℂ) • (1 : Matrix _ _ ℂ)) - A_C := by
    ext a b
    by_cases hab : a = b <;> simp [Q_C, Q_Q, shiftedRatMatrix, A_C, hab]
  have hSR_eq : stateRadius M i = (spectralRadius ℂ A_C).toReal := by
    unfold stateRadius
    rw [← hU_eq, principalRadius_eq_submatrixC]
    rfl
  unfold isMMatrixRat
  simp only [decide_eq_true_eq]
  change stateRadius M i < (q : ℝ) ↔ Q_Q.det ≠ 0 ∧ ∀ a b, 0 ≤ invQ a b
  have hmul_invQ : Q_Q.det ≠ 0 → Q_Q * invQ = 1 := fun hne => by
    dsimp only [invQ]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hne, one_smul]
  constructor
  · -- Direction `→`: `ρ(A_C) < q` implies `Q_Q` is invertible with `invQ ≥ 0` via Neumann series.
    intro hlt
    rw [hSR_eq] at hlt
    have hnorm_q : ‖(q : ℂ)‖ = (q : ℝ) := by
      rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqR]
    have hhas := hasSum_resolvent_of_spectralRadius_lt A_C
      (spectralRadius_ne_top_matrix A_C) (by rw [hnorm_q]; exact hlt)
    have hnotmem : (q : ℂ) ∉ spectrum ℂ A_C := by
      intro hmem
      have hle : (‖(q : ℂ)‖₊ : ENNReal) ≤ spectralRadius ℂ A_C := by
        unfold spectralRadius
        have hqmem : (q : ℂ) ∈ quasispectrum ℂ A_C := by
          rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hmem
        exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ A_C) => (‖k‖₊ : ENNReal)) (q : ℂ) hqmem
      have hleR := ENNReal.toReal_mono (spectralRadius_ne_top_matrix A_C) hle
      simp only [ENNReal.coe_toReal, coe_nnnorm, hnorm_q] at hleR
      linarith
    have hunitC : IsUnit ((algebraMap ℂ (Matrix {a // a ∈ U} {a // a ∈ U} ℂ)) (q : ℂ) - A_C) := by
      simpa [spectrum.mem_iff, resolventSet] using hnotmem
    have hQC_alg : (algebraMap ℂ (Matrix {a // a ∈ U} {a // a ∈ U} ℂ)) (q : ℂ) - A_C = Q_C := by
      rw [hQC_eq, Algebra.algebraMap_eq_smul_one]
    rw [hQC_alg] at hunitC
    have hdetC_ne : Q_C.det ≠ 0 := by
      rw [Matrix.isUnit_iff_isUnit_det] at hunitC
      exact hunitC.ne_zero
    have hdet_map : (Q_Q.det : ℂ) = Q_C.det := by
      have h := RingHom.map_det (Rat.castHom ℂ) Q_Q
      simpa [Q_C] using h
    have hdetQ_ne : Q_Q.det ≠ 0 := by
      intro hz; rw [hz, Rat.cast_zero] at hdet_map; exact hdetC_ne hdet_map.symm
    refine ⟨hdetQ_ne, fun a b => ?_⟩
    have hinv_map : invQ.map (Rat.cast : ℚ → ℂ) = resolvent A_C (q : ℂ) := by
      have hmulQ : Q_Q * invQ = 1 := hmul_invQ hdetQ_ne
      have hmulC : Q_C * invQ.map (Rat.cast : ℚ → ℂ) = 1 := by
        have h1 : (Q_Q * invQ).map (Rat.castHom ℂ) = (1 : Matrix _ _ ℚ).map (Rat.castHom ℂ) :=
          congrArg (Matrix.map · (Rat.castHom ℂ)) hmulQ
        rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h1
        exact h1
      have hres_mul : resolvent A_C (q : ℂ) * Q_C = 1 := by
        have h1 : IsUnit ((algebraMap ℂ (Matrix _ _ ℂ)) (q : ℂ) - A_C) := by
          rw [hQC_alg]; exact hunitC
        have h2 := Ring.inverse_mul_cancel _ h1
        simpa [resolvent, hQC_alg] using h2
      calc invQ.map (Rat.cast : ℚ → ℂ)
          = 1 * invQ.map (Rat.cast : ℚ → ℂ) := (one_mul _).symm
        _ = (resolvent A_C (q : ℂ) * Q_C) * invQ.map (Rat.cast : ℚ → ℂ) := by rw [hres_mul]
        _ = resolvent A_C (q : ℂ) * (Q_C * invQ.map (Rat.cast : ℚ → ℂ)) := Matrix.mul_assoc _ _ _
        _ = resolvent A_C (q : ℂ) := by rw [hmulC, mul_one]
    have heval_cont : Continuous (fun X : Matrix {a // a ∈ U} {a // a ∈ U} ℂ => (X a b).re) :=
      Complex.continuous_re.comp ((continuous_apply b).comp (continuous_apply a))
    have hhas_re : HasSum (fun k : ℕ => ((((q : ℂ) ^ (k + 1))⁻¹ • A_C ^ k) a b).re)
        ((resolvent A_C (q : ℂ) a b).re) :=
      hhas.map (AddMonoidHom.mk' (fun X : Matrix _ _ ℂ => (X a b).re) (fun X Y => by simp)) heval_cont
    have hterm_nonneg : ∀ k : ℕ, 0 ≤ ((((q : ℂ) ^ (k + 1))⁻¹ • A_C ^ k) a b).re := by
      intro k
      have hpow_eq : A_C ^ k = (A_R ^ k).map Complex.ofReal := by
        have h1 : A_C = A_R.map Complex.ofReal := by ext x y; simp [A_C, A_R]
        rw [h1]
        induction k with
        | zero => ext x y; by_cases h : x = y <;> simp [h]
        | succ k ih =>
          rw [pow_succ, pow_succ, ih]
          exact (Matrix.map_mul (f := Complex.ofRealHom)).symm
      have hentry_nonneg : 0 ≤ (A_R ^ k) a b := by
        have hsub : A_R = submatrixR (fun u v => (M u v : ℝ)) U := rfl
        rw [hsub]
        exact submatrixR_pow_nonneg (fun u v => (M u v : ℝ)) U (fun u v => Nat.cast_nonneg _) k a b
      rw [Matrix.smul_apply, smul_eq_mul, hpow_eq, Matrix.map_apply]
      have hqpow : ((q : ℂ) ^ (k + 1))⁻¹ = (((q : ℝ) ^ (k + 1))⁻¹ : ℝ) := by
        push_cast; rfl
      rw [hqpow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hqR) _)) hentry_nonneg
    have hre_nonneg : 0 ≤ (resolvent A_C (q : ℂ) a b).re := by
      rw [← hhas_re.tsum_eq]
      exact tsum_nonneg hterm_nonneg
    have hre_eq : (resolvent A_C (q : ℂ) a b).re = (invQ a b : ℝ) := by
      rw [← hinv_map, Matrix.map_apply, ← Complex.ofReal_ratCast, Complex.ofReal_re]
    rw [hre_eq] at hre_nonneg
    exact_mod_cast hre_nonneg
  · -- Direction `←`: `Q_Q.det ≠ 0` and `invQ ≥ 0` implies `ρ(A_C) < q` via diagonal similarity!
    rintro ⟨hdetQ_ne, hinv_nonneg⟩
    have hmulQ : Q_Q * invQ = 1 := hmul_invQ hdetQ_ne
    let w : {a // a ∈ U} → ℝ := fun a => ∑ b : {x // x ∈ U}, (invQ a b : ℝ)
    have hw_nonneg : ∀ a, 0 ≤ w a := fun a =>
      Finset.sum_nonneg fun b _ => by exact_mod_cast hinv_nonneg a b
    have hrow_eq : ∀ a : {x // x ∈ U}, (q : ℝ) * w a - ∑ b : {x // x ∈ U}, A_R a b * w b = 1 := by
      intro a
      have hsum1 : ∑ c : {x // x ∈ U}, ((Q_Q * invQ) a c : ℝ) = 1 := by
        rw [hmulQ]
        have h1 : ∀ c : {x // x ∈ U}, ((1 : Matrix _ _ ℚ) a c : ℝ) = if a = c then 1 else 0 := by
          intro c; by_cases hac : a = c <;> simp [Matrix.one_apply, hac]
        simp [h1]
      have hsum2 : ∑ c : {x // x ∈ U}, ((Q_Q * invQ) a c : ℝ) =
          ∑ b : {x // x ∈ U}, (Q_Q a b : ℝ) * w b := by
        simp only [Matrix.mul_apply, Rat.cast_sum, Rat.cast_mul, w, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hsum3 : ∑ b : {x // x ∈ U}, (Q_Q a b : ℝ) * w b =
          (q : ℝ) * w a - ∑ b : {x // x ∈ U}, A_R a b * w b := by
        have hQab : ∀ b, (Q_Q a b : ℝ) * w b =
            (if a = b then (q : ℝ) * w b else 0) - A_R a b * w b := by
          intro b
          by_cases hab : a = b
          · subst hab; simp [Q_Q, shiftedRatMatrix, A_R, sub_mul]
          · simp [Q_Q, shiftedRatMatrix, A_R, hab]
        simp_rw [hQab]
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp
      linarith
    have hw_pos : ∀ a, 0 < w a := by
      intro a
      have h1 := hrow_eq a
      have h2 : 0 ≤ ∑ b : {x // x ∈ U}, A_R a b * w b :=
        Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _) (hw_nonneg b)
      have h3 : 1 ≤ (q : ℝ) * w a := by linarith
      nlinarith
    have hsub_ne : (Finset.univ : Finset {x // x ∈ U}).Nonempty := ⟨⟨i, hiU⟩, Finset.mem_univ _⟩
    let wMax : ℝ := Finset.univ.sup' hsub_ne w
    have hw_le_max : ∀ a, w a ≤ wMax := fun a => Finset.le_sup' w (Finset.mem_univ a)
    have hwMax_pos : 0 < wMax := lt_of_lt_of_le (hw_pos ⟨i, hiU⟩) (hw_le_max ⟨i, hiU⟩)
    let θ : ℝ := (q : ℝ) - 1 / wMax
    have hθ_lt : θ < (q : ℝ) := by
      dsimp only [θ]
      have hpos : 0 < 1 / wMax := by positivity
      linarith
    let d : Fin n → ℝ := fun x => if hx : x ∈ U then w ⟨x, hx⟩ else 1
    have hd_pos : ∀ x, 0 < d x := by
      intro x; dsimp only [d]; split_ifs with hx
      · exact hw_pos ⟨x, hx⟩
      · norm_num
    let B : Fin n → Fin n → ℝ := fun x y => (d x)⁻¹ * (M x y : ℝ) * d y
    have hB_nonneg : ∀ x y, 0 ≤ B x y := fun x y => by
      dsimp only [B]
      exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (le_of_lt (hd_pos x))) (Nat.cast_nonneg _))
        (le_of_lt (hd_pos y))
    have hB_row : ∀ x ∈ U, (∑ y ∈ U, B x y) ≤ θ := by
      intro x hx
      have hdx : d x = w ⟨x, hx⟩ := by simp [d, hx]
      have hsum_eq : ∑ y ∈ U, B x y = (w ⟨x, hx⟩)⁻¹ * ∑ b : {z // z ∈ U}, A_R ⟨x, hx⟩ b * w b := by
        rw [Finset.mul_sum]
        have h1 : (∑ y ∈ U, B x y) = ∑ b : {z // z ∈ U}, B x b.val := by
          simpa using (Finset.sum_attach U (fun y => B x y)).symm
        rw [h1]
        apply Finset.sum_congr rfl
        intro b _
        have hdb : d b.val = w b := by simp [d, b.property]
        simp only [B, hdx, hdb, A_R, Matrix.of_apply]
        ring
      rw [hsum_eq]
      have hAw : ∑ b : {z // z ∈ U}, A_R ⟨x, hx⟩ b * w b = (q : ℝ) * w ⟨x, hx⟩ - 1 := by
        linarith [hrow_eq ⟨x, hx⟩]
      rw [hAw]
      have hwx_pos : 0 < w ⟨x, hx⟩ := hw_pos ⟨x, hx⟩
      have hwx_le : w ⟨x, hx⟩ ≤ wMax := hw_le_max ⟨x, hx⟩
      have hinv_ge : 1 / wMax ≤ (w ⟨x, hx⟩)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hwx_pos hwx_le
      have hcalc : (w ⟨x, hx⟩)⁻¹ * ((q : ℝ) * w ⟨x, hx⟩ - 1) = (q : ℝ) - (w ⟨x, hx⟩)⁻¹ := by
        field_simp [ne_of_gt hwx_pos]
      rw [hcalc]
      dsimp only [θ]
      linarith
    have hB_eq : B = tiltedEntry M (fun u => Real.log (d u)) (1 / 2) := by
      ext u v
      unfold tiltedEntry
      dsimp only
      have harg : ((1 - (1 / 2 : ℝ)) * Real.log (d v) - (1 - (1 / 2 : ℝ)) * Real.log (d u)) / (1 / 2 : ℝ) =
          Real.log (d v) - Real.log (d u) := by ring
      rw [harg, Real.exp_sub, Real.exp_log (hd_pos v), Real.exp_log (hd_pos u)]
      dsimp only [B]
      ring
    have hsim : principalRadius (fun u v => (M u v : ℝ)) U = principalRadius B U := by
      rw [hB_eq]
      exact (principalRadius_similarity M (fun u => Real.log (d u)) (1 / 2) U (by norm_num)).symm
    have hup : principalRadius B U ≤ θ :=
      principalRadius_upper B U θ hUne hB_nonneg hB_row
    have hSR_le : stateRadius M i ≤ θ := by
      unfold stateRadius
      rw [← hU_eq, hsim]
      exact hup
    exact lt_of_le_of_lt hSR_le hθ_lt

/-- Computable exact comparison of the real algebraic number `stateRadius M i` against any
rational threshold `q : ℚ`, given a row-sum upper bound `W` (`1 ≤ W`). -/
def compareStateRadiusRat {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (W : ℕ) (q : ℚ) : Ordering :=
  if q ≤ 0 then
    Ordering.gt
  else if isMMatrixRat M i q then
    Ordering.lt
  else if (shiftedRatMatrix M i q).det ≠ 0 then
    Ordering.gt
  else if isMMatrixRat M i (q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2))) then
    Ordering.eq
  else
    Ordering.gt

/-- Exact correctness of `compareStateRadiusRat`: decides `<`, `=`, `>` against any rational `q`. -/
theorem compareStateRadiusRat_correct {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (W : ℕ) (q : ℚ)
    (hW1 : 1 ≤ W)
    (hpos : ∀ a, ∃ b, 0 < M a b)
    (hrow : ∀ a, (∑ b, M a b) ≤ W) :
    (compareStateRadiusRat M i W q = Ordering.lt ↔ stateRadius M i < (q : ℝ)) ∧
    (compareStateRadiusRat M i W q = Ordering.eq ↔ stateRadius M i = (q : ℝ)) ∧
    (compareStateRadiusRat M i W q = Ordering.gt ↔ (q : ℝ) < stateRadius M i) := by
  classical
  have hSR_ge1 : 1 ≤ stateRadius M i := stateRadius_ge_one (radiusLaws_inst (Fin n)) M hpos i
  have hWR : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  set U := reachableFinsetComp M i
  have hU_eq : U = reachSet (fun a b => 0 < M a b) i := reachableFinsetComp_eq_reachSet M i
  have hi_reach : i ∈ reachSet (fun a b => 0 < M a b) i := by
    rw [mem_reachSet]; exact reachable_refl _ i
  let A_C : Matrix {a // a ∈ U} {a // a ∈ U} ℂ := Matrix.of fun a b => (M a.val b.val : ℂ)
  have hchar_AC : (polyListToPoly (reachableCharpolyCoeffs M i)).map (Int.castRingHom ℂ) = A_C.charpoly := by
    let verts := reachableListComp M i
    have hmem : ∀ x : Fin n, x ∈ verts ↔ x ∈ U := fun x => Finset.mem_sort (· ≤ ·)
    have hnodup : verts.Nodup := Finset.sort_nodup U (· ≤ ·)
    let e1 : Fin verts.length ≃ {a // a ∈ U} :=
      { toFun := fun r => ⟨verts.get r, (hmem _).mp (List.get_mem verts r)⟩
        invFun := fun a =>
          ⟨verts.idxOf a.val, List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property)⟩
        left_inv := fun r => by ext; exact List.Nodup.idxOf_getElem hnodup r.val r.isLt
        right_inv := fun a => by
          ext; simp [List.get_eq_getElem, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem _).mpr a.property))] }
    let A_fin : Matrix (Fin verts.length) (Fin verts.length) ℤ :=
      Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
    have hB_map : (Matrix.of fun r c : Fin verts.length =>
        if r = c then [-(M (verts.get r) (verts.get c) : ℤ), 1]
        else [-(M (verts.get r) (verts.get c) : ℤ)]).map polyListToPoly =
        Matrix.charmatrix A_fin := by
      ext r c
      by_cases hrc : r = c
      · subst hrc; simp [Matrix.charmatrix, A_fin, polyListToPoly, sub_eq_add_neg, add_comm]
      · simp [Matrix.charmatrix, A_fin, polyListToPoly, hrc]
    have h1 : polyListToPoly (reachableCharpolyCoeffs M i) = A_fin.charpoly := by
      unfold reachableCharpolyCoeffs
      rw [polyListToPoly_det, hB_map]; rfl
    have hre : Matrix.reindex e1 e1 (A_fin.map (Int.castRingHom ℂ)) = A_C := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.map_apply, A_fin, Matrix.of_apply, A_C]
      have hval : ∀ x : {v // v ∈ U}, verts.get (e1.symm x) = x.val := fun x => by
        have := congrArg Subtype.val (e1.apply_symm_apply x)
        simp [e1] at this ⊢
      rw [hval a, hval b]; simp
    rw [h1, ← Matrix.charpoly_map, ← hre]
    exact (Matrix.charpoly_reindex e1 (A_fin.map (Int.castRingHom ℂ))).symm
  have hroots_leW : ∀ z : ℂ,
      ((polyListToPoly (reachableCharpolyCoeffs M i)).map (Int.castRingHom ℂ)).IsRoot z →
      ‖z‖ ≤ (W : ℝ) := by
    intro z hz
    rw [hchar_AC] at hz
    have hmem : z ∈ spectrum ℂ A_C :=
      (Matrix.mem_spectrum_iff_isRoot_charpoly (A := A_C) (r := z)).mpr hz
    have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ A_C := by
      unfold spectralRadius
      have hqmem : z ∈ quasispectrum ℂ A_C := by
        rw [quasispectrum_eq_spectrum_union_zero]; exact Or.inl hmem
      exact le_iSup₂ (f := fun k (_ : k ∈ quasispectrum ℂ A_C) => (‖k‖₊ : ENNReal)) z hqmem
    have hleR := ENNReal.toReal_mono (spectralRadius_ne_top_matrix A_C) hle
    simp only [ENNReal.coe_toReal, coe_nnnorm] at hleR
    have hSR_leW : (spectralRadius ℂ A_C).toReal ≤ (W : ℝ) := by
      have h1 : (spectralRadius ℂ A_C).toReal = stateRadius M i := by
        unfold stateRadius; rw [← hU_eq, principalRadius_eq_submatrixC]; rfl
      rw [h1]
      unfold stateRadius
      refine principalRadius_upper (fun u v => (M u v : ℝ)) _ (W : ℝ)
        ⟨i, hi_reach⟩ (fun u v => Nat.cast_nonneg _) ?_
      intro a _
      have hsub : (∑ b ∈ reachSet (fun u v => 0 < M u v) i, (M a b : ℝ)) ≤
          ∑ b : Fin n, (M a b : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun b => Nat.cast_nonneg _)
      exact hsub.trans (by exact_mod_cast hrow a)
    exact hleR.trans hSR_leW
  have hdet_zero_iff : ∀ r : ℚ,
      (shiftedRatMatrix M i r).det = 0 ↔
      ((polyListToPoly (reachableCharpolyCoeffs M i)).map (Int.castRingHom ℂ)).IsRoot (r : ℂ) := by
    intro r
    rw [hchar_AC, Polynomial.IsRoot.def, Matrix.eval_charpoly]
    have hmat : Matrix.scalar {a // a ∈ U} (r : ℂ) - A_C =
        (shiftedRatMatrix M i r).map (Rat.castHom ℂ) := by
      ext a b
      by_cases hab : a = b <;> simp [shiftedRatMatrix, A_C, Matrix.scalar_apply, hab]
    have hdet_eq : ((shiftedRatMatrix M i r).map (Rat.castHom ℂ)).det = ((shiftedRatMatrix M i r).det : ℂ) := by
      simpa using (RingHom.map_det (Rat.castHom ℂ) (shiftedRatMatrix M i r)).symm
    rw [hmat, hdet_eq]
    exact (Rat.cast_eq_zero (α := ℂ)).symm
  unfold compareStateRadiusRat
  split_ifs with hq0 hM1 hdet hM2
  · have hgt : (q : ℝ) < stateRadius M i := by
      have : (q : ℝ) ≤ 0 := by exact_mod_cast hq0
      linarith
    exact ⟨by simp [not_lt.mpr (le_of_lt hgt)], by simp [ne_of_gt hgt], by simp [hgt]⟩
  · have hqpos : 0 < q := not_le.mp hq0
    have hlt : stateRadius M i < (q : ℝ) := (stateRadius_lt_rat_iff M i q hqpos).mpr hM1
    exact ⟨by simp [hlt], by simp [ne_of_lt hlt], by simp [not_lt.mpr (le_of_lt hlt)]⟩
  · have hqpos : 0 < q := not_le.mp hq0
    have hge : (q : ℝ) ≤ stateRadius M i :=
      not_lt.mp (fun h => hM1 ((stateRadius_lt_rat_iff M i q hqpos).mp h))
    have hne : stateRadius M i ≠ (q : ℝ) := by
      intro heq
      have hroot := (stateRadius_is_max_real_root_comp M i).2.2.1
      rw [heq, Complex.ofReal_ratCast] at hroot
      exact hdet ((hdet_zero_iff q).mpr hroot)
    have hgt : (q : ℝ) < stateRadius M i := lt_of_le_of_ne hge hne.symm
    exact ⟨by simp [not_lt.mpr (le_of_lt hgt)], by simp [ne_of_gt hgt], by simp [hgt]⟩
  · have hqpos : 0 < q := not_le.mp hq0
    have hge : (q : ℝ) ≤ stateRadius M i :=
      not_lt.mp (fun h => hM1 ((stateRadius_lt_rat_iff M i q hqpos).mp h))
    have hdet0 : (shiftedRatMatrix M i q).det = 0 := not_ne_iff.mp hdet
    have hsep_pos : (0 : ℚ) < 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) := by positivity
    have hlt2 : stateRadius M i < ((q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) : ℚ) : ℝ) :=
      (stateRadius_lt_rat_iff M i _ (add_pos hqpos hsep_pos)).mpr hM2
    have heq : stateRadius M i = (q : ℝ) := by
      by_contra hne
      have hp := stateRadius_is_max_real_root_comp M i
      have hq_root : ((polyListToPoly (reachableCharpolyCoeffs M i)).map (Int.castRingHom ℂ)).IsRoot (q : ℂ) :=
        (hdet_zero_iff q).mp hdet0
      have hneC : (stateRadius M i : ℂ) ≠ (q : ℂ) := by
        intro hC
        apply hne
        have := congrArg Complex.re hC
        simpa using this
      have hsep := int_poly_root_separation hp.1 hp.1 hp.2.1 hp.2.1 hWR hp.2.2.1 hq_root
        hroots_leW hroots_leW hneC
      have hnorm_eq : ‖(stateRadius M i : ℂ) - (q : ℂ)‖ = stateRadius M i - (q : ℝ) := by
        rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hge)]
      rw [hnorm_eq] at hsep
      have hcast_sep : ((q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) : ℚ) : ℝ) =
          (q : ℝ) + 1 / (2 * (2 * (W : ℝ)) ^ (2 * n ^ 2)) := by
        push_cast; rfl
      rw [hcast_sep] at hlt2
      have hpos_pow : (0 : ℝ) < (2 * (W : ℝ)) ^ (2 * n ^ 2) := by positivity
      have hhalf : 1 / (2 * (2 * (W : ℝ)) ^ (2 * n ^ 2)) < 1 / (2 * (W : ℝ)) ^ (2 * n ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) hpos_pow]
        linarith
      linarith
    exact ⟨by simp [heq], by simp [heq], by simp [heq]⟩
  · have hqpos : 0 < q := not_le.mp hq0
    have hsep_pos : (0 : ℚ) < 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) := by positivity
    have hge2 : ((q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) : ℚ) : ℝ) ≤ stateRadius M i :=
      not_lt.mp (fun h => hM2 ((stateRadius_lt_rat_iff M i _ (add_pos hqpos hsep_pos)).mp h))
    have hsepR : (0 : ℝ) < ((1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) : ℚ) : ℝ) := by
      exact_mod_cast hsep_pos
    have hgt : (q : ℝ) < stateRadius M i := by
      rw [Rat.cast_add] at hge2
      linarith
    exact ⟨by simp [not_lt.mpr (le_of_lt hgt)], by simp [ne_of_gt hgt], by simp [hgt]⟩

/-! ## 4. Computable End-to-End Game Solver (Strategies + Exact Algebraic Values) -/

/-- Complete computable output of the entropy-game algorithm:
simultaneously optimal positional policies for both players together with the monic integer
characteristic polynomial (as a computable coefficient list `List ℤ`) representing the exact
growth-rate value at every initial state. -/
structure ExactGameSolution {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) where
  despotPolicy : G.DespotPolicy
  tribunePolicy : G.TribunePolicy
  valuePolyCoeffs : Fin n → List ℤ

/-- Fully computable end-to-end entropy-game solver taking the game `G`, row-sum bound `Wnat`,
bit-length `b`, and the single rational contraction-oracle vector `x : Fin n → ℚ`. -/
def solveGameComputable {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (Wnat b : ℕ) : ExactGameSolution G :=
  let k := polyDyadicK n b
  let ga := greedyRecoverComputable G (evalActionScoreRat G x k Wnat)
  let M := G.roundMatrix ga.s ga.t
  { despotPolicy := ga.s
    tribunePolicy := ga.t
    valuePolyCoeffs := fun i => reachableCharpolyCoeffs M i }

/-- End-to-end correctness of `solveGameComputable`:
1. The returned positional strategies `(sHat, tHat)` are simultaneously optimal at every initial
   state `i`, even against arbitrary history-dependent opponents.
2. For every initial state `i`, `polyListToPoly (valuePolyCoeffs i)` is a monic integer polynomial
   of degree `≤ n` whose largest real root is the exact growth-rate value
   `V_i^* = stateRadius (G.roundMatrix sHat tHat) i`.
3. `compareStateRadiusRat` decides `<`, `=`, `>` against any rational threshold `q : ℚ` exactly. -/
theorem solveGameComputable_correct {n m r : ℕ}
    (G : Game (Fin n) (Fin m) (Fin r))
    (x : Fin n → ℚ) (Wnat b : ℕ)
    (hW1 : 1 ≤ Wnat) (hWb : (Wnat : ℝ) ≤ (2 : ℝ) ^ b)
    (hrow : ∀ p, ∑ j, G.weight p j ≤ Wnat)
    (hx : ∀ i, 0 ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (b : ℝ) + 1)
    (hres : ∀ i, |G.discounted (fun j => (x j : ℝ)) ((2 : ℝ)⁻¹ ^ polyDyadicK n b) i -
        (x i : ℝ)| ≤ ((2 : ℝ)⁻¹ ^ polyDyadicK n b) ^ 2 / 2) :
    let sol := solveGameComputable G x Wnat b
    let M := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
        historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius M i) ∧
     (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
        stateRadius M i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
    (∀ i : Fin n,
      let p := polyListToPoly (sol.valuePolyCoeffs i)
      p.Monic ∧
      p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius M i : ℂ) ∧
      (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius M i)) ∧
    (∀ (i : Fin n) (q : ℚ),
      (compareStateRadiusRat M i Wnat q = Ordering.lt ↔ stateRadius M i < (q : ℝ)) ∧
      (compareStateRadiusRat M i Wnat q = Ordering.eq ↔ stateRadius M i = (q : ℝ)) ∧
      (compareStateRadiusRat M i Wnat q = Ordering.gt ↔ (q : ℝ) < stateRadius M i)) := by
  intro sol M
  have hopt0 := computable_recovery_optimal_against_history G x Wnat b hW1 hWb hrow hx
    (by simpa [Fintype.card_fin] using hres)
  dsimp only at hopt0
  rw [Fintype.card_fin] at hopt0
  have hopt : (∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
      historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius M i) ∧
      (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
      stateRadius M i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i) := by
    refine ⟨fun τ i => ?_, fun σ i => ?_⟩
    · have h1 := hopt0.1 τ i
      rw [historyPayoff_positional] at h1
      simpa [Fintype.card_fin, sol, M, solveGameComputable] using h1
    · have h2 := hopt0.2 σ i
      rw [historyPayoff_positional] at h2
      simpa [Fintype.card_fin, sol, M, solveGameComputable] using h2
  have hpos : ∀ a : Fin n, ∃ c : Fin n, 0 < M a c := by
    intro a
    by_contra! h
    have hz : ∀ c, M a c = 0 := fun c => Nat.eq_zero_of_le_zero (h c)
    have hp := G.weight_pos (sol.tribunePolicy.val (sol.despotPolicy.val a))
    simp only [M, Game.roundMatrix] at hz
    simp [hz] at hp
  have hMrow : ∀ a : Fin n, ∑ c, M a c ≤ Wnat := fun a =>
    hrow (sol.tribunePolicy.val (sol.despotPolicy.val a))
  refine ⟨hopt, fun i => stateRadius_is_max_real_root_comp M i, fun i q =>
    compareStateRadiusRat_correct M i Wnat q hW1 hpos hMrow⟩

end EntropyGames
