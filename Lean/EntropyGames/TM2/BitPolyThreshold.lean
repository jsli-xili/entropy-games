/-
Copyright (c) 2026 Jiashuo Li and Haoran Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EntropyGames.ExactAlgorithm
import EntropyGames.TM2.BitPolyFaddeevBits

/-!
# Bit-level polynomial-time exact rational threshold comparison (`BitPolyThreshold`)

Compiles `compareStateRadiusRat` (deciding `stateRadius M i < q`, `= q`, or `> q`
for any rational threshold `q : ℚ`) into Cobham's `BitPoly` class using integer
determinants and cofactors via `BitPolyFaddeevBits.faddeevCharpolyBits`.
-/

namespace EntropyGames.TM2
namespace BitPolyThreshold

open EntropyGames
open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open Matrix Polynomial

set_option autoImplicit false

/-! ## 1. Mathematical bridge: `isMMatrixRat` via integer determinants & cofactors -/

/-- Exact relation between `A.det` and the constant term of `faddeevCharpoly A`. -/
theorem det_eq_neg_one_pow_mul_faddeev_head {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    A.det = (-1 : ℤ) ^ k * (faddeevCharpoly A).headD 0 := by
  have hpoly := polyListToPoly_faddeevCharpoly A
  have hlen := faddeevCharpoly_length A
  cases hlist : faddeevCharpoly A with
  | nil => simp [hlist] at hlen
  | cons c₀ cs =>
    have hcoeff : (polyListToPoly (c₀ :: cs)).eval 0 = c₀ := by
      simp [polyListToPoly]
    have hchar0 : A.charpoly.eval 0 = (-1 : ℤ) ^ k * A.det := by
      unfold Matrix.charpoly
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      have hmap : (Polynomial.evalRingHom (0 : ℤ)).mapMatrix (Matrix.charmatrix A) = (-1 : ℤ) • A := by
        ext i j
        change (Matrix.charmatrix A i j).eval 0 = ((-1 : ℤ) • A) i j
        by_cases hij : i = j
        · subst hij; simp [Matrix.charmatrix]
        · simp [Matrix.charmatrix, hij]
      rw [hmap, Matrix.det_smul, Fintype.card_fin]
    have heq : c₀ = (-1 : ℤ) ^ k * A.det := by
      rw [← hcoeff, ← hlist, hpoly, hchar0]
    simp only [List.headD_cons, heq, ← mul_assoc, ← mul_pow]
    have h1 : ((-1 : ℤ) * (-1 : ℤ)) ^ k = 1 := by norm_num
    rw [h1, one_mul]

/-- Exact cofactor formula for `A.adjugate r c` on `Fin (k + 1)`. -/
theorem adjugate_eq_minor_det {k : ℕ} (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (r c : Fin (k + 1)) :
    A.adjugate r c = (-1 : ℤ) ^ (r.val + c.val) * (A.submatrix c.succAbove r.succAbove).det := by
  rw [Matrix.adjugate_apply, Matrix.det_succ_row _ c]
  rw [Finset.sum_eq_single r]
  · simp only [Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    have hsub : (A.updateRow c (Pi.single r (1 : ℤ))).submatrix c.succAbove r.succAbove =
        A.submatrix c.succAbove r.succAbove := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.updateRow_apply, Fin.succAbove_ne, ↓reduceIte]
    rw [hsub, Nat.add_comm]
  · intro j _ hjr
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hjr]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- Exact integer-matrix scaling of `shiftedRatMatrix` on `Fin k`. -/
theorem shiftedRatMatrix_reindex_eq {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n)
    (a b : ℕ) (hb : 0 < b) :
    let verts := reachableListComp M i
    let U := reachableFinsetComp M i
    let _e : Fin verts.length ≃ {x // x ∈ U} :=
      { toFun := fun r => ⟨verts.get r, (Finset.mem_sort (· ≤ ·)).mp (List.get_mem verts r)⟩
        invFun := fun x =>
          ⟨verts.idxOf x.val, List.idxOf_lt_length_iff.mpr ((Finset.mem_sort (· ≤ ·)).mpr x.property)⟩
        left_inv := fun r => by
          ext; exact List.Nodup.idxOf_getElem (Finset.sort_nodup U (· ≤ ·)) r.val r.isLt
        right_inv := fun x => by
          ext; simp [List.get_eq_getElem] }
    let Qint : Matrix (Fin verts.length) (Fin verts.length) ℤ :=
      (a : ℤ) • (1 : Matrix _ _ ℤ) - (b : ℤ) • Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
    ((shiftedRatMatrix M i ((a : ℚ) / (b : ℚ))).det ≠ 0 ↔ Qint.det ≠ 0) ∧
    (isMMatrixRat M i ((a : ℚ) / (b : ℚ)) = true ↔
      Qint.det ≠ 0 ∧ ∀ r c : Fin verts.length, 0 ≤ Qint.det * Qint.adjugate r c) := by
  intro verts U e Qint
  have hbQ : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hbQ_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  let Q := shiftedRatMatrix M i ((a : ℚ) / (b : ℚ))
  let Q' : Matrix (Fin verts.length) (Fin verts.length) ℚ := Q.reindex e.symm e.symm
  have hQ'_eq : Q' = ((b : ℚ)⁻¹) • (Int.castRingHom ℚ).mapMatrix Qint := by
    ext r c
    change Q (e r) (e c) = (b : ℚ)⁻¹ * (Qint r c : ℚ)
    simp only [Q, shiftedRatMatrix, Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, e, Equiv.coe_fn_mk]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast, mul_one]
      field_simp [hbQ]
    · have he_ne : (⟨verts.get r, (Finset.mem_sort (· ≤ ·)).mp (List.get_mem verts r)⟩ : {x // x ∈ U}) ≠
          ⟨verts.get c, (Finset.mem_sort (· ≤ ·)).mp (List.get_mem verts c)⟩ :=
        fun h => hrc (e.injective h)
      simp only [hrc, he_ne, ↓reduceIte, mul_zero, zero_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
      field_simp [hbQ]
  have hdet_Q : Q.det = Q'.det := (Matrix.det_reindex_self e.symm Q).symm
  have hdet_Q' : Q'.det = ((b : ℚ)⁻¹) ^ verts.length * (Qint.det : ℚ) := by
    rw [hQ'_eq, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]
    rfl
  have hpow_pos : (0 : ℚ) < ((b : ℚ)⁻¹) ^ verts.length := pow_pos (inv_pos.mpr hbQ_pos) _
  have hdet_iff : Q.det ≠ 0 ↔ Qint.det ≠ 0 := by
    rw [hdet_Q, hdet_Q']
    constructor
    · intro h h0; apply h; simp [h0]
    · intro h; exact mul_ne_zero (ne_of_gt hpow_pos) (Int.cast_ne_zero.mpr h)
  have hQ'_inv_eq : ∀ (hdetZ : Qint.det ≠ 0) (r c : Fin verts.length),
      (Q'.det⁻¹ • Q'.adjugate) r c = (b : ℚ) * ((Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ)) := by
    intro hdetZ r c
    have hk_pos : 1 ≤ verts.length := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt)
    have hadj_smul : Q'.adjugate = (((b : ℚ)⁻¹) ^ (verts.length - 1)) • ((Int.castRingHom ℚ).mapMatrix Qint.adjugate) := by
      rw [hQ'_eq, Matrix.adjugate_smul, Fintype.card_fin, RingHom.map_adjugate]
    simp only [Matrix.smul_apply, smul_eq_mul, hdet_Q', hadj_smul]
    change (((b : ℚ)⁻¹) ^ verts.length * (Qint.det : ℚ))⁻¹ *
        (((b : ℚ)⁻¹) ^ (verts.length - 1) * (Qint.adjugate r c : ℚ)) =
      (b : ℚ) * ((Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ))
    have hdetQ_ne : (Qint.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdetZ
    have hpow_ne : ((b : ℚ)⁻¹) ^ (verts.length - 1) ≠ 0 := pow_ne_zero _ (inv_ne_zero hbQ)
    have hpow_split : ((b : ℚ)⁻¹) ^ verts.length = ((b : ℚ)⁻¹) ^ (verts.length - 1) * (b : ℚ)⁻¹ := by
      rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    rw [hpow_split, mul_inv, mul_inv, inv_inv]
    field_simp [hbQ, hdetQ_ne, hpow_ne]
  refine ⟨hdet_iff, ?_⟩
  unfold isMMatrixRat
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨hdet, hinv⟩
    have hdetZ : Qint.det ≠ 0 := hdet_iff.mp hdet
    refine ⟨hdetZ, fun r c => ?_⟩
    have hrc : 0 ≤ Q.det⁻¹ * Q.adjugate (e r) (e c) := by
      simpa [Q, Matrix.smul_apply, smul_eq_mul] using hinv (e r) (e c)
    have hadj_re : Q'.adjugate r c = Q.adjugate (e r) (e c) := by
      have := congrFun (congrFun (Matrix.adjugate_reindex e.symm Q) r) c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at this
      exact this
    have h1 : 0 ≤ (Q'.det⁻¹ • Q'.adjugate) r c := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← hdet_Q, hadj_re]
      exact hrc
    rw [hQ'_inv_eq hdetZ r c] at h1
    have hnonneg_Q : 0 ≤ (Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ) :=
      nonneg_of_mul_nonneg_right h1 hbQ_pos
    have hdetQ_ne : (Qint.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdetZ
    have hmul_pos : 0 < (Qint.det : ℚ) ^ 2 := sq_pos_of_ne_zero hdetQ_ne
    have hprod_Q : 0 ≤ (Qint.det : ℚ) * (Qint.adjugate r c : ℚ) := by
      have h2 := mul_nonneg (le_of_lt hmul_pos) hnonneg_Q
      have heq : (Qint.det : ℚ) ^ 2 * ((Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ)) =
          (Qint.det : ℚ) * (Qint.adjugate r c : ℚ) := by
        field_simp [hdetQ_ne]
      rwa [heq] at h2
    exact_mod_cast hprod_Q
  · rintro ⟨hdetZ, hprod⟩
    have hdet : Q.det ≠ 0 := hdet_iff.mpr hdetZ
    refine ⟨hdet, fun x y => ?_⟩
    set r := e.symm x
    set c := e.symm y
    have hrx : e r = x := e.apply_symm_apply x
    have hcy : e c = y := e.apply_symm_apply y
    have hadj_re : Q'.adjugate r c = Q.adjugate x y := by
      have := congrFun (congrFun (Matrix.adjugate_reindex e.symm Q) r) c
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, hrx, hcy] at this
      exact this
    have hprod_Q : 0 ≤ (Qint.det : ℚ) * (Qint.adjugate r c : ℚ) := by exact_mod_cast hprod r c
    have hdetQ_ne : (Qint.det : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdetZ
    have hinv_nonneg : 0 ≤ (Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ) := by
      have hsq_pos : (0 : ℚ) < (Qint.det : ℚ) ^ 2 := sq_pos_of_ne_zero hdetQ_ne
      have heq : (Qint.det : ℚ)⁻¹ * (Qint.adjugate r c : ℚ) =
          ((Qint.det : ℚ) * (Qint.adjugate r c : ℚ)) / (Qint.det : ℚ) ^ 2 := by
        field_simp [hdetQ_ne]
      rw [heq]
      exact div_nonneg hprod_Q (le_of_lt hsq_pos)
    have h1 : 0 ≤ (Q'.det⁻¹ • Q'.adjugate) r c := by
      rw [hQ'_inv_eq hdetZ r c]
      exact mul_nonneg (le_of_lt hbQ_pos) hinv_nonneg
    simp only [Matrix.smul_apply, smul_eq_mul, ← hdet_Q, hadj_re] at h1
    simpa [Q, Matrix.smul_apply, smul_eq_mul] using h1

/-! ## 2. Bit-level sign extraction & `BitPoly` M-matrix decision -/

/-- Canonical sign code for an integer: `[]` for `0`, `[true]` for `> 0`, `[false]` for `< 0`. -/
def signCode (z : ℤ) : List Bool :=
  if z = 0 then [] else if 0 < z then [true] else [false]

/-- Flip a sign code (`-s`). -/
def flipSignBits (s : List Bool) : List Bool :=
  bitIf (isNonEmpty s) (bitIf s [false] [true]) []

theorem flipSignBits_signCode (z : ℤ) : flipSignBits (signCode z) = signCode (-z) := by
  unfold signCode flipSignBits
  by_cases hz : z = 0
  · subst hz; simp [isNonEmpty, bitIf]
  · by_cases hp : 0 < z
    · have hne : -z ≠ 0 := by omega
      simp [hz, hp, hne, isNonEmpty, bitIf]; omega
    · have hne : -z ≠ 0 := by omega
      simp [hz, hp, hne, isNonEmpty, bitIf]; omega

theorem BitPoly.flipSignBits {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => flipSignBits (f v)) :=
  BitPoly.bitIf (BitPoly.isNonEmpty hf)
    (BitPoly.bitIf hf (BitPoly.const [false]) (BitPoly.const [true]))
    (BitPoly.const [])

/-- Parity of a unary list: `[true]` iff `u.length % 2 = 1`, else `[]`. -/
def isOddUnary (u : List Bool) : List Bool :=
  fixedLoop (fun _ acc => boolNot acc) [] u

theorem isOddUnary_spec (u : List Bool) :
    isOddUnary u = if u.length % 2 = 1 then [true] else [] := by
  induction u with
  | nil => rfl
  | cons _ us ih =>
    simp only [isOddUnary, fixedLoop, List.length_cons] at ih ⊢
    rw [ih]
    by_cases h : us.length % 2 = 1
    · have h2 : (us.length + 1) % 2 ≠ 1 := by omega
      simp [h, h2, boolNot]
    · have h2 : (us.length + 1) % 2 = 1 := by omega
      simp [h, h2, boolNot]

theorem isOddUnary_bitPoly1 : BitPoly (fun v : Fin 1 → List Bool => isOddUnary (v 0)) := by
  have h := BitPoly.fixedLoop 1 1
    (clock := fun v : Fin 1 → List Bool => v 0)
    (init := fun _ => [])
    (step := fun u : Fin 3 → List Bool => boolNot (u 1))
    (BitPoly.proj 0) (BitPoly.const [])
    (BitPoly.boolNot (BitPoly.proj 1))
    (fun c v => by
      change (isOddUnary c).length ≤ 1 * (c.length + tupleLen v + 1) ^ 1
      rw [isOddUnary_spec]
      split_ifs <;> (simp; try omega))
  exact h.of_eq fun _ => rfl

theorem BitPoly.isOddUnary {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => isOddUnary (f v)) :=
  BitPoly.comp1 isOddUnary_bitPoly1 hf

/-- Extract `signCode z` from `encodeInt z ++ rest`. -/
def signFromEncodeIntBits (bs : List Bool) : List Bool :=
  let mag := decodePrefixNatVal bs.tail
  bitIf (isNonEmpty mag) (bitIf bs [false] [true]) []

theorem signFromEncodeIntBits_eq (z : ℤ) (rest : List Bool) :
    signFromEncodeIntBits (encodeInt z ++ rest) = signCode z := by
  unfold signFromEncodeIntBits signCode encodeInt
  simp only [List.cons_append, List.tail_cons]
  rw [decodePrefixNatVal_encodeNat_append z.natAbs rest]
  by_cases hz : z = 0
  · subst hz; simp [natToBin, isNonEmpty, bitIf]
  · have hnat : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
    have hne : natToBin z.natAbs ≠ [] := by
      intro hemp
      have := binVal_natToBin z.natAbs
      rw [hemp, binVal_nil] at this
      exact hnat this.symm
    have hnon : isNonEmpty (natToBin z.natAbs) = [true] := by
      cases h : natToBin z.natAbs with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    rw [hnon]
    by_cases hp : 0 < z
    · have hnot : ¬(z < 0) := by omega
      simp [hz, hp, hnot, bitIf]
    · have hlt : z < 0 := by omega
      simp [hz, hp, hlt, bitIf]

theorem BitPoly.signFromEncodeIntBits {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => signFromEncodeIntBits (f v)) :=
  BitPoly.bitIf (BitPoly.isNonEmpty (BitPoly.decodePrefixNatVal (BitPoly.tail hf)))
    (BitPoly.bitIf hf (BitPoly.const [false]) (BitPoly.const [true]))
    (BitPoly.const [])

/-- Determinant sign of an encoded `k × k` signed integer matrix via `faddeevCharpolyBits`. -/
def detSignBits (k_u w Q_b : List Bool) : List Bool :=
  let cp := faddeevCharpolyBits k_u w Q_b
  let c0_sign := signFromEncodeIntBits (decodePrefixNatRest cp)
  bitIf (isOddUnary k_u) (flipSignBits c0_sign) c0_sign

theorem detSignBits_eq {k M : ℕ} (k_u w Q_b : List Bool) (Q : Matrix (Fin k) (Fin k) ℤ)
    (hQ_enc : MatEncodes k_u w Q_b Q)
    (hQ_bound : ∀ r c, (Q r c).natAbs ≤ M)
    (hW : ((k + 1) ^ 2 * (M + 1)) ^ k < 2 ^ w.length)
    (hw1 : 1 ≤ w.length) :
    detSignBits k_u w Q_b = signCode Q.det := by
  unfold detSignBits
  rw [faddeevCharpolyBits_eq_encodeList k_u w Q_b Q hQ_enc hQ_bound hW hw1]
  have hlen := faddeevCharpoly_length Q
  cases hlist : faddeevCharpoly Q with
  | nil => simp [hlist] at hlen
  | cons c₀ cs =>
    unfold encodeList
    dsimp only
    rw [List.flatMap_cons, decodePrefixNatRest_encodeNat_append, signFromEncodeIntBits_eq]
    rw [isOddUnary_spec, hQ_enc.1]
    have hdet := det_eq_neg_one_pow_mul_faddeev_head Q
    rw [hlist, List.headD_cons] at hdet
    by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte, bitIf_true, flipSignBits_signCode]
      have hneg : (-1 : ℤ) ^ k = -1 := by
        rw [← Nat.div_add_mod k 2, hodd, pow_add, pow_mul]; norm_num
      rw [hdet, hneg, neg_one_mul]
    · simp only [hodd, ↓reduceIte, bitIf_false]
      have heven : (-1 : ℤ) ^ k = 1 := by
        have hmod : k % 2 = 0 := by omega
        rw [← Nat.div_add_mod k 2, hmod, pow_add, pow_mul]; norm_num
      rw [hdet, heven, one_mul]

theorem detSignBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => detSignBits (v 0) (v 1) (v 2)) := by
  have hcp : BitPoly (fun v : Fin 3 → List Bool => faddeevCharpolyBits (v 0) (v 1) (v 2)) :=
    BitPoly.faddeevCharpolyBits (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 2)
  have hc0 : BitPoly (fun v : Fin 3 → List Bool =>
      signFromEncodeIntBits (decodePrefixNatRest (faddeevCharpolyBits (v 0) (v 1) (v 2)))) :=
    BitPoly.signFromEncodeIntBits (BitPoly.decodePrefixNatRest hcp)
  exact BitPoly.bitIf (BitPoly.isOddUnary (BitPoly.proj 0)) (BitPoly.flipSignBits hc0) hc0

theorem BitPoly.detSignBits {m : ℕ}
    {fk fw fQ : (Fin m → List Bool) → List Bool}
    (hfk : BitPoly fk) (hfw : BitPoly fw) (hfQ : BitPoly fQ) :
    BitPoly (fun v => detSignBits (fk v) (fw v) (fQ v)) :=
  BitPoly.comp3 detSignBits_bitPoly3 hfk hfw hfQ

/-- Extract the `(k - 1) × (k - 1)` minor matrix obtained by deleting row `c_u` and column `r_u`. -/
def minorMatBits (k_u w Q_b c_u r_u : List Bool) : List Bool :=
  let k1 := k_u.tail
  buildRow (fun i_u =>
    let orig_i := bitIf (unaryLt i_u c_u) i_u (true :: i_u)
    buildRow (fun j_u =>
      let orig_j := bitIf (unaryLt j_u r_u) j_u (true :: j_u)
      sPad w (matGet k_u w Q_b orig_i orig_j)) k1) k1

theorem minorMatBits_encodes {k : ℕ} (k_u w Q_b c_u r_u : List Bool)
    (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hQ_enc : MatEncodes k_u w Q_b Q)
    (hc : c_u.length < k + 1) (hr : r_u.length < k + 1) :
    MatEncodes k_u.tail w (minorMatBits k_u w Q_b c_u r_u)
      (Q.submatrix (Fin.succAbove ⟨c_u.length, hc⟩) (Fin.succAbove ⟨r_u.length, hr⟩)) := by
  have hk1 : k_u.tail.length = k := by
    have := hQ_enc.1; cases k_u <;> simp at this ⊢; omega
  unfold minorMatBits
  apply buildMat_encodes k_u.tail w hk1
    (fun i_u j_u => sPad w (matGet k_u w Q_b
      (bitIf (unaryLt i_u c_u) i_u (true :: i_u))
      (bitIf (unaryLt j_u r_u) j_u (true :: j_u))))
    (Q.submatrix (Fin.succAbove ⟨c_u.length, hc⟩) (Fin.succAbove ⟨r_u.length, hr⟩))
  · intro i_u j_u
    exact sPad_length w _
  · intro i j i_u j_u hi hj
    set orig_i := bitIf (unaryLt i_u c_u) i_u (true :: i_u)
    set orig_j := bitIf (unaryLt j_u r_u) j_u (true :: j_u)
    have hio : orig_i.length = (Fin.succAbove ⟨c_u.length, hc⟩ i).val := by
      dsimp only [orig_i]
      rw [unaryLt_eq, hi]
      by_cases h : i.val < c_u.length
      · simp [h, bitIf, Fin.succAbove, Fin.castSucc, Fin.lt_def, hi]
      · simp [h, bitIf, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hi]
    have hjo : orig_j.length = (Fin.succAbove ⟨r_u.length, hr⟩ j).val := by
      dsimp only [orig_j]
      rw [unaryLt_eq, hj]
      by_cases h : j.val < r_u.length
      · simp [h, bitIf, Fin.succAbove, Fin.castSucc, Fin.lt_def, hj]
      · simp [h, bitIf, Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def, hj]
    have hget := hQ_enc.2.2 (Fin.succAbove ⟨c_u.length, hc⟩ i) (Fin.succAbove ⟨r_u.length, hr⟩ j)
      orig_i orig_j hio hjo
    have hlt_w : (sVal (matGet k_u w Q_b orig_i orig_j)).natAbs < 2 ^ w.length := by
      unfold sVal
      cases hm : matGet k_u w Q_b orig_i orig_j with
      | nil => simp
      | cons b bs =>
        have hblen : bs.length = w.length := by
          have := hget.1; rw [hm, List.length_cons] at this; omega
        cases b <;> simp [← hblen, binVal_lt_two_pow]
    rw [sPad_val_of_lt hlt_w, hget.2]
    rfl
  · intro i1 i2 j1 j2 hi hj
    have hio : (bitIf (unaryLt i1 c_u) i1 (true :: i1)).length =
        (bitIf (unaryLt i2 c_u) i2 (true :: i2)).length := by
      rw [unaryLt_eq, unaryLt_eq, hi]
      by_cases h : i2.length < c_u.length <;> simp [h, bitIf, hi]
    have hjo : (bitIf (unaryLt j1 r_u) j1 (true :: j1)).length =
        (bitIf (unaryLt j2 r_u) j2 (true :: j2)).length := by
      rw [unaryLt_eq, unaryLt_eq, hj]
      by_cases h : j2.length < r_u.length <;> simp [h, bitIf, hj]
    simp only [matGet, unaryMul_length, List.length_append, hio, hjo]

theorem minorMatBits_bitPoly5 :
    BitPoly (fun v : Fin 5 → List Bool => minorMatBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hinner : BitPoly (fun u : Fin 6 → List Bool =>
      buildRow (fun j_u =>
        sPad (u 2) (matGet (u 1) (u 2) (u 3)
          (bitIf (unaryLt (u 0) (u 4)) (u 0) (true :: u 0))
          (bitIf (unaryLt j_u (u 5)) j_u (true :: j_u))))
        (u 1).tail) := by
    refine BitPoly.buildRow (C := 4) (D := 2)
      (clock := fun u : Fin 6 → List Bool => (u 1).tail)
      (cell := fun w : Fin 7 → List Bool =>
        sPad (w 3) (matGet (w 2) (w 3) (w 4)
          (bitIf (unaryLt (w 1) (w 5)) (w 1) (true :: w 1))
          (bitIf (unaryLt (w 0) (w 6)) (w 0) (true :: w 0))))
      (BitPoly.tail (BitPoly.proj 1))
      (BitPoly.sPad (BitPoly.proj 3)
        (BitPoly.matGet (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4)
          (BitPoly.bitIf (BitPoly.unaryLt (BitPoly.proj 1) (BitPoly.proj 5))
            (BitPoly.proj 1) (BitPoly.cons true (BitPoly.proj 1)))
          (BitPoly.bitIf (BitPoly.unaryLt (BitPoly.proj 0) (BitPoly.proj 6))
            (BitPoly.proj 0) (BitPoly.cons true (BitPoly.proj 0)))))
      (fun idx u => by
        change (sPad (u 2) _).length ≤ 4 * (tupleLen u + idx.length + 1) ^ 2
        rw [sPad_length]
        have h1 : (u 2).length ≤ tupleLen u := length_le_tupleLen u 2
        set T := tupleLen u + idx.length + 1
        have hT : T ≤ T ^ 2 := by nlinarith
        omega)
  refine BitPoly.buildRow (C := 8) (D := 3)
    (clock := fun v : Fin 5 → List Bool => (v 0).tail)
    (cell := fun u : Fin 6 → List Bool =>
      buildRow (fun j_u =>
        sPad (u 2) (matGet (u 1) (u 2) (u 3)
          (bitIf (unaryLt (u 0) (u 4)) (u 0) (true :: u 0))
          (bitIf (unaryLt j_u (u 5)) j_u (true :: j_u))))
        (u 1).tail)
    (BitPoly.tail (BitPoly.proj 0))
    hinner
    (fun idx v => by
      have hrow_len := buildRow_length
        (fun j_u => sPad (v 1) (matGet (v 0) (v 1) (v 2)
          (bitIf (unaryLt idx (v 3)) idx (true :: idx))
          (bitIf (unaryLt j_u (v 4)) j_u (true :: j_u))))
        ((v 1).length + 1) (fun _ => sPad_length _ _) (v 0).tail
      change (buildRow (fun j_u => sPad (v 1) (matGet (v 0) (v 1) (v 2) (bitIf (unaryLt idx (v 3)) idx (true :: idx)) (bitIf (unaryLt j_u (v 4)) j_u (true :: j_u)))) (v 0).tail).length ≤ _
      rw [hrow_len]
      have h0 : (v 0).tail.length ≤ tupleLen v :=
        by rw [List.length_tail]; exact Nat.le_trans (Nat.sub_le _ _) (length_le_tupleLen v 0)
      have h1 : (v 1).length ≤ tupleLen v := length_le_tupleLen v 1
      set T := tupleLen v + idx.length + 1
      have hT1 : 1 ≤ T := by omega
      have hsq : (v 0).tail.length * ((v 1).length + 1) ≤ T * T :=
        Nat.mul_le_mul (by omega) (by omega)
      have hcube : T * T ≤ T ^ 3 := by
        calc T * T = T ^ 2 := by ring
          _ ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by omega)
      omega)

/-- Sign of `Q.adjugate r c` for an encoded `k × k` signed integer matrix (`k ≥ 1`). -/
def adjSignBits (k_u w Q_b r_u c_u : List Bool) : List Bool :=
  let ds := detSignBits k_u.tail w (minorMatBits k_u w Q_b c_u r_u)
  bitIf (isOddUnary (r_u ++ c_u)) (flipSignBits ds) ds

theorem adjSignBits_eq {k M : ℕ} (k_u w Q_b r_u c_u : List Bool)
    (Q : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)
    (hQ_enc : MatEncodes k_u w Q_b Q)
    (hQ_bound : ∀ r c, (Q r c).natAbs ≤ M)
    (hW : ((k + 2) ^ 2 * (M + 1)) ^ (k + 1) < 2 ^ w.length)
    (hw1 : 1 ≤ w.length)
    (hr : r_u.length < k + 1) (hc : c_u.length < k + 1) :
    adjSignBits k_u w Q_b r_u c_u = signCode (Q.adjugate ⟨r_u.length, hr⟩ ⟨c_u.length, hc⟩) := by
  unfold adjSignBits
  have hminor_enc := minorMatBits_encodes k_u w Q_b c_u r_u Q hQ_enc hc hr
  have hminor_bound : ∀ i j,
      ((Q.submatrix (Fin.succAbove ⟨c_u.length, hc⟩) (Fin.succAbove ⟨r_u.length, hr⟩)) i j).natAbs ≤ M :=
    fun i j => hQ_bound _ _
  have hW_minor : ((k + 1) ^ 2 * (M + 1)) ^ k < 2 ^ w.length := by
    have hbase : (k + 1) ^ 2 * (M + 1) ≤ (k + 2) ^ 2 * (M + 1) := by gcongr; omega
    have h1 : 1 ≤ (k + 2) ^ 2 * (M + 1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos M)
    calc ((k + 1) ^ 2 * (M + 1)) ^ k
        ≤ ((k + 2) ^ 2 * (M + 1)) ^ k := Nat.pow_le_pow_left hbase k
      _ ≤ ((k + 2) ^ 2 * (M + 1)) ^ (k + 1) := Nat.pow_le_pow_right h1 (Nat.le_succ k)
      _ < 2 ^ w.length := hW
  rw [detSignBits_eq k_u.tail w _ _ hminor_enc hminor_bound hW_minor hw1]
  rw [isOddUnary_spec, List.length_append]
  have hadj := adjugate_eq_minor_det Q ⟨r_u.length, hr⟩ ⟨c_u.length, hc⟩
  rw [hadj]
  by_cases hodd : (r_u.length + c_u.length) % 2 = 1
  · simp only [hodd, ↓reduceIte, bitIf_true, flipSignBits_signCode]
    have hneg : (-1 : ℤ) ^ (r_u.length + c_u.length) = -1 := by
      rw [← Nat.div_add_mod (r_u.length + c_u.length) 2, hodd, pow_add, pow_mul]; norm_num
    rw [hneg, neg_one_mul]
  · simp only [hodd, ↓reduceIte, bitIf_false]
    have heven : (-1 : ℤ) ^ (r_u.length + c_u.length) = 1 := by
      have hmod : (r_u.length + c_u.length) % 2 = 0 := by omega
      rw [← Nat.div_add_mod (r_u.length + c_u.length) 2, hmod, pow_add, pow_mul]; norm_num
    rw [heven, one_mul]

/-- Check whether `signCode a` and `signCode b` have `a * b ≥ 0` (given `a ≠ 0`):
i.e., `b = 0` or `signCode b = signCode a`. -/
def sameOrZeroSignBits (sa sb : List Bool) : List Bool :=
  boolOr (boolNot (isNonEmpty sb))
    (boolOr (boolAnd sa sb) (boolAnd (boolNot sa) (boolNot sb)))

theorem sameOrZeroSignBits_eq (a b : ℤ) (ha : a ≠ 0) :
    sameOrZeroSignBits (signCode a) (signCode b) = if 0 ≤ a * b then [true] else [] := by
  unfold sameOrZeroSignBits signCode
  by_cases hb : b = 0
  · subst hb; simp [isNonEmpty, boolNot, boolOr]
  · by_cases hap : 0 < a <;> by_cases hbp : 0 < b
    · have hmul : 0 ≤ a * b := mul_nonneg (le_of_lt hap) (le_of_lt hbp)
      simp [ha, hb, hap, hbp, hmul, isNonEmpty, boolNot, boolOr, boolAnd]
    · have hbn : b < 0 := by omega
      have hmul : ¬(0 ≤ a * b) := not_le.mpr (mul_neg_of_pos_of_neg hap hbn)
      simp [ha, hb, hap, hbp, hmul, isNonEmpty, boolNot, boolOr, boolAnd]
    · have han : a < 0 := by omega
      have hmul : ¬(0 ≤ a * b) := not_le.mpr (mul_neg_of_neg_of_pos han hbp)
      simp [ha, hb, hap, hbp, hmul, isNonEmpty, boolNot, boolOr, boolAnd]
    · have han : a < 0 := by omega
      have hbn : b < 0 := by omega
      have hmul : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos (le_of_lt han) (le_of_lt hbn)
      simp [ha, hb, hap, hbp, hmul, isNonEmpty, boolNot, boolOr, boolAnd]

/-- Bit-level integer M-matrix test: returns `[true]` iff `Q.det ≠ 0` and `∀ r c, 0 ≤ Q.det * Q.adjugate r c`. -/
def isMMatrixIntBits (k_u w Q_b : List Bool) : List Bool :=
  let ds := detSignBits k_u w Q_b
  let allOk := fixedLoop (fun r_u accR =>
    let rowOk := fixedLoop (fun c_u accC =>
      boolAnd accC (sameOrZeroSignBits ds (adjSignBits k_u w Q_b r_u c_u))) [true] k_u
    boolAnd accR rowOk) [true] k_u
  boolAnd (isNonEmpty ds) allOk

theorem isMMatrixIntBits_eq {k M : ℕ} (k_u w Q_b : List Bool)
    (Q : Matrix (Fin k) (Fin k) ℤ)
    (hQ_enc : MatEncodes k_u w Q_b Q)
    (hQ_bound : ∀ r c, (Q r c).natAbs ≤ M)
    (hW : ((k + 1) ^ 2 * (M + 1)) ^ k < 2 ^ w.length)
    (hw1 : 1 ≤ w.length) :
    isMMatrixIntBits k_u w Q_b =
      if (Q.det ≠ 0 ∧ ∀ r c : Fin k, 0 ≤ Q.det * Q.adjugate r c) then [true] else [] := by
  unfold isMMatrixIntBits
  rw [detSignBits_eq k_u w Q_b Q hQ_enc hQ_bound hW hw1]
  by_cases hdet : Q.det = 0
  · simp [hdet, signCode, isNonEmpty, boolAnd]
  · have hnon : isNonEmpty (signCode Q.det) = [true] := by
      unfold signCode; by_cases hp : 0 < Q.det <;> simp [hdet, hp, isNonEmpty]
    dsimp only
    rw [hnon]
    cases k with
    | zero =>
      have hk0 : k_u = [] := List.eq_nil_of_length_eq_zero hQ_enc.1
      subst hk0
      simp [fixedLoop, boolAnd]
    | succ k' =>
      have hrow_loop : ∀ (r_u : List Bool) (hr : r_u.length < k' + 1) (cs : List Bool) (hcs : cs.length ≤ k' + 1),
          fixedLoop (fun c_u accC =>
            boolAnd accC (sameOrZeroSignBits (signCode Q.det) (adjSignBits k_u w Q_b r_u c_u))) [true] cs =
          if (∀ j : Fin (k' + 1), j.val < cs.length → 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ j) then [true] else [] := by
        intro r_u hr cs
        induction cs with
        | nil => intro _; simp [fixedLoop]
        | cons _ cs ih =>
          intro hcs
          simp only [fixedLoop, List.length_cons] at hcs ⊢
          rw [ih (by omega)]
          have hc : cs.length < k' + 1 := by omega
          rw [adjSignBits_eq k_u w Q_b r_u cs Q hQ_enc hQ_bound hW hw1 hr hc]
          rw [sameOrZeroSignBits_eq Q.det _ hdet]
          by_cases h1 : ∀ j : Fin (k' + 1), j.val < cs.length → 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ j
          · by_cases h2 : 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ ⟨cs.length, hc⟩
            · have hall : ∀ j : Fin (k' + 1), j.val < cs.length + 1 → 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ j := by
                intro j hj
                by_cases hlt : j.val < cs.length
                · exact h1 j hlt
                · have heq : j = ⟨cs.length, hc⟩ := Fin.ext (show j.val = cs.length by omega)
                  rw [heq]; exact h2
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hall)]; rfl
            · have hnot : ¬(∀ j : Fin (k' + 1), j.val < cs.length + 1 → 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ j) :=
                fun hall => h2 (hall ⟨cs.length, hc⟩ (Nat.lt_succ_self _))
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false hnot)]; rfl
          · have hnot : ¬(∀ j : Fin (k' + 1), j.val < cs.length + 1 → 0 ≤ Q.det * Q.adjugate ⟨r_u.length, hr⟩ j) :=
              fun hall => h1 (fun j hj => hall j (Nat.lt_succ_of_lt hj))
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hnot)]; rfl
      have hout_loop : ∀ (rs : List Bool) (hrs : rs.length ≤ k' + 1),
          fixedLoop (fun r_u accR =>
            let rowOk := fixedLoop (fun c_u accC =>
              boolAnd accC (sameOrZeroSignBits (signCode Q.det) (adjSignBits k_u w Q_b r_u c_u))) [true] k_u
            boolAnd accR rowOk) [true] rs =
          if (∀ r : Fin (k' + 1), r.val < rs.length → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c) then [true] else [] := by
        intro rs
        induction rs with
        | nil => intro _; simp [fixedLoop]
        | cons _ rs ih =>
          intro hrs
          simp only [fixedLoop, List.length_cons] at hrs ⊢
          rw [ih (by omega)]
          have hr : rs.length < k' + 1 := by omega
          rw [hrow_loop rs hr k_u (le_of_eq hQ_enc.1)]
          have hku_all : (∀ j : Fin (k' + 1), j.val < k_u.length → 0 ≤ Q.det * Q.adjugate ⟨rs.length, hr⟩ j) ↔
              (∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate ⟨rs.length, hr⟩ c) := by
            rw [hQ_enc.1]
            exact ⟨fun h c => h c c.isLt, fun h c _ => h c⟩
          rw [if_congr hku_all rfl rfl]
          by_cases h1 : ∀ r : Fin (k' + 1), r.val < rs.length → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c
          · by_cases h2 : ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate ⟨rs.length, hr⟩ c
            · have hall : ∀ r : Fin (k' + 1), r.val < rs.length + 1 → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c := by
                intro r hr' c
                by_cases hlt : r.val < rs.length
                · exact h1 r hlt c
                · have heq : r = ⟨rs.length, hr⟩ := Fin.ext (show r.val = rs.length by omega)
                  rw [heq]; exact h2 c
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2), ite_eq_left_of_eq_true _ _ (eq_true hall)]; rfl
            · have hnot : ¬(∀ r : Fin (k' + 1), r.val < rs.length + 1 → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c) :=
                fun hall => h2 (hall ⟨rs.length, hr⟩ (Nat.lt_succ_self _))
              rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false hnot)]; rfl
          · have hnot : ¬(∀ r : Fin (k' + 1), r.val < rs.length + 1 → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c) :=
              fun hall => h1 (fun r hr' => hall r (Nat.lt_succ_of_lt hr'))
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false hnot)]; rfl
      rw [hout_loop k_u (le_of_eq hQ_enc.1)]
      have hfin : (∀ r : Fin (k' + 1), r.val < k_u.length → ∀ c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c) ↔
          (∀ r c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c) := by
        rw [hQ_enc.1]
        exact ⟨fun h r c => h r r.isLt c, fun h r _ c => h r c⟩
      rw [if_congr hfin rfl rfl]
      by_cases hall : ∀ r c : Fin (k' + 1), 0 ≤ Q.det * Q.adjugate r c
      · simp [hdet, hall, boolAnd]
      · simp [hdet, hall, boolAnd]

theorem adjSignBits_bitPoly5 :
    BitPoly (fun v : Fin 5 → List Bool => adjSignBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hmin : BitPoly (fun v : Fin 5 → List Bool => minorMatBits (v 0) (v 1) (v 2) (v 4) (v 3)) :=
    BitPoly.comp (g := fun v : Fin 5 → List Bool => minorMatBits (v 0) (v 1) (v 2) (v 3) (v 4))
      (hs := fun j => match j with
        | 0 => fun v => v 0 | 1 => fun v => v 1 | 2 => fun v => v 2
        | 3 => fun v => v 4 | 4 => fun v => v 3)
      minorMatBits_bitPoly5
      (fun j => by fin_cases j <;> exact BitPoly.proj _)
  have hds : BitPoly (fun v : Fin 5 → List Bool =>
      detSignBits (v 0).tail (v 1) (minorMatBits (v 0) (v 1) (v 2) (v 4) (v 3))) :=
    BitPoly.detSignBits (BitPoly.tail (BitPoly.proj 0)) (BitPoly.proj 1) hmin
  exact BitPoly.bitIf
    (BitPoly.isOddUnary (BitPoly.append (BitPoly.proj 3) (BitPoly.proj 4)))
    (BitPoly.flipSignBits hds) hds

theorem BitPoly.adjSignBits {m : ℕ}
    {fk fw fQ fr fc : (Fin m → List Bool) → List Bool}
    (hfk : BitPoly fk) (hfw : BitPoly fw) (hfQ : BitPoly fQ) (hfr : BitPoly fr) (hfc : BitPoly fc) :
    BitPoly (fun v => adjSignBits (fk v) (fw v) (fQ v) (fr v) (fc v)) :=
  BitPoly.comp (hs := fun j : Fin 5 => match j with | 0 => fk | 1 => fw | 2 => fQ | 3 => fr | 4 => fc)
    adjSignBits_bitPoly5
    (fun j => by fin_cases j <;> assumption)

theorem BitPoly.sameOrZeroSignBits {m : ℕ} {fa fb : (Fin m → List Bool) → List Bool}
    (hfa : BitPoly fa) (hfb : BitPoly fb) :
    BitPoly (fun v => sameOrZeroSignBits (fa v) (fb v)) :=
  BitPoly.boolOr (BitPoly.boolNot (BitPoly.isNonEmpty hfb))
    (BitPoly.boolOr (BitPoly.boolAnd hfa hfb) (BitPoly.boolAnd (BitPoly.boolNot hfa) (BitPoly.boolNot hfb)))

private theorem boolAnd_length_le_one (a b : List Bool) : (boolAnd a b).length ≤ 1 := by
  cases a with
  | nil => simp [boolAnd]
  | cons x _ =>
    cases x <;> cases b with
    | nil => simp [boolAnd]
    | cons y _ => cases y <;> simp [boolAnd]

theorem isMMatrixIntBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => isMMatrixIntBits (v 0) (v 1) (v 2)) := by
  have hinner : BitPoly (fun u : Fin 5 → List Bool =>
      fixedLoop (fun c_u accC =>
        boolAnd accC (sameOrZeroSignBits (detSignBits (u 2) (u 3) (u 4))
          (adjSignBits (u 2) (u 3) (u 4) (u 0) c_u))) [true] (u 2)) := by
    have hstep : BitPoly (fun w : Fin 7 → List Bool =>
        boolAnd (w 1) (sameOrZeroSignBits (detSignBits (w 4) (w 5) (w 6))
          (adjSignBits (w 4) (w 5) (w 6) (w 2) (w 0)))) :=
      BitPoly.boolAnd (BitPoly.proj 1)
        (BitPoly.sameOrZeroSignBits
          (BitPoly.detSignBits (BitPoly.proj 4) (BitPoly.proj 5) (BitPoly.proj 6))
          (BitPoly.adjSignBits (BitPoly.proj 4) (BitPoly.proj 5) (BitPoly.proj 6) (BitPoly.proj 2) (BitPoly.proj 0)))
    refine (BitPoly.fixedLoop 1 1
      (clock := fun u : Fin 5 → List Bool => u 2)
      (init := fun _ => [true])
      (step := fun w : Fin 7 → List Bool =>
        boolAnd (w 1) (sameOrZeroSignBits (detSignBits (w 4) (w 5) (w 6))
          (adjSignBits (w 4) (w 5) (w 6) (w 2) (w 0))))
      (BitPoly.proj 2) (BitPoly.const [true]) hstep
      (fun c u => by
        cases c with
        | nil => simp [fixedLoop]
        | cons _ cs =>
          simp only [fixedLoop]
          exact le_trans (boolAnd_length_le_one _ _) (by simp))).of_eq fun _ => rfl
  have houter : BitPoly (fun v : Fin 3 → List Bool =>
      fixedLoop (fun r_u accR =>
        boolAnd accR (fixedLoop (fun c_u accC =>
          boolAnd accC (sameOrZeroSignBits (detSignBits (v 0) (v 1) (v 2))
            (adjSignBits (v 0) (v 1) (v 2) r_u c_u))) [true] (v 0))) [true] (v 0)) := by
    refine (BitPoly.fixedLoop 1 1
      (clock := fun v : Fin 3 → List Bool => v 0)
      (init := fun _ => [true])
      (step := fun u : Fin 5 → List Bool =>
        boolAnd (u 1) (fixedLoop (fun c_u accC =>
          boolAnd accC (sameOrZeroSignBits (detSignBits (u 2) (u 3) (u 4))
            (adjSignBits (u 2) (u 3) (u 4) (u 0) c_u))) [true] (u 2)))
      (BitPoly.proj 0) (BitPoly.const [true])
      (BitPoly.boolAnd (BitPoly.proj 1) hinner)
      (fun c v => by
        cases c with
        | nil => simp [fixedLoop]
        | cons _ cs =>
          simp only [fixedLoop]
          exact le_trans (boolAnd_length_le_one _ _) (by simp))).of_eq fun _ => rfl
  exact BitPoly.boolAnd
    (BitPoly.isNonEmpty (BitPoly.detSignBits (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 2)))
    houter

theorem BitPoly.isMMatrixIntBits {m : ℕ}
    {fk fw fQ : (Fin m → List Bool) → List Bool}
    (hfk : BitPoly fk) (hfw : BitPoly fw) (hfQ : BitPoly fQ) :
    BitPoly (fun v => isMMatrixIntBits (fk v) (fw v) (fQ v)) :=
  BitPoly.comp3 isMMatrixIntBits_bitPoly3 hfk hfw hfQ

/-! ## 3. Shifted integer matrix `a • I - b • A` & integer power `base ^ exp` in `BitPoly` -/

/-- Build the signed matrix `a • I - b • A` at width `w` from a nonnegative matrix `A_b`
encoded at width `w`, and unsigned binary integers `a_bin`, `b_bin`. -/
def shiftedIntMatBits (k_u w A_b a_bin b_bin : List Bool) : List Bool :=
  let a_s := false :: padFalse w a_bin
  let b_s := false :: padFalse w b_bin
  buildRow (fun i_u =>
    buildRow (fun j_u =>
      let cell := sNeg w (sMul w b_s (matGet k_u w A_b i_u j_u))
      bitIf (uEq i_u j_u) (sAdd w a_s cell) cell) k_u) k_u

theorem shiftedIntMatBits_encodes {k : ℕ} (k_u w A_b a_bin b_bin : List Bool)
    (A : Matrix (Fin k) (Fin k) ℤ) (a b : ℕ)
    (hA_enc : MatEncodes k_u w A_b A)
    (ha : binVal a_bin = a) (hb : binVal b_bin = b)
    (ha_lt : a < 2 ^ w.length) (hb_lt : b < 2 ^ w.length)
    (hprod_lt : ∀ r c, (b : ℤ).natAbs * (A r c).natAbs < 2 ^ w.length)
    (hsum_lt : ∀ r, ((a : ℤ) - (b : ℤ) * A r r).natAbs < 2 ^ w.length) :
    MatEncodes k_u w (shiftedIntMatBits k_u w A_b a_bin b_bin)
      ((a : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ) - (b : ℤ) • A) := by
  unfold shiftedIntMatBits
  apply buildMat_encodes k_u w hA_enc.1
    (fun i_u j_u =>
      let cell := sNeg w (sMul w (false :: padFalse w b_bin) (matGet k_u w A_b i_u j_u))
      bitIf (uEq i_u j_u) (sAdd w (false :: padFalse w a_bin) cell) cell)
    ((a : ℤ) • 1 - (b : ℤ) • A)
  · intro i_u j_u
    dsimp only
    rw [uEq_spec]
    split_ifs <;> simp [bitIf, sAdd_length, sNeg_length]
  · intro i j i_u j_u hi hj
    dsimp only
    have hget := hA_enc.2.2 i j i_u j_u hi hj
    have ha_s : sVal (false :: padFalse w a_bin) = (a : ℤ) := by
      simp [sVal, padFalse_val_of_lt (ha ▸ ha_lt), ha]
    have hb_s : sVal (false :: padFalse w b_bin) = (b : ℤ) := by
      simp [sVal, padFalse_val_of_lt (hb ▸ hb_lt), hb]
    have hmul_lt : (sVal (false :: padFalse w b_bin) * sVal (matGet k_u w A_b i_u j_u)).natAbs < 2 ^ w.length := by
      rw [hb_s, hget.2, Int.natAbs_mul]; exact hprod_lt i j
    have hA_lt : (sVal (matGet k_u w A_b i_u j_u)).natAbs < 2 ^ w.length := by
      cases hm : matGet k_u w A_b i_u j_u with
      | nil => simp [sVal]
      | cons sgn mag =>
        have hml : mag.length = w.length := by have := hget.1; rw [hm] at this; simpa using this
        cases sgn <;> simp only [sVal, Int.natAbs_neg, Int.natAbs_natCast] <;>
          simpa [hml] using binVal_lt_two_pow mag
    have hmul_val : sVal (sMul w (false :: padFalse w b_bin) (matGet k_u w A_b i_u j_u)) = (b : ℤ) * A i j := by
      rw [sMul_val_of_lt (by rw [hb_s]; simpa using hb_lt) hA_lt hmul_lt, hb_s, hget.2]
    have hneg_lt : (sVal (sMul w (false :: padFalse w b_bin) (matGet k_u w A_b i_u j_u))).natAbs < 2 ^ w.length := by
      rw [hmul_val, Int.natAbs_mul]; exact hprod_lt i j
    have hneg_val : sVal (sNeg w (sMul w (false :: padFalse w b_bin) (matGet k_u w A_b i_u j_u))) = -((b : ℤ) * A i j) := by
      rw [sNeg_val_of_lt hneg_lt, hmul_val]
    rw [uEq_spec, hi, hj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, bitIf_true, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_one]
      have hadd_lt : (sVal (false :: padFalse w a_bin) +
          sVal (sNeg w (sMul w (false :: padFalse w b_bin) (matGet k_u w A_b i_u j_u)))).natAbs < 2 ^ w.length := by
        rw [ha_s, hneg_val, ← sub_eq_add_neg]; exact hsum_lt i
      rw [sAdd_val_of_lt (by rw [ha_s]; simpa using ha_lt)
        (by rw [hneg_val, Int.natAbs_neg, Int.natAbs_mul]; exact hprod_lt i i) hadd_lt,
        ha_s, hneg_val, sub_eq_add_neg]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp only [hne, ↓reduceIte, bitIf_false, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij,
        smul_eq_mul, mul_zero, zero_sub]
      exact hneg_val
  · intro i1 i2 j1 j2 hi hj
    dsimp only
    have hget_eq : matGet k_u w A_b i1 j1 = matGet k_u w A_b i2 j2 := by
      simp only [matGet, unaryMul_length, List.length_append, hi, hj]
    rw [hget_eq, uEq_spec, uEq_spec, hi, hj]

theorem shiftedIntMatBits_bitPoly5 :
    BitPoly (fun v : Fin 5 → List Bool => shiftedIntMatBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  have hinner : BitPoly (fun u : Fin 6 → List Bool =>
      buildRow (fun j_u =>
        let cell := sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) j_u))
        bitIf (uEq (u 0) j_u) (sAdd (u 2) (false :: padFalse (u 2) (u 4)) cell) cell) (u 1)) := by
    have hcell : BitPoly (fun w : Fin 7 → List Bool =>
        let cell := sNeg (w 3) (sMul (w 3) (false :: padFalse (w 3) (w 6)) (matGet (w 2) (w 3) (w 4) (w 1) (w 0)))
        bitIf (uEq (w 1) (w 0)) (sAdd (w 3) (false :: padFalse (w 3) (w 5)) cell) cell) := by
      have hc : BitPoly (fun w : Fin 7 → List Bool =>
          sNeg (w 3) (sMul (w 3) (false :: padFalse (w 3) (w 6)) (matGet (w 2) (w 3) (w 4) (w 1) (w 0)))) :=
        BitPoly.sNeg (BitPoly.proj 3)
          (BitPoly.sMul (BitPoly.proj 3)
            (BitPoly.cons false (BitPoly.padFalse (BitPoly.proj 3) (BitPoly.proj 6)))
            (BitPoly.matGet (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4) (BitPoly.proj 1) (BitPoly.proj 0)))
      exact BitPoly.bitIf (BitPoly.uEq (BitPoly.proj 1) (BitPoly.proj 0))
        (BitPoly.sAdd (BitPoly.proj 3)
          (BitPoly.cons false (BitPoly.padFalse (BitPoly.proj 3) (BitPoly.proj 5))) hc)
        hc
    refine BitPoly.buildRow (C := 4) (D := 2)
      (clock := fun u : Fin 6 → List Bool => u 1)
      (cell := fun w : Fin 7 → List Bool =>
        let cell := sNeg (w 3) (sMul (w 3) (false :: padFalse (w 3) (w 6)) (matGet (w 2) (w 3) (w 4) (w 1) (w 0)))
        bitIf (uEq (w 1) (w 0)) (sAdd (w 3) (false :: padFalse (w 3) (w 5)) cell) cell)
      (BitPoly.proj 1) hcell
      (fun idx u => by
        have hlen : (bitIf (uEq (u 0) idx) (sAdd (u 2) (false :: padFalse (u 2) (u 4))
            (sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) idx))))
            (sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) idx)))).length =
            (u 2).length + 1 := by
          rw [uEq_spec]; split_ifs <;> simp [bitIf, sAdd_length, sNeg_length]
        change (bitIf (uEq (u 0) idx) (sAdd (u 2) (false :: padFalse (u 2) (u 4))
            (sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) idx))))
            (sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) idx)))).length ≤ _
        rw [hlen]
        have h2 : (u 2).length ≤ tupleLen u := length_le_tupleLen u 2
        set T := tupleLen u + idx.length + 1
        have hT : T ≤ T ^ 2 := by nlinarith
        omega)
  refine BitPoly.buildRow (C := 8) (D := 3)
    (clock := fun v : Fin 5 → List Bool => v 0)
    (cell := fun u : Fin 6 → List Bool =>
      buildRow (fun j_u =>
        let cell := sNeg (u 2) (sMul (u 2) (false :: padFalse (u 2) (u 5)) (matGet (u 1) (u 2) (u 3) (u 0) j_u))
        bitIf (uEq (u 0) j_u) (sAdd (u 2) (false :: padFalse (u 2) (u 4)) cell) cell) (u 1))
    (BitPoly.proj 0) hinner
    (fun idx v => by
      have hcell_len : ∀ j_u,
          (let cell := sNeg (v 1) (sMul (v 1) (false :: padFalse (v 1) (v 4)) (matGet (v 0) (v 1) (v 2) idx j_u))
           bitIf (uEq idx j_u) (sAdd (v 1) (false :: padFalse (v 1) (v 3)) cell) cell).length = (v 1).length + 1 := by
        intro j_u; dsimp only; rw [uEq_spec]; split_ifs <;> simp [bitIf, sAdd_length, sNeg_length]
      have hrow_len := buildRow_length _ ((v 1).length + 1) hcell_len (v 0)
      change (buildRow (fun u =>
        let cell := sNeg (v 1) (sMul (v 1) (false :: padFalse (v 1) (v 4)) (matGet (v 0) (v 1) (v 2) idx u))
        bitIf (uEq idx u) (sAdd (v 1) (false :: padFalse (v 1) (v 3)) cell) cell) (v 0)).length ≤ _
      rw [hrow_len]
      have h0 : (v 0).length ≤ tupleLen v := length_le_tupleLen v 0
      have h1 : (v 1).length ≤ tupleLen v := length_le_tupleLen v 1
      set T := tupleLen v + idx.length + 1
      have hT1 : 1 ≤ T := by omega
      have hsq : (v 0).length * ((v 1).length + 1) ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
      have hcube : T * T ≤ T ^ 3 := by
        calc T * T = T ^ 2 := by ring
          _ ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by omega)
      omega)

theorem BitPoly.shiftedIntMatBits {m : ℕ}
    {fk fw fA fa fb : (Fin m → List Bool) → List Bool}
    (hfk : BitPoly fk) (hfw : BitPoly fw) (hfA : BitPoly fA) (hfa : BitPoly fa) (hfb : BitPoly fb) :
    BitPoly (fun v => shiftedIntMatBits (fk v) (fw v) (fA v) (fa v) (fb v)) :=
  BitPoly.comp (hs := fun j : Fin 5 => match j with | 0 => fk | 1 => fw | 2 => fA | 3 => fa | 4 => fb)
    shiftedIntMatBits_bitPoly5
    (fun j => by fin_cases j <;> assumption)

/-- Fixed-width unsigned binary power `base ^ exp_u.length` at width `w`. -/
def powBinBits (w base exp_u : List Bool) : List Bool :=
  fixedLoop (fun _ acc => padFalse w (mulBits w acc (padFalse w base))) (padFalse w [true]) exp_u

theorem powBinBits_length (w base exp_u : List Bool) :
    (powBinBits w base exp_u).length = w.length := by
  cases exp_u with
  | nil => simp [powBinBits, fixedLoop, padFalse_length]
  | cons _ _ => simp [powBinBits, fixedLoop, padFalse_length]

theorem powBinBits_val (w base exp_u : List Bool) (hw : 1 ≤ w.length)
    (hlt : (binVal base) ^ exp_u.length < 2 ^ w.length)
    (hbase_lt : binVal base < 2 ^ w.length) :
    binVal (powBinBits w base exp_u) = (binVal base) ^ exp_u.length := by
  induction exp_u with
  | nil =>
    simp only [powBinBits, fixedLoop, List.length_nil, pow_zero]
    rw [padFalse_val_of_lt]
    · simp [binVal]
    · simp [binVal]; exact List.ne_nil_of_length_pos hw
  | cons _ es ih =>
    simp only [powBinBits, fixedLoop, List.length_cons, pow_succ] at ih ⊢
    have hes_lt : (binVal base) ^ es.length < 2 ^ w.length := by
      cases hb : binVal base with
      | zero =>
        cases es with
        | nil => simp; exact List.ne_nil_of_length_pos hw
        | cons _ _ => simp [zero_pow (Nat.succ_ne_zero _)]
      | succ b' =>
        calc (b' + 1) ^ es.length ≤ (b' + 1) ^ es.length * (b' + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          _ = (binVal base) ^ (es.length + 1) := by rw [hb, pow_succ]
          _ < 2 ^ w.length := hlt
    have hih := ih hes_lt
    have hmul : binVal (mulBits w (powBinBits w base es) (padFalse w base)) = (binVal base) ^ es.length * binVal base := by
      rw [mulBits_val (le_of_eq (powBinBits_length w base es)) (le_of_eq (padFalse_length w base)),
        padFalse_val_of_lt hbase_lt]
      unfold powBinBits
      rw [hih]
    change binVal (padFalse w (mulBits w (powBinBits w base es) (padFalse w base))) = _
    rw [padFalse_val_of_lt (hmul ▸ hlt), hmul]

theorem powBinBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => powBinBits (v 0) (v 1) (v 2)) := by
  refine (BitPoly.fixedLoop 2 2
    (clock := fun v : Fin 3 → List Bool => v 2)
    (init := fun v => padFalse (v 0) [true])
    (step := fun u : Fin 5 → List Bool => padFalse (u 2) (mulBits (u 2) (u 1) (padFalse (u 2) (u 3))))
    (BitPoly.proj 2)
    (BitPoly.padFalse (BitPoly.proj 0) (BitPoly.const [true]))
    (BitPoly.padFalse (BitPoly.proj 2)
      (BitPoly.mulBits (BitPoly.proj 2) (BitPoly.proj 1) (BitPoly.padFalse (BitPoly.proj 2) (BitPoly.proj 3))))
    (fun c v => by
      change (powBinBits (v 0) (v 1) c).length ≤ _
      rw [powBinBits_length]
      have h0 : (v 0).length ≤ tupleLen v := length_le_tupleLen v 0
      set T := c.length + tupleLen v + 1
      have hT : T ≤ T ^ 2 := by nlinarith
      omega)).of_eq fun _ => rfl

theorem BitPoly.powBinBits {m : ℕ} {fw fb fe : (Fin m → List Bool) → List Bool}
    (hfw : BitPoly fw) (hfb : BitPoly fb) (hfe : BitPoly fe) :
    BitPoly (fun v => powBinBits (fw v) (fb v) (fe v)) :=
  BitPoly.comp3 powBinBits_bitPoly3 hfw hfb hfe

/-! ## 4. Canonical `Ordering` encoding & `compareStateRadiusRatBits` -/

/-- Prefix-free encoding of `Ordering`: `.lt ↦ 0`, `.eq ↦ 1`, `.gt ↦ 2`. -/
def encodeOrdering : Ordering → List Bool
  | Ordering.lt => encodeNat 0
  | Ordering.eq => encodeNat 1
  | Ordering.gt => encodeNat 2

theorem encodeOrdering_injective : Function.Injective encodeOrdering := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd (encodeNat_injective h) (by decide)

/-- Bit-level exact rational threshold comparison `compareStateRadiusRat M i W q`.
Inputs:
- `k_u`: unary length `|U|` (`U = reachableFinsetComp M i`),
- `w`: unary signed width large enough for `q'`-shifted Faddeev matrices,
- `A_b`: reachable submatrix `M[U]` encoded at width `w`,
- `n_u`: unary game dimension `n`,
- `W_bin`: unsigned binary row bound `W` (`1 ≤ W`),
- `q_neg`: `[true]` iff `q < 0` (else `[]`),
- `q_num_bin`: unsigned binary `q.num.natAbs`,
- `q_den_bin`: unsigned binary `q.den` (`> 0`). -/
def compareStateRadiusRatBits
    (k_u w A_b n_u W_bin q_neg q_num_bin q_den_bin : List Bool) : List Bool :=
  let q_le_zero := boolOr q_neg (boolNot (isNonEmpty (stripTrailingFalse q_num_bin)))
  let Q_b := shiftedIntMatBits k_u w A_b q_num_bin q_den_bin
  let exp_u := unaryMul (true :: true :: []) (unaryMul n_u n_u)
  let twoW := false :: W_bin
  let D_sep := padFalse w (false :: powBinBits w twoW exp_u)
  let q_num_p := padFalse w q_num_bin
  let q_den_p := padFalse w q_den_bin
  let a' := addBits w (padFalse w (mulBits w q_num_p D_sep)) q_den_p
  let b' := mulBits w q_den_p D_sep
  let Q'_b := shiftedIntMatBits k_u w A_b a' b'
  bitIf q_le_zero (encodeOrdering Ordering.gt)
    (bitIf (isMMatrixIntBits k_u w Q_b) (encodeOrdering Ordering.lt)
      (bitIf (isNonEmpty (detSignBits k_u w Q_b)) (encodeOrdering Ordering.gt)
        (bitIf (isMMatrixIntBits k_u w Q'_b) (encodeOrdering Ordering.eq)
          (encodeOrdering Ordering.gt))))

/-- Bit-for-bit correctness of `compareStateRadiusRatBits` against `compareStateRadiusRat`. -/
theorem compareStateRadiusRatBits_eq {n : ℕ} (M : Fin n → Fin n → ℕ) (i : Fin n) (W : ℕ) (q : ℚ)
    (hW1 : 1 ≤ W) (hrow : ∀ a, (∑ b, M a b) ≤ W)
    (k_u w A_b n_u W_bin q_neg q_num_bin q_den_bin : List Bool)
    (hn : n_u.length = n)
    (hW_bin : binVal W_bin = W)
    (hq_neg : q_neg = if q < 0 then [true] else [])
    (hq_num : binVal q_num_bin = q.num.natAbs)
    (hq_den : binVal q_den_bin = q.den)
    (hA_enc : MatEncodes k_u w A_b
      (Matrix.of fun r c : Fin (reachableListComp M i).length =>
        (M ((reachableListComp M i).get r) ((reachableListComp M i).get c) : ℤ)))
    (hw_big :
      let Dsep := 2 * (2 * W) ^ (2 * n ^ 2)
      let Mmax := (q.num.natAbs * Dsep + q.den) + (q.den * Dsep) * W + 1
      ((n + 1) ^ 2 * (Mmax + 1)) ^ n < 2 ^ w.length ∧ 2 ≤ w.length) :
    compareStateRadiusRatBits k_u w A_b n_u W_bin q_neg q_num_bin q_den_bin =
      encodeOrdering (compareStateRadiusRat M i W q) := by
  unfold compareStateRadiusRatBits compareStateRadiusRat
  dsimp only
  have hle0_eq : boolOr q_neg (boolNot (isNonEmpty (stripTrailingFalse q_num_bin))) =
      if q ≤ 0 then [true] else [] := by
    rw [hq_neg, stripTrailingFalse_eq_natToBin, hq_num]
    by_cases hlt : q < 0
    · have hle : q ≤ 0 := le_of_lt hlt
      simp [hlt, hle, boolOr]
    · by_cases h0 : q = 0
      · subst h0
        simp [natToBin, isNonEmpty, boolNot, boolOr]
      · have hpos : 0 < q := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h0)
        have hnotle : ¬(q ≤ 0) := not_le.mpr hpos
        have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h0)
        have hne : natToBin q.num.natAbs ≠ [] := by
          intro hemp; have := binVal_natToBin q.num.natAbs; rw [hemp, binVal_nil] at this; exact hnum_ne this.symm
        have hnon : isNonEmpty (natToBin q.num.natAbs) = [true] := by
          cases h : natToBin q.num.natAbs with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        simp [hlt, hnotle, hnon, boolNot, boolOr]
  rw [hle0_eq]
  by_cases hq0 : q ≤ 0
  · simp [hq0, bitIf]
  · simp only [hq0, ↓reduceIte, bitIf_false]
    have hq_pos : 0 < q := not_le.mp hq0
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hden_pos : 0 < q.den := q.pos
    have hq_eq_div : q = ((q.num.natAbs : ℚ) / (q.den : ℚ)) := by
      have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (le_of_lt hnum_pos)
      have h2 : (q.num.natAbs : ℚ) = (q.num : ℚ) := by rw [← Int.cast_natCast, h1]
      rw [h2, Rat.num_div_den]
    set verts := reachableListComp M i
    set k := verts.length
    have hk_le_n : k ≤ n := by
      have hcard : k = (reachableFinsetComp M i).card := Finset.length_sort _
      rw [hcard]
      exact le_trans (Finset.card_le_univ _) (by simp)
    set A : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r c => (M (verts.get r) (verts.get c) : ℤ)
    have hA_le_W : ∀ r c : Fin k, (A r c).natAbs ≤ W := by
      intro r c
      have hle : M (verts.get r) (verts.get c) ≤ ∑ b, M (verts.get r) b :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact le_trans (by simpa [A] using hle) (hrow _)
    set Dsep := 2 * (2 * W) ^ (2 * n ^ 2)
    set Mmax := (q.num.natAbs * Dsep + q.den) + (q.den * Dsep) * W + 1
    have hDsep_pos : 1 ≤ Dsep := by
      dsimp [Dsep]; exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hMmax_lt_2w : Mmax < 2 ^ w.length := by
      cases hn0 : n with
      | zero => exact Fin.elim0 (hn0 ▸ i)
      | succ n' =>
        have h1 : Mmax < ((n + 1) ^ 2 * (Mmax + 1)) ^ n := by
          have hbase : Mmax + 1 ≤ (n + 1) ^ 2 * (Mmax + 1) :=
            Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.succ_pos _))
          calc Mmax < Mmax + 1 := Nat.lt_succ_self _
            _ ≤ (n + 1) ^ 2 * (Mmax + 1) := hbase
            _ = ((n + 1) ^ 2 * (Mmax + 1)) ^ 1 := (pow_one _).symm
            _ ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ n :=
              Nat.pow_le_pow_right (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)) (by omega)
        exact lt_trans h1 hw_big.1
    have hW_fad : ((k + 1) ^ 2 * (Mmax + 1)) ^ k < 2 ^ w.length := by
      have hbase : (k + 1) ^ 2 * (Mmax + 1) ≤ (n + 1) ^ 2 * (Mmax + 1) := by gcongr
      have hpos : 1 ≤ (n + 1) ^ 2 * (Mmax + 1) := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
      calc ((k + 1) ^ 2 * (Mmax + 1)) ^ k
          ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ k := Nat.pow_le_pow_left hbase k
        _ ≤ ((n + 1) ^ 2 * (Mmax + 1)) ^ n := Nat.pow_le_pow_right hpos hk_le_n
        _ < 2 ^ w.length := hw_big.1
    have hw1 : 1 ≤ w.length := by omega
    -- First matrix Q_int for q = q.num.natAbs / q.den
    set Qint : Matrix (Fin k) (Fin k) ℤ := (q.num.natAbs : ℤ) • 1 - (q.den : ℤ) • A
    have hQint_bound : ∀ r c : Fin k, (Qint r c).natAbs ≤ Mmax := by
      intro r c
      have hAc := hA_le_W r c
      have hle_a : q.num.natAbs ≤ q.num.natAbs * Dsep := Nat.le_mul_of_pos_right _ hDsep_pos
      have hle_b : q.den * (A r c).natAbs ≤ (q.den * Dsep) * W := by
        calc q.den * (A r c).natAbs ≤ q.den * W := Nat.mul_le_mul_left _ hAc
          _ ≤ (q.den * Dsep) * W := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hDsep_pos)
      by_cases hrc : r = c
      · subst hrc
        simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
        have htri : ((q.num.natAbs : ℤ) - (q.den : ℤ) * A r r).natAbs ≤
            q.num.natAbs + q.den * (A r r).natAbs := by
          have := Int.natAbs_sub_le (q.num.natAbs : ℤ) ((q.den : ℤ) * A r r)
          simpa [Int.natAbs_mul, Int.natAbs_abs] using this
        dsimp [Mmax]; omega
      · simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte, smul_eq_mul,
          mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
        dsimp [Mmax]; omega
    have hQ_enc : MatEncodes k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin) Qint := by
      apply shiftedIntMatBits_encodes k_u w A_b q_num_bin q_den_bin A q.num.natAbs q.den hA_enc hq_num hq_den
      · have : q.num.natAbs ≤ Mmax := by
          have := Nat.le_mul_of_pos_right q.num.natAbs hDsep_pos; dsimp [Mmax]; omega
        exact lt_of_le_of_lt this hMmax_lt_2w
      · have : q.den ≤ Mmax := by dsimp [Mmax]; omega
        exact lt_of_le_of_lt this hMmax_lt_2w
      · intro r c
        have hle : q.den * (A r c).natAbs ≤ Mmax := by
          have h1 : q.den * (A r c).natAbs ≤ (q.den * Dsep) * W :=
            le_trans (Nat.mul_le_mul_left _ (hA_le_W r c))
              (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hDsep_pos))
          dsimp [Mmax]; omega
        simpa using lt_of_le_of_lt hle hMmax_lt_2w
      · intro r
        have := hQint_bound r r
        simp only [Qint, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at this
        exact lt_of_le_of_lt this hMmax_lt_2w
    have hbr1 := shiftedRatMatrix_reindex_eq M i q.num.natAbs q.den hden_pos
    rw [← hq_eq_div] at hbr1
    have hM1 : isMMatrixIntBits k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin) =
        if isMMatrixRat M i q = true then [true] else [] := by
      rw [isMMatrixIntBits_eq k_u w _ Qint hQ_enc hQint_bound hW_fad hw1]
      exact if_congr hbr1.2.symm rfl rfl
    rw [hM1]
    by_cases hlt1 : isMMatrixRat M i q = true
    · simp [hlt1, bitIf]
    · simp only [hlt1]
      have hdet1 : isNonEmpty (detSignBits k_u w (shiftedIntMatBits k_u w A_b q_num_bin q_den_bin)) =
          if (shiftedRatMatrix M i q).det ≠ 0 then [true] else [] := by
        rw [detSignBits_eq k_u w _ Qint hQ_enc hQint_bound hW_fad hw1]
        by_cases hd : Qint.det = 0
        · have hdQ : ¬((shiftedRatMatrix M i q).det ≠ 0) := fun h => hbr1.1.mp h hd
          simp [hd, hdQ, signCode, isNonEmpty]
        · have hdQ : (shiftedRatMatrix M i q).det ≠ 0 := hbr1.1.mpr hd
          unfold signCode
          by_cases hp : 0 < Qint.det <;> simp [hd, hdQ, hp, isNonEmpty]
      rw [hdet1]
      by_cases hdQ : (shiftedRatMatrix M i q).det ≠ 0
      · simp [hdQ, bitIf]
      · simp only [hdQ, ↓reduceIte, bitIf_false]
        -- Second matrix Q'_int for q' = q + 1 / Dsep = (q.num.natAbs * Dsep + q.den) / (q.den * Dsep)
        have hexp_len : (unaryMul [true, true] (unaryMul n_u n_u)).length = 2 * n ^ 2 := by
          simp [unaryMul_length, hn, sq]
        have htwoW_val : binVal (false :: W_bin) = 2 * W := by
          simp [binVal, hW_bin]
        have hDsep_lt : Dsep < 2 ^ w.length := by
          have : Dsep ≤ Mmax := by
            have h1 : 1 ≤ q.num.natAbs := by omega
            have h2 : Dsep ≤ q.num.natAbs * Dsep := Nat.le_mul_of_pos_left _ h1
            dsimp [Mmax]; omega
          exact lt_of_le_of_lt this hMmax_lt_2w
        have hpow_lt : (2 * W) ^ (2 * n ^ 2) < 2 ^ w.length := by
          have : (2 * W) ^ (2 * n ^ 2) ≤ Dsep := by dsimp [Dsep]; omega
          exact lt_of_le_of_lt this hDsep_lt
        have htwoW_lt : 2 * W < 2 ^ w.length := by
          have h1 : 2 * W ≤ (2 * W) ^ (2 * n ^ 2) := by
            cases hn0 : n with
            | zero => exact Fin.elim0 (hn0 ▸ i)
            | succ n' =>
              have h1e : 1 ≤ 2 * (n' + 1) ^ 2 := by nlinarith
              calc 2 * W = (2 * W) ^ 1 := (pow_one _).symm
                _ ≤ (2 * W) ^ (2 * (n' + 1) ^ 2) := Nat.pow_le_pow_right (by omega) h1e
          exact lt_of_le_of_lt h1 hpow_lt
        have hDsep_raw : binVal (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))) = Dsep := by
          simp only [binVal]
          rw [powBinBits_val w (false :: W_bin) _ hw1 (by rw [htwoW_val, hexp_len]; exact hpow_lt) (by rw [htwoW_val]; exact htwoW_lt)]
          rw [htwoW_val, hexp_len]
          dsimp [Dsep]; ring
        have hDsep_bin_val : binVal (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))) = Dsep := by
          rw [padFalse_val_of_lt (hDsep_raw ▸ hDsep_lt), hDsep_raw]
        set a'Nat := q.num.natAbs * Dsep + q.den
        set b'Nat := q.den * Dsep
        have hb'_pos : 0 < b'Nat := Nat.mul_pos hden_pos hDsep_pos
        have ha'_lt : a'Nat < 2 ^ w.length := by
          have : a'Nat ≤ Mmax := by dsimp [a'Nat, Mmax]; omega
          exact lt_of_le_of_lt this hMmax_lt_2w
        have hb'_lt : b'Nat < 2 ^ w.length := by
          have : b'Nat ≤ Mmax := by
            have : b'Nat ≤ b'Nat * W := Nat.le_mul_of_pos_right _ hW1
            dsimp [b'Nat, Mmax] at this ⊢; omega
          exact lt_of_le_of_lt this hMmax_lt_2w
        have hnum_lt : q.num.natAbs < 2 ^ w.length := by
          have := Nat.le_mul_of_pos_right q.num.natAbs hDsep_pos
          exact lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
        have hden_lt : q.den < 2 ^ w.length := lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
        have hnum_p : binVal (padFalse w q_num_bin) = q.num.natAbs := by
          rw [padFalse_val_of_lt (hq_num ▸ hnum_lt), hq_num]
        have hden_p : binVal (padFalse w q_den_bin) = q.den := by
          rw [padFalse_val_of_lt (hq_den ▸ hden_lt), hq_den]
        have ha'_bin : binVal (addBits w (padFalse w (mulBits w (padFalse w q_num_bin)
            (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))))
            (padFalse w q_den_bin)) = a'Nat := by
          have hmul_val : binVal (mulBits w (padFalse w q_num_bin)
              (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))) =
              q.num.natAbs * Dsep := by
            rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hnum_p, hDsep_bin_val]
          have hmul_lt : q.num.natAbs * Dsep < 2 ^ w.length := lt_of_le_of_lt (by dsimp [a'Nat]; omega) ha'_lt
          have hmul_p : binVal (padFalse w (mulBits w (padFalse w q_num_bin)
              (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))))) =
              q.num.natAbs * Dsep := by
            rw [padFalse_val_of_lt (hmul_val ▸ hmul_lt), hmul_val]
          rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hmul_p, hden_p]
        have hb'_bin : binVal (mulBits w (padFalse w q_den_bin)
            (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))) = b'Nat := by
          rw [mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _)), hden_p, hDsep_bin_val]
        set Q'int : Matrix (Fin k) (Fin k) ℤ := (a'Nat : ℤ) • 1 - (b'Nat : ℤ) • A
        have hQ'int_bound : ∀ r c : Fin k, (Q'int r c).natAbs ≤ Mmax := by
          intro r c
          have hAc := hA_le_W r c
          have hle_b : b'Nat * (A r c).natAbs ≤ b'Nat * W := Nat.mul_le_mul_left _ hAc
          by_cases hrc : r = c
          · subst hrc
            simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one]
            have htri : ((a'Nat : ℤ) - (b'Nat : ℤ) * A r r).natAbs ≤ a'Nat + b'Nat * (A r r).natAbs := by
              have := Int.natAbs_sub_le (a'Nat : ℤ) ((b'Nat : ℤ) * A r r)
              simpa [Int.natAbs_mul] using this
            dsimp [Mmax, a'Nat, b'Nat] at htri hle_b ⊢; omega
          · simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hrc, ↓reduceIte, smul_eq_mul,
              mul_zero, zero_sub, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
            dsimp [Mmax, b'Nat] at hle_b ⊢; omega
        have hQ'_enc : MatEncodes k_u w
            (shiftedIntMatBits k_u w A_b
              (addBits w (padFalse w (mulBits w (padFalse w q_num_bin)
                (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u))))))
                (padFalse w q_den_bin))
              (mulBits w (padFalse w q_den_bin)
                (padFalse w (false :: powBinBits w (false :: W_bin) (unaryMul [true, true] (unaryMul n_u n_u)))))) Q'int := by
          apply shiftedIntMatBits_encodes k_u w A_b _ _ A a'Nat b'Nat hA_enc ha'_bin hb'_bin ha'_lt hb'_lt
          · intro r c
            have hle : b'Nat * (A r c).natAbs ≤ Mmax := by
              have h1 := Nat.mul_le_mul_left b'Nat (hA_le_W r c)
              dsimp [Mmax, b'Nat] at h1 ⊢; omega
            simpa using lt_of_le_of_lt hle hMmax_lt_2w
          · intro r
            have := hQ'int_bound r r
            simp only [Q'int, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one] at this
            exact lt_of_le_of_lt this hMmax_lt_2w
        have hq'_eq : q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2)) = (a'Nat : ℚ) / (b'Nat : ℚ) := by
          rw [hq_eq_div]
          have hDsepQ : (Dsep : ℚ) = 2 * (2 * (W : ℚ)) ^ (2 * n ^ 2) := by
            dsimp [Dsep]; push_cast; rfl
          have hD_ne : (Dsep : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [← hDsepQ]
          dsimp [a'Nat, b'Nat]
          push_cast
          field_simp [hD_ne, hden_ne]
        have hbr2 := shiftedRatMatrix_reindex_eq M i a'Nat b'Nat hb'_pos
        rw [← hq'_eq] at hbr2
        rw [isMMatrixIntBits_eq k_u w _ Q'int hQ'_enc hQ'int_bound hW_fad hw1]
        rw [if_congr hbr2.2.symm rfl rfl]
        by_cases heq2 : isMMatrixRat M i (q + 1 / (2 * (2 * (W : ℚ)) ^ (2 * n ^ 2))) = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd heq2 h), ite_eq_left_iff.mpr (fun h => absurd heq2 h)]; rfl
        · rw [ite_eq_right_iff.mpr (fun h => absurd h heq2), ite_eq_right_iff.mpr (fun h => absurd h heq2)]; rfl

theorem compareStateRadiusRatBits_bitPoly8 :
    BitPoly (fun v : Fin 8 → List Bool =>
      compareStateRadiusRatBits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  have hqle0 : BitPoly (fun v : Fin 8 → List Bool =>
      boolOr (v 5) (boolNot (isNonEmpty (stripTrailingFalse (v 6))))) :=
    BitPoly.boolOr (BitPoly.proj 5)
      (BitPoly.boolNot (BitPoly.isNonEmpty (BitPoly.stripTrailingFalse (BitPoly.proj 6))))
  have hQ : BitPoly (fun v : Fin 8 → List Bool =>
      shiftedIntMatBits (v 0) (v 1) (v 2) (v 6) (v 7)) :=
    BitPoly.shiftedIntMatBits (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 2) (BitPoly.proj 6) (BitPoly.proj 7)
  have hexp : BitPoly (fun v : Fin 8 → List Bool =>
      unaryMul [true, true] (unaryMul (v 3) (v 3))) :=
    BitPolyFaddeev.BitPoly.unaryMul (BitPoly.const [true, true])
      (BitPolyFaddeev.BitPoly.unaryMul (BitPoly.proj 3) (BitPoly.proj 3))
  have hDsep : BitPoly (fun v : Fin 8 → List Bool =>
      padFalse (v 1) (false :: powBinBits (v 1) (false :: v 4) (unaryMul [true, true] (unaryMul (v 3) (v 3))))) :=
    BitPoly.padFalse (BitPoly.proj 1)
      (BitPoly.cons false (BitPoly.powBinBits (BitPoly.proj 1) (BitPoly.cons false (BitPoly.proj 4)) hexp))
  have hqnum_p : BitPoly (fun v : Fin 8 → List Bool => padFalse (v 1) (v 6)) :=
    BitPoly.padFalse (BitPoly.proj 1) (BitPoly.proj 6)
  have hqden_p : BitPoly (fun v : Fin 8 → List Bool => padFalse (v 1) (v 7)) :=
    BitPoly.padFalse (BitPoly.proj 1) (BitPoly.proj 7)
  have ha' : BitPoly (fun v : Fin 8 → List Bool =>
      addBits (v 1) (padFalse (v 1) (mulBits (v 1) (padFalse (v 1) (v 6))
        (padFalse (v 1) (false :: powBinBits (v 1) (false :: v 4) (unaryMul [true, true] (unaryMul (v 3) (v 3)))))))
        (padFalse (v 1) (v 7))) :=
    BitPoly.addBits (BitPoly.proj 1)
      (BitPoly.padFalse (BitPoly.proj 1) (BitPoly.mulBits (BitPoly.proj 1) hqnum_p hDsep)) hqden_p
  have hb' : BitPoly (fun v : Fin 8 → List Bool =>
      mulBits (v 1) (padFalse (v 1) (v 7))
        (padFalse (v 1) (false :: powBinBits (v 1) (false :: v 4) (unaryMul [true, true] (unaryMul (v 3) (v 3)))))) :=
    BitPoly.mulBits (BitPoly.proj 1) hqden_p hDsep
  have hQ' : BitPoly (fun v : Fin 8 → List Bool =>
      shiftedIntMatBits (v 0) (v 1) (v 2)
        (addBits (v 1) (padFalse (v 1) (mulBits (v 1) (padFalse (v 1) (v 6))
          (padFalse (v 1) (false :: powBinBits (v 1) (false :: v 4) (unaryMul [true, true] (unaryMul (v 3) (v 3)))))))
          (padFalse (v 1) (v 7)))
        (mulBits (v 1) (padFalse (v 1) (v 7))
          (padFalse (v 1) (false :: powBinBits (v 1) (false :: v 4) (unaryMul [true, true] (unaryMul (v 3) (v 3))))))) :=
    BitPoly.shiftedIntMatBits (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 2) ha' hb'
  exact BitPoly.bitIf hqle0 (BitPoly.const (encodeOrdering Ordering.gt))
    (BitPoly.bitIf (BitPoly.isMMatrixIntBits (BitPoly.proj 0) (BitPoly.proj 1) hQ)
      (BitPoly.const (encodeOrdering Ordering.lt))
      (BitPoly.bitIf (BitPoly.isNonEmpty (BitPoly.detSignBits (BitPoly.proj 0) (BitPoly.proj 1) hQ))
        (BitPoly.const (encodeOrdering Ordering.gt))
        (BitPoly.bitIf (BitPoly.isMMatrixIntBits (BitPoly.proj 0) (BitPoly.proj 1) hQ')
          (BitPoly.const (encodeOrdering Ordering.eq))
          (BitPoly.const (encodeOrdering Ordering.gt)))))

theorem BitPoly.compareStateRadiusRatBits {m : ℕ}
    {fk fw fA fn fW fqn fqnum fqden : (Fin m → List Bool) → List Bool}
    (hfk : BitPoly fk) (hfw : BitPoly fw) (hfA : BitPoly fA) (hfn : BitPoly fn)
    (hfW : BitPoly fW) (hfqn : BitPoly fqn) (hfqnum : BitPoly fqnum) (hfqden : BitPoly fqden) :
    BitPoly (fun v => compareStateRadiusRatBits (fk v) (fw v) (fA v) (fn v) (fW v) (fqn v) (fqnum v) (fqden v)) :=
  BitPoly.comp (hs := fun j : Fin 8 => match j with
      | 0 => fk | 1 => fw | 2 => fA | 3 => fn | 4 => fW | 5 => fqn | 6 => fqnum | 7 => fqden)
    compareStateRadiusRatBits_bitPoly8
    (fun j => by fin_cases j <;> assumption)

end BitPolyThreshold
end TM2
end EntropyGames
