import EntropyGames.TM2.BitPolyDyadicMath
import EntropyGames.TM2.BitPolyFaddeevBits

/-!
# Stage E3b: `BitPoly` Realization of Fixed-Point `exp`, `log`, and Quantization

This module implements the pure unsigned `ℕ` fixed-point primitives from
`EntropyGames.TM2.BitPolyDyadicMath` inside Cobham's `BitPoly` algebra:
- `dropUnary` (right bit-shift / exact division by `2^u`), `pow2Bits`, `minBits`, `maxBits`
- `expNegSmallFPLoopBits`, `expNegSmallFPBits`, `sqLoopFPBits`, `expNegFPBits`
- `logSmallFPLoopBits`, `logSmallFPBits`, `logReduceLoopBits`, `logFPBits`
- `quantizeYBits`

Every primitive is proved both:
1. To lie in `BitPoly` (with explicit constant-length loop states), and
2. To agree bit-for-bit (`binVal ... = ...`) with the corresponding mathematical
   fixed-point function in `EntropyGames.TM2.BitPolyDyadicMath` whenever the
   working bit-width `w.length` accommodates the intermediate values.
-/

namespace EntropyGames
namespace TM2
namespace BitPolyDyadicBits

set_option autoImplicit false

open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadic

/-! ## 1. Shift, Power-of-2, Tuple, and Min/Max Primitives -/

private lemma tupleLen_le_fin {m : ℕ} (v : Fin m → List Bool) (i : Fin m) :
    (v i).length ≤ tupleLen v := by
  unfold tupleLen
  exact Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Right-shift a little-endian binary word `x` by `u.length` bits (`x.drop u.length`). -/
def dropUnary (u x : List Bool) : List Bool :=
  fixedLoop (fun _ acc => acc.tail) x u

theorem dropUnary_eq (u x : List Bool) : dropUnary u x = x.drop u.length := by
  induction u with
  | nil => simp [dropUnary, fixedLoop]
  | cons _ us ih =>
    simp only [dropUnary, fixedLoop, List.length_cons] at ih ⊢
    rw [ih, List.tail_drop]

theorem dropUnary_length_le (u x : List Bool) : (dropUnary u x).length ≤ x.length := by
  rw [dropUnary_eq, List.length_drop]
  exact Nat.sub_le _ _

theorem binVal_tail (x : List Bool) : binVal x.tail = binVal x / 2 := by
  cases x with
  | nil => rfl
  | cons b bs =>
    simp only [List.tail_cons, binVal_cons]
    cases b
    · simp
    · simp; omega

theorem binVal_drop (x : List Bool) (k : ℕ) : binVal (x.drop k) = binVal x / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.tail_drop, binVal_tail, ih, Nat.div_div_eq_div_mul, ← pow_succ]

theorem dropUnary_val (u x : List Bool) : binVal (dropUnary u x) = binVal x / 2 ^ u.length := by
  rw [dropUnary_eq, binVal_drop]

theorem dropUnary_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => dropUnary (v 0) (v 1)) := by
  have hstep : BitPoly (fun w : Fin 4 → List Bool => (w 1).tail) :=
    BitPoly.tail (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.proj 1) hstep (fun c v => by
    change (fixedLoop (fun _ acc => acc.tail) (v 1) c).length ≤ _
    have h1 : (fixedLoop (fun _ acc => acc.tail) (v 1) c).length ≤ (v 1).length :=
      dropUnary_length_le c (v 1)
    have h2 : (v 1).length ≤ tupleLen v := tupleLen_le_fin v 1
    simp only [one_mul, pow_one]
    omega)

theorem dropUnary_bitPoly {m : ℕ} {u x : (Fin m → List Bool) → List Bool}
    (hu : BitPoly u) (hx : BitPoly x) :
    BitPoly (fun v => BitPolyDyadicBits.dropUnary (u v) (x v)) :=
  BitPoly.comp2 dropUnary_bitPoly2 hu hx

/-- Unpack first `w.length` bits of `a ++ rest` when `a.length = w.length`. -/
theorem padFalse_append_left {w a rest : List Bool} (ha : a.length = w.length) :
    padFalse w (a ++ rest) = a := by
  unfold padFalse
  rw [List.append_assoc, List.take_left' ha]

/-- Unpack `rest` from `a ++ rest` when `a.length = w.length`. -/
theorem dropUnary_append_left {w a rest : List Bool} (ha : a.length = w.length) :
    dropUnary w (a ++ rest) = rest := by
  rw [dropUnary_eq, ← ha, List.drop_left]

/-- Exact little-endian representation of `2 ^ p_u.length`. -/
def pow2Bits (p_u : List Bool) : List Bool :=
  replicateFalse p_u ++ [true]

theorem pow2Bits_length (p_u : List Bool) : (pow2Bits p_u).length = p_u.length + 1 := by
  simp [pow2Bits, replicateFalse]

theorem pow2Bits_val (p_u : List Bool) : binVal (pow2Bits p_u) = 2 ^ p_u.length := by
  simp [pow2Bits, replicateFalse, binVal_append, binVal_replicate_false, binVal]

theorem pow2Bits_bitPoly {m : ℕ} {p_u : (Fin m → List Bool) → List Bool} (hp : BitPoly p_u) :
    BitPoly (fun v => BitPolyDyadicBits.pow2Bits (p_u v)) :=
  BitPoly.append (BitPoly.replicateFalse hp) (BitPoly.const [true])

/-- Fixed-width minimum of two unsigned binary words. -/
def minBits (w a b : List Bool) : List Bool :=
  bitIf (leBits w a b) (padFalse w a) (padFalse w b)

theorem minBits_length (w a b : List Bool) : (minBits w a b).length = w.length := by
  unfold minBits
  rw [leBits_eq]
  split_ifs <;> simp [bitIf, padFalse_length]

theorem minBits_val {w a b : List Bool}
    (ha : a.length ≤ w.length) (hb : b.length ≤ w.length) :
    binVal (minBits w a b) = min (binVal a) (binVal b) := by
  unfold minBits
  rw [leBits_eq]
  split_ifs with h
  · rw [bitIf_true, padFalse_val_of_le ha]
    have hle : binVal a ≤ binVal b := by
      rwa [List.take_of_length_le ha, List.take_of_length_le hb] at h
    exact (Nat.min_eq_left hle).symm
  · rw [bitIf_false, padFalse_val_of_le hb]
    have hgt : binVal b ≤ binVal a := by
      rw [List.take_of_length_le ha, List.take_of_length_le hb] at h
      omega
    exact (Nat.min_eq_right hgt).symm

theorem minBits_bitPoly {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyDyadicBits.minBits (w v) (a v) (b v)) :=
  BitPoly.bitIf (BitPoly.leBits hw ha hb) (BitPoly.padFalse hw ha) (BitPoly.padFalse hw hb)

/-- Fixed-width maximum of two unsigned binary words. -/
def maxBits (w a b : List Bool) : List Bool :=
  bitIf (leBits w a b) (padFalse w b) (padFalse w a)

theorem maxBits_length (w a b : List Bool) : (maxBits w a b).length = w.length := by
  unfold maxBits
  rw [leBits_eq]
  split_ifs <;> simp [bitIf, padFalse_length]

theorem maxBits_val {w a b : List Bool}
    (ha : a.length ≤ w.length) (hb : b.length ≤ w.length) :
    binVal (maxBits w a b) = max (binVal a) (binVal b) := by
  unfold maxBits
  rw [leBits_eq]
  split_ifs with h
  · rw [bitIf_true, padFalse_val_of_le hb]
    have hle : binVal a ≤ binVal b := by
      rwa [List.take_of_length_le ha, List.take_of_length_le hb] at h
    exact (Nat.max_eq_right hle).symm
  · rw [bitIf_false, padFalse_val_of_le ha]
    have hgt : binVal b ≤ binVal a := by
      rw [List.take_of_length_le ha, List.take_of_length_le hb] at h
      omega
    exact (Nat.max_eq_left hgt).symm

theorem maxBits_bitPoly {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyDyadicBits.maxBits (w v) (a v) (b v)) :=
  BitPoly.bitIf (BitPoly.leBits hw ha hb) (BitPoly.padFalse hw hb) (BitPoly.padFalse hw ha)

/-! ## 2. Fixed-Point `exp(-U / 2^P)` in `BitPoly` -/

/-- One step of the pair-grouped alternating Taylor loop for `exp(-z / 2^P)`.
State layout: `acc ++ term ++ idx`, each of length `w.length` (total `3 * w.length`). -/
def expNegSmallStepBits (w p_u z st : List Bool) : List Bool :=
  let w2 := w ++ w
  let acc := padFalse w st
  let term := padFalse w (dropUnary w st)
  let idx := dropUnary w2 st
  let idx1 := padFalse w (addBits w idx [true])
  let idx2 := padFalse w (addBits w idx [false, true])
  let prod1 := mulBits w term z
  let den1 := padFalse w2 (replicateFalse p_u ++ idx1)
  let term1 := padFalse w (divBits w2 prod1 den1)
  let prod2 := mulBits w term1 z
  let den2 := padFalse w2 (replicateFalse p_u ++ idx2)
  let term2 := padFalse w (divBits w2 prod2 den2)
  let diff := subBits w term term1
  let acc' := padFalse w (addBits w acc diff)
  acc' ++ term2 ++ idx2

theorem expNegSmallStepBits_length (w p_u z st : List Bool) :
    (expNegSmallStepBits w p_u z st).length = 3 * w.length := by
  unfold expNegSmallStepBits
  simp only [List.length_append, padFalse_length]
  omega

theorem expNegSmallStepBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => expNegSmallStepBits (v 0) (v 1) (v 2) (v 3)) := by
  unfold expNegSmallStepBits
  dsimp only
  have hw := BitPoly.proj (m := 4) 0
  have hp := BitPoly.proj (m := 4) 1
  have hz := BitPoly.proj (m := 4) 2
  have hst := BitPoly.proj (m := 4) 3
  have hw2 := BitPoly.append hw hw
  have hacc := BitPoly.padFalse hw hst
  have hterm := BitPoly.padFalse hw (dropUnary_bitPoly hw hst)
  have hidx := dropUnary_bitPoly hw2 hst
  have hidx1 := BitPoly.padFalse hw (BitPoly.addBits hw hidx (BitPoly.const [true]))
  have hidx2 := BitPoly.padFalse hw (BitPoly.addBits hw hidx (BitPoly.const [false, true]))
  have hprod1 := BitPoly.mulBits hw hterm hz
  have hden1 := BitPoly.padFalse hw2 (BitPoly.append (BitPoly.replicateFalse hp) hidx1)
  have hterm1 := BitPoly.padFalse hw (BitPoly.divBits hw2 hprod1 hden1)
  have hprod2 := BitPoly.mulBits hw hterm1 hz
  have hden2 := BitPoly.padFalse hw2 (BitPoly.append (BitPoly.replicateFalse hp) hidx2)
  have hterm2 := BitPoly.padFalse hw (BitPoly.divBits hw2 hprod2 hden2)
  have hdiff := BitPoly.subBits hw hterm hterm1
  have hacc' := BitPoly.padFalse hw (BitPoly.addBits hw hacc hdiff)
  exact BitPoly.append (BitPoly.append hacc' hterm2) hidx2

/-- Pair-grouped alternating Taylor loop for `exp(-z / 2^P)` in `BitPoly`. -/
def expNegSmallFPLoopBits (w p_u z n_u : List Bool) : List Bool :=
  let init := replicateFalse w ++ padFalse w (pow2Bits p_u) ++ replicateFalse w
  fixedLoop (fun _ st => expNegSmallStepBits w p_u z st) init n_u

theorem expNegSmallFPLoopBits_length (w p_u z n_u : List Bool) :
    (expNegSmallFPLoopBits w p_u z n_u).length = 3 * w.length := by
  unfold expNegSmallFPLoopBits
  cases n_u with
  | nil => simp [fixedLoop, replicateFalse, padFalse_length]; omega
  | cons _ _ => exact expNegSmallStepBits_length _ _ _ _

theorem expNegSmallFPLoopBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => expNegSmallFPLoopBits (v 0) (v 1) (v 2) (v 3)) := by
  unfold expNegSmallFPLoopBits
  have hinit : BitPoly (fun v : Fin 4 → List Bool =>
      replicateFalse (v 0) ++ padFalse (v 0) (pow2Bits (v 1)) ++ replicateFalse (v 0)) :=
    BitPoly.append (BitPoly.append (BitPoly.replicateFalse (BitPoly.proj 0))
      (BitPoly.padFalse (BitPoly.proj 0) (pow2Bits_bitPoly (BitPoly.proj 1))))
      (BitPoly.replicateFalse (BitPoly.proj 0))
  have hstep : BitPoly (fun w : Fin 6 → List Bool =>
      expNegSmallStepBits (w 2) (w 3) (w 4) (w 1)) :=
    BitPoly.comp4 expNegSmallStepBits_bitPoly4
      (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4) (BitPoly.proj 1)
  exact BitPoly.fixedLoop 3 1 (BitPoly.proj 3) hinit hstep (fun c v => by
    change (fixedLoop (fun _ st => expNegSmallStepBits (v 0) (v 1) (v 2) st)
        (replicateFalse (v 0) ++ padFalse (v 0) (pow2Bits (v 1)) ++ replicateFalse (v 0)) c).length ≤ _
    have hlen : (fixedLoop (fun _ st => expNegSmallStepBits (v 0) (v 1) (v 2) st)
        (replicateFalse (v 0) ++ padFalse (v 0) (pow2Bits (v 1)) ++ replicateFalse (v 0)) c).length =
        3 * (v 0).length := expNegSmallFPLoopBits_length (v 0) (v 1) (v 2) c
    have hv0 : (v 0).length ≤ tupleLen v := tupleLen_le_fin v 0
    rw [hlen]; simp only [pow_one]; omega)

private lemma expNegSmallFPLoop_bounds (z P j : ℕ) (hz : z ≤ 2 ^ P) :
    (expNegSmallFPLoop z P j).1 ≤ j * 2 ^ P ∧
    (expNegSmallFPLoop z P j).2.1 ≤ 2 ^ P ∧
    (expNegSmallFPLoop z P j).2.2 = 2 * j := by
  induction j with
  | zero => simp [expNegSmallFPLoop]
  | succ j ih =>
    rcases ih with ⟨hacc, hterm, hidx⟩
    set r := expNegSmallFPLoop z P j
    have hterm1 : (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P) ≤ r.2.1 := by
      apply Nat.div_le_of_le_mul
      calc r.2.1 * z ≤ r.2.1 * 2 ^ P := Nat.mul_le_mul_left _ hz
        _ = 1 * 2 ^ P * r.2.1 := by ring
        _ ≤ (r.2.2 + 1) * 2 ^ P * r.2.1 := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            omega
    have hterm2 : ((r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P) * z) / ((r.2.2 + 2) * 2 ^ P) ≤ 2 ^ P := by
      apply Nat.div_le_of_le_mul
      have h1 : (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P) ≤ 2 ^ P := le_trans hterm1 hterm
      calc (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P) * z ≤ 2 ^ P * 2 ^ P := Nat.mul_le_mul h1 hz
        _ = 1 * 2 ^ P * 2 ^ P := by ring
        _ ≤ (r.2.2 + 2) * 2 ^ P * 2 ^ P := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            omega
    change (r.1 + (r.2.1 - (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P))) ≤ (j + 1) * 2 ^ P ∧
      (((r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P)) * z) / ((r.2.2 + 2) * 2 ^ P) ≤ 2 ^ P ∧
      r.2.2 + 2 = 2 * (j + 1)
    refine ⟨?_, hterm2, by omega⟩
    have hsub : r.2.1 - (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P) ≤ r.2.1 := Nat.sub_le _ _
    have : r.1 + (r.2.1 - (r.2.1 * z) / ((r.2.2 + 1) * 2 ^ P)) ≤ j * 2 ^ P + 2 ^ P := by omega
    simpa [Nat.succ_mul] using this

theorem expNegSmallFPLoopBits_val (w p_u z n_u : List Bool)
    (hz_len : z.length ≤ w.length)
    (hz_le : binVal z ≤ 2 ^ p_u.length)
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_acc : n_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * n_u.length + 2 < 2 ^ w.length) :
    let st := expNegSmallFPLoopBits w p_u z n_u
    let r := expNegSmallFPLoop (binVal z) p_u.length n_u.length
    binVal (padFalse w st) = r.1 ∧
    binVal (padFalse w (dropUnary w st)) = r.2.1 ∧
    binVal (dropUnary (w ++ w) st) = r.2.2 := by
  induction n_u with
  | nil =>
    simp only [expNegSmallFPLoopBits, fixedLoop, List.length_nil, expNegSmallFPLoop]
    have hrep : (replicateFalse w).length = w.length := by simp [replicateFalse]
    have hpad : (padFalse w (pow2Bits p_u)).length = w.length := padFalse_length _ _
    have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h1 : padFalse w (replicateFalse w ++ padFalse w (pow2Bits p_u) ++ replicateFalse w) =
        replicateFalse w := by
      rw [List.append_assoc]; exact padFalse_append_left hrep
    have h2 : padFalse w (dropUnary w (replicateFalse w ++ padFalse w (pow2Bits p_u) ++ replicateFalse w)) =
        padFalse w (pow2Bits p_u) := by
      rw [List.append_assoc, dropUnary_append_left hrep]
      exact padFalse_append_left hpad
    have h3 : dropUnary (w ++ w) (replicateFalse w ++ padFalse w (pow2Bits p_u) ++ replicateFalse w) =
        replicateFalse w := by
      have hlen2 : (replicateFalse w ++ padFalse w (pow2Bits p_u)).length = (w ++ w).length := by
        simp [replicateFalse, padFalse_length]
      exact dropUnary_append_left hlen2
    rw [h1, h2, h3]
    refine ⟨by simp [replicateFalse, binVal_replicate_false], ?_, by simp [replicateFalse, binVal_replicate_false]⟩
    rw [padFalse_val_of_lt (by rw [pow2Bits_val]; exact h2p_lt), pow2Bits_val]
  | cons b ns ih =>
    have hw_acc' : ns.length * 2 ^ p_u.length < 2 ^ w.length := by
      have : ns.length * 2 ^ p_u.length ≤ (ns.length + 1) * 2 ^ p_u.length :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      simp only [List.length_cons] at hw_acc; omega
    have hw_idx' : 2 * ns.length + 2 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_idx; omega
    obtain ⟨hacc, hterm, hidx⟩ := ih hw_acc' hw_idx'
    obtain ⟨hb_acc, hb_term, hb_idx⟩ := expNegSmallFPLoop_bounds (binVal z) p_u.length ns.length hz_le
    set st := expNegSmallFPLoopBits w p_u z ns
    set r := expNegSmallFPLoop (binVal z) p_u.length ns.length
    have hst_len : st.length = 3 * w.length := expNegSmallFPLoopBits_length w p_u z ns
    have hidx_len : (dropUnary (w ++ w) st).length = w.length := by
      rw [dropUnary_eq, List.length_drop, hst_len, List.length_append]; omega
    have h1_len : ([true] : List Bool).length ≤ w.length := by simp; omega
    have h2_len : ([false, true] : List Bool).length ≤ w.length := by simp; omega
    have hidx1_lt : r.2.2 + 1 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_idx; omega
    have hidx2_lt : r.2.2 + 2 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_idx; omega
    have hidx1_val : binVal (padFalse w (addBits w (dropUnary (w ++ w) st) [true])) = r.2.2 + 1 := by
      rw [padFalse_val_of_lt]
      · rw [addBits_val_of_le (le_of_eq hidx_len) h1_len, hidx]; rfl
      · rw [addBits_val_of_le (le_of_eq hidx_len) h1_len, hidx]; exact hidx1_lt
    have hidx2_val : binVal (padFalse w (addBits w (dropUnary (w ++ w) st) [false, true])) = r.2.2 + 2 := by
      rw [padFalse_val_of_lt]
      · rw [addBits_val_of_le (le_of_eq hidx_len) h2_len, hidx]; rfl
      · rw [addBits_val_of_le (le_of_eq hidx_len) h2_len, hidx]; exact hidx2_lt
    have hden1_len : (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [true])).length ≤
        (w ++ w).length := by
      simp [replicateFalse, padFalse_length]; omega
    have hden2_len : (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [false, true])).length ≤
        (w ++ w).length := by
      simp [replicateFalse, padFalse_length]; omega
    have hden1_val : binVal (padFalse (w ++ w) (replicateFalse p_u ++
        padFalse w (addBits w (dropUnary (w ++ w) st) [true]))) = (r.2.2 + 1) * 2 ^ p_u.length := by
      rw [padFalse_val_of_le hden1_len, binVal_append, replicateFalse, binVal_replicate_false, zero_add,
        List.length_replicate, hidx1_val, mul_comm]
    have hden2_val : binVal (padFalse (w ++ w) (replicateFalse p_u ++
        padFalse w (addBits w (dropUnary (w ++ w) st) [false, true]))) = (r.2.2 + 2) * 2 ^ p_u.length := by
      rw [padFalse_val_of_le hden2_len, binVal_append, replicateFalse, binVal_replicate_false, zero_add,
        List.length_replicate, hidx2_val, mul_comm]
    have hprod1_len : (mulBits w (padFalse w (dropUnary w st)) z).length = (w ++ w).length := by
      rw [mulBits_length, List.length_append]; omega
    have hprod1_val : binVal (mulBits w (padFalse w (dropUnary w st)) z) = r.2.1 * binVal z := by
      rw [mulBits_val (le_of_eq (padFalse_length _ _)) hz_len, hterm]
    have hterm1_div : binVal (divBits (w ++ w) (mulBits w (padFalse w (dropUnary w st)) z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [true])))) =
        (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) := by
      rw [divBits_val (le_of_eq hprod1_len) (le_of_eq (padFalse_length _ _))
        (by rw [hden1_val]; positivity), hprod1_val, hden1_val]
    have hterm1_le : (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) ≤ r.2.1 := by
      apply Nat.div_le_of_le_mul
      calc r.2.1 * binVal z ≤ r.2.1 * 2 ^ p_u.length := Nat.mul_le_mul_left _ hz_le
        _ = 1 * 2 ^ p_u.length * r.2.1 := by ring
        _ ≤ (r.2.2 + 1) * 2 ^ p_u.length * r.2.1 := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hterm1_val : binVal (padFalse w (divBits (w ++ w) (mulBits w (padFalse w (dropUnary w st)) z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [true]))))) =
        (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) := by
      rw [padFalse_val_of_lt (by rw [hterm1_div]; omega), hterm1_div]
    set t1Bits := padFalse w (divBits (w ++ w) (mulBits w (padFalse w (dropUnary w st)) z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [true]))))
    have hprod2_len : (mulBits w t1Bits z).length = (w ++ w).length := by
      rw [mulBits_length, List.length_append]; omega
    have hprod2_val : binVal (mulBits w t1Bits z) =
        ((r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) * binVal z := by
      rw [mulBits_val (le_of_eq (padFalse_length _ _)) hz_len, hterm1_val]
    have hterm2_div : binVal (divBits (w ++ w) (mulBits w t1Bits z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [false, true])))) =
        (((r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) * binVal z) / ((r.2.2 + 2) * 2 ^ p_u.length) := by
      rw [divBits_val (le_of_eq hprod2_len) (le_of_eq (padFalse_length _ _))
        (by rw [hden2_val]; positivity), hprod2_val, hden2_val]
    have hterm2_le : (((r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) * binVal z) /
        ((r.2.2 + 2) * 2 ^ p_u.length) ≤ 2 ^ p_u.length := by
      apply Nat.div_le_of_le_mul
      have h1 : (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) ≤ 2 ^ p_u.length := le_trans hterm1_le hb_term
      calc _ ≤ 2 ^ p_u.length * 2 ^ p_u.length := Nat.mul_le_mul h1 hz_le
        _ = 1 * 2 ^ p_u.length * 2 ^ p_u.length := by ring
        _ ≤ (r.2.2 + 2) * 2 ^ p_u.length * 2 ^ p_u.length := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
    have hterm2_val : binVal (padFalse w (divBits (w ++ w) (mulBits w t1Bits z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [false, true]))))) =
        (((r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) * binVal z) / ((r.2.2 + 2) * 2 ^ p_u.length) := by
      rw [padFalse_val_of_lt (by rw [hterm2_div]; omega), hterm2_div]
    have hdiff_val : binVal (subBits w (padFalse w (dropUnary w st)) t1Bits) =
        r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) := by
      rw [subBits_val, List.take_of_length_le (le_of_eq (padFalse_length _ _)),
        List.take_of_length_le (le_of_eq (padFalse_length _ _)), hterm, hterm1_val]
    have hacc'_lt : r.1 + (r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) < 2 ^ w.length := by
      have hsub : r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length) ≤ r.2.1 := Nat.sub_le _ _
      have hsum : r.1 + (r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) ≤
          (ns.length + 1) * 2 ^ p_u.length := by
        calc r.1 + (r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length))
            ≤ ns.length * 2 ^ p_u.length + 2 ^ p_u.length := Nat.add_le_add hb_acc (le_trans hsub hb_term)
          _ = (ns.length + 1) * 2 ^ p_u.length := (Nat.succ_mul _ _).symm
      simp only [List.length_cons] at hw_acc; omega
    have hacc'_val : binVal (padFalse w (addBits w (padFalse w st)
        (subBits w (padFalse w (dropUnary w st)) t1Bits))) =
        r.1 + (r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) := by
      rw [padFalse_val_of_lt]
      · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (subBits_length _ _ _)),
          hacc, hdiff_val]
      · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (subBits_length _ _ _)),
          hacc, hdiff_val]; exact hacc'_lt
    have hstep_eq : expNegSmallFPLoopBits w p_u z (b :: ns) = expNegSmallStepBits w p_u z st := rfl
    have hr_eq : expNegSmallFPLoop (binVal z) p_u.length (b :: ns).length =
        (r.1 + (r.2.1 - (r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)),
         (((r.2.1 * binVal z) / ((r.2.2 + 1) * 2 ^ p_u.length)) * binVal z) / ((r.2.2 + 2) * 2 ^ p_u.length),
         r.2.2 + 2) := rfl
    dsimp only
    rw [hstep_eq, hr_eq]
    unfold expNegSmallStepBits
    dsimp only
    have hL1 : (padFalse w (addBits w (padFalse w st) (subBits w (padFalse w (dropUnary w st)) t1Bits))).length = w.length :=
      padFalse_length _ _
    have hL2 : (padFalse w (divBits (w ++ w) (mulBits w t1Bits z)
        (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [false, true]))))).length = w.length :=
      padFalse_length _ _
    have hL12 : (padFalse w (addBits w (padFalse w st) (subBits w (padFalse w (dropUnary w st)) t1Bits)) ++
        padFalse w (divBits (w ++ w) (mulBits w t1Bits z)
          (padFalse (w ++ w) (replicateFalse p_u ++ padFalse w (addBits w (dropUnary (w ++ w) st) [false, true]))))).length =
        (w ++ w).length := by
      rw [List.length_append, hL1, hL2, List.length_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.append_assoc, padFalse_append_left hL1]; exact hacc'_val
    · rw [List.append_assoc, dropUnary_append_left hL1, padFalse_append_left hL2]; exact hterm2_val
    · rw [dropUnary_append_left hL12]; exact hidx2_val

/-- Fixed-point `expNegSmallFP` in `BitPoly`. -/
def expNegSmallFPBits (w p_u z n_u : List Bool) : List Bool :=
  minBits w (padFalse w (pow2Bits p_u)) (padFalse w (expNegSmallFPLoopBits w p_u z n_u))

theorem expNegSmallFPBits_length (w p_u z n_u : List Bool) :
    (expNegSmallFPBits w p_u z n_u).length = w.length :=
  minBits_length _ _ _

theorem expNegSmallFPBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => expNegSmallFPBits (v 0) (v 1) (v 2) (v 3)) :=
  minBits_bitPoly (BitPoly.proj 0)
    (BitPoly.padFalse (BitPoly.proj 0) (pow2Bits_bitPoly (BitPoly.proj 1)))
    (BitPoly.padFalse (BitPoly.proj 0) expNegSmallFPLoopBits_bitPoly4)

theorem expNegSmallFPBits_val (w p_u z n_u : List Bool)
    (hz_len : z.length ≤ w.length)
    (hz_le : binVal z ≤ 2 ^ p_u.length)
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_acc : n_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * n_u.length + 2 < 2 ^ w.length) :
    binVal (expNegSmallFPBits w p_u z n_u) = expNegSmallFP (binVal z) n_u.length p_u.length := by
  unfold expNegSmallFPBits expNegSmallFP
  rw [minBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))]
  have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [padFalse_val_of_lt (by rw [pow2Bits_val]; exact h2p_lt), pow2Bits_val]
  rw [(expNegSmallFPLoopBits_val w p_u z n_u hz_len hz_le hw_p hw_acc hw_idx).1]

/-- Repeated fixed-point squaring loop in `BitPoly`. -/
def sqLoopFPBits (w p_u y m_u : List Bool) : List Bool :=
  fixedLoop (fun _ prev => padFalse w (dropUnary p_u (mulBits w prev prev))) (padFalse w y) m_u

theorem sqLoopFPBits_length (w p_u y m_u : List Bool) :
    (sqLoopFPBits w p_u y m_u).length = w.length := by
  unfold sqLoopFPBits
  cases m_u with
  | nil => exact padFalse_length _ _
  | cons _ _ => exact padFalse_length _ _

theorem sqLoopFPBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => sqLoopFPBits (v 0) (v 1) (v 2) (v 3)) := by
  unfold sqLoopFPBits
  have hstep : BitPoly (fun s : Fin 6 → List Bool =>
      padFalse (s 2) (dropUnary (s 3) (mulBits (s 2) (s 1) (s 1)))) :=
    BitPoly.padFalse (BitPoly.proj 2)
      (dropUnary_bitPoly (BitPoly.proj 3)
        (BitPoly.mulBits (BitPoly.proj 2) (BitPoly.proj 1) (BitPoly.proj 1)))
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 3)
    (BitPoly.padFalse (BitPoly.proj 0) (BitPoly.proj 2)) hstep (fun c v => by
      change (fixedLoop (fun _ prev => padFalse (v 0) (dropUnary (v 1) (mulBits (v 0) prev prev)))
          (padFalse (v 0) (v 2)) c).length ≤ _
      have hlen : (fixedLoop (fun _ prev => padFalse (v 0) (dropUnary (v 1) (mulBits (v 0) prev prev)))
          (padFalse (v 0) (v 2)) c).length = (v 0).length := sqLoopFPBits_length (v 0) (v 1) (v 2) c
      have hv0 : (v 0).length ≤ tupleLen v := tupleLen_le_fin v 0
      rw [hlen]; simp only [one_mul, pow_one]; omega)

private lemma sqLoopFP_le (y P m : ℕ) (hy : y ≤ 2 ^ P) : sqLoopFP y P m ≤ 2 ^ P := by
  induction m with
  | zero => exact hy
  | succ m ih =>
    simp only [sqLoopFP]
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul ih ih)

theorem sqLoopFPBits_val (w p_u y m_u : List Bool)
    (hy_len : y.length ≤ w.length)
    (hy_le : binVal y ≤ 2 ^ p_u.length)
    (hw_p : p_u.length + 1 ≤ w.length) :
    binVal (sqLoopFPBits w p_u y m_u) = sqLoopFP (binVal y) p_u.length m_u.length := by
  induction m_u with
  | nil =>
    simp only [sqLoopFPBits, fixedLoop, List.length_nil, sqLoopFP]
    exact padFalse_val_of_le hy_len
  | cons b ms ih =>
    set prev := sqLoopFPBits w p_u y ms
    have hprev_eq : sqLoopFPBits w p_u y (b :: ms) = padFalse w (dropUnary p_u (mulBits w prev prev)) := rfl
    rw [hprev_eq, List.length_cons]
    simp only [sqLoopFP]
    have hprev_len : prev.length = w.length := sqLoopFPBits_length w p_u y ms
    have hprev_val : binVal prev = sqLoopFP (binVal y) p_u.length ms.length := ih
    have hprev_le : binVal prev ≤ 2 ^ p_u.length := by
      rw [hprev_val]; exact sqLoopFP_le _ _ _ hy_le
    have hmul_val : binVal (mulBits w prev prev) = binVal prev * binVal prev :=
      mulBits_val (le_of_eq hprev_len) (le_of_eq hprev_len)
    have hdrop_val : binVal (dropUnary p_u (mulBits w prev prev)) =
        (binVal prev * binVal prev) / 2 ^ p_u.length := by
      rw [dropUnary_val, hmul_val]
    have hdiv_le : (binVal prev * binVal prev) / 2 ^ p_u.length ≤ 2 ^ p_u.length :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul hprev_le hprev_le)
    have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [padFalse_val_of_lt (by rw [hdrop_val]; omega), hdrop_val, hprev_val]

/-- Full fixed-point `exp(-U / 2^P)` in `BitPoly`. -/
def expNegFPBits (w p_u U m_u n_u : List Bool) : List Bool :=
  let z := padFalse w (dropUnary m_u U)
  let y0 := expNegSmallFPBits w p_u z n_u
  sqLoopFPBits w p_u y0 m_u

theorem expNegFPBits_length (w p_u U m_u n_u : List Bool) :
    (expNegFPBits w p_u U m_u n_u).length = w.length :=
  sqLoopFPBits_length _ _ _ _

theorem expNegFPBits_bitPoly {m : ℕ} {w p_u U m_u n_u : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hp : BitPoly p_u) (hU : BitPoly U) (hm : BitPoly m_u) (hn : BitPoly n_u) :
    BitPoly (fun v => BitPolyDyadicBits.expNegFPBits (w v) (p_u v) (U v) (m_u v) (n_u v)) := by
  unfold BitPolyDyadicBits.expNegFPBits
  have hz : BitPoly (fun v => padFalse (w v) (dropUnary (m_u v) (U v))) :=
    BitPoly.padFalse hw (dropUnary_bitPoly hm hU)
  have hy0 : BitPoly (fun v => expNegSmallFPBits (w v) (p_u v) (padFalse (w v) (dropUnary (m_u v) (U v))) (n_u v)) :=
    BitPoly.comp4 expNegSmallFPBits_bitPoly4 hw hp hz hn
  exact BitPoly.comp4 sqLoopFPBits_bitPoly4 hw hp hy0 hm

theorem expNegFPBits_val (w p_u U m_u n_u : List Bool)
    (hU_le : binVal U / 2 ^ m_u.length ≤ 2 ^ p_u.length)
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_acc : n_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * n_u.length + 2 < 2 ^ w.length) :
    binVal (expNegFPBits w p_u U m_u n_u) =
      expNegFP (binVal U) m_u.length n_u.length p_u.length := by
  unfold expNegFPBits expNegFP
  have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hz_val : binVal (padFalse w (dropUnary m_u U)) = binVal U / 2 ^ m_u.length := by
    rw [padFalse_val_of_lt (by rw [dropUnary_val]; omega), dropUnary_val]
  have hy0_val : binVal (expNegSmallFPBits w p_u (padFalse w (dropUnary m_u U)) n_u) =
      expNegSmallFP (binVal U / 2 ^ m_u.length) n_u.length p_u.length := by
    rw [expNegSmallFPBits_val w p_u _ n_u (le_of_eq (padFalse_length _ _))
      (by rw [hz_val]; exact hU_le) hw_p hw_acc hw_idx, hz_val]
  rw [sqLoopFPBits_val w p_u _ m_u (le_of_eq (expNegSmallFPBits_length _ _ _ _))
    (by rw [hy0_val]; exact Nat.min_le_left _ _) (by omega), hy0_val]

/-! ## 3. Fixed-Point `log(S / 2^P)` in `BitPoly` -/

/-- One step of the odd-power series loop for `log(T / 2^P)`.
State layout: `acc ++ pow ++ idx`, each of length `w.length` (total `3 * w.length`). -/
def logSmallStepBits (w p_u v2 st : List Bool) : List Bool :=
  let w2 := w ++ w
  let acc := padFalse w st
  let pow := padFalse w (dropUnary w st)
  let idx := dropUnary w2 st
  let twoPow := padFalse w (false :: pow)
  let oddDen := padFalse w (true :: idx)
  let term := divBits w twoPow oddDen
  let nextPow := padFalse w (dropUnary p_u (mulBits w pow v2))
  let acc' := padFalse w (addBits w acc term)
  let idx' := padFalse w (addBits w idx [true])
  acc' ++ nextPow ++ idx'

theorem logSmallStepBits_length (w p_u v2 st : List Bool) :
    (logSmallStepBits w p_u v2 st).length = 3 * w.length := by
  unfold logSmallStepBits
  simp only [List.length_append, padFalse_length]
  omega

theorem logSmallStepBits_bitPoly4 :
    BitPoly (fun v : Fin 4 → List Bool => logSmallStepBits (v 0) (v 1) (v 2) (v 3)) := by
  unfold logSmallStepBits
  dsimp only
  have hw := BitPoly.proj (m := 4) 0
  have hp := BitPoly.proj (m := 4) 1
  have hv2 := BitPoly.proj (m := 4) 2
  have hst := BitPoly.proj (m := 4) 3
  have hw2 := BitPoly.append hw hw
  have hacc := BitPoly.padFalse hw hst
  have hpow := BitPoly.padFalse hw (dropUnary_bitPoly hw hst)
  have hidx := dropUnary_bitPoly hw2 hst
  have htwoPow := BitPoly.padFalse hw (BitPoly.cons false hpow)
  have hoddDen := BitPoly.padFalse hw (BitPoly.cons true hidx)
  have hterm := BitPoly.divBits hw htwoPow hoddDen
  have hnextPow := BitPoly.padFalse hw (dropUnary_bitPoly hp (BitPoly.mulBits hw hpow hv2))
  have hacc' := BitPoly.padFalse hw (BitPoly.addBits hw hacc hterm)
  have hidx' := BitPoly.padFalse hw (BitPoly.addBits hw hidx (BitPoly.const [true]))
  exact BitPoly.append (BitPoly.append hacc' hnextPow) hidx'

/-- Odd-power series loop for `log(T / 2^P)` in `BitPoly`. -/
def logSmallFPLoopBits (w p_u v v2 m_u : List Bool) : List Bool :=
  let init := replicateFalse w ++ padFalse w v ++ replicateFalse w
  fixedLoop (fun _ st => logSmallStepBits w p_u v2 st) init m_u

theorem logSmallFPLoopBits_length (w p_u v v2 m_u : List Bool) :
    (logSmallFPLoopBits w p_u v v2 m_u).length = 3 * w.length := by
  unfold logSmallFPLoopBits
  cases m_u with
  | nil => simp [fixedLoop, replicateFalse, padFalse_length]; omega
  | cons _ _ => exact logSmallStepBits_length _ _ _ _

theorem logSmallFPLoopBits_bitPoly5 :
    BitPoly (fun s : Fin 5 → List Bool => logSmallFPLoopBits (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  unfold logSmallFPLoopBits
  have hinit : BitPoly (fun s : Fin 5 → List Bool =>
      replicateFalse (s 0) ++ padFalse (s 0) (s 2) ++ replicateFalse (s 0)) :=
    BitPoly.append (BitPoly.append (BitPoly.replicateFalse (BitPoly.proj 0))
      (BitPoly.padFalse (BitPoly.proj 0) (BitPoly.proj 2)))
      (BitPoly.replicateFalse (BitPoly.proj 0))
  have hstep : BitPoly (fun s : Fin 7 → List Bool =>
      logSmallStepBits (s 2) (s 3) (s 5) (s 1)) :=
    BitPoly.comp4 logSmallStepBits_bitPoly4
      (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 5) (BitPoly.proj 1)
  exact BitPoly.fixedLoop 3 1 (BitPoly.proj 4) hinit hstep (fun c s => by
    change (fixedLoop (fun _ st => logSmallStepBits (s 0) (s 1) (s 3) st)
        (replicateFalse (s 0) ++ padFalse (s 0) (s 2) ++ replicateFalse (s 0)) c).length ≤ _
    have hlen : (fixedLoop (fun _ st => logSmallStepBits (s 0) (s 1) (s 3) st)
        (replicateFalse (s 0) ++ padFalse (s 0) (s 2) ++ replicateFalse (s 0)) c).length =
        3 * (s 0).length := logSmallFPLoopBits_length (s 0) (s 1) (s 2) (s 3) c
    have hs0 : (s 0).length ≤ tupleLen s := tupleLen_le_fin s 0
    rw [hlen]; simp only [pow_one]; omega)

private lemma logSmallFPLoop_bounds (v v2 P j : ℕ) (hv : v ≤ 2 ^ P) (hv2 : v2 ≤ 2 ^ P) :
    (logSmallFPLoop v v2 P j).1 ≤ 2 * j * 2 ^ P ∧
    (logSmallFPLoop v v2 P j).2 ≤ 2 ^ P := by
  induction j with
  | zero => simp [logSmallFPLoop, hv]
  | succ j ih =>
    rcases ih with ⟨hacc, hpow⟩
    simp only [logSmallFPLoop]
    refine ⟨?_, ?_⟩
    · have hterm : 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1) ≤ 2 * 2 ^ P := by
        calc 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1)
            ≤ 2 * (logSmallFPLoop v v2 P j).2 := Nat.div_le_self _ _
          _ ≤ 2 * 2 ^ P := Nat.mul_le_mul_left 2 hpow
      have h1 : (logSmallFPLoop v v2 P j).1 + 2 * (logSmallFPLoop v v2 P j).2 / (2 * j + 1) ≤
          2 * j * 2 ^ P + 2 * 2 ^ P := Nat.add_le_add hacc hterm
      have h2 : 2 * (j + 1) * 2 ^ P = 2 * j * 2 ^ P + 2 * 2 ^ P := by ring
      omega
    · exact Nat.div_le_of_le_mul (Nat.mul_le_mul hpow hv2)

theorem logSmallFPLoopBits_val (w p_u v v2 m_u : List Bool)
    (hv_len : v.length ≤ w.length) (hv2_len : v2.length ≤ w.length)
    (hv_le : binVal v ≤ 2 ^ p_u.length) (hv2_le : binVal v2 ≤ 2 ^ p_u.length)
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_acc : 2 * m_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * m_u.length + 2 < 2 ^ w.length) :
    let st := logSmallFPLoopBits w p_u v v2 m_u
    let r := logSmallFPLoop (binVal v) (binVal v2) p_u.length m_u.length
    binVal (padFalse w st) = r.1 ∧
    binVal (padFalse w (dropUnary w st)) = r.2 ∧
    binVal (dropUnary (w ++ w) st) = m_u.length := by
  induction m_u with
  | nil =>
    simp only [logSmallFPLoopBits, fixedLoop, List.length_nil, logSmallFPLoop]
    have hrep : (replicateFalse w).length = w.length := by simp [replicateFalse]
    have hpad : (padFalse w v).length = w.length := padFalse_length _ _
    have h1 : padFalse w (replicateFalse w ++ padFalse w v ++ replicateFalse w) = replicateFalse w := by
      rw [List.append_assoc]; exact padFalse_append_left hrep
    have h2 : padFalse w (dropUnary w (replicateFalse w ++ padFalse w v ++ replicateFalse w)) = padFalse w v := by
      rw [List.append_assoc, dropUnary_append_left hrep]; exact padFalse_append_left hpad
    have h3 : dropUnary (w ++ w) (replicateFalse w ++ padFalse w v ++ replicateFalse w) = replicateFalse w := by
      have hlen2 : (replicateFalse w ++ padFalse w v).length = (w ++ w).length := by
        simp [replicateFalse, padFalse_length]
      exact dropUnary_append_left hlen2
    rw [h1, h2, h3]
    exact ⟨by simp [replicateFalse, binVal_replicate_false], padFalse_val_of_le hv_len,
      by simp [replicateFalse, binVal_replicate_false]⟩
  | cons b ms ih =>
    have hw_acc' : 2 * ms.length * 2 ^ p_u.length < 2 ^ w.length := by
      have : 2 * ms.length * 2 ^ p_u.length ≤ 2 * (ms.length + 1) * 2 ^ p_u.length :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.le_succ _))
      simp only [List.length_cons] at hw_acc; omega
    have hw_idx' : 2 * ms.length + 2 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_idx; omega
    obtain ⟨hacc, hpow, hidx⟩ := ih hw_acc' hw_idx'
    obtain ⟨hb_acc, hb_pow⟩ := logSmallFPLoop_bounds (binVal v) (binVal v2) p_u.length ms.length hv_le hv2_le
    set st := logSmallFPLoopBits w p_u v v2 ms
    set r := logSmallFPLoop (binVal v) (binVal v2) p_u.length ms.length
    have hst_len : st.length = 3 * w.length := logSmallFPLoopBits_length w p_u v v2 ms
    have hidx_len : (dropUnary (w ++ w) st).length = w.length := by
      rw [dropUnary_eq, List.length_drop, hst_len, List.length_append]; omega
    have h2p_lt : 2 * 2 ^ p_u.length < 2 ^ w.length := by
      have : 2 ^ (p_u.length + 1) < 2 ^ w.length := Nat.pow_lt_pow_right (by norm_num) (by omega)
      rw [pow_succ, mul_comm] at this; exact this
    have htwoPow_val : binVal (padFalse w (false :: padFalse w (dropUnary w st))) = 2 * r.2 := by
      rw [padFalse_val_of_lt]
      · simp only [binVal_cons, Bool.toNat_false, zero_add, hpow]
      · simp only [binVal_cons, Bool.toNat_false, zero_add, hpow]; omega
    have hoddDen_lt : 2 * ms.length + 1 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_idx; omega
    have hoddDen_val : binVal (padFalse w (true :: dropUnary (w ++ w) st)) = 2 * ms.length + 1 := by
      rw [padFalse_val_of_lt]
      · simp only [binVal_cons, Bool.toNat_true, hidx]; omega
      · simp only [binVal_cons, Bool.toNat_true, hidx]; omega
    have hterm_val : binVal (divBits w (padFalse w (false :: padFalse w (dropUnary w st)))
        (padFalse w (true :: dropUnary (w ++ w) st))) = (2 * r.2) / (2 * ms.length + 1) := by
      rw [divBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
        (by rw [hoddDen_val]; omega), htwoPow_val, hoddDen_val]
    have hnext_div : binVal (dropUnary p_u (mulBits w (padFalse w (dropUnary w st)) v2)) =
        (r.2 * binVal v2) / 2 ^ p_u.length := by
      rw [dropUnary_val, mulBits_val (le_of_eq (padFalse_length _ _)) hv2_len, hpow]
    have hnext_le : (r.2 * binVal v2) / 2 ^ p_u.length ≤ 2 ^ p_u.length :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul hb_pow hv2_le)
    have hnext_val : binVal (padFalse w (dropUnary p_u (mulBits w (padFalse w (dropUnary w st)) v2))) =
        (r.2 * binVal v2) / 2 ^ p_u.length := by
      rw [padFalse_val_of_lt (by rw [hnext_div]; omega), hnext_div]
    have hterm_le : (2 * r.2) / (2 * ms.length + 1) ≤ 2 * 2 ^ p_u.length := by
      calc (2 * r.2) / (2 * ms.length + 1) ≤ 2 * r.2 := Nat.div_le_self _ _
        _ ≤ 2 * 2 ^ p_u.length := Nat.mul_le_mul_left 2 hb_pow
    have hacc'_lt : r.1 + (2 * r.2) / (2 * ms.length + 1) < 2 ^ w.length := by
      have h2 : 2 * (ms.length + 1) * 2 ^ p_u.length = 2 * ms.length * 2 ^ p_u.length + 2 * 2 ^ p_u.length := by ring
      simp only [List.length_cons] at hw_acc; omega
    have hacc'_val : binVal (padFalse w (addBits w (padFalse w st)
        (divBits w (padFalse w (false :: padFalse w (dropUnary w st)))
          (padFalse w (true :: dropUnary (w ++ w) st))))) =
        r.1 + (2 * r.2) / (2 * ms.length + 1) := by
      rw [padFalse_val_of_lt]
      · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (divBits_length _ _ _)),
          hacc, hterm_val]
      · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (divBits_length _ _ _)),
          hacc, hterm_val]; exact hacc'_lt
    have h1_len : ([true] : List Bool).length ≤ w.length := by simp; omega
    have hidx'_val : binVal (padFalse w (addBits w (dropUnary (w ++ w) st) [true])) = ms.length + 1 := by
      rw [padFalse_val_of_lt]
      · rw [addBits_val_of_le (le_of_eq hidx_len) h1_len, hidx]; rfl
      · rw [addBits_val_of_le (le_of_eq hidx_len) h1_len, hidx, show binVal [true] = 1 from rfl]
        simp only [List.length_cons] at hw_idx; omega
    have hstep_eq : logSmallFPLoopBits w p_u v v2 (b :: ms) = logSmallStepBits w p_u v2 st := rfl
    have hr_eq : logSmallFPLoop (binVal v) (binVal v2) p_u.length (b :: ms).length =
        (r.1 + (2 * r.2) / (2 * ms.length + 1), (r.2 * binVal v2) / 2 ^ p_u.length) := rfl
    dsimp only
    rw [hstep_eq, hr_eq, List.length_cons]
    unfold logSmallStepBits
    dsimp only
    have hL2 : (padFalse w (dropUnary p_u (mulBits w (padFalse w (dropUnary w st)) v2))).length = w.length :=
      padFalse_length _ _
    have hL12 : (padFalse w (addBits w (padFalse w st)
        (divBits w (padFalse w (false :: padFalse w (dropUnary w st)))
          (padFalse w (true :: dropUnary (w ++ w) st)))) ++
        padFalse w (dropUnary p_u (mulBits w (padFalse w (dropUnary w st)) v2))).length = (w ++ w).length := by
      rw [List.length_append, padFalse_length, padFalse_length, List.length_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.append_assoc, padFalse_append_left (padFalse_length _ _)]; exact hacc'_val
    · rw [List.append_assoc, dropUnary_append_left (padFalse_length _ _), padFalse_append_left hL2]; exact hnext_val
    · rw [dropUnary_append_left hL12]; exact hidx'_val

/-- Fixed-point `logSmallFP` in `BitPoly`. -/
def logSmallFPBits (w p_u T m_u : List Bool) : List Bool :=
  let w2 := w ++ w
  let twoP := padFalse w (pow2Bits p_u)
  let num := padFalse w2 (replicateFalse p_u ++ subBits w T twoP)
  let den := padFalse w2 (addBits w T twoP)
  let v := padFalse w (divBits w2 num den)
  let v2 := padFalse w (dropUnary p_u (mulBits w v v))
  padFalse w (logSmallFPLoopBits w p_u v v2 m_u)

theorem logSmallFPBits_length (w p_u T m_u : List Bool) :
    (logSmallFPBits w p_u T m_u).length = w.length :=
  padFalse_length _ _

theorem logSmallFPBits_bitPoly4 :
    BitPoly (fun s : Fin 4 → List Bool => logSmallFPBits (s 0) (s 1) (s 2) (s 3)) := by
  unfold logSmallFPBits
  dsimp only
  have hw := BitPoly.proj (m := 4) 0
  have hp := BitPoly.proj (m := 4) 1
  have hT := BitPoly.proj (m := 4) 2
  have hm := BitPoly.proj (m := 4) 3
  have hw2 := BitPoly.append hw hw
  have htwoP := BitPoly.padFalse hw (pow2Bits_bitPoly hp)
  have hnum := BitPoly.padFalse hw2 (BitPoly.append (BitPoly.replicateFalse hp) (BitPoly.subBits hw hT htwoP))
  have hden := BitPoly.padFalse hw2 (BitPoly.addBits hw hT htwoP)
  have hv := BitPoly.padFalse hw (BitPoly.divBits hw2 hnum hden)
  have hv2 := BitPoly.padFalse hw (dropUnary_bitPoly hp (BitPoly.mulBits hw hv hv))
  have h5 : BitPoly (fun s : Fin 4 → List Bool =>
      logSmallFPLoopBits (s 0) (s 1)
        (padFalse (s 0) (divBits (s 0 ++ s 0)
          (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
          (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))))
        (padFalse (s 0) (dropUnary (s 1) (mulBits (s 0)
          (padFalse (s 0) (divBits (s 0 ++ s 0)
            (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
            (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))))
          (padFalse (s 0) (divBits (s 0 ++ s 0)
            (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
            (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1))))))))))
        (s 3)) :=
    BitPoly.comp (hs := ![fun s => s 0, fun s => s 1,
      fun s => padFalse (s 0) (divBits (s 0 ++ s 0)
        (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
        (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))),
      fun s => padFalse (s 0) (dropUnary (s 1) (mulBits (s 0)
        (padFalse (s 0) (divBits (s 0 ++ s 0)
          (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
          (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))))
        (padFalse (s 0) (divBits (s 0 ++ s 0)
          (padFalse (s 0 ++ s 0) (replicateFalse (s 1) ++ subBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1)))))
          (padFalse (s 0 ++ s 0) (addBits (s 0) (s 2) (padFalse (s 0) (pow2Bits (s 1))))))))),
      fun s => s 3]) logSmallFPLoopBits_bitPoly5 (fun i => by
        fin_cases i
        · exact hw
        · exact hp
        · exact hv
        · exact hv2
        · exact hm)
  exact BitPoly.padFalse hw h5

theorem logSmallFPBits_val (w p_u T m_u : List Bool)
    (hT_len : T.length ≤ w.length)
    (hT_ge : 2 ^ p_u.length ≤ binVal T)
    (hT_le : binVal T ≤ 2 ^ (p_u.length + 1))
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_acc : 2 * m_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * m_u.length + 2 < 2 ^ w.length) :
    binVal (logSmallFPBits w p_u T m_u) = logSmallFP (binVal T) m_u.length p_u.length := by
  unfold logSmallFPBits logSmallFP
  have h2p_lt : 2 ^ p_u.length < 2 ^ w.length :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htwoP_val : binVal (padFalse w (pow2Bits p_u)) = 2 ^ p_u.length := by
    rw [padFalse_val_of_lt (by rw [pow2Bits_val]; exact h2p_lt), pow2Bits_val]
  have hsub_val : binVal (subBits w T (padFalse w (pow2Bits p_u))) = binVal T - 2 ^ p_u.length := by
    rw [subBits_val, List.take_of_length_le hT_len, List.take_of_length_le (le_of_eq (padFalse_length _ _)), htwoP_val]
  have hnum_len : (replicateFalse p_u ++ subBits w T (padFalse w (pow2Bits p_u))).length ≤ (w ++ w).length := by
    simp [replicateFalse, subBits_length]; omega
  have hnum_val : binVal (padFalse (w ++ w) (replicateFalse p_u ++ subBits w T (padFalse w (pow2Bits p_u)))) =
      (binVal T - 2 ^ p_u.length) * 2 ^ p_u.length := by
    rw [padFalse_val_of_le hnum_len, binVal_append, replicateFalse, binVal_replicate_false, zero_add,
      List.length_replicate, hsub_val, mul_comm]
  have hden_len : (addBits w T (padFalse w (pow2Bits p_u))).length ≤ (w ++ w).length := by
    rw [addBits_length, List.length_append]; omega
  have hden_val : binVal (padFalse (w ++ w) (addBits w T (padFalse w (pow2Bits p_u)))) =
      binVal T + 2 ^ p_u.length := by
    rw [padFalse_val_of_le hden_len, addBits_val_of_le hT_len (le_of_eq (padFalse_length _ _)), htwoP_val]
  have hv_div : binVal (divBits (w ++ w)
      (padFalse (w ++ w) (replicateFalse p_u ++ subBits w T (padFalse w (pow2Bits p_u))))
      (padFalse (w ++ w) (addBits w T (padFalse w (pow2Bits p_u))))) =
      ((binVal T - 2 ^ p_u.length) * 2 ^ p_u.length) / (binVal T + 2 ^ p_u.length) := by
    rw [divBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
      (by rw [hden_val]; positivity), hnum_val, hden_val]
  have hv_le : ((binVal T - 2 ^ p_u.length) * 2 ^ p_u.length) / (binVal T + 2 ^ p_u.length) ≤ 2 ^ p_u.length := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ (by omega)
  have hv_val : binVal (padFalse w (divBits (w ++ w)
      (padFalse (w ++ w) (replicateFalse p_u ++ subBits w T (padFalse w (pow2Bits p_u))))
      (padFalse (w ++ w) (addBits w T (padFalse w (pow2Bits p_u)))))) =
      ((binVal T - 2 ^ p_u.length) * 2 ^ p_u.length) / (binVal T + 2 ^ p_u.length) := by
    rw [padFalse_val_of_lt (by rw [hv_div]; omega), hv_div]
  set vBits := padFalse w (divBits (w ++ w)
      (padFalse (w ++ w) (replicateFalse p_u ++ subBits w T (padFalse w (pow2Bits p_u))))
      (padFalse (w ++ w) (addBits w T (padFalse w (pow2Bits p_u)))))
  have hv2_div : binVal (dropUnary p_u (mulBits w vBits vBits)) =
      (binVal vBits * binVal vBits) / 2 ^ p_u.length := by
    rw [dropUnary_val, mulBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))]
  have hv2_le : (binVal vBits * binVal vBits) / 2 ^ p_u.length ≤ 2 ^ p_u.length := by
    apply Nat.div_le_of_le_mul
    rw [hv_val]; exact Nat.mul_le_mul hv_le hv_le
  have hv2_val : binVal (padFalse w (dropUnary p_u (mulBits w vBits vBits))) =
      (binVal vBits * binVal vBits) / 2 ^ p_u.length := by
    rw [padFalse_val_of_lt (by rw [hv2_div]; omega), hv2_div]
  have hloop := (logSmallFPLoopBits_val w p_u vBits (padFalse w (dropUnary p_u (mulBits w vBits vBits))) m_u
    (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
    (by rw [hv_val]; exact hv_le) (by rw [hv2_val]; exact hv2_le) hw_p hw_acc hw_idx).1
  rw [hloop, hv2_val, hv_val]

/-- One step of the halving loop `logReduceLoop`. State layout: `T ++ e`, each of length `w.length`. -/
def logReduceStepBits (w p_u st : List Bool) : List Bool :=
  let T := padFalse w st
  let e := dropUnary w st
  let twoP1 := padFalse w (pow2Bits (true :: p_u))
  let cond := leBits w twoP1 T
  let T' := bitIf cond (padFalse w T.tail) T
  let e' := bitIf cond (padFalse w (addBits w e [true])) e
  T' ++ e'

theorem logReduceStepBits_length (w p_u st : List Bool) (hst : st.length = 2 * w.length) :
    (logReduceStepBits w p_u st).length = 2 * w.length := by
  unfold logReduceStepBits
  have he : (dropUnary w st).length = w.length := by
    rw [dropUnary_eq, List.length_drop, hst]; omega
  dsimp only
  rw [leBits_eq]
  split_ifs <;> simp [bitIf, padFalse_length, he] <;> omega

theorem logReduceStepBits_bitPoly3 :
    BitPoly (fun s : Fin 3 → List Bool => logReduceStepBits (s 0) (s 1) (s 2)) := by
  unfold logReduceStepBits
  dsimp only
  have hw := BitPoly.proj (m := 3) 0
  have hp := BitPoly.proj (m := 3) 1
  have hst := BitPoly.proj (m := 3) 2
  have hT := BitPoly.padFalse hw hst
  have he := dropUnary_bitPoly hw hst
  have htwoP1 := BitPoly.padFalse hw (pow2Bits_bitPoly (BitPoly.cons true hp))
  have hcond := BitPoly.leBits hw htwoP1 hT
  have hT' := BitPoly.bitIf hcond (BitPoly.padFalse hw (BitPoly.tail hT)) hT
  have he' := BitPoly.bitIf hcond (BitPoly.padFalse hw (BitPoly.addBits hw he (BitPoly.const [true]))) he
  exact BitPoly.append hT' he'

/-- Halving loop `logReduceLoop` in `BitPoly`. -/
def logReduceLoopBits (w p_u S b_u : List Bool) : List Bool :=
  let init := padFalse w S ++ replicateFalse w
  fixedLoop (fun _ st => logReduceStepBits w p_u st) init b_u

theorem logReduceLoopBits_length (w p_u S b_u : List Bool) :
    (logReduceLoopBits w p_u S b_u).length = 2 * w.length := by
  unfold logReduceLoopBits
  induction b_u with
  | nil => simp [fixedLoop, padFalse_length, replicateFalse]; omega
  | cons _ bs ih => exact logReduceStepBits_length w p_u _ ih

theorem logReduceLoopBits_bitPoly4 :
    BitPoly (fun s : Fin 4 → List Bool => logReduceLoopBits (s 0) (s 1) (s 2) (s 3)) := by
  unfold logReduceLoopBits
  have hinit : BitPoly (fun s : Fin 4 → List Bool => padFalse (s 0) (s 2) ++ replicateFalse (s 0)) :=
    BitPoly.append (BitPoly.padFalse (BitPoly.proj 0) (BitPoly.proj 2)) (BitPoly.replicateFalse (BitPoly.proj 0))
  have hstep : BitPoly (fun s : Fin 6 → List Bool => logReduceStepBits (s 2) (s 3) (s 1)) :=
    BitPoly.comp3 logReduceStepBits_bitPoly3 (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 1)
  exact BitPoly.fixedLoop 2 1 (BitPoly.proj 3) hinit hstep (fun c s => by
    change (fixedLoop (fun _ st => logReduceStepBits (s 0) (s 1) st)
        (padFalse (s 0) (s 2) ++ replicateFalse (s 0)) c).length ≤ _
    have hlen : (fixedLoop (fun _ st => logReduceStepBits (s 0) (s 1) st)
        (padFalse (s 0) (s 2) ++ replicateFalse (s 0)) c).length = 2 * (s 0).length :=
      logReduceLoopBits_length (s 0) (s 1) (s 2) c
    have hs0 : (s 0).length ≤ tupleLen s := tupleLen_le_fin s 0
    rw [hlen]; simp only [pow_one]; omega)

private lemma logReduceLoop_e_le (S P b : ℕ) : (logReduceLoop S P b).2 ≤ b := by
  induction b with
  | zero => simp [logReduceLoop]
  | succ b ih =>
    simp only [logReduceLoop]
    split_ifs <;> omega

theorem logReduceLoopBits_val (w p_u S b_u : List Bool)
    (hS_len : S.length ≤ w.length)
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_b : b_u.length + 1 < 2 ^ w.length) :
    let st := logReduceLoopBits w p_u S b_u
    let r := logReduceLoop (binVal S) p_u.length b_u.length
    binVal (padFalse w st) = r.1 ∧ binVal (dropUnary w st) = r.2 := by
  induction b_u with
  | nil =>
    simp only [logReduceLoopBits, fixedLoop, List.length_nil, logReduceLoop]
    rw [padFalse_append_left (padFalse_length _ _), dropUnary_append_left (padFalse_length _ _)]
    exact ⟨padFalse_val_of_le hS_len, by simp [replicateFalse, binVal_replicate_false]⟩
  | cons b bs ih =>
    have hw_b' : bs.length + 1 < 2 ^ w.length := by
      simp only [List.length_cons] at hw_b; omega
    obtain ⟨hT, he⟩ := ih hw_b'
    set st := logReduceLoopBits w p_u S bs
    set r := logReduceLoop (binVal S) p_u.length bs.length
    have hst_len : st.length = 2 * w.length := logReduceLoopBits_length w p_u S bs
    have he_len : (dropUnary w st).length = w.length := by
      rw [dropUnary_eq, List.length_drop, hst_len]; omega
    have h2p1_lt : 2 ^ (p_u.length + 1) < 2 ^ w.length :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    have htwoP1_val : binVal (padFalse w (pow2Bits (true :: p_u))) = 2 ^ (p_u.length + 1) := by
      rw [padFalse_val_of_lt (by rw [pow2Bits_val]; simpa using h2p1_lt), pow2Bits_val]; rfl
    have hle_eq : leBits w (padFalse w (pow2Bits (true :: p_u))) (padFalse w st) =
        if 2 ^ (p_u.length + 1) ≤ r.1 then [true] else [] := by
      rw [leBits_eq, List.take_of_length_le (le_of_eq (padFalse_length _ _)),
        List.take_of_length_le (le_of_eq (padFalse_length _ _)), htwoP1_val, hT]
    have hstep_eq : logReduceLoopBits w p_u S (b :: bs) = logReduceStepBits w p_u st := rfl
    have hr_eq : logReduceLoop (binVal S) p_u.length (b :: bs).length =
        if 2 ^ (p_u.length + 1) ≤ r.1 then (r.1 / 2, r.2 + 1) else (r.1, r.2) := rfl
    dsimp only
    rw [hstep_eq, hr_eq]
    unfold logReduceStepBits
    dsimp only
    rw [hle_eq]
    split_ifs with hc
    · rw [bitIf_true, bitIf_true]
      rw [padFalse_append_left (padFalse_length _ _), dropUnary_append_left (padFalse_length _ _)]
      have h1_len : ([true] : List Bool).length ≤ w.length := by simp; omega
      have htail_len : (padFalse w st).tail.length ≤ w.length := by
        rw [List.length_tail, padFalse_length]; exact Nat.sub_le _ _
      have he_le : r.2 ≤ bs.length := logReduceLoop_e_le _ _ _
      have he'_lt : r.2 + 1 < 2 ^ w.length := by
        simp only [List.length_cons] at hw_b; omega
      refine ⟨?_, ?_⟩
      · rw [padFalse_val_of_le htail_len, binVal_tail, hT]
      · rw [padFalse_val_of_lt]
        · rw [addBits_val_of_le (le_of_eq he_len) h1_len, he]; rfl
        · rw [addBits_val_of_le (le_of_eq he_len) h1_len, he]; exact he'_lt
    · rw [bitIf_false, bitIf_false]
      rw [padFalse_append_left (padFalse_length _ _), dropUnary_append_left (padFalse_length _ _)]
      exact ⟨hT, he⟩

/-- Full fixed-point `log(S / 2^P)` in `BitPoly`. -/
def logFPBits (w p_u S b_u m_u : List Bool) : List Bool :=
  let st := logReduceLoopBits w p_u S b_u
  let T := padFalse w st
  let e := dropUnary w st
  let log2 := logSmallFPBits w p_u (padFalse w (pow2Bits (true :: p_u))) m_u
  let logT := logSmallFPBits w p_u T m_u
  let prod := padFalse w (mulBits w e log2)
  padFalse w (addBits w prod logT)

theorem logFPBits_length (w p_u S b_u m_u : List Bool) :
    (logFPBits w p_u S b_u m_u).length = w.length :=
  padFalse_length _ _

theorem logFPBits_bitPoly {m : ℕ} {w p_u S b_u m_u : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hp : BitPoly p_u) (hS : BitPoly S) (hb : BitPoly b_u) (hm : BitPoly m_u) :
    BitPoly (fun v => BitPolyDyadicBits.logFPBits (w v) (p_u v) (S v) (b_u v) (m_u v)) := by
  unfold BitPolyDyadicBits.logFPBits
  have hst : BitPoly (fun v => logReduceLoopBits (w v) (p_u v) (S v) (b_u v)) :=
    BitPoly.comp4 logReduceLoopBits_bitPoly4 hw hp hS hb
  have hT : BitPoly (fun v => padFalse (w v) (logReduceLoopBits (w v) (p_u v) (S v) (b_u v))) :=
    BitPoly.padFalse hw hst
  have he : BitPoly (fun v => dropUnary (w v) (logReduceLoopBits (w v) (p_u v) (S v) (b_u v))) :=
    dropUnary_bitPoly hw hst
  have hlog2 : BitPoly (fun v => logSmallFPBits (w v) (p_u v) (padFalse (w v) (pow2Bits (true :: p_u v))) (m_u v)) :=
    BitPoly.comp4 logSmallFPBits_bitPoly4 hw hp
      (BitPoly.padFalse hw (pow2Bits_bitPoly (BitPoly.cons true hp))) hm
  have hlogT : BitPoly (fun v => logSmallFPBits (w v) (p_u v) (padFalse (w v) (logReduceLoopBits (w v) (p_u v) (S v) (b_u v))) (m_u v)) :=
    BitPoly.comp4 logSmallFPBits_bitPoly4 hw hp hT hm
  have hprod : BitPoly (fun v => padFalse (w v) (mulBits (w v)
      (dropUnary (w v) (logReduceLoopBits (w v) (p_u v) (S v) (b_u v)))
      (logSmallFPBits (w v) (p_u v) (padFalse (w v) (pow2Bits (true :: p_u v))) (m_u v)))) :=
    BitPoly.padFalse hw (BitPoly.mulBits hw he hlog2)
  exact BitPoly.padFalse hw (BitPoly.addBits hw hprod hlogT)

private lemma logReduceLoop_range (S P b : ℕ) (h1 : 2 ^ P ≤ S) (h2 : S ≤ 2 ^ (P + b)) :
    2 ^ P ≤ (logReduceLoop S P b).1 ∧ (logReduceLoop S P b).1 ≤ 2 ^ (P + 1) := by
  have hinv : ∀ k, 2 ^ P ≤ (logReduceLoop S P k).1 ∧
      (logReduceLoop S P k).1 ≤ max (2 ^ (P + 1)) (S / 2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [logReduceLoop, pow_zero, Nat.div_one]
      exact ⟨h1, le_max_right _ _⟩
    | succ k ih =>
      rcases ih with ⟨hlo, hhi⟩
      simp only [logReduceLoop]
      split_ifs with hc
      · refine ⟨?_, ?_⟩
        · rw [pow_succ] at hc; omega
        · rcases le_max_iff.mp hhi with hle1 | hle2
          · exact le_trans (Nat.div_le_self _ _) (le_trans hle1 (le_max_left _ _))
          · have hdiv : (logReduceLoop S P k).1 / 2 ≤ S / 2 ^ (k + 1) := by
              rw [pow_succ, ← Nat.div_div_eq_div_mul]
              exact Nat.div_le_div_right hle2
            exact le_trans hdiv (le_max_right _ _)
      · exact ⟨hlo, le_trans (by omega) (le_max_left _ _)⟩
  rcases hinv b with ⟨hlo, hhi⟩
  have hdiv_le : S / 2 ^ b ≤ 2 ^ (P + 1) := by
    apply Nat.div_le_of_le_mul
    calc S ≤ 2 ^ (P + b) := h2
      _ = 2 ^ b * 2 ^ P := by rw [pow_add, mul_comm]
      _ ≤ 2 ^ b * 2 ^ (P + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ P))
  exact ⟨hlo, le_trans hhi (max_le le_rfl hdiv_le)⟩

theorem logFPBits_val (w p_u S b_u m_u : List Bool)
    (hS_len : S.length ≤ w.length)
    (hS_ge : 2 ^ p_u.length ≤ binVal S)
    (hS_le : binVal S ≤ 2 ^ (p_u.length + b_u.length))
    (hw_p : p_u.length + 2 ≤ w.length)
    (hw_b : b_u.length + 1 < 2 ^ w.length)
    (hw_acc : 2 * (b_u.length + 1) * m_u.length * 2 ^ p_u.length < 2 ^ w.length)
    (hw_idx : 2 * m_u.length + 2 < 2 ^ w.length) :
    binVal (logFPBits w p_u S b_u m_u) =
      logFP (binVal S) b_u.length m_u.length p_u.length := by
  unfold logFPBits logFP
  have hw_acc1 : 2 * m_u.length * 2 ^ p_u.length < 2 ^ w.length := by
    have h1 : 2 * m_u.length * 2 ^ p_u.length ≤ 2 * (b_u.length + 1) * m_u.length * 2 ^ p_u.length := by
      have : 1 ≤ b_u.length + 1 := Nat.succ_pos _
      calc 2 * m_u.length * 2 ^ p_u.length = 2 * 1 * m_u.length * 2 ^ p_u.length := by ring
        _ ≤ 2 * (b_u.length + 1) * m_u.length * 2 ^ p_u.length := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left 2 this
    omega
  obtain ⟨hT_val, he_val⟩ := logReduceLoopBits_val w p_u S b_u hS_len hw_p hw_b
  obtain ⟨hT_ge, hT_le⟩ := logReduceLoop_range (binVal S) p_u.length b_u.length hS_ge hS_le
  have h2p1_lt : 2 ^ (p_u.length + 1) < 2 ^ w.length :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htwoP1_val : binVal (padFalse w (pow2Bits (true :: p_u))) = 2 ^ (p_u.length + 1) := by
    rw [padFalse_val_of_lt (by rw [pow2Bits_val]; simpa using h2p1_lt), pow2Bits_val]; rfl
  have hlog2_val : binVal (logSmallFPBits w p_u (padFalse w (pow2Bits (true :: p_u))) m_u) =
      logSmallFP (2 ^ (p_u.length + 1)) m_u.length p_u.length := by
    rw [logSmallFPBits_val w p_u _ m_u (le_of_eq (padFalse_length _ _))
      (by rw [htwoP1_val]; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
      (by rw [htwoP1_val]) hw_p hw_acc1 hw_idx, htwoP1_val]
  have hlogT_val : binVal (logSmallFPBits w p_u (padFalse w (logReduceLoopBits w p_u S b_u)) m_u) =
      logSmallFP (logReduceLoop (binVal S) p_u.length b_u.length).1 m_u.length p_u.length := by
    rw [logSmallFPBits_val w p_u _ m_u (le_of_eq (padFalse_length _ _))
      (by rw [hT_val]; exact hT_ge) (by rw [hT_val]; exact hT_le) hw_p hw_acc1 hw_idx, hT_val]
  have hlogSmall_le : ∀ T, 2 ^ p_u.length ≤ T → T ≤ 2 ^ (p_u.length + 1) →
      logSmallFP T m_u.length p_u.length ≤ 2 * m_u.length * 2 ^ p_u.length := by
    intro T h1 h2
    unfold logSmallFP
    have hv : ((T - 2 ^ p_u.length) * 2 ^ p_u.length) / (T + 2 ^ p_u.length) ≤ 2 ^ p_u.length := by
      apply Nat.div_le_of_le_mul
      exact Nat.mul_le_mul_right _ (by omega)
    have hv2 : ((((T - 2 ^ p_u.length) * 2 ^ p_u.length) / (T + 2 ^ p_u.length)) *
        (((T - 2 ^ p_u.length) * 2 ^ p_u.length) / (T + 2 ^ p_u.length))) / 2 ^ p_u.length ≤ 2 ^ p_u.length :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul hv hv)
    exact (logSmallFPLoop_bounds _ _ p_u.length m_u.length hv hv2).1
  have hlog2_le : logSmallFP (2 ^ (p_u.length + 1)) m_u.length p_u.length ≤ 2 * m_u.length * 2 ^ p_u.length :=
    hlogSmall_le _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) le_rfl
  have hlogT_le : logSmallFP (logReduceLoop (binVal S) p_u.length b_u.length).1 m_u.length p_u.length ≤
      2 * m_u.length * 2 ^ p_u.length := hlogSmall_le _ hT_ge hT_le
  have he_le : (logReduceLoop (binVal S) p_u.length b_u.length).2 ≤ b_u.length :=
    logReduceLoop_e_le _ _ _
  have hprod_le : (logReduceLoop (binVal S) p_u.length b_u.length).2 *
      logSmallFP (2 ^ (p_u.length + 1)) m_u.length p_u.length ≤
      b_u.length * (2 * m_u.length * 2 ^ p_u.length) :=
    Nat.mul_le_mul he_le hlog2_le
  have hsum_lt : (logReduceLoop (binVal S) p_u.length b_u.length).2 *
      logSmallFP (2 ^ (p_u.length + 1)) m_u.length p_u.length +
      logSmallFP (logReduceLoop (binVal S) p_u.length b_u.length).1 m_u.length p_u.length < 2 ^ w.length := by
    have hbound : b_u.length * (2 * m_u.length * 2 ^ p_u.length) + 2 * m_u.length * 2 ^ p_u.length =
        2 * (b_u.length + 1) * m_u.length * 2 ^ p_u.length := by ring
    omega
  have he_len : (dropUnary w (logReduceLoopBits w p_u S b_u)).length = w.length := by
    rw [dropUnary_eq, List.length_drop, logReduceLoopBits_length]; omega
  have hprod_val : binVal (padFalse w (mulBits w (dropUnary w (logReduceLoopBits w p_u S b_u))
      (logSmallFPBits w p_u (padFalse w (pow2Bits (true :: p_u))) m_u))) =
      (logReduceLoop (binVal S) p_u.length b_u.length).2 *
        logSmallFP (2 ^ (p_u.length + 1)) m_u.length p_u.length := by
    rw [padFalse_val_of_lt]
    · rw [mulBits_val (le_of_eq he_len) (le_of_eq (logSmallFPBits_length _ _ _ _)), he_val, hlog2_val]
    · rw [mulBits_val (le_of_eq he_len) (le_of_eq (logSmallFPBits_length _ _ _ _)), he_val, hlog2_val]
      omega
  rw [padFalse_val_of_lt]
  · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (logSmallFPBits_length _ _ _ _)),
      hprod_val, hlogT_val]
  · rw [addBits_val_of_le (le_of_eq (padFalse_length _ _)) (le_of_eq (logSmallFPBits_length _ _ _ _)),
      hprod_val, hlogT_val]
    exact hsum_lt

/-! ## 4. Quantization `quantizeY` in `BitPoly` -/

/-- Compute `((2^k - 1) * num * 2^P) / den` in `BitPoly` at working width `w.length`. -/
def quantizeYBits (w k_u p_u num den : List Bool) : List Bool :=
  let w3 := w ++ w ++ w
  let twoK1 := subBits w (padFalse w (pow2Bits k_u)) [true]
  let prod := mulBits w twoK1 (padFalse w num)
  let shifted := padFalse w3 (replicateFalse p_u ++ prod)
  padFalse w (divBits w3 shifted (padFalse w3 den))

theorem quantizeYBits_length (w k_u p_u num den : List Bool) :
    (quantizeYBits w k_u p_u num den).length = w.length :=
  padFalse_length _ _

theorem quantizeYBits_bitPoly {m : ℕ} {w k_u p_u num den : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hk : BitPoly k_u) (hp : BitPoly p_u) (hnum : BitPoly num) (hden : BitPoly den) :
    BitPoly (fun v => BitPolyDyadicBits.quantizeYBits (w v) (k_u v) (p_u v) (num v) (den v)) := by
  unfold BitPolyDyadicBits.quantizeYBits
  have hw3 : BitPoly (fun v => w v ++ w v ++ w v) :=
    BitPoly.append (BitPoly.append hw hw) hw
  have htwoK1 : BitPoly (fun v => subBits (w v) (padFalse (w v) (pow2Bits (k_u v))) [true]) :=
    BitPoly.subBits hw (BitPoly.padFalse hw (pow2Bits_bitPoly hk)) (BitPoly.const [true])
  have hprod : BitPoly (fun v => mulBits (w v) (subBits (w v) (padFalse (w v) (pow2Bits (k_u v))) [true])
      (padFalse (w v) (num v))) :=
    BitPoly.mulBits hw htwoK1 (BitPoly.padFalse hw hnum)
  have hshifted : BitPoly (fun v => padFalse (w v ++ w v ++ w v)
      (replicateFalse (p_u v) ++ mulBits (w v) (subBits (w v) (padFalse (w v) (pow2Bits (k_u v))) [true])
        (padFalse (w v) (num v)))) :=
    BitPoly.padFalse hw3 (BitPoly.append (BitPoly.replicateFalse hp) hprod)
  exact BitPoly.padFalse hw (BitPoly.divBits hw3 hshifted (BitPoly.padFalse hw3 hden))

theorem quantizeYBits_val (w k_u p_u num den : List Bool)
    (hnum_len : num.length ≤ w.length)
    (hden_len : den.length ≤ (w ++ w ++ w).length)
    (hden_pos : 0 < binVal den)
    (hw_k : k_u.length + 1 ≤ w.length)
    (hw_p : p_u.length ≤ w.length)
    (hw_out : ((2 ^ k_u.length - 1) * binVal num * 2 ^ p_u.length) / binVal den < 2 ^ w.length) :
    binVal (quantizeYBits w k_u p_u num den) =
      ((2 ^ k_u.length - 1) * binVal num * 2 ^ p_u.length) / binVal den := by
  unfold quantizeYBits
  have h2k_lt : 2 ^ k_u.length < 2 ^ w.length :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have htwoK_val : binVal (padFalse w (pow2Bits k_u)) = 2 ^ k_u.length := by
    rw [padFalse_val_of_lt (by rw [pow2Bits_val]; exact h2k_lt), pow2Bits_val]
  have h1_len : ([true] : List Bool).length ≤ w.length := by simp; omega
  have htwoK1_val : binVal (subBits w (padFalse w (pow2Bits k_u)) [true]) = 2 ^ k_u.length - 1 := by
    rw [subBits_val, List.take_of_length_le (le_of_eq (padFalse_length _ _)),
      List.take_of_length_le h1_len, htwoK_val]; rfl
  have hprod_val : binVal (mulBits w (subBits w (padFalse w (pow2Bits k_u)) [true]) (padFalse w num)) =
      (2 ^ k_u.length - 1) * binVal num := by
    rw [mulBits_val (le_of_eq (subBits_length _ _ _)) (le_of_eq (padFalse_length _ _)),
      htwoK1_val, padFalse_val_of_le hnum_len]
  have hsh_len : (replicateFalse p_u ++ mulBits w (subBits w (padFalse w (pow2Bits k_u)) [true])
      (padFalse w num)).length ≤ (w ++ w ++ w).length := by
    simp [replicateFalse, mulBits_length]; omega
  have hsh_val : binVal (padFalse (w ++ w ++ w) (replicateFalse p_u ++
      mulBits w (subBits w (padFalse w (pow2Bits k_u)) [true]) (padFalse w num))) =
      (2 ^ k_u.length - 1) * binVal num * 2 ^ p_u.length := by
    rw [padFalse_val_of_le hsh_len, binVal_append, replicateFalse, binVal_replicate_false, zero_add,
      List.length_replicate, hprod_val, mul_comm]
  have hdiv_val : binVal (divBits (w ++ w ++ w)
      (padFalse (w ++ w ++ w) (replicateFalse p_u ++
        mulBits w (subBits w (padFalse w (pow2Bits k_u)) [true]) (padFalse w num)))
      (padFalse (w ++ w ++ w) den)) =
      ((2 ^ k_u.length - 1) * binVal num * 2 ^ p_u.length) / binVal den := by
    rw [divBits_val (le_of_eq (padFalse_length _ _)) (le_of_eq (padFalse_length _ _))
      (by rw [padFalse_val_of_le hden_len]; exact hden_pos), hsh_val, padFalse_val_of_le hden_len]
  rw [padFalse_val_of_lt (by rw [hdiv_val]; exact hw_out), hdiv_val]

end BitPolyDyadicBits
end TM2
end EntropyGames
