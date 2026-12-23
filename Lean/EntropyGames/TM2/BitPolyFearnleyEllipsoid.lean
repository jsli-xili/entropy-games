import EntropyGames.TM2.BitPolyFearnleyEval
import EntropyGames.Fearnley.RoundedEllipsoid

/-!
# BitPoly Compilation of Fearnley's Fixed-Precision Rounded Ellipsoid Oracle (`BitPolyFearnleyEllipsoid`)

This module compiles `ellipsoidBalOracleRounded` (from `RoundedEllipsoid.lean`) into a
`BitPoly` bit-string function `ellipsoidBalOracleRoundedZBits` with exact commutation.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyEllipsoid

open BitPolyAlgebra BitPolyArith EntropyGames.BitPolyFaddeev
open EntropyGames.Fearnley
open EntropyGames.TM2.BitPolyFearnleyPrim
open EntropyGames.TM2.BitPolyFearnleyDBM
open EntropyGames.TM2.BitPolyFearnleySum
open EntropyGames.TM2.BitPolyFearnleyState
open EntropyGames.TM2.BitPolyFearnleyEval

/-! ## 1. `BitPoly` Integer Math Primitives -/

private theorem frame_length_ge_add_one (x : List Bool) : x.length + 1 ≤ (frame x).length := by
  rw [frame_eq, List.length_append]
  have h : 1 ≤ (EntropyGames.encodeNat x.length).length := by
    unfold EntropyGames.encodeNat; simp
  omega

private theorem clampedLoop_cons (bd : List Bool) (step : List Bool → List Bool → List Bool)
    (init : List Bool) (b : Bool) (bs : List Bool) :
    clampedLoop bd step init (b :: bs) = (step bs (clampedLoop bd step init bs)).take bd.length := rfl

private theorem clampedLoop_nil_of_le (bd : List Bool) (step : List Bool → List Bool → List Bool)
    (init : List Bool) (hle : init.length ≤ bd.length) :
    clampedLoop bd step init [] = init := by
  unfold clampedLoop
  rw [List.take_of_length_le hle]; rfl

/-- Exact `BitPoly` integer square root on `encZ (n : ℤ)` (`0 ≤ n`), returning `encZ (Nat.sqrt n : ℤ)`. -/
def natSqrtExactBits (encA : List Bool) : List Bool :=
  let init := pack2 (encZ 0) (intAddBits encA (encZ 1))
  let bd := pad1024 encA
  let step : List Bool → List Bool → List Bool := fun _ st =>
    let lo := fstBits st
    let hi := sndBits st
    let mid := intFloorDivPosBits (intAddBits lo hi) (natToBin 2)
    let ok := intLeBits (intMulBits mid mid) encA
    bitIf ok (pack2 mid hi) (pack2 lo mid)
  fstBits (clampedLoop bd step init (encA ++ [true]))

theorem BitPoly.natSqrtExactBits {m : ℕ} {encA : (Fin m → List Bool) → List Bool}
    (hA : BitPoly encA) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.natSqrtExactBits (encA v)) := by
  have hinit := BitPoly.pack2 (BitPoly.const (encZ 0)) (BitPoly.intAddBits hA (BitPoly.const (encZ 1)))
  have hbd := BitPoly.pad1024 hA
  have hclk := BitPoly.append hA (BitPoly.const [true])
  have hA2 : BitPoly (fun w : Fin (m + 2) → List Bool => encA (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hA (fun i => BitPoly.proj i.succ.succ)
  have hlo := BitPoly.fstBits (BitPoly.proj (1 : Fin (m + 2)))
  have hhi := BitPoly.sndBits (BitPoly.proj (1 : Fin (m + 2)))
  have hmid := BitPoly.intFloorDivPosBits (BitPoly.intAddBits hlo hhi) (BitPoly.const (natToBin 2))
  have hok := BitPoly.intLeBits (BitPoly.intMulBits hmid hmid) hA2
  have hstep := BitPoly.bitIf hok (BitPoly.pack2 hmid hhi) (BitPoly.pack2 hlo hmid)
  refine (BitPoly.fstBits (BitPoly.clampedLoop hbd hclk hinit hstep)).of_eq fun v => ?_
  unfold BitPolyFearnleyEllipsoid.natSqrtExactBits; dsimp only; congr 1

private def sqrtLoopNat (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, h => (l, h)
  | k' + 1, l, h =>
    let mid := (l + h) / 2
    if mid * mid ≤ n then sqrtLoopNat n k' mid h else sqrtLoopNat n k' l mid

private theorem natSqrt_step_inv (n : ℕ) :
    ∀ (k lo hi : ℕ), lo < hi → lo * lo ≤ n → n < hi * hi → hi ≤ n + 1 →
      hi - lo ≤ 2 ^ k → (sqrtLoopNat n k lo hi).1 = Nat.sqrt n := by
  intro k
  induction k with
  | zero =>
    intro lo hi hlt hlo hhi _ hdiff
    have h1 : hi = lo + 1 := by omega
    subst h1
    unfold sqrtLoopNat; dsimp only
    have hle : lo ≤ Nat.sqrt n := Nat.le_sqrt.mpr hlo
    have hlt2 : Nat.sqrt n < lo + 1 := Nat.sqrt_lt.mpr hhi
    omega
  | succ k ih =>
    intro lo hi hlt hlo hhi hhi_le hdiff
    unfold sqrtLoopNat; dsimp only
    set mid := (lo + hi) / 2
    by_cases hmid : mid * mid ≤ n
    · simp only [hmid, ↓reduceIte]
      apply ih mid hi (by omega) hmid hhi hhi_le
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega
    · simp only [hmid, ↓reduceIte]
      have hlt_mid : lo < mid := by
        by_contra h
        have hle : mid ≤ lo := by omega
        have : mid * mid ≤ lo * lo := Nat.mul_le_mul hle hle
        omega
      apply ih lo mid hlt_mid hlo (by omega) (by omega)
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      omega

theorem natSqrtExactBits_eq (n : ℕ) :
    natSqrtExactBits (encZ (n : ℤ)) = encZ ((Nat.sqrt n : ℕ) : ℤ) := by
  unfold natSqrtExactBits; dsimp only
  set encA := encZ (n : ℤ)
  set bd := pad1024 encA
  set step : List Bool → List Bool → List Bool := fun _ st =>
    let lo := fstBits st
    let hi := sndBits st
    let mid := intFloorDivPosBits (intAddBits lo hi) (natToBin 2)
    let ok := intLeBits (intMulBits mid mid) encA
    bitIf ok (pack2 mid hi) (pack2 lo mid)
  have hencA_len : encA.length = (natToBin n).length + 1 := by
    unfold encA encZ BitPolyFearnleyPrim.encodeInt; simp
  have hstep_nat : ∀ (c : List Bool) (lo hi : ℕ),
      step c (pack2 (encZ (lo : ℤ)) (encZ (hi : ℤ))) =
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then pack2 (encZ (mid : ℤ)) (encZ (hi : ℤ))
      else pack2 (encZ (lo : ℤ)) (encZ (mid : ℤ)) := by
    intro c lo hi
    dsimp only [step]
    simp only [fstBits_pack2, sndBits_pack2, intAddBits_eq]
    rw [intFloorDivPosBits_eq _ 2 (by norm_num)]
    have hdiv : ((lo : ℤ) + (hi : ℤ)) / ((2 : ℕ) : ℤ) = (((lo + hi) / 2 : ℕ) : ℤ) := by omega
    rw [hdiv, intMulBits_eq]
    have hmul : (((lo + hi) / 2 : ℕ) : ℤ) * (((lo + hi) / 2 : ℕ) : ℤ) =
        ((((lo + hi) / 2 * ((lo + hi) / 2) : ℕ) : ℤ)) := by push_cast; ring
    rw [hmul]
    have hle_eq : intLeBits (encZ ((((lo + hi) / 2 * ((lo + hi) / 2) : ℕ) : ℤ))) encA =
        if (lo + hi) / 2 * ((lo + hi) / 2) ≤ n then [true] else [] := by
      show intLeBits (encZ ((((lo + hi) / 2 * ((lo + hi) / 2) : ℕ) : ℤ))) (encZ (n : ℤ)) = _
      rw [intLeBits_eq]
      by_cases h : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n
      · have hz : ((((lo + hi) / 2 * ((lo + hi) / 2) : ℕ) : ℤ)) ≤ (n : ℤ) := by exact_mod_cast h
        simp only [h, hz, ↓reduceIte]
      · have hz : ¬ ((((lo + hi) / 2 * ((lo + hi) / 2) : ℕ) : ℤ)) ≤ (n : ℤ) := by exact_mod_cast h
        simp only [h, hz, ↓reduceIte]
    rw [hle_eq]
    by_cases hle : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n <;> simp [hle, bitIf]
  have hlen_le : ∀ (lo hi : ℕ), lo ≤ n + 1 → hi ≤ n + 1 →
      (pack2 (encZ (lo : ℤ)) (encZ (hi : ℤ))).length ≤ bd.length := by
    intro lo hi hlo hhi
    have hn1 : (n + 1 : ℕ) < 2 ^ ((natToBin n).length + 1) := by
      have h1 := nat_lt_two_pow_natToBin_length n
      have h2 : 2 ^ ((natToBin n).length + 1) = 2 * 2 ^ (natToBin n).length := by rw [pow_succ]; ring
      have h3 : 1 ≤ 2 ^ (natToBin n).length := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hlo_len : (encZ (lo : ℤ)).length ≤ encA.length + 2 := by
      have h1 := encZ_length_le_of_natAbs_lt_two_pow (z := (lo : ℤ)) (k := (natToBin n).length + 1)
        (by simpa using lt_of_le_of_lt hlo hn1)
      omega
    have hhi_len : (encZ (hi : ℤ)).length ≤ encA.length + 2 := by
      have h1 := encZ_length_le_of_natAbs_lt_two_pow (z := (hi : ℤ)) (k := (natToBin n).length + 1)
        (by simpa using lt_of_le_of_lt hhi hn1)
      omega
    have hp := pack2_length_le (encZ (lo : ℤ)) (encZ (hi : ℤ))
    have hbd : bd.length = 1024 * (encA.length + 1) := pad1024_length encA
    omega
  have hsqrt_le : ∀ (k lo hi : ℕ), lo ≤ n + 1 → hi ≤ n + 1 →
      (sqrtLoopNat n k lo hi).1 ≤ n + 1 ∧ (sqrtLoopNat n k lo hi).2 ≤ n + 1 := by
    intro k; induction k with
    | zero => intro lo hi hlo hhi; exact ⟨hlo, hhi⟩
    | succ k ih =>
      intro lo hi hlo hhi; unfold sqrtLoopNat; dsimp only
      split_ifs <;> exact ih _ _ (by omega) (by omega)
  have hsqrt_succ : ∀ (k lo hi : ℕ),
      sqrtLoopNat n (k + 1) lo hi =
      let r := sqrtLoopNat n k lo hi
      let mid := (r.1 + r.2) / 2
      if mid * mid ≤ n then (mid, r.2) else (r.1, mid) := by
    intro k; induction k with
    | zero => intro lo hi; rfl
    | succ k ih =>
      intro lo hi
      conv_lhs => unfold sqrtLoopNat
      conv_rhs => unfold sqrtLoopNat
      dsimp only
      by_cases hmid : (lo + hi) / 2 * ((lo + hi) / 2) ≤ n
      · simp only [hmid, ↓reduceIte]; exact ih _ _
      · simp only [hmid, ↓reduceIte]; exact ih _ _
  have hloop : ∀ (L : List Bool) (lo hi : ℕ), lo ≤ n + 1 → hi ≤ n + 1 →
      clampedLoop bd step (pack2 (encZ (lo : ℤ)) (encZ (hi : ℤ))) L =
      let res := sqrtLoopNat n L.length lo hi
      pack2 (encZ (res.1 : ℤ)) (encZ (res.2 : ℤ)) := by
    intro L
    induction L with
    | nil => intro lo hi hlo hhi; exact clampedLoop_nil_of_le _ _ _ (hlen_le lo hi hlo hhi)
    | cons b bs ih =>
      intro lo hi hlo hhi
      rw [clampedLoop_cons, ih lo hi hlo hhi, hstep_nat bs]
      simp only [List.length_cons, hsqrt_succ]
      have hrb := hsqrt_le bs.length lo hi hlo hhi
      set r := sqrtLoopNat n bs.length lo hi
      by_cases hle : (r.1 + r.2) / 2 * ((r.1 + r.2) / 2) ≤ n
      · simp only [hle, ↓reduceIte]
        exact List.take_of_length_le (hlen_le ((r.1 + r.2) / 2) r.2 (by omega) hrb.2)
      · simp only [hle, ↓reduceIte]
        exact List.take_of_length_le (hlen_le r.1 ((r.1 + r.2) / 2) hrb.1 (by omega))
  have hinit_eq : intAddBits encA (encZ 1) = encZ ((n + 1 : ℕ) : ℤ) := by
    rw [intAddBits_eq]; congr 1
  rw [hinit_eq]
  change fstBits (clampedLoop bd step (pack2 (encZ (0 : ℕ)) (encZ ((n + 1 : ℕ) : ℤ))) (encA ++ [true])) = _
  rw [hloop (encA ++ [true]) 0 (n + 1) (by omega) (le_refl _), fstBits_pack2]
  congr 2
  apply natSqrt_step_inv n (encA ++ [true]).length 0 (n + 1) (by omega) (by omega) (by nlinarith) (le_refl _)
  simp only [List.length_append, List.length_singleton, hencA_len]
  have h1 := nat_lt_two_pow_natToBin_length n
  have h2 : 2 ^ ((natToBin n).length + 1 + 1) = 4 * 2 ^ (natToBin n).length := by
    rw [show (natToBin n).length + 1 + 1 = (natToBin n).length + 2 by omega, pow_add]; ring
  omega

/-- Exact `BitPoly` Euclidean GCD on `encZ (a : ℤ), encZ (b : ℤ)` (`0 ≤ a, b`), returning `encZ (Nat.gcd a b : ℤ)`. -/
def natGcdExactBits (encA encB : List Bool) : List Bool :=
  let init := pack2 encA encB
  let bd := pad1024 (encA ++ encB)
  let ab := encA ++ encB
  let clk := ab ++ ab ++ [true, true, true, true]
  let step : List Bool → List Bool → List Bool := fun _ st =>
    let x := fstBits st
    let y := sndBits st
    let isZero := intEqBits y (encZ 0)
    let q := intFloorDivPosBits x y.tail
    let r := intSubBits x (intMulBits y q)
    bitIf isZero st (pack2 y r)
  fstBits (clampedLoop bd step init clk)

theorem BitPoly.natGcdExactBits {m : ℕ} {encA encB : (Fin m → List Bool) → List Bool}
    (hA : BitPoly encA) (hB : BitPoly encB) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.natGcdExactBits (encA v) (encB v)) := by
  have hinit := BitPoly.pack2 hA hB
  have hAB := BitPoly.append hA hB
  have hbd := BitPoly.pad1024 hAB
  have hclk := BitPoly.append (BitPoly.append hAB hAB) (BitPoly.const [true, true, true, true])
  have hst : BitPoly (fun w : Fin (m + 2) → List Bool => w 1) := BitPoly.proj (1 : Fin (m + 2))
  have hx := BitPoly.fstBits hst
  have hy := BitPoly.sndBits hst
  have hisZero := BitPoly.intEqBits hy (BitPoly.const (encZ 0))
  have hq := BitPoly.intFloorDivPosBits hx (BitPoly.tail hy)
  have hr := BitPoly.intSubBits hx (BitPoly.intMulBits hy hq)
  have hstep := BitPoly.bitIf hisZero hst (BitPoly.pack2 hy hr)
  refine (BitPoly.fstBits (BitPoly.clampedLoop hbd hclk hinit hstep)).of_eq fun v => ?_
  unfold BitPolyFearnleyEllipsoid.natGcdExactBits; dsimp only; congr 1

private def gcdLoopNat : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y => (x, y)
  | k + 1, x, y => if y = 0 then (x, 0) else gcdLoopNat k y (x % y)

private theorem gcdLoopNat_gcd (k x y : ℕ) :
    Nat.gcd (gcdLoopNat k x y).1 (gcdLoopNat k x y).2 = Nat.gcd x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    unfold gcdLoopNat
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy, ↓reduceIte, ih]
      rw [Nat.gcd_comm y (x % y), ← Nat.gcd_rec y x, Nat.gcd_comm]

private theorem mod_mod_two_mul_lt {x y : ℕ} (hy_pos : 0 < y) (hr1 : 0 < x % y) :
    2 * (y % (x % y)) < y := by
  have hr1_lt : x % y < y := Nat.mod_lt x hy_pos
  by_cases hhalf : 2 * (x % y) ≤ y
  · have hr2_lt : y % (x % y) < x % y := Nat.mod_lt y hr1
    omega
  · have hdiv : y / (x % y) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hq := Nat.div_add_mod y (x % y)
    rw [hdiv, mul_one] at hq
    linarith

private theorem gcdLoopNat_snd_zero (k x y : ℕ) (h : y < 2 ^ (k / 2)) :
    (gcdLoopNat k x y).2 = 0 := by
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    match k with
    | 0 => simp at h; subst h; rfl
    | 1 => simp at h; subst h; rfl
    | k + 2 =>
      unfold gcdLoopNat
      by_cases hy : y = 0
      · simp [hy]
      · simp only [hy, ↓reduceIte]
        unfold gcdLoopNat
        by_cases hr1 : x % y = 0
        · simp [hr1]
        · simp only [hr1, ↓reduceIte]
          have h2lt : 2 * (y % (x % y)) < y := mod_mod_two_mul_lt (by omega) (by omega)
          have hpow : 2 ^ ((k + 2) / 2) = 2 * 2 ^ (k / 2) := by
            rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]; ring
          exact ih k (by omega) (x % y) (y % (x % y)) (by omega)

theorem natGcdExactBits_eq (a b : ℕ) :
    natGcdExactBits (encZ (a : ℤ)) (encZ (b : ℤ)) = encZ ((Nat.gcd a b : ℕ) : ℤ) := by
  unfold natGcdExactBits; dsimp only
  set encA := encZ (a : ℤ)
  set encB := encZ (b : ℤ)
  set bd := pad1024 (encA ++ encB)
  set clk := (encA ++ encB) ++ (encA ++ encB) ++ [true, true, true, true]
  set step : List Bool → List Bool → List Bool := fun _ st =>
    let x := fstBits st
    let y := sndBits st
    let isZero := intEqBits y (encZ 0)
    let q := intFloorDivPosBits x y.tail
    let r := intSubBits x (intMulBits y q)
    bitIf isZero st (pack2 y r)
  have hstep_nat : ∀ (c : List Bool) (x y : ℕ),
      step c (pack2 (encZ (x : ℤ)) (encZ (y : ℤ))) =
      if y = 0 then pack2 (encZ (x : ℤ)) (encZ 0)
      else pack2 (encZ (y : ℤ)) (encZ ((x % y : ℕ) : ℤ)) := by
    intro c x y
    dsimp only [step]
    simp only [fstBits_pack2, sndBits_pack2, intEqBits_eq]
    by_cases hy : y = 0
    · subst hy; simp [bitIf]
    · have hyZ : (y : ℤ) ≠ 0 := by omega
      simp only [hy, hyZ, ↓reduceIte, bitIf]
      have hyt : (encZ (y : ℤ)).tail = natToBin y := rfl
      rw [hyt, intFloorDivPosBits_eq (x : ℤ) y (by omega), intMulBits_eq, intSubBits_eq]
      congr 2
      have hdiv : (x : ℤ) / (y : ℤ) = ((x / y : ℕ) : ℤ) := by omega
      rw [hdiv]
      have hmod : (y : ℤ) * ((x / y : ℕ) : ℤ) + ((x % y : ℕ) : ℤ) = (x : ℤ) := by exact_mod_cast Nat.div_add_mod x y
      linarith
  have hlen_le : ∀ (x y : ℕ), x ≤ max a b → y ≤ max a b →
      (pack2 (encZ (x : ℤ)) (encZ (y : ℤ))).length ≤ bd.length := by
    intro x y hx hy
    have hmax : max a b < 2 ^ ((encA ++ encB).length) := by
      have ha : a < 2 ^ (natToBin a).length := nat_lt_two_pow_natToBin_length a
      have hb : b < 2 ^ (natToBin b).length := nat_lt_two_pow_natToBin_length b
      have hla : (natToBin a).length ≤ (encA ++ encB).length := by
        have : encA.length = (natToBin a).length + 1 := by
          unfold encA encZ BitPolyFearnleyPrim.encodeInt; simp
        rw [List.length_append]; omega
      have hlb : (natToBin b).length ≤ (encA ++ encB).length := by
        have : encB.length = (natToBin b).length + 1 := by
          unfold encB encZ BitPolyFearnleyPrim.encodeInt; simp
        rw [List.length_append]; omega
      have ha2 := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hla)
      have hb2 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hlb)
      omega
    have hx_len := encZ_length_le_of_natAbs_lt_two_pow (z := (x : ℤ)) (k := (encA ++ encB).length)
      (by simpa using lt_of_le_of_lt hx hmax)
    have hy_len := encZ_length_le_of_natAbs_lt_two_pow (z := (y : ℤ)) (k := (encA ++ encB).length)
      (by simpa using lt_of_le_of_lt hy hmax)
    have hp := pack2_length_le (encZ (x : ℤ)) (encZ (y : ℤ))
    have hbd : bd.length = 1024 * ((encA ++ encB).length + 1) := pad1024_length (encA ++ encB)
    omega
  have hgcd_le : ∀ (k x y : ℕ), x ≤ max a b → y ≤ max a b →
      (gcdLoopNat k x y).1 ≤ max a b ∧ (gcdLoopNat k x y).2 ≤ max a b := by
    intro k; induction k with
    | zero => intro x y hx hy; exact ⟨hx, hy⟩
    | succ k ih =>
      intro x y hx hy; unfold gcdLoopNat
      by_cases hy0 : y = 0
      · simp only [hy0, ↓reduceIte]; exact ⟨hx, by omega⟩
      · simp only [hy0, ↓reduceIte]
        exact ih y (x % y) hy (le_trans (le_of_lt (Nat.mod_lt x (by omega))) hy)
  have hgcd_succ : ∀ (k x y : ℕ),
      gcdLoopNat (k + 1) x y =
      let r := gcdLoopNat k x y
      if r.2 = 0 then (r.1, 0) else (r.2, r.1 % r.2) := by
    intro k; induction k with
    | zero => intro x y; rfl
    | succ k ih =>
      intro x y
      conv_lhs => unfold gcdLoopNat
      conv_rhs => unfold gcdLoopNat
      by_cases hy0 : y = 0
      · simp [hy0]
      · simp only [hy0, ↓reduceIte]; exact ih y (x % y)
  have hloop : ∀ (L : List Bool) (x y : ℕ), x ≤ max a b → y ≤ max a b →
      clampedLoop bd step (pack2 (encZ (x : ℤ)) (encZ (y : ℤ))) L =
      let res := gcdLoopNat L.length x y
      pack2 (encZ (res.1 : ℤ)) (encZ (res.2 : ℤ)) := by
    intro L
    induction L with
    | nil => intro x y hx hy; exact clampedLoop_nil_of_le _ _ _ (hlen_le x y hx hy)
    | cons c cs ih =>
      intro x y hx hy
      rw [clampedLoop_cons, ih x y hx hy, hstep_nat cs]
      simp only [List.length_cons, hgcd_succ]
      have hrb := hgcd_le cs.length x y hx hy
      set r := gcdLoopNat cs.length x y
      by_cases hy0 : r.2 = 0
      · simp only [hy0, ↓reduceIte]
        exact List.take_of_length_le (by simpa using hlen_le r.1 0 hrb.1 (by omega))
      · simp only [hy0, ↓reduceIte]
        have hmod_le : r.1 % r.2 ≤ max a b := le_trans (le_of_lt (Nat.mod_lt r.1 (by omega))) hrb.2
        exact List.take_of_length_le (hlen_le r.2 (r.1 % r.2) hrb.2 hmod_le)
  change fstBits (clampedLoop bd step (pack2 (encZ (a : ℤ)) (encZ (b : ℤ))) clk) = _
  rw [hloop clk a b (le_max_left a b) (le_max_right a b), fstBits_pack2]
  have hz : (gcdLoopNat clk.length a b).2 = 0 := by
    apply gcdLoopNat_snd_zero clk.length a b
    have hb : b < 2 ^ (natToBin b).length := nat_lt_two_pow_natToBin_length b
    have hclk : (natToBin b).length ≤ clk.length / 2 := by
      have hlb : encB.length = (natToBin b).length + 1 := by
        unfold encB encZ BitPolyFearnleyPrim.encodeInt; simp
      simp only [clk, List.length_append, List.length_cons, List.length_nil]
      omega
    exact lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hclk)
  have hgcd := gcdLoopNat_gcd clk.length a b
  rw [hz, Nat.gcd_zero_right] at hgcd
  rw [hgcd]

/-- Binary `2 ^ p` from unary `p_u` (`p_u.length = p`): `false^p ++ [true]`. -/
def twoPowBinBits (p_u : List Bool) : List Bool :=
  fixedLoop (fun _ acc => false :: acc) [true] p_u

theorem BitPoly.twoPowBinBits {m : ℕ} {p_u : (Fin m → List Bool) → List Bool} (hp : BitPoly p_u) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.twoPowBinBits (p_u v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool => false :: w 1) :=
    BitPoly.cons false (BitPoly.proj (1 : Fin (m + 2)))
  refine (BitPoly.fixedLoop 2 1 hp (BitPoly.const [true]) hstep ?_).of_eq fun _ => rfl
  intro c v; simp only [Fin.cons_one, Fin.cons_zero]
  have hlen : ∀ L : List Bool, (fixedLoop (fun _ acc => false :: acc) [true] L).length = L.length + 1 := by intro L; induction L with | nil => rfl | cons _ _ ih => simp [fixedLoop, ih]
  rw [hlen, pow_one]; omega

private theorem natToBin_two_mul {n : ℕ} (hn : 0 < n) :
    natToBin (2 * n) = false :: natToBin n := by
  match h : 2 * n with
  | 0 => omega
  | m + 1 =>
    rw [natToBin.eq_def]
    dsimp only
    have hm1 : (m + 1) % 2 = 0 := by omega
    have hm2 : (m + 1) / 2 = n := by omega
    simp [hm1, hm2]

theorem twoPowBinBits_eq (p : ℕ) :
    twoPowBinBits (unaryConst p) = natToBin (2 ^ p) := by
  unfold twoPowBinBits unaryConst
  induction p with
  | zero =>
    simp only [List.replicate_zero, fixedLoop, pow_zero]
    rw [natToBin.eq_def]; simp [natToBin.eq_def]
  | succ p ih =>
    simp only [List.replicate_succ, fixedLoop, ih]
    have h2 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
    rw [h2, natToBin_two_mul (by positivity)]

/-- Unary `Nat.log2 n` from `natToBin n` (`(natToBin n).tail` converted to unary `true`s). -/
def natLog2UnaryBits (a_bin : List Bool) : List Bool :=
  fixedLoop (fun _ acc => true :: acc) [] a_bin.tail

theorem BitPoly.natLog2UnaryBits {m : ℕ} {a : (Fin m → List Bool) → List Bool} (ha : BitPoly a) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.natLog2UnaryBits (a v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool => true :: w 1) :=
    BitPoly.cons true (BitPoly.proj (1 : Fin (m + 2)))
  refine (BitPoly.fixedLoop 2 1 (BitPoly.tail ha) (BitPoly.const []) hstep ?_).of_eq fun _ => rfl
  intro c v; simp only [Fin.cons_one, Fin.cons_zero]
  have hlen : ∀ L : List Bool, (fixedLoop (fun _ acc => true :: acc) [] L).length = L.length := by intro L; induction L with | nil => rfl | cons _ _ ih => simp [fixedLoop, ih]
  rw [hlen, pow_one]; omega

private theorem natToBin_length_eq_log2 (n : ℕ) (hn : 0 < n) :
    (natToBin n).length = Nat.log2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this
      rw [natToBin.eq_def]; simp [natToBin.eq_def, Nat.log2_def]
    · match h : n with
      | 0 => omega
      | m + 1 =>
        have hdiv_pos : 0 < (m + 1) / 2 := by omega
        have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
        have hbin : natToBin (m + 1) = (((m + 1) % 2 == 1) :: natToBin ((m + 1) / 2)) := by
          rw [natToBin.eq_def]
        rw [hbin, List.length_cons, ih ((m + 1) / 2) hdiv_lt hdiv_pos]
        conv_rhs => rw [Nat.log2_def]
        simp [show 2 ≤ m + 1 by omega]

theorem natLog2UnaryBits_eq (n : ℕ) :
    natLog2UnaryBits (natToBin n) = unaryConst (Nat.log2 n) := by
  have hfl : ∀ (L : List Bool), fixedLoop (fun _ acc => true :: acc) [] L = unaryConst L.length := by
    intro L; induction L with
    | nil => rfl
    | cons _ xs ih => simp only [fixedLoop, ih, unaryConst, List.length_cons, List.replicate_succ]
  unfold natLog2UnaryBits
  rw [hfl]
  by_cases hn : n = 0
  · subst hn; rw [natToBin.eq_def]; simp [Nat.log2_def]
  · have hpos : 0 < n := by omega
    have hlen := natToBin_length_eq_log2 n hpos
    cases h : natToBin n with
    | nil => rw [h] at hlen; simp at hlen
    | cons b bs =>
      rw [h] at hlen
      simp only [List.tail_cons, List.length_cons] at hlen ⊢
      congr 1; omega


/-! ## 2. Unary Parameter Helpers & Pure-`ℤ` Mirrors of `RoundedEllipsoid` -/

/-- Unary multiplication: `unaryMulBits (unaryConst a) (unaryConst b) = unaryConst (a * b)`. -/
def unaryMulBits (a_u b_u : List Bool) : List Bool :=
  fixedLoop (fun _ acc => b_u ++ acc) [] a_u

private theorem BitPoly_unaryMulBits_pair :
    BitPoly (fun v : Fin 2 → List Bool => unaryMulBits (v 0) (v 1)) := by
  have hstep : BitPoly (fun w : Fin 4 → List Bool => w 3 ++ w 1) :=
    BitPoly.append (BitPoly.proj (3 : Fin 4)) (BitPoly.proj (1 : Fin 4))
  refine (BitPoly.fixedLoop 1 2 (BitPoly.proj (0 : Fin 2)) (BitPoly.const []) hstep ?_).of_eq fun _ => rfl
  intro c v; simp only [Fin.cons_one, Fin.cons_zero]
  have hlen : ∀ L : List Bool,
      (fixedLoop (fun _ acc => v 1 ++ acc) [] L).length = L.length * (v 1).length := by
    intro L; induction L with
    | nil => simp [fixedLoop]
    | cons _ xs ih => simp only [fixedLoop, List.length_append, ih, List.length_cons, Nat.succ_mul]; omega
  change (fixedLoop (fun _ acc => v 1 ++ acc) [] c).length ≤ _
  rw [hlen]
  have hv1 : (v 1).length ≤ tupleLen v := by
    have := BitPolyAlgebra.length_le_tupleLen v (1 : Fin 2); exact this
  nlinarith

theorem BitPoly.unaryMulBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.unaryMulBits (a v) (b v)) := by
  refine (BitPoly.comp BitPoly_unaryMulBits_pair (hs := fun i v => if i.val = 0 then a v else b v)
    (fun i => by fin_cases i <;> simpa using ‹_›)).of_eq fun v => rfl

theorem unaryMulBits_eq (a b : ℕ) :
    unaryMulBits (unaryConst a) (unaryConst b) = unaryConst (a * b) := by
  unfold unaryMulBits unaryConst
  induction a with
  | zero => simp [fixedLoop]
  | succ a ih =>
    simp only [List.replicate_succ, fixedLoop, ih, Nat.succ_mul]
    rw [← List.replicate_add, add_comm]

/-- Convert unary `unaryConst d` to `encZ (d : ℤ)`. -/
def unaryToIntBits (d_u : List Bool) : List Bool :=
  clampedLoop (pad1024 d_u) (fun _ acc => intAddBits acc (encZ 1)) (encZ 0) d_u

theorem BitPoly.unaryToIntBits {m : ℕ} {d_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.unaryToIntBits (d_u v)) := by
  have hstep := BitPoly.intAddBits (BitPoly.proj (1 : Fin (m + 2))) (BitPoly.const (encZ 1))
  refine (BitPoly.clampedLoop (BitPoly.pad1024 hd) hd (BitPoly.const (encZ 0)) hstep).of_eq fun v => ?_
  unfold BitPolyFearnleyEllipsoid.unaryToIntBits; congr 1

theorem unaryToIntBits_eq (d : ℕ) :
    unaryToIntBits (unaryConst d) = encZ (d : ℤ) := by
  unfold unaryToIntBits
  set bd := pad1024 (unaryConst d)
  have hlen_le : ∀ k : ℕ, k ≤ d → (encZ (k : ℤ)).length ≤ bd.length := by
    intro k hk
    have hlt : k < 2 ^ d := lt_of_le_of_lt hk Nat.lt_two_pow_self
    have h1 := encZ_length_le_of_natAbs_lt_two_pow (z := (k : ℤ)) (k := d) (by simpa using hlt)
    have hbd : bd.length = 1024 * (d + 1) := by
      have := pad1024_length (unaryConst d); rw [unaryConst_length] at this; exact this
    omega
  have hloop : ∀ L : List Bool, L.length ≤ d →
      clampedLoop bd (fun _ acc => intAddBits acc (encZ 1)) (encZ 0) L = encZ (L.length : ℤ) := by
    intro L; induction L with
    | nil => intro _; exact clampedLoop_nil_of_le _ _ _ (hlen_le 0 (by omega))
    | cons _ xs ih =>
      intro hL
      rw [clampedLoop_cons, ih (by simp at hL; omega), intAddBits_eq]
      have hcast : (xs.length : ℤ) + 1 = ((xs.length + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, List.length_cons]
      exact List.take_of_length_le (hlen_le (xs.length + 1) (by simp at hL; omega))
  rw [hloop (unaryConst d) (by rw [unaryConst_length]), unaryConst_length]

/-- Unary `ellipsoidSteps N d W_nat Q_denom`. -/
def ellipsoidStepsUnaryBits (encN_bin encD_u encW_bin encQ_bin : List Bool) : List Bool :=
  let encD := unaryToIntBits encD_u
  let encN := false :: encN_bin
  let encW := false :: encW_bin
  let encQ := false :: encQ_bin
  let arg := intAddBits
    (intMulBits (intMulBits (intMulBits (intMulBits (encZ 4) encD) encN)
      (intAddBits (intMulBits (encZ 2) encW) (encZ 1))) encQ) (encZ 2)
  let lg := natLog2UnaryBits arg.tail
  unaryMulBits (unaryConst 8)
    (unaryMulBits (encD_u ++ [true]) (unaryMulBits encD_u (lg ++ [true, true])))

theorem BitPoly.ellipsoidStepsUnaryBits {m : ℕ}
    {encN encD encW encQ : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD : BitPoly encD) (hW : BitPoly encW) (hQ : BitPoly encQ) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidStepsUnaryBits (encN v) (encD v) (encW v) (encQ v)) := by
  have hd := BitPoly.unaryToIntBits hD
  have hn := BitPoly.cons false hN
  have hw := BitPoly.cons false hW
  have hq := BitPoly.cons false hQ
  have harg := BitPoly.intAddBits
    (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 4)) hd) hn)
      (BitPoly.intAddBits (BitPoly.intMulBits (BitPoly.const (encZ 2)) hw) (BitPoly.const (encZ 1)))) hq)
    (BitPoly.const (encZ 2))
  have hlg := BitPoly.natLog2UnaryBits (BitPoly.tail harg)
  exact (BitPoly.unaryMulBits (BitPoly.const (unaryConst 8))
    (BitPoly.unaryMulBits (BitPoly.append hD (BitPoly.const [true]))
      (BitPoly.unaryMulBits hD (BitPoly.append hlg (BitPoly.const [true, true]))))).of_eq fun _ => rfl

theorem ellipsoidStepsUnaryBits_eq (N d W_nat Q_denom : ℕ) :
    ellipsoidStepsUnaryBits (natToBin N) (unaryConst d) (natToBin W_nat) (natToBin Q_denom) =
      unaryConst (ellipsoidSteps N d W_nat Q_denom) := by
  unfold ellipsoidStepsUnaryBits ellipsoidSteps
  dsimp only
  rw [unaryToIntBits_eq]
  have hN : (false :: natToBin N) = encZ (N : ℤ) := rfl
  have hW : (false :: natToBin W_nat) = encZ (W_nat : ℤ) := rfl
  have hQ : (false :: natToBin Q_denom) = encZ (Q_denom : ℤ) := rfl
  rw [hN, hW, hQ]
  simp only [intMulBits_eq, intAddBits_eq]
  have harg : (4 * (d : ℤ) * (N : ℤ) * (2 * (W_nat : ℤ) + 1) * (Q_denom : ℤ) + 2) =
      ((4 * d * N * (2 * W_nat + 1) * Q_denom + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [harg]
  have htail : (encZ ((4 * d * N * (2 * W_nat + 1) * Q_denom + 2 : ℕ) : ℤ)).tail =
      natToBin (4 * d * N * (2 * W_nat + 1) * Q_denom + 2) := rfl
  rw [htail, natLog2UnaryBits_eq]
  have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
    unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hl2 : unaryConst (Nat.log2 (4 * d * N * (2 * W_nat + 1) * Q_denom + 2)) ++ [true, true] =
      unaryConst (Nat.log2 (4 * d * N * (2 * W_nat + 1) * Q_denom + 2) + 2) := by
    unfold unaryConst; rw [show [true, true] = List.replicate 2 true from rfl, ← List.replicate_add]
  rw [hd1, hl2, unaryMulBits_eq, unaryMulBits_eq, unaryMulBits_eq]
  congr 1; ring

/-- Unary `ellipsoidStepsRounded N d W_nat Q_denom`. -/
def ellipsoidStepsRoundedUnaryBits (encN_bin encD_u encW_bin encQ_bin : List Bool) : List Bool :=
  let s := ellipsoidStepsUnaryBits encN_bin encD_u encW_bin encQ_bin
  unaryMulBits (unaryConst 4) s

theorem BitPoly.ellipsoidStepsRoundedUnaryBits {m : ℕ}
    {encN encD encW encQ : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD : BitPoly encD) (hW : BitPoly encW) (hQ : BitPoly encQ) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidStepsRoundedUnaryBits (encN v) (encD v) (encW v) (encQ v)) :=
  (BitPoly.unaryMulBits (BitPoly.const (unaryConst 4))
    (BitPoly.ellipsoidStepsUnaryBits hN hD hW hQ)).of_eq fun _ => rfl

theorem ellipsoidStepsRoundedUnaryBits_eq (N d W_nat Q_denom : ℕ) :
    ellipsoidStepsRoundedUnaryBits (natToBin N) (unaryConst d) (natToBin W_nat) (natToBin Q_denom) =
      unaryConst (ellipsoidStepsRounded N d W_nat Q_denom) := by
  unfold ellipsoidStepsRoundedUnaryBits ellipsoidStepsRounded
  rw [ellipsoidStepsUnaryBits_eq, unaryMulBits_eq]
  unfold ellipsoidSteps; congr 1; ring

/-- Unary `ellipsoidPrec N d W_nat Q_denom`. -/
def ellipsoidPrecUnaryBits (encN_bin encD_u encW_bin encQ_bin : List Bool) : List Bool :=
  let s := ellipsoidStepsRoundedUnaryBits encN_bin encD_u encW_bin encQ_bin
  let lgD := natLog2UnaryBits (unaryToIntBits (encD_u ++ [true, true])).tail
  (s ++ s) ++ unaryMulBits (unaryConst 6) lgD ++ unaryConst 12

theorem BitPoly.ellipsoidPrecUnaryBits {m : ℕ}
    {encN encD encW encQ : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD : BitPoly encD) (hW : BitPoly encW) (hQ : BitPoly encQ) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidPrecUnaryBits (encN v) (encD v) (encW v) (encQ v)) := by
  have hs := BitPoly.ellipsoidStepsRoundedUnaryBits hN hD hW hQ
  have hlgD := BitPoly.natLog2UnaryBits (BitPoly.tail (BitPoly.unaryToIntBits (BitPoly.append hD (BitPoly.const [true, true]))))
  exact (BitPoly.append (BitPoly.append (BitPoly.append hs hs)
    (BitPoly.unaryMulBits (BitPoly.const (unaryConst 6)) hlgD)) (BitPoly.const (unaryConst 12))).of_eq fun _ => rfl

theorem ellipsoidPrecUnaryBits_eq (N d W_nat Q_denom : ℕ) :
    ellipsoidPrecUnaryBits (natToBin N) (unaryConst d) (natToBin W_nat) (natToBin Q_denom) =
      unaryConst (ellipsoidPrec N d W_nat Q_denom) := by
  unfold ellipsoidPrecUnaryBits ellipsoidPrec
  dsimp only
  rw [ellipsoidStepsRoundedUnaryBits_eq]
  have hd2 : unaryConst d ++ [true, true] = unaryConst (d + 2) := by
    unfold unaryConst; rw [show [true, true] = List.replicate 2 true from rfl, ← List.replicate_add]
  rw [hd2, unaryToIntBits_eq]
  have htail : (encZ ((d + 2 : ℕ) : ℤ)).tail = natToBin (d + 2) := rfl
  rw [htail, natLog2UnaryBits_eq, unaryMulBits_eq]
  unfold unaryConst
  rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add]
  congr 1; omega

/-! ### Pure-`ℤ` Exact Mirrors of `boxSepOracle` and `ellipsoidStepRounded` -/


/-- Pure-`ℤ` mirror of `boxSepOracle N (fun i => cNum i / P)` for `0 < P`. -/
def boxSepOracleZ {d : ℕ} (N P : ℕ) (cNum : Fin d → ℤ) : Option (Fin d → ℤ) :=
  match (List.finRange d).find? (fun i => decide (cNum i < (P : ℤ) ∨ (N : ℤ) * (P : ℤ) < cNum i)) with
  | none => none
  | some i =>
    if cNum i < (P : ℤ) then some (fun j => if j = i then -1 else 0)
    else some (fun j => if j = i then 1 else 0)

theorem boxSepOracleZ_eq {d : ℕ} (N P : ℕ) (hP : 0 < P) (cNum : Fin d → ℤ) :
    (boxSepOracleZ N P cNum).map (fun g => fun j => (g j : ℚ)) =
      boxSepOracle N (fun i => (cNum i : ℚ) / (P : ℚ)) := by
  have hPpos : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hlt1 : ∀ i : Fin d, (cNum i : ℚ) / (P : ℚ) < 1 ↔ cNum i < (P : ℤ) := fun i => by
    rw [div_lt_one hPpos]; exact_mod_cast Iff.rfl
  have hgtN : ∀ i : Fin d, (N : ℚ) < (cNum i : ℚ) / (P : ℚ) ↔ (N : ℤ) * (P : ℤ) < cNum i := fun i => by
    rw [lt_div_iff₀ hPpos]; exact_mod_cast Iff.rfl
  have hpred : (fun i : Fin d => decide (cNum i < (P : ℤ) ∨ (N : ℤ) * (P : ℤ) < cNum i)) =
      (fun i : Fin d => decide ((cNum i : ℚ) / (P : ℚ) < 1 ∨ (N : ℚ) < (cNum i : ℚ) / (P : ℚ))) := by
    funext i; congr 1; exact propext (or_congr (hlt1 i).symm (hgtN i).symm)
  unfold boxSepOracleZ boxSepOracle
  rw [hpred]
  cases (List.finRange d).find? (fun i => decide ((cNum i : ℚ) / (P : ℚ) < 1 ∨ (N : ℚ) < (cNum i : ℚ) / (P : ℚ))) with
  | none => rfl
  | some i =>
    by_cases h : cNum i < (P : ℤ)
    · have hq : (cNum i : ℚ) / (P : ℚ) < 1 := (hlt1 i).mpr h
      simp only [h, hq, ↓reduceIte, Option.map_some]
      congr 1; funext j; split_ifs <;> simp
    · have hq : ¬((cNum i : ℚ) / (P : ℚ) < 1) := fun hc => h ((hlt1 i).mp hc)
      simp only [h, hq, ↓reduceIte, Option.map_some]
      congr 1; funext j; split_ifs <;> simp

/-- Pure-`ℤ` mirror of `ellipsoidStepRounded p c A g` where `c i = cNum i / P`,
`A i j = ANum i j / P`, `g i = gNum i / Dg`, and `P = 2^p`. Returns `(cTildeNum, ATildeNum)`
such that `cTilde i = cTildeNum i / P` and `ATilde i j = ATildeNum i j / P`! -/
def ellipsoidStepRoundedZ {d : ℕ} (P Dg : ℕ)
    (cNum : Fin d → ℤ) (ANum : Fin d → Fin d → ℤ) (gNum : Fin d → ℤ) :
    (Fin d → ℤ) × (Fin d → Fin d → ℤ) :=
  let AgNum : Fin d → ℤ := fun i => (List.finRange d).foldl (fun acc j => acc + ANum i j * gNum j) 0
  let qNum : ℤ := (List.finRange d).foldl (fun acc i => acc + gNum i * AgNum i) 0
  let qDen : ℕ := P * Dg * Dg
  let qAbs : ℕ := qNum.natAbs
  let gg : ℕ := Nat.gcd qAbs qDen
  let p_q : ℕ := qAbs / gg
  let r_q : ℕ := qDen / gg
  let K : ℕ := 32 * (d + 1)
  let m_q : ℕ := Nat.sqrt (K * K * p_q * r_q) + 1
  let cDen : ℤ := ((m_q : ℤ) * ((d + 1 : ℕ) : ℤ)) * (Dg : ℤ)
  let cTildeNum : Fin d → ℤ := fun i =>
    (cNum i * cDen - ((K * r_q : ℕ) : ℤ) * AgNum i) / cDen
  let cInfNum : ℤ := 16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ) + 1
  let cInfDen : ℤ := 16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ)
  let cGamNum : ℤ := 8 * (d : ℤ) * (d : ℤ) + 1
  let cGamDen : ℤ := 8 * ((d : ℤ) * (d : ℤ) - 1)
  let aDen : ℤ := cInfDen * cGamDen * (((d + 1 : ℕ) : ℤ) * qNum)
  let ATildeNum : Fin d → Fin d → ℤ := fun i j =>
    let u := min i j
    let v := max i j
    let num := cInfNum * cGamNum * (ANum u v * ((d + 1 : ℕ) : ℤ) * qNum - 2 * AgNum u * AgNum v)
    num / aDen + if i = j then (d : ℤ) else 0
  (cTildeNum, ATildeNum)

private theorem foldl_add_finRange_eq_sum {d : ℕ} (f : Fin d → ℤ) :
    (List.finRange d).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin d, f i := by
  have haux : ∀ (L : List (Fin d)) (init : ℤ),
      L.foldl (fun acc i => acc + f i) init = init + (L.map f).sum := by
    intro L; induction L with
    | nil => intro init; simp
    | cons a as ih => intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring
  rw [haux, zero_add]
  exact (Fin.sum_univ_def f).symm

private theorem int_ediv_eq_rat_floor (a b : ℤ) (hb : 0 < b) :
    (a / b : ℤ) = ⌊(a : ℚ) / (b : ℚ)⌋ := by
  have h1 : ((a / b : ℤ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := by
    rw [le_div_iff₀ (by exact_mod_cast hb)]
    have := Int.ediv_mul_le a (ne_of_gt hb)
    exact_mod_cast this
  have h2 : (a : ℚ) / (b : ℚ) < ((a / b : ℤ) : ℚ) + 1 := by
    rw [div_lt_iff₀ (by exact_mod_cast hb)]
    have hmod := Int.emod_lt_of_pos a hb
    have hdiv := Int.mul_ediv_add_emod a b
    have : a < (a / b + 1) * b := by nlinarith
    exact_mod_cast this
  exact (Int.floor_eq_iff.mpr ⟨h1, h2⟩).symm

theorem ellipsoidStepRoundedZ_eq {d : ℕ} (hd : 2 ≤ d) (p Dg : ℕ) (hDg : 0 < Dg)
    (cNum : Fin d → ℤ) (ANum : Fin d → Fin d → ℤ) (gNum : Fin d → ℤ)
    (hq_pos : 0 < (List.finRange d).foldl (fun acc i =>
      acc + gNum i * (List.finRange d).foldl (fun acc2 j => acc2 + ANum i j * gNum j) 0) 0) :
    let P : ℕ := 2 ^ p
    let c : Fin d → ℚ := fun i => (cNum i : ℚ) / (P : ℚ)
    let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (ANum i j : ℚ) / (P : ℚ)
    let g : Fin d → ℚ := fun i => (gNum i : ℚ) / (Dg : ℚ)
    let resZ := ellipsoidStepRoundedZ P Dg cNum ANum gNum
    let resQ := ellipsoidStepRounded p c A g
    (∀ i, resQ.1 i = (resZ.1 i : ℚ) / (P : ℚ)) ∧
    (∀ i j, resQ.2 i j = (resZ.2 i j : ℚ) / (P : ℚ)) := by
  dsimp only
  set P : ℕ := 2 ^ p
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hDg_q : (0 : ℚ) < (Dg : ℚ) := Nat.cast_pos.mpr hDg
  have hP_pow : (P : ℚ) = (2 : ℚ) ^ p := by simp [P]
  set AgNum : Fin d → ℤ := fun i => (List.finRange d).foldl (fun acc j => acc + ANum i j * gNum j) 0
  set qNum : ℤ := (List.finRange d).foldl (fun acc i => acc + gNum i * AgNum i) 0
  have hAg_eq : ∀ i : Fin d,
      ((Matrix.of fun r s => (ANum r s : ℚ) / (P : ℚ)).mulVec (fun s => (gNum s : ℚ) / (Dg : ℚ))) i =
        (AgNum i : ℚ) / ((P : ℚ) * (Dg : ℚ)) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, AgNum, foldl_add_finRange_eq_sum]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro j _; ring
  have hq_eq : dotProduct (fun i => (gNum i : ℚ) / (Dg : ℚ))
      ((Matrix.of fun r s => (ANum r s : ℚ) / (P : ℚ)).mulVec (fun s => (gNum s : ℚ) / (Dg : ℚ))) =
      (qNum : ℚ) / ((P : ℚ) * (Dg : ℚ) * (Dg : ℚ)) := by
    simp only [dotProduct, qNum, foldl_add_finRange_eq_sum]
    push_cast; rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [hAg_eq i]; ring
  set q : ℚ := (qNum : ℚ) / ((P : ℚ) * (Dg : ℚ) * (Dg : ℚ))
  set qDen : ℕ := P * Dg * Dg
  have hqDen_pos : 0 < qDen := Nat.mul_pos (Nat.mul_pos hP_pos hDg) hDg
  have hq_divInt : q = Rat.divInt qNum (qDen : ℤ) := by
    rw [Rat.divInt_eq_div]; simp only [q, qDen]; push_cast; ring
  have hgg_pos : 0 < Nat.gcd qNum.natAbs qDen := Nat.gcd_pos_of_pos_right _ hqDen_pos
  have hq_pos_q : 0 < q := div_pos (by exact_mod_cast hq_pos) (by positivity)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos_q
  have hq_reduced : q.num.natAbs = qNum.natAbs / Nat.gcd qNum.natAbs qDen ∧
      q.den = qDen / Nat.gcd qNum.natAbs qDen := by
    set g0 := Nat.gcd qNum.natAbs qDen
    set a0 := qNum.natAbs / g0
    set b0 := qDen / g0
    have hcop_ab : Nat.Coprime a0 b0 := Nat.coprime_div_gcd_div_gcd hgg_pos
    have hq_eq_ab : q = (a0 : ℚ) / (b0 : ℚ) := by
      have ha : a0 * g0 = qNum.natAbs := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hb : b0 * g0 = qDen := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have hqNum_eq : (qNum : ℚ) = (qNum.natAbs : ℚ) := by
        have h : qNum = (qNum.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hq_pos)).symm
        rw [← Int.cast_natCast, ← h]
      have hg0_ne : (g0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hgg_pos)
      have hb0_ne : (b0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_right _ hqDen_pos) hgg_pos))
      have hqDen_q : (qDen : ℚ) = (P : ℚ) * (Dg : ℚ) * (Dg : ℚ) := by simp [qDen]
      have ha_q : (qNum.natAbs : ℚ) = (a0 : ℚ) * (g0 : ℚ) := by exact_mod_cast ha.symm
      have hb_q : (qDen : ℚ) = (b0 : ℚ) * (g0 : ℚ) := by exact_mod_cast hb.symm
      change (qNum : ℚ) / ((P : ℚ) * (Dg : ℚ) * (Dg : ℚ)) = (a0 : ℚ) / (b0 : ℚ)
      rw [← hqDen_q, hqNum_eq, ha_q, hb_q]
      field_simp [hg0_ne, hb0_ne]
    have hcross_q : (q.num : ℚ) * (b0 : ℚ) = (a0 : ℚ) * (q.den : ℚ) := by
      have hnd : (q.num : ℚ) / (q.den : ℚ) = (a0 : ℚ) / (b0 : ℚ) := by rw [Rat.num_div_den, hq_eq_ab]
      have hb0_ne : (b0 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.div_pos (Nat.gcd_le_right _ hqDen_pos) hgg_pos))
      have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      exact (div_eq_div_iff hqden_ne hb0_ne).mp hnd
    have hcross : q.num.natAbs * b0 = a0 * q.den := by
      have hnum_eq : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
        have h : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hnum_pos)).symm
        rw [← Int.cast_natCast, ← h]
      rw [hnum_eq] at hcross_q
      exact_mod_cast hcross_q
    have hdvd_a1 : a0 ∣ q.num.natAbs := by
      have : a0 ∣ q.num.natAbs * b0 := ⟨q.den, by linarith⟩
      exact hcop_ab.dvd_of_dvd_mul_right this
    have hdvd_a2 : q.num.natAbs ∣ a0 := by
      have : q.num.natAbs ∣ a0 * q.den := ⟨b0, by linarith⟩
      exact q.reduced.dvd_of_dvd_mul_right this
    have ha_eq : q.num.natAbs = a0 := Nat.dvd_antisymm hdvd_a2 hdvd_a1
    have hdvd_b1 : b0 ∣ q.den := by
      have : b0 ∣ a0 * q.den := ⟨q.num.natAbs, by linarith⟩
      exact hcop_ab.symm.dvd_of_dvd_mul_left this
    have hdvd_b2 : q.den ∣ b0 := by
      have : q.den ∣ q.num.natAbs * b0 := ⟨a0, by linarith⟩
      exact q.reduced.symm.dvd_of_dvd_mul_left this
    exact ⟨ha_eq, Nat.dvd_antisymm hdvd_b2 hdvd_b1⟩
  have hq_num_natAbs : q.num.natAbs = qNum.natAbs / Nat.gcd qNum.natAbs qDen := hq_reduced.1
  have hq_den : q.den = qDen / Nat.gcd qNum.natAbs qDen := hq_reduced.2
  constructor
  · intro i
    unfold ellipsoidStepRounded ellipsoidStep invSqrtApprox roundDyadic ellipsoidStepRoundedZ
    dsimp only
    rw [hAg_eq i, hq_eq, ← hP_pow]
    change (((⌊((cNum i : ℚ) / (P : ℚ) -
      ((((32 * (d + 1) * q.den : ℕ) : ℚ) / ((Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * q.num.natAbs * q.den) + 1 : ℕ) : ℚ)) /
        ((d : ℚ) + 1)) * ((AgNum i : ℚ) / ((P : ℚ) * (Dg : ℚ)))) * (P : ℚ)⌋ : ℤ) : ℚ) / (P : ℚ)) =
      (((cNum i * (((Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / Nat.gcd qNum.natAbs qDen) *
        (qDen / Nat.gcd qNum.natAbs qDen)) + 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * (Dg : ℤ)) -
        ((32 * (d + 1) * (qDen / Nat.gcd qNum.natAbs qDen) : ℕ) : ℤ) * AgNum i) /
        (((Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / Nat.gcd qNum.natAbs qDen) *
          (qDen / Nat.gcd qNum.natAbs qDen)) + 1 : ℕ) : ℤ) * ((d + 1 : ℕ) : ℤ) * (Dg : ℤ)) : ℤ) : ℚ) / (P : ℚ)
    congr 1; congr 1
    rw [hq_num_natAbs, hq_den]
    set m_q : ℕ := Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / Nat.gcd qNum.natAbs qDen) * (qDen / Nat.gcd qNum.natAbs qDen)) + 1
    set cDen : ℤ := ((m_q : ℤ) * ((d + 1 : ℕ) : ℤ)) * (Dg : ℤ)
    have hcDen_pos : 0 < cDen := by positivity
    rw [int_ediv_eq_rat_floor _ _ hcDen_pos]
    congr 1
    have hP_ne : (P : ℚ) ≠ 0 := ne_of_gt hP_q
    have hm_ne : (m_q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
    have hDg_ne : (Dg : ℚ) ≠ 0 := ne_of_gt hDg_q
    set r_q : ℕ := qDen / qNum.natAbs.gcd qDen
    simp only [cDen]; push_cast
    have hden_ne : (m_q : ℚ) * ((d : ℚ) + 1) * (Dg : ℚ) ≠ 0 := mul_ne_zero (mul_ne_zero hm_ne hd1_ne) hDg_ne
    rw [eq_div_iff hden_ne]
    calc ((cNum i : ℚ) / (P : ℚ) - 32 * ((d : ℚ) + 1) * (r_q : ℚ) / (m_q : ℚ) / ((d : ℚ) + 1) *
          ((AgNum i : ℚ) / ((P : ℚ) * (Dg : ℚ)))) * (P : ℚ) * ((m_q : ℚ) * ((d : ℚ) + 1) * (Dg : ℚ))
        = ((cNum i : ℚ) / (P : ℚ) * (P : ℚ)) * ((m_q : ℚ) * ((d : ℚ) + 1) * (Dg : ℚ)) -
          32 * ((d : ℚ) + 1) * (r_q : ℚ) * (AgNum i : ℚ) *
            ((m_q : ℚ) / (m_q : ℚ)) * (((d : ℚ) + 1) / ((d : ℚ) + 1)) * ((P : ℚ) / (P : ℚ)) * ((Dg : ℚ) / (Dg : ℚ)) := by ring
      _ = (cNum i : ℚ) * ((m_q : ℚ) * ((d : ℚ) + 1) * (Dg : ℚ)) -
          32 * ((d : ℚ) + 1) * (r_q : ℚ) * (AgNum i : ℚ) := by
          rw [div_mul_cancel₀ _ hP_ne, div_self hm_ne, div_self hd1_ne, div_self hP_ne, div_self hDg_ne]; ring
  · intro i j
    unfold ellipsoidStepRounded ellipsoidStep ellipInflate ellipGamma roundDyadic ellipsoidStepRoundedZ
    dsimp only
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [hAg_eq (min i j), hAg_eq (max i j), hq_eq, ← hP_pow]
    set u := min i j
    set v := max i j
    set cInfNum : ℤ := 16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ) + 1
    set cInfDen : ℤ := 16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ)
    set cGamNum : ℤ := 8 * (d : ℤ) * (d : ℤ) + 1
    set cGamDen : ℤ := 8 * ((d : ℤ) * (d : ℤ) - 1)
    set aDen : ℤ := cInfDen * cGamDen * (((d + 1 : ℕ) : ℤ) * qNum)
    have haDen_pos : 0 < aDen := by
      have hcInf_pos : 0 < cInfDen := by simp only [cInfDen]; positivity
      have hcGam_pos : 0 < cGamDen := by
        simp only [cGamDen]
        have hd2 : (2 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
        nlinarith
      have hd1_pos : (0 : ℤ) < ((d + 1 : ℕ) : ℤ) := by positivity
      exact mul_pos (mul_pos hcInf_pos hcGam_pos) (mul_pos hd1_pos hq_pos)
    have hfloor_eq :
        ⌊((1 + 1 / (16 * (d : ℚ) * ((d : ℚ) + 1))) *
          ((8 * (d : ℚ) ^ 2 + 1) / (8 * ((d : ℚ) ^ 2 - 1)) *
            ((ANum u v : ℚ) / (P : ℚ) -
              2 / (((d : ℚ) + 1) * ((qNum : ℚ) / ((P : ℚ) * (Dg : ℚ) * (Dg : ℚ)))) *
                ((AgNum u : ℚ) / ((P : ℚ) * (Dg : ℚ)) * ((AgNum v : ℚ) / ((P : ℚ) * (Dg : ℚ))))))) * (P : ℚ)⌋ =
        (cInfNum * cGamNum * (ANum u v * ((d + 1 : ℕ) : ℤ) * qNum - 2 * AgNum u * AgNum v)) / aDen := by
      rw [int_ediv_eq_rat_floor _ _ haDen_pos]
      congr 1
      have hP_ne : (P : ℚ) ≠ 0 := ne_of_gt hP_q
      have hDg_ne : (Dg : ℚ) ≠ 0 := ne_of_gt hDg_q
      have hd_ne : (d : ℚ) ≠ 0 := by positivity
      have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
      have hdsq_ne : ((d : ℚ) ^ 2 - 1) ≠ 0 := by
        have hd2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
        nlinarith
      have hqNum_ne : (qNum : ℚ) ≠ 0 := ne_of_gt (by exact_mod_cast hq_pos)
      simp only [cInfNum, cInfDen, cGamNum, cGamDen, aDen]; push_cast
      field_simp [hP_ne, hDg_ne, hd_ne, hd1_ne, hdsq_ne, hqNum_ne]
    rw [hfloor_eq]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one]; push_cast; ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]; ring

/-! ### Section 2b: Unconditional SPD Preservation, Entry Growth Bounds & Pure-`ℤ` Mirrors -/

theorem spd_diag_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A) (i : Fin d) :
    0 < A i i := by
  let e : Fin d → ℚ := fun j => if j = i then 1 else 0
  have he : e ≠ 0 := by intro h; have := congr_fun h i; simp [e] at this
  have hpos := hA.2 e he
  have hval : dotProduct e (A.mulVec e) = A i i := by
    simp [dotProduct, Matrix.mulVec, e]
  linarith

theorem spd_mulVec_sq_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℚ} (hA : SymPosDef A)
    (g : Fin d → ℚ) (i : Fin d) :
    (A.mulVec g i) ^ 2 ≤ A i i * dotProduct g (A.mulVec g) := by
  set e : Fin d → ℚ := fun j => if j = i then 1 else 0
  set a := dotProduct g (A.mulVec g)
  set b := A.mulVec g i
  set c := A i i
  have hba : dotProduct e (A.mulVec g) = b := by simp [dotProduct, e, b]
  have hab : dotProduct g (A.mulVec e) = b := by
    rw [← hba]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro s _
    have hsym := congr_fun (congr_fun hA.1 s) r
    simp only [Matrix.transpose_apply] at hsym
    rw [hsym]; ring
  have hcc : dotProduct e (A.mulVec e) = c := by simp [dotProduct, Matrix.mulVec, e, c]
  have hquad : ∀ t : ℚ, 0 ≤ a * t ^ 2 + 2 * b * t + c := by
    intro t
    let v : Fin d → ℚ := fun j => t * g j + e j
    have hv : 0 ≤ dotProduct v (A.mulVec v) := by
      by_cases h0 : v = 0
      · rw [h0]; simp [dotProduct, Matrix.mulVec]
      · exact le_of_lt (hA.2 v h0)
    have hexp : dotProduct v (A.mulVec v) = a * t ^ 2 + 2 * b * t + c := by
      have hmv : A.mulVec v = fun r => t * A.mulVec g r + A.mulVec e r := by
        funext r; simp only [Matrix.mulVec, dotProduct, v]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
      rw [hmv]
      simp only [dotProduct, v]
      have hsplit : ∑ r : Fin d, (t * g r + e r) * (t * A.mulVec g r + A.mulVec e r) =
          t ^ 2 * ∑ r : Fin d, g r * A.mulVec g r +
          t * ∑ r : Fin d, g r * A.mulVec e r +
          t * ∑ r : Fin d, e r * A.mulVec g r +
          ∑ r : Fin d, e r * A.mulVec e r := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _; ring
      rw [hsplit]
      change t ^ 2 * a + t * dotProduct g (A.mulVec e) + t * dotProduct e (A.mulVec g) +
        dotProduct e (A.mulVec e) = _
      rw [hab, hba, hcc]; ring
    linarith
  have hc_pos : 0 < c := spd_diag_pos hA i
  by_cases ha0 : a = 0
  · have hlin : ∀ t : ℚ, 0 ≤ 2 * b * t + c := fun t => by have := hquad t; rw [ha0] at this; linarith
    have hb0 : b = 0 := by
      by_contra hbn
      have := hlin (-(c + 1) / (2 * b))
      have h2b : 2 * b ≠ 0 := by intro h; exact hbn (by linarith)
      field_simp [h2b] at this; linarith
    rw [hb0, ha0]; norm_num
  · have ha_pos : 0 < a := by
      by_cases hg0 : g = 0
      · exfalso; apply ha0; simp [a, hg0, dotProduct, Matrix.mulVec]
      · exact hA.2 g hg0
    have hq := hquad (-b / a)
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (c * a - b ^ 2) / a := by
      field_simp [ha_ne]; ring
    rw [hsimp, div_nonneg_iff] at hq
    rcases hq with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

theorem ellipsoidStepRounded_spd {d : ℕ} (hd : 2 ≤ d) (p : ℕ)
    (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (hA : SymPosDef A)
    (g : Fin d → ℚ) (hg : g ≠ 0) :
    SymPosDef (ellipsoidStepRounded p c A g).2 := by
  have hAinv_sym := hA.inv_transpose
  have hinv := hA.mul_inv_eq_one
  have hstep := ellipsoidStep_spec hd c A A⁻¹ hA hAinv_sym hinv g hg
  have hA'_spd : SymPosDef (ellipsoidStep c A g).2 := hstep.2.2.1
  have hinf_pos : (0 : ℚ) < ellipInflate d := by unfold ellipInflate; positivity
  set A'' : Matrix (Fin d) (Fin d) ℚ := ellipInflate d • (ellipsoidStep c A g).2
  have hA''_spd : SymPosDef A'' := by
    refine ⟨?_, ?_⟩
    · simp only [A'', Matrix.transpose_smul, hA'_spd.1]
    · intro v hv
      have hmv : A''.mulVec v = ellipInflate d • ((ellipsoidStep c A g).2.mulVec v) := by
        funext i; simp [A'', Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      rw [hmv, dotProduct_smul, smul_eq_mul]
      exact mul_pos hinf_pos (hA'_spd.2 v hv)
  set A_sym : Matrix (Fin d) (Fin d) ℚ :=
    Matrix.of fun i j => roundDyadic p (A'' (min i j) (max i j))
  set δ : ℚ := 1 / (2 : ℚ) ^ p
  set E : Matrix (Fin d) (Fin d) ℚ := A_sym - A''
  have hE_bound : ∀ i j, |E i j| ≤ δ := by
    intro i j
    simp only [E, Matrix.sub_apply, A_sym, Matrix.of_apply]
    have hsym_eq : A'' (min i j) (max i j) = A'' i j := by
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij, max_eq_right hij]
      · rw [min_eq_right hji, max_eq_left hji]
        have := congr_fun (congr_fun hA''_spd.1 i) j
        simpa [Matrix.transpose_apply] using this
    rw [hsym_eq]
    exact roundDyadic_err p (A'' i j)
  have hquad_E : ∀ v : Fin d → ℚ, |dotProduct v (E.mulVec v)| ≤ (d : ℚ) * δ * dotProduct v v := by
    intro v
    have h1 : |dotProduct v (E.mulVec v)| ≤ ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| := by
      calc |dotProduct v (E.mulVec v)|
          = |∑ i : Fin d, ∑ j : Fin d, v i * E i j * v j| := by
            congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ ∑ i : Fin d, |∑ j : Fin d, v i * E i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |v i * E i j * v j| :=
            Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_mul]
    have h2 : ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| ≤ δ * (∑ i : Fin d, |v i|) ^ 2 := by
      have hle : ∑ i : Fin d, ∑ j : Fin d, |v i| * |E i j| * |v j| ≤
          ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        have := mul_le_mul_of_nonneg_right (hE_bound i j) (mul_nonneg (abs_nonneg (v i)) (abs_nonneg (v j)))
        linarith
      have hfac : ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|) = δ * (∑ i : Fin d, |v i|) ^ 2 := by
        calc ∑ i : Fin d, ∑ j : Fin d, δ * (|v i| * |v j|)
            = δ * ∑ i : Fin d, ∑ j : Fin d, |v i| * |v j| := by
                rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          _ = δ * (∑ i : Fin d, |v i|) ^ 2 := by congr 1; rw [sq, Finset.sum_mul_sum]
      linarith
    have hcs : (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℚ) * dotProduct v v := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ => (1 : ℚ)) (fun i => |v i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      simpa [dotProduct, sq] using h
    have hδ : 0 ≤ δ := by positivity
    have h3 : δ * (∑ i : Fin d, |v i|) ^ 2 ≤ (d : ℚ) * δ * dotProduct v v := by
      have := mul_le_mul_of_nonneg_left hcs hδ; linarith
    linarith
  refine ⟨?_, ?_⟩
  · ext i j
    unfold ellipsoidStepRounded; dsimp only
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, min_comm, max_comm, eq_comm]
  · intro v hv
    unfold ellipsoidStepRounded; dsimp only
    have hdecomp : (A_sym + ((d : ℚ) * δ) • (1 : Matrix (Fin d) (Fin d) ℚ)).mulVec v =
        A''.mulVec v + E.mulVec v + ((d : ℚ) * δ) • v := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Pi.add_apply, Pi.smul_apply, E, Matrix.sub_apply]
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ x : Fin d, (A_sym i x + (d : ℚ) * δ * if i = x then 1 else 0) * v x =
          (∑ x : Fin d, (A'' i x + (A_sym i x - A'' i x)) * v x) + (d : ℚ) * δ * v i := by
        have hdiag : ∑ x : Fin d, ((d : ℚ) * δ * if i = x then 1 else 0) * v x = (d : ℚ) * δ * v i := by
          simp
        rw [← hdiag, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [h1]; congr 1
      apply Finset.sum_congr rfl; intro x _; ring
    change 0 < dotProduct v ((A_sym + ((d : ℚ) * δ) • (1 : Matrix (Fin d) (Fin d) ℚ)).mulVec v)
    rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hpos := hA''_spd.2 v hv
    have hE := (abs_le.mp (hquad_E v)).1
    linarith

theorem ellipsoidStepRounded_entry_bound {d : ℕ} (hd : 2 ≤ d) (p : ℕ)
    (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ) (hA : SymPosDef A)
    (g : Fin d → ℚ) (hg : g ≠ 0) (M : ℚ) (hM1 : 1 ≤ M) (hAM : ∀ i j, |A i j| ≤ M) :
    let res := ellipsoidStepRounded p c A g
    (∀ i j, |res.2 i j| ≤ 9 * M + (d : ℚ) + 1) ∧
    (∀ i, |res.1 i| ≤ |c i| + M + 2) := by
  dsimp only
  set Ag := A.mulVec g
  set q := dotProduct g Ag
  have hq_pos : 0 < q := hA.2 g hg
  have hd2 : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hδ_le1 : (1 : ℚ) / (2 : ℚ) ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hAg_sq : ∀ i : Fin d, (Ag i) ^ 2 ≤ M * q := fun i => by
    have h1 := spd_mulVec_sq_le hA g i
    have h2 : A i i ≤ M := le_trans (le_abs_self _) (hAM i i)
    have h3 : A i i * q ≤ M * q := mul_le_mul_of_nonneg_right h2 (le_of_lt hq_pos)
    linarith
  have hAg_prod : ∀ u v : Fin d, |Ag u * Ag v| ≤ M * q := fun u v => by
    have h1 : (|Ag u * Ag v|) ^ 2 = (Ag u) ^ 2 * (Ag v) ^ 2 := by
      rw [sq_abs, mul_pow]
    have h2 : (Ag u) ^ 2 * (Ag v) ^ 2 ≤ (M * q) ^ 2 := by
      have hMq_nn : 0 ≤ M * q := mul_nonneg (by linarith) (le_of_lt hq_pos)
      rw [sq (M * q)]
      exact mul_le_mul (hAg_sq u) (hAg_sq v) (sq_nonneg (Ag v)) hMq_nn
    nlinarith [abs_nonneg (Ag u * Ag v), mul_nonneg (by linarith : (0 : ℚ) ≤ M) (le_of_lt hq_pos)]
  constructor
  · intro i j
    unfold ellipsoidStepRounded ellipsoidStep; dsimp only
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul]
    set u := min i j
    set v := max i j
    have hgam : ellipGamma d ≤ 2 := by
      unfold ellipGamma
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hgam_pos : 0 ≤ ellipGamma d := by unfold ellipGamma; apply div_nonneg <;> nlinarith
    have hinf : ellipInflate d ≤ 2 := by
      unfold ellipInflate
      have : (1 : ℚ) / (16 * (d : ℚ) * ((d : ℚ) + 1)) ≤ 1 := by
        rw [div_le_one (by nlinarith)]; nlinarith
      linarith
    have hinf_pos : 0 ≤ ellipInflate d := by unfold ellipInflate; positivity
    have hterm2 : |2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)| ≤ M := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ 2 / (((d : ℚ) + 1) * q))]
      have hle := mul_le_mul_of_nonneg_left (hAg_prod u v) (by positivity : (0 : ℚ) ≤ 2 / (((d : ℚ) + 1) * q))
      have hsimp : 2 / (((d : ℚ) + 1) * q) * (M * q) = 2 / ((d : ℚ) + 1) * M := by
        field_simp [ne_of_gt hq_pos, (by nlinarith : (d : ℚ) + 1 ≠ 0)]
      rw [hsimp] at hle
      have h2d : 2 / ((d : ℚ) + 1) ≤ 1 := by rw [div_le_one (by nlinarith)]; linarith
      have : 2 / ((d : ℚ) + 1) * M ≤ 1 * M := mul_le_mul_of_nonneg_right h2d (by linarith)
      linarith
    have hA''_abs : |ellipInflate d * (ellipGamma d * (A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)))| ≤ 8 * M := by
      rw [abs_mul, abs_mul, abs_of_nonneg hinf_pos, abs_of_nonneg hgam_pos]
      have hsub : |A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)| ≤ 2 * M := by
        have := abs_sub (A u v) (2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v))
        linarith [hAM u v, hterm2]
      have h1 : ellipGamma d * |A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)| ≤ 2 * (2 * M) :=
        mul_le_mul hgam hsub (abs_nonneg _) (by norm_num)
      have h2 : ellipInflate d * (ellipGamma d * |A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)|) ≤ 2 * (4 * M) :=
        mul_le_mul hinf (by linarith) (mul_nonneg hgam_pos (abs_nonneg _)) (by norm_num)
      linarith
    have herr := abs_le.mp (roundDyadic_err p (ellipInflate d * (ellipGamma d * (A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)))))
    have hdiag : |(d : ℚ) * (1 / (2 : ℚ) ^ p) * if i = j then 1 else 0| ≤ (d : ℚ) := by
      split_ifs
      · rw [mul_one, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left hδ_le1 (by linarith : (0 : ℚ) ≤ (d : ℚ))
        linarith
      · simp only [mul_zero, abs_zero]; linarith
    have hrnd : |roundDyadic p (ellipInflate d * (ellipGamma d * (A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v))))| ≤ 8 * M + 1 := by
      rw [abs_le] at hA''_abs ⊢
      constructor <;> linarith [herr.1, herr.2, hδ_le1]
    have htri := abs_add_le (roundDyadic p (ellipInflate d * (ellipGamma d * (A u v - 2 / (((d : ℚ) + 1) * q) * (Ag u * Ag v)))))
      ((d : ℚ) * (1 / (2 : ℚ) ^ p) * if i = j then 1 else 0)
    linarith
  · intro i
    unfold ellipsoidStepRounded ellipsoidStep; dsimp only
    have hs := invSqrtApprox_spec q hq_pos d
    have hs_pos : 0 < invSqrtApprox q d := hs.1
    have hs_sq : (invSqrtApprox q d * Ag i) ^ 2 ≤ M := by
      calc (invSqrtApprox q d * Ag i) ^ 2
          = (invSqrtApprox q d) ^ 2 * (Ag i) ^ 2 := by ring
        _ ≤ (invSqrtApprox q d) ^ 2 * (M * q) := mul_le_mul_of_nonneg_left (hAg_sq i) (sq_nonneg _)
        _ = M * ((invSqrtApprox q d) ^ 2 * q) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hs.2.2 (by linarith)
        _ = M := mul_one M
    have hs_abs : |invSqrtApprox q d * Ag i| ≤ M := by
      have hsq : |invSqrtApprox q d * Ag i| ^ 2 ≤ M ^ 2 := by
        rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (invSqrtApprox q d * Ag i)]
    have hstep_abs : |invSqrtApprox q d / ((d : ℚ) + 1) * Ag i| ≤ M := by
      have heq : invSqrtApprox q d / ((d : ℚ) + 1) * Ag i = (invSqrtApprox q d * Ag i) / ((d : ℚ) + 1) := by ring
      rw [heq, abs_div, abs_of_pos (by nlinarith : (0 : ℚ) < (d : ℚ) + 1)]
      rw [div_le_iff₀ (by nlinarith)]
      nlinarith
    have hc'_abs : |c i - invSqrtApprox q d / ((d : ℚ) + 1) * Ag i| ≤ |c i| + M := by
      have := abs_sub (c i) (invSqrtApprox q d / ((d : ℚ) + 1) * Ag i)
      linarith
    have herr := abs_le.mp (roundDyadic_err p (c i - invSqrtApprox q d / ((d : ℚ) + 1) * Ag i))
    rw [abs_le] at hc'_abs ⊢
    constructor <;> linarith [herr.1, herr.2, hδ_le1]

/-- Pure-`ℤ` state of the rounded Ellipsoid loop: `(done, cNum, ANum, uBestNum, vBestNum)`
representing `c = cNum / P`, `A = ANum / P`, `uBest = uBestNum / P`, `vBest = vBestNum / (P * D)`. -/
structure EllipStateZ (d : ℕ) where
  done : Bool
  cNum : Fin d → ℤ
  ANum : Fin d → Fin d → ℤ
  uBestNum : Fin d → ℤ
  vBestNum : ℤ

/-- One pure-`ℤ` step of `ellipsoidMinimizeRounded`. -/
def ellipMinStepZ {N d D : ℕ} (zst : ZCompressedState N d D) (P Q_denom : ℕ)
    (s : EllipStateZ d) : EllipStateZ d :=
  if s.done then s
  else
    match boxSepOracleZ N P s.cNum with
    | some g =>
      let (c', A') := ellipsoidStepRoundedZ P 1 s.cNum s.ANum g
      { done := false, cNum := c', ANum := A', uBestNum := s.uBestNum, vBestNum := s.vBestNum }
    | none =>
      let (val, g) := evalPhiAndSubgradZ zst s.cNum P
      let (uB1, vB1) := if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)
      if ∀ i : Fin d, g i = 0 then
        { done := true, cNum := s.cNum, ANum := s.ANum, uBestNum := uB1, vBestNum := vB1 }
      else
        let (c', A') := ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g
        { done := false, cNum := c', ANum := A', uBestNum := uB1, vBestNum := vB1 }

/-- Initial pure-`ℤ` state for `ellipsoidMinimizeRounded` (with `p ≥ 1`, so `P = 2^p` is even). -/
def ellipInitZ {N d D : ℕ} (zst : ZCompressedState N d D) (P : ℕ) : EllipStateZ d :=
  let c0 : Fin d → ℤ := fun _ => ((N + 1 : ℕ) : ℤ) * ((P / 2 : ℕ) : ℤ)
  let R0 : ℤ := (d : ℤ) * (N : ℤ)
  let A0 : Fin d → Fin d → ℤ := fun i j => if i = j then R0 * R0 * (P : ℤ) else 0
  let v0 : ℤ := (evalPhiAndSubgradZ zst c0 P).1
  { done := false, cNum := c0, ANum := A0, uBestNum := c0, vBestNum := v0 }

/-- Pure-`ℤ` iterated loop of `ellipsoidMinimizeRounded`. -/
def ellipLoopZ {N d D : ℕ} (zst : ZCompressedState N d D) (P Q_denom : ℕ) :
    ℕ → EllipStateZ d → EllipStateZ d
  | 0, s => s
  | k + 1, s => ellipLoopZ zst P Q_denom k (ellipMinStepZ zst P Q_denom s)

/-- Pure-`ℤ` exact mirror of `ellipsoidMinimizeRounded`. Returns `uBestNum` with `uBest = uBestNum / 2^prec`. -/
def ellipsoidMinimizeRoundedZ {N d D : ℕ} (zst : ZCompressedState N d D) (Q_denom steps prec : ℕ) : Fin d → ℤ :=
  let P : ℕ := 2 ^ prec
  (ellipLoopZ zst P Q_denom steps (ellipInitZ zst P)).uBestNum

private theorem ellipLoopZ_done {N d D : ℕ} (zst : ZCompressedState N d D) (P Q_denom : ℕ) :
    ∀ (k : ℕ) (s : EllipStateZ d), s.done = true →
      ellipLoopZ zst P Q_denom k s = s
  | 0, _, _ => rfl
  | k + 1, s, hs => by
    simp only [ellipLoopZ, ellipMinStepZ, hs, ↓reduceIte]
    exact ellipLoopZ_done zst P Q_denom k s hs

theorem ellipLoopZ_eq {N d D Q_denom : ℕ} (hd : 2 ≤ d) (hQ : 0 < Q_denom) (prec : ℕ)
    (zst : ZCompressedState N d D) :
    let P : ℕ := 2 ^ prec
    let st := zst.toCompressedState Q_denom
    ∀ (k : ℕ) (s : EllipStateZ d),
      s.done = false →
      SymPosDef (Matrix.of fun i j => (s.ANum i j : ℚ) / (P : ℚ)) →
      let c : Fin d → ℚ := fun i => (s.cNum i : ℚ) / (P : ℚ)
      let A : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (s.ANum i j : ℚ) / (P : ℚ)
      let uB : Fin d → ℚ := fun i => (s.uBestNum i : ℚ) / (P : ℚ)
      let vB : ℚ := (s.vBestNum : ℚ) / ((Q_denom : ℚ) * (P : ℚ))
      ∀ i : Fin d,
        ellipsoidMinimizeRounded.loop st prec k c A uB vB i =
          (((ellipLoopZ zst P Q_denom k s).uBestNum i : ℚ) / (P : ℚ)) := by
  dsimp only
  set P : ℕ := 2 ^ prec
  set st := zst.toCompressedState Q_denom
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hQ_q : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQ
  intro k
  induction k with
  | zero =>
    intro s _ _ i; rfl
  | succ k ih =>
    intro s hdone hspd i
    simp only [ellipsoidMinimizeRounded.loop, ellipLoopZ, ellipMinStepZ, hdone, Bool.false_eq_true, ↓reduceIte]
    have hbox := boxSepOracleZ_eq N P hP_pos s.cNum
    rw [← hbox]
    cases hsep : boxSepOracleZ N P s.cNum with
    | some g =>
      simp only [Option.map_some]
      have hbox_some : boxSepOracle N (fun r => (s.cNum r : ℚ) / (P : ℚ)) = some (fun r => (g r : ℚ)) := by
        rw [← hbox, hsep]; rfl
      have hg_ne : (fun r => (g r : ℚ)) ≠ 0 := (boxSepOracle_spec N _).2 _ hbox_some |>.1
      have hAg_eq : ∀ r : Fin d,
          ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (g b : ℚ))) r =
            (((List.finRange d).foldl (fun acc b => acc + s.ANum r b * g b) 0 : ℤ) : ℚ) / (P : ℚ) := by
        intro r; rw [foldl_add_finRange_eq_sum]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        push_cast; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro b _; ring
      have hq_q : 0 < dotProduct (fun r => (g r : ℚ))
          ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (g b : ℚ))) :=
        hspd.2 _ hg_ne
      have hq_pos : 0 < (List.finRange d).foldl (fun acc r =>
          acc + g r * (List.finRange d).foldl (fun acc2 b => acc2 + s.ANum r b * g b) 0) 0 := by
        have hq_rel : dotProduct (fun r => (g r : ℚ))
            ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (g b : ℚ))) =
            (((List.finRange d).foldl (fun acc r =>
              acc + g r * (List.finRange d).foldl (fun acc2 b => acc2 + s.ANum r b * g b) 0) 0 : ℤ) : ℚ) / (P : ℚ) := by
          rw [foldl_add_finRange_eq_sum]; simp only [dotProduct]
          push_cast; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _
          rw [hAg_eq r]; ring
        rw [hq_rel, div_pos_iff_of_pos_right hP_q] at hq_q
        exact_mod_cast hq_q
      have hstep_eq := ellipsoidStepRoundedZ_eq hd prec 1 Nat.one_pos s.cNum s.ANum g hq_pos
      have hg_div1 : (fun r => (g r : ℚ) / ((1 : ℕ) : ℚ)) = (fun r => (g r : ℚ)) := by funext r; simp
      rw [hg_div1] at hstep_eq
      have hspd' : SymPosDef (Matrix.of fun r t => ((ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).2 r t : ℚ) / (P : ℚ)) := by
        have heqM : (Matrix.of fun r t => ((ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).2 r t : ℚ) / (P : ℚ)) =
            (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
              (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (g r : ℚ))).2 := by
          ext r t; exact (hstep_eq.2 r t).symm
        rw [heqM]; exact ellipsoidStepRounded_spd hd prec _ _ hspd _ hg_ne
      have hc' : (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
          (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (g r : ℚ))).1 =
          fun r => ((ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).1 r : ℚ) / (P : ℚ) := funext hstep_eq.1
      have hA' : (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
          (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (g r : ℚ))).2 =
          Matrix.of fun r t => ((ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).2 r t : ℚ) / (P : ℚ) := by
        ext r t; exact hstep_eq.2 r t
      rw [hc', hA']
      exact ih ⟨false, (ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).1,
        (ellipsoidStepRoundedZ P 1 s.cNum s.ANum g).2, s.uBestNum, s.vBestNum⟩ rfl hspd' i
    | none =>
      simp only [Option.map_none]
      have heval := evalPhiAndSubgradZ_eq (Q_denom := Q_denom) zst s.cNum hP_pos
      set valZ := (evalPhiAndSubgradZ zst s.cNum P).1
      set gZ := (evalPhiAndSubgradZ zst s.cNum P).2
      have hval_q : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).1 =
          (valZ : ℚ) / ((Q_denom : ℚ) * (P : ℚ)) := heval.1
      have hg_q : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).2 =
          fun r => (gZ r : ℚ) / (Q_denom : ℚ) := funext heval.2
      have hlt_iff : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).1 <
          (s.vBestNum : ℚ) / ((Q_denom : ℚ) * (P : ℚ)) ↔ valZ < s.vBestNum := by
        rw [hval_q, div_lt_div_iff_of_pos_right (mul_pos hQ_q hP_q)]
        exact_mod_cast Iff.rfl
      have hg0_iff : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).2 = 0 ↔
          ∀ r : Fin d, gZ r = 0 := by
        rw [hg_q, funext_iff]; constructor
        · intro h r
          have hr := h r; simp only [Pi.zero_apply, div_eq_zero_iff] at hr
          rcases hr with hr | hQ0
          · exact_mod_cast hr
          · exact absurd hQ0 (ne_of_gt hQ_q)
        · intro h r; simp [h r]
      set uB1Z := if valZ < s.vBestNum then s.cNum else s.uBestNum
      set vB1Z := if valZ < s.vBestNum then valZ else s.vBestNum
      by_cases hg0 : ∀ r : Fin d, gZ r = 0
      · have hg0q : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).2 = 0 := hg0_iff.mpr hg0
        rw [if_pos hg0q, if_pos hg0]
        rw [ellipLoopZ_done _ _ _ _ _ rfl]
        by_cases hlt : valZ < s.vBestNum
        · simp [hlt, hlt_iff.mpr hlt]
        · simp [hlt, mt hlt_iff.mp hlt]
      · have hg0q : (evalPhiAndSubgrad st (fun r => (s.cNum r : ℚ) / (P : ℚ))).2 ≠ 0 := mt hg0_iff.mp hg0
        have hg_ne : (fun r => (gZ r : ℚ) / (Q_denom : ℚ)) ≠ 0 := by rw [← hg_q]; exact hg0q
        have hAg_eq : ∀ r : Fin d,
            ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (gZ b : ℚ) / (Q_denom : ℚ))) r =
              (((List.finRange d).foldl (fun acc b => acc + s.ANum r b * gZ b) 0 : ℤ) : ℚ) / ((P : ℚ) * (Q_denom : ℚ)) := by
          intro r; rw [foldl_add_finRange_eq_sum]; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
          push_cast; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro b _; ring
        have hq_q : 0 < dotProduct (fun r => (gZ r : ℚ) / (Q_denom : ℚ))
            ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (gZ b : ℚ) / (Q_denom : ℚ))) :=
          hspd.2 _ hg_ne
        have hq_pos : 0 < (List.finRange d).foldl (fun acc r =>
            acc + gZ r * (List.finRange d).foldl (fun acc2 b => acc2 + s.ANum r b * gZ b) 0) 0 := by
          have hq_rel : dotProduct (fun r => (gZ r : ℚ) / (Q_denom : ℚ))
              ((Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)).mulVec (fun b => (gZ b : ℚ) / (Q_denom : ℚ))) =
              (((List.finRange d).foldl (fun acc r =>
                acc + gZ r * (List.finRange d).foldl (fun acc2 b => acc2 + s.ANum r b * gZ b) 0) 0 : ℤ) : ℚ) /
              ((P : ℚ) * (Q_denom : ℚ) * (Q_denom : ℚ)) := by
            rw [foldl_add_finRange_eq_sum]; simp only [dotProduct]
            push_cast; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro r _
            rw [hAg_eq r]; ring
          rw [hq_rel, div_pos_iff_of_pos_right (mul_pos (mul_pos hP_q hQ_q) hQ_q)] at hq_q
          exact_mod_cast hq_q
        have hstep_eq := ellipsoidStepRoundedZ_eq hd prec Q_denom hQ s.cNum s.ANum gZ hq_pos
        have hspd' : SymPosDef (Matrix.of fun r t => ((ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).2 r t : ℚ) / (P : ℚ)) := by
          have heqM : (Matrix.of fun r t => ((ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).2 r t : ℚ) / (P : ℚ)) =
              (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
                (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (gZ r : ℚ) / (Q_denom : ℚ))).2 := by
            ext r t; exact (hstep_eq.2 r t).symm
          rw [heqM]; exact ellipsoidStepRounded_spd hd prec _ _ hspd _ hg_ne
        have hc' : (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
            (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (gZ r : ℚ) / (Q_denom : ℚ))).1 =
            fun r => ((ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).1 r : ℚ) / (P : ℚ) := funext hstep_eq.1
        have hA' : (ellipsoidStepRounded prec (fun r => (s.cNum r : ℚ) / (P : ℚ))
            (Matrix.of fun a b => (s.ANum a b : ℚ) / (P : ℚ)) (fun r => (gZ r : ℚ) / (Q_denom : ℚ))).2 =
            Matrix.of fun r t => ((ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).2 r t : ℚ) / (P : ℚ) := by
          ext r t; exact hstep_eq.2 r t
        rw [if_neg hg0q, if_neg hg0]
        have hih := ih ⟨false, (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).1,
          (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum gZ).2, uB1Z, vB1Z⟩ rfl hspd' i
        rw [hg_q, hc', hA']
        by_cases hlt : valZ < s.vBestNum
        · simp only [hlt, hlt_iff.mpr hlt, ↓reduceIte, uB1Z, vB1Z] at hih ⊢
          rw [hval_q]; exact hih
        · simp only [hlt, mt hlt_iff.mp hlt, ↓reduceIte, uB1Z, vB1Z] at hih ⊢
          exact hih

theorem ellipsoidMinimizeRoundedZ_eq {N d D Q_denom : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) (hQ : 0 < Q_denom)
    (steps prec : ℕ) (hprec : 1 ≤ prec)
    (zst : ZCompressedState N d D) :
    ∀ i : Fin d,
      ellipsoidMinimizeRounded (zst.toCompressedState Q_denom) steps prec i =
        ((ellipsoidMinimizeRoundedZ zst Q_denom steps prec i : ℚ) / ((2 ^ prec : ℕ) : ℚ)) := by
  set P : ℕ := 2 ^ prec
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hP_even : 2 * (P / 2) = P := by
    have : 2 ∣ P := dvd_pow_self 2 (by omega)
    omega
  have hc0_eq : (fun _ : Fin d => ((N : ℚ) + 1) / 2) =
      (fun i : Fin d => ((ellipInitZ zst P).cNum i : ℚ) / (P : ℚ)) := by
    funext i
    simp only [ellipInitZ]
    have hP_q : ((P : ℕ) : ℚ) = 2 * ((P / 2 : ℕ) : ℚ) := by exact_mod_cast hP_even.symm
    have hP2_ne : ((P / 2 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < P / 2 := by omega
      exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt this)
    rw [hP_q]; push_cast; field_simp [hP2_ne]; norm_cast
  have hA0_eq : (((d : ℚ) * (N : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ)) =
      Matrix.of fun i j => ((ellipInitZ zst P).ANum i j : ℚ) / (P : ℚ) := by
    ext i j
    simp only [ellipInitZ, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP_pos)
    split_ifs <;> push_cast <;> field_simp [hP_ne] <;> ring
  have hA0_spd : SymPosDef (Matrix.of fun i j => ((ellipInitZ zst P).ANum i j : ℚ) / (P : ℚ)) := by
    rw [← hA0_eq]
    refine ⟨?_, ?_⟩
    · simp [Matrix.transpose_smul]
    · intro v hv
      have hdn : (0 : ℚ) < ((d : ℚ) * (N : ℚ)) ^ 2 := by positivity
      have hvv : 0 < dotProduct v v := by
        have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
        have hnn : ∀ j, 0 ≤ v j * v j := fun j => mul_self_nonneg (v j)
        have hpos : 0 < v i * v i := mul_self_pos.mpr hi
        exact Finset.sum_pos' (fun j _ => hnn j) ⟨i, Finset.mem_univ i, hpos⟩
      have hmv : (((d : ℚ) * (N : ℚ)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℚ)).mulVec v =
          ((d : ℚ) * (N : ℚ)) ^ 2 • v := by
        funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
      rw [hmv, dotProduct_smul, smul_eq_mul]
      exact mul_pos hdn hvv
  have hv0_eq : (evalPhiAndSubgrad (zst.toCompressedState Q_denom) (fun _ => ((N : ℚ) + 1) / 2)).1 =
      ((ellipInitZ zst P).vBestNum : ℚ) / ((Q_denom : ℚ) * (P : ℚ)) := by
    rw [hc0_eq]
    exact (evalPhiAndSubgradZ_eq (Q_denom := Q_denom) zst (ellipInitZ zst P).cNum hP_pos).1
  intro i
  unfold ellipsoidMinimizeRounded ellipsoidMinimizeRoundedZ
  rw [hv0_eq, hc0_eq, hA0_eq]
  exact ellipLoopZ_eq hd hQ prec zst steps (ellipInitZ zst P) rfl hA0_spd i

/-! ### Pure-`ℤ` Exact Mirrors of `bisect1D`, `roundCoordAt`, `coordBreakpoint`, `bestRoundedGrid`, `ellipsoidBalOracleRounded` -/

def bisect1DLoopZ {N D : ℕ} (zst : ZCompressedState N 1 D) (P : ℕ) :
    ℕ → (Bool × ℤ × ℤ × ℤ) → (Bool × ℤ × ℤ × ℤ)
  | 0, st =>
    if st.1 then st
    else (true, st.2.1, st.2.2.1, (st.2.1 + st.2.2.1) / 2)
  | k + 1, st =>
    if st.1 then st
    else
      let lo := st.2.1
      let hi := st.2.2.1
      let mid := (lo + hi) / 2
      let g0 := (evalPhiAndSubgradZ zst (fun _ => mid) P).2 0
      if g0 = 0 then bisect1DLoopZ zst P k (true, lo, hi, mid)
      else if 0 < g0 then bisect1DLoopZ zst P k (false, lo, mid, mid)
      else bisect1DLoopZ zst P k (false, mid, hi, mid)

def bisect1DZ {N D : ℕ} (zst : ZCompressedState N 1 D) (steps : ℕ) : Fin 1 → ℤ :=
  let P : ℕ := 2 ^ (steps + 1)
  fun _ => (bisect1DLoopZ zst P steps (false, (P : ℤ), (N : ℤ) * (P : ℤ), (P : ℤ))).2.2.2

private theorem bisect1DLoopZ_done {N D : ℕ} (zst : ZCompressedState N 1 D) (P : ℕ) :
    ∀ (k : ℕ) (lo hi res : ℤ),
      bisect1DLoopZ zst P k (true, lo, hi, res) = (true, lo, hi, res)
  | 0, _, _, _ => rfl
  | k + 1, lo, hi, res => by simp only [bisect1DLoopZ, ↓reduceIte]

theorem bisect1DLoopZ_eq {N D Q_denom : ℕ} (hQ : 0 < Q_denom) (P : ℕ) (hP : 0 < P)
    (zst : ZCompressedState N 1 D) :
    ∀ (k : ℕ) (lo hi res : ℤ),
      ((2 ^ (k + 1) : ℕ) : ℤ) ∣ lo → ((2 ^ (k + 1) : ℕ) : ℤ) ∣ hi →
      bisect1D.loop (zst.toCompressedState Q_denom) k ((lo : ℚ) / (P : ℚ)) ((hi : ℚ) / (P : ℚ)) =
        (((bisect1DLoopZ zst P k (false, lo, hi, res)).2.2.2 : ℚ) / (P : ℚ)) := by
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP)
  have hQ_q : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQ
  intro k; induction k with
  | zero =>
    intro lo hi res hlo hhi
    simp only [bisect1D.loop, bisect1DLoopZ, Bool.false_eq_true, ↓reduceIte]
    have h2 : (2 : ℤ) ∣ lo + hi := dvd_add (by simpa using hlo) (by simpa using hhi)
    have hdiv : (((lo + hi) / 2 : ℤ) : ℚ) = ((lo : ℚ) + (hi : ℚ)) / 2 := by
      have hmul : ((lo + hi) / 2) * 2 = lo + hi := Int.ediv_mul_cancel h2
      have hq : (((lo + hi) / 2 : ℤ) : ℚ) * 2 = (lo : ℚ) + (hi : ℚ) := by exact_mod_cast hmul
      linarith
    rw [hdiv]; ring
  | succ k ih =>
    intro lo hi res hlo hhi
    simp only [bisect1D.loop, bisect1DLoopZ, Bool.false_eq_true, ↓reduceIte]
    have h2k : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (lo + hi) / 2 := by
      have hpow : ((2 ^ (k + 1 + 1) : ℕ) : ℤ) = ((2 ^ (k + 1) : ℕ) : ℤ) * 2 := by push_cast; ring
      rw [hpow] at hlo hhi
      rcases hlo with ⟨a, ha⟩; rcases hhi with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      have hsum : lo + hi = ((2 ^ (k + 1) : ℕ) : ℤ) * (a + b) * 2 := by linarith
      rw [hsum, Int.mul_ediv_cancel _ (by norm_num)]
    have h2 : (2 : ℤ) ∣ lo + hi := by
      have hpow : (2 : ℤ) ∣ ((2 ^ (k + 1 + 1) : ℕ) : ℤ) := by
        have : 2 ∣ 2 ^ (k + 1 + 1) := dvd_pow_self 2 (by omega)
        exact_mod_cast this
      exact dvd_add (dvd_trans hpow hlo) (dvd_trans hpow hhi)
    have hmid_q : (((lo : ℚ) / (P : ℚ) + (hi : ℚ) / (P : ℚ)) / 2) =
        (((lo + hi) / 2 : ℤ) : ℚ) / (P : ℚ) := by
      have hmul : ((lo + hi) / 2) * 2 = lo + hi := Int.ediv_mul_cancel h2
      have hq : (((lo + hi) / 2 : ℤ) : ℚ) * 2 = (lo : ℚ) + (hi : ℚ) := by exact_mod_cast hmul
      field_simp [hP_ne]; linarith
    rw [hmid_q]
    have heval := (evalPhiAndSubgradZ_eq (Q_denom := Q_denom) zst (fun _ : Fin 1 => (lo + hi) / 2) hP).2 0
    have hg0_iff : (evalPhiAndSubgrad (zst.toCompressedState Q_denom) (fun _ => (((lo + hi) / 2 : ℤ) : ℚ) / (P : ℚ))).2 0 = 0 ↔
        (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 = 0 := by
      rw [heval, div_eq_zero_iff]; constructor
      · rintro (h | hQ0)
        · exact_mod_cast h
        · exact absurd hQ0 (ne_of_gt hQ_q)
      · intro h; left; exact_mod_cast h
    have hgpos_iff : 0 < (evalPhiAndSubgrad (zst.toCompressedState Q_denom) (fun _ => (((lo + hi) / 2 : ℤ) : ℚ) / (P : ℚ))).2 0 ↔
        0 < (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 := by
      rw [heval, div_pos_iff_of_pos_right hQ_q]; exact_mod_cast Iff.rfl
    have hlo' : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ lo := dvd_trans (by
      have : 2 ^ (k + 1) ∣ 2 ^ (k + 1 + 1) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this) hlo
    have hhi' : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ hi := dvd_trans (by
      have : 2 ^ (k + 1) ∣ 2 ^ (k + 1 + 1) := Nat.pow_dvd_pow 2 (by omega)
      exact_mod_cast this) hhi
    by_cases h0 : (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 = 0
    · simp only [h0, hg0_iff.mpr h0, ↓reduceIte]
      rw [bisect1DLoopZ_done]
    · simp only [h0, mt hg0_iff.mp h0, ↓reduceIte]
      by_cases hp : 0 < (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0
      · simp only [hp, hgpos_iff.mpr hp, ↓reduceIte]
        exact ih lo ((lo + hi) / 2) ((lo + hi) / 2) hlo' h2k
      · simp only [hp, mt hgpos_iff.mp hp, ↓reduceIte]
        exact ih ((lo + hi) / 2) hi ((lo + hi) / 2) h2k hhi'

theorem bisect1DZ_eq {N D Q_denom : ℕ} (hQ : 0 < Q_denom) (steps : ℕ)
    (zst : ZCompressedState N 1 D) :
    ∀ i : Fin 1,
      bisect1D (zst.toCompressedState Q_denom) steps i =
        ((bisect1DZ zst steps i : ℚ) / ((2 ^ (steps + 1) : ℕ) : ℚ)) := by
  intro i
  set P : ℕ := 2 ^ (steps + 1)
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP_pos)
  unfold bisect1D bisect1DZ
  have h1 : (1 : ℚ) = ((P : ℤ) : ℚ) / (P : ℚ) := by push_cast; field_simp [hP_ne]
  have hN : (N : ℚ) = (((N : ℤ) * (P : ℤ) : ℤ) : ℚ) / (P : ℚ) := by push_cast; field_simp [hP_ne]
  rw [h1, hN]
  exact bisect1DLoopZ_eq hQ P hP_pos zst steps (P : ℤ) ((N : ℤ) * (P : ℤ)) (P : ℤ)
    (dvd_refl _) (dvd_mul_left _ _)

/-- Pure-`ℤ` exact mirror of `roundCoordAt (uNum / P) (tNum / P)` for `0 ≤ uNum`, `0 < P`. -/
def roundCoordAtZ (P : ℕ) (uNum tNum : ℤ) : ℤ :=
  let m : ℤ := uNum / (P : ℤ)
  let f : ℤ := uNum - m * (P : ℤ)
  if m % 2 = 0 then
    if tNum < f then m + 1 else m
  else
    if tNum < (P : ℤ) - f then m else m + 1

theorem roundCoordAtZ_eq (P : ℕ) (hP : 0 < P) (uNum tNum : ℤ) (hu : 0 ≤ uNum) :
    ((roundCoordAt ((uNum : ℚ) / (P : ℚ)) ((tNum : ℚ) / (P : ℚ)) : ℕ) : ℤ) =
      roundCoordAtZ P uNum tNum := by
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hP_z : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP
  have hm_eq : ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) = uNum / (P : ℤ) := by
    have hnn : (0 : ℚ) ≤ (uNum : ℚ) / (P : ℚ) := div_nonneg (by exact_mod_cast hu) (le_of_lt hP_q)
    have h1 : (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) ≤ (uNum : ℚ) / (P : ℚ) := Nat.floor_le hnn
    have h2 : (uNum : ℚ) / (P : ℚ) < (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
    have hfl : ⌊(uNum : ℚ) / (P : ℚ)⌋ = ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [← hfl]; exact (int_ediv_eq_rat_floor uNum (P : ℤ) hP_z).symm
  have hm_even : Even ⌊(uNum : ℚ) / (P : ℚ)⌋₊ ↔ (uNum / (P : ℤ)) % 2 = 0 := by
    rw [Nat.even_iff]
    have h1 : (((⌊(uNum : ℚ) / (P : ℚ)⌋₊ % 2 : ℕ) : ℤ)) = ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) % 2 := by omega
    rw [hm_eq] at h1; omega
  have hf_eq : (uNum : ℚ) / (P : ℚ) - (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) =
      ((uNum - (uNum / (P : ℤ)) * (P : ℤ) : ℤ) : ℚ) / (P : ℚ) := by
    have hm_q : (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) = ((uNum / (P : ℤ) : ℤ) : ℚ) := by exact_mod_cast hm_eq
    rw [hm_q]; push_cast; field_simp [ne_of_gt hP_q]
  unfold roundCoordAt roundCoordAtZ; dsimp only
  rw [hf_eq]
  by_cases he : (uNum / (P : ℤ)) % 2 = 0
  · simp only [he, hm_even.mpr he, ↓reduceIte]
    have hlt : (tNum : ℚ) / (P : ℚ) < ((uNum - uNum / (P : ℤ) * (P : ℤ) : ℤ) : ℚ) / (P : ℚ) ↔
        tNum < uNum - uNum / (P : ℤ) * (P : ℤ) := by
      rw [div_lt_div_iff_of_pos_right hP_q]; exact_mod_cast Iff.rfl
    by_cases hc : tNum < uNum - uNum / (P : ℤ) * (P : ℤ)
    · simp only [hc, hlt.mpr hc, ↓reduceIte, Nat.cast_add, Nat.cast_one, hm_eq]
    · simp only [hc, mt hlt.mp hc, ↓reduceIte, hm_eq]
  · simp only [he, mt hm_even.mp he, ↓reduceIte]
    have h1f : 1 - ((uNum - uNum / (P : ℤ) * (P : ℤ) : ℤ) : ℚ) / (P : ℚ) =
        (((P : ℤ) - (uNum - uNum / (P : ℤ) * (P : ℤ)) : ℤ) : ℚ) / (P : ℚ) := by
      push_cast; field_simp [ne_of_gt hP_q]
    rw [h1f]
    have hlt : (tNum : ℚ) / (P : ℚ) < (((P : ℤ) - (uNum - uNum / (P : ℤ) * (P : ℤ)) : ℤ) : ℚ) / (P : ℚ) ↔
        tNum < (P : ℤ) - (uNum - uNum / (P : ℤ) * (P : ℤ)) := by
      rw [div_lt_div_iff_of_pos_right hP_q]; exact_mod_cast Iff.rfl
    by_cases hc : tNum < (P : ℤ) - (uNum - uNum / (P : ℤ) * (P : ℤ))
    · simp only [hc, hlt.mpr hc, ↓reduceIte, hm_eq]
    · simp only [hc, mt hlt.mp hc, ↓reduceIte, Nat.cast_add, Nat.cast_one, hm_eq]

/-- Pure-`ℤ` exact mirror of `coordBreakpoint (uNum / P)` scaled by `P`. -/
def coordBreakpointZ (P : ℕ) (uNum : ℤ) : ℤ :=
  let m : ℤ := uNum / (P : ℤ)
  let f : ℤ := uNum - m * (P : ℤ)
  if m % 2 = 0 then f else (P : ℤ) - f

theorem coordBreakpointZ_eq (P : ℕ) (hP : 0 < P) (uNum : ℤ) (hu : 0 ≤ uNum) :
    coordBreakpoint ((uNum : ℚ) / (P : ℚ)) = ((coordBreakpointZ P uNum : ℚ) / (P : ℚ)) := by
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hP_z : (0 : ℤ) < (P : ℤ) := Int.natCast_pos.mpr hP
  have hm_eq : ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) = uNum / (P : ℤ) := by
    have hnn : (0 : ℚ) ≤ (uNum : ℚ) / (P : ℚ) := div_nonneg (by exact_mod_cast hu) (le_of_lt hP_q)
    have h1 : (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) ≤ (uNum : ℚ) / (P : ℚ) := Nat.floor_le hnn
    have h2 : (uNum : ℚ) / (P : ℚ) < (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one _
    have hfl : ⌊(uNum : ℚ) / (P : ℚ)⌋ = ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [← hfl]; exact (int_ediv_eq_rat_floor uNum (P : ℤ) hP_z).symm
  have hm_even : Even ⌊(uNum : ℚ) / (P : ℚ)⌋₊ ↔ (uNum / (P : ℤ)) % 2 = 0 := by
    rw [Nat.even_iff]
    have h1 : (((⌊(uNum : ℚ) / (P : ℚ)⌋₊ % 2 : ℕ) : ℤ)) = ((⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℕ) : ℤ) % 2 := by omega
    rw [hm_eq] at h1; omega
  have hf_eq : (uNum : ℚ) / (P : ℚ) - (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) =
      ((uNum - (uNum / (P : ℤ)) * (P : ℤ) : ℤ) : ℚ) / (P : ℚ) := by
    have hm_q : (⌊(uNum : ℚ) / (P : ℚ)⌋₊ : ℚ) = ((uNum / (P : ℤ) : ℤ) : ℚ) := by exact_mod_cast hm_eq
    rw [hm_q]; push_cast; field_simp [ne_of_gt hP_q]
  unfold coordBreakpoint coordBreakpointZ; dsimp only
  rw [hf_eq]
  by_cases he : (uNum / (P : ℤ)) % 2 = 0
  · simp only [he, hm_even.mpr he, ↓reduceIte]
  · simp only [he, mt hm_even.mp he, ↓reduceIte]
    push_cast; field_simp [ne_of_gt hP_q]

/-- Pure-`ℤ` exact mirror of `bestRoundedGrid st (fun i => uNum i / P)`. -/
def bestRoundedGridZ {N d D : ℕ} (zst : ZCompressedState N d D) (P : ℕ) (uNum : Fin d → ℤ) : Fin d → ℤ :=
  let init : Fin d → ℤ := fun j => roundCoordAtZ P (uNum j) 0
  let cands : List (Fin d → ℤ) := init :: (List.finRange d).map (fun i =>
    let bp := coordBreakpointZ P (uNum i)
    let t := if bp < (P : ℤ) then bp else 0
    fun j => roundCoordAtZ P (uNum j) t)
  cands.foldl (fun best x =>
    if (evalPhiAndSubgradZ zst x 1).1 < (evalPhiAndSubgradZ zst best 1).1 then x else best) init

theorem bestRoundedGridZ_eq {N d D Q_denom : ℕ} (hQ : 0 < Q_denom) (P : ℕ) (hP : 0 < P)
    (zst : ZCompressedState N d D) (uNum : Fin d → ℤ) (hu : ∀ i, 0 ≤ uNum i) :
    ∀ i : Fin d,
      ((bestRoundedGrid (zst.toCompressedState Q_denom) (fun j => (uNum j : ℚ) / (P : ℚ)) i : ℕ) : ℤ) =
        bestRoundedGridZ zst P uNum i := by
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  have hQ_q : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQ
  set st := zst.toCompressedState Q_denom
  have hgrid_eq : ∀ (x : Fin d → ℕ),
      (evalPhiAndSubgrad st (gridToQ x)).1 =
        ((evalPhiAndSubgradZ zst (fun j => (x j : ℤ)) 1).1 : ℚ) / (Q_denom : ℚ) := by
    intro x
    have h := (evalPhiAndSubgradZ_eq (Q_denom := Q_denom) zst (fun j => (x j : ℤ)) Nat.one_pos).1
    have hg : (fun j : Fin d => (((x j : ℤ) : ℚ) / ((1 : ℕ) : ℚ))) = gridToQ x := by
      funext j; simp [gridToQ]
    rw [hg] at h; simpa using h
  have hfold : ∀ (L : List (Fin d → ℕ)) (init : Fin d → ℕ),
      (fun j => ((L.foldl (fun best x =>
        if (evalPhiAndSubgrad st (gridToQ x)).1 < (evalPhiAndSubgrad st (gridToQ best)).1 then x else best) init j : ℕ) : ℤ)) =
      (L.map (fun x => fun j => (x j : ℤ))).foldl (fun best x =>
        if (evalPhiAndSubgradZ zst x 1).1 < (evalPhiAndSubgradZ zst best 1).1 then x else best) (fun j => (init j : ℤ)) := by
    intro L; induction L with
    | nil => intro init; rfl
    | cons a as ih =>
      intro init
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      have hlt : (evalPhiAndSubgrad st (gridToQ a)).1 < (evalPhiAndSubgrad st (gridToQ init)).1 ↔
          (evalPhiAndSubgradZ zst (fun j => (a j : ℤ)) 1).1 <
            (evalPhiAndSubgradZ zst (fun j => (init j : ℤ)) 1).1 := by
        rw [hgrid_eq a, hgrid_eq init, div_lt_div_iff_of_pos_right hQ_q]
        exact_mod_cast Iff.rfl
      by_cases hc : (evalPhiAndSubgradZ zst (fun j => (a j : ℤ)) 1).1 <
          (evalPhiAndSubgradZ zst (fun j => (init j : ℤ)) 1).1
      · simp only [hc, hlt.mpr hc, ↓reduceIte]; exact ih a
      · simp only [hc, mt hlt.mp hc, ↓reduceIte]; exact ih init
  have hinit_eq : (fun j => ((roundGridAt (fun k => (uNum k : ℚ) / (P : ℚ)) 0 j : ℕ) : ℤ)) =
      (fun j => roundCoordAtZ P (uNum j) 0) := by
    funext j; unfold roundGridAt
    have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / (P : ℚ) := by simp
    rw [h0]; exact roundCoordAtZ_eq P hP (uNum j) 0 (hu j)
  have hcands_eq : (roundingCandidates (fun k => (uNum k : ℚ) / (P : ℚ))).map (fun x => fun j => (x j : ℤ)) =
      (fun j => roundCoordAtZ P (uNum j) 0) :: (List.finRange d).map (fun i =>
        let bp := coordBreakpointZ P (uNum i)
        let t := if bp < (P : ℤ) then bp else 0
        fun j => roundCoordAtZ P (uNum j) t) := by
    unfold roundingCandidates
    rw [List.map_cons, hinit_eq, List.map_map]
    congr 1; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    rw [coordBreakpointZ_eq P hP (uNum i) (hu i)]
    have hlt : ((coordBreakpointZ P (uNum i) : ℚ) / (P : ℚ)) < 1 ↔ coordBreakpointZ P (uNum i) < (P : ℤ) := by
      rw [div_lt_one hP_q]; exact_mod_cast Iff.rfl
    funext j; unfold roundGridAt
    by_cases hc : coordBreakpointZ P (uNum i) < (P : ℤ)
    · simp only [hc, hlt.mpr hc, ↓reduceIte]
      exact roundCoordAtZ_eq P hP (uNum j) (coordBreakpointZ P (uNum i)) (hu j)
    · simp only [hc, mt hlt.mp hc, ↓reduceIte]
      have h0 : (0 : ℚ) = ((0 : ℤ) : ℚ) / (P : ℚ) := by simp
      rw [h0]; exact roundCoordAtZ_eq P hP (uNum j) 0 (hu j)
  intro i
  unfold bestRoundedGrid bestRoundedGridZ; dsimp only
  have := congr_fun (hfold (roundingCandidates (fun k => (uNum k : ℚ) / (P : ℚ)))
    (roundGridAt (fun k => (uNum k : ℚ) / (P : ℚ)) 0)) i
  rw [hcands_eq, hinit_eq] at this
  exact this

/-- Pure-`ℤ` exact mirror of `ellipsoidBalOracleRounded`. -/
def ellipsoidBalOracleRoundedZ {N d D : ℕ} (zst : ZCompressedState N d D) (W_nat Q_denom : ℕ) : Fin d → ℤ :=
  match d, zst with
  | 0, _ => Fin.elim0
  | 1, zst1 =>
    let steps := ellipsoidSteps N 1 W_nat Q_denom
    let P : ℕ := 2 ^ (steps + 1)
    let uNum := bisect1DZ zst1 steps
    bestRoundedGridZ zst1 P uNum
  | d' + 2, zst2 =>
    let steps := ellipsoidStepsRounded N (d' + 2) W_nat Q_denom
    let prec := ellipsoidPrec N (d' + 2) W_nat Q_denom
    let P : ℕ := 2 ^ prec
    let uNum := ellipsoidMinimizeRoundedZ zst2 Q_denom steps prec
    bestRoundedGridZ zst2 P uNum

private theorem bisect1D_mem_box {N D : ℕ} (hN : 1 ≤ N) (st : CompressedState N 1 D) (steps : ℕ) :
    ∀ i : Fin 1, 1 ≤ bisect1D st steps i ∧ bisect1D st steps i ≤ (N : ℚ) := by
  have hloop : ∀ (k : ℕ) (lo hi : ℚ), 1 ≤ lo → lo ≤ hi → hi ≤ (N : ℚ) →
      1 ≤ bisect1D.loop st k lo hi ∧ bisect1D.loop st k lo hi ≤ (N : ℚ) := by
    intro k; induction k with
    | zero => intro lo hi h1 h2 h3; unfold bisect1D.loop; constructor <;> linarith
    | succ k ih =>
      intro lo hi h1 h2 h3; unfold bisect1D.loop; dsimp only
      split_ifs
      · constructor <;> linarith
      · exact ih lo ((lo + hi) / 2) h1 (by linarith) (by linarith)
      · exact ih ((lo + hi) / 2) hi (by linarith) (by linarith) h3
  intro i; unfold bisect1D; exact hloop steps 1 (N : ℚ) (le_refl 1) (by exact_mod_cast hN) (le_refl _)

theorem ellipsoidBalOracleRoundedZ_eq {N d D Q_denom : ℕ} (hN : 1 ≤ N) (hQ : 0 < Q_denom)
    (zst : ZCompressedState N d D) (W_nat : ℕ) :
    ∀ i : Fin d,
      ((ellipsoidBalOracleRounded (zst.toCompressedState Q_denom) W_nat Q_denom i : ℕ) : ℤ) =
        ellipsoidBalOracleRoundedZ zst W_nat Q_denom i := by
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d' =>
    cases d' with
    | zero =>
      intro i
      unfold ellipsoidBalOracleRounded ellipsoidBalOracleRoundedZ; dsimp only
      set steps := ellipsoidSteps N 1 W_nat Q_denom
      set P : ℕ := 2 ^ (steps + 1)
      have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
      have hu_eq : bisect1D (zst.toCompressedState Q_denom) steps = fun j => (bisect1DZ zst steps j : ℚ) / (P : ℚ) :=
        funext (bisect1DZ_eq hQ steps zst)
      have hu_nn : ∀ j : Fin 1, 0 ≤ bisect1DZ zst steps j := fun j => by
        have h1 := (bisect1D_mem_box hN (zst.toCompressedState Q_denom) steps j).1
        rw [hu_eq] at h1
        have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
        have : (0 : ℚ) ≤ (bisect1DZ zst steps j : ℚ) := by
          have := (le_div_iff₀ hP_q).mp h1; linarith
        exact_mod_cast this
      rw [hu_eq]
      exact bestRoundedGridZ_eq hQ P hP_pos zst (bisect1DZ zst steps) hu_nn i
    | succ d'' =>
      intro i
      unfold ellipsoidBalOracleRounded ellipsoidBalOracleRoundedZ; dsimp only
      set steps := ellipsoidStepsRounded N (d'' + 2) W_nat Q_denom
      set prec := ellipsoidPrec N (d'' + 2) W_nat Q_denom
      set P : ℕ := 2 ^ prec
      have hprec : 1 ≤ prec := by unfold prec ellipsoidPrec; omega
      have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
      have hu_eq : ellipsoidMinimizeRounded (zst.toCompressedState Q_denom) steps prec =
          fun j => (ellipsoidMinimizeRoundedZ zst Q_denom steps prec j : ℚ) / (P : ℚ) :=
        funext (ellipsoidMinimizeRoundedZ_eq (by omega) hN hQ steps prec hprec zst)
      have hloop_box : ∀ (k : ℕ) (c : Fin (d'' + 2) → ℚ) (A : Matrix (Fin (d'' + 2)) (Fin (d'' + 2)) ℚ)
          (uB : Fin (d'' + 2) → ℚ) (vB : ℚ), (∀ j, 1 ≤ uB j) →
          ∀ j, 1 ≤ ellipsoidMinimizeRounded.loop (zst.toCompressedState Q_denom) prec k c A uB vB j := by
        intro k; induction k with
        | zero => intro c A uB vB huB j; exact huB j
        | succ k ih =>
          intro c A uB vB huB j
          unfold ellipsoidMinimizeRounded.loop; dsimp only
          cases hsep : boxSepOracle N c with
          | some g => exact ih _ _ uB vB huB j
          | none =>
            have hc1 : ∀ r, 1 ≤ c r := fun r => ((boxSepOracle_spec N c).1 hsep r).1
            by_cases hlt : (evalPhiAndSubgrad (zst.toCompressedState Q_denom) c).1 < vB
            · simp only [hlt, ↓reduceIte]
              split_ifs
              · exact hc1 j
              · exact ih _ _ c _ hc1 j
            · simp only [hlt, ↓reduceIte]
              split_ifs
              · exact huB j
              · exact ih _ _ uB vB huB j
      have hu_nn : ∀ j : Fin (d'' + 2), 0 ≤ ellipsoidMinimizeRoundedZ zst Q_denom steps prec j := fun j => by
        have h1 : 1 ≤ ellipsoidMinimizeRounded (zst.toCompressedState Q_denom) steps prec j := by
          unfold ellipsoidMinimizeRounded
          exact hloop_box steps _ _ _ _ (fun _ => by
            have hNq : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
            linarith) j
        rw [hu_eq] at h1
        have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
        have : (0 : ℚ) ≤ (ellipsoidMinimizeRoundedZ zst Q_denom steps prec j : ℚ) := by
          have := (le_div_iff₀ hP_q).mp h1; linarith
        exact_mod_cast this
      rw [hu_eq]
      exact bestRoundedGridZ_eq hQ P hP_pos zst
        (ellipsoidMinimizeRoundedZ zst Q_denom steps prec) hu_nn i

/-! ## Section 3a: `BitPoly` Primitives for Integer Floor Division, Vectors, Matrices & `boxSepOracleZ` -/

private theorem bitIf_nil (t e : List Bool) : bitIf [] t e = e := rfl

/-- Exact integer floor division `a / (d : ℤ)` (`Int.ediv`) for `d > 0`, using `divBits`, `mulBits`, and `leBits`. -/
def intFloorDivPosBits (x d_bin : List Bool) : List Bool :=
  let w := x ++ d_bin
  let w2 := w ++ w
  let q := divBits w x.tail d_bin
  let prod := mulBits w q d_bin
  let rZero := leBits w2 x.tail prod
  let sx := match x with | true :: _ => [true] | _ => []
  let qPlus1 := addBits (q ++ [true]) q [true]
  let negMag := bitIf rZero q qPlus1
  bitIf sx (normIntBits (true :: negMag)) (normIntBits (false :: q))

theorem BitPoly.intFloorDivPosBits {m : ℕ} {x d_bin : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hd : BitPoly d_bin) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.intFloorDivPosBits (x v) (d_bin v)) := by
  have hw := BitPoly.append hx hd
  have hw2 := BitPoly.append hw hw
  have hq := BitPoly.divBits hw (BitPoly.tail hx) hd
  have hprod := BitPoly.mulBits hw hq hd
  have hr0 := BitPoly.leBits hw2 (BitPoly.tail hx) hprod
  have hsx : BitPoly (fun v => match x v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hx (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])).of_eq fun v => by
      cases x v with | nil => rfl | cons b bs => cases b <;> rfl
  have hq1 := BitPoly.addBits (BitPoly.append hq (BitPoly.const [true])) hq (BitPoly.const [true])
  have hneg := BitPoly.bitIf hr0 hq hq1
  exact BitPoly.bitIf hsx (BitPoly.normIntBits (BitPoly.cons true hneg))
    (BitPoly.normIntBits (BitPoly.cons false hq))

theorem intFloorDivPosBits_eq (a : ℤ) (d : ℕ) (hd : 0 < d) :
    intFloorDivPosBits (encZ a) (natToBin d) = encZ (a / (d : ℤ)) := by
  unfold intFloorDivPosBits
  dsimp only
  set w := encZ a ++ natToBin d
  have htail_len : (encZ a).tail.length ≤ w.length := by simp [w]; omega
  have hd_len : (natToBin d).length ≤ w.length := by simp [w]
  have hd_pos : 0 < binVal (natToBin d) := by rw [binVal_natToBin]; exact hd
  have hq_val : binVal (divBits w (encZ a).tail (natToBin d)) = binVal (encZ a).tail / d := by
    rw [divBits_val htail_len hd_len hd_pos, binVal_natToBin]
  have hq_len : (divBits w (encZ a).tail (natToBin d)).length = w.length := divBits_length _ _ _
  have hprod_val : binVal (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)) =
      (binVal (encZ a).tail / d) * d := by
    rw [mulBits_val (by omega) hd_len, hq_val, binVal_natToBin]
  have hprod_len : (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)).length ≤ (w ++ w).length := by
    have hml := mulBits_length w (divBits w (encZ a).tail (natToBin d)) (natToBin d)
    simp only [List.length_append] at hml ⊢; omega
  have htail_len2 : (encZ a).tail.length ≤ (w ++ w).length := by simp [w]; omega
  have hr0_eq : leBits (w ++ w) (encZ a).tail (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)) =
      if binVal (encZ a).tail % d = 0 then [true] else [] := by
    rw [leBits_eq, List.take_of_length_le htail_len2, List.take_of_length_le hprod_len, hprod_val]
    have hmod_iff : binVal (encZ a).tail ≤ binVal (encZ a).tail / d * d ↔ binVal (encZ a).tail % d = 0 := by
      have := Nat.div_add_mod (binVal (encZ a).tail) d
      have := Nat.mul_comm d (binVal (encZ a).tail / d)
      omega
    by_cases hm : binVal (encZ a).tail % d = 0
    · simp [hm, hmod_iff.mpr hm]
    · simp [hm, mt hmod_iff.mp hm]
  have htail_val : binVal (encZ a).tail = a.natAbs := by
    cases a with
    | ofNat n =>
      change binVal (natToBin n) = n
      exact binVal_natToBin n
    | negSucc n =>
      change binVal (natToBin (n + 1)) = n + 1
      exact binVal_natToBin (n + 1)
  cases a with
  | ofNat n =>
    have hhead : (match encZ (Int.ofNat n) with | true :: _ => [true] | _ => []) = [] := rfl
    rw [hhead]
    simp only [bitIf, normIntBits_eq_encodeInt]
    change BitPolyFearnleyPrim.encodeInt (BitPolyFearnleyPrim.decodeInt (false :: divBits w (encZ (Int.ofNat n)).tail (natToBin d))) =
      BitPolyFearnleyPrim.encodeInt ((n : ℤ) / (d : ℤ))
    congr 1
    simp only [BitPolyFearnleyPrim.decodeInt, hq_val, htail_val]
    change ((n / d : ℕ) : ℤ) = (n : ℤ) / (d : ℤ)
    omega
  | negSucc n =>
    have hhead : (match encZ (Int.negSucc n) with | true :: _ => [true] | _ => []) = [true] := by
      simp [encZ, BitPolyFearnleyPrim.encodeInt]
    rw [hhead, bitIf_true, hr0_eq, normIntBits_eq_encodeInt]
    have hq1_val : binVal (addBits (divBits w (encZ (Int.negSucc n)).tail (natToBin d) ++ [true])
        (divBits w (encZ (Int.negSucc n)).tail (natToBin d)) [true]) = (n + 1) / d + 1 := by
      rw [addBits_val_of_le (by simp) (by simp), hq_val, htail_val]
      simp [binVal]
    change BitPolyFearnleyPrim.encodeInt (BitPolyFearnleyPrim.decodeInt (true :: bitIf (if binVal (encZ (Int.negSucc n)).tail % d = 0 then [true] else [])
        (divBits w (encZ (Int.negSucc n)).tail (natToBin d))
        (addBits (divBits w (encZ (Int.negSucc n)).tail (natToBin d) ++ [true])
          (divBits w (encZ (Int.negSucc n)).tail (natToBin d)) [true]))) =
      BitPolyFearnleyPrim.encodeInt (Int.negSucc n / (d : ℤ))
    congr 1
    rw [htail_val, Int.natAbs_negSucc]
    have hd_z : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
    have hdm_z : (d : ℤ) * (((n + 1) / d : ℕ) : ℤ) + (((n + 1) % d : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_add_mod (n + 1) d
    have hns : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
    have hdiv := Int.mul_ediv_add_emod (-((n + 1 : ℕ) : ℤ)) (d : ℤ)
    have hge := Int.emod_nonneg (-((n + 1 : ℕ) : ℤ)) (ne_of_gt hd_z)
    have hlt := Int.emod_lt_of_pos (-((n + 1 : ℕ) : ℤ)) hd_z
    by_cases hm : (n + 1) % d = 0
    · rw [if_pos hm, bitIf_true]
      simp only [BitPolyFearnleyPrim.decodeInt, hq_val, htail_val, Int.natAbs_negSucc]
      rw [hns]
      have hmod0 : (((n + 1) % d : ℕ) : ℤ) = 0 := by exact_mod_cast hm
      nlinarith
    · rw [if_neg hm, bitIf_nil]
      simp only [BitPolyFearnleyPrim.decodeInt, hq1_val]
      rw [hns]
      have hrm_pos : (0 : ℤ) < (((n + 1) % d : ℕ) : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hrm_lt : (((n + 1) % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast Nat.mod_lt (n + 1) hd
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith

theorem encZ_length_add_max_le (a b : ℤ) :
    (encZ (a + b)).length ≤ max (encZ a).length (encZ b).length + 1 := by
  have ha := nat_lt_two_pow_natToBin_length a.natAbs
  have hb := nat_lt_two_pow_natToBin_length b.natAbs
  set k := max (natToBin a.natAbs).length (natToBin b.natAbs).length
  have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  have h2 : a.natAbs < 2 ^ k := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h3 : b.natAbs < 2 ^ k := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hsum : (a + b).natAbs < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hsum
  unfold encZ BitPolyFearnleyPrim.encodeInt at hlen ⊢
  simp only [List.length_cons] at hlen ⊢
  omega

theorem encodeVecInt_nth {d : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    framedNth (encodeVecInt u) (unaryConst i.val) = encZ (u i) := by
  unfold encodeVecInt
  rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length, i.isLt])]
  simp [unaryConst_length]

theorem unaryMulBits_length (a b : List Bool) :
    (unaryMulBits a b).length = a.length * b.length := by
  unfold unaryMulBits
  induction a with
  | nil => simp [fixedLoop]
  | cons _ as ih => simp [fixedLoop, List.length_append, ih, Nat.succ_mul]; omega

/-- Canonical framed encoding of a `d × d` integer matrix as a framed list of row vectors. -/
def encodeMatInt {d : ℕ} (A : Fin d → Fin d → ℤ) : List Bool :=
  encodeFramedList ((List.finRange d).map fun i => encodeVecInt (A i))

theorem encodeMatInt_nth {d : ℕ} (A : Fin d → Fin d → ℤ) (i : Fin d) :
    framedNth (encodeMatInt A) (unaryConst i.val) = encodeVecInt (A i) := by
  unfold encodeMatInt
  rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length, i.isLt])]
  simp [unaryConst_length]

/-- Dot product of two encoded `ℤ^d` vectors. -/
def vecIntDotBits (encD_u encU encV : List Bool) : List Bool :=
  let rangeD := unaryRangeBits encD_u
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 d1 ++ encU ++ encV)
  let step : List Bool → List Bool → List Bool := fun acc i_u =>
    intAddBits acc (intMulBits (framedNth encU i_u) (framedNth encV i_u))
  framedFoldBits bd step (encZ 0) rangeD

theorem BitPoly.vecIntDotBits {m : ℕ} {encD encU encV : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hU : BitPoly encU) (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.vecIntDotBits (encD v) (encU v) (encV v)) := by
  have hrange := BitPoly.unaryRangeBits hD
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append (BitPoly.unaryMulBits hD1 hD1) hU) hV)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hV2 : BitPoly (fun w : Fin (m + 2) → List Bool => encV (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hV (fun i => BitPoly.proj i.succ.succ)
  have hstep := BitPoly.intAddBits (BitPoly.proj (0 : Fin (m + 2)))
    (BitPoly.intMulBits (BitPoly.framedNth hU2 (BitPoly.proj (1 : Fin (m + 2))))
      (BitPoly.framedNth hV2 (BitPoly.proj (1 : Fin (m + 2)))))
  exact (BitPoly.framedFoldBits hbd (BitPoly.const (encZ 0)) hrange hstep).of_eq fun _ => rfl

private theorem encZ_length_le_encodeVecInt {d : ℕ} (u : Fin d → ℤ) (i : Fin d) :
    (encZ (u i)).length ≤ (encodeVecInt u).length := by
  have hmem : encZ (u i) ∈ (List.finRange d).map (fun j => encZ (u j)) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have haux : ∀ (L : List (List Bool)) (x : List Bool), x ∈ L → x.length ≤ (encodeFramedList L).length := by
    intro L; induction L with
    | nil => intro x hx; cases hx
    | cons a as ih =>
      intro x hx; simp only [encodeFramedList_cons, List.length_append]
      rcases List.mem_cons.mp hx with rfl | hmem'
      · have hfr : x.length ≤ (frame x).length := by
          unfold frame; simp only [List.length_append]; omega
        omega
      · have := ih x hmem'; omega
  exact haux _ _ hmem

theorem vecIntDotBits_eq {d : ℕ} (u v : Fin d → ℤ) :
    vecIntDotBits (unaryConst d) (encodeVecInt u) (encodeVecInt v) =
      encZ ((List.finRange d).foldl (fun acc i => acc + u i * v i) 0) := by
  unfold vecIntDotBits; dsimp only
  rw [unaryRangeBits_eq d]
  set bd := pad1024 (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
    encodeVecInt u ++ encodeVecInt v)
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + 1) + (encodeVecInt u).length + (encodeVecInt v).length + 1) := by
    have h1 := pad1024_length (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
      encodeVecInt u ++ encodeVecInt v)
    have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
      unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [h1, hd1, unaryMulBits_eq, List.length_append, List.length_append, unaryConst_length]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hfold_eq : ∀ (L : List (Fin d)) (acc : ℤ),
      L.foldl (fun a i => intAddBits a (intMulBits (framedNth (encodeVecInt u) (unaryConst i.val))
        (framedNth (encodeVecInt v) (unaryConst i.val)))) (encZ acc) =
      encZ (L.foldl (fun a i => a + u i * v i) acc) := by
    intro L; induction L with
    | nil => intro acc; rfl
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons, encodeVecInt_nth, encodeVecInt_nth, intMulBits_eq, intAddBits_eq]
      exact ih (acc + u a * v a)
  have hacc_len : ∀ (L : List (Fin d)),
      (encZ (L.foldl (fun a i => a + u i * v i) 0)).length ≤
        (encodeVecInt u).length + (encodeVecInt v).length + 4 + 2 * L.length := by
    intro L
    have haux2 : ∀ (M : List (Fin d)) (acc : ℤ),
        (encZ (M.foldl (fun a i => a + u i * v i) acc)).length ≤
          max (encZ acc).length ((encodeVecInt u).length + (encodeVecInt v).length + 4) + 2 * M.length := by
      intro M; induction M with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc
        rw [List.foldl_cons]
        have h1 := ih (acc + u a * v a)
        have h2 := encZ_length_add_max_le acc (u a * v a)
        have h3 := encZ_length_mul_le (u a) (v a)
        have hu := encZ_length_le_encodeVecInt u a
        have hv := encZ_length_le_encodeVecInt v a
        simp only [List.length_cons] at h1 ⊢
        omega
    have h := haux2 L 0
    have h0 : (encZ 0).length ≤ 2 := by change (BitPolyFearnleyPrim.encodeInt 0).length ≤ 2; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
    omega
  rw [framedFoldBits_eq]
  · rw [List.foldl_map]; exact hfold_eq (List.finRange d) 0
  · intro k hk
    rw [← List.map_drop, ← List.map_take, List.foldl_map, hfold_eq ((List.finRange d).take k) 0]
    have hp := pack2_length_le (encodeFramedList (((List.finRange d).drop k).map fun i => unaryConst i.val))
      (encZ (((List.finRange d).take k).foldl (fun a i => a + u i * v i) 0))
    have hd1 := hdrop_len ((List.finRange d).drop k)
    have hd_len : ((List.finRange d).drop k).length ≤ d := by simp
    have hd2 : ((List.finRange d).drop k).length * (3 * d + 4) ≤ d * (3 * d + 4) := Nat.mul_le_mul_right _ hd_len
    have ht_len : ((List.finRange d).take k).length ≤ d := by simp
    have ha := hacc_len ((List.finRange d).take k)
    rw [hbd_len]; nlinarith

/-- Matrix-vector product of encoded `A : ℤ^(d×d)` and `v : ℤ^d`. -/
def matMulVecIntBits (encD_u encA encV : List Bool) : List Bool :=
  let rangeD := unaryRangeBits encD_u
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 d1 ++ encA ++ unaryMulBits d1 encV)
  framedMapBits bd (fun i_u => vecIntDotBits encD_u (framedNth encA i_u) encV) rangeD

theorem BitPoly.matMulVecIntBits {m : ℕ} {encD encA encV : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hA : BitPoly encA) (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.matMulVecIntBits (encD v) (encA v) (encV v)) := by
  have hrange := BitPoly.unaryRangeBits hD
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append (BitPoly.unaryMulBits hD1 hD1) hA)
    (BitPoly.unaryMulBits hD1 hV))
  have hD' : BitPoly (fun w : Fin (m + 1) → List Bool => encD (Fin.tail w)) :=
    BitPoly.comp hD (fun i => BitPoly.proj i.succ)
  have hA' : BitPoly (fun w : Fin (m + 1) → List Bool => encA (Fin.tail w)) :=
    BitPoly.comp hA (fun i => BitPoly.proj i.succ)
  have hV' : BitPoly (fun w : Fin (m + 1) → List Bool => encV (Fin.tail w)) :=
    BitPoly.comp hV (fun i => BitPoly.proj i.succ)
  have hf := BitPoly.vecIntDotBits hD' (BitPoly.framedNth hA' (BitPoly.proj (0 : Fin (m + 1)))) hV'
  exact (BitPoly.framedMapBits hbd hf hrange).of_eq fun _ => rfl

theorem matMulVecIntBits_eq {d : ℕ} (A : Fin d → Fin d → ℤ) (v : Fin d → ℤ) :
    matMulVecIntBits (unaryConst d) (encodeMatInt A) (encodeVecInt v) =
      encodeVecInt (fun i => (List.finRange d).foldl (fun acc j => acc + A i j * v j) 0) := by
  unfold matMulVecIntBits; dsimp only
  rw [unaryRangeBits_eq d]
  set bd := pad1024 (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
    encodeMatInt A ++ unaryMulBits (unaryConst d ++ [true]) (encodeVecInt v))
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + 1) + (encodeMatInt A).length + (d + 1) * (encodeVecInt v).length + 1) := by
    have h1 := pad1024_length (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
      encodeMatInt A ++ unaryMulBits (unaryConst d ++ [true]) (encodeVecInt v))
    have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
      unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [h1, hd1, List.length_append, List.length_append, unaryMulBits_length, unaryMulBits_length, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map
      (fun i_u => vecIntDotBits (unaryConst d) (framedNth (encodeMatInt A) i_u) (encodeVecInt v)) =
      (List.finRange d).map (fun i => encZ ((List.finRange d).foldl (fun acc j => acc + A i j * v j) 0)) := by
    rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    rw [encodeMatInt_nth, vecIntDotBits_eq]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hrow_len : ∀ i : Fin d, (encodeVecInt (A i)).length ≤ (encodeMatInt A).length := by
    intro i
    have hmem : encodeVecInt (A i) ∈ (List.finRange d).map (fun r => encodeVecInt (A r)) :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    have haux : ∀ (L : List (List Bool)) (x : List Bool), x ∈ L → x.length ≤ (encodeFramedList L).length := by
      intro L; induction L with
      | nil => intro x hx; cases hx
      | cons a as ih =>
        intro x hx; simp only [encodeFramedList_cons, List.length_append]
        rcases List.mem_cons.mp hx with rfl | hmem'
        · have hfr : x.length ≤ (frame x).length := by unfold frame; simp only [List.length_append]; omega
          omega
        · have := ih x hmem'; omega
    exact haux _ _ hmem
  have hrow_sum_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map (fun i => encZ ((List.finRange d).foldl (fun acc j => acc + A i j * v j) 0)))).length ≤
        3 * (encodeFramedList (M.map fun i => encodeVecInt (A i))).length +
          M.length * (3 * (encodeVecInt v).length + 6 * d + 20) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encZ ((List.finRange d).foldl (fun acc j => acc + A a j * v j) 0))
      have hdot_len : (encZ ((List.finRange d).foldl (fun acc j => acc + A a j * v j) 0)).length ≤
          (encodeVecInt (A a)).length + (encodeVecInt v).length + 4 + 2 * d := by
        have haux2 : ∀ (K : List (Fin d)) (acc : ℤ),
            (encZ (K.foldl (fun s j => s + A a j * v j) acc)).length ≤
              max (encZ acc).length ((encodeVecInt (A a)).length + (encodeVecInt v).length + 4) + 2 * K.length := by
          intro K; induction K with
          | nil => intro acc; simp
          | cons b bs ih2 =>
            intro acc; rw [List.foldl_cons]
            have h1 := ih2 (acc + A a b * v b)
            have h2 := encZ_length_add_max_le acc (A a b * v b)
            have h3 := encZ_length_mul_le (A a b) (v b)
            have hu := encZ_length_le_encodeVecInt (A a) b
            have hv := encZ_length_le_encodeVecInt v b
            simp only [List.length_cons] at h1 ⊢; omega
        have h := haux2 (List.finRange d) 0
        have h0 : (encZ 0).length ≤ 2 := by change (BitPolyFearnleyPrim.encodeInt 0).length ≤ 2; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
        rw [List.length_finRange] at h; omega
      have hfrA : (encodeVecInt (A a)).length ≤ (frame (encodeVecInt (A a))).length := by
        unfold frame; simp only [List.length_append]; omega
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
    rw [hmap_eq]
    have hlen2 := hrow_sum_len (List.finRange d)
    rw [List.length_finRange] at hlen2
    change 3 * (encodeFramedList ((List.finRange d).map fun i => unaryConst i.val)).length +
      (encodeFramedList ((List.finRange d).map fun i => encZ ((List.finRange d).foldl (fun acc j => acc + A i j * v j) 0))).length + 4 ≤ bd.length
    rw [hbd_len]
    have hA_eq : (encodeFramedList ((List.finRange d).map fun i => encodeVecInt (A i))).length = (encodeMatInt A).length := rfl
    rw [hA_eq] at hlen2
    nlinarith

/-- Check whether every entry of an encoded `ℤ^d` vector is `0`. Returns `[true]` iff all zero, else `[]`. -/
def vecIntAllZeroBits (encD_u encG : List Bool) : List Bool :=
  let rangeD := unaryRangeBits encD_u
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 d1 ++ encG)
  let step : List Bool → List Bool → List Bool := fun acc i_u =>
    let isZero := intEqBits (framedNth encG i_u) (encZ 0)
    bitIf acc isZero []
  framedFoldBits bd step [true] rangeD

theorem BitPoly.vecIntAllZeroBits {m : ℕ} {encD encG : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hG : BitPoly encG) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.vecIntAllZeroBits (encD v) (encG v)) := by
  have hrange := BitPoly.unaryRangeBits hD
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.unaryMulBits hD1 hD1) hG)
  have hG2 : BitPoly (fun w : Fin (m + 2) → List Bool => encG (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hG (fun i => BitPoly.proj i.succ.succ)
  have hisZero := BitPoly.intEqBits (BitPoly.framedNth hG2 (BitPoly.proj (1 : Fin (m + 2)))) (BitPoly.const (encZ 0))
  have hstep := BitPoly.bitIf (BitPoly.proj (0 : Fin (m + 2))) hisZero (BitPoly.const [])
  exact (BitPoly.framedFoldBits hbd (BitPoly.const [true]) hrange hstep).of_eq fun _ => rfl

theorem vecIntAllZeroBits_eq {d : ℕ} (g : Fin d → ℤ) :
    vecIntAllZeroBits (unaryConst d) (encodeVecInt g) =
      if ∀ i : Fin d, g i = 0 then [true] else [] := by
  unfold vecIntAllZeroBits; dsimp only
  rw [unaryRangeBits_eq d]
  set bd := pad1024 (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++ encodeVecInt g)
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + 1) + (encodeVecInt g).length + 1) := by
    have h1 := pad1024_length (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++ encodeVecInt g)
    have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
      unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [h1, hd1, unaryMulBits_eq, List.length_append, unaryConst_length]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hfold_eq : ∀ (L : List (Fin d)) (acc : Bool),
      L.foldl (fun a i => bitIf a (intEqBits (framedNth (encodeVecInt g) (unaryConst i.val)) (encZ 0)) [])
        (if acc then [true] else []) =
      if (acc && L.all (fun i => decide (g i = 0))) then [true] else [] := by
    intro L; induction L with
    | nil => intro acc; cases acc <;> rfl
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons, List.all_cons, encodeVecInt_nth, intEqBits_eq]
      cases acc with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bitIf_nil, Bool.false_and]
        have := ih false; simpa using this
      | true =>
        simp only [↓reduceIte, bitIf_true, Bool.true_and]
        by_cases ha : g a = 0
        · simp only [ha, decide_true, ↓reduceIte, Bool.true_and]
          have := ih true; simpa using this
        · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          have := ih false; simpa using this
  rw [framedFoldBits_eq]
  · rw [List.foldl_map]
    have h := hfold_eq (List.finRange d) true
    simp only [Bool.true_and, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
    exact h
  · intro k hk
    rw [← List.map_drop, ← List.map_take, List.foldl_map]
    have hf := hfold_eq ((List.finRange d).take k) true
    simp only [↓reduceIte] at hf; rw [hf]
    have hp := pack2_length_le (encodeFramedList (((List.finRange d).drop k).map fun i => unaryConst i.val)) (if (true && ((List.finRange d).take k).all fun i => decide (g i = 0)) = true then [true] else [])
    have hd1 := hdrop_len ((List.finRange d).drop k)
    have hd_len : ((List.finRange d).drop k).length ≤ d := by simp
    have hd2 : ((List.finRange d).drop k).length * (3 * d + 4) ≤ d * (3 * d + 4) := Nat.mul_le_mul_right _ hd_len
    have hbl : (if (true && ((List.finRange d).take k).all fun i => decide (g i = 0)) = true then [true] else []).length ≤ 1 := by
      split_ifs <;> simp
    rw [hbd_len]; nlinarith

/-- Bit-level `boxSepOracleZ`. Returns `pack2 found gVec` where `found = []` (`none`) or `[true]` (`some g`). -/
def boxSepOracleZBits (encN_bin encD_u encP_bin encC : List Bool) : List Bool :=
  let encP := false :: encP_bin
  let encNP := intMulBits (false :: encN_bin) encP
  let rangeD := unaryRangeBits encD_u
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 d1 ++ encN_bin ++ encP_bin ++ encC)
  let step : List Bool → List Bool → List Bool := fun acc i_u =>
    let found := p3_1 acc
    let ci := framedNth encC i_u
    let isLt := intLtBits ci encP
    let isGt := intLtBits encNP ci
    let bad := boolOr isLt isGt
    bitIf found acc (bitIf bad (pack3 [true] i_u isLt) acc)
  let res := framedFoldBits bd step (pack3 [] [] []) rangeD
  let found := p3_1 res
  let idx_u := p3_2 res
  let isLt := p3_3 res
  let idx_z := unaryToIntBits idx_u
  let val := bitIf isLt (encZ (-1)) (encZ 1)
  let gVec := framedMapBits bd (fun j_u => bitIf (intEqBits (unaryToIntBits j_u) idx_z) val (encZ 0)) rangeD
  pack2 found gVec

theorem BitPoly.boxSepOracleZBits {m : ℕ}
    {encN encD encP encC : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD : BitPoly encD) (hP : BitPoly encP) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.boxSepOracleZBits (encN v) (encD v) (encP v) (encC v)) := by
  have heP := BitPoly.cons false hP
  have heNP := BitPoly.intMulBits (BitPoly.cons false hN) heP
  have hrange := BitPoly.unaryRangeBits hD
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append (BitPoly.append
    (BitPoly.unaryMulBits hD1 hD1) hN) hP) hC)
  have hC2 : BitPoly (fun w : Fin (m + 2) → List Bool => encC (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hC (fun i => BitPoly.proj i.succ.succ)
  have heP2 : BitPoly (fun w : Fin (m + 2) → List Bool => false :: encP (Fin.tail (Fin.tail w))) :=
    BitPoly.comp heP (fun i => BitPoly.proj i.succ.succ)
  have heNP2 : BitPoly (fun w : Fin (m + 2) → List Bool => intMulBits (false :: encN (Fin.tail (Fin.tail w))) (false :: encP (Fin.tail (Fin.tail w)))) :=
    BitPoly.comp heNP (fun i => BitPoly.proj i.succ.succ)
  have hacc : BitPoly (fun w : Fin (m + 2) → List Bool => w 0) := BitPoly.proj 0
  have hiu : BitPoly (fun w : Fin (m + 2) → List Bool => w 1) := BitPoly.proj 1
  have hci := BitPoly.framedNth hC2 hiu
  have hisLt := BitPoly.intLtBits hci heP2
  have hisGt := BitPoly.intLtBits heNP2 hci
  have hbad := BitPoly.boolOr hisLt hisGt
  have hstep := BitPoly.bitIf (BitPoly.p3_1 hacc) hacc
    (BitPoly.bitIf hbad (BitPoly.pack3 (BitPoly.const [true]) hiu hisLt) hacc)
  have hres := BitPoly.framedFoldBits hbd (BitPoly.const (pack3 [] [] [])) hrange hstep
  have hfound := BitPoly.p3_1 hres
  have hidx_z := BitPoly.unaryToIntBits (BitPoly.p3_2 hres)
  have hval := BitPoly.bitIf (BitPoly.p3_3 hres) (BitPoly.const (encZ (-1))) (BitPoly.const (encZ 1))
  have hmapf := BitPoly.bitIf (BitPoly.intEqBits (BitPoly.unaryToIntBits (BitPoly.proj (0 : Fin (m + 1))))
    (BitPoly.comp hidx_z (fun i => BitPoly.proj i.succ)))
    (BitPoly.comp hval (fun i => BitPoly.proj i.succ)) (BitPoly.const (encZ 0))
  have hgVec := BitPoly.framedMapBits hbd hmapf hrange
  refine (BitPoly.pack2 hfound hgVec).of_eq fun v => ?_
  unfold BitPolyFearnleyEllipsoid.boxSepOracleZBits; dsimp only; congr 1

theorem boxSepOracleZBits_eq {d : ℕ} (N P : ℕ) (cNum : Fin d → ℤ) :
    let res := boxSepOracleZBits (natToBin N) (unaryConst d) (natToBin P) (encodeVecInt cNum)
    match boxSepOracleZ N P cNum with
    | none => fstBits res = []
    | some g => fstBits res = [true] ∧ sndBits res = encodeVecInt g := by
  dsimp only
  unfold boxSepOracleZBits boxSepOracleZ
  dsimp only
  rw [unaryRangeBits_eq d]
  have hP : (false :: natToBin P) = encZ (P : ℤ) := rfl
  have hN : (false :: natToBin N) = encZ (N : ℤ) := rfl
  rw [hP, hN, intMulBits_eq]
  set bd := pad1024 (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
    natToBin N ++ natToBin P ++ encodeVecInt cNum)
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + 1) + (natToBin N).length + (natToBin P).length + (encodeVecInt cNum).length + 1) := by
    have h1 := pad1024_length (unaryMulBits (unaryConst d ++ [true]) (unaryConst d ++ [true]) ++
      natToBin N ++ natToBin P ++ encodeVecInt cNum)
    have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
      unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
    rw [h1, hd1, unaryMulBits_eq, List.length_append, List.length_append, List.length_append, unaryConst_length]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  let pred : Fin d → Bool := fun i => decide (cNum i < (P : ℤ) ∨ (N : ℤ) * (P : ℤ) < cNum i)
  let encOpt : Option (Fin d) → List Bool
    | none => pack3 [] [] []
    | some i => pack3 [true] (unaryConst i.val) (if cNum i < (P : ℤ) then [true] else [])
  have hfold_eq : ∀ (L : List (Fin d)) (acc : Option (Fin d)),
      L.foldl (fun a i =>
        let found := p3_1 a
        let ci := framedNth (encodeVecInt cNum) (unaryConst i.val)
        let isLt := intLtBits ci (encZ (P : ℤ))
        let isGt := intLtBits (encZ ((N : ℤ) * (P : ℤ))) ci
        let bad := boolOr isLt isGt
        bitIf found a (bitIf bad (pack3 [true] (unaryConst i.val) isLt) a)) (encOpt acc) =
      encOpt (match acc with | some i => some i | none => L.find? pred) := by
    intro L; induction L with
    | nil => intro acc; cases acc <;> rfl
    | cons a as ih =>
      intro acc
      rw [List.foldl_cons]
      cases acc with
      | some j =>
        have hp1 : p3_1 (encOpt (some j)) = [true] := by simp [encOpt, p3_1, pack3, fstBits_pack2]
        dsimp only; rw [hp1, bitIf_true]; exact ih (some j)
      | none =>
        have hp1 : p3_1 (encOpt none) = [] := by simp [encOpt, p3_1, pack3, fstBits_pack2]
        dsimp only; rw [hp1, bitIf_nil, encodeVecInt_nth, intLtBits_eq, intLtBits_eq]
        have hbad_eq : boolOr (if cNum a < (P : ℤ) then [true] else [])
            (if (N : ℤ) * (P : ℤ) < cNum a then [true] else []) =
            if pred a then [true] else [] := by
          unfold pred
          by_cases h1 : cNum a < (P : ℤ) <;> by_cases h2 : (N : ℤ) * (P : ℤ) < cNum a <;> simp [h1, h2, boolOr]
        rw [hbad_eq]
        by_cases hpa : pred a = true
        · simp only [hpa, ↓reduceIte, bitIf_true, List.find?_cons]; exact ih (some a)
        · simp only [hpa, Bool.false_eq_true, ↓reduceIte, bitIf_nil, List.find?_cons]; exact ih none
  have hencOpt_len : ∀ o : Option (Fin d), (encOpt o).length ≤ 3 * d + 30 := by
    intro o; cases o with
    | none =>
      dsimp only [encOpt, pack3]
      have h1 := pack2_length_le ([] : List Bool) (pack2 ([] : List Bool) ([] : List Bool))
      have h2 := pack2_length_le ([] : List Bool) ([] : List Bool)
      simp only [List.length_nil] at h1 h2; omega
    | some i =>
      dsimp only [encOpt, pack3]
      have h1 := pack2_length_le [true] (pack2 (unaryConst i.val) (if cNum i < (P : ℤ) then [true] else []))
      have h2 := pack2_length_le (unaryConst i.val) (if cNum i < (P : ℤ) then [true] else [])
      rw [unaryConst_length] at h2
      have h3 : (if cNum i < (P : ℤ) then [true] else []).length ≤ 1 := by split_ifs <;> simp
      have hi := i.isLt; simp only [List.length_cons, List.length_nil] at h1; omega
  have hres_eq : framedFoldBits bd
      (fun acc i_u =>
        let found := p3_1 acc
        let ci := framedNth (encodeVecInt cNum) i_u
        let isLt := intLtBits ci (encZ (P : ℤ))
        let isGt := intLtBits (encZ ((N : ℤ) * (P : ℤ))) ci
        let bad := boolOr isLt isGt
        bitIf found acc (bitIf bad (pack3 [true] i_u isLt) acc))
      (pack3 [] [] []) (encodeFramedList ((List.finRange d).map fun i => unaryConst i.val)) =
      encOpt ((List.finRange d).find? pred) := by
    rw [framedFoldBits_eq]
    · rw [List.foldl_map]; exact hfold_eq (List.finRange d) none
    · intro k hk
      rw [← List.map_drop, ← List.map_take, List.foldl_map, hfold_eq ((List.finRange d).take k) none]
      have hp := pack2_length_le (encodeFramedList (((List.finRange d).drop k).map fun i => unaryConst i.val)) (encOpt (((List.finRange d).take k).find? pred))
      have hd1 := hdrop_len ((List.finRange d).drop k)
      have hd_len : ((List.finRange d).drop k).length ≤ d := by simp
      have hd2 : ((List.finRange d).drop k).length * (3 * d + 4) ≤ d * (3 * d + 4) := Nat.mul_le_mul_right _ hd_len
      have ho := hencOpt_len (((List.finRange d).take k).find? pred)
      rw [hbd_len]; nlinarith
  rw [hres_eq]
  cases hfind : (List.finRange d).find? pred with
  | none =>
    simp only [encOpt, fstBits_pack2, p3_1, pack3]
  | some i =>
    have hmap_eq : ∀ (v : ℤ),
        ((List.finRange d).map fun j => unaryConst j.val).map
          (fun j_u => bitIf (intEqBits (unaryToIntBits j_u) (encZ (i.val : ℤ))) (encZ v) (encZ 0)) =
        (List.finRange d).map (fun j => encZ (if j = i then v else 0)) := by
      intro v
      rw [List.map_map]; apply List.map_congr_left; intro j _
      dsimp only [Function.comp_apply]
      rw [unaryToIntBits_eq, intEqBits_eq]
      have heq_iff : (j.val : ℤ) = (i.val : ℤ) ↔ j = i := by
        constructor
        · intro h; exact Fin.ext (by exact_mod_cast h)
        · intro h; rw [h]
      by_cases hj : j = i
      · have hjeq : (j.val : ℤ) = (i.val : ℤ) := heq_iff.mpr hj
        simp only [hj, hjeq, ↓reduceIte, bitIf_true]
      · have hjeq : (j.val : ℤ) ≠ (i.val : ℤ) := fun h => hj (heq_iff.mp h)
        simp only [hj, hjeq, ↓reduceIte, bitIf]
    have hvec_len : ∀ (v : ℤ), (encZ v).length ≤ 4 →
        (encodeFramedList ((List.finRange d).map (fun j => encZ (if j = i then v else 0)))).length ≤ d * 20 := by
      intro v hv
      have haux : ∀ (L : List (Fin d)),
          (encodeFramedList (L.map (fun j => encZ (if j = i then v else 0)))).length ≤ L.length * 20 := by
        intro L; induction L with
        | nil => simp [encodeFramedList]
        | cons a as ih =>
          simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have hf := frame_length_le (encZ (if a = i then v else 0))
          have hel : (encZ (if a = i then v else 0)).length ≤ 4 := by
            split_ifs
            · exact hv
            · change (BitPolyFearnleyPrim.encodeInt 0).length ≤ 4; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
          omega
      have := haux (List.finRange d); simpa using this
    by_cases hlt : cNum i < (P : ℤ)
    · simp only [hlt, ↓reduceIte, encOpt, fstBits_pack2, sndBits_pack2, p3_1, p3_2, p3_3, pack3, unaryToIntBits_eq, bitIf_true]
      refine ⟨by simp, ?_⟩
      have hm := hmap_eq (-1)
      rw [framedMapBits_eq]
      · rw [hm]; rfl
      · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
        rw [hm]
        have hlen2 := hvec_len (-1) (by change (BitPolyFearnleyPrim.encodeInt (-1)).length ≤ 4; simp [BitPolyFearnleyPrim.encodeInt, natToBin])
        rw [hbd_len]; nlinarith
    · simp only [hlt, ↓reduceIte, encOpt, fstBits_pack2, sndBits_pack2, p3_1, p3_2, p3_3, pack3, unaryToIntBits_eq]
      refine ⟨by simp, ?_⟩
      rw [show bitIf [] (encZ (-1)) (encZ 1) = encZ 1 from rfl]
      have hm := hmap_eq 1
      rw [framedMapBits_eq]
      · rw [hm]; rfl
      · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
        rw [hm]
        have hlen2 := hvec_len 1 (by change (BitPolyFearnleyPrim.encodeInt 1).length ≤ 4; simp [BitPolyFearnleyPrim.encodeInt, natToBin])
        rw [hbd_len]; nlinarith

/-! ## Section 3b: `BitPoly` Compiler for `ellipsoidStepRoundedZ` -/

private theorem encZ_entry_le_encodeMatInt {d : ℕ} (A : Fin d → Fin d → ℤ) (i j : Fin d) :
    (encZ (A i j)).length ≤ (encodeMatInt A).length := by
  have h1 := encZ_length_le_encodeVecInt (A i) j
  have hmem : encodeVecInt (A i) ∈ (List.finRange d).map (fun r => encodeVecInt (A r)) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have haux : ∀ (L : List (List Bool)) (x : List Bool), x ∈ L → x.length ≤ (encodeFramedList L).length := by
    intro L; induction L with
    | nil => intro x hx; cases hx
    | cons a as ih =>
      intro x hx; simp only [encodeFramedList_cons, List.length_append]
      rcases List.mem_cons.mp hx with rfl | hmem'
      · have hfr : x.length ≤ (frame x).length := by unfold frame; simp only [List.length_append]; omega
        omega
      · have := ih x hmem'; omega
  exact le_trans h1 (haux _ _ hmem)

/-- Helper: computes the rounded new center `cTildeNum` vector. -/
def ellipStepCBits (encD_u encC encAg encCDen_z encKRq_z : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let rangeD := unaryRangeBits encD_u
  let bdC := pad1024 (unaryMulBits d1 (d1 ++ encC ++ encCDen_z ++ encKRq_z ++ encAg))
  framedMapBits bdC (fun i_u =>
    intFloorDivPosBits
      (intSubBits (intMulBits (framedNth encC i_u) encCDen_z) (intMulBits encKRq_z (framedNth encAg i_u)))
      encCDen_z.tail) rangeD

theorem BitPoly.ellipStepCBits {m : ℕ}
    {encD encC encAg encCDen encKRq : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hC : BitPoly encC) (hAg : BitPoly encAg)
    (hCDen : BitPoly encCDen) (hKRq : BitPoly encKRq) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipStepCBits (encD v) (encC v) (encAg v) (encCDen v) (encKRq v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hrange := BitPoly.unaryRangeBits hD
  have hbd := BitPoly.pad1024 (BitPoly.unaryMulBits hD1
    (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hD1 hC) hCDen) hKRq) hAg))
  have hC1 : BitPoly (fun w : Fin (m + 1) → List Bool => encC (Fin.tail w)) := BitPoly.comp hC (fun i => BitPoly.proj i.succ)
  have hAg1 : BitPoly (fun w : Fin (m + 1) → List Bool => encAg (Fin.tail w)) := BitPoly.comp hAg (fun i => BitPoly.proj i.succ)
  have hCD1 : BitPoly (fun w : Fin (m + 1) → List Bool => encCDen (Fin.tail w)) := BitPoly.comp hCDen (fun i => BitPoly.proj i.succ)
  have hKR1 : BitPoly (fun w : Fin (m + 1) → List Bool => encKRq (Fin.tail w)) := BitPoly.comp hKRq (fun i => BitPoly.proj i.succ)
  have hf := BitPoly.intFloorDivPosBits
    (BitPoly.intSubBits
      (BitPoly.intMulBits (BitPoly.framedNth hC1 (BitPoly.proj (0 : Fin (m + 1)))) hCD1)
      (BitPoly.intMulBits hKR1 (BitPoly.framedNth hAg1 (BitPoly.proj (0 : Fin (m + 1))))))
    (BitPoly.tail hCD1)
  exact (BitPoly.framedMapBits hbd hf hrange).of_eq fun _ => rfl

theorem ellipStepCBits_eq {d : ℕ} (cNum AgNum : Fin d → ℤ) (cDenNat : ℕ) (hcDen : 0 < cDenNat) (kRq : ℤ) :
    ellipStepCBits (unaryConst d) (encodeVecInt cNum) (encodeVecInt AgNum) (encZ (cDenNat : ℤ)) (encZ kRq) =
      encodeVecInt (fun i => (cNum i * (cDenNat : ℤ) - kRq * AgNum i) / (cDenNat : ℤ)) := by
  unfold ellipStepCBits; dsimp only
  rw [unaryRangeBits_eq d]
  have htail : (encZ (cDenNat : ℤ)).tail = natToBin cDenNat := rfl
  rw [htail]
  set d1 := unaryConst d ++ [true]
  set bdC := pad1024 (unaryMulBits d1 (d1 ++ encodeVecInt cNum ++ encZ (cDenNat : ℤ) ++ encZ kRq ++ encodeVecInt AgNum))
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbd_len : bdC.length = 1024 * ((d + 1) * ((d + 1) + (encodeVecInt cNum).length + (encZ (cDenNat : ℤ)).length +
      (encZ kRq).length + (encodeVecInt AgNum).length) + 1) := by
    have h1 := pad1024_length (unaryMulBits d1 (d1 ++ encodeVecInt cNum ++ encZ (cDenNat : ℤ) ++ encZ kRq ++ encodeVecInt AgNum))
    rw [h1, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map
      (fun i_u => intFloorDivPosBits
        (intSubBits (intMulBits (framedNth (encodeVecInt cNum) i_u) (encZ (cDenNat : ℤ)))
          (intMulBits (encZ kRq) (framedNth (encodeVecInt AgNum) i_u))) (natToBin cDenNat)) =
      (List.finRange d).map (fun i => encZ ((cNum i * (cDenNat : ℤ) - kRq * AgNum i) / (cDenNat : ℤ))) := by
    rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    rw [encodeVecInt_nth, encodeVecInt_nth, intMulBits_eq, intMulBits_eq, intSubBits_eq, intFloorDivPosBits_eq _ _ hcDen]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hout_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => encZ ((cNum i * (cDenNat : ℤ) - kRq * AgNum i) / (cDenNat : ℤ)))).length ≤
        M.length * (3 * ((encodeVecInt cNum).length + (encZ (cDenNat : ℤ)).length + (encZ kRq).length +
          (encodeVecInt AgNum).length) + 20) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encZ ((cNum a * (cDenNat : ℤ) - kRq * AgNum a) / (cDenNat : ℤ)))
      have h1 := encZ_length_div_pos_le (cNum a * (cDenNat : ℤ) - kRq * AgNum a) hcDen
      have h2 := encZ_length_sub_le (cNum a * (cDenNat : ℤ)) (kRq * AgNum a)
      have h3 := encZ_length_mul_le (cNum a) (cDenNat : ℤ)
      have h4 := encZ_length_mul_le kRq (AgNum a)
      have h5 := encZ_length_le_encodeVecInt cNum a
      have h6 := encZ_length_le_encodeVecInt AgNum a
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
    rw [hmap_eq]
    have hlen2 := hout_len (List.finRange d); rw [List.length_finRange] at hlen2
    rw [hbd_len]; nlinarith

/-- Helper: computes row `i_u` of `ATildeNum`. -/
def ellipStepARowBits (encD_u encA encAg encD1Q encADen_bin encCInfGam encD_z i_u : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let rangeD := unaryRangeBits encD_u
  let iz := unaryToIntBits i_u
  let bdRow := pad1024 (unaryMulBits d1 (d1 ++ encCInfGam ++ encA ++ encD1Q ++ encAg ++ encD_z))
  framedMapBits bdRow (fun j_u =>
    let jz := unaryToIntBits j_u
    let isLt := intLtBits jz iz
    let u_u := bitIf isLt j_u i_u
    let v_u := bitIf isLt i_u j_u
    let aUV := framedNth (framedNth encA u_u) v_u
    let agU := framedNth encAg u_u
    let agV := framedNth encAg v_u
    let inner := intSubBits (intMulBits aUV encD1Q) (intMulBits (intMulBits (encZ 2) agU) agV)
    let num := intMulBits encCInfGam inner
    let quot := intFloorDivPosBits num encADen_bin
    let diag := bitIf (intEqBits iz jz) encD_z (encZ 0)
    intAddBits quot diag) rangeD

theorem BitPoly.ellipStepARowBits {m : ℕ}
    {encD encA encAg encD1Q encADen encCIG encDz encI : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hA : BitPoly encA) (hAg : BitPoly encAg) (hD1Q : BitPoly encD1Q)
    (hADen : BitPoly encADen) (hCIG : BitPoly encCIG) (hDz : BitPoly encDz) (hI : BitPoly encI) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipStepARowBits
      (encD v) (encA v) (encAg v) (encD1Q v) (encADen v) (encCIG v) (encDz v) (encI v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hrange := BitPoly.unaryRangeBits hD
  have hbd := BitPoly.pad1024 (BitPoly.unaryMulBits hD1
    (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hD1 hCIG) hA) hD1Q) hAg) hDz))
  have hA1 : BitPoly (fun w : Fin (m + 1) → List Bool => encA (Fin.tail w)) := BitPoly.comp hA (fun i => BitPoly.proj i.succ)
  have hAg1 : BitPoly (fun w : Fin (m + 1) → List Bool => encAg (Fin.tail w)) := BitPoly.comp hAg (fun i => BitPoly.proj i.succ)
  have hD1Q1 : BitPoly (fun w : Fin (m + 1) → List Bool => encD1Q (Fin.tail w)) := BitPoly.comp hD1Q (fun i => BitPoly.proj i.succ)
  have hAD1 : BitPoly (fun w : Fin (m + 1) → List Bool => encADen (Fin.tail w)) := BitPoly.comp hADen (fun i => BitPoly.proj i.succ)
  have hCIG1 : BitPoly (fun w : Fin (m + 1) → List Bool => encCIG (Fin.tail w)) := BitPoly.comp hCIG (fun i => BitPoly.proj i.succ)
  have hDz1 : BitPoly (fun w : Fin (m + 1) → List Bool => encDz (Fin.tail w)) := BitPoly.comp hDz (fun i => BitPoly.proj i.succ)
  have hI1 : BitPoly (fun w : Fin (m + 1) → List Bool => encI (Fin.tail w)) := BitPoly.comp hI (fun i => BitPoly.proj i.succ)
  have hJ : BitPoly (fun w : Fin (m + 1) → List Bool => w 0) := BitPoly.proj 0
  have hiz := BitPoly.unaryToIntBits hI1
  have hjz := BitPoly.unaryToIntBits hJ
  have hisLt := BitPoly.intLtBits hjz hiz
  have hu := BitPoly.bitIf hisLt hJ hI1
  have hv := BitPoly.bitIf hisLt hI1 hJ
  have haUV := BitPoly.framedNth (BitPoly.framedNth hA1 hu) hv
  have hagU := BitPoly.framedNth hAg1 hu
  have hagV := BitPoly.framedNth hAg1 hv
  have hinner := BitPoly.intSubBits (BitPoly.intMulBits haUV hD1Q1)
    (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 2)) hagU) hagV)
  have hnum := BitPoly.intMulBits hCIG1 hinner
  have hquot := BitPoly.intFloorDivPosBits hnum hAD1
  have hdiag := BitPoly.bitIf (BitPoly.intEqBits hiz hjz) hDz1 (BitPoly.const (encZ 0))
  have hf := BitPoly.intAddBits hquot hdiag
  exact (BitPoly.framedMapBits hbd hf hrange).of_eq fun _ => rfl

theorem ellipStepARowBits_eq {d : ℕ} (ANum : Fin d → Fin d → ℤ) (AgNum : Fin d → ℤ)
    (d1Q cInfGam : ℤ) (aDenNat : ℕ) (haDen : 0 < aDenNat) (i : Fin d) :
    ellipStepARowBits (unaryConst d) (encodeMatInt ANum) (encodeVecInt AgNum)
      (encZ d1Q) (natToBin aDenNat) (encZ cInfGam) (encZ (d : ℤ)) (unaryConst i.val) =
      encodeVecInt (fun j =>
        let u := min i j
        let v := max i j
        (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
          if i = j then (d : ℤ) else 0) := by
  unfold ellipStepARowBits; dsimp only
  rw [unaryRangeBits_eq d, unaryToIntBits_eq]
  set d1 := unaryConst d ++ [true]
  set bdRow := pad1024 (unaryMulBits d1 (d1 ++ encZ cInfGam ++ encodeMatInt ANum ++ encZ d1Q ++ encodeVecInt AgNum ++ encZ (d : ℤ)))
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbd_len : bdRow.length = 1024 * ((d + 1) * ((d + 1) + (encZ cInfGam).length + (encodeMatInt ANum).length +
      (encZ d1Q).length + (encodeVecInt AgNum).length + (encZ (d : ℤ)).length) + 1) := by
    have h1 := pad1024_length (unaryMulBits d1 (d1 ++ encZ cInfGam ++ encodeMatInt ANum ++ encZ d1Q ++ encodeVecInt AgNum ++ encZ (d : ℤ)))
    rw [h1, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun j => unaryConst j.val).map
      (fun j_u =>
        let jz := unaryToIntBits j_u
        let isLt := intLtBits jz (encZ (i.val : ℤ))
        let u_u := bitIf isLt j_u (unaryConst i.val)
        let v_u := bitIf isLt (unaryConst i.val) j_u
        let aUV := framedNth (framedNth (encodeMatInt ANum) u_u) v_u
        let agU := framedNth (encodeVecInt AgNum) u_u
        let agV := framedNth (encodeVecInt AgNum) v_u
        let inner := intSubBits (intMulBits aUV (encZ d1Q)) (intMulBits (intMulBits (encZ 2) agU) agV)
        let num := intMulBits (encZ cInfGam) inner
        let quot := intFloorDivPosBits num (natToBin aDenNat)
        let diag := bitIf (intEqBits (encZ (i.val : ℤ)) jz) (encZ (d : ℤ)) (encZ 0)
        intAddBits quot diag) =
      (List.finRange d).map (fun j =>
        let u := min i j
        let v := max i j
        encZ ((cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
          if i = j then (d : ℤ) else 0)) := by
    rw [List.map_map]; apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [unaryToIntBits_eq, intLtBits_eq, intEqBits_eq]
    have hlt_iff : (j.val : ℤ) < (i.val : ℤ) ↔ j < i := by
      change (j.val : ℤ) < (i.val : ℤ) ↔ j.val < i.val; exact_mod_cast Iff.rfl
    have heq_iff : (i.val : ℤ) = (j.val : ℤ) ↔ i = j := by
      constructor
      · intro h; exact Fin.ext (by exact_mod_cast h)
      · intro h; rw [h]
    have huv : bitIf (if (j.val : ℤ) < (i.val : ℤ) then [true] else []) (unaryConst j.val) (unaryConst i.val) =
        unaryConst (min i j).val ∧
        bitIf (if (j.val : ℤ) < (i.val : ℤ) then [true] else []) (unaryConst i.val) (unaryConst j.val) =
        unaryConst (max i j).val := by
      by_cases hji : j < i
      · have h1 : (j.val : ℤ) < (i.val : ℤ) := hlt_iff.mpr hji
        simp only [h1, ↓reduceIte, bitIf_true, min_eq_right (le_of_lt hji), max_eq_left (le_of_lt hji), and_self]
      · have h1 : ¬((j.val : ℤ) < (i.val : ℤ)) := mt hlt_iff.mp hji
        have hij : i ≤ j := not_lt.mp hji
        simp only [h1, ↓reduceIte, bitIf_nil, min_eq_left hij, max_eq_right hij, and_self]
    rw [huv.1, huv.2, encodeMatInt_nth, encodeVecInt_nth, encodeVecInt_nth, encodeVecInt_nth]
    rw [intMulBits_eq, intMulBits_eq, intMulBits_eq, intSubBits_eq, intMulBits_eq, intFloorDivPosBits_eq _ _ haDen]
    by_cases hij : i = j
    · have h1 : (i.val : ℤ) = (j.val : ℤ) := heq_iff.mpr hij
      simp only [hij, h1, ↓reduceIte, bitIf_true, intAddBits_eq]
    · have h1 : (i.val : ℤ) ≠ (j.val : ℤ) := fun h => hij (heq_iff.mp h)
      simp only [hij, h1, ↓reduceIte, bitIf_nil, intAddBits_eq]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun j => unaryConst j.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hout_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun j =>
        let u := min i j; let v := max i j
        encZ ((cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
          if i = j then (d : ℤ) else 0))).length ≤
        M.length * (3 * ((encZ cInfGam).length + (encodeMatInt ANum).length + (encZ d1Q).length +
          2 * (encodeVecInt AgNum).length + (encZ (d : ℤ)).length) + 40) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      set u := min i a; set v := max i a
      have hf := frame_length_le (encZ ((cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
        if i = a then (d : ℤ) else 0))
      have h0 := encZ_length_add_le ((cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ))
        (if i = a then (d : ℤ) else 0)
      have h1 := encZ_length_div_pos_le (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) haDen
      have h2 := encZ_length_mul_le cInfGam (ANum u v * d1Q - 2 * AgNum u * AgNum v)
      have h3 := encZ_length_sub_le (ANum u v * d1Q) (2 * AgNum u * AgNum v)
      have h4 := encZ_length_mul_le (ANum u v) d1Q
      have h5 := encZ_length_mul_le (2 * AgNum u) (AgNum v)
      have h6 := encZ_length_mul_le 2 (AgNum u)
      have h7 := encZ_entry_le_encodeMatInt ANum u v
      have h8 := encZ_length_le_encodeVecInt AgNum u
      have h9 := encZ_length_le_encodeVecInt AgNum v
      have h2l : (encZ 2).length ≤ 4 := by
        change (BitPolyFearnleyPrim.encodeInt 2).length ≤ 4; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
      have hdl : (encZ (if i = a then (d : ℤ) else 0)).length ≤ (encZ (d : ℤ)).length + 2 := by
        split_ifs
        · omega
        · change (BitPolyFearnleyPrim.encodeInt 0).length ≤ _; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
    rw [hmap_eq]
    have hlen2 := hout_len (List.finRange d); rw [List.length_finRange] at hlen2
    rw [hbd_len]; nlinarith

/-- Helper: computes the full `ATildeNum` matrix. -/
def ellipStepABits (encD_u encA encAg encD1Q encADen_bin encCInfGam encD_z : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let rangeD := unaryRangeBits encD_u
  let bdRow := pad1024 (unaryMulBits d1 (d1 ++ encCInfGam ++ encA ++ encD1Q ++ encAg ++ encD_z))
  let bdMat := pad1024 (unaryMulBits d1 bdRow)
  framedMapBits bdMat (fun i_u =>
    ellipStepARowBits encD_u encA encAg encD1Q encADen_bin encCInfGam encD_z i_u) rangeD

theorem BitPoly.ellipStepABits {m : ℕ}
    {encD encA encAg encD1Q encADen encCIG encDz : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hA : BitPoly encA) (hAg : BitPoly encAg) (hD1Q : BitPoly encD1Q)
    (hADen : BitPoly encADen) (hCIG : BitPoly encCIG) (hDz : BitPoly encDz) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipStepABits
      (encD v) (encA v) (encAg v) (encD1Q v) (encADen v) (encCIG v) (encDz v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hrange := BitPoly.unaryRangeBits hD
  have hbdRow := BitPoly.pad1024 (BitPoly.unaryMulBits hD1
    (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hD1 hCIG) hA) hD1Q) hAg) hDz))
  have hbdMat := BitPoly.pad1024 (BitPoly.unaryMulBits hD1 hbdRow)
  have hf := BitPoly.ellipStepARowBits
    (BitPoly.comp hD (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hA (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hAg (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hD1Q (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hADen (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hCIG (fun i => BitPoly.proj i.succ))
    (BitPoly.comp hDz (fun i => BitPoly.proj i.succ))
    (BitPoly.proj (0 : Fin (m + 1)))
  exact (BitPoly.framedMapBits hbdMat hf hrange).of_eq fun _ => rfl

theorem ellipStepABits_eq {d : ℕ} (ANum : Fin d → Fin d → ℤ) (AgNum : Fin d → ℤ)
    (d1Q cInfGam : ℤ) (aDenNat : ℕ) (haDen : 0 < aDenNat) :
    ellipStepABits (unaryConst d) (encodeMatInt ANum) (encodeVecInt AgNum)
      (encZ d1Q) (natToBin aDenNat) (encZ cInfGam) (encZ (d : ℤ)) =
      encodeMatInt (fun i j =>
        let u := min i j
        let v := max i j
        (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
          if i = j then (d : ℤ) else 0) := by
  unfold ellipStepABits; dsimp only
  rw [unaryRangeBits_eq d]
  set d1 := unaryConst d ++ [true]
  set bdRow := pad1024 (unaryMulBits d1 (d1 ++ encZ cInfGam ++ encodeMatInt ANum ++ encZ d1Q ++ encodeVecInt AgNum ++ encZ (d : ℤ)))
  set bdMat := pad1024 (unaryMulBits d1 bdRow)
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbdRow_len : bdRow.length = 1024 * ((d + 1) * ((d + 1) + (encZ cInfGam).length + (encodeMatInt ANum).length +
      (encZ d1Q).length + (encodeVecInt AgNum).length + (encZ (d : ℤ)).length) + 1) := by
    have h1 := pad1024_length (unaryMulBits d1 (d1 ++ encZ cInfGam ++ encodeMatInt ANum ++ encZ d1Q ++ encodeVecInt AgNum ++ encZ (d : ℤ)))
    rw [h1, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hbdMat_len : bdMat.length = 1024 * ((d + 1) * bdRow.length + 1) := by
    have h1 := pad1024_length (unaryMulBits d1 bdRow)
    rw [h1, unaryMulBits_length, hd1, unaryConst_length]
  set rowF : Fin d → Fin d → ℤ := fun i j =>
    let u := min i j; let v := max i j
    (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) + if i = j then (d : ℤ) else 0
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map
      (fun i_u => ellipStepARowBits (unaryConst d) (encodeMatInt ANum) (encodeVecInt AgNum)
        (encZ d1Q) (natToBin aDenNat) (encZ cInfGam) (encZ (d : ℤ)) i_u) =
      (List.finRange d).map (fun i => encodeVecInt (rowF i)) := by
    rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    exact ellipStepARowBits_eq ANum AgNum d1Q cInfGam aDenNat haDen i
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hrow_len_le : ∀ i : Fin d, (encodeVecInt (rowF i)).length ≤ bdRow.length := by
    intro i
    have hout : ∀ (M : List (Fin d)),
        (encodeFramedList (M.map fun j => encZ (rowF i j))).length ≤
          M.length * (3 * ((encZ cInfGam).length + (encodeMatInt ANum).length + (encZ d1Q).length +
            2 * (encodeVecInt AgNum).length + (encZ (d : ℤ)).length) + 40) := by
      intro M; induction M with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
        set u := min i a; set v := max i a
        have hf := frame_length_le (encZ (rowF i a))
        have h0 := encZ_length_add_le ((cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ))
          (if i = a then (d : ℤ) else 0)
        have h1 := encZ_length_div_pos_le (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) haDen
        have h2 := encZ_length_mul_le cInfGam (ANum u v * d1Q - 2 * AgNum u * AgNum v)
        have h3 := encZ_length_sub_le (ANum u v * d1Q) (2 * AgNum u * AgNum v)
        have h4 := encZ_length_mul_le (ANum u v) d1Q
        have h5 := encZ_length_mul_le (2 * AgNum u) (AgNum v)
        have h6 := encZ_length_mul_le 2 (AgNum u)
        have h7 := encZ_entry_le_encodeMatInt ANum u v
        have h8 := encZ_length_le_encodeVecInt AgNum u
        have h9 := encZ_length_le_encodeVecInt AgNum v
        have h2l : (encZ 2).length ≤ 4 := by
          change (BitPolyFearnleyPrim.encodeInt 2).length ≤ 4; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
        have hdl : (encZ (if i = a then (d : ℤ) else 0)).length ≤ (encZ (d : ℤ)).length + 2 := by
          split_ifs
          · omega
          · change (BitPolyFearnleyPrim.encodeInt 0).length ≤ _; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
        have hrow_def : rowF i a = (cInfGam * (ANum u v * d1Q - 2 * AgNum u * AgNum v)) / (aDenNat : ℤ) +
            if i = a then (d : ℤ) else 0 := rfl
        rw [hrow_def] at hf; nlinarith
    have h := hout (List.finRange d); rw [List.length_finRange] at h
    change (encodeFramedList ((List.finRange d).map fun j => encZ (rowF i j))).length ≤ bdRow.length
    rw [hbdRow_len]; nlinarith
  have hmat_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => encodeVecInt (rowF i))).length ≤ M.length * (3 * bdRow.length + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encodeVecInt (rowF a))
      have hr := hrow_len_le a
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have hlen1 := hdrop_len (List.finRange d); rw [List.length_finRange] at hlen1
    rw [hmap_eq]
    have hlen2 := hmat_len (List.finRange d); rw [List.length_finRange] at hlen2
    rw [hbdMat_len]
    have hbdRow_ge : d ≤ bdRow.length := by rw [hbdRow_len]; nlinarith
    nlinarith

/-- Bit-level `ellipsoidStepRoundedZ`. Returns `pack2 (encodeVecInt cTilde) (encodeMatInt ATilde)`. -/
def ellipsoidStepRoundedZBits (encD_u encP_bin encDg_bin encC encA encG : List Bool) : List Bool :=
  let encAg := matMulVecIntBits encD_u encA encG
  let encQNum := vecIntDotBits encD_u encG encAg
  let encQDen_z := intMulBits (intMulBits (false :: encP_bin) (false :: encDg_bin)) (false :: encDg_bin)
  let encQAbs_z := false :: encQNum.tail
  let encGG_z := natGcdExactBits encQAbs_z encQDen_z
  let encPq_z := intFloorDivPosBits encQAbs_z encGG_z.tail
  let encRq_z := intFloorDivPosBits encQDen_z encGG_z.tail
  let d1 := encD_u ++ [true]
  let encD_z := unaryToIntBits encD_u
  let encD1_z := unaryToIntBits d1
  let encK_z := intMulBits (encZ 32) encD1_z
  let encRad_z := intMulBits (intMulBits (intMulBits encK_z encK_z) encPq_z) encRq_z
  let encMq_z := intAddBits (natSqrtExactBits encRad_z) (encZ 1)
  let encCDen_z := intMulBits (intMulBits encMq_z encD1_z) (false :: encDg_bin)
  let encKRq_z := intMulBits encK_z encRq_z
  let cTildeVec := ellipStepCBits encD_u encC encAg encCDen_z encKRq_z
  let encCInfDen := intMulBits (intMulBits (encZ 16) encD_z) encD1_z
  let encCInfNum := intAddBits encCInfDen (encZ 1)
  let encDsq := intMulBits encD_z encD_z
  let encCGamNum := intAddBits (intMulBits (encZ 8) encDsq) (encZ 1)
  let encCGamDen := intMulBits (encZ 8) (intSubBits encDsq (encZ 1))
  let encD1Q := intMulBits encD1_z encQNum
  let encADen := intMulBits (intMulBits encCInfDen encCGamDen) encD1Q
  let encCInfGam := intMulBits encCInfNum encCGamNum
  let ATildeMat := ellipStepABits encD_u encA encAg encD1Q encADen.tail encCInfGam encD_z
  pack2 cTildeVec ATildeMat

theorem BitPoly.ellipsoidStepRoundedZBits {m : ℕ}
    {encD encP encDg encC encA encG : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hP : BitPoly encP) (hDg : BitPoly encDg)
    (hC : BitPoly encC) (hA : BitPoly encA) (hG : BitPoly encG) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidStepRoundedZBits
      (encD v) (encP v) (encDg v) (encC v) (encA v) (encG v)) := by
  have hAg := BitPoly.matMulVecIntBits hD hA hG
  have hQNum := BitPoly.vecIntDotBits hD hG hAg
  have hQDen := BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.cons false hP) (BitPoly.cons false hDg)) (BitPoly.cons false hDg)
  have hQAbs := BitPoly.cons false (BitPoly.tail hQNum)
  have hGG := BitPoly.natGcdExactBits hQAbs hQDen
  have hPq := BitPoly.intFloorDivPosBits hQAbs (BitPoly.tail hGG)
  have hRq := BitPoly.intFloorDivPosBits hQDen (BitPoly.tail hGG)
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hDz := BitPoly.unaryToIntBits hD
  have hD1z := BitPoly.unaryToIntBits hD1
  have hKz := BitPoly.intMulBits (BitPoly.const (encZ 32)) hD1z
  have hRad := BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.intMulBits hKz hKz) hPq) hRq
  have hMqz := BitPoly.intAddBits (BitPoly.natSqrtExactBits hRad) (BitPoly.const (encZ 1))
  have hCDenz := BitPoly.intMulBits (BitPoly.intMulBits hMqz hD1z) (BitPoly.cons false hDg)
  have hKRqz := BitPoly.intMulBits hKz hRq
  have hcT := BitPoly.ellipStepCBits hD hC hAg hCDenz hKRqz
  have hCInfDen := BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 16)) hDz) hD1z
  have hCInfNum := BitPoly.intAddBits hCInfDen (BitPoly.const (encZ 1))
  have hDsq := BitPoly.intMulBits hDz hDz
  have hCGamNum := BitPoly.intAddBits (BitPoly.intMulBits (BitPoly.const (encZ 8)) hDsq) (BitPoly.const (encZ 1))
  have hCGamDen := BitPoly.intMulBits (BitPoly.const (encZ 8)) (BitPoly.intSubBits hDsq (BitPoly.const (encZ 1)))
  have hD1Q := BitPoly.intMulBits hD1z hQNum
  have hADen := BitPoly.intMulBits (BitPoly.intMulBits hCInfDen hCGamDen) hD1Q
  have hCIG := BitPoly.intMulBits hCInfNum hCGamNum
  have hAT := BitPoly.ellipStepABits hD hA hAg hD1Q (BitPoly.tail hADen) hCIG hDz
  exact (BitPoly.pack2 hcT hAT).of_eq fun _ => rfl

theorem ellipsoidStepRoundedZBits_eq {d : ℕ} (hd : 2 ≤ d) (P Dg : ℕ) (hP : 0 < P) (hDg : 0 < Dg)
    (cNum : Fin d → ℤ) (ANum : Fin d → Fin d → ℤ) (gNum : Fin d → ℤ)
    (hq_pos : 0 < (List.finRange d).foldl (fun acc i =>
      acc + gNum i * (List.finRange d).foldl (fun acc2 j => acc2 + ANum i j * gNum j) 0) 0) :
    ellipsoidStepRoundedZBits (unaryConst d) (natToBin P) (natToBin Dg)
      (encodeVecInt cNum) (encodeMatInt ANum) (encodeVecInt gNum) =
      pack2 (encodeVecInt (ellipsoidStepRoundedZ P Dg cNum ANum gNum).1)
        (encodeMatInt (ellipsoidStepRoundedZ P Dg cNum ANum gNum).2) := by
  unfold ellipsoidStepRoundedZBits ellipsoidStepRoundedZ
  dsimp only
  rw [matMulVecIntBits_eq, vecIntDotBits_eq]
  set AgNum : Fin d → ℤ := fun i => (List.finRange d).foldl (fun acc j => acc + ANum i j * gNum j) 0
  set qNum : ℤ := (List.finRange d).foldl (fun acc i => acc + gNum i * AgNum i) 0
  have hP_enc : (false :: natToBin P) = encZ (P : ℤ) := rfl
  have hDg_enc : (false :: natToBin Dg) = encZ (Dg : ℤ) := rfl
  rw [hP_enc, hDg_enc, intMulBits_eq, intMulBits_eq]
  have hqDen_cast : ((P : ℤ) * (Dg : ℤ) * (Dg : ℤ)) = ((P * Dg * Dg : ℕ) : ℤ) := by push_cast; rfl
  have hqAbs_enc : (false :: (encZ qNum).tail) = encZ (qNum.natAbs : ℤ) := by
    have hq_eq : qNum = (qNum.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hq_pos)).symm
    conv_lhs => rw [hq_eq]
    rfl
  rw [hqDen_cast, hqAbs_enc, natGcdExactBits_eq]
  set qDen := P * Dg * Dg
  set gg := Nat.gcd qNum.natAbs qDen
  have hqDen_pos : 0 < qDen := Nat.mul_pos (Nat.mul_pos hP hDg) hDg
  have hgg_pos : 0 < gg := Nat.gcd_pos_of_pos_right _ hqDen_pos
  have hgg_tail : (encZ (gg : ℤ)).tail = natToBin gg := rfl
  rw [hgg_tail, intFloorDivPosBits_eq _ _ hgg_pos, intFloorDivPosBits_eq _ _ hgg_pos]
  have hpq_cast : ((qNum.natAbs : ℤ) / (gg : ℤ)) = ((qNum.natAbs / gg : ℕ) : ℤ) := (Int.natCast_ediv _ _).symm
  have hrq_cast : ((qDen : ℤ) / (gg : ℤ)) = ((qDen / gg : ℕ) : ℤ) := (Int.natCast_ediv _ _).symm
  rw [hpq_cast, hrq_cast]
  have hd1 : unaryConst d ++ [true] = unaryConst (d + 1) := by
    unfold unaryConst; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  rw [hd1, unaryToIntBits_eq, unaryToIntBits_eq, intMulBits_eq, intMulBits_eq, intMulBits_eq, intMulBits_eq]
  have hrad_cast : (32 * ((d + 1 : ℕ) : ℤ) * (32 * ((d + 1 : ℕ) : ℤ)) *
      ((qNum.natAbs / gg : ℕ) : ℤ) * ((qDen / gg : ℕ) : ℤ)) =
      ((32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / gg) * (qDen / gg) : ℕ) : ℤ) := by push_cast; ring
  rw [hrad_cast, natSqrtExactBits_eq]
  set m_q : ℕ := Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / gg) * (qDen / gg)) + 1
  rw [intAddBits_eq, intMulBits_eq, intMulBits_eq, intMulBits_eq]
  have hcDen_nat : (((Nat.sqrt (32 * (d + 1) * (32 * (d + 1)) * (qNum.natAbs / gg) * (qDen / gg)) : ℕ) : ℤ) + 1) *
      ((d + 1 : ℕ) : ℤ) * (Dg : ℤ) = ((m_q * (d + 1) * Dg : ℕ) : ℤ) := by
    simp only [m_q]; push_cast; ring
  have hcDen_pos : 0 < m_q * (d + 1) * Dg := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hDg
  have hkRq_eq : 32 * ((d + 1 : ℕ) : ℤ) * ((qDen / gg : ℕ) : ℤ) = ((32 * (d + 1) * (qDen / gg) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcDen_nat, hkRq_eq, ellipStepCBits_eq cNum AgNum (m_q * (d + 1) * Dg) hcDen_pos]
  simp only [intMulBits_eq, intAddBits_eq, intSubBits_eq]
  set cInfDen : ℕ := 16 * d * (d + 1)
  set cGamDen : ℕ := 8 * (d * d - 1)
  set aDenNat : ℕ := cInfDen * cGamDen * ((d + 1) * qNum.natAbs)
  have hd2_sq : 1 ≤ d * d := by nlinarith
  have haDen_eq : 16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ) * (8 * ((d : ℤ) * (d : ℤ) - 1)) *
      (((d + 1 : ℕ) : ℤ) * qNum) = (aDenNat : ℤ) := by
    have hq_nat : qNum = (qNum.natAbs : ℤ) := (Int.natAbs_of_nonneg (le_of_lt hq_pos)).symm
    have hsub : ((d * d - 1 : ℕ) : ℤ) = (d : ℤ) * (d : ℤ) - 1 := by omega
    simp only [aDenNat, cInfDen, cGamDen]
    push_cast; rw [hsub, abs_of_pos hq_pos]
  have haDen_pos : 0 < aDenNat := by
    have h1 : 0 < cInfDen := by simp only [cInfDen]; nlinarith
    have h2 : 0 < cGamDen := by
      simp only [cGamDen]
      have h4 : 4 ≤ d * d := by nlinarith
      exact Nat.mul_pos (by norm_num) (Nat.sub_pos_of_lt (by omega))
    have h3 : 0 < (d + 1) * qNum.natAbs := Nat.mul_pos (Nat.succ_pos _) (Int.natAbs_pos.mpr (ne_of_gt hq_pos))
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  rw [haDen_eq]
  have haDen_tail : (encZ (aDenNat : ℤ)).tail = natToBin aDenNat := rfl
  rw [haDen_tail, ellipStepABits_eq ANum AgNum _ _ aDenNat haDen_pos]
  refine congrArg₂ pack2 ?_ ?_
  · apply congrArg encodeVecInt; funext i
    have hcd : ((m_q : ℤ) * ((d + 1 : ℕ) : ℤ)) * (Dg : ℤ) = ((m_q * (d + 1) * Dg : ℕ) : ℤ) := by push_cast; ring
    rw [hcd]
  · apply congrArg encodeMatInt; funext i j
    dsimp only
    rw [show ((16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ) + 1) * (8 * ((d : ℤ) * (d : ℤ)) + 1) * (ANum (min i j) (max i j) * (((d + 1 : ℕ) : ℤ) * qNum) - 2 * AgNum (min i j) * AgNum (max i j))) = ((16 * (d : ℤ) * ((d + 1 : ℕ) : ℤ) + 1) * (8 * (d : ℤ) * (d : ℤ) + 1) * (ANum (min i j) (max i j) * ((d + 1 : ℕ) : ℤ) * qNum - 2 * AgNum (min i j) * AgNum (max i j))) by ring]

/-! ## Section 3c. Bit-level Ellipsoid Minimization (`ellipInitZBits`, `ellipMinStepZBits`, `ellipsoidMinimizeRoundedZBits`) -/

/-- Canonical bit encoding of `EllipStateZ d`. -/
def encodeEllipStateZ {d : ℕ} (s : EllipStateZ d) : List Bool :=
  pack2 (if s.done then [true] else [])
    (pack2 (pack2 (encodeVecInt s.cNum) (encodeMatInt s.ANum))
      (pack2 (encodeVecInt s.uBestNum) (encZ s.vBestNum)))

/-- Constant vector helper: `fun _ : Fin d => x`. -/
def constVecIntBits (encD_u encX : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 (d1 ++ encX))
  framedMapBits bd (fun _ => encX) (unaryRangeBits encD_u)

theorem BitPoly.constVecIntBits {m : ℕ}
    {encD encX : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hX : BitPoly encX) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.constVecIntBits (encD v) (encX v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.unaryMulBits hD1 (BitPoly.append hD1 hX))
  have hX1 : BitPoly (fun w : Fin (m + 1) → List Bool => encX (Fin.tail w)) :=
    BitPoly.comp hX (fun i => BitPoly.proj i.succ)
  exact (BitPoly.framedMapBits hbd hX1 (BitPoly.unaryRangeBits hD)).of_eq fun _ => rfl

theorem constVecIntBits_eq (d : ℕ) (x : ℤ) :
    constVecIntBits (unaryConst d) (encZ x) = encodeVecInt (fun _ : Fin d => x) := by
  unfold constVecIntBits; dsimp only
  rw [unaryRangeBits_eq d]
  set d1 := unaryConst d ++ [true]
  set bd := pad1024 (unaryMulBits d1 (d1 ++ encZ x))
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbd_len : bd.length = 1024 * ((d + 1) * ((d + 1) + (encZ x).length) + 1) := by
    rw [pad1024_length, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map (fun _ => encZ x) =
      (List.finRange d).map (fun _ => encZ x) := by
    rw [List.map_map]; rfl
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hout_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun _ => encZ x)).length ≤ M.length * (3 * (encZ x).length + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encZ x)
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have h1 := hdrop_len (List.finRange d); rw [List.length_finRange] at h1
    rw [hmap_eq]
    have h2 := hout_len (List.finRange d); rw [List.length_finRange] at h2
    rw [hbd_len]; nlinarith

/-- Diagonal matrix row helper: `fun j : Fin d => if i = j then diagVal else 0`. -/
def diagMatRowBits (encD_u encDiag encI_u : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits d1 (d1 ++ encDiag))
  let iz := unaryToIntBits encI_u
  framedMapBits bd (fun j_u => bitIf (intEqBits iz (unaryToIntBits j_u)) encDiag (encZ 0)) (unaryRangeBits encD_u)

theorem BitPoly.diagMatRowBits {m : ℕ}
    {encD encDiag encI : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hDiag : BitPoly encDiag) (hI : BitPoly encI) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.diagMatRowBits (encD v) (encDiag v) (encI v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.unaryMulBits hD1 (BitPoly.append hD1 hDiag))
  have hDiag1 : BitPoly (fun w : Fin (m + 1) → List Bool => encDiag (Fin.tail w)) :=
    BitPoly.comp hDiag (fun i => BitPoly.proj i.succ)
  have hIz1 : BitPoly (fun w : Fin (m + 1) → List Bool => BitPolyFearnleyEllipsoid.unaryToIntBits (encI (Fin.tail w))) :=
    BitPoly.comp (BitPoly.unaryToIntBits hI) (fun i => BitPoly.proj i.succ)
  have hJz := BitPoly.unaryToIntBits (BitPoly.proj (0 : Fin (m + 1)))
  exact (BitPoly.framedMapBits hbd
    (BitPoly.bitIf (BitPoly.intEqBits hIz1 hJz) hDiag1 (BitPoly.const (encZ 0)))
    (BitPoly.unaryRangeBits hD)).of_eq fun _ => rfl

theorem diagMatRowBits_eq {d : ℕ} (diagVal : ℤ) (i : Fin d) :
    diagMatRowBits (unaryConst d) (encZ diagVal) (unaryConst i.val) =
      encodeVecInt (fun j : Fin d => if i = j then diagVal else 0) := by
  unfold diagMatRowBits; dsimp only
  rw [unaryRangeBits_eq d]
  set d1 := unaryConst d ++ [true]
  set bd := pad1024 (unaryMulBits d1 (d1 ++ encZ diagVal))
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbd_len : bd.length = 1024 * ((d + 1) * ((d + 1) + (encZ diagVal).length) + 1) := by
    rw [pad1024_length, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun j => unaryConst j.val).map
      (fun j_u => bitIf (intEqBits (unaryToIntBits (unaryConst i.val)) (unaryToIntBits j_u)) (encZ diagVal) (encZ 0)) =
      (List.finRange d).map (fun j => encZ (if i = j then diagVal else 0)) := by
    rw [List.map_map]; apply List.map_congr_left; intro j _
    dsimp only [Function.comp_apply]
    rw [unaryToIntBits_eq, unaryToIntBits_eq, intEqBits_eq]
    by_cases hij : i = j
    · subst hij; simp [bitIf]
    · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by
        intro h; apply hij; apply Fin.ext; exact Int.ofNat.inj h
      simp [hne, hij, bitIf_nil]
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun j => unaryConst j.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hout_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun j => encZ (if i = j then diagVal else 0))).length ≤
        M.length * (3 * (encZ diagVal).length + 12) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encZ (if i = a then diagVal else 0))
      have h0 : (encZ (if i = a then diagVal else 0)).length ≤ (encZ diagVal).length + 2 := by
        split_ifs
        · omega
        · change (BitPolyFearnleyPrim.encodeInt 0).length ≤ _; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have h1 := hdrop_len (List.finRange d); rw [List.length_finRange] at h1
    rw [hmap_eq]
    have h2 := hout_len (List.finRange d); rw [List.length_finRange] at h2
    rw [hbd_len]; nlinarith

/-- Diagonal matrix helper: `fun i j : Fin d => if i = j then diagVal else 0`. -/
def diagMatIntBits (encD_u encDiag : List Bool) : List Bool :=
  let d1 := encD_u ++ [true]
  let bdRow := pad1024 (unaryMulBits d1 (d1 ++ encDiag))
  let bdMat := pad1024 (unaryMulBits d1 bdRow)
  framedMapBits bdMat (fun i_u => diagMatRowBits encD_u encDiag i_u) (unaryRangeBits encD_u)

theorem BitPoly.diagMatIntBits {m : ℕ}
    {encD encDiag : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hDiag : BitPoly encDiag) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.diagMatIntBits (encD v) (encDiag v)) := by
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbdRow := BitPoly.pad1024 (BitPoly.unaryMulBits hD1 (BitPoly.append hD1 hDiag))
  have hbdMat := BitPoly.pad1024 (BitPoly.unaryMulBits hD1 hbdRow)
  have hD_1 : BitPoly (fun w : Fin (m + 1) → List Bool => encD (Fin.tail w)) :=
    BitPoly.comp hD (fun i => BitPoly.proj i.succ)
  have hDiag_1 : BitPoly (fun w : Fin (m + 1) → List Bool => encDiag (Fin.tail w)) :=
    BitPoly.comp hDiag (fun i => BitPoly.proj i.succ)
  exact (BitPoly.framedMapBits hbdMat
    (BitPoly.diagMatRowBits hD_1 hDiag_1 (BitPoly.proj (0 : Fin (m + 1))))
    (BitPoly.unaryRangeBits hD)).of_eq fun _ => rfl

theorem diagMatIntBits_eq (d : ℕ) (diagVal : ℤ) :
    diagMatIntBits (unaryConst d) (encZ diagVal) =
      encodeMatInt (fun i j : Fin d => if i = j then diagVal else 0) := by
  unfold diagMatIntBits; dsimp only
  rw [unaryRangeBits_eq d]
  set d1 := unaryConst d ++ [true]
  set bdRow := pad1024 (unaryMulBits d1 (d1 ++ encZ diagVal))
  set bdMat := pad1024 (unaryMulBits d1 bdRow)
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  have hbdRow_len : bdRow.length = 1024 * ((d + 1) * ((d + 1) + (encZ diagVal).length) + 1) := by
    rw [pad1024_length, unaryMulBits_length, hd1, unaryConst_length]
    simp only [List.length_append, unaryConst_length]
  have hbdMat_len : bdMat.length = 1024 * ((d + 1) * bdRow.length + 1) := by
    rw [pad1024_length, unaryMulBits_length, hd1, unaryConst_length]
  have hmap_eq : ((List.finRange d).map fun i => unaryConst i.val).map
      (fun i_u => diagMatRowBits (unaryConst d) (encZ diagVal) i_u) =
      (List.finRange d).map (fun i => encodeVecInt (fun j : Fin d => if i = j then diagVal else 0)) := by
    rw [List.map_map]; apply List.map_congr_left; intro i _
    dsimp only [Function.comp_apply]
    exact diagMatRowBits_eq diagVal i
  have hdrop_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => unaryConst i.val)).length ≤ M.length * (3 * d + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (unaryConst a.val)
      rw [unaryConst_length] at hf; have ha := a.isLt; nlinarith
  have hrow_len : ∀ i : Fin d,
      (encodeVecInt (fun j : Fin d => if i = j then diagVal else 0)).length ≤ bdRow.length := by
    intro i
    have hout : ∀ (M : List (Fin d)),
        (encodeFramedList (M.map fun j => encZ (if i = j then diagVal else 0))).length ≤
          M.length * (3 * (encZ diagVal).length + 12) := by
      intro M; induction M with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hf := frame_length_le (encZ (if i = a then diagVal else 0))
        have h0 : (encZ (if i = a then diagVal else 0)).length ≤ (encZ diagVal).length + 2 := by
          split_ifs
          · omega
          · change (BitPolyFearnleyPrim.encodeInt 0).length ≤ _; simp [BitPolyFearnleyPrim.encodeInt, natToBin]
        nlinarith
    have h := hout (List.finRange d); rw [List.length_finRange] at h
    change (encodeFramedList ((List.finRange d).map fun j => encZ (if i = j then diagVal else 0))).length ≤ bdRow.length
    rw [hbdRow_len]; nlinarith
  have hmat_len : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => encodeVecInt (fun j : Fin d => if i = j then diagVal else 0))).length ≤
        M.length * (3 * bdRow.length + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encodeVecInt (fun j : Fin d => if a = j then diagVal else 0))
      have hr := hrow_len a
      nlinarith
  rw [framedMapBits_eq]
  · rw [hmap_eq]; rfl
  · have h1 := hdrop_len (List.finRange d); rw [List.length_finRange] at h1
    rw [hmap_eq]
    have h2 := hmat_len (List.finRange d); rw [List.length_finRange] at h2
    have hbdRow_ge : d ≤ bdRow.length := by rw [hbdRow_len]; nlinarith
    rw [hbdMat_len]; nlinarith

/-- Bit-level `ellipInitZ`. -/
def ellipInitZBits (encD_u encN_bin encP_bin encZSt : List Bool) : List Bool :=
  let encN_z := false :: encN_bin
  let encN1_z := intAddBits encN_z (encZ 1)
  let encP_z := false :: encP_bin
  let encPHalf_z := intFloorDivPosBits encP_z (natToBin 2)
  let encC0Val := intMulBits encN1_z encPHalf_z
  let encC0 := constVecIntBits encD_u encC0Val
  let encD_z := unaryToIntBits encD_u
  let encR0 := intMulBits encD_z encN_z
  let encDiag := intMulBits (intMulBits encR0 encR0) encP_z
  let encA0 := diagMatIntBits encD_u encDiag
  let encV0 := fstBits (evalPhiAndSubgradZBits encD_u encZSt encC0 encP_bin)
  pack2 [] (pack2 (pack2 encC0 encA0) (pack2 encC0 encV0))

theorem BitPoly.ellipInitZBits {m : ℕ}
    {encD encN encP encZSt : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hN : BitPoly encN) (hP : BitPoly encP) (hSt : BitPoly encZSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipInitZBits (encD v) (encN v) (encP v) (encZSt v)) := by
  have hNz := BitPoly.cons false hN
  have hN1z := BitPoly.intAddBits hNz (BitPoly.const (encZ 1))
  have hPz := BitPoly.cons false hP
  have hPHalf := BitPoly.intFloorDivPosBits hPz (BitPoly.const (natToBin 2))
  have hC0Val := BitPoly.intMulBits hN1z hPHalf
  have hC0 := BitPoly.constVecIntBits hD hC0Val
  have hDz := BitPoly.unaryToIntBits hD
  have hR0 := BitPoly.intMulBits hDz hNz
  have hDiag := BitPoly.intMulBits (BitPoly.intMulBits hR0 hR0) hPz
  have hA0 := BitPoly.diagMatIntBits hD hDiag
  have hV0 := BitPoly.fstBits (BitPoly.evalPhiAndSubgradZBits hD hSt hC0 hP)
  exact (BitPoly.pack2 (BitPoly.const [])
    (BitPoly.pack2 (BitPoly.pack2 hC0 hA0) (BitPoly.pack2 hC0 hV0))).of_eq fun _ => rfl

theorem ellipInitZBits_eq {N d D : ℕ} (zst : ZCompressedState N d D) {P : ℕ} (hP : 0 < P) :
    ellipInitZBits (unaryConst d) (natToBin N) (natToBin P) (encodeZState zst) =
      encodeEllipStateZ (ellipInitZ zst P) := by
  unfold ellipInitZBits ellipInitZ encodeEllipStateZ
  dsimp only
  have hN_enc : (false :: natToBin N) = encZ (N : ℤ) := rfl
  have hP_enc : (false :: natToBin P) = encZ (P : ℤ) := rfl
  rw [hN_enc, hP_enc, intAddBits_eq, intFloorDivPosBits_eq (P : ℤ) 2 (by norm_num)]
  have hN1 : (N : ℤ) + 1 = ((N + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hP2 : (P : ℤ) / (2 : ℕ) = ((P / 2 : ℕ) : ℤ) := (Int.natCast_ediv P 2).symm
  rw [hN1, hP2, intMulBits_eq, constVecIntBits_eq, unaryToIntBits_eq,
    intMulBits_eq, intMulBits_eq, intMulBits_eq, diagMatIntBits_eq,
    evalPhiAndSubgradZBits_eq zst _ hP, fstBits_pack2]
  rfl

/-- Bit-level `ellipMinStepZ`. -/
def ellipMinStepZBits (encD_u encN_bin encP_bin encQ_bin encZSt encState : List Bool) : List Bool :=
  let encDone := fstBits encState
  let encBody := sndBits encState
  let encCA := fstBits encBody
  let encBest := sndBits encBody
  let encC := fstBits encCA
  let encA := sndBits encCA
  let encVB := sndBits encBest
  let sepRes := boxSepOracleZBits encN_bin encD_u encP_bin encC
  let sepTag := fstBits sepRes
  let sepG := sndBits sepRes
  let sepCA' := ellipsoidStepRoundedZBits encD_u encP_bin (natToBin 1) encC encA sepG
  let stateSep := pack2 [] (pack2 sepCA' encBest)
  let evalRes := evalPhiAndSubgradZBits encD_u encZSt encC encP_bin
  let encVal := fstBits evalRes
  let encG := sndBits evalRes
  let isBetter := intSubBits encVal encVB
  let encBest1 := bitIf isBetter (pack2 encC encVal) encBest
  let gZero := vecIntAllZeroBits encD_u encG
  let stateDone := pack2 [true] (pack2 encCA encBest1)
  let stepCA' := ellipsoidStepRoundedZBits encD_u encP_bin encQ_bin encC encA encG
  let stateCont := pack2 [] (pack2 stepCA' encBest1)
  let stateInBox := bitIf gZero stateDone stateCont
  bitIf encDone encState (bitIf sepTag stateSep stateInBox)

theorem BitPoly.ellipMinStepZBits {m : ℕ}
    {encD encN encP encQ encZSt encState : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hN : BitPoly encN) (hP : BitPoly encP) (hQ : BitPoly encQ)
    (hSt : BitPoly encZSt) (hS : BitPoly encState) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipMinStepZBits
      (encD v) (encN v) (encP v) (encQ v) (encZSt v) (encState v)) := by
  have hDone := BitPoly.fstBits hS
  have hBody := BitPoly.sndBits hS
  have hCA := BitPoly.fstBits hBody
  have hBest := BitPoly.sndBits hBody
  have hC := BitPoly.fstBits hCA
  have hA := BitPoly.sndBits hCA
  have hVB := BitPoly.sndBits hBest
  have hSep := BitPoly.boxSepOracleZBits hN hD hP hC
  have hSepTag := BitPoly.fstBits hSep
  have hSepG := BitPoly.sndBits hSep
  have hSepCA' := BitPoly.ellipsoidStepRoundedZBits hD hP (BitPoly.const (natToBin 1)) hC hA hSepG
  have hStateSep := BitPoly.pack2 (BitPoly.const []) (BitPoly.pack2 hSepCA' hBest)
  have hEval := BitPoly.evalPhiAndSubgradZBits hD hSt hC hP
  have hVal := BitPoly.fstBits hEval
  have hG := BitPoly.sndBits hEval
  have hBetter := BitPoly.intSubBits hVal hVB
  have hBest1 := BitPoly.bitIf hBetter (BitPoly.pack2 hC hVal) hBest
  have hGZero := BitPoly.vecIntAllZeroBits hD hG
  have hStateDone := BitPoly.pack2 (BitPoly.const [true]) (BitPoly.pack2 hCA hBest1)
  have hStepCA' := BitPoly.ellipsoidStepRoundedZBits hD hP hQ hC hA hG
  have hStateCont := BitPoly.pack2 (BitPoly.const []) (BitPoly.pack2 hStepCA' hBest1)
  have hStateInBox := BitPoly.bitIf hGZero hStateDone hStateCont
  exact (BitPoly.bitIf hDone hS (BitPoly.bitIf hSepTag hStateSep hStateInBox)).of_eq fun _ => rfl

private theorem quad_pos_of_spd {d : ℕ} {P : ℕ} (hP : 0 < P)
    (ANum : Fin d → Fin d → ℤ)
    (hSPD : SymPosDef (Matrix.of fun i j => (ANum i j : ℚ) / (P : ℚ)))
    (gNum : Fin d → ℤ) (hg : ∃ i : Fin d, gNum i ≠ 0) :
    0 < (List.finRange d).foldl (fun acc i =>
      acc + gNum i * (List.finRange d).foldl (fun acc2 j => acc2 + ANum i j * gNum j) 0) 0 := by
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP
  set gQ : Fin d → ℚ := fun i => (gNum i : ℚ)
  have hgQ : gQ ≠ 0 := by
    intro h0; rcases hg with ⟨i, hi⟩
    have := congr_fun h0 i; simp only [gQ, Pi.zero_apply] at this
    exact hi (Int.cast_eq_zero.mp this)
  have hquad := hSPD.2 gQ hgQ
  have hfold_eq : (((List.finRange d).foldl (fun acc i =>
      acc + gNum i * (List.finRange d).foldl (fun acc2 j => acc2 + ANum i j * gNum j) 0) 0 : ℤ) : ℚ) / (P : ℚ) =
      dotProduct gQ ((Matrix.of fun i j => (ANum i j : ℚ) / (P : ℚ)).mulVec gQ) := by
    have hfold_gen : ∀ (f : Fin d → ℤ) (L : List (Fin d)) (acc : ℤ),
        L.foldl (fun a i => a + f i) acc = acc + (L.map f).sum := by
      intro f L; induction L with
      | nil => intro acc; simp
      | cons a as ih =>
        intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
    have hsum_fold : ∀ (f : Fin d → ℤ),
        (List.finRange d).foldl (fun acc i => acc + f i) 0 = ∑ i : Fin d, f i := fun f => by
      rw [hfold_gen, zero_add, Fin.sum_univ_def]
    rw [hsum_fold]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, gQ]
    rw [Int.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    rw [hsum_fold, Int.cast_mul, Int.cast_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [Int.cast_mul]; ring
  have hq_pos : (0 : ℚ) < (((List.finRange d).foldl (fun acc i =>
      acc + gNum i * (List.finRange d).foldl (fun acc2 j => acc2 + ANum i j * gNum j) 0) 0 : ℤ) : ℚ) := by
    have hmul := mul_pos hquad hP_q
    rw [← hfold_eq, div_mul_cancel₀ _ (ne_of_gt hP_q)] at hmul
    exact hmul
  exact Int.cast_pos.mp hq_pos

theorem ellipMinStepZBits_eq {N d D : ℕ} (hd : 2 ≤ d) (zst : ZCompressedState N d D)
    {P Q_denom : ℕ} (hP : 0 < P) (hQ : 0 < Q_denom) (s : EllipStateZ d)
    (hSPD : s.done = false → SymPosDef (Matrix.of fun i j => (s.ANum i j : ℚ) / (P : ℚ))) :
    ellipMinStepZBits (unaryConst d) (natToBin N) (natToBin P) (natToBin Q_denom)
      (encodeZState zst) (encodeEllipStateZ s) =
      encodeEllipStateZ (ellipMinStepZ zst P Q_denom s) := by
  unfold ellipMinStepZBits ellipMinStepZ encodeEllipStateZ
  dsimp only
  simp only [fstBits_pack2, sndBits_pack2]
  cases hdone : s.done
  · simp only [Bool.false_eq_true, ↓reduceIte, bitIf_nil]
    have hbox := boxSepOracleZBits_eq N P s.cNum
    dsimp only at hbox
    cases hsep : boxSepOracleZ N P s.cNum with
    | some g =>
      rw [hsep] at hbox
      dsimp only
      rw [hbox.1, hbox.2]
      simp only [bitIf]
      have hg_nz : ∃ i : Fin d, g i ≠ 0 := by
        unfold boxSepOracleZ at hsep
        cases hf : List.find? (fun i => decide (s.cNum i < (P : ℤ) ∨ (N : ℤ) * (P : ℤ) < s.cNum i)) (List.finRange d) with
        | none => rw [hf] at hsep; cases hsep
        | some i =>
          rw [hf] at hsep; dsimp only at hsep
          split_ifs at hsep <;> (cases hsep; exact ⟨i, by simp⟩)
      have hq_pos := quad_pos_of_spd hP s.ANum (hSPD hdone) g hg_nz
      rw [ellipsoidStepRoundedZBits_eq hd P 1 hP (by norm_num) s.cNum s.ANum g hq_pos]
      rfl
    | none =>
      rw [hsep] at hbox
      dsimp only
      rw [hbox]
      simp only [bitIf_nil]
      rw [evalPhiAndSubgradZBits_eq zst s.cNum hP]
      simp only [fstBits_pack2, sndBits_pack2]
      set val := (evalPhiAndSubgradZ zst s.cNum P).1
      set g := (evalPhiAndSubgradZ zst s.cNum P).2
      rw [intSubBits_eq]
      have hbest_eq : bitIf (encZ (val - s.vBestNum))
          (pack2 (encodeVecInt s.cNum) (encZ val))
          (pack2 (encodeVecInt s.uBestNum) (encZ s.vBestNum)) =
          pack2 (encodeVecInt (if val < s.vBestNum then s.cNum else s.uBestNum))
            (encZ (if val < s.vBestNum then val else s.vBestNum)) := by
        change bitIf (decide (val - s.vBestNum < 0) :: natToBin (val - s.vBestNum).natAbs) _ _ = _
        by_cases hlt : val < s.vBestNum
        · have hsub : val - s.vBestNum < 0 := by omega
          simp [hlt, hsub, bitIf]
        · have hsub : ¬ (val - s.vBestNum < 0) := by omega
          simp [hlt, hsub, bitIf]
      rw [hbest_eq, vecIntAllZeroBits_eq g]
      by_cases hall : ∀ i : Fin d, g i = 0
      · have htrue : (if ∀ i : Fin d, g i = 0 then [true] else []) = [true] := if_pos hall
        rw [htrue]
        have hrhs : (if ∀ i : Fin d, (evalPhiAndSubgradZ zst s.cNum P).2 i = 0 then
            ({ done := true, cNum := s.cNum, ANum := s.ANum,
               uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
               vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 } : EllipStateZ d)
          else
            { done := false,
              cNum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).1,
              ANum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).2,
              uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
              vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 }) =
            { done := true, cNum := s.cNum, ANum := s.ANum,
              uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
              vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 } := if_pos hall
        rw [hrhs]
        by_cases hlt : val < s.vBestNum <;> simp [hlt, bitIf]
      · have hfalse : (if ∀ i : Fin d, g i = 0 then [true] else []) = [] := if_neg hall
        rw [hfalse, bitIf_nil]
        have hrhs : (if ∀ i : Fin d, (evalPhiAndSubgradZ zst s.cNum P).2 i = 0 then
            ({ done := true, cNum := s.cNum, ANum := s.ANum,
               uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
               vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 } : EllipStateZ d)
          else
            { done := false,
              cNum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).1,
              ANum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).2,
              uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
              vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 }) =
            { done := false,
              cNum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).1,
              ANum := (ellipsoidStepRoundedZ P Q_denom s.cNum s.ANum g).2,
              uBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1,
              vBestNum := (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2 } := if_neg hall
        rw [hrhs]
        have hg_nz : ∃ i : Fin d, g i ≠ 0 := by
          by_contra h; exact hall (fun i => by by_contra hi; exact h ⟨i, hi⟩)
        have hq_pos := quad_pos_of_spd hP s.ANum (hSPD hdone) g hg_nz
        have hstep := ellipsoidStepRoundedZBits_eq hd P Q_denom hP hQ s.cNum s.ANum g hq_pos
        rw [hstep]
        by_cases hlt : val < s.vBestNum <;> simp [hlt]
  · simp only [hdone, ↓reduceIte, bitIf]

/-- Bit-level `ellipsoidMinimizeRoundedZ`. Returns `encodeVecInt uBestNum`. -/
def ellipsoidMinimizeRoundedZBits (encD_u encN_bin encQ_bin encSteps_u encPrec_u encZSt : List Bool) : List Bool :=
  let encP_bin := twoPowBinBits encPrec_u
  let initS := ellipInitZBits encD_u encN_bin encP_bin encZSt
  let d1 := encD_u ++ [true]
  let bd := pad1024 (unaryMulBits (unaryMulBits (unaryMulBits d1 d1) d1)
    (pad1024 (d1 ++ encN_bin ++ encQ_bin ++ encSteps_u ++ encPrec_u ++ encZSt)))
  let finalS := clampedLoop bd (fun _ st => ellipMinStepZBits encD_u encN_bin encP_bin encQ_bin encZSt st) initS encSteps_u
  fstBits (sndBits (sndBits finalS))

theorem BitPoly.ellipsoidMinimizeRoundedZBits {m : ℕ}
    {encD encN encQ encSteps encPrec encZSt : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hN : BitPoly encN) (hQ : BitPoly encQ)
    (hSteps : BitPoly encSteps) (hPrec : BitPoly encPrec) (hSt : BitPoly encZSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidMinimizeRoundedZBits
      (encD v) (encN v) (encQ v) (encSteps v) (encPrec v) (encZSt v)) := by
  have hP := BitPoly.twoPowBinBits hPrec
  have hInit := BitPoly.ellipInitZBits hD hN hP hSt
  have hD1 := BitPoly.append hD (BitPoly.const [true])
  have hbd := BitPoly.pad1024 (BitPoly.unaryMulBits (BitPoly.unaryMulBits (BitPoly.unaryMulBits hD1 hD1) hD1)
    (BitPoly.pad1024 (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hD1 hN) hQ) hSteps) hPrec) hSt)))
  have hD2 : BitPoly (fun w : Fin (m + 2) → List Bool => encD (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hD (fun i => BitPoly.proj i.succ.succ)
  have hN2 : BitPoly (fun w : Fin (m + 2) → List Bool => encN (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hN (fun i => BitPoly.proj i.succ.succ)
  have hP2 : BitPoly (fun w : Fin (m + 2) → List Bool => BitPolyFearnleyEllipsoid.twoPowBinBits (encPrec (Fin.tail (Fin.tail w)))) :=
    BitPoly.comp hP (fun i => BitPoly.proj i.succ.succ)
  have hQ2 : BitPoly (fun w : Fin (m + 2) → List Bool => encQ (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hQ (fun i => BitPoly.proj i.succ.succ)
  have hSt2 : BitPoly (fun w : Fin (m + 2) → List Bool => encZSt (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hSt (fun i => BitPoly.proj i.succ.succ)
  have hLoop := BitPoly.clampedLoop hbd hSteps hInit
    (BitPoly.ellipMinStepZBits hD2 hN2 hP2 hQ2 hSt2 (BitPoly.proj (1 : Fin (m + 2))))
  exact (BitPoly.fstBits (BitPoly.sndBits (BitPoly.sndBits hLoop))).of_eq fun _ => rfl


private theorem sndBits_length_le (x : List Bool) : (sndBits x).length ≤ x.length := by
  unfold sndBits unframeRest
  exact le_trans (by simp) (decodePrefixNatRest_length_le x)

private theorem framedFoldBits_length_le (bd : List Bool) (step : List Bool → List Bool → List Bool)
    (init xs : List Bool) :
    (framedFoldBits bd step init xs).length ≤ bd.length := by
  unfold framedFoldBits
  cases xs with
  | nil =>
    simp only [clampedLoop]
    exact le_trans (sndBits_length_le _) (List.length_take_le _ _)
  | cons b bs =>
    rw [clampedLoop_cons]
    exact le_trans (sndBits_length_le _) (List.length_take_le _ _)

private theorem stripTrailingFalse_length_le (l : List Bool) :
    (stripTrailingFalse l).length ≤ l.length := by
  unfold stripTrailingFalse
  rw [List.length_reverse]
  exact le_trans (dropLeadingFalse_length_le l.reverse) (by simp)

private theorem intAddBits_length_le (x y : List Bool) :
    (intAddBits x y).length ≤ x.length + y.length + 3 := by
  unfold intAddBits; dsimp only
  set w := x ++ y
  have hnorm : ∀ (z : List Bool), (normIntBits z).length ≤ z.length + 1 := by
    intro z; unfold normIntBits; dsimp only
    have hs := stripTrailingFalse_length_le z.tail
    cases h : stripTrailingFalse z.tail with
    | nil => simp
    | cons b bs =>
      rw [h] at hs
      cases z with
      | nil => simp at hs
      | cons z0 zs => simp only [List.length_cons, List.tail_cons] at hs ⊢; cases z0 <;> simp <;> omega
  have hbitIf : ∀ (c a b : List Bool), (bitIf c a b).length ≤ max a.length b.length := by
    intro c a b; unfold bitIf; cases c with
    | nil => exact le_max_right _ _
    | cons c0 cs => cases c0 <;> [exact le_max_right _ _; exact le_max_left _ _]
  have hadd := addBits_length w x.tail y.tail
  have hsub1 := subBits_length w x.tail y.tail
  have hsub2 := subBits_length w y.tail x.tail
  have hdiff : (bitIf (leBits w y.tail x.tail) (subBits w x.tail y.tail) (subBits w y.tail x.tail)).length ≤ w.length := by
    have := hbitIf (leBits w y.tail x.tail) (subBits w x.tail y.tail) (subBits w y.tail x.tail)
    rw [hsub1, hsub2, max_self] at this; exact this
  set sameSign := boolOr (boolAnd (headTrue x) (headTrue y)) (boolAnd (boolNot (headTrue x)) (boolNot (headTrue y)))
  set resMag := bitIf sameSign
    (addBits w x.tail y.tail)
    (bitIf (leBits w y.tail x.tail) (subBits w x.tail y.tail) (subBits w y.tail x.tail))
  have hmag : resMag.length ≤ w.length + 1 := by
    have h := hbitIf sameSign (addBits w x.tail y.tail)
      (bitIf (leBits w y.tail x.tail) (subBits w x.tail y.tail) (subBits w y.tail x.tail))
    change resMag.length ≤ _ at h
    rw [hadd] at h; omega
  set resSign := bitIf sameSign (headTrue x) (bitIf (leBits w y.tail x.tail) (headTrue x) (headTrue y))
  have h1 := hnorm (bitIf resSign (true :: resMag) (false :: resMag))
  have h2 := hbitIf resSign (true :: resMag) (false :: resMag)
  simp only [List.length_cons, max_self] at h2
  have hw : w.length = x.length + y.length := List.length_append
  omega

private theorem evalPhiZVal_encZ_length_le {N d D : ℕ} (zst : ZCompressedState N d D)
    (uNum : Fin d → ℤ) {Du : ℕ} (hDu : 0 < Du) :
    (encZ (evalPhiZVal zst uNum Du)).length ≤
      2 * (pad1024 (encodeZState zst ++ encodeVecInt uNum ++ natToBin Du)).length + 10 := by
  rw [← evalPhiZValBits_eq zst uNum hDu]
  unfold evalPhiZValBits; dsimp only
  set bd := pad1024 (encodeZState zst ++ encodeVecInt uNum ++ natToBin Du)
  have h1 := framedFoldBits_length_le bd
    (fun acc b => intAddBits acc (evalDefBucketValBits (encodeVecInt uNum) (natToBin Du) b))
    (encZ 0) (fstBits (encodeZState zst))
  have h2 := framedFoldBits_length_le bd
    (fun acc b => intAddBits acc (evalDynBucketValBits (encodeVecInt uNum) (natToBin Du) b))
    (encZ 0) (sndBits (encodeZState zst))
  have hadd := intAddBits_length_le
    (framedFoldBits bd (fun acc b => intAddBits acc (evalDefBucketValBits (encodeVecInt uNum) (natToBin Du) b))
      (encZ 0) (fstBits (encodeZState zst)))
    (framedFoldBits bd (fun acc b => intAddBits acc (evalDynBucketValBits (encodeVecInt uNum) (natToBin Du) b))
      (encZ 0) (sndBits (encodeZState zst)))
  omega

private theorem ellipLoopZ_succ_right {N d D : ℕ} (zst : ZCompressedState N d D) (P Q_denom : ℕ) :
    ∀ (k : ℕ) (s : EllipStateZ d),
      ellipLoopZ zst P Q_denom (k + 1) s = ellipMinStepZ zst P Q_denom (ellipLoopZ zst P Q_denom k s)
  | 0, _ => rfl
  | k + 1, s => ellipLoopZ_succ_right zst P Q_denom k (ellipMinStepZ zst P Q_denom s)

private theorem ellipLoopZ_invariants {N d D : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (zst : ZCompressedState N d D) {Q_denom prec : ℕ} (hQ : 0 < Q_denom) (hprec : 1 ≤ prec) :
    let P : ℕ := 2 ^ prec
    ∀ (k : ℕ),
      let s := ellipLoopZ zst P Q_denom k (ellipInitZ zst P)
      let B : ℕ := (16 * d) ^ k * ((d * N) ^ 2 + 1)
      (s.done = false → SymPosDef (Matrix.of fun i j => (s.ANum i j : ℚ) / (P : ℚ))) ∧
      (∀ i j : Fin d, (s.ANum i j).natAbs ≤ B * P) ∧
      (∀ i : Fin d, (s.cNum i).natAbs ≤ B * P) ∧
      (∀ i : Fin d, (s.uBestNum i).natAbs ≤ B * P) ∧
      ((encZ s.vBestNum).length ≤
        2 * (pad1024 (encodeZState zst ++ encodeVecInt s.uBestNum ++ natToBin P)).length + 10) := by
  dsimp only
  set P : ℕ := 2 ^ prec
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
  have hQ_q : (0 : ℚ) < (Q_denom : ℚ) := Nat.cast_pos.mpr hQ
  intro k
  induction k with
  | zero =>
    dsimp only [ellipLoopZ, ellipInitZ]
    have hP2_le : P / 2 ≤ P := Nat.div_le_self P 2
    have hN_le_dN2 : N + 1 ≤ (d * N) ^ 2 + 1 := by
      have hdN : N ≤ d * N := Nat.le_mul_of_pos_left N (by omega)
      have hsq : d * N ≤ (d * N) * (d * N) := Nat.le_mul_self (d * N)
      rw [sq]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _
      set R0 : ℚ := (d : ℚ) * (N : ℚ)
      have hR0_pos : 0 < R0 := by positivity
      have hmat : (Matrix.of fun i j : Fin d =>
          ((if i = j then (d : ℤ) * (N : ℤ) * ((d : ℤ) * (N : ℤ)) * (P : ℤ) else 0 : ℤ) : ℚ) / (P : ℚ)) =
          (R0 * R0) • (1 : Matrix (Fin d) (Fin d) ℚ) := by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast, R0]
          field_simp [ne_of_gt hP_q]
        · simp [hij]
      rw [hmat]
      refine ⟨?_, ?_⟩
      · simp [Matrix.transpose_smul, Matrix.transpose_one]
      · intro v hv
        have hmv : ((R0 * R0) • (1 : Matrix (Fin d) (Fin d) ℚ)).mulVec v = (R0 * R0) • v := by
          funext i
          simp [Matrix.mulVec, dotProduct, Matrix.one_apply, mul_assoc]
        rw [hmv, dotProduct_smul, smul_eq_mul]
        have hvv : 0 < dotProduct v v := by
          have hne : ∃ i : Fin d, v i ≠ 0 := by
            by_contra h; apply hv; funext i; by_contra hi; exact h ⟨i, hi⟩
          rcases hne with ⟨i0, hi0⟩
          have hsum_ge : v i0 * v i0 ≤ ∑ i : Fin d, v i * v i :=
            Finset.single_le_sum (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ i0)
          have hpos : 0 < v i0 * v i0 := mul_self_pos.mpr hi0
          simpa [dotProduct] using lt_of_lt_of_le hpos hsum_ge
        exact mul_pos (mul_pos hR0_pos hR0_pos) hvv
    · intro i j
      simp only [pow_zero, one_mul]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        have hcast : ((d : ℤ) * (N : ℤ) * ((d : ℤ) * (N : ℤ)) * (P : ℤ)) = (((d * N) ^ 2 * P : ℕ) : ℤ) := by
          push_cast; ring
        rw [hcast, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right P (Nat.le_succ _)
      · simp [hij]
    · intro i
      simp only [pow_zero, one_mul]
      have hcast : (((N + 1 : ℕ) : ℤ) * ((P / 2 : ℕ) : ℤ)) = (((N + 1) * (P / 2) : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, Int.natAbs_natCast]
      exact le_trans (Nat.mul_le_mul_left _ hP2_le) (Nat.mul_le_mul_right P hN_le_dN2)
    · intro i
      simp only [pow_zero, one_mul]
      have hcast : (((N + 1 : ℕ) : ℤ) * ((P / 2 : ℕ) : ℤ)) = (((N + 1) * (P / 2) : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast, Int.natAbs_natCast]
      exact le_trans (Nat.mul_le_mul_left _ hP2_le) (Nat.mul_le_mul_right P hN_le_dN2)
    · exact evalPhiZVal_encZ_length_le zst _ hP_pos
  | succ k ih =>
    rcases ih with ⟨hSPD, hA_bd, hc_bd, huB_bd, hvB_bd⟩
    rw [ellipLoopZ_succ_right]
    set s := ellipLoopZ zst P Q_denom k (ellipInitZ zst P)
    set Bk : ℕ := (16 * d) ^ k * ((d * N) ^ 2 + 1)
    set Bk1 : ℕ := (16 * d) ^ (k + 1) * ((d * N) ^ 2 + 1)
    have hBk_ge1 : 1 ≤ Bk := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.succ_pos _)
    have hBk_le : Bk ≤ Bk1 := by
      have h1 : Bk1 = 16 * d * Bk := by simp only [Bk, Bk1, pow_succ]; ring
      rw [h1]; exact Nat.le_mul_of_pos_left Bk (by omega)
    have hBk1_eq : Bk1 = 16 * d * Bk := by simp only [Bk, Bk1, pow_succ]; ring
    have hstep_bounds : ∀ (Dg : ℕ) (hDg : 0 < Dg) (g : Fin d → ℤ) (hg : ∃ i, g i ≠ 0),
        s.done = false →
        let res := ellipsoidStepRoundedZ P Dg s.cNum s.ANum g
        SymPosDef (Matrix.of fun i j => (res.2 i j : ℚ) / (P : ℚ)) ∧
        (∀ i j : Fin d, (res.2 i j).natAbs ≤ Bk1 * P) ∧
        (∀ i : Fin d, (res.1 i).natAbs ≤ Bk1 * P) := by
      intro Dg hDg g hg hdone
      have hspd_s := hSPD hdone
      set cQ : Fin d → ℚ := fun i => (s.cNum i : ℚ) / (P : ℚ)
      set AQ : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun i j => (s.ANum i j : ℚ) / (P : ℚ)
      set gQ : Fin d → ℚ := fun i => (g i : ℚ) / (Dg : ℚ)
      have hDg_q : (0 : ℚ) < (Dg : ℚ) := Nat.cast_pos.mpr hDg
      have hgQ : gQ ≠ 0 := by
        intro h0; rcases hg with ⟨i, hi⟩
        have := congr_fun h0 i; simp only [gQ, Pi.zero_apply, div_eq_zero_iff] at this
        rcases this with h1 | h2
        · exact hi (Int.cast_eq_zero.mp h1)
        · exact ne_of_gt hDg_q h2
      have hq_pos := quad_pos_of_spd hP_pos s.ANum hspd_s g hg
      have heq := ellipsoidStepRoundedZ_eq hd prec Dg hDg s.cNum s.ANum g hq_pos
      have hspd_new := ellipsoidStepRounded_spd hd prec cQ AQ hspd_s gQ hgQ
      have hAM : ∀ i j : Fin d, |AQ i j| ≤ (Bk : ℚ) := by
        intro i j
        simp only [AQ, Matrix.of_apply, abs_div, abs_of_pos hP_q]
        rw [div_le_iff₀ hP_q]
        have h1 : |(s.ANum i j : ℚ)| = ((s.ANum i j).natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h1]
        exact_mod_cast hA_bd i j
      have hbd := ellipsoidStepRounded_entry_bound hd prec cQ AQ hspd_s gQ hgQ (Bk : ℚ)
        (by exact_mod_cast hBk_ge1) hAM
      have hcM : ∀ i : Fin d, |cQ i| ≤ (Bk : ℚ) := by
        intro i
        simp only [cQ, abs_div, abs_of_pos hP_q]
        rw [div_le_iff₀ hP_q]
        have h1 : |(s.cNum i : ℚ)| = ((s.cNum i).natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h1]
        exact_mod_cast hc_bd i
      refine ⟨?_, ?_, ?_⟩
      · have hmat : (Matrix.of fun i j => ((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).2 i j : ℚ) / (P : ℚ)) =
            (ellipsoidStepRounded prec cQ AQ gQ).2 := by
          ext i j; simp only [Matrix.of_apply]; exact (heq.2 i j).symm
        rw [hmat]; exact hspd_new
      · intro i j
        have h1 := hbd.1 i j
        rw [heq.2 i j, abs_div, abs_of_pos hP_q, div_le_iff₀ hP_q] at h1
        have h2 : |((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).2 i j : ℚ)| =
            (((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).2 i j).natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h2] at h1
        have h3 : 9 * (Bk : ℚ) + (d : ℚ) + 1 ≤ (Bk1 : ℚ) := by
          have hnat : 9 * Bk + d + 1 ≤ Bk1 := by
            rw [hBk1_eq]
            have h1 : 16 * d * Bk = 10 * d * Bk + 6 * d * Bk := by ring
            have h2 : 9 * Bk ≤ 10 * d * Bk := Nat.mul_le_mul_right Bk (by omega)
            have h3 : d + 1 ≤ 6 * d * Bk := by
              have : 6 * d ≤ 6 * d * Bk := Nat.le_mul_of_pos_right _ hBk_ge1
              omega
            omega
          exact_mod_cast hnat
        have h4 : (((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).2 i j).natAbs : ℚ) ≤ (Bk1 : ℚ) * (P : ℚ) :=
          le_trans h1 (mul_le_mul_of_nonneg_right h3 (le_of_lt hP_q))
        exact_mod_cast h4
      · intro i
        have h1 := hbd.2 i
        rw [heq.1 i, abs_div, abs_of_pos hP_q, div_le_iff₀ hP_q] at h1
        have h2 : |((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).1 i : ℚ)| =
            (((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).1 i).natAbs : ℚ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        rw [h2] at h1
        have h3 : |cQ i| + (Bk : ℚ) + 2 ≤ (Bk1 : ℚ) := by
          have hci := hcM i
          have hnat : Bk + Bk + 2 ≤ Bk1 := by
            rw [hBk1_eq]
            have h1 : 4 * Bk ≤ 16 * d * Bk := Nat.mul_le_mul_right Bk (by omega)
            omega
          have hnatq : (Bk : ℚ) + (Bk : ℚ) + 2 ≤ (Bk1 : ℚ) := by exact_mod_cast hnat
          linarith
        have h4 : (((ellipsoidStepRoundedZ P Dg s.cNum s.ANum g).1 i).natAbs : ℚ) ≤ (Bk1 : ℚ) * (P : ℚ) :=
          le_trans h1 (mul_le_mul_of_nonneg_right h3 (le_of_lt hP_q))
        exact_mod_cast h4
    unfold ellipMinStepZ
    cases hdone : s.done
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hsep : boxSepOracleZ N P s.cNum with
      | some g =>
        dsimp only
        have hg_nz : ∃ i : Fin d, g i ≠ 0 := by
          unfold boxSepOracleZ at hsep
          cases hf : List.find? (fun i => decide (s.cNum i < (P : ℤ) ∨ (N : ℤ) * (P : ℤ) < s.cNum i)) (List.finRange d) with
          | none => rw [hf] at hsep; cases hsep
          | some i =>
            rw [hf] at hsep; dsimp only at hsep
            split_ifs at hsep <;> (cases hsep; exact ⟨i, by simp⟩)
        rcases hstep_bounds 1 (by norm_num) g hg_nz hdone with ⟨h1, h2, h3⟩
        exact ⟨fun _ => h1, h2, h3, fun i => le_trans (huB_bd i) (Nat.mul_le_mul_right P hBk_le), hvB_bd⟩
      | none =>
        dsimp only
        set val := (evalPhiAndSubgradZ zst s.cNum P).1
        set g := (evalPhiAndSubgradZ zst s.cNum P).2
        have hbest_u : ∀ i, ((if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1 i).natAbs ≤ Bk1 * P := by
          intro i; by_cases hlt : val < s.vBestNum
          · simp only [hlt, ↓reduceIte]; exact le_trans (hc_bd i) (Nat.mul_le_mul_right P hBk_le)
          · simp only [hlt, ↓reduceIte]; exact le_trans (huB_bd i) (Nat.mul_le_mul_right P hBk_le)
        have hbest_v : (encZ (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).2).length ≤
            2 * (pad1024 (encodeZState zst ++ encodeVecInt (if val < s.vBestNum then (s.cNum, val) else (s.uBestNum, s.vBestNum)).1 ++ natToBin P)).length + 10 := by
          by_cases hlt : val < s.vBestNum
          · simp only [hlt, ↓reduceIte]; exact evalPhiZVal_encZ_length_le zst s.cNum hP_pos
          · simp only [hlt, ↓reduceIte]; exact hvB_bd
        by_cases hall : ∀ i : Fin d, g i = 0
        · rw [if_pos hall]
          exact ⟨(fun h => by cases h),
            fun i j => le_trans (hA_bd i j) (Nat.mul_le_mul_right P hBk_le),
            fun i => le_trans (hc_bd i) (Nat.mul_le_mul_right P hBk_le),
            hbest_u, hbest_v⟩
        · simp only [hall, ↓reduceIte]
          have hg_nz : ∃ i : Fin d, g i ≠ 0 := by
            by_contra h; exact hall (fun i => by by_contra hi; exact h ⟨i, hi⟩)
          rcases hstep_bounds Q_denom hQ g hg_nz hdone with ⟨h1, h2, h3⟩
          exact ⟨fun _ => h1, h2, h3, hbest_u, hbest_v⟩
    · simp only [↓reduceIte]
      exact ⟨(fun h => by rw [hdone] at h; cases h),
        fun i j => le_trans (hA_bd i j) (Nat.mul_le_mul_right P hBk_le),
        fun i => le_trans (hc_bd i) (Nat.mul_le_mul_right P hBk_le),
        fun i => le_trans (huB_bd i) (Nat.mul_le_mul_right P hBk_le),
        hvB_bd⟩

private theorem encodeVecInt_length_le_of_entry_le {d L : ℕ} (v : Fin d → ℤ)
    (hv : ∀ i : Fin d, (encZ (v i)).length ≤ L) :
    (encodeVecInt v).length ≤ d * (3 * L + 4) := by
  have haux : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => encZ (v i))).length ≤ M.length * (3 * L + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encZ (v a))
      have ha := hv a
      nlinarith
  simpa [encodeVecInt] using haux (List.finRange d)

private theorem encodeMatInt_length_le_of_entry_le {d L : ℕ} (A : Fin d → Fin d → ℤ)
    (hA : ∀ i j : Fin d, (encZ (A i j)).length ≤ L) :
    (encodeMatInt A).length ≤ d * (3 * (d * (3 * L + 4)) + 4) := by
  have haux : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun i => encodeVecInt (A i))).length ≤
        M.length * (3 * (d * (3 * L + 4)) + 4) := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hf := frame_length_le (encodeVecInt (A a))
      have hr := encodeVecInt_length_le_of_entry_le (A a) (hA a)
      nlinarith
  simpa [encodeMatInt] using haux (List.finRange d)

private theorem nat_lt_two_pow_natToBin_len (n : ℕ) : n < 2 ^ (natToBin n).length := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [natToBin]
    | succ m =>
      rw [natToBin, List.length_cons, pow_succ]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have h1 := ih ((m + 1) / 2) hdiv
      omega

private theorem encZ_len_of_natAbs_le_B_mul_P {d N k prec : ℕ} {z : ℤ}
    (hz : z.natAbs ≤ (16 * d) ^ k * ((d * N) ^ 2 + 1) * 2 ^ prec) :
    (encZ z).length ≤ k * (d + 4) + 2 * (d + (natToBin N).length) + prec + 4 := by
  have h16d : 16 * d ≤ 2 ^ (d + 4) := by
    have h1 : d < 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h16]; nlinarith
  have hdN : d * N < 2 ^ (d + (natToBin N).length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' Nat.lt_two_pow_self (nat_lt_two_pow_natToBin_len N)
  have hsq : (d * N) ^ 2 + 1 < 2 ^ (2 * (d + (natToBin N).length) + 1) := by
    have h1 : (d * N) ^ 2 < (2 ^ (d + (natToBin N).length)) ^ 2 := Nat.pow_lt_pow_left hdN (by norm_num)
    have h2 : (2 ^ (d + (natToBin N).length)) ^ 2 = 2 ^ (2 * (d + (natToBin N).length)) := by
      rw [← pow_mul, mul_comm]
    rw [h2] at h1
    have h3 : 2 ^ (2 * (d + (natToBin N).length) + 1) = 2 * 2 ^ (2 * (d + (natToBin N).length)) := by
      rw [pow_succ, mul_comm]
    have hpos : 1 ≤ 2 ^ (2 * (d + (natToBin N).length)) := Nat.one_le_two_pow
    omega
  have hpow : (16 * d) ^ k ≤ 2 ^ (k * (d + 4)) := by
    calc (16 * d) ^ k ≤ (2 ^ (d + 4)) ^ k := Nat.pow_le_pow_left h16d k
      _ = 2 ^ (k * (d + 4)) := by rw [← pow_mul, mul_comm]
  have hlt : z.natAbs < 2 ^ (k * (d + 4) + (2 * (d + (natToBin N).length) + 1) + prec) := by
    rw [pow_add, pow_add]
    have hpos : 0 < 2 ^ prec := Nat.pos_of_ne_zero (by positivity)
    have hmul1 : (16 * d) ^ k * ((d * N) ^ 2 + 1) < 2 ^ (k * (d + 4)) * 2 ^ (2 * (d + (natToBin N).length) + 1) := by
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hpow)
        (Nat.mul_lt_mul_of_pos_left hsq (Nat.pow_pos (by norm_num)))
    exact lt_of_le_of_lt hz (Nat.mul_lt_mul_of_pos_right hmul1 hpos)
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hlt
  omega

theorem ellipsoidMinimizeRoundedZBits_eq {N d D : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (zst : ZCompressedState N d D) {Q_denom steps prec : ℕ} (hQ : 0 < Q_denom) (hprec : 1 ≤ prec) :
    ellipsoidMinimizeRoundedZBits (unaryConst d) (natToBin N) (natToBin Q_denom)
      (unaryConst steps) (unaryConst prec) (encodeZState zst) =
      encodeVecInt (ellipsoidMinimizeRoundedZ zst Q_denom steps prec) := by
  unfold ellipsoidMinimizeRoundedZBits ellipsoidMinimizeRoundedZ
  dsimp only
  rw [twoPowBinBits_eq prec]
  set P : ℕ := 2 ^ prec
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  rw [ellipInitZBits_eq zst hP_pos]
  set d1 := unaryConst d ++ [true]
  set bd := pad1024 (unaryMulBits (unaryMulBits (unaryMulBits d1 d1) d1)
    (pad1024 (d1 ++ natToBin N ++ natToBin Q_denom ++ unaryConst steps ++ unaryConst prec ++ encodeZState zst)))
  have hd1 : d1 = unaryConst (d + 1) := by
    simp only [d1, unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  set S : ℕ := (d + 1) + (natToBin N).length + (natToBin Q_denom).length + steps + prec + (encodeZState zst).length + 1
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + 1) * (d + 1) * (1024 * S) + 1) := by
    rw [pad1024_length, unaryMulBits_length, unaryMulBits_length, unaryMulBits_length,
      hd1, unaryConst_length, pad1024_length]
    simp only [List.length_append, unaryConst_length, S]
  have hP_len : (natToBin P).length ≤ prec + 1 :=
    natToBin_length_le_of_lt_two_pow (by simp only [P, pow_succ]; omega)
  have hstate_le_bd : ∀ k ≤ steps,
      (encodeEllipStateZ (ellipLoopZ zst P Q_denom k (ellipInitZ zst P))).length ≤ bd.length := by
    intro k hk
    have hinv := ellipLoopZ_invariants hd hN zst hQ hprec k
    set s1 := ellipLoopZ zst P Q_denom k (ellipInitZ zst P)
    set L := k * (d + 4) + 2 * (d + (natToBin N).length) + prec + 4
    have hA_len : (encodeMatInt s1.ANum).length ≤ d * (3 * (d * (3 * L + 4)) + 4) :=
      encodeMatInt_length_le_of_entry_le s1.ANum (fun i j => encZ_len_of_natAbs_le_B_mul_P (hinv.2.1 i j))
    have hc_len : (encodeVecInt s1.cNum).length ≤ d * (3 * L + 4) :=
      encodeVecInt_length_le_of_entry_le s1.cNum (fun i => encZ_len_of_natAbs_le_B_mul_P (hinv.2.2.1 i))
    have huB_len : (encodeVecInt s1.uBestNum).length ≤ d * (3 * L + 4) :=
      encodeVecInt_length_le_of_entry_le s1.uBestNum (fun i => encZ_len_of_natAbs_le_B_mul_P (hinv.2.2.2.1 i))
    have hvB_len : (encZ s1.vBestNum).length ≤
        2048 * ((encodeZState zst).length + (encodeVecInt s1.uBestNum).length + (natToBin P).length + 1) + 10 := by
      have h := hinv.2.2.2.2
      rw [pad1024_length] at h
      simp only [List.length_append] at h
      calc (encZ s1.vBestNum).length
          ≤ 2 * (1024 * ((encodeZState zst).length + (encodeVecInt s1.uBestNum).length + (natToBin P).length + 1)) + 10 := h
        _ = 2048 * ((encodeZState zst).length + (encodeVecInt s1.uBestNum).length + (natToBin P).length + 1) + 10 := by ring
    have hpack2_len : ∀ (a b : List Bool), (pack2 a b).length ≤ 3 * a.length + b.length + 4 := by
      intro a b; unfold pack2; rw [List.length_append]; have := frame_length_le a; omega
    have hstate_len : (encodeEllipStateZ s1).length ≤
        9 * (encodeVecInt s1.cNum).length + 3 * (encodeMatInt s1.ANum).length +
        3 * (encodeVecInt s1.uBestNum).length + (encZ s1.vBestNum).length + 35 := by
      have haux : ∀ (a b c e f : List Bool), a.length ≤ 1 →
          (pack2 a (pack2 (pack2 b c) (pack2 e f))).length ≤
            9 * b.length + 3 * c.length + 3 * e.length + f.length + 35 := by
        intro a b c e f ha
        have h1 := hpack2_len a (pack2 (pack2 b c) (pack2 e f))
        have h2 := hpack2_len (pack2 b c) (pack2 e f)
        have h3 := hpack2_len b c
        have h4 := hpack2_len e f
        omega
      exact haux _ _ _ _ _ (by cases s1.done <;> simp)
    -- Clean explicit arithmetic bounds (zero heavy nlinarith)
    set M := (d + 1) * S
    set DM := (d + 1) * M
    set T := (d + 1) * DM
    have hS_ge1 : 1 ≤ S := by simp only [S]; omega
    have hS_ge_rest : d + (natToBin N).length + prec + 2 ≤ S := by simp only [S]; omega
    have hk_le_S : k ≤ S := by simp only [S]; omega
    have hL_le : L ≤ 6 * M := by
      have h1 : k * (d + 4) ≤ S * (3 * (d + 1)) := Nat.mul_le_mul hk_le_S (by omega)
      have h2 : 2 * (d + (natToBin N).length) + prec + 4 ≤ 3 * S := by omega
      have h3 : 3 * S ≤ 3 * M := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left S (by omega))
      have h1' : S * (3 * (d + 1)) = 3 * M := by simp only [M]; ring
      omega
    have hM_ge1 : 1 ≤ M := Nat.mul_pos (by omega) hS_ge1
    have hDM_ge1 : 1 ≤ DM := Nat.mul_pos (by omega) hM_ge1
    have h3L4 : 3 * L + 4 ≤ 22 * M := by omega
    have hvec_le : d * (3 * L + 4) ≤ 22 * DM := by
      calc d * (3 * L + 4) ≤ (d + 1) * (22 * M) := Nat.mul_le_mul (by omega) h3L4
        _ = 22 * DM := by simp only [DM]; ring
    have hmat_le : d * (3 * (d * (3 * L + 4)) + 4) ≤ 70 * T := by
      have hinner : 3 * (d * (3 * L + 4)) + 4 ≤ 70 * DM := by omega
      calc d * (3 * (d * (3 * L + 4)) + 4) ≤ (d + 1) * (70 * DM) := Nat.mul_le_mul (by omega) hinner
        _ = 70 * T := by simp only [T]; ring
    have hT_eq : T = (d + 1) * (d + 1) * (d + 1) * S := by simp only [T, DM, M]; ring
    have hS_le_T : S ≤ T := by
      rw [hT_eq]
      exact Nat.le_mul_of_pos_left S (by positivity)
    have hDM_le_T : DM ≤ T := Nat.le_mul_of_pos_left DM (by omega)
    have hT_ge1 : 1 ≤ T := le_trans hS_ge1 hS_le_T
    have hvB_le2 : (encZ s1.vBestNum).length ≤ 50000 * T := by
      have hpre : (encodeZState zst).length + (natToBin P).length + 1 ≤ S := by simp only [S]; omega
      omega
    have htot : (encodeEllipStateZ s1).length ≤ 100000 * T := by omega
    rw [hbd_len]
    have hbd_ge : 100000 * T ≤ 1024 * ((d + 1) * (d + 1) * (d + 1) * (1024 * S) + 1) := by
      have hrhs : 1024 * ((d + 1) * (d + 1) * (d + 1) * (1024 * S) + 1) = 1048576 * T + 1024 := by
        rw [hT_eq]; ring
      omega
    exact le_trans htot hbd_ge
  have hloop_eq : ∀ k ≤ steps,
      clampedLoop bd (fun _ st => ellipMinStepZBits (unaryConst d) (natToBin N) (natToBin P) (natToBin Q_denom)
        (encodeZState zst) st) (encodeEllipStateZ (ellipInitZ zst P)) (unaryConst k) =
        encodeEllipStateZ (ellipLoopZ zst P Q_denom k (ellipInitZ zst P)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [unaryConst, List.replicate_zero, clampedLoop, ellipLoopZ]
      exact List.take_of_length_le (hstate_le_bd 0 hk)
    | succ k ih =>
      intro hk
      have hk_le : k ≤ steps := Nat.le_of_succ_le hk
      have hcons : unaryConst (k + 1) = true :: unaryConst k := rfl
      rw [hcons, clampedLoop_cons, ih hk_le]
      have hinv_k := ellipLoopZ_invariants hd hN zst hQ hprec k
      rw [ellipMinStepZBits_eq hd zst hP_pos hQ _ hinv_k.1, ← ellipLoopZ_succ_right]
      exact List.take_of_length_le (hstate_le_bd (k + 1) hk)
  rw [hloop_eq steps (le_refl _)]
  unfold encodeEllipStateZ
  simp only [fstBits_pack2, sndBits_pack2]

/-! ## Section 3d: `BitPoly` Compilation of `bisect1DZ`, `bestRoundedGridZ`, and `ellipsoidBalOracleRoundedZ` -/

/-- Canonical encoding of a 1D bisection state `(done, lo, hi, res)`. -/
def encodeBisectState (st : Bool × ℤ × ℤ × ℤ) : List Bool :=
  pack2 (if st.1 then [true] else []) (pack3 (encZ st.2.1) (encZ st.2.2.1) (encZ st.2.2.2))

/-- One step of `bisect1DLoopZ` on encoded state. -/
def bisect1DStepZBits (encP_bin encZSt encSt : List Bool) : List Bool :=
  let done := fstBits encSt
  let body := sndBits encSt
  let lo := p3_1 body
  let hi := p3_2 body
  let mid := intFloorDivPosBits (intAddBits lo hi) (natToBin 2)
  let g0 := evalPhiZGradCoordBits encZSt (encodeFramedList [mid]) encP_bin []
  let isZero := intEqBits g0 (encZ 0)
  let isPos := intLtBits (encZ 0) g0
  let stDone := pack2 [true] (pack3 lo hi mid)
  let stLeft := pack2 [] (pack3 lo mid mid)
  let stRight := pack2 [] (pack3 mid hi mid)
  let nextSt := bitIf isZero stDone (bitIf isPos stLeft stRight)
  bitIf done encSt nextSt

theorem BitPoly.bisect1DStepZBits {m : ℕ} {encP encZSt encSt : (Fin m → List Bool) → List Bool}
    (hP : BitPoly encP) (hZ : BitPoly encZSt) (hS : BitPoly encSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.bisect1DStepZBits (encP v) (encZSt v) (encSt v)) := by
  have hdone := BitPoly.fstBits hS
  have hbody := BitPoly.sndBits hS
  have hlo := BitPoly.p3_1 hbody
  have hhi := BitPoly.p3_2 hbody
  have hmid := BitPoly.intFloorDivPosBits (BitPoly.intAddBits hlo hhi) (BitPoly.const (natToBin 2))
  have hvec : BitPoly (fun v => encodeFramedList [BitPolyFearnleyEllipsoid.intFloorDivPosBits (intAddBits (p3_1 (sndBits (encSt v))) (p3_2 (sndBits (encSt v)))) (natToBin 2)]) :=
    (BitPoly.append (BitPoly.frame hmid) (BitPoly.nil (m := m))).of_eq fun _ => by simp [encodeFramedList]
  have hg0 := BitPoly.evalPhiZGradCoordBits hZ hvec hP (BitPoly.nil (m := m))
  have hz := BitPoly.intEqBits hg0 (BitPoly.const (encZ 0))
  have hp := BitPoly.intLtBits (BitPoly.const (encZ 0)) hg0
  have hstDone := BitPoly.pack2 (BitPoly.const [true]) (BitPoly.pack3 hlo hhi hmid)
  have hstLeft := BitPoly.pack2 (BitPoly.nil (m := m)) (BitPoly.pack3 hlo hmid hmid)
  have hstRight := BitPoly.pack2 (BitPoly.nil (m := m)) (BitPoly.pack3 hmid hhi hmid)
  have hnext := BitPoly.bitIf hz hstDone (BitPoly.bitIf hp hstLeft hstRight)
  exact (BitPoly.bitIf hdone hS hnext).of_eq fun _ => by
    unfold BitPolyFearnleyEllipsoid.bisect1DStepZBits; rfl

/-- `BitPoly` compilation of `bisect1DZ`. -/
def bisect1DZBits (encN_bin encSteps_u encZSt : List Bool) : List Bool :=
  let encP := twoPowBinBits (encSteps_u ++ [true])
  let lo0 := false :: encP
  let hi0 := intMulBits (false :: encN_bin) (false :: encP)
  let init := pack2 [] (pack3 lo0 hi0 lo0)
  let bd := pad1024 (encN_bin ++ encSteps_u ++ encZSt)
  let finalSt := clampedLoop bd (fun _ st => bisect1DStepZBits encP encZSt st) init encSteps_u
  let body := sndBits finalSt
  let finalVal := bitIf (fstBits finalSt) (p3_3 body)
    (intFloorDivPosBits (intAddBits (p3_1 body) (p3_2 body)) (natToBin 2))
  encodeFramedList [finalVal]

theorem BitPoly.bisect1DZBits {m : ℕ} {encN encSteps encZSt : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hSteps : BitPoly encSteps) (hZ : BitPoly encZSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.bisect1DZBits (encN v) (encSteps v) (encZSt v)) := by
  have hP := BitPoly.twoPowBinBits (BitPoly.append hSteps (BitPoly.const [true]))
  have hlo0 := BitPoly.cons false hP
  have hhi0 := BitPoly.intMulBits (BitPoly.cons false hN) (BitPoly.cons false hP)
  have hinit := BitPoly.pack2 (BitPoly.nil (m := m)) (BitPoly.pack3 hlo0 hhi0 hlo0)
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hN hSteps) hZ)
  have hP2 : BitPoly (fun w : Fin (m + 2) → List Bool =>
      BitPolyFearnleyEllipsoid.twoPowBinBits (encSteps (Fin.tail (Fin.tail w)) ++ [true])) :=
    BitPoly.comp hP (fun i => BitPoly.proj i.succ.succ)
  have hZ2 : BitPoly (fun w : Fin (m + 2) → List Bool => encZSt (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hZ (fun i => BitPoly.proj i.succ.succ)
  have hloop := BitPoly.clampedLoop hbd hSteps hinit
    (BitPoly.bisect1DStepZBits hP2 hZ2 (BitPoly.proj (1 : Fin (m + 2))))
  have hbody := BitPoly.sndBits hloop
  have hval := BitPoly.bitIf (BitPoly.fstBits hloop) (BitPoly.p3_3 hbody)
    (BitPoly.intFloorDivPosBits (BitPoly.intAddBits (BitPoly.p3_1 hbody) (BitPoly.p3_2 hbody))
      (BitPoly.const (natToBin 2)))
  exact (BitPoly.append (BitPoly.frame hval) (BitPoly.nil (m := m))).of_eq fun _ => by
    simp [BitPolyFearnleyEllipsoid.bisect1DZBits, encodeFramedList]

private def bisect1DStepZ {N D : ℕ} (zst : ZCompressedState N 1 D) (P : ℕ)
    (st : Bool × ℤ × ℤ × ℤ) : Bool × ℤ × ℤ × ℤ :=
  if st.1 then st
  else
    let lo := st.2.1
    let hi := st.2.2.1
    let mid := (lo + hi) / 2
    let g0 := (evalPhiAndSubgradZ zst (fun _ => mid) P).2 0
    if g0 = 0 then (true, lo, hi, mid)
    else if 0 < g0 then (false, lo, mid, mid)
    else (false, mid, hi, mid)

private def bisect1DIterZ {N D : ℕ} (zst : ZCompressedState N 1 D) (P : ℕ) :
    ℕ → (Bool × ℤ × ℤ × ℤ) → (Bool × ℤ × ℤ × ℤ)
  | 0, st => st
  | k + 1, st => bisect1DStepZ zst P (bisect1DIterZ zst P k st)

private theorem bisect1DLoopZ_eq_iter {N D : ℕ} (zst : ZCompressedState N 1 D) (P : ℕ) :
    ∀ (k : ℕ) (st : Bool × ℤ × ℤ × ℤ),
      (bisect1DLoopZ zst P k st).2.2.2 =
        let s := bisect1DIterZ zst P k st
        if s.1 then s.2.2.2 else (s.2.1 + s.2.2.1) / 2 := by
  have hshift : ∀ (k : ℕ) (st : Bool × ℤ × ℤ × ℤ),
      bisect1DIterZ zst P (k + 1) st = bisect1DIterZ zst P k (bisect1DStepZ zst P st) := by
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      change bisect1DStepZ zst P (bisect1DIterZ zst P (k + 1) st) =
        bisect1DStepZ zst P (bisect1DIterZ zst P k (bisect1DStepZ zst P st))
      rw [ih]
  intro k; induction k with
  | zero =>
    rintro ⟨b, lo, hi, mid⟩; cases b <;> simp [bisect1DLoopZ, bisect1DIterZ]
  | succ k ih =>
    rintro ⟨b, lo, hi, mid⟩
    rw [hshift]
    unfold bisect1DLoopZ bisect1DStepZ
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hg0 : (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 = 0
      · simp only [hg0, ↓reduceIte]; exact ih _
      · simp only [hg0, ↓reduceIte]
        by_cases hgp : 0 < (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0
        · simp only [hgp, ↓reduceIte]; exact ih _
        · simp only [hgp, ↓reduceIte]; exact ih _
    · simp only [↓reduceIte]
      have hstay : ∀ m, bisect1DIterZ zst P m (true, lo, hi, mid) = (true, lo, hi, mid) := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm => simp only [bisect1DIterZ, ihm, bisect1DStepZ, ↓reduceIte]
      rw [hstay k]; simp

private theorem bisect1DStepZBits_eq {N D : ℕ} (zst : ZCompressedState N 1 D) {P : ℕ} (hP : 0 < P)
    (st : Bool × ℤ × ℤ × ℤ) :
    bisect1DStepZBits (natToBin P) (encodeZState zst) (encodeBisectState st) =
      encodeBisectState (bisect1DStepZ zst P st) := by
  rcases st with ⟨done, lo, hi, prevMid⟩
  unfold bisect1DStepZBits bisect1DStepZ encodeBisectState
  cases done
  · simp only [Bool.false_eq_true, ↓reduceIte, fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3,
      bitIf_nil, intAddBits_eq, intFloorDivPosBits_eq _ 2 (by norm_num), Nat.cast_ofNat]
    have hvec : encodeFramedList [encZ ((lo + hi) / 2)] = encodeVecInt (fun _ : Fin 1 => (lo + hi) / 2) := by
      unfold encodeVecInt; rfl
    have h0 : ([] : List Bool) = unaryConst (0 : Fin 1).val := rfl
    rw [hvec, h0, evalPhiZGradCoordBits_eq zst (fun _ : Fin 1 => (lo + hi) / 2) hP (0 : Fin 1)]
    have hgrad : evalPhiZGrad zst (fun _ : Fin 1 => (lo + hi) / 2) P 0 =
        (evalPhiAndSubgradZ zst (fun _ : Fin 1 => (lo + hi) / 2) P).2 0 := rfl
    rw [hgrad]
    simp only [intEqBits_eq, intLtBits_eq]
    by_cases hg0 : (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 = 0
    · simp [hg0, bitIf]
    · simp only [hg0, ↓reduceIte, bitIf_nil]
      by_cases hp : 0 < (evalPhiAndSubgradZ zst (fun _ => (lo + hi) / 2) P).2 0 <;> simp [hp, bitIf]
  · simp only [↓reduceIte, fstBits_pack2, bitIf_true]

theorem bisect1DZBits_eq {N D : ℕ} (hN : 1 ≤ N) (zst : ZCompressedState N 1 D) (steps : ℕ) :
    bisect1DZBits (natToBin N) (unaryConst steps) (encodeZState zst) =
      encodeVecInt (bisect1DZ zst steps) := by
  unfold bisect1DZBits bisect1DZ
  dsimp only
  have hsteps1 : unaryConst steps ++ [true] = unaryConst (steps + 1) := by
    simp only [unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
  rw [hsteps1, twoPowBinBits_eq (steps + 1)]
  set P : ℕ := 2 ^ (steps + 1)
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
  have hfalseP : false :: natToBin P = encZ (P : ℤ) := by
    change false :: natToBin P = BitPolyFearnleyPrim.encodeInt (P : ℤ)
    simp [BitPolyFearnleyPrim.encodeInt]
  have hfalseN : false :: natToBin N = encZ (N : ℤ) := by
    change false :: natToBin N = BitPolyFearnleyPrim.encodeInt (N : ℤ)
    simp [BitPolyFearnleyPrim.encodeInt]
  rw [hfalseP, hfalseN, intMulBits_eq]
  set initZ : Bool × ℤ × ℤ × ℤ := (false, (P : ℤ), (N : ℤ) * (P : ℤ), (P : ℤ))
  have hinit_eq : pack2 [] (pack3 (encZ (P : ℤ)) (encZ ((N : ℤ) * (P : ℤ))) (encZ (P : ℤ))) =
      encodeBisectState initZ := rfl
  rw [hinit_eq]
  set bd := pad1024 (natToBin N ++ unaryConst steps ++ encodeZState zst)
  have hiter_bd : ∀ k,
      let s := bisect1DIterZ zst P k initZ
      0 ≤ s.2.1 ∧ s.2.1 ≤ (N : ℤ) * (P : ℤ) ∧
      0 ≤ s.2.2.1 ∧ s.2.2.1 ≤ (N : ℤ) * (P : ℤ) ∧
      0 ≤ s.2.2.2 ∧ s.2.2.2 ≤ (N : ℤ) * (P : ℤ) := by
    intro k; induction k with
    | zero =>
      simp only [bisect1DIterZ, initZ]
      have h1 : (P : ℤ) ≤ (N : ℤ) * (P : ℤ) := by nlinarith
      omega
    | succ k ih =>
      rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
      simp only [bisect1DIterZ, bisect1DStepZ]
      split_ifs <;> (try dsimp only) <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have hst_len : ∀ k, (encodeBisectState (bisect1DIterZ zst P k initZ)).length ≤ bd.length := by
    intro k
    rcases hiter_bd k with ⟨h1, h2, h3, h4, h5, h6⟩
    have hNP_lt : ((N : ℤ) * (P : ℤ)).natAbs < 2 ^ ((natToBin N).length + (steps + 1)) := by
      have hcast : ((N : ℤ) * (P : ℤ)).natAbs = N * P := by
        rw [show (N : ℤ) * (P : ℤ) = ((N * P : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
      rw [hcast, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (nat_lt_two_pow_natToBin_len N) hP_pos
    have hlen_of : ∀ z : ℤ, 0 ≤ z → z ≤ (N : ℤ) * (P : ℤ) →
        (encZ z).length ≤ (natToBin N).length + steps + 2 := by
      intro z hz1 hz2
      have hna : z.natAbs ≤ ((N : ℤ) * (P : ℤ)).natAbs := by omega
      have hlt : z.natAbs < 2 ^ ((natToBin N).length + (steps + 1)) := lt_of_le_of_lt hna hNP_lt
      have := encZ_length_le_of_natAbs_lt_two_pow hlt
      omega
    set s := bisect1DIterZ zst P k initZ
    have hl1 := hlen_of s.2.1 h1 h2
    have hl2 := hlen_of s.2.2.1 h3 h4
    have hl3 := hlen_of s.2.2.2 h5 h6
    have hpack2_len : ∀ a b : List Bool, (pack2 a b).length ≤ 3 * a.length + b.length + 4 := by
      intro a b; unfold pack2; rw [List.length_append]; have := frame_length_le a; omega
    have haux : ∀ (a b c e : List Bool), a.length ≤ 1 →
        (pack2 a (pack3 b c e)).length ≤ 3 * b.length + 3 * c.length + e.length + 15 := by
      intro a b c e ha
      unfold pack3
      have p1 := hpack2_len a (pack2 b (pack2 c e))
      have p2 := hpack2_len b (pack2 c e)
      have p3 := hpack2_len c e
      omega
    have htot := haux (if s.1 then [true] else []) (encZ s.2.1) (encZ s.2.2.1) (encZ s.2.2.2)
      (by cases s.1 <;> simp)
    have hbd_len : bd.length = 1024 * ((natToBin N).length + steps + (encodeZState zst).length + 1) := by
      simp only [bd, pad1024_length, List.length_append, unaryConst_length]
    change (pack2 (if s.1 then [true] else []) (pack3 (encZ s.2.1) (encZ s.2.2.1) (encZ s.2.2.2))).length ≤ bd.length
    omega
  have hloop : ∀ k,
      clampedLoop bd (fun _ st => bisect1DStepZBits (natToBin P) (encodeZState zst) st)
        (encodeBisectState initZ) (unaryConst k) =
        encodeBisectState (bisect1DIterZ zst P k initZ) := by
    intro k; induction k with
    | zero =>
      simp only [unaryConst, List.replicate_zero, clampedLoop, bisect1DIterZ]
      exact List.take_of_length_le (hst_len 0)
    | succ k ih =>
      have hcons : unaryConst (k + 1) = true :: unaryConst k := rfl
      rw [hcons, clampedLoop_cons, ih, bisect1DStepZBits_eq zst hP_pos]
      exact List.take_of_length_le (hst_len (k + 1))
  rw [hloop steps]
  unfold encodeBisectState
  simp only [fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3, p3_3_pack3,
    intAddBits_eq, intFloorDivPosBits_eq _ 2 (by norm_num)]
  have hres := bisect1DLoopZ_eq_iter zst P steps initZ
  rw [hres]; dsimp only
  unfold encodeVecInt
  change encodeFramedList [bitIf (if (bisect1DIterZ zst P steps initZ).1 = true then [true] else []) _ _] =
    encodeFramedList [encZ (if (bisect1DIterZ zst P steps initZ).1 = true then _ else _)]
  cases (bisect1DIterZ zst P steps initZ).1 <;> simp [bitIf]

/-- Exact evenness check on an encoded integer `encZ m`: returns `[true]` iff `m % 2 = 0`. -/
def intIsEvenBits (x : List Bool) : List Bool :=
  boolNot (headTrue x.tail)

theorem BitPoly.intIsEvenBits {m : ℕ} {x : (Fin m → List Bool) → List Bool} (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.intIsEvenBits (x v)) :=
  BitPoly.boolNot (BitPoly.headTrue (BitPoly.tail hx))

theorem intIsEvenBits_eq (z : ℤ) :
    intIsEvenBits (encZ z) = if z % 2 = 0 then [true] else [] := by
  unfold intIsEvenBits
  have hnat : ∀ n : ℕ, boolNot (headTrue (natToBin n)) = if n % 2 = 0 then [true] else [] := by
    intro n; cases n with
    | zero => simp [natToBin, headTrue, boolNot]
    | succ k =>
      rw [natToBin]
      by_cases h : (k + 1) % 2 = 0
      · have hne : ((k + 1) % 2 == 1) = false := by simp [h]
        simp [h, hne, headTrue, boolNot]
      · have h1 : (k + 1) % 2 = 1 := by omega
        have heq : ((k + 1) % 2 == 1) = true := by simp [h1]
        simp [h, heq, headTrue, boolNot]
  cases z with
  | ofNat n =>
    change boolNot (headTrue (natToBin n)) = if (n : ℤ) % 2 = 0 then [true] else []
    rw [hnat n]
    have hiff : n % 2 = 0 ↔ (n : ℤ) % 2 = 0 := by omega
    by_cases h : n % 2 = 0 <;> simp [h, hiff.mp, mt hiff.mpr]
  | negSucc n =>
    change boolNot (headTrue (natToBin (n + 1))) = if Int.negSucc n % 2 = 0 then [true] else []
    rw [hnat (n + 1)]
    have hiff : (n + 1) % 2 = 0 ↔ Int.negSucc n % 2 = 0 := by omega
    by_cases h : (n + 1) % 2 = 0 <;> simp [h, hiff.mp, mt hiff.mpr]

/-- `BitPoly` compilation of `roundCoordAtZ`. -/
def roundCoordAtZBits (encP_bin encU encT : List Bool) : List Bool :=
  let m := intFloorDivPosBits encU encP_bin
  let f := intSubBits encU (intMulBits m (false :: encP_bin))
  let m1 := intAddBits m (encZ 1)
  let pf := intSubBits (false :: encP_bin) f
  bitIf (intIsEvenBits m)
    (bitIf (intLtBits encT f) m1 m)
    (bitIf (intLtBits encT pf) m m1)

theorem BitPoly.roundCoordAtZBits {m : ℕ} {encP encU encT : (Fin m → List Bool) → List Bool}
    (hP : BitPoly encP) (hU : BitPoly encU) (hT : BitPoly encT) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.roundCoordAtZBits (encP v) (encU v) (encT v)) := by
  have hm := BitPoly.intFloorDivPosBits hU hP
  have hf := BitPoly.intSubBits hU (BitPoly.intMulBits hm (BitPoly.cons false hP))
  have hm1 := BitPoly.intAddBits hm (BitPoly.const (encZ 1))
  have hpf := BitPoly.intSubBits (BitPoly.cons false hP) hf
  exact (BitPoly.bitIf (BitPoly.intIsEvenBits hm)
    (BitPoly.bitIf (BitPoly.intLtBits hT hf) hm1 hm)
    (BitPoly.bitIf (BitPoly.intLtBits hT hpf) hm hm1)).of_eq fun _ => rfl

theorem roundCoordAtZBits_eq {P : ℕ} (hP : 0 < P) (uNum tNum : ℤ) :
    roundCoordAtZBits (natToBin P) (encZ uNum) (encZ tNum) = encZ (roundCoordAtZ P uNum tNum) := by
  have hfalseP : false :: natToBin P = encZ (P : ℤ) := by
    change false :: natToBin P = BitPolyFearnleyPrim.encodeInt (P : ℤ)
    simp [BitPolyFearnleyPrim.encodeInt]
  unfold roundCoordAtZBits roundCoordAtZ; dsimp only
  rw [intFloorDivPosBits_eq uNum P hP, hfalseP, intMulBits_eq, intSubBits_eq,
    intAddBits_eq, intSubBits_eq, intIsEvenBits_eq, intLtBits_eq, intLtBits_eq]
  by_cases he : (uNum / (P : ℤ)) % 2 = 0
  · simp only [he, ↓reduceIte, bitIf_true]
    by_cases hc : tNum < uNum - uNum / (P : ℤ) * (P : ℤ) <;> simp [hc, bitIf]
  · simp only [he, ↓reduceIte, bitIf_nil]
    by_cases hc : tNum < (P : ℤ) - (uNum - uNum / (P : ℤ) * (P : ℤ)) <;> simp [hc, bitIf]

/-- `BitPoly` compilation of `coordBreakpointZ`. -/
def coordBreakpointZBits (encP_bin encU : List Bool) : List Bool :=
  let m := intFloorDivPosBits encU encP_bin
  let f := intSubBits encU (intMulBits m (false :: encP_bin))
  bitIf (intIsEvenBits m) f (intSubBits (false :: encP_bin) f)

theorem BitPoly.coordBreakpointZBits {m : ℕ} {encP encU : (Fin m → List Bool) → List Bool}
    (hP : BitPoly encP) (hU : BitPoly encU) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.coordBreakpointZBits (encP v) (encU v)) := by
  have hm := BitPoly.intFloorDivPosBits hU hP
  have hf := BitPoly.intSubBits hU (BitPoly.intMulBits hm (BitPoly.cons false hP))
  exact (BitPoly.bitIf (BitPoly.intIsEvenBits hm) hf
    (BitPoly.intSubBits (BitPoly.cons false hP) hf)).of_eq fun _ => rfl

theorem coordBreakpointZBits_eq {P : ℕ} (hP : 0 < P) (uNum : ℤ) :
    coordBreakpointZBits (natToBin P) (encZ uNum) = encZ (coordBreakpointZ P uNum) := by
  have hfalseP : false :: natToBin P = encZ (P : ℤ) := by
    change false :: natToBin P = BitPolyFearnleyPrim.encodeInt (P : ℤ)
    simp [BitPolyFearnleyPrim.encodeInt]
  unfold coordBreakpointZBits coordBreakpointZ; dsimp only
  rw [intFloorDivPosBits_eq uNum P hP, hfalseP, intMulBits_eq, intSubBits_eq,
    intSubBits_eq, intIsEvenBits_eq]
  by_cases he : (uNum / (P : ℤ)) % 2 = 0 <;> simp [he, bitIf]

/-- Round an encoded vector `encU` at threshold `encT` via `framedMapBits`. -/
def roundVecAtZBits (encD_u encP_bin encU encT : List Bool) : List Bool :=
  let bd := pad1024 (encD_u ++ encP_bin ++ encU ++ encT)
  framedMapBits bd (fun u_j => roundCoordAtZBits encP_bin u_j encT) encU

theorem BitPoly.roundVecAtZBits {m : ℕ} {encD encP encU encT : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hP : BitPoly encP) (hU : BitPoly encU) (hT : BitPoly encT) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.roundVecAtZBits (encD v) (encP v) (encU v) (encT v)) := by
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append (BitPoly.append hD hP) hU) hT)
  have hP1 : BitPoly (fun w : Fin (m + 1) → List Bool => encP (Fin.tail w)) :=
    BitPoly.comp hP (fun i => BitPoly.proj i.succ)
  have hT1 : BitPoly (fun w : Fin (m + 1) → List Bool => encT (Fin.tail w)) :=
    BitPoly.comp hT (fun i => BitPoly.proj i.succ)
  exact (BitPoly.framedMapBits hbd
    (BitPoly.roundCoordAtZBits hP1 (BitPoly.proj (0 : Fin (m + 1))) hT1) hU).of_eq fun _ => rfl

private theorem roundCoordAtZ_encZ_len_le {P : ℕ} (hP : 0 < P) (uNum tNum : ℤ) (hu : 0 ≤ uNum) :
    (encZ (roundCoordAtZ P uNum tNum)).length ≤ (encZ uNum).length + 2 := by
  have hdiv_nn : 0 ≤ uNum / (P : ℤ) := Int.ediv_nonneg hu (by omega)
  have hdiv_le : uNum / (P : ℤ) ≤ uNum := by
    have hP1 : (1 : ℤ) ≤ (P : ℤ) := by omega
    have := Int.ediv_le_self (P : ℤ) hu
    exact this
  have hrc_nn : 0 ≤ roundCoordAtZ P uNum tNum := by
    unfold roundCoordAtZ; dsimp only; split_ifs <;> omega
  have hrc_le : roundCoordAtZ P uNum tNum ≤ uNum + 1 := by
    unfold roundCoordAtZ; dsimp only; split_ifs <;> omega
  have hna : (roundCoordAtZ P uNum tNum).natAbs ≤ uNum.natAbs + 1 := by omega
  have hlt1 : uNum.natAbs < 2 ^ (natToBin uNum.natAbs).length := nat_lt_two_pow_natToBin_len uNum.natAbs
  have hlt : (roundCoordAtZ P uNum tNum).natAbs < 2 ^ ((natToBin uNum.natAbs).length + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ (natToBin uNum.natAbs).length := Nat.one_le_two_pow; omega
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hlt
  have henc_u : (encZ uNum).length = (natToBin uNum.natAbs).length + 1 := by
    cases uNum with
    | ofNat n => change (false :: natToBin n).length = _; simp
    | negSucc n => omega
  omega

private theorem encodeVecInt_round_length_le {d P : ℕ} (hP : 0 < P)
    (uNum : Fin d → ℤ) (hu : ∀ j, 0 ≤ uNum j) (tNum : ℤ) :
    (encodeVecInt (fun j => roundCoordAtZ P (uNum j) tNum)).length ≤
      4 * (encodeVecInt uNum).length + 10 * d := by
  have haux : ∀ (M : List (Fin d)),
      (encodeFramedList (M.map fun j => encZ (roundCoordAtZ P (uNum j) tNum))).length ≤
        4 * (encodeFramedList (M.map fun j => encZ (uNum j))).length + 10 * M.length := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
      have hf1 := frame_length_le (encZ (roundCoordAtZ P (uNum a) tNum))
      have hr := roundCoordAtZ_encZ_len_le hP (uNum a) tNum (hu a)
      have hf2 : (encZ (uNum a)).length ≤ (frame (encZ (uNum a))).length := by
        rw [frame_eq, List.length_append]; omega
      omega
  simpa [encodeVecInt] using haux (List.finRange d)

theorem roundVecAtZBits_eq {d P : ℕ} (hP : 0 < P) (uNum : Fin d → ℤ) (hu : ∀ j, 0 ≤ uNum j) (tNum : ℤ) :
    roundVecAtZBits (unaryConst d) (natToBin P) (encodeVecInt uNum) (encZ tNum) =
      encodeVecInt (fun j => roundCoordAtZ P (uNum j) tNum) := by
  unfold roundVecAtZBits
  dsimp only
  set bd := pad1024 (unaryConst d ++ natToBin P ++ encodeVecInt uNum ++ encZ tNum)
  have hbd_len : bd.length = 1024 * (d + (natToBin P).length + (encodeVecInt uNum).length + (encZ tNum).length + 1) := by
    simp only [bd, pad1024_length, List.length_append, unaryConst_length]
  have hres_le : (encodeFramedList (((List.finRange d).map fun j => encZ (uNum j)).map
      (fun u_j => roundCoordAtZBits (natToBin P) u_j (encZ tNum)))).length ≤ bd.length := by
    have hmap : (((List.finRange d).map fun j => encZ (uNum j)).map
        (fun u_j => roundCoordAtZBits (natToBin P) u_j (encZ tNum))) =
        (List.finRange d).map (fun j => encZ (roundCoordAtZ P (uNum j) tNum)) := by
      rw [List.map_map]
      apply List.map_congr_left; intro j _
      exact roundCoordAtZBits_eq hP (uNum j) tNum
    rw [hmap]
    have h1 := encodeVecInt_round_length_le hP uNum hu tNum
    change (encodeVecInt (fun j => roundCoordAtZ P (uNum j) tNum)).length ≤ bd.length
    omega
  have hpack : ∀ (rem acc : List Bool), rem.length ≤ (encodeVecInt uNum).length →
      acc.length ≤ (encodeVecInt (fun j => roundCoordAtZ P (uNum j) tNum)).length →
      (pack2 rem acc).length ≤ bd.length := by
    intro rem acc h1 h2
    unfold pack2; rw [List.length_append]
    have hf := frame_length_le rem
    have h3 := encodeVecInt_round_length_le hP uNum hu tNum
    omega
  have hmap_eq := framedMapBits_eq (bound := bd) (f := fun u_j => roundCoordAtZBits (natToBin P) u_j (encZ tNum))
    (L := (List.finRange d).map fun j => encZ (uNum j)) (by
      have h1 := encodeVecInt_round_length_le hP uNum hu tNum
      have hmap : (((List.finRange d).map fun j => encZ (uNum j)).map
          (fun u_j => roundCoordAtZBits (natToBin P) u_j (encZ tNum))) =
          (List.finRange d).map (fun j => encZ (roundCoordAtZ P (uNum j) tNum)) := by
        rw [List.map_map]; apply List.map_congr_left; intro j _; exact roundCoordAtZBits_eq hP (uNum j) tNum
      rw [hmap]
      change 3 * (encodeVecInt uNum).length + (encodeVecInt (fun j => roundCoordAtZ P (uNum j) tNum)).length + 4 ≤ bd.length
      omega)
  unfold encodeVecInt
  rw [hmap_eq, List.map_map]
  congr 1
  apply List.map_congr_left; intro j _
  exact roundCoordAtZBits_eq hP (uNum j) tNum

/-- `BitPoly` compilation of `bestRoundedGridZ`. -/
def bestRoundedGridZBits (encD_u encP_bin encU encZSt : List Bool) : List Bool :=
  let init := roundVecAtZBits encD_u encP_bin encU (encZ 0)
  let bd := pad1024 (encD_u ++ encP_bin ++ encU)
  let step : List Bool → List Bool → List Bool := fun best u_i =>
    let bp := coordBreakpointZBits encP_bin u_i
    let t := bitIf (intLtBits bp (false :: encP_bin)) bp (encZ 0)
    let cand := roundVecAtZBits encD_u encP_bin encU t
    let vCand := evalPhiZValBits encZSt cand (natToBin 1)
    let vBest := evalPhiZValBits encZSt best (natToBin 1)
    bitIf (intLtBits vCand vBest) cand best
  framedFoldBits bd step init encU

theorem BitPoly.bestRoundedGridZBits {m : ℕ} {encD encP encU encZSt : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hP : BitPoly encP) (hU : BitPoly encU) (hZ : BitPoly encZSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.bestRoundedGridZBits (encD v) (encP v) (encU v) (encZSt v)) := by
  have hinit := BitPoly.roundVecAtZBits hD hP hU (BitPoly.const (encZ 0))
  have hbd := BitPoly.pad1024 (BitPoly.append (BitPoly.append hD hP) hU)
  have hD2 : BitPoly (fun w : Fin (m + 2) → List Bool => encD (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hD (fun i => BitPoly.proj i.succ.succ)
  have hP2 : BitPoly (fun w : Fin (m + 2) → List Bool => encP (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hP (fun i => BitPoly.proj i.succ.succ)
  have hU2 : BitPoly (fun w : Fin (m + 2) → List Bool => encU (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hU (fun i => BitPoly.proj i.succ.succ)
  have hZ2 : BitPoly (fun w : Fin (m + 2) → List Bool => encZSt (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hZ (fun i => BitPoly.proj i.succ.succ)
  have hbest : BitPoly (fun w : Fin (m + 2) → List Bool => w 0) := BitPoly.proj 0
  have hui : BitPoly (fun w : Fin (m + 2) → List Bool => w 1) := BitPoly.proj 1
  have hbp := BitPoly.coordBreakpointZBits hP2 hui
  have ht := BitPoly.bitIf (BitPoly.intLtBits hbp (BitPoly.cons false hP2)) hbp (BitPoly.const (encZ 0))
  have hcand := BitPoly.roundVecAtZBits hD2 hP2 hU2 ht
  have hvC := BitPoly.evalPhiZValBits hZ2 hcand (BitPoly.const (natToBin 1))
  have hvB := BitPoly.evalPhiZValBits hZ2 hbest (BitPoly.const (natToBin 1))
  have hstep := BitPoly.bitIf (BitPoly.intLtBits hvC hvB) hcand hbest
  exact (BitPoly.framedFoldBits hbd hinit hU hstep).of_eq fun _ => rfl

theorem bestRoundedGridZBits_eq {N d D : ℕ} (zst : ZCompressedState N d D) {P : ℕ} (hP : 0 < P)
    (uNum : Fin d → ℤ) (hu : ∀ j, 0 ≤ uNum j) :
    bestRoundedGridZBits (unaryConst d) (natToBin P) (encodeVecInt uNum) (encodeZState zst) =
      encodeVecInt (bestRoundedGridZ zst P uNum) := by
  unfold bestRoundedGridZBits bestRoundedGridZ
  dsimp only
  rw [roundVecAtZBits_eq hP uNum hu 0]
  have hfalseP : false :: natToBin P = encZ (P : ℤ) := by
    change false :: natToBin P = BitPolyFearnleyPrim.encodeInt (P : ℤ)
    simp [BitPolyFearnleyPrim.encodeInt]
  set bd := pad1024 (unaryConst d ++ natToBin P ++ encodeVecInt uNum)
  have hbd_len : bd.length = 1024 * (d + (natToBin P).length + (encodeVecInt uNum).length + 1) := by
    simp only [bd, pad1024_length, List.length_append, unaryConst_length]
  set initV : Fin d → ℤ := fun j => roundCoordAtZ P (uNum j) 0
  set fstep : List Bool → List Bool → List Bool := fun best u_i =>
    let bp := coordBreakpointZBits (natToBin P) u_i
    let t := bitIf (intLtBits bp (false :: natToBin P)) bp (encZ 0)
    let cand := roundVecAtZBits (unaryConst d) (natToBin P) (encodeVecInt uNum) t
    let vCand := evalPhiZValBits (encodeZState zst) cand (natToBin 1)
    let vBest := evalPhiZValBits (encodeZState zst) best (natToBin 1)
    bitIf (intLtBits vCand vBest) cand best
  set zstep : (Fin d → ℤ) → Fin d → (Fin d → ℤ) := fun best i =>
    let bp := coordBreakpointZ P (uNum i)
    let t := if bp < (P : ℤ) then bp else 0
    let cand : Fin d → ℤ := fun j => roundCoordAtZ P (uNum j) t
    if (evalPhiAndSubgradZ zst cand 1).1 < (evalPhiAndSubgradZ zst best 1).1 then cand else best
  have hstep_eq : ∀ (best : Fin d → ℤ) (i : Fin d),
      fstep (encodeVecInt best) (encZ (uNum i)) = encodeVecInt (zstep best i) := by
    intro best i
    simp only [fstep, zstep, coordBreakpointZBits_eq hP (uNum i), hfalseP, intLtBits_eq]
    by_cases hlt : coordBreakpointZ P (uNum i) < (P : ℤ)
    · simp only [hlt, ↓reduceIte, bitIf_true,
        roundVecAtZBits_eq hP uNum hu (coordBreakpointZ P (uNum i)),
        evalPhiZValBits_eq zst _ Nat.one_pos, intLtBits_eq]
      change bitIf (if (evalPhiAndSubgradZ zst _ 1).1 < (evalPhiAndSubgradZ zst best 1).1 then [true] else []) _ _ = _
      by_cases hv : (evalPhiAndSubgradZ zst (fun j => roundCoordAtZ P (uNum j) (coordBreakpointZ P (uNum i))) 1).1 <
          (evalPhiAndSubgradZ zst best 1).1 <;> simp [hv, bitIf]
    · simp only [hlt, ↓reduceIte, bitIf_nil,
        roundVecAtZBits_eq hP uNum hu 0,
        evalPhiZValBits_eq zst _ Nat.one_pos, intLtBits_eq]
      change bitIf (if (evalPhiAndSubgradZ zst _ 1).1 < (evalPhiAndSubgradZ zst best 1).1 then [true] else []) _ _ = _
      by_cases hv : (evalPhiAndSubgradZ zst (fun j => roundCoordAtZ P (uNum j) 0) 1).1 <
          (evalPhiAndSubgradZ zst best 1).1 <;> simp [hv, bitIf]
  have hfold_comm : ∀ (M : List (Fin d)) (acc : Fin d → ℤ),
      (M.map fun i => encZ (uNum i)).foldl fstep (encodeVecInt acc) =
        encodeVecInt (M.foldl zstep acc) := by
    intro M; induction M with
    | nil => intro acc; rfl
    | cons a as ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, hstep_eq acc a]
      exact ih (zstep acc a)
  have hacc_bd : ∀ (M : List (Fin d)) (acc : Fin d → ℤ),
      (encodeVecInt acc).length ≤ 4 * (encodeVecInt uNum).length + 10 * d →
      ((M.map fun i => encZ (uNum i)).foldl fstep (encodeVecInt acc)).length ≤
        4 * (encodeVecInt uNum).length + 10 * d := by
    intro M; induction M with
    | nil => intro acc ha; exact ha
    | cons a as ih =>
      intro acc ha
      simp only [List.map_cons, List.foldl_cons, hstep_eq acc a]
      apply ih (zstep acc a)
      simp only [zstep]
      split_ifs <;> first | exact encodeVecInt_round_length_le hP uNum hu _ | exact ha
  have hinit_le : (encodeVecInt initV).length ≤ 4 * (encodeVecInt uNum).length + 10 * d :=
    encodeVecInt_round_length_le hP uNum hu 0
  have hfold_bits := framedFoldBits_eq (bound := bd) (step := fstep) (init := encodeVecInt initV)
    (L := (List.finRange d).map fun i => encZ (uNum i)) (by
      intro k _
      rw [← List.map_take]
      have h1 := hacc_bd ((List.finRange d).take k) initV hinit_le
      have h2 := pack2_length_le
        (encodeFramedList (((List.finRange d).map fun i => encZ (uNum i)).drop k))
        ((((List.finRange d).take k).map fun i => encZ (uNum i)).foldl fstep (encodeVecInt initV))
      have hdrop : (encodeFramedList (((List.finRange d).map fun i => encZ (uNum i)).drop k)).length ≤
          (encodeVecInt uNum).length := by
        set L0 := (List.finRange d).map fun i => encZ (uNum i)
        have hsplit : encodeFramedList L0 = encodeFramedList (L0.take k) ++ encodeFramedList (L0.drop k) := by
          rw [← encodeFramedList_append, List.take_append_drop]
        have hlen := congrArg List.length hsplit
        rw [List.length_append] at hlen
        change (encodeFramedList (L0.drop k)).length ≤ (encodeFramedList L0).length
        omega
      omega)
  change framedFoldBits bd fstep (encodeVecInt initV) (encodeFramedList ((List.finRange d).map fun i => encZ (uNum i))) = _
  rw [hfold_bits, hfold_comm (List.finRange d) initV]
  -- Simplify RHS: foldl over initV :: map ... equals foldl zstep initV over List.finRange d
  rw [List.foldl_cons]
  have hlt_self : ¬ ((evalPhiAndSubgradZ zst initV 1).1 < (evalPhiAndSubgradZ zst initV 1).1) := lt_irrefl _
  simp only [hlt_self, ↓reduceIte]
  rw [List.foldl_map]

/-- `BitPoly` compilation of `ellipsoidBalOracleRoundedZ`. -/
def ellipsoidBalOracleRoundedZBits (encD_u encN_bin encW_bin encQ_bin encZSt : List Bool) : List Bool :=
  let isZero := boolNot (headTrue encD_u)
  let isOne := boolAnd (headTrue encD_u) (boolNot (headTrue encD_u.tail))
  -- d = 1 branch
  let steps1 := ellipsoidStepsUnaryBits encN_bin [true] encW_bin encQ_bin
  let encP1 := twoPowBinBits (steps1 ++ [true])
  let u1 := bisect1DZBits encN_bin steps1 encZSt
  let res1 := bestRoundedGridZBits [true] encP1 u1 encZSt
  -- d ≥ 2 branch
  let steps2 := ellipsoidStepsRoundedUnaryBits encN_bin encD_u encW_bin encQ_bin
  let prec2 := ellipsoidPrecUnaryBits encN_bin encD_u encW_bin encQ_bin
  let encP2 := twoPowBinBits prec2
  let u2 := ellipsoidMinimizeRoundedZBits encD_u encN_bin encQ_bin steps2 prec2 encZSt
  let res2 := bestRoundedGridZBits encD_u encP2 u2 encZSt
  bitIf isZero [] (bitIf isOne res1 res2)

theorem BitPoly.ellipsoidBalOracleRoundedZBits {m : ℕ}
    {encD encN encW encQ encZSt : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hN : BitPoly encN) (hW : BitPoly encW)
    (hQ : BitPoly encQ) (hZ : BitPoly encZSt) :
    BitPoly (fun v => BitPolyFearnleyEllipsoid.ellipsoidBalOracleRoundedZBits
      (encD v) (encN v) (encW v) (encQ v) (encZSt v)) := by
  have his0 := BitPoly.boolNot (BitPoly.headTrue hD)
  have his1 := BitPoly.boolAnd (BitPoly.headTrue hD) (BitPoly.boolNot (BitPoly.headTrue (BitPoly.tail hD)))
  have hst1 := BitPoly.ellipsoidStepsUnaryBits hN (BitPoly.const [true]) hW hQ
  have hP1 := BitPoly.twoPowBinBits (BitPoly.append hst1 (BitPoly.const [true]))
  have hu1 := BitPoly.bisect1DZBits hN hst1 hZ
  have hres1 := BitPoly.bestRoundedGridZBits (BitPoly.const [true]) hP1 hu1 hZ
  have hst2 := BitPoly.ellipsoidStepsRoundedUnaryBits hN hD hW hQ
  have hpr2 := BitPoly.ellipsoidPrecUnaryBits hN hD hW hQ
  have hP2 := BitPoly.twoPowBinBits hpr2
  have hu2 := BitPoly.ellipsoidMinimizeRoundedZBits hD hN hQ hst2 hpr2 hZ
  have hres2 := BitPoly.bestRoundedGridZBits hD hP2 hu2 hZ
  exact (BitPoly.bitIf his0 (BitPoly.nil (m := m)) (BitPoly.bitIf his1 hres1 hres2)).of_eq fun _ => rfl

theorem ellipsoidBalOracleRoundedZBits_eq {N d D : ℕ} (hN : 1 ≤ N)
    (zst : ZCompressedState N d D) (W_nat : ℕ) {Q_denom : ℕ} (hQ : 0 < Q_denom) :
    ellipsoidBalOracleRoundedZBits (unaryConst d) (natToBin N) (natToBin W_nat) (natToBin Q_denom)
      (encodeZState zst) =
      encodeVecInt (ellipsoidBalOracleRoundedZ zst W_nat Q_denom) := by
  cases d with
  | zero =>
    unfold ellipsoidBalOracleRoundedZBits ellipsoidBalOracleRoundedZ encodeVecInt
    simp [unaryConst, headTrue, boolNot, bitIf, encodeFramedList]
  | succ d' =>
    cases d' with
    | zero =>
      unfold ellipsoidBalOracleRoundedZBits ellipsoidBalOracleRoundedZ
      dsimp only
      have h1 : unaryConst 1 = [true] := rfl
      rw [h1]
      simp only [headTrue, List.tail_cons, boolNot, boolAnd, bitIf_nil, bitIf_true]
      have hst_eq : ellipsoidStepsUnaryBits (natToBin N) [true] (natToBin W_nat) (natToBin Q_denom) =
          unaryConst (ellipsoidSteps N 1 W_nat Q_denom) :=
        ellipsoidStepsUnaryBits_eq N 1 W_nat Q_denom
      rw [hst_eq]
      set steps := ellipsoidSteps N 1 W_nat Q_denom
      have hsteps1 : unaryConst steps ++ [true] = unaryConst (steps + 1) := by
        simp only [unaryConst]; rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]
      rw [hsteps1, twoPowBinBits_eq (steps + 1), bisect1DZBits_eq hN zst steps]
      set P : ℕ := 2 ^ (steps + 1)
      have hP_pos : 0 < P := Nat.pos_of_ne_zero (by positivity)
      have hu_nn : ∀ j : Fin 1, 0 ≤ bisect1DZ zst steps j := fun j => by
        have h1' := (bisect1D_mem_box hN (zst.toCompressedState Q_denom) steps j).1
        have hu_eq : bisect1D (zst.toCompressedState Q_denom) steps =
            fun k => (bisect1DZ zst steps k : ℚ) / (P : ℚ) :=
          funext (bisect1DZ_eq hQ steps zst)
        rw [hu_eq] at h1'
        have hP_q : (0 : ℚ) < (P : ℚ) := Nat.cast_pos.mpr hP_pos
        have : (0 : ℚ) ≤ (bisect1DZ zst steps j : ℚ) := by
          have := (le_div_iff₀ hP_q).mp h1'; linarith
        exact_mod_cast this
      exact bestRoundedGridZBits_eq zst hP_pos (bisect1DZ zst steps) hu_nn
    | succ d'' =>
      unfold ellipsoidBalOracleRoundedZBits ellipsoidBalOracleRoundedZ
      dsimp only
      have h2 : unaryConst (d'' + 2) = true :: true :: unaryConst d'' := rfl
      have hiz : boolNot (headTrue (unaryConst (d'' + 2))) = [] := by
        rw [h2]; rfl
      have hio : boolAnd (headTrue (unaryConst (d'' + 2)))
          (boolNot (headTrue (unaryConst (d'' + 2)).tail)) = [] := by
        rw [h2]; rfl
      rw [hiz, hio, bitIf_nil, bitIf_nil]
      rw [ellipsoidStepsRoundedUnaryBits_eq N (d'' + 2) W_nat Q_denom,
        ellipsoidPrecUnaryBits_eq N (d'' + 2) W_nat Q_denom]
      set steps := ellipsoidStepsRounded N (d'' + 2) W_nat Q_denom
      set prec := ellipsoidPrec N (d'' + 2) W_nat Q_denom
      have hprec : 1 ≤ prec := by unfold prec ellipsoidPrec; omega
      have hP_pos : 0 < 2 ^ prec := Nat.pos_of_ne_zero (by positivity)
      rw [twoPowBinBits_eq prec,
        ellipsoidMinimizeRoundedZBits_eq (by omega) hN zst hQ hprec]
      have hu_nn : ∀ j : Fin (d'' + 2), 0 ≤ ellipsoidMinimizeRoundedZ zst Q_denom steps prec j := by
        have hloop_box : ∀ (k : ℕ) (c : Fin (d'' + 2) → ℚ) (A : Matrix (Fin (d'' + 2)) (Fin (d'' + 2)) ℚ)
            (uB : Fin (d'' + 2) → ℚ) (vB : ℚ), (∀ j, 1 ≤ uB j) →
            ∀ j, 1 ≤ ellipsoidMinimizeRounded.loop (zst.toCompressedState Q_denom) prec k c A uB vB j := by
          intro k; induction k with
          | zero => intro c A uB vB huB j; exact huB j
          | succ k ih =>
            intro c A uB vB huB j
            unfold ellipsoidMinimizeRounded.loop; dsimp only
            cases hsep : boxSepOracle N c with
            | some g => exact ih _ _ uB vB huB j
            | none =>
              have hc1 : ∀ r, 1 ≤ c r := fun r => ((boxSepOracle_spec N c).1 hsep r).1
              by_cases hlt : (evalPhiAndSubgrad (zst.toCompressedState Q_denom) c).1 < vB
              · simp only [hlt, ↓reduceIte]
                split_ifs
                · exact hc1 j
                · exact ih _ _ c _ hc1 j
              · simp only [hlt, ↓reduceIte]
                split_ifs
                · exact huB j
                · exact ih _ _ uB vB huB j
        intro j
        have h1' : 1 ≤ ellipsoidMinimizeRounded (zst.toCompressedState Q_denom) steps prec j := by
          unfold ellipsoidMinimizeRounded
          exact hloop_box steps _ _ _ _ (fun _ => by
            have hNq : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
            linarith) j
        have hu_eq := ellipsoidMinimizeRoundedZ_eq (by omega) hN hQ steps prec hprec zst j
        rw [hu_eq] at h1'
        have hP_q : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := Nat.cast_pos.mpr hP_pos
        have : (0 : ℚ) ≤ (ellipsoidMinimizeRoundedZ zst Q_denom steps prec j : ℚ) := by
          have := (le_div_iff₀ hP_q).mp h1'; linarith
        exact_mod_cast this
      exact bestRoundedGridZBits_eq zst hP_pos (ellipsoidMinimizeRoundedZ zst Q_denom steps prec) hu_nn

end BitPolyFearnleyEllipsoid
end EntropyGames.TM2
