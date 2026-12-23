import EntropyGames.TM2.BitPolyFaddeevCharpoly

namespace EntropyGames
namespace BitPolyFaddeev

set_option autoImplicit false
open EntropyGames.TM2.BitPolyAlgebra EntropyGames.TM2.BitPolyArith

private lemma fixedLoop_congr {f g : List Bool → List Bool → List Bool} {init : List Bool}
    (h : ∀ cs acc, f cs acc = g cs acc) (c : List Bool) :
    fixedLoop f init c = fixedLoop g init c := by
  induction c with
  | nil => rfl
  | cons _ cs ih => simp only [fixedLoop, h, ih]

private lemma tupleLen_tail_le {m : ℕ} (u : Fin (m + 1) → List Bool) :
    tupleLen (fun k : Fin m => u k.succ) ≤ tupleLen u := by
  unfold tupleLen
  rw [Fin.sum_univ_succ]
  exact Nat.le_add_left _ _

/-! ## Part 1: Unary-to-Binary Conversion & Signed Fixed-Width Integers in `BitPoly`

We represent a signed integer of magnitude width `w.length` as a bitstring `neg :: mag`
of length `w.length + 1`, where `neg : Bool` is the sign bit (`true` = negative) and
`mag : List Bool` is a little-endian unsigned binary word of length `w.length`. -/

/-- Value of a sign-magnitude bitstring `neg :: mag` as an integer `ℤ`. -/
def sVal : List Bool → ℤ
  | [] => 0
  | false :: mag => (binVal mag : ℤ)
  | true :: mag => -(binVal mag : ℤ)

/-- Pad or truncate a sign-magnitude word to length `w.length + 1`. -/
def sPad (w x : List Bool) : List Bool :=
  (match x with | true :: _ => true | _ => false) :: padFalse w x.tail

theorem sPad_length (w x : List Bool) : (sPad w x).length = w.length + 1 := by
  simp [sPad, padFalse_length]

theorem binVal_take_of_lt {xs : List Bool} {k : ℕ} (h : binVal xs < 2 ^ k) :
    binVal (xs.take k) = binVal xs := by
  by_cases hlen : xs.length ≤ k
  · rw [List.take_of_length_le hlen]
  · have hlt : k < xs.length := Nat.lt_of_not_le hlen
    have hsplit : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
    have hv := congrArg binVal hsplit
    rw [binVal_append, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)] at hv
    have hdrop0 : binVal (xs.drop k) = 0 := by
      by_contra hne
      have hpos : 1 ≤ binVal (xs.drop k) := Nat.pos_of_ne_zero hne
      have hge : 2 ^ k ≤ 2 ^ k * binVal (xs.drop k) := Nat.le_mul_of_pos_right _ hpos
      omega
    rw [hdrop0, mul_zero, add_zero] at hv
    exact hv.symm

theorem padFalse_val_of_lt {w x : List Bool} (h : binVal x < 2 ^ w.length) :
    binVal (padFalse w x) = binVal x := by
  by_cases hlen : x.length ≤ w.length
  · exact padFalse_val_of_le hlen
  · unfold padFalse
    rw [List.take_append_of_le_length (Nat.le_of_not_le hlen)]
    exact binVal_take_of_lt h

theorem sPad_val_of_lt {w x : List Bool} (h : (sVal x).natAbs < 2 ^ w.length) :
    sVal (sPad w x) = sVal x := by
  cases x with
  | nil => simp [sPad, sVal, padFalse_val_of_le, binVal]
  | cons neg mag =>
    cases neg <;> simp only [sPad, sVal, List.tail_cons] at h ⊢
    · have hm : binVal mag < 2 ^ w.length := by simpa using h
      rw [padFalse_val_of_lt hm]
    · have hm : binVal mag < 2 ^ w.length := by simpa using h
      rw [padFalse_val_of_lt hm]

theorem BitPoly.sPad {m : ℕ} {w x : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFaddeev.sPad (w v) (x v)) := by
  have hmag := BitPoly.padFalse hw (BitPoly.tail hx)
  exact (BitPoly.cond hx (BitPoly.cons false hmag) (BitPoly.cons false hmag) (BitPoly.cons true hmag)).of_eq fun v => by
    unfold BitPolyFaddeev.sPad
    cases x v with | nil => rfl | cons b _ => cases b <;> rfl

/-- Canonical signed encoding of an integer `z : ℤ` padded to width `w.length`. -/
def intToSigned (w : List Bool) (z : ℤ) : List Bool :=
  (z < 0) :: padFalse w (natToBin z.natAbs)

theorem intToSigned_length (w : List Bool) (z : ℤ) :
    (intToSigned w z).length = w.length + 1 := by
  simp [intToSigned, padFalse_length]

theorem intToSigned_val {w : List Bool} {z : ℤ} (h : z.natAbs < 2 ^ w.length) :
    sVal (intToSigned w z) = z := by
  unfold intToSigned
  have hm : binVal (padFalse w (natToBin z.natAbs)) = z.natAbs := by
    rw [padFalse_val_of_lt (by rw [binVal_natToBin]; exact h), binVal_natToBin]
  by_cases hz : z < 0
  · simp only [hz, decide_true, sVal, hm]; omega
  · simp only [hz, decide_false, sVal, hm]; omega

/-- Negation of a fixed-width sign-magnitude integer. -/
def sNeg (w x : List Bool) : List Bool :=
  (match x with | true :: _ => false | _ => true) :: padFalse w x.tail

theorem sNeg_length (w x : List Bool) : (sNeg w x).length = w.length + 1 := by
  simp [sNeg, padFalse_length]

theorem sNeg_val_of_lt {w x : List Bool} (h : (sVal x).natAbs < 2 ^ w.length) :
    sVal (sNeg w x) = -(sVal x) := by
  cases x with
  | nil => simp [sNeg, sVal, padFalse_val_of_le, binVal]
  | cons neg mag =>
    cases neg <;> simp only [sNeg, sVal, List.tail_cons] at h ⊢
    · have hm : binVal mag < 2 ^ w.length := by simpa using h
      rw [padFalse_val_of_lt hm]
    · have hm : binVal mag < 2 ^ w.length := by simpa using h
      rw [padFalse_val_of_lt hm, neg_neg]

theorem BitPoly.sNeg {m : ℕ} {w x : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFaddeev.sNeg (w v) (x v)) := by
  have hmag := BitPoly.padFalse hw (BitPoly.tail hx)
  exact (BitPoly.cond hx (BitPoly.cons true hmag) (BitPoly.cons true hmag) (BitPoly.cons false hmag)).of_eq fun v => by
    unfold BitPolyFaddeev.sNeg
    cases x v with | nil => rfl | cons b _ => cases b <;> rfl

/-- Addition of two fixed-width sign-magnitude integers. -/
def sAdd (w a b : List Bool) : List Bool :=
  let na := match a with | true :: _ => [true] | _ => []
  let nb := match b with | true :: _ => [true] | _ => []
  let ma := a.tail
  let mb := b.tail
  let sameSign := boolOr (boolAnd na nb) (boolAnd (boolNot na) (boolNot nb))
  let sumMag := padFalse w (addBits w ma mb)
  let diffAB := subBits w ma mb
  let diffBA := subBits w mb ma
  let aGeB := leBits w mb ma
  bitIf sameSign
    (bitIf na (true :: sumMag) (false :: sumMag))
    (bitIf aGeB
      (bitIf na (true :: diffAB) (false :: diffAB))
      (bitIf nb (true :: diffBA) (false :: diffBA)))

private lemma bitIf_length (c t e : List Bool) (d : ℕ) (ht : t.length = d) (he : e.length = d) :
    (bitIf c t e).length = d := by
  unfold bitIf
  cases c with
  | nil => exact he
  | cons b _ => cases b <;> [exact he; exact ht]

theorem sAdd_length (w a b : List Bool) : (sAdd w a b).length = w.length + 1 := by
  unfold sAdd
  apply bitIf_length
  · apply bitIf_length <;> simp [padFalse_length]
  · apply bitIf_length <;> (apply bitIf_length <;> simp [subBits_length])

theorem sAdd_val_of_lt {w a b : List Bool}
    (ha : (sVal a).natAbs < 2 ^ w.length)
    (hb : (sVal b).natAbs < 2 ^ w.length)
    (hsum : (sVal a + sVal b).natAbs < 2 ^ w.length) :
    sVal (sAdd w a b) = sVal a + sVal b := by
  have htake_a : binVal (a.tail.take w.length) = binVal a.tail := by
    cases a with
    | nil => simp [binVal]
    | cons na ma => cases na <;> exact binVal_take_of_lt (by simpa [sVal] using ha)
  have htake_b : binVal (b.tail.take w.length) = binVal b.tail := by
    cases b with
    | nil => simp [binVal]
    | cons nb mb => cases nb <;> exact binVal_take_of_lt (by simpa [sVal] using hb)
  have hsubAB : binVal (subBits w a.tail b.tail) = binVal a.tail - binVal b.tail := by
    rw [subBits_val, htake_a, htake_b]
  have hsubBA : binVal (subBits w b.tail a.tail) = binVal b.tail - binVal a.tail := by
    rw [subBits_val, htake_a, htake_b]
  have haddAB : binVal (addBits w a.tail b.tail) = binVal a.tail + binVal b.tail := by
    rw [addBits_val, htake_a, htake_b]
  unfold sAdd
  dsimp only
  rw [leBits_eq, htake_a, htake_b]
  cases a with
  | nil =>
    cases b with
    | nil =>
      simp only [sVal, bitIf, boolOr, boolAnd, boolNot, zero_add]
      rw [padFalse_val_of_lt (by rw [haddAB]; simp [binVal]), haddAB]
      simp [binVal]
    | cons nb mb =>
      have hmb : binVal mb < 2 ^ w.length := by cases nb <;> simpa [sVal] using hb
      cases nb
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot, zero_add]
        rw [padFalse_val_of_lt (by rw [haddAB]; simpa [binVal] using hmb), haddAB]
        simp [binVal]
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot, zero_add]
        by_cases h0 : binVal (true :: mb).tail ≤ binVal ([] : List Bool).tail
        · simp only [h0, ↓reduceIte]; rw [hsubAB]; simp [binVal] at h0 ⊢; omega
        · simp only [h0, ↓reduceIte]; rw [hsubBA]; simp [binVal]
  | cons na ma =>
    have hma : binVal ma < 2 ^ w.length := by cases na <;> simpa [sVal] using ha
    cases b with
    | nil =>
      cases na
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot, add_zero]
        rw [padFalse_val_of_lt (by rw [haddAB]; simpa [binVal] using hma), haddAB]
        simp [binVal]
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot, add_zero]
        have h0 : binVal ([] : List Bool).tail ≤ binVal (true :: ma).tail := by simp [binVal]
        simp only [h0, ↓reduceIte]; rw [hsubAB]; simp [binVal]
    | cons nb mb =>
      have hmb : binVal mb < 2 ^ w.length := by cases nb <;> simpa [sVal] using hb
      cases na <;> cases nb
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot] at hsum ⊢
        have hlt : binVal ma + binVal mb < 2 ^ w.length := by omega
        rw [padFalse_val_of_lt (by rw [haddAB]; exact hlt), haddAB]; simp
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot]
        by_cases hle : binVal (true :: mb).tail ≤ binVal (false :: ma).tail
        · simp only [hle, ↓reduceIte]; rw [hsubAB]; simp only [List.tail_cons] at hle ⊢; omega
        · simp only [hle, ↓reduceIte]; rw [hsubBA]; simp only [List.tail_cons] at hle ⊢; omega
      · simp only [sVal, bitIf, boolOr, boolAnd, boolNot]
        by_cases hle : binVal (false :: mb).tail ≤ binVal (true :: ma).tail
        · simp only [hle, ↓reduceIte]; rw [hsubAB]; simp only [List.tail_cons] at hle ⊢; omega
        · simp only [hle, ↓reduceIte]; rw [hsubBA]; simp only [List.tail_cons] at hle ⊢; omega
      · simp only [sVal, bitIf, boolOr, boolAnd] at hsum ⊢
        have hlt : binVal ma + binVal mb < 2 ^ w.length := by omega
        rw [padFalse_val_of_lt (by rw [haddAB]; exact hlt), haddAB]; simp; ring

theorem BitPoly.sAdd {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFaddeev.sAdd (w v) (a v) (b v)) := by
  have hna : BitPoly (fun v => match a v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond ha (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases a v with | nil => rfl | cons c _ => cases c <;> rfl
  have hnb : BitPoly (fun v => match b v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hb (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases b v with | nil => rfl | cons c _ => cases c <;> rfl
  have hma := BitPoly.tail ha
  have hmb := BitPoly.tail hb
  have hsame := BitPoly.boolOr (BitPoly.boolAnd hna hnb) (BitPoly.boolAnd (BitPoly.boolNot hna) (BitPoly.boolNot hnb))
  have hsum := BitPoly.padFalse hw (BitPoly.addBits hw hma hmb)
  have hdAB := BitPoly.subBits hw hma hmb
  have hdBA := BitPoly.subBits hw hmb hma
  have haGeB := BitPoly.leBits hw hmb hma
  exact BitPoly.bitIf hsame
    (BitPoly.bitIf hna (BitPoly.cons true hsum) (BitPoly.cons false hsum))
    (BitPoly.bitIf haGeB
      (BitPoly.bitIf hna (BitPoly.cons true hdAB) (BitPoly.cons false hdAB))
      (BitPoly.bitIf hnb (BitPoly.cons true hdBA) (BitPoly.cons false hdBA)))

/-- Multiplication of two fixed-width sign-magnitude integers. -/
def sMul (w a b : List Bool) : List Bool :=
  let na := match a with | true :: _ => [true] | _ => []
  let nb := match b with | true :: _ => [true] | _ => []
  let diffSign := boolOr (boolAnd na (boolNot nb)) (boolAnd (boolNot na) nb)
  let prodMag := padFalse w (mulBits w (padFalse w a.tail) (padFalse w b.tail))
  bitIf diffSign (true :: prodMag) (false :: prodMag)

theorem sMul_length (w a b : List Bool) : (sMul w a b).length = w.length + 1 := by
  unfold sMul
  apply bitIf_length <;> simp [padFalse_length]

theorem sMul_val_of_lt {w a b : List Bool}
    (ha : (sVal a).natAbs < 2 ^ w.length)
    (hb : (sVal b).natAbs < 2 ^ w.length)
    (hprod : (sVal a * sVal b).natAbs < 2 ^ w.length) :
    sVal (sMul w a b) = sVal a * sVal b := by
  have hpa : binVal (padFalse w a.tail) = binVal a.tail := by
    cases a with
    | nil => simp [padFalse_val_of_le]
    | cons na ma => cases na <;> exact padFalse_val_of_lt (by simpa [sVal] using ha)
  have hpb : binVal (padFalse w b.tail) = binVal b.tail := by
    cases b with
    | nil => simp [padFalse_val_of_le]
    | cons nb mb => cases nb <;> exact padFalse_val_of_lt (by simpa [sVal] using hb)
  have hmul : binVal (mulBits w (padFalse w a.tail) (padFalse w b.tail)) = binVal a.tail * binVal b.tail := by
    rw [mulBits_val (le_of_eq (padFalse_length w _)) (le_of_eq (padFalse_length w _)), hpa, hpb]
  have hprod_lt : binVal (mulBits w (padFalse w a.tail) (padFalse w b.tail)) < 2 ^ w.length := by
    rw [hmul]
    cases a with
    | nil => simp [binVal]
    | cons na ma =>
      cases b with
      | nil => simp [binVal]
      | cons nb mb =>
        cases na <;> cases nb <;> simpa [sVal, Int.natAbs_mul] using hprod
  have hpm : binVal (padFalse w (mulBits w (padFalse w a.tail) (padFalse w b.tail))) = binVal a.tail * binVal b.tail := by
    rw [padFalse_val_of_lt hprod_lt, hmul]
  unfold sMul
  dsimp only
  cases a with
  | nil =>
    cases b with
    | nil =>
      simp only [sVal, bitIf, boolOr, boolAnd, boolNot]
      rw [hpm]; simp [binVal]
    | cons nb mb =>
      cases nb <;> (simp only [sVal, bitIf, boolOr, boolAnd, boolNot]; rw [hpm]; simp [binVal])
  | cons na ma =>
    cases b with
    | nil =>
      cases na <;> (simp only [sVal, bitIf, boolOr, boolAnd, boolNot]; rw [hpm]; simp [binVal])
    | cons nb mb =>
      cases na <;> cases nb <;> (simp only [sVal, bitIf, boolOr, boolAnd, boolNot]; rw [hpm]; simp)

theorem BitPoly.sMul {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFaddeev.sMul (w v) (a v) (b v)) := by
  have hna : BitPoly (fun v => match a v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond ha (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases a v with | nil => rfl | cons c _ => cases c <;> rfl
  have hnb : BitPoly (fun v => match b v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hb (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases b v with | nil => rfl | cons c _ => cases c <;> rfl
  have hdiff := BitPoly.boolOr (BitPoly.boolAnd hna (BitPoly.boolNot hnb)) (BitPoly.boolAnd (BitPoly.boolNot hna) hnb)
  have hprod := BitPoly.padFalse hw (BitPoly.mulBits hw (BitPoly.padFalse hw (BitPoly.tail ha)) (BitPoly.padFalse hw (BitPoly.tail hb)))
  exact BitPoly.bitIf hdiff (BitPoly.cons true hprod) (BitPoly.cons false hprod)

/-- Exact division of a signed fixed-width integer `a` by a positive unsigned integer `k`. -/
def sDivNat (w a k : List Bool) : List Bool :=
  (match a with | true :: _ => true | _ => false) :: padFalse w (divBits w (padFalse w a.tail) (padFalse w k))

theorem sDivNat_length (w a k : List Bool) : (sDivNat w a k).length = w.length + 1 := by
  simp [sDivNat, padFalse_length]

theorem sDivNat_val_of_dvd {w a k : List Bool}
    (ha : (sVal a).natAbs < 2 ^ w.length)
    (hk_pos : 0 < binVal k)
    (hk_lt : binVal k < 2 ^ w.length)
    (hdvd : ((binVal k : ℤ)) ∣ sVal a) :
    sVal (sDivNat w a k) = sVal a / (binVal k : ℤ) := by
  have hpk : binVal (padFalse w k) = binVal k := padFalse_val_of_lt hk_lt
  have hpa : binVal (padFalse w a.tail) = binVal a.tail := by
    cases a with
    | nil => simp [padFalse_val_of_le]
    | cons na ma => cases na <;> exact padFalse_val_of_lt (by simpa [sVal] using ha)
  have hdiv : binVal (divBits w (padFalse w a.tail) (padFalse w k)) = binVal a.tail / binVal k := by
    rw [divBits_val (le_of_eq (padFalse_length w _)) (le_of_eq (padFalse_length w _)) (by rw [hpk]; exact hk_pos),
      hpa, hpk]
  have hpad : binVal (padFalse w (divBits w (padFalse w a.tail) (padFalse w k))) = binVal a.tail / binVal k := by
    rw [padFalse_val_of_le (le_of_eq (divBits_length w _ _)), hdiv]
  cases a with
  | nil =>
    simp only [sDivNat, sVal]
    rw [hpad]
    simp [binVal]
  | cons na ma =>
    cases na
    · simp only [sDivNat, sVal]
      rw [hpad]
      simp [Int.natCast_ediv]
    · simp only [sDivNat, sVal]
      rw [hpad]
      obtain ⟨q, hq⟩ := hdvd
      simp only [sVal] at hq
      have hq_nonpos : q ≤ 0 := by nlinarith
      set m := (-q).toNat
      have hm_eq : (m : ℤ) = -q := Int.toNat_of_nonneg (by omega)
      have hma_z : (binVal ma : ℤ) = (binVal k : ℤ) * (m : ℤ) := by nlinarith
      have hma_eq : binVal ma = binVal k * m := by exact_mod_cast hma_z
      simp only [List.tail_cons] at hq ⊢
      rw [hq, Int.mul_ediv_cancel_left _ (by omega), hma_eq, Nat.mul_div_cancel_left m hk_pos]
      omega

theorem BitPoly.sDivNat {m : ℕ} {w a k : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hk : BitPoly k) :
    BitPoly (fun v => BitPolyFaddeev.sDivNat (w v) (a v) (k v)) := by
  have hq := BitPoly.padFalse hw (BitPoly.divBits hw (BitPoly.padFalse hw (BitPoly.tail ha)) (BitPoly.padFalse hw hk))
  exact (BitPoly.cond ha (BitPoly.cons false hq) (BitPoly.cons false hq) (BitPoly.cons true hq)).of_eq fun v => by
    unfold BitPolyFaddeev.sDivNat
    cases a v with | nil => rfl | cons c _ => cases c <;> rfl

/-- Returns `[true]` iff `x` is non-empty, `[]` iff `x = []`. -/
def isNonEmpty (x : List Bool) : List Bool :=
  match x with | [] => [] | _ :: _ => [true]

theorem BitPoly.isNonEmpty {m : ℕ} {x : (Fin m → List Bool) → List Bool} (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFaddeev.isNonEmpty (x v)) :=
  (BitPoly.cond hx (BitPoly.const []) (BitPoly.const [true]) (BitPoly.const [true])).of_eq fun v => by
    unfold BitPolyFaddeev.isNonEmpty; cases x v with | nil => rfl | cons c _ => cases c <;> rfl

/-- Encode a sign-magnitude integer `x` into the exact `ExplicitEncoding.encodeInt (sVal x)` format. -/
def encodeIntFromSigned (x : List Bool) : List Bool :=
  let mag := stripTrailingFalse x.tail
  let isNeg := match x with | true :: _ => [true] | _ => []
  let signBit := boolAnd isNeg (isNonEmpty mag)
  bitIf signBit (true :: encodeNatFromBin mag) (false :: encodeNatFromBin mag)

theorem encodeIntFromSigned_eq (x : List Bool) :
    encodeIntFromSigned x = EntropyGames.encodeInt (sVal x) := by
  unfold encodeIntFromSigned EntropyGames.encodeInt
  dsimp only
  rw [encodeNatFromBin_eq, stripTrailingFalse_eq_natToBin, binVal_natToBin]
  cases x with
  | nil =>
    simp [sVal, bitIf, boolAnd, binVal]
  | cons neg mag =>
    cases neg
    · have hge : ¬((binVal mag : ℤ) < 0) := by omega
      simp [sVal, bitIf, boolAnd, hge]
    · simp only [sVal, List.tail_cons, Int.natAbs_neg, Int.natAbs_natCast]
      by_cases h0 : binVal mag = 0
      · simp [h0, natToBin, isNonEmpty, bitIf, boolAnd]
      · obtain ⟨k, hk⟩ : ∃ k, binVal mag = k + 1 := Nat.exists_eq_succ_of_ne_zero h0
        have hpos : 0 < binVal mag := by omega
        have hnt : natToBin (binVal mag) = ((k + 1) % 2 == 1) :: natToBin ((k + 1) / 2) := by
          rw [hk, natToBin]
        simp [hnt, isNonEmpty, bitIf, boolAnd, hpos]

theorem BitPoly.encodeIntFromSigned {m : ℕ} {x : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFaddeev.encodeIntFromSigned (x v)) := by
  have hmag := BitPoly.stripTrailingFalse (BitPoly.tail hx)
  have hneg : BitPoly (fun v => match x v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hx (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases x v with | nil => rfl | cons c _ => cases c <;> rfl
  have hsb := BitPoly.boolAnd hneg (BitPoly.isNonEmpty hmag)
  have henc := BitPoly.encodeNatFromBin hmag
  exact BitPoly.bitIf hsb (BitPoly.cons true henc) (BitPoly.cons false henc)

/-- Convert a unary clock `c` of length `k` into its little-endian binary representation
(width `c.length`, value `k`). -/
def unaryToBinLoop : List Bool → List Bool
  | [] => []
  | _ :: cs =>
    let prev := unaryToBinLoop cs
    addBits (true :: cs) prev [true]

theorem unaryToBinLoop_val (c : List Bool) : binVal (unaryToBinLoop c) = c.length := by
  induction c with
  | nil => simp [unaryToBinLoop, binVal]
  | cons _ cs ih =>
    simp only [unaryToBinLoop, List.length_cons]
    have hprev_lt : binVal (unaryToBinLoop cs) < 2 ^ (true :: cs).length := by
      rw [ih, List.length_cons]
      have : cs.length < 2 ^ cs.length := Nat.lt_two_pow_self
      have : 2 ^ cs.length ≤ 2 ^ (cs.length + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [addBits_val, binVal_take_of_lt hprev_lt, ih]
    simp [binVal]

theorem unaryToBinLoop_length (c : List Bool) : (unaryToBinLoop c).length ≤ c.length + 1 := by
  cases c with
  | nil => simp [unaryToBinLoop]
  | cons _ cs => simp [unaryToBinLoop, addBits_length]

theorem unaryToBinLoop_bitPoly1 :
    BitPoly (fun v : Fin 1 → List Bool => unaryToBinLoop (v 0)) := by
  have h := BitPoly.fixedLoop 1 2
    (clock := fun v : Fin 1 → List Bool => v 0)
    (init := fun _ => [])
    (step := fun u : Fin 3 → List Bool => addBits (true :: u 0) (u 1) [true])
    (BitPoly.proj 0) (BitPoly.const [])
    (BitPoly.addBits (BitPoly.cons true (BitPoly.proj 0)) (BitPoly.proj 1) (BitPoly.const [true]))
    (fun c v => by
      have heq1 : fixedLoop (fun cs acc => addBits (true :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 0)
          ((Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [true]) [] c =
          fixedLoop (fun cs acc => addBits (true :: cs) acc [true]) [] c :=
        fixedLoop_congr (fun _ _ => rfl) c
      have heq2 : ∀ l, fixedLoop (fun cs acc => addBits (true :: cs) acc [true]) [] l = unaryToBinLoop l := by
        intro l; induction l with
        | nil => rfl
        | cons _ cs ih => simp only [fixedLoop, unaryToBinLoop, ih]
      rw [heq1, heq2]
      have hlen := unaryToBinLoop_length c
      have h1 : 1 ≤ c.length + tupleLen v + 1 := by omega
      have h2 : c.length + tupleLen v + 1 ≤ (c.length + tupleLen v + 1) ^ 2 := by nlinarith
      omega)
  exact h.of_eq fun v => by
    have heq1 : fixedLoop (fun cs acc => addBits (true :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 0)
        ((Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [true]) [] (v 0) =
        fixedLoop (fun cs acc => addBits (true :: cs) acc [true]) [] (v 0) :=
      fixedLoop_congr (fun _ _ => rfl) (v 0)
    have heq2 : ∀ l, fixedLoop (fun cs acc => addBits (true :: cs) acc [true]) [] l = unaryToBinLoop l := by
      intro l; induction l with
      | nil => rfl
      | cons _ cs ih => simp only [fixedLoop, unaryToBinLoop, ih]
    rw [heq1, heq2]

theorem BitPoly.unaryToBin {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => unaryToBinLoop (f v)) :=
  BitPoly.comp1 unaryToBinLoop_bitPoly1 hf

/-- Unary equality check: `unaryEq a b` returns `[true]` iff `a.length = b.length`. -/
def uEq (a b : List Bool) : List Bool :=
  boolAnd (boolNot (isNonEmpty (a.drop b.length))) (boolNot (isNonEmpty (b.drop a.length)))

theorem uEq_spec (a b : List Bool) :
    uEq a b = if a.length = b.length then [true] else [] := by
  unfold uEq
  by_cases h : a.length = b.length
  · have h1 : a.drop b.length = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : b.drop a.length = [] := List.drop_eq_nil_of_le (by omega)
    simp [h, h1, isNonEmpty, boolAnd, boolNot]
  · by_cases hlt : a.length < b.length
    · have hne : b.drop a.length ≠ [] := by intro heq; have := congrArg List.length heq; simp at this; omega
      cases hb : b.drop a.length with
      | nil => exact absurd hb hne
      | cons c _ =>
        have h1 : a.drop b.length = [] := List.drop_eq_nil_of_le (by omega)
        simp [h, h1, isNonEmpty, boolAnd, boolNot]
    · have hne : a.drop b.length ≠ [] := by intro heq; have := congrArg List.length heq; simp at this; omega
      cases ha : a.drop b.length with
      | nil => exact absurd ha hne
      | cons c _ =>
        have h2 : b.drop a.length = [] := List.drop_eq_nil_of_le (by omega)
        simp [h, isNonEmpty, boolAnd, boolNot]

theorem BitPoly.uEq {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFaddeev.uEq (a v) (b v)) :=
  BitPoly.boolAnd (BitPoly.boolNot (BitPoly.isNonEmpty (BitPoly.drop hb ha)))
    (BitPoly.boolNot (BitPoly.isNonEmpty (BitPoly.drop ha hb)))

/-- Unary multiplication: `unaryMul a b` has length `a.length * b.length`. -/
def unaryMul (a b : List Bool) : List Bool :=
  List.replicate (a.length * b.length) true

theorem unaryMul_length (a b : List Bool) : (unaryMul a b).length = a.length * b.length := by
  simp [unaryMul]

theorem BitPoly.unaryMul {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFaddeev.unaryMul (a v) (b v)) := by
  obtain ⟨Cb, Db, hbb⟩ := hb.length_poly
  have hrep : BitPoly (fun u : Fin (m + 2) → List Bool =>
      List.replicate (b (fun k => u k.succ.succ)).length true) := by
    have hr := BitPoly.fixedLoop 1 1
      (clock := fun u : Fin (m + 2) → List Bool => b (fun k => u k.succ.succ))
      (init := fun _ => []) (step := fun w => true :: w 1)
      (BitPoly.comp hb (fun k => BitPoly.proj k.succ.succ)) (BitPoly.const [])
      (BitPoly.cons true (BitPoly.proj 1))
      (fun c u => by
        have h1 : fixedLoop (fun cs acc => true :: (Fin.cons cs (Fin.cons acc u) : Fin (m + 4) → List Bool) 1) [] c =
            fixedLoop (fun _ acc => true :: acc) [] c := fixedLoop_congr (fun _ _ => rfl) c
        have h2 : ∀ l, fixedLoop (fun _ acc => true :: acc) [] l = List.replicate l.length true := by
          intro l; induction l with | nil => rfl | cons _ ls ih => simp only [fixedLoop, ih]; rfl
        rw [h1, h2]; simp; omega)
    exact hr.of_eq fun u => by
      have h1 : fixedLoop (fun cs acc => true :: (Fin.cons cs (Fin.cons acc u) : Fin (m + 4) → List Bool) 1) []
          (b (fun k => u k.succ.succ)) =
          fixedLoop (fun _ acc => true :: acc) [] (b (fun k => u k.succ.succ)) := fixedLoop_congr (fun _ _ => rfl) _
      have h2 : ∀ l, fixedLoop (fun _ acc => true :: acc) [] l = List.replicate l.length true := by
        intro l; induction l with | nil => rfl | cons _ ls ih => simp only [fixedLoop, ih]; rfl
      rw [h1, h2]
  have h := BitPoly.fixedLoop Cb (Db + 1)
    (clock := a) (init := fun _ => [])
    (step := fun u : Fin (m + 2) → List Bool =>
      u 1 ++ List.replicate (b (fun k => u k.succ.succ)).length true)
    ha (BitPoly.const []) (BitPoly.append (BitPoly.proj 1) hrep)
    (fun clk v => by
      have h1 : fixedLoop (fun cs acc =>
          (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
            List.replicate (b (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ)).length true)
          [] clk = fixedLoop (fun _ acc => acc ++ List.replicate (b v).length true) [] clk :=
        fixedLoop_congr (fun _ _ => rfl) clk
      have h2 : ∀ l, fixedLoop (fun _ acc => acc ++ List.replicate (b v).length true) [] l =
          List.replicate (l.length * (b v).length) true := by
        intro l; induction l with
        | nil => simp [fixedLoop]
        | cons _ ls ih =>
          simp only [fixedLoop, ih, ← List.replicate_add]; congr 1; simp [Nat.succ_mul]
      rw [h1, h2, List.length_replicate]
      have hb1 := hbb v
      have hX1 : clk.length ≤ clk.length + tupleLen v + 1 := by omega
      have hpow : (tupleLen v + 1) ^ Db ≤ (clk.length + tupleLen v + 1) ^ Db :=
        Nat.pow_le_pow_left (by omega) Db
      calc clk.length * (b v).length
          ≤ (clk.length + tupleLen v + 1) * (Cb * (clk.length + tupleLen v + 1) ^ Db) :=
            Nat.mul_le_mul hX1 (hb1.trans (Nat.mul_le_mul_left Cb hpow))
        _ = Cb * (clk.length + tupleLen v + 1) ^ (Db + 1) := by rw [pow_succ']; ring)
  exact h.of_eq fun v => by
    have h1 : fixedLoop (fun cs acc =>
        (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
          List.replicate (b (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ)).length true)
        [] (a v) = fixedLoop (fun _ acc => acc ++ List.replicate (b v).length true) [] (a v) :=
      fixedLoop_congr (fun _ _ => rfl) (a v)
    have h2 : ∀ l, fixedLoop (fun _ acc => acc ++ List.replicate (b v).length true) [] l =
        List.replicate (l.length * (b v).length) true := by
      intro l; induction l with
      | nil => simp [fixedLoop]
      | cons _ ls ih =>
        simp only [fixedLoop, ih, ← List.replicate_add]; congr 1; simp [Nat.succ_mul]
    rw [h1, h2]; rfl

/-! ## Part 2: Fixed-Width Signed Integer Matrix Operations in `BitPoly` -/

/-- Matrix entry accessor: retrieves the `(i, j)` signed entry of width `w.length + 1`
from a row-major flat bitstring `M` of an `n × n` matrix (`n = n_u.length`). -/
def matGet (n_u w M i_u j_u : List Bool) : List Bool :=
  let cell := false :: w
  let idx := unaryMul i_u n_u ++ j_u
  let off := unaryMul idx cell
  (M.drop off.length).take cell.length

theorem BitPoly.matGet {m : ℕ} {n_u w M i_u j_u : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hM : BitPoly M) (hi : BitPoly i_u) (hj : BitPoly j_u) :
    BitPoly (fun v => BitPolyFaddeev.matGet (n_u v) (w v) (M v) (i_u v) (j_u v)) := by
  have hcell := BitPoly.cons false hw
  have hidx := BitPoly.append (BitPoly.unaryMul hi hn) hj
  have hoff := BitPoly.unaryMul hidx hcell
  exact BitPoly.take hcell (BitPoly.drop hoff hM)

/-- Predicate: `M` encodes the `n × n` integer matrix `A` at magnitude width `w.length`. -/
def MatEncodes {n : ℕ} (n_u w M : List Bool) (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  n_u.length = n ∧
  M.length = n * n * (w.length + 1) ∧
  ∀ (i j : Fin n) (i_u j_u : List Bool),
    i_u.length = i.val → j_u.length = j.val →
    (matGet n_u w M i_u j_u).length = w.length + 1 ∧
    sVal (matGet n_u w M i_u j_u) = A i j

/-- Helper: build a flat list of `c.length` cells (each of length `w.length + 1`) by iterating
`f : (idx_u : List Bool) → List Bool` for `idx_u` of lengths `0, 1, ..., c.length - 1`,
concatenated in ascending order `f(0) ++ f(1) ++ ... ++ f(k-1)`. -/
def buildRow (f : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | _ :: cs => buildRow f cs ++ f cs

theorem buildRow_length (f : List Bool → List Bool) (d : ℕ)
    (hf : ∀ u, (f u).length = d) (c : List Bool) :
    (buildRow f c).length = c.length * d := by
  induction c with
  | nil => simp [buildRow]
  | cons _ cs ih =>
    simp only [buildRow, List.length_append, ih, hf, List.length_cons]
    ring

theorem buildRow_get (f : List Bool → List Bool) (d : ℕ)
    (hf : ∀ u, (f u).length = d)
    (hfeq : ∀ u v, u.length = v.length → f u = f v)
    (c u : List Bool) (hu : u.length < c.length) :
    ((buildRow f c).drop (u.length * d)).take d = f u := by
  induction c with
  | nil => simp at hu
  | cons _ cs ih =>
    simp only [List.length_cons] at hu
    simp only [buildRow]
    by_cases hlt : u.length < cs.length
    · have hle : u.length * d + d ≤ (buildRow f cs).length := by
        rw [buildRow_length f d hf cs]
        have : u.length + 1 ≤ cs.length := hlt
        nlinarith
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact ih hlt
    · have heq : u.length = cs.length := by omega
      have hbl : (buildRow f cs).length = u.length * d := by rw [buildRow_length f d hf cs, heq]
      rw [List.drop_append, List.drop_eq_nil_of_le (le_of_eq hbl), hbl, Nat.sub_self, List.nil_append,
        List.drop_zero, List.take_of_length_le (by rw [hf]), hfeq cs u heq.symm]

/-- Build an `n × n` flat matrix from a cell function `cellFn i_u j_u`. -/
def buildMat (n_u : List Bool) (cellFn : List Bool → List Bool → List Bool) : List Bool :=
  buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u

theorem buildMat_encodes {n : ℕ} (n_u w : List Bool) (hn : n_u.length = n)
    (cellFn : List Bool → List Bool → List Bool)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hlen : ∀ i_u j_u, (cellFn i_u j_u).length = w.length + 1)
    (hval : ∀ (i j : Fin n) (i_u j_u : List Bool),
      i_u.length = i.val → j_u.length = j.val → sVal (cellFn i_u j_u) = A i j)
    (hcong : ∀ i1 i2 j1 j2, i1.length = i2.length → j1.length = j2.length → cellFn i1 j1 = cellFn i2 j2) :
    MatEncodes n_u w (buildMat n_u cellFn) A := by
  refine ⟨hn, ?_, ?_⟩
  · unfold buildMat
    rw [buildRow_length _ (n * (w.length + 1)) (fun i_u => by
      rw [buildRow_length _ (w.length + 1) (fun j_u => hlen i_u j_u) n_u, hn]) n_u, hn]
    ring
  · intro i j i_u j_u hi hj
    have hrow : ∀ i_u, (buildRow (fun j_u => cellFn i_u j_u) n_u).length = n * (w.length + 1) := fun i_u => by
      rw [buildRow_length _ (w.length + 1) (fun j_u => hlen i_u j_u) n_u, hn]
    have hrow_cong : ∀ i1 i2, i1.length = i2.length →
        buildRow (fun j_u => cellFn i1 j_u) n_u = buildRow (fun j_u => cellFn i2 j_u) n_u := by
      intro i1 i2 hi12
      suffices ∀ c, buildRow (fun j_u => cellFn i1 j_u) c = buildRow (fun j_u => cellFn i2 j_u) c from this n_u
      intro c; induction c with
      | nil => rfl
      | cons _ cs ih => simp only [buildRow, ih, hcong i1 i2 cs cs hi12 rfl]
    have hget : matGet n_u w (buildMat n_u cellFn) i_u j_u = cellFn i_u j_u := by
      unfold matGet buildMat
      set d := w.length + 1
      have hoff : (unaryMul (unaryMul i_u n_u ++ j_u) (false :: w)).length =
          i_u.length * (n * d) + j_u.length * d := by
        simp [unaryMul_length, hn, d]; ring
      dsimp only
      rw [hoff, show (false :: w).length = d from rfl]
      have hsplit : (buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u).drop
            (i_u.length * (n * d) + j_u.length * d) =
          (((buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u).drop
            (i_u.length * (n * d))).take (n * d)).drop (j_u.length * d) ++
          (buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u).drop
            (i_u.length * (n * d) + n * d) := by
        rw [← List.drop_drop]
        have hlt_j : j_u.length * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
        set xs := (buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u).drop (i_u.length * (n * d))
        have hxs : xs = xs.take (n * d) ++ xs.drop (n * d) := (List.take_append_drop (n * d) xs).symm
        conv_lhs => rw [hxs]
        have htake_len : (xs.take (n * d)).length = n * d := by
          rw [List.length_take, Nat.min_eq_left]
          rw [List.length_drop, buildRow_length _ (n * d) hrow n_u, hn]
          have hle1 : (i_u.length + 1) * (n * d) ≤ n * (n * d) := Nat.mul_le_mul_right (n * d) (by omega)
          have hadd1 : i_u.length * (n * d) + n * d = (i_u.length + 1) * (n * d) := by ring
          omega
        rw [List.drop_append, show j_u.length * d - (xs.take (n * d)).length = 0 by omega, List.drop_zero]
        congr 1
        simp [xs, List.drop_drop, Nat.add_comm]
      rw [hsplit]
      have hrow_i : ((buildRow (fun i_u => buildRow (fun j_u => cellFn i_u j_u) n_u) n_u).drop
          (i_u.length * (n * d))).take (n * d) = buildRow (fun j_u => cellFn i_u j_u) n_u :=
        buildRow_get _ (n * d) hrow hrow_cong n_u i_u (by omega)
      rw [hrow_i]
      have hrem : d ≤ ((buildRow (fun j_u => cellFn i_u j_u) n_u).drop (j_u.length * d)).length := by
        rw [List.length_drop, hrow i_u]
        have hle1 : (j_u.length + 1) * d ≤ n * d := Nat.mul_le_mul_right d (by omega)
        have hadd1 : j_u.length * d + d = (j_u.length + 1) * d := by ring
        omega
      rw [List.take_append_of_le_length hrem]
      exact buildRow_get (fun j_u => cellFn i_u j_u) d (fun j_u => hlen i_u j_u)
        (fun j1 j2 hj12 => hcong i_u i_u j1 j2 rfl hj12) n_u j_u (by omega)
    rw [hget]
    exact ⟨hlen i_u j_u, hval i j i_u j_u hi hj⟩

/-- `BitPoly` closure for `buildRow` whenever the cell size is bounded by a polynomial in inputs. -/
theorem BitPoly.buildRow {m : ℕ} (C D : ℕ)
    {clock : (Fin m → List Bool) → List Bool}
    {cell : (Fin (m + 1) → List Bool) → List Bool}
    (hclk : BitPoly clock) (hcell : BitPoly cell)
    (hbound : ∀ (u : List Bool) (v : Fin m → List Bool),
      (cell (Fin.cons u v)).length ≤ C * (tupleLen v + u.length + 1) ^ D) :
    BitPoly (fun v => BitPolyFaddeev.buildRow (fun u => cell (Fin.cons u v)) (clock v)) := by
  have h := BitPoly.fixedLoop C (D + 1)
    (clock := clock) (init := fun _ => [])
    (step := fun w : Fin (m + 2) → List Bool => w 1 ++ cell (Fin.cons (w 0) (fun i => w i.succ.succ)))
    hclk (BitPoly.const [])
    (BitPoly.append (BitPoly.proj 1)
      (BitPoly.comp hcell (fun i => Fin.cases (BitPoly.proj 0) (fun j => BitPoly.proj j.succ.succ) i)))
    (fun c v => by
      have heq1 : fixedLoop (fun cs acc => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
          cell (Fin.cons ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
            (fun i => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) i.succ.succ))) [] c =
          fixedLoop (fun cs acc => acc ++ cell (Fin.cons cs v)) [] c := fixedLoop_congr (fun _ _ => rfl) c
      have heq2 : ∀ l, fixedLoop (fun cs acc => acc ++ cell (Fin.cons cs v)) [] l =
          BitPolyFaddeev.buildRow (fun u => cell (Fin.cons u v)) l := by
        intro l; induction l with
        | nil => rfl
        | cons _ cs ih => simp only [fixedLoop, BitPolyFaddeev.buildRow, ih]
      rw [heq1, heq2]
      suffices ∀ l : List Bool, l.length ≤ c.length →
          (BitPolyFaddeev.buildRow (fun u => cell (Fin.cons u v)) l).length ≤
            l.length * (C * (c.length + tupleLen v + 1) ^ D) by
        calc (BitPolyFaddeev.buildRow (fun u => cell (Fin.cons u v)) c).length
            ≤ c.length * (C * (c.length + tupleLen v + 1) ^ D) := this c le_rfl
          _ ≤ (c.length + tupleLen v + 1) * (C * (c.length + tupleLen v + 1) ^ D) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = C * (c.length + tupleLen v + 1) ^ (D + 1) := by rw [pow_succ']; ring
      intro l
      induction l with
      | nil => intro _; simp [BitPolyFaddeev.buildRow]
      | cons _ ls ih =>
        intro hle
        simp only [BitPolyFaddeev.buildRow, List.length_append, List.length_cons]
        have h1 := ih (by simp at hle; omega)
        have h2 : (cell (Fin.cons ls v)).length ≤ C * (c.length + tupleLen v + 1) ^ D := by
          refine (hbound ls v).trans ?_
          apply Nat.mul_le_mul_left C
          apply Nat.pow_le_pow_left
          simp at hle; omega
        nlinarith)
  exact h.of_eq fun v => by
    have heq1 : fixedLoop (fun cs acc => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
        cell (Fin.cons ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
          (fun i => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) i.succ.succ))) [] (clock v) =
        fixedLoop (fun cs acc => acc ++ cell (Fin.cons cs v)) [] (clock v) := fixedLoop_congr (fun _ _ => rfl) _
    have heq2 : ∀ l, fixedLoop (fun cs acc => acc ++ cell (Fin.cons cs v)) [] l =
        BitPolyFaddeev.buildRow (fun u => cell (Fin.cons u v)) l := by
      intro l; induction l with
      | nil => rfl
      | cons _ cs ih => simp only [fixedLoop, BitPolyFaddeev.buildRow, ih]
    rw [heq1, heq2]

/-- Fixed-width identity matrix `matId n_u w` (encodes `(1 : Matrix (Fin n) (Fin n) ℤ)`). -/
def matId (n_u w : List Bool) : List Bool :=
  buildMat n_u fun i_u j_u =>
    bitIf (uEq i_u j_u) (false :: padFalse w [true]) (false :: replicateFalse w)

theorem matId_encodes {n : ℕ} (n_u w : List Bool) (hn : n_u.length = n) (hw : 1 ≤ w.length) :
    MatEncodes n_u w (matId n_u w) (1 : Matrix (Fin n) (Fin n) ℤ) := by
  apply buildMat_encodes n_u w hn _ _
  · intro i_u j_u
    rw [uEq_spec]
    split_ifs <;> simp [bitIf, padFalse_length, replicateFalse]
  · intro i j i_u j_u hi hj
    rw [uEq_spec, hi, hj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, bitIf, sVal, Matrix.one_apply_eq]
      rw [padFalse_val_of_le (by simpa using hw)]
      simp [binVal]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hne, bitIf, sVal, Matrix.one_apply_ne hij, replicateFalse, binVal_replicate_false]
  · intro i1 i2 j1 j2 hi hj
    rw [uEq_spec, uEq_spec, hi, hj]

theorem BitPoly.matId {m : ℕ} {n_u w : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) :
    BitPoly (fun v => BitPolyFaddeev.matId (n_u v) (w v)) := by
  -- Inner row builder: `(i_u, v) ↦ buildRow (fun j_u => ...) (n_u v)`
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyFaddeev.buildRow (fun j_u =>
        bitIf (BitPolyFaddeev.uEq (u 0) j_u)
          (false :: padFalse (w (fun k => u k.succ)) [true])
          (false :: replicateFalse (w (fun k => u k.succ))))
        (n_u (fun k => u k.succ))) := by
    obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
    exact BitPoly.buildRow (Cw + 1) Dw
      (BitPoly.comp hn (fun k => BitPoly.proj k.succ))
      (BitPoly.bitIf (BitPoly.uEq (BitPoly.proj 1) (BitPoly.proj 0))
        (BitPoly.cons false (BitPoly.padFalse (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ)) (BitPoly.const [true])))
        (BitPoly.cons false (BitPoly.replicateFalse (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ)))))
      (fun j_u u => by
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hlen : ∀ (cond a b : List Bool), a.length = (w (fun k => u k.succ)).length + 1 →
            b.length = (w (fun k => u k.succ)).length + 1 → (bitIf cond a b).length = (w (fun k => u k.succ)).length + 1 := by
          intro cond a b ha hb; cases cond with | nil => exact hb | cons c _ => cases c <;> simp [bitIf, ha, hb]
        rw [hlen _ _ _ (by simp [padFalse_length]) (by simp [replicateFalse])]
        have hw1 := hwb (fun k => u k.succ)
        have hml : tupleLen (fun k => u k.succ) ≤ tupleLen u := tupleLen_tail_le u
        have hpow : (tupleLen (fun k => u k.succ) + 1) ^ Dw ≤ (tupleLen u + j_u.length + 1) ^ Dw :=
          Nat.pow_le_pow_left (by omega) Dw
        have hw2 : (w (fun k => u k.succ)).length ≤ Cw * (tupleLen u + j_u.length + 1) ^ Dw :=
          hw1.trans (Nat.mul_le_mul_left Cw hpow)
        have h1 : 1 ≤ (tupleLen u + j_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
        nlinarith)
  obtain ⟨Cn, Dn, hnb⟩ := hn.length_poly
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  exact BitPoly.buildRow (Cn * (Cw + 1)) (Dn + Dw) hn hrow (fun i_u v => by
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [buildRow_length _ ((w v).length + 1) (fun j_u => by
      rw [uEq_spec]; split_ifs <;> simp [bitIf, padFalse_length, replicateFalse]) (n_u v)]
    have hn1 := hnb v
    have hw1 := hwb v
    have hpow1 : (tupleLen v + 1) ^ Dn ≤ (tupleLen v + i_u.length + 1) ^ Dn :=
      Nat.pow_le_pow_left (by omega) Dn
    have hpow2 : (tupleLen v + 1) ^ Dw ≤ (tupleLen v + i_u.length + 1) ^ Dw :=
      Nat.pow_le_pow_left (by omega) Dw
    have h1 : 1 ≤ (tupleLen v + i_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
    calc (n_u v).length * ((w v).length + 1)
        ≤ (Cn * (tupleLen v + i_u.length + 1) ^ Dn) * ((Cw + 1) * (tupleLen v + i_u.length + 1) ^ Dw) := by
          apply Nat.mul_le_mul (hn1.trans (Nat.mul_le_mul_left Cn hpow1))
          have hw2 : (w v).length ≤ Cw * (tupleLen v + i_u.length + 1) ^ Dw := hw1.trans (Nat.mul_le_mul_left Cw hpow2)
          nlinarith
      _ = Cn * (Cw + 1) * (tupleLen v + i_u.length + 1) ^ (Dn + Dw) := by rw [pow_add]; ring)

/-- Dot product of row `i_u` of `A` and column `j_u` of `B` over `r_u` in `0 .. c.length - 1`. -/
def matDotLoop (n_u w A B i_u j_u : List Bool) : List Bool → List Bool
  | [] => false :: replicateFalse w
  | _ :: rs =>
    let prev := matDotLoop n_u w A B i_u j_u rs
    let prod := sMul w (matGet n_u w A i_u rs) (matGet n_u w B rs j_u)
    sAdd w prev prod

theorem matDotLoop_length (n_u w A B i_u j_u c : List Bool) :
    (matDotLoop n_u w A B i_u j_u c).length = w.length + 1 := by
  cases c with
  | nil => simp [matDotLoop, replicateFalse]
  | cons _ _ => simp [matDotLoop, sAdd_length]

theorem matDotLoop_val {n : ℕ} (n_u w A_b B_b : List Bool)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : MatEncodes n_u w A_b A) (hB : MatEncodes n_u w B_b B)
    (i j : Fin n) (i_u j_u : List Bool) (hi : i_u.length = i.val) (hj : j_u.length = j.val)
    (hbound : ∀ k ≤ n,
      (∀ r : Fin n, (A i r).natAbs < 2 ^ w.length ∧ (B r j).natAbs < 2 ^ w.length ∧
        (A i r * B r j).natAbs < 2 ^ w.length) ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), A i r * B r j).natAbs < 2 ^ w.length)
    (c : List Bool) (hc : c.length ≤ n) :
    sVal (matDotLoop n_u w A_b B_b i_u j_u c) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < c.length), A i r * B r j := by
  induction c with
  | nil =>
    simp [matDotLoop, sVal, replicateFalse, binVal_replicate_false]
  | cons _ rs ih =>
    simp only [List.length_cons] at hc ⊢
    have hrs : rs.length < n := by omega
    have hprev := ih (by omega)
    let r0 : Fin n := ⟨rs.length, hrs⟩
    have hA_r := (hA.2.2 i r0 i_u rs hi rfl).2
    have hB_r := (hB.2.2 r0 j rs j_u rfl hj).2
    have hbr := (hbound (rs.length + 1) hc).1 r0
    have hprod : sVal (sMul w (matGet n_u w A_b i_u rs) (matGet n_u w B_b rs j_u)) = A i r0 * B r0 j := by
      rw [sMul_val_of_lt (by rw [hA_r]; exact hbr.1) (by rw [hB_r]; exact hbr.2.1)
        (by rw [hA_r, hB_r]; exact hbr.2.2), hA_r, hB_r]
    have hfilter : Finset.univ.filter (fun r : Fin n => r.val < rs.length + 1) =
        insert r0 (Finset.univ.filter (fun r : Fin n => r.val < rs.length)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, r0]
      omega
    have hnotmem : r0 ∉ Finset.univ.filter (fun r : Fin n => r.val < rs.length) := by
      simp [r0]
    have hsum_eq : ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < rs.length + 1), A i r * B r j =
        (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < rs.length), A i r * B r j) + A i r0 * B r0 j := by
      rw [hfilter, Finset.sum_insert hnotmem, add_comm]
    simp only [matDotLoop]
    rw [sAdd_val_of_lt (by rw [hprev]; exact (hbound rs.length (by omega)).2)
      (by rw [hprod]; exact hbr.2.2)
      (by rw [hprev, hprod, ← hsum_eq]; exact (hbound (rs.length + 1) hc).2),
      hprev, hprod, hsum_eq]

/-- Matrix multiplication `matMul n_u w A B` on fixed-width signed matrices. -/
def matMul (n_u w A B : List Bool) : List Bool :=
  buildMat n_u fun i_u j_u => matDotLoop n_u w A B i_u j_u n_u

theorem matMul_encodes {n : ℕ} (n_u w A_b B_b : List Bool)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : MatEncodes n_u w A_b A) (hB : MatEncodes n_u w B_b B)
    (hbound : ∀ (i j : Fin n) (k : ℕ), k ≤ n →
      (∀ r : Fin n, (A i r).natAbs < 2 ^ w.length ∧ (B r j).natAbs < 2 ^ w.length ∧
        (A i r * B r j).natAbs < 2 ^ w.length) ∧
      (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), A i r * B r j).natAbs < 2 ^ w.length) :
    MatEncodes n_u w (matMul n_u w A_b B_b) (A * B) := by
  apply buildMat_encodes n_u w hA.1 _ _
  · intro i_u j_u; exact matDotLoop_length n_u w A_b B_b i_u j_u n_u
  · intro i j i_u j_u hi hj
    rw [matDotLoop_val n_u w A_b B_b A B hA hB i j i_u j_u hi hj (hbound i j) n_u (le_of_eq hA.1)]
    have hfilt : Finset.univ.filter (fun r : Fin n => r.val < n_u.length) = Finset.univ := by
      ext r; simp [hA.1]
    rw [hfilt, Matrix.mul_apply]
  · intro i1 i2 j1 j2 hi hj
    suffices ∀ c, matDotLoop n_u w A_b B_b i1 j1 c = matDotLoop n_u w A_b B_b i2 j2 c from this n_u
    intro c; induction c with
    | nil => rfl
    | cons _ rs ih =>
      simp only [matDotLoop, ih, matGet, unaryMul_length, hi, hj, List.length_append]

theorem BitPoly.matDotLoop {m : ℕ} {n_u w A B i_u j_u c : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hA : BitPoly A) (hB : BitPoly B)
    (hi : BitPoly i_u) (hj : BitPoly j_u) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFaddeev.matDotLoop (n_u v) (w v) (A v) (B v) (i_u v) (j_u v) (c v)) := by
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  have h := BitPoly.fixedLoop (Cw + 1) Dw
    (clock := c)
    (init := fun v => false :: replicateFalse (w v))
    (step := fun u : Fin (m + 2) → List Bool =>
      let v := fun k : Fin m => u k.succ.succ
      BitPolyFaddeev.sAdd (w v) (u 1)
        (BitPolyFaddeev.sMul (w v)
          (BitPolyFaddeev.matGet (n_u v) (w v) (A v) (i_u v) (u 0))
          (BitPolyFaddeev.matGet (n_u v) (w v) (B v) (u 0) (j_u v))))
    hc
    (BitPoly.cons false (BitPoly.replicateFalse hw))
    (BitPoly.sAdd
      (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
      (BitPoly.proj 1)
      (BitPoly.sMul
        (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.matGet
          (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.comp hA (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.comp hi (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.proj 0))
        (BitPoly.matGet
          (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.comp hB (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.proj 0)
          (BitPoly.comp hj (fun k => BitPoly.proj k.succ.succ)))))
    (fun clk v => by
      have heq1 := fixedLoop_congr
        (f := fun cs acc => BitPolyFaddeev.sAdd (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1)
          (BitPolyFaddeev.sMul (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              (A (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              (i_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0))
            (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              (B (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
              ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
              (j_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ)))))
        (g := fun cs acc => BitPolyFaddeev.sAdd (w v) acc
          (BitPolyFaddeev.sMul (w v)
            (BitPolyFaddeev.matGet (n_u v) (w v) (A v) (i_u v) cs)
            (BitPolyFaddeev.matGet (n_u v) (w v) (B v) cs (j_u v))))
        (init := false :: replicateFalse (w v)) (fun _ _ => rfl) clk
      have heq2 : ∀ l, fixedLoop (fun cs acc => BitPolyFaddeev.sAdd (w v) acc
          (BitPolyFaddeev.sMul (w v)
            (BitPolyFaddeev.matGet (n_u v) (w v) (A v) (i_u v) cs)
            (BitPolyFaddeev.matGet (n_u v) (w v) (B v) cs (j_u v))))
          (false :: replicateFalse (w v)) l =
          BitPolyFaddeev.matDotLoop (n_u v) (w v) (A v) (B v) (i_u v) (j_u v) l := by
        intro l; induction l with
        | nil => rfl
        | cons _ rs ih => simp only [fixedLoop, BitPolyFaddeev.matDotLoop, ih]
      rw [heq1, heq2, matDotLoop_length]
      have hw1 := hwb v
      have hpow : (tupleLen v + 1) ^ Dw ≤ (clk.length + tupleLen v + 1) ^ Dw :=
        Nat.pow_le_pow_left (by omega) Dw
      have hw2 : (w v).length ≤ Cw * (clk.length + tupleLen v + 1) ^ Dw :=
        hw1.trans (Nat.mul_le_mul_left Cw hpow)
      have h1 : 1 ≤ (clk.length + tupleLen v + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
      nlinarith)
  exact h.of_eq fun v => by
    have heq1 := fixedLoop_congr
      (f := fun cs acc => BitPolyFaddeev.sAdd (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
        ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1)
        (BitPolyFaddeev.sMul (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (A (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (i_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0))
          (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (B (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
            (j_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ)))))
      (g := fun cs acc => BitPolyFaddeev.sAdd (w v) acc
        (BitPolyFaddeev.sMul (w v)
          (BitPolyFaddeev.matGet (n_u v) (w v) (A v) (i_u v) cs)
          (BitPolyFaddeev.matGet (n_u v) (w v) (B v) cs (j_u v))))
      (init := false :: replicateFalse (w v)) (fun _ _ => rfl) (c v)
    have heq2 : ∀ l, fixedLoop (fun cs acc => BitPolyFaddeev.sAdd (w v) acc
        (BitPolyFaddeev.sMul (w v)
          (BitPolyFaddeev.matGet (n_u v) (w v) (A v) (i_u v) cs)
          (BitPolyFaddeev.matGet (n_u v) (w v) (B v) cs (j_u v))))
        (false :: replicateFalse (w v)) l =
        BitPolyFaddeev.matDotLoop (n_u v) (w v) (A v) (B v) (i_u v) (j_u v) l := by
      intro l; induction l with
      | nil => rfl
      | cons _ rs ih => simp only [fixedLoop, BitPolyFaddeev.matDotLoop, ih]
    rw [heq1, heq2]

theorem BitPoly.matMul {m : ℕ} {n_u w A B : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hA : BitPoly A) (hB : BitPoly B) :
    BitPoly (fun v => BitPolyFaddeev.matMul (n_u v) (w v) (A v) (B v)) := by
  obtain ⟨Cn, Dn, hnb⟩ := hn.length_poly
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyFaddeev.buildRow (fun j_u =>
        BitPolyFaddeev.matDotLoop (n_u (fun k => u k.succ)) (w (fun k => u k.succ))
          (A (fun k => u k.succ)) (B (fun k => u k.succ)) (u 0) j_u (n_u (fun k => u k.succ)))
        (n_u (fun k => u k.succ))) :=
    BitPoly.buildRow (Cw + 1) Dw
      (BitPoly.comp hn (fun k => BitPoly.proj k.succ))
      (BitPoly.matDotLoop
        (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.comp hA (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.comp hB (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.proj 1) (BitPoly.proj 0)
        (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ)))
      (fun j_u u => by
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [matDotLoop_length]
        have hw1 := hwb (fun k => u k.succ)
        have hml : tupleLen (fun k => u k.succ) ≤ tupleLen u := tupleLen_tail_le u
        have hpow : (tupleLen (fun k => u k.succ) + 1) ^ Dw ≤ (tupleLen u + j_u.length + 1) ^ Dw :=
          Nat.pow_le_pow_left (by omega) Dw
        have hw2 : (w (fun k => u k.succ)).length ≤ Cw * (tupleLen u + j_u.length + 1) ^ Dw :=
          hw1.trans (Nat.mul_le_mul_left Cw hpow)
        have h1 : 1 ≤ (tupleLen u + j_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
        nlinarith)
  exact BitPoly.buildRow (Cn * (Cw + 1)) (Dn + Dw) hn hrow (fun i_u v => by
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [buildRow_length _ ((w v).length + 1) (fun j_u => matDotLoop_length _ _ _ _ _ _ _) (n_u v)]
    have hn1 := hnb v
    have hw1 := hwb v
    have hpow1 : (tupleLen v + 1) ^ Dn ≤ (tupleLen v + i_u.length + 1) ^ Dn :=
      Nat.pow_le_pow_left (by omega) Dn
    have hpow2 : (tupleLen v + 1) ^ Dw ≤ (tupleLen v + i_u.length + 1) ^ Dw :=
      Nat.pow_le_pow_left (by omega) Dw
    have h1 : 1 ≤ (tupleLen v + i_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
    calc (n_u v).length * ((w v).length + 1)
        ≤ (Cn * (tupleLen v + i_u.length + 1) ^ Dn) * ((Cw + 1) * (tupleLen v + i_u.length + 1) ^ Dw) := by
          apply Nat.mul_le_mul (hn1.trans (Nat.mul_le_mul_left Cn hpow1))
          have hw2 : (w v).length ≤ Cw * (tupleLen v + i_u.length + 1) ^ Dw := hw1.trans (Nat.mul_le_mul_left Cw hpow2)
          nlinarith
      _ = Cn * (Cw + 1) * (tupleLen v + i_u.length + 1) ^ (Dn + Dw) := by rw [pow_add]; ring)

/-- Trace of a fixed-width signed `n × n` matrix `P`. -/
def matTraceLoop (n_u w P : List Bool) : List Bool → List Bool
  | [] => false :: replicateFalse w
  | _ :: rs => sAdd w (matTraceLoop n_u w P rs) (matGet n_u w P rs rs)

def matTrace (n_u w P : List Bool) : List Bool :=
  matTraceLoop n_u w P n_u

theorem matTraceLoop_length (n_u w P c : List Bool) :
    (matTraceLoop n_u w P c).length = w.length + 1 := by
  cases c with
  | nil => simp [matTraceLoop, replicateFalse]
  | cons _ _ => simp [matTraceLoop, sAdd_length]

theorem matTrace_val {n : ℕ} (n_u w P_b : List Bool) (P : Matrix (Fin n) (Fin n) ℤ)
    (hP : MatEncodes n_u w P_b P)
    (hbound : ∀ k ≤ n,
      (∀ i : Fin n, (P i i).natAbs < 2 ^ w.length) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), P i i).natAbs < 2 ^ w.length) :
    sVal (matTrace n_u w P_b) = Matrix.trace P := by
  have hloop : ∀ c : List Bool, c.length ≤ n →
      sVal (matTraceLoop n_u w P_b c) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < c.length), P i i := by
    intro c
    induction c with
    | nil => intro _; simp [matTraceLoop, sVal, replicateFalse, binVal_replicate_false]
    | cons _ rs ih =>
      intro hc
      simp only [List.length_cons] at hc ⊢
      have hrs : rs.length < n := by omega
      have hprev := ih (by omega)
      let i0 : Fin n := ⟨rs.length, hrs⟩
      have hPi := (hP.2.2 i0 i0 rs rs rfl rfl).2
      have hfilter : Finset.univ.filter (fun i : Fin n => i.val < rs.length + 1) =
          insert i0 (Finset.univ.filter (fun i : Fin n => i.val < rs.length)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i0]
        omega
      have hnotmem : i0 ∉ Finset.univ.filter (fun i : Fin n => i.val < rs.length) := by simp [i0]
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < rs.length + 1), P i i =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < rs.length), P i i) + P i0 i0 := by
        rw [hfilter, Finset.sum_insert hnotmem, add_comm]
      simp only [matTraceLoop]
      rw [sAdd_val_of_lt (by rw [hprev]; exact (hbound rs.length (by omega)).2)
        (by rw [hPi]; exact (hbound (rs.length + 1) hc).1 i0)
        (by rw [hprev, hPi, ← hsum_eq]; exact (hbound (rs.length + 1) hc).2),
        hprev, hPi, hsum_eq]
  unfold matTrace
  rw [hloop n_u (le_of_eq hP.1)]
  have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n_u.length) = Finset.univ := by
    ext i; simp [hP.1]
  rw [hfilt]; rfl

theorem BitPoly.matTrace {m : ℕ} {n_u w P : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hP : BitPoly P) :
    BitPoly (fun v => BitPolyFaddeev.matTrace (n_u v) (w v) (P v)) := by
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  have h := BitPoly.fixedLoop (Cw + 1) Dw
    (clock := n_u)
    (init := fun v => false :: replicateFalse (w v))
    (step := fun u : Fin (m + 2) → List Bool =>
      let v := fun k : Fin m => u k.succ.succ
      BitPolyFaddeev.sAdd (w v) (u 1) (BitPolyFaddeev.matGet (n_u v) (w v) (P v) (u 0) (u 0)))
    hn
    (BitPoly.cons false (BitPoly.replicateFalse hw))
    (BitPoly.sAdd
      (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
      (BitPoly.proj 1)
      (BitPoly.matGet
        (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.comp hP (fun k => BitPoly.proj k.succ.succ))
        (BitPoly.proj 0) (BitPoly.proj 0)))
    (fun clk v => by
      have heq1 := fixedLoop_congr
        (f := fun cs acc => BitPolyFaddeev.sAdd (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1)
          (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (P (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)))
        (g := fun cs acc => BitPolyFaddeev.sAdd (w v) acc
          (BitPolyFaddeev.matGet (n_u v) (w v) (P v) cs cs))
        (init := false :: replicateFalse (w v)) (fun _ _ => rfl) clk
      have heq2 : ∀ l, fixedLoop (fun cs acc => BitPolyFaddeev.sAdd (w v) acc
          (BitPolyFaddeev.matGet (n_u v) (w v) (P v) cs cs))
          (false :: replicateFalse (w v)) l =
          BitPolyFaddeev.matTraceLoop (n_u v) (w v) (P v) l := by
        intro l; induction l with
        | nil => rfl
        | cons _ rs ih => simp only [fixedLoop, BitPolyFaddeev.matTraceLoop, ih]
      rw [heq1, heq2, matTraceLoop_length]
      have hw1 := hwb v
      have hpow : (tupleLen v + 1) ^ Dw ≤ (clk.length + tupleLen v + 1) ^ Dw :=
        Nat.pow_le_pow_left (by omega) Dw
      have hw2 : (w v).length ≤ Cw * (clk.length + tupleLen v + 1) ^ Dw :=
        hw1.trans (Nat.mul_le_mul_left Cw hpow)
      have h1 : 1 ≤ (clk.length + tupleLen v + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
      nlinarith)
  exact h.of_eq fun v => by
    have heq1 := fixedLoop_congr
      (f := fun cs acc => BitPolyFaddeev.sAdd (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
        ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1)
        (BitPolyFaddeev.matGet (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          (P (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)))
      (g := fun cs acc => BitPolyFaddeev.sAdd (w v) acc
        (BitPolyFaddeev.matGet (n_u v) (w v) (P v) cs cs))
      (init := false :: replicateFalse (w v)) (fun _ _ => rfl) (n_u v)
    have heq2 : ∀ l, fixedLoop (fun cs acc => BitPolyFaddeev.sAdd (w v) acc
        (BitPolyFaddeev.matGet (n_u v) (w v) (P v) cs cs))
        (false :: replicateFalse (w v)) l =
        BitPolyFaddeev.matTraceLoop (n_u v) (w v) (P v) l := by
      intro l; induction l with
      | nil => rfl
      | cons _ rs ih => simp only [fixedLoop, BitPolyFaddeev.matTraceLoop, ih]
    rw [heq1, heq2]; rfl

/-- Add scalar `c` to the diagonal of `P` (`P + c • I`). -/
def matAddDiag (n_u w P c : List Bool) : List Bool :=
  buildMat n_u fun i_u j_u =>
    let entry := sPad w (matGet n_u w P i_u j_u)
    bitIf (uEq i_u j_u) (sAdd w entry c) entry

theorem matAddDiag_encodes {n : ℕ} (n_u w P_b c_b : List Bool)
    (P : Matrix (Fin n) (Fin n) ℤ) (c : ℤ)
    (hP : MatEncodes n_u w P_b P)
    (hc_val : sVal c_b = c)
    (hbound : c.natAbs < 2 ^ w.length ∧
      ∀ i j : Fin n, (P i j).natAbs < 2 ^ w.length ∧ (i = j → (P i j + c).natAbs < 2 ^ w.length)) :
    MatEncodes n_u w (matAddDiag n_u w P_b c_b) (P + c • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  apply buildMat_encodes n_u w hP.1 _ _
  · intro i_u j_u
    rw [uEq_spec]
    split_ifs <;> simp [bitIf, sAdd_length, sPad_length]
  · intro i j i_u j_u hi hj
    have hget := (hP.2.2 i j i_u j_u hi hj).2
    have hpad : sVal (sPad w (matGet n_u w P_b i_u j_u)) = P i j := by
      rw [sPad_val_of_lt (by rw [hget]; exact (hbound.2 i j).1), hget]
    rw [uEq_spec, hi, hj]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, bitIf, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [sAdd_val_of_lt (by rw [hpad]; exact (hbound.2 i i).1)
        (by rw [hc_val]; exact hbound.1)
        (by rw [hpad, hc_val]; exact (hbound.2 i i).2 rfl),
        hpad, hc_val]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
      simp [hne, bitIf, hpad]
  · intro i1 i2 j1 j2 hi hj
    dsimp only
    unfold matGet
    simp only [uEq_spec, hi, hj, unaryMul_length, List.length_append]

theorem BitPoly.matAddDiag {m : ℕ} {n_u w P c : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hP : BitPoly P) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFaddeev.matAddDiag (n_u v) (w v) (P v) (c v)) := by
  obtain ⟨Cn, Dn, hnb⟩ := hn.length_poly
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  have hrow : BitPoly (fun u : Fin (m + 1) → List Bool =>
      BitPolyFaddeev.buildRow (fun j_u =>
        let v := fun k : Fin m => u k.succ
        let entry := BitPolyFaddeev.sPad (w v) (BitPolyFaddeev.matGet (n_u v) (w v) (P v) (u 0) j_u)
        bitIf (BitPolyFaddeev.uEq (u 0) j_u) (BitPolyFaddeev.sAdd (w v) entry (c v)) entry)
        (n_u (fun k => u k.succ))) :=
    BitPoly.buildRow (Cw + 1) Dw
      (BitPoly.comp hn (fun k => BitPoly.proj k.succ))
      (BitPoly.let_bind
        (BitPoly.sPad
          (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
          (BitPoly.matGet
            (BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ))
            (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ))
            (BitPoly.comp hP (fun k => BitPoly.proj k.succ.succ))
            (BitPoly.proj 1) (BitPoly.proj 0)))
        (BitPoly.bitIf
          (BitPoly.uEq (BitPoly.proj 2) (BitPoly.proj 1))
          (BitPoly.sAdd
            (BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ.succ))
            (BitPoly.proj 0)
            (BitPoly.comp hc (fun k => BitPoly.proj k.succ.succ.succ)))
          (BitPoly.proj 0)))
      (fun j_u u => by
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hlen : ∀ (cond a b : List Bool), a.length = (w (fun k => u k.succ)).length + 1 →
            b.length = (w (fun k => u k.succ)).length + 1 → (bitIf cond a b).length = (w (fun k => u k.succ)).length + 1 := by
          intro cond a b ha hb; cases cond with | nil => exact hb | cons c _ => cases c <;> simp [bitIf, ha, hb]
        rw [hlen _ _ _ (sAdd_length _ _ _) (sPad_length _ _)]
        have hw1 := hwb (fun k => u k.succ)
        have hml : tupleLen (fun k => u k.succ) ≤ tupleLen u := tupleLen_tail_le u
        have hpow : (tupleLen (fun k => u k.succ) + 1) ^ Dw ≤ (tupleLen u + j_u.length + 1) ^ Dw :=
          Nat.pow_le_pow_left (by omega) Dw
        have hw2 : (w (fun k => u k.succ)).length ≤ Cw * (tupleLen u + j_u.length + 1) ^ Dw :=
          hw1.trans (Nat.mul_le_mul_left Cw hpow)
        have h1 : 1 ≤ (tupleLen u + j_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
        nlinarith)
  exact BitPoly.buildRow (Cn * (Cw + 1)) (Dn + Dw) hn hrow (fun i_u v => by
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [buildRow_length _ ((w v).length + 1) (fun j_u => by
      rw [uEq_spec]; split_ifs <;> simp [bitIf, sAdd_length, sPad_length]) (n_u v)]
    have hn1 := hnb v
    have hw1 := hwb v
    have hpow1 : (tupleLen v + 1) ^ Dn ≤ (tupleLen v + i_u.length + 1) ^ Dn :=
      Nat.pow_le_pow_left (by omega) Dn
    have hpow2 : (tupleLen v + 1) ^ Dw ≤ (tupleLen v + i_u.length + 1) ^ Dw :=
      Nat.pow_le_pow_left (by omega) Dw
    have h1 : 1 ≤ (tupleLen v + i_u.length + 1) ^ Dw := Nat.one_le_pow _ _ (by omega)
    calc (n_u v).length * ((w v).length + 1)
        ≤ (Cn * (tupleLen v + i_u.length + 1) ^ Dn) * ((Cw + 1) * (tupleLen v + i_u.length + 1) ^ Dw) := by
          apply Nat.mul_le_mul (hn1.trans (Nat.mul_le_mul_left Cn hpow1))
          have hw2 : (w v).length ≤ Cw * (tupleLen v + i_u.length + 1) ^ Dw := hw1.trans (Nat.mul_le_mul_left Cw hpow2)
          nlinarith
      _ = Cn * (Cw + 1) * (tupleLen v + i_u.length + 1) ^ (Dn + Dw) := by rw [pow_add]; ring)

/-! ## Part 3: Full `BitPoly` Faddeev-LeVerrier Characteristic Polynomial -/

/-- One step of the `BitPoly` Faddeev-LeVerrier loop:
state is `packPair B_bits encCoeffs_bits`, where `encCoeffs_bits = (revCoeffs).flatMap encodeInt`. -/
def faddeevStepBits (n_u w A_b cs acc : List Bool) : List Bool :=
  let B_b := unpackFst acc
  let encCoeffs := unpackSnd acc
  let P_b := matMul n_u w A_b B_b
  let tr_b := matTrace n_u w P_b
  let k_bin := unaryToBinLoop (true :: cs)
  let c_b := sDivNat w (sNeg w tr_b) k_bin
  let B_next := matAddDiag n_u w P_b c_b
  packPair B_next (encodeIntFromSigned c_b ++ encCoeffs)

/-- Iterated `BitPoly` Faddeev-LeVerrier loop. -/
def faddeevLoopBits (n_u w A_b : List Bool) : List Bool → List Bool
  | [] => packPair (matId n_u w) (encodeIntFromSigned (false :: padFalse w [true]))
  | _ :: cs => faddeevStepBits n_u w A_b cs (faddeevLoopBits n_u w A_b cs)

/-- Full `BitPoly` Faddeev-LeVerrier characteristic polynomial encoder:
outputs `encodeList encodeInt (faddeevCharpoly A)`. -/
def faddeevCharpolyBits (n_u w A_b : List Bool) : List Bool :=
  let encCoeffs := unpackSnd (faddeevLoopBits n_u w A_b n_u)
  let lenEnc := encodeNatFromBin (unaryToBinLoop (true :: n_u))
  lenEnc ++ encCoeffs

private lemma encodeIntFromSigned_length_le (w x : List Bool) (hx : x.length = w.length + 1) :
    (encodeIntFromSigned x).length ≤ 2 * w.length + 5 := by
  rw [encodeIntFromSigned_eq]
  unfold EntropyGames.encodeInt
  simp only [List.length_cons]
  have h1 := EntropyGames.encodeNat_length_le (sVal x).natAbs
  have h2 : (sVal x).natAbs < 2 ^ w.length := by
    cases x with
    | nil => simp at hx
    | cons neg mag =>
      simp only [List.length_cons] at hx
      have hm : mag.length = w.length := by omega
      have hlt := binVal_lt_two_pow mag
      rw [hm] at hlt
      cases neg <;> simpa [sVal] using hlt
  have hlog : Nat.log 2 (sVal x).natAbs ≤ w.length := by
    by_cases h0 : (sVal x).natAbs = 0
    · simp [h0]
    · have := Nat.log_lt_of_lt_pow h0 h2
      omega
  omega

private lemma faddeevLoopBits_length_bound (n_u w A_b c : List Bool) :
    (unpackFst (faddeevLoopBits n_u w A_b c)).length = n_u.length * n_u.length * (w.length + 1) ∧
    (unpackSnd (faddeevLoopBits n_u w A_b c)).length ≤ (c.length + 1) * (2 * w.length + 5) := by
  induction c with
  | nil =>
    simp only [faddeevLoopBits, unpackFst_packPair, unpackSnd_packPair, List.length_nil, zero_add, one_mul]
    refine ⟨?_, ?_⟩
    · unfold matId buildMat
      rw [buildRow_length _ (n_u.length * (w.length + 1)) (fun i_u =>
        buildRow_length _ (w.length + 1) (fun j_u => by
          dsimp only; rw [uEq_spec]; split_ifs <;> simp [bitIf, padFalse_length, replicateFalse]) n_u) n_u]
      ring
    · exact encodeIntFromSigned_length_le w _ (by simp [padFalse_length])
  | cons _ cs ih =>
    simp only [faddeevLoopBits, faddeevStepBits, unpackFst_packPair, unpackSnd_packPair,
      List.length_append, List.length_cons]
    refine ⟨?_, ?_⟩
    · unfold matAddDiag buildMat
      rw [buildRow_length _ (n_u.length * (w.length + 1)) (fun i_u =>
        buildRow_length _ (w.length + 1) (fun j_u => by
          dsimp only; rw [uEq_spec]; split_ifs <;> simp [bitIf, sAdd_length, sPad_length]) n_u) n_u]
      ring
    · have h1 := encodeIntFromSigned_length_le w
        (sDivNat w (sNeg w (matTrace n_u w (matMul n_u w A_b (unpackFst (faddeevLoopBits n_u w A_b cs)))))
          (unaryToBinLoop (true :: cs)))
        (sDivNat_length w _ _)
      have h2 := ih.2
      nlinarith

/-- Exact correctness of `faddeevCharpolyBits`: whenever `A_b` encodes `A` at width `w`
with `((n + 1)^2 * (M + 1))^n < 2^w.length` and `n < 2^w.length`,
`faddeevCharpolyBits n_u w A_b = encodeList encodeInt (faddeevCharpoly A)`. -/
theorem faddeevCharpolyBits_eq_encodeList {n M : ℕ} (n_u w A_b : List Bool)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hA_enc : MatEncodes n_u w A_b A)
    (hA_bound : ∀ i j, (A i j).natAbs ≤ M)
    (hW : ((n + 1) ^ 2 * (M + 1)) ^ n < 2 ^ w.length)
    (hw1 : 1 ≤ w.length) :
    faddeevCharpolyBits n_u w A_b = EntropyGames.encodeList EntropyGames.encodeInt (faddeevCharpoly A) := by
  have hloop : ∀ c : List Bool, c.length ≤ n →
      MatEncodes n_u w (unpackFst (faddeevLoopBits n_u w A_b c)) (faddeevIter A c.length).1 ∧
      unpackSnd (faddeevLoopBits n_u w A_b c) = (faddeevIter A c.length).2.flatMap EntropyGames.encodeInt := by
    intro c
    induction c with
    | nil =>
      intro _
      simp only [faddeevLoopBits, unpackFst_packPair, unpackSnd_packPair, List.length_nil, faddeevIter,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine ⟨matId_encodes n_u w hA_enc.1 hw1, ?_⟩
      rw [encodeIntFromSigned_eq]
      congr 1
      simp only [sVal]
      rw [padFalse_val_of_le (by simpa using hw1)]
      simp [binVal]
    | cons _ cs ih =>
      intro hc
      simp only [List.length_cons] at hc ⊢
      have hcs : cs.length < n := by omega
      obtain ⟨hB_enc, hC_eq⟩ := ih (by omega)
      have hiter_eq := faddeevIter_eq A cs.length (by omega)
      have hB_eq : (faddeevIter A cs.length).1 = charB A cs.length := by rw [hiter_eq]
      rw [hB_eq] at hB_enc
      obtain ⟨hBk_bound, _⟩ := faddeev_entry_bound A M hA_bound cs.length (by omega)
      set R := ((n + 1) ^ 2 * (M + 1)) ^ cs.length
      have hR_step : ((n + 1) ^ 2 * (M + 1)) * R ≤ ((n + 1) ^ 2 * (M + 1)) ^ n := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by positivity) hc
      have hR_lt : ((n + 1) ^ 2 * (M + 1)) * R < 2 ^ w.length := lt_of_le_of_lt hR_step hW
      have h1_le_R : 1 ≤ R := Nat.one_le_pow _ _ (by positivity)
      -- Bounds for `matMul`
      have hmul_bound : ∀ (i j : Fin n) (k : ℕ), k ≤ n →
          (∀ r : Fin n, (A i r).natAbs < 2 ^ w.length ∧ (charB A cs.length r j).natAbs < 2 ^ w.length ∧
            (A i r * charB A cs.length r j).natAbs < 2 ^ w.length) ∧
          (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), A i r * charB A cs.length r j).natAbs < 2 ^ w.length := by
        intro i j k hk
        refine ⟨fun r => ?_, ?_⟩
        · have h1 : (A i r).natAbs ≤ M := hA_bound i r
          have h2 : (charB A cs.length r j).natAbs ≤ R := hBk_bound r j
          have h3 : (A i r * charB A cs.length r j).natAbs ≤ M * R := by
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul h1 h2
          have hnn : n * n < (n + 1) ^ 2 := by nlinarith
          have hbase_R : (n + 1) ^ 2 * (M + 1) ≤ (n + 1) ^ 2 * (M + 1) * R := Nat.le_mul_of_pos_right _ h1_le_R
          have hm_lt : M < (n + 1) ^ 2 * (M + 1) := by nlinarith
          have hm1 : M < (n + 1) ^ 2 * (M + 1) * R := lt_of_lt_of_le hm_lt hbase_R
          have hsq2 : 2 ≤ (n + 1) ^ 2 := by
            have hn1 : 1 ≤ n := by omega
            nlinarith
          have hgt1 : 1 < (n + 1) ^ 2 * (M + 1) := by nlinarith
          have hr1 : R < (n + 1) ^ 2 * (M + 1) * R := by nlinarith
          have hmr : M * R < (n + 1) ^ 2 * (M + 1) * R := Nat.mul_lt_mul_of_pos_right hm_lt h1_le_R
          exact ⟨by omega, by omega, by omega⟩
        · calc (∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), A i r * charB A cs.length r j).natAbs
              ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), (A i r * charB A cs.length r j).natAbs :=
                natAbs_sum_le _ _
            _ ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin n => r.val < k), M * R :=
                Finset.sum_le_sum fun r _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA_bound i r) (hBk_bound r j)
            _ = (Finset.univ.filter (fun r : Fin n => r.val < k)).card * (M * R) := by simp
            _ ≤ n * (M * R) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
            _ < (n + 1) ^ 2 * (M + 1) * R := by
                have hnm2 : n * (n * M) < (n + 1) ^ 2 * (M + 1) := by
                  have hnn : n * n < (n + 1) ^ 2 := by nlinarith
                  calc n * (n * M) = (n * n) * M := by ring
                    _ < (n + 1) ^ 2 * (M + 1) := by nlinarith
                have hn1 : 1 ≤ n := by omega
                have hle1 : n * (M * R) ≤ n * (n * M) * R := by
                  have : n * M ≤ n * (n * M) := by
                    calc n * M = 1 * (n * M) := by ring
                      _ ≤ n * (n * M) := Nat.mul_le_mul_right _ hn1
                  calc n * (M * R) = (n * M) * R := by ring
                    _ ≤ (n * (n * M)) * R := Nat.mul_le_mul_right R this
                calc n * (M * R) ≤ n * (n * M) * R := hle1
                  _ < (n + 1) ^ 2 * (M + 1) * R := Nat.mul_lt_mul_of_pos_right hnm2 h1_le_R
            _ < 2 ^ w.length := hR_lt
      have hP_enc := matMul_encodes n_u w A_b (unpackFst (faddeevLoopBits n_u w A_b cs)) A (charB A cs.length)
        hA_enc hB_enc hmul_bound
      have hP_entry : ∀ i j : Fin n, ((A * charB A cs.length) i j).natAbs ≤ n * M * R := by
        intro i j
        rw [Matrix.mul_apply]
        calc (∑ r : Fin n, A i r * charB A cs.length r j).natAbs
            ≤ ∑ r : Fin n, (A i r * charB A cs.length r j).natAbs := natAbs_sum_le _ _
          _ ≤ ∑ _r : Fin n, M * R :=
              Finset.sum_le_sum fun r _ => by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA_bound i r) (hBk_bound r j)
          _ = n * (M * R) := by simp
          _ = n * M * R := by ring
      -- Bounds for `matTrace`
      have htr_bound : ∀ k ≤ n,
          (∀ i : Fin n, ((A * charB A cs.length) i i).natAbs < 2 ^ w.length) ∧
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (A * charB A cs.length) i i).natAbs < 2 ^ w.length := by
        intro k hk
        refine ⟨fun i => ?_, ?_⟩
        · have := hP_entry i i
          have hnm : n * M < (n + 1) ^ 2 * (M + 1) := by
            have hn2 : n < (n + 1) ^ 2 := by nlinarith
            nlinarith
          have : n * M * R < (n + 1) ^ 2 * (M + 1) * R := Nat.mul_lt_mul_of_pos_right hnm h1_le_R
          omega
        · calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (A * charB A cs.length) i i).natAbs
              ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), ((A * charB A cs.length) i i).natAbs :=
                natAbs_sum_le _ _
            _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), n * M * R :=
                Finset.sum_le_sum fun i _ => hP_entry i i
            _ = (Finset.univ.filter (fun i : Fin n => i.val < k)).card * (n * M * R) := by simp
            _ ≤ n * (n * M * R) := Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
            _ < (n + 1) ^ 2 * (M + 1) * R := by
                have hnm2 : n * (n * M) < (n + 1) ^ 2 * (M + 1) := by
                  have hnn : n * n < (n + 1) ^ 2 := by nlinarith
                  calc n * (n * M) = (n * n) * M := by ring
                    _ < (n + 1) ^ 2 * (M + 1) := by nlinarith
                calc _ ≤ n * (n * M) * R := by nlinarith
                  _ < (n + 1) ^ 2 * (M + 1) * R := Nat.mul_lt_mul_of_pos_right hnm2 h1_le_R
            _ < 2 ^ w.length := hR_lt
      have htr_val := matTrace_val n_u w _ (A * charB A cs.length) hP_enc htr_bound
      have htr_abs : (Matrix.trace (A * charB A cs.length)).natAbs < 2 ^ w.length := by
        have h1 := (htr_bound n le_rfl).2
        have hfilt : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
          ext i; simp
        rwa [hfilt] at h1
      have hneg_val : sVal (sNeg w (matTrace n_u w (matMul n_u w A_b (unpackFst (faddeevLoopBits n_u w A_b cs))))) =
          -(Matrix.trace (A * charB A cs.length)) := by
        rw [sNeg_val_of_lt (by rw [htr_val]; exact htr_abs), htr_val]
      have hk_val : binVal (unaryToBinLoop (true :: cs)) = cs.length + 1 := by
        rw [unaryToBinLoop_val]; simp
      have hk_lt : binVal (unaryToBinLoop (true :: cs)) < 2 ^ w.length := by
        rw [hk_val]
        have hcs_lt : cs.length + 1 < (n + 1) ^ 2 * (M + 1) := by
          have hn2 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
          nlinarith
        have : cs.length + 1 < (n + 1) ^ 2 * (M + 1) * R := lt_of_lt_of_le hcs_lt (Nat.le_mul_of_pos_right _ h1_le_R)
        omega
      have hdvd : ((binVal (unaryToBinLoop (true :: cs)) : ℤ)) ∣
          sVal (sNeg w (matTrace n_u w (matMul n_u w A_b (unpackFst (faddeevLoopBits n_u w A_b cs))))) := by
        rw [hneg_val, hk_val]
        refine ⟨A.charpoly.coeff (n - (cs.length + 1)), ?_⟩
        have hid := faddeev_trace_identity A cs.length hcs
        linarith
      have hc_val : sVal (sDivNat w (sNeg w (matTrace n_u w (matMul n_u w A_b (unpackFst (faddeevLoopBits n_u w A_b cs)))))
          (unaryToBinLoop (true :: cs))) = -(Matrix.trace (A * charB A cs.length)) / ((cs.length + 1 : ℕ) : ℤ) := by
        rw [sDivNat_val_of_dvd (by rw [hneg_val, Int.natAbs_neg]; exact htr_abs) (by rw [hk_val]; omega) hk_lt hdvd,
          hneg_val, hk_val]
      have hc_eq_coeff : -(Matrix.trace (A * charB A cs.length)) / ((cs.length + 1 : ℕ) : ℤ) =
          A.charpoly.coeff (n - (cs.length + 1)) := faddeev_div_exact A cs.length hcs
      have hc_bound_next := faddeev_entry_bound A M hA_bound (cs.length + 1) hc
      have hnext_lt : ((n + 1) ^ 2 * (M + 1)) ^ (cs.length + 1) < 2 ^ w.length := by
        rw [pow_succ']; exact hR_lt
      have hdiag_bound : ((-(Matrix.trace (A * charB A cs.length)) / ((cs.length + 1 : ℕ) : ℤ))).natAbs < 2 ^ w.length ∧
          ∀ i j : Fin n, ((A * charB A cs.length) i j).natAbs < 2 ^ w.length ∧
            (i = j → ((A * charB A cs.length) i j +
              -(Matrix.trace (A * charB A cs.length)) / ((cs.length + 1 : ℕ) : ℤ)).natAbs < 2 ^ w.length) := by
        refine ⟨by rw [hc_eq_coeff]; exact lt_of_le_of_lt hc_bound_next.2 hnext_lt, fun i j => ⟨?_, fun hij => ?_⟩⟩
        · have := hP_entry i j
          have hnm : n * M < (n + 1) ^ 2 * (M + 1) := by
            have hn2 : n < (n + 1) ^ 2 := by nlinarith
            nlinarith
          have : n * M * R < (n + 1) ^ 2 * (M + 1) * R := Nat.mul_lt_mul_of_pos_right hnm h1_le_R
          omega
        · subst hij
          rw [hc_eq_coeff]
          have hBnext := hc_bound_next.1 i i
          simp only [charB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hBnext
          exact lt_of_le_of_lt hBnext hnext_lt
      simp only [faddeevLoopBits, faddeevStepBits, unpackFst_packPair, unpackSnd_packPair,
        faddeevIter, faddeevStep, hB_eq, List.flatMap_cons]
      refine ⟨?_, ?_⟩
      · exact matAddDiag_encodes n_u w _ _ (A * charB A cs.length) _ hP_enc hc_val hdiag_bound
      · rw [encodeIntFromSigned_eq, hc_val, hC_eq]
  unfold faddeevCharpolyBits faddeevCharpoly EntropyGames.encodeList
  dsimp only
  rw [(hloop n_u (le_of_eq hA_enc.1)).2, hA_enc.1, encodeNatFromBin_eq, unaryToBinLoop_val,
    List.length_cons, hA_enc.1]
  congr 2
  exact (faddeevCharpoly_length A).symm

theorem BitPoly.faddeevCharpolyBits {m : ℕ} {n_u w A_b : (Fin m → List Bool) → List Bool}
    (hn : BitPoly n_u) (hw : BitPoly w) (hA : BitPoly A_b) :
    BitPoly (fun v => BitPolyFaddeev.faddeevCharpolyBits (n_u v) (w v) (A_b v)) := by
  obtain ⟨Cn, Dn, hnb⟩ := hn.length_poly
  obtain ⟨Cw, Dw, hwb⟩ := hw.length_poly
  have hloop : BitPoly (fun v => faddeevLoopBits (n_u v) (w v) (A_b v) (n_u v)) := by
    have hstep : BitPoly (fun u : Fin (m + 2) → List Bool =>
        let v := fun k : Fin m => u k.succ.succ
        faddeevStepBits (n_u v) (w v) (A_b v) (u 0) (u 1)) := by
      -- Build step cleanly via `let_bind`
      have hn' := BitPoly.comp hn (fun k => BitPoly.proj k.succ.succ)
      have hw' := BitPoly.comp hw (fun k => BitPoly.proj k.succ.succ)
      have hA' := BitPoly.comp hA (fun k => BitPoly.proj k.succ.succ)
      have hP := BitPoly.matMul hn' hw' hA' (BitPoly.unpackFst (BitPoly.proj 1))
      have htr := BitPoly.matTrace hn' hw' hP
      have hk := BitPoly.unaryToBin (BitPoly.cons true (BitPoly.proj (m := m + 2) 0))
      have hc := BitPoly.sDivNat hw' (BitPoly.sNeg hw' htr) hk
      have hBnext := BitPoly.matAddDiag hn' hw' hP hc
      have henc := BitPoly.append (BitPoly.encodeIntFromSigned hc) (BitPoly.unpackSnd (BitPoly.proj 1))
      exact BitPoly.packPair hBnext henc
    have hinit : BitPoly (fun v => packPair (BitPolyFaddeev.matId (n_u v) (w v))
        (BitPolyFaddeev.encodeIntFromSigned (false :: padFalse (w v) [true]))) :=
      BitPoly.packPair (BitPoly.matId hn hw)
        (BitPoly.encodeIntFromSigned (BitPoly.cons false (BitPoly.padFalse hw (BitPoly.const [true]))))
    have hfl := BitPoly.fixedLoop (2 * Cn * Cn * (Cw + 1) + 2 * (2 * Cw + 5) + 4) (2 * Dn + Dw + 1)
      hn hinit hstep (fun clk v => by
        have heq1 := fixedLoop_congr
          (f := fun cs acc => faddeevStepBits
            (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            (A_b (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1))
          (g := fun cs acc => faddeevStepBits (n_u v) (w v) (A_b v) cs acc)
          (init := packPair (BitPolyFaddeev.matId (n_u v) (w v))
            (BitPolyFaddeev.encodeIntFromSigned (false :: padFalse (w v) [true])))
          (fun _ _ => rfl) clk
        have heq2 : ∀ l, fixedLoop (fun cs acc => faddeevStepBits (n_u v) (w v) (A_b v) cs acc)
            (packPair (BitPolyFaddeev.matId (n_u v) (w v))
              (BitPolyFaddeev.encodeIntFromSigned (false :: padFalse (w v) [true]))) l =
            faddeevLoopBits (n_u v) (w v) (A_b v) l := by
          intro l; induction l with
          | nil => rfl
          | cons _ cs ih => simp only [fixedLoop, faddeevLoopBits, ih]
        rw [heq1, heq2]
        have hlen := faddeevLoopBits_length_bound (n_u v) (w v) (A_b v) clk
        set f := unpackFst (faddeevLoopBits (n_u v) (w v) (A_b v) clk)
        set s := unpackSnd (faddeevLoopBits (n_u v) (w v) (A_b v) clk)
        have hpack : (faddeevLoopBits (n_u v) (w v) (A_b v) clk).length = 2 * f.length + 1 + s.length := by
          cases clk with
          | nil => simp [faddeevLoopBits, packPair_length, f, s]
          | cons _ _ => simp [faddeevLoopBits, faddeevStepBits, packPair_length, f, s]
        rw [hpack, hlen.1]
        set X := clk.length + tupleLen v + 1
        have hX1 : 1 ≤ X := by omega
        have hn1 : (n_u v).length ≤ Cn * X ^ Dn :=
          (hnb v).trans (Nat.mul_le_mul_left Cn (Nat.pow_le_pow_left (by omega) Dn))
        have hw1 : (w v).length ≤ Cw * X ^ Dw :=
          (hwb v).trans (Nat.mul_le_mul_left Cw (Nat.pow_le_pow_left (by omega) Dw))
        have hclk : clk.length + 1 ≤ X := by omega
        have h1_X : 1 ≤ X ^ Dw := Nat.one_le_pow _ _ hX1
        have h1_X2 : 1 ≤ X ^ (2 * Dn) := Nat.one_le_pow _ _ hX1
        have h1_all : 1 ≤ X ^ (2 * Dn + Dw + 1) := Nat.one_le_pow _ _ hX1
        have hf_le : 2 * ((n_u v).length * (n_u v).length * ((w v).length + 1)) ≤
            2 * Cn * Cn * (Cw + 1) * X ^ (2 * Dn + Dw + 1) := by
          have hn2 : (n_u v).length * (n_u v).length ≤ (Cn * X ^ Dn) * (Cn * X ^ Dn) :=
            Nat.mul_le_mul hn1 hn1
          have hw2 : (w v).length + 1 ≤ (Cw + 1) * X ^ Dw := by nlinarith
          have hpow : X ^ Dn * X ^ Dn * X ^ Dw ≤ X ^ (2 * Dn + Dw + 1) := by
            rw [← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right hX1 (by omega)
          calc 2 * ((n_u v).length * (n_u v).length * ((w v).length + 1))
              ≤ 2 * (((Cn * X ^ Dn) * (Cn * X ^ Dn)) * ((Cw + 1) * X ^ Dw)) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn2 hw2)
            _ = 2 * Cn * Cn * (Cw + 1) * (X ^ Dn * X ^ Dn * X ^ Dw) := by ring
            _ ≤ 2 * Cn * Cn * (Cw + 1) * X ^ (2 * Dn + Dw + 1) := Nat.mul_le_mul_left _ hpow
        have hs_le : s.length ≤ (2 * Cw + 5) * X ^ (2 * Dn + Dw + 1) := by
          have hw3 : 2 * (w v).length + 5 ≤ (2 * Cw + 5) * X ^ Dw := by nlinarith
          have hpow : X * X ^ Dw ≤ X ^ (2 * Dn + Dw + 1) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right hX1 (by omega)
          calc s.length ≤ (clk.length + 1) * (2 * (w v).length + 5) := hlen.2
            _ ≤ X * ((2 * Cw + 5) * X ^ Dw) := Nat.mul_le_mul hclk hw3
            _ = (2 * Cw + 5) * (X * X ^ Dw) := by ring
            _ ≤ (2 * Cw + 5) * X ^ (2 * Dn + Dw + 1) := Nat.mul_le_mul_left _ hpow
        nlinarith)
    exact hfl.of_eq fun v => by
      have heq1 := fixedLoop_congr
        (f := fun cs acc => faddeevStepBits
          (n_u (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          (w (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          (A_b (fun k => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) k.succ.succ))
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 0)
          ((Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1))
        (g := fun cs acc => faddeevStepBits (n_u v) (w v) (A_b v) cs acc)
        (init := packPair (BitPolyFaddeev.matId (n_u v) (w v))
          (BitPolyFaddeev.encodeIntFromSigned (false :: padFalse (w v) [true])))
        (fun _ _ => rfl) (n_u v)
      have heq2 : ∀ l, fixedLoop (fun cs acc => faddeevStepBits (n_u v) (w v) (A_b v) cs acc)
          (packPair (BitPolyFaddeev.matId (n_u v) (w v))
            (BitPolyFaddeev.encodeIntFromSigned (false :: padFalse (w v) [true]))) l =
          faddeevLoopBits (n_u v) (w v) (A_b v) l := by
        intro l; induction l with
        | nil => rfl
        | cons _ cs ih => simp only [fixedLoop, faddeevLoopBits, ih]
      rw [heq1, heq2]
  exact BitPoly.append
    (BitPoly.encodeNatFromBin (BitPoly.unaryToBin (BitPoly.cons true hn)))
    (BitPoly.unpackSnd hloop)

end BitPolyFaddeev
end EntropyGames
