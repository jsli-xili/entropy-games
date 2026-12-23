import EntropyGames.TM2.BitPolyOracleEval
import EntropyGames.Fearnley.RoundedEllipsoid

/-!
# BitPoly Primitives for Fearnley's Polynomial-Time Solver (`BitPolyFearnleyPrim`)

Provides the clean, composable `BitPoly` building blocks used to compile
`fearnleyContractionAnswerPoly` into a single concrete `Turing.FinTM2`:
1. **`clampedLoop`**: universal length-clamped `fixedLoop` combinator that is
   automatically `BitPoly` with zero manual garbage-input length proofs.
2. **Length-Prefixed Framing (`frame`, `unframeHead`, `unframeRest`)** & tuples (`pack2`..`pack5`):
   type-agnostic prefix-free framing for any `List Bool`.
3. **Generic Framed Lists (`encodeFramedList`)**: `BitPoly` `cons`, `head`, `tail`, `nth`,
   `append`, `fold`, `map`, `filter`.
4. **Signed Integer (`ℤ`), `Option ℤ`, and Unreduced Fraction / Dyadic (`ℤ × ℕ`) Arithmetic**:
   addition, subtraction, multiplication, floor division, comparisons, `Nat.sqrt`,
   `roundDyadic`, and `invSqrtApprox`.
5. **Polynomial Unary Clock Builders**: explicit `BitPoly` unary bounds for `2^k` and `n^128`.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyPrim

open BitPolyAlgebra BitPolyArith BitPolyInputParse EntropyGames.BitPolyFaddeev

/-! ## 1. Universal Clamped Loop Combinator (`clampedLoop`) -/

/-- Length-clamped `fixedLoop`: truncates state to `bound.length` at every step,
so output length is ALWAYS `≤ bound.length` regardless of garbage inputs. -/
def clampedLoop (bound : List Bool) (step : List Bool → List Bool → List Bool)
    (init : List Bool) (clock : List Bool) : List Bool :=
  fixedLoop (fun cs acc => (step cs acc).take bound.length) (init.take bound.length) clock

theorem clampedLoop_length_le (bound : List Bool) (step : List Bool → List Bool → List Bool)
    (init : List Bool) (clock : List Bool) :
    (clampedLoop bound step init clock).length ≤ bound.length := by
  unfold clampedLoop
  cases clock with
  | nil => simp [fixedLoop]
  | cons b cs => simp [fixedLoop]

theorem BitPoly.clampedLoop {m : ℕ}
    {bound clock init : (Fin m → List Bool) → List Bool}
    {step : (Fin (m + 2) → List Bool) → List Bool}
    (hbound : BitPoly bound) (hclock : BitPoly clock) (hinit : BitPoly init)
    (hstep : BitPoly step) :
    BitPoly (fun v =>
      BitPolyFearnleyPrim.clampedLoop (bound v)
        (fun cs acc => step (Fin.cons cs (Fin.cons acc v))) (init v) (clock v)) := by
  obtain ⟨Cb, Db, hCb⟩ := hbound.length_poly
  have hinit' : BitPoly (fun v => (init v).take (bound v).length) :=
    BitPoly.take hbound hinit
  have hstep' : BitPoly (fun w : Fin (m + 2) → List Bool =>
      (step w).take (bound (Fin.tail (Fin.tail w))).length) := by
    have hb2 : BitPoly (fun w : Fin (m + 2) → List Bool => bound (Fin.tail (Fin.tail w))) :=
      BitPoly.comp hbound (fun i => BitPoly.proj i.succ.succ)
    exact BitPoly.take hb2 hstep
  have hlen : ∀ (c : List Bool) (v : Fin m → List Bool),
      (fixedLoop (fun cs acc => (step (Fin.cons cs (Fin.cons acc v))).take (bound v).length)
        ((init v).take (bound v).length) c).length ≤
        Cb * (c.length + tupleLen v + 1) ^ Db := by
    intro c v
    have h1 : (fixedLoop (fun cs acc => (step (Fin.cons cs (Fin.cons acc v))).take (bound v).length)
        ((init v).take (bound v).length) c).length ≤ (bound v).length := by
      cases c <;> simp [fixedLoop]
    have h2 : (bound v).length ≤ Cb * (tupleLen v + 1) ^ Db := hCb v
    have h3 : (tupleLen v + 1) ^ Db ≤ (c.length + tupleLen v + 1) ^ Db :=
      Nat.pow_le_pow_left (by omega) Db
    exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left Cb h3))
  exact (BitPoly.fixedLoop Cb Db hclock hinit' hstep' hlen).of_eq fun v => by
    unfold BitPolyFearnleyPrim.clampedLoop
    rfl

/-- When `init` and every reachable `step` state stay within `bound.length`,
`clampedLoop` equals the exact unclamped `fixedLoop`. -/
theorem clampedLoop_eq_fixedLoop {bound : List Bool} {step : List Bool → List Bool → List Bool}
    {init : List Bool} {clock : List Bool}
    (hinit : init.length ≤ bound.length)
    (hstep : ∀ cs acc, acc.length ≤ bound.length → (step cs acc).length ≤ bound.length) :
    clampedLoop bound step init clock = fixedLoop step init clock := by
  have hlen : ∀ c, (fixedLoop step init c).length ≤ bound.length := by
    intro c
    induction c with
    | nil => exact hinit
    | cons _ cs ih => exact hstep cs (fixedLoop step init cs) ih
  unfold clampedLoop
  induction clock with
  | nil => simp [fixedLoop, List.take_of_length_le hinit]
  | cons b cs ih =>
    simp only [fixedLoop, ih]
    exact List.take_of_length_le (hstep cs (fixedLoop step init cs) (hlen cs))

/-! ## 2. Length-Prefixed Framing & Tuples -/

/-- Prefix-free length-prefixed framing of an arbitrary bitstring `x`. -/
def frame (x : List Bool) : List Bool :=
  encodeNatFromBin (unaryToBinLoop x) ++ x

/-- Extracts the head framed payload from `frame x ++ rest`. -/
def unframeHead (xs : List Bool) : List Bool :=
  let len_u := binToUnaryCapped xs (decodePrefixNatVal xs)
  (decodePrefixNatRest xs).take len_u.length

/-- Extracts the trailing remainder `rest` from `frame x ++ rest`. -/
def unframeRest (xs : List Bool) : List Bool :=
  let len_u := binToUnaryCapped xs (decodePrefixNatVal xs)
  (decodePrefixNatRest xs).drop len_u.length

theorem frame_eq (x : List Bool) : frame x = EntropyGames.encodeNat x.length ++ x := by
  unfold frame
  rw [encodeNatFromBin_eq, unaryToBinLoop_val]

theorem unframeHead_frame_append (x rest : List Bool) :
    unframeHead (frame x ++ rest) = x := by
  unfold unframeHead
  rw [frame_eq, List.append_assoc]
  rw [decodePrefixNatVal_encodeNat_append, decodePrefixNatRest_encodeNat_append]
  have hle : binVal (natToBin x.length) ≤ (EntropyGames.encodeNat x.length ++ (x ++ rest)).length := by
    rw [binVal_natToBin]
    simp only [List.length_append]
    omega
  dsimp only
  rw [binToUnaryCapped_eq_val hle, binVal_natToBin]
  simp [List.take_left]

theorem unframeRest_frame_append (x rest : List Bool) :
    unframeRest (frame x ++ rest) = rest := by
  unfold unframeRest
  rw [frame_eq, List.append_assoc]
  rw [decodePrefixNatVal_encodeNat_append, decodePrefixNatRest_encodeNat_append]
  have hle : binVal (natToBin x.length) ≤ (EntropyGames.encodeNat x.length ++ (x ++ rest)).length := by
    rw [binVal_natToBin]
    simp only [List.length_append]
    omega
  dsimp only
  rw [binToUnaryCapped_eq_val hle, binVal_natToBin]
  simp [List.drop_left]

theorem BitPoly.frame {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.frame (f v)) :=
  BitPoly.append (BitPoly.encodeNatFromBin (BitPoly.unaryToBin hf)) hf

theorem BitPoly.unframeHead {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.unframeHead (f v)) :=
  BitPoly.take (binToUnaryCapped_bitPoly hf (BitPoly.decodePrefixNatVal hf))
    (BitPoly.decodePrefixNatRest hf)

theorem BitPoly.unframeRest {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.unframeRest (f v)) :=
  BitPoly.drop (binToUnaryCapped_bitPoly hf (BitPoly.decodePrefixNatVal hf))
    (BitPoly.decodePrefixNatRest hf)

theorem frame_length_le (x : List Bool) :
    (frame x).length ≤ 3 * x.length + 4 := by
  unfold frame
  rw [List.length_append]
  have haux : ∀ bs : List Bool, (encodeNatFromBinAux bs).length = 2 * bs.length := by
    intro bs
    induction bs with
    | nil => simp [encodeNatFromBinAux]
    | cons b bs ih => simp only [encodeNatFromBinAux, List.length_cons, ih]; omega
  have hlen : (encodeNatFromBin (unaryToBinLoop x)).length ≤ 2 * (unaryToBinLoop x).length + 2 := by
    unfold encodeNatFromBin
    rw [List.length_append, haux]
    have hst : (stripTrailingFalse (unaryToBinLoop x)).length ≤ (unaryToBinLoop x).length := by
      unfold stripTrailingFalse
      simpa [List.length_reverse] using dropLeadingFalse_length_le (unaryToBinLoop x).reverse
    simp only [List.length_cons, List.length_nil]
    omega
  have hu := unaryToBinLoop_length x
  omega

/-- Prefix-free pair packing: `pack2 a b = frame a ++ b`. -/
def pack2 (a b : List Bool) : List Bool := frame a ++ b
def fstBits (p : List Bool) : List Bool := unframeHead p
def sndBits (p : List Bool) : List Bool := unframeRest p

@[simp] theorem fstBits_pack2 (a b : List Bool) : fstBits (pack2 a b) = a :=
  unframeHead_frame_append a b
@[simp] theorem sndBits_pack2 (a b : List Bool) : sndBits (pack2 a b) = b :=
  unframeRest_frame_append a b

theorem BitPoly.pack2 {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyPrim.pack2 (a v) (b v)) :=
  BitPoly.append (BitPoly.frame ha) hb

theorem BitPoly.fstBits {m : ℕ} {p : (Fin m → List Bool) → List Bool} (hp : BitPoly p) :
    BitPoly (fun v => BitPolyFearnleyPrim.fstBits (p v)) :=
  BitPoly.unframeHead hp

theorem BitPoly.sndBits {m : ℕ} {p : (Fin m → List Bool) → List Bool} (hp : BitPoly p) :
    BitPoly (fun v => BitPolyFearnleyPrim.sndBits (p v)) :=
  BitPoly.unframeRest hp

/-- 3-tuple packing via nested `pack2`. -/
def pack3 (a b c : List Bool) : List Bool := pack2 a (pack2 b c)
def p3_1 (p : List Bool) : List Bool := fstBits p
def p3_2 (p : List Bool) : List Bool := fstBits (sndBits p)
def p3_3 (p : List Bool) : List Bool := sndBits (sndBits p)

@[simp] theorem p3_1_pack3 (a b c : List Bool) : p3_1 (pack3 a b c) = a := by simp [pack3, p3_1]
@[simp] theorem p3_2_pack3 (a b c : List Bool) : p3_2 (pack3 a b c) = b := by simp [pack3, p3_2]
@[simp] theorem p3_3_pack3 (a b c : List Bool) : p3_3 (pack3 a b c) = c := by simp [pack3, p3_3]

theorem BitPoly.pack3 {m : ℕ} {a b c : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFearnleyPrim.pack3 (a v) (b v) (c v)) :=
  BitPoly.pack2 ha (BitPoly.pack2 hb hc)

theorem BitPoly.p3_1 {m : ℕ} {p : (Fin m → List Bool) → List Bool} (hp : BitPoly p) :
    BitPoly (fun v => BitPolyFearnleyPrim.p3_1 (p v)) := BitPoly.fstBits hp
theorem BitPoly.p3_2 {m : ℕ} {p : (Fin m → List Bool) → List Bool} (hp : BitPoly p) :
    BitPoly (fun v => BitPolyFearnleyPrim.p3_2 (p v)) := BitPoly.fstBits (BitPoly.sndBits hp)
theorem BitPoly.p3_3 {m : ℕ} {p : (Fin m → List Bool) → List Bool} (hp : BitPoly p) :
    BitPoly (fun v => BitPolyFearnleyPrim.p3_3 (p v)) := BitPoly.sndBits (BitPoly.sndBits hp)

/-! ## 3. Generic Framed Lists -/

/-- Encodes a list of arbitrary bitstrings by concatenating their `frame`d elements.
Empty list is `[]`; `x :: xs` is `frame x ++ encodeFramedList xs`. -/
def encodeFramedList : List (List Bool) → List Bool
  | [] => []
  | x :: xs => frame x ++ encodeFramedList xs

theorem encodeFramedList_nil : encodeFramedList [] = [] := rfl
theorem encodeFramedList_cons (x : List Bool) (xs : List (List Bool)) :
    encodeFramedList (x :: xs) = frame x ++ encodeFramedList xs := rfl

theorem encodeFramedList_append (xs ys : List (List Bool)) :
    encodeFramedList (xs ++ ys) = encodeFramedList xs ++ encodeFramedList ys := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [encodeFramedList, ih, List.append_assoc]

theorem unframeHead_framedList_cons (x : List Bool) (xs : List (List Bool)) :
    unframeHead (encodeFramedList (x :: xs)) = x :=
  unframeHead_frame_append x (encodeFramedList xs)

theorem unframeRest_framedList_cons (x : List Bool) (xs : List (List Bool)) :
    unframeRest (encodeFramedList (x :: xs)) = encodeFramedList xs :=
  unframeRest_frame_append x (encodeFramedList xs)

/-- Non-empty test for a framed list (`[true]` iff non-empty). -/
def framedNonEmpty (xs : List Bool) : List Bool :=
  match xs with
  | [] => []
  | _ :: _ => [true]

theorem BitPoly.framedNonEmpty {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.framedNonEmpty (f v)) :=
  (BitPoly.cond hf (BitPoly.nil (m := m)) (BitPoly.const [true]) (BitPoly.const [true])).of_eq fun v => by
    cases f v with
    | nil => rfl
    | cons b bs => cases b <;> rfl

theorem framedNonEmpty_encodeFramedList (xs : List (List Bool)) :
    framedNonEmpty (encodeFramedList xs) = if xs.isEmpty then [] else [true] := by
  cases xs with
  | nil => rfl
  | cons a t =>
    simp only [encodeFramedList, frame_eq, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    -- encodeNat a.length is always non-empty
    cases h : EntropyGames.encodeNat a.length ++ a ++ encodeFramedList t with
    | nil =>
      have hlen : 0 < (EntropyGames.encodeNat a.length).length := by
        rw [← unaryToBinLoop_val a, ← encodeNatFromBin_eq]
        unfold encodeNatFromBin
        cases (stripTrailingFalse (unaryToBinLoop a)).reverse <;> simp [encodeNatFromBinAux]
      have := congrArg List.length h
      simp only [List.length_append, List.length_nil] at this
      omega
    | cons b bs => rfl

/-- Drop `i_u.length` elements from a framed list. -/
def framedDrop (i_u xs : List Bool) : List Bool :=
  fixedLoop (fun _ acc => unframeRest acc) xs i_u

theorem unframeRest_length_le (xs : List Bool) : (unframeRest xs).length ≤ xs.length := by
  unfold unframeRest
  have h1 : ((decodePrefixNatRest xs).drop (binToUnaryCapped xs (decodePrefixNatVal xs)).length).length ≤
      (decodePrefixNatRest xs).length := by simp
  exact le_trans h1 (decodePrefixNatRest_length_le xs)

theorem framedDrop_length_le (i_u xs : List Bool) : (framedDrop i_u xs).length ≤ xs.length := by
  unfold framedDrop
  induction i_u with
  | nil => simp [fixedLoop]
  | cons _ cs ih =>
    simp only [fixedLoop]
    exact le_trans (unframeRest_length_le _) ih

theorem BitPoly.framedDrop {m : ℕ} {i_u xs : (Fin m → List Bool) → List Bool}
    (hi : BitPoly i_u) (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleyPrim.framedDrop (i_u v) (xs v)) := by
  obtain ⟨Cx, Dx, hCx⟩ := hxs.length_poly
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      BitPolyFearnleyPrim.unframeRest (w 1)) :=
    BitPoly.unframeRest (BitPoly.proj 1)
  refine (BitPoly.fixedLoop Cx Dx hi hxs hstep ?_).of_eq fun v => rfl
  intro c v
  have h1 : (fixedLoop (fun _ acc => BitPolyFearnleyPrim.unframeRest acc) (xs v) c).length ≤ (xs v).length :=
    framedDrop_length_le c (xs v)
  have h2 := hCx v
  have h3 : (tupleLen v + 1) ^ Dx ≤ (c.length + tupleLen v + 1) ^ Dx :=
    Nat.pow_le_pow_left (by omega) Dx
  exact le_trans h1 (le_trans h2 (Nat.mul_le_mul_left Cx h3))

theorem framedDrop_encodeFramedList (xs : List (List Bool)) (i_u : List Bool) :
    framedDrop i_u (encodeFramedList xs) = encodeFramedList (xs.drop i_u.length) := by
  induction i_u generalizing xs with
  | nil => simp [framedDrop, fixedLoop]
  | cons _ cs ih =>
    simp only [framedDrop, fixedLoop, List.length_cons] at ih ⊢
    rw [ih xs]
    cases h : xs.drop cs.length with
    | nil =>
      have hle : xs.length ≤ cs.length := by
        have := congrArg List.length h; simp at this; omega
      rw [List.drop_of_length_le (by omega : xs.length ≤ cs.length + 1)]
      rfl
    | cons a t =>
      have hsucc : xs.drop (cs.length + 1) = t := by
        have h1 : (xs.drop cs.length).drop 1 = t := by rw [h]; rfl
        simpa [List.drop_drop] using h1
      rw [hsucc, unframeRest_framedList_cons]

/-- `i`-th element of a framed list (by unary index `i_u`). -/
def framedNth (xs i_u : List Bool) : List Bool :=
  unframeHead (framedDrop i_u xs)

theorem BitPoly.framedNth {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => BitPolyFearnleyPrim.framedNth (xs v) (i_u v)) :=
  BitPoly.unframeHead (BitPoly.framedDrop hi hxs)

theorem framedNth_encodeFramedList (xs : List (List Bool)) (i_u : List Bool)
    (hi : i_u.length < xs.length) :
    framedNth (encodeFramedList xs) i_u = xs[i_u.length]'hi := by
  unfold framedNth
  rw [framedDrop_encodeFramedList]
  have hcons : xs.drop i_u.length = xs[i_u.length]'hi :: xs.drop (i_u.length + 1) :=
    List.drop_eq_getElem_cons hi
  rw [hcons, unframeHead_framedList_cons]

/-! ## 4. Signed Integers (`ℤ`) & `Option ℤ` -/

/-- Canonical binary encoding of `z : ℤ`:
`[false] ++ natToBin n` for `z = n ≥ 0`, and `[true] ++ natToBin (n + 1)` for `z = -(n + 1) < 0`. -/
def encodeInt (z : ℤ) : List Bool :=
  (decide (z < 0)) :: natToBin z.natAbs

/-- Decoding an `encodeInt` bitstring back to `ℤ`. -/
def decodeInt : List Bool → ℤ
  | [] => 0
  | false :: bs => (binVal bs : ℤ)
  | true :: bs => - (binVal bs : ℤ)

theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = z := by
  unfold encodeInt decodeInt
  by_cases hz : z < 0
  · simp only [hz, decide_true, binVal_natToBin]
    omega
  · simp only [hz, decide_false, binVal_natToBin]
    omega

/-- Normalize `encodeInt` so `-0` becomes `+0` (`[false]`) and trailing zeros are stripped. -/
def normIntBits (x : List Bool) : List Bool :=
  let mag := stripTrailingFalse x.tail
  match mag with
  | [] => [false]
  | _ :: _ =>
    match x with
    | true :: _ => true :: mag
    | _ => false :: mag

theorem BitPoly.normIntBits {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.normIntBits (f v)) := by
  have hmag : BitPoly (fun v => stripTrailingFalse (f v).tail) :=
    BitPoly.stripTrailingFalse (BitPoly.tail hf)
  have hnonnil : BitPoly (fun v =>
      match f v with
      | true :: _ => true :: stripTrailingFalse (f v).tail
      | _ => false :: stripTrailingFalse (f v).tail) :=
    (BitPoly.cond hf (BitPoly.cons false hmag) (BitPoly.cons false hmag) (BitPoly.cons true hmag)).of_eq fun v => by
      cases f v with
      | nil => rfl
      | cons b bs => cases b <;> rfl
  exact (BitPoly.cond hmag (BitPoly.const [false]) hnonnil hnonnil).of_eq fun v => by
    unfold BitPolyFearnleyPrim.normIntBits
    cases stripTrailingFalse (f v).tail with
    | nil => rfl
    | cons b bs => cases b <;> rfl

theorem normIntBits_eq_encodeInt (x : List Bool) :
    normIntBits x = encodeInt (decodeInt x) := by
  unfold normIntBits encodeInt decodeInt
  cases x with
  | nil => simp [stripTrailingFalse, dropLeadingFalse, natToBin]
  | cons s bs =>
    simp only [List.tail_cons, stripTrailingFalse_eq_natToBin]
    cases s with
    | false =>
      have hnn : ¬ ((binVal bs : ℤ) < 0) := by omega
      simp only [hnn, decide_false, Int.natAbs_natCast]
      split <;> simp_all
    | true =>
      by_cases h0 : binVal bs = 0
      · simp [h0, natToBin]
      · have hlt : (-(binVal bs : ℤ)) < 0 := by omega
        have hne : natToBin (binVal bs) ≠ [] := by
          intro hemp
          have := binVal_natToBin (binVal bs)
          rw [hemp] at this; exact h0 this.symm
        cases h : natToBin (binVal bs) with
        | nil => exact absurd h hne
        | cons b bs' =>
          simp only [hlt, decide_true, Int.natAbs_neg, Int.natAbs_natCast, h]

/-- Signed integer negation. -/
def intNegBits (x : List Bool) : List Bool :=
  let s := match x with | true :: _ => false | _ => true
  normIntBits (s :: x.tail)

theorem BitPoly.intNegBits {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.intNegBits (f v)) := by
  have hinner : BitPoly (fun v => (match f v with | true :: _ => false | _ => true) :: (f v).tail) :=
    (BitPoly.cond hf (BitPoly.cons true (BitPoly.tail hf))
      (BitPoly.cons true (BitPoly.tail hf)) (BitPoly.cons false (BitPoly.tail hf))).of_eq fun v => by
      cases f v with
      | nil => rfl
      | cons b bs => cases b <;> rfl
  exact BitPoly.normIntBits hinner

theorem intNegBits_eq (a : ℤ) : intNegBits (encodeInt a) = encodeInt (-a) := by
  unfold intNegBits
  rw [normIntBits_eq_encodeInt]
  congr 1
  unfold encodeInt decodeInt
  by_cases ha : a < 0
  · simp [ha, binVal_natToBin]; omega
  · simp [ha, binVal_natToBin]; omega

/-- Helper: `[true]` iff bitstring starts with `true`, else `[]`. -/
def headTrue : List Bool → List Bool
  | true :: _ => [true]
  | _ => []

theorem BitPoly.headTrue {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.headTrue (f v)) :=
  (BitPoly.cond hf (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])).of_eq fun v => by
    cases f v with | nil => rfl | cons b bs => cases b <;> rfl

theorem headTrue_encodeInt (a : ℤ) :
    headTrue (encodeInt a) = if a < 0 then [true] else [] := by
  unfold headTrue encodeInt
  by_cases ha : a < 0
  · simp only [ha, decide_true, ↓reduceIte]
  · simp only [ha, decide_false, ↓reduceIte]

/-- Signed integer addition. -/
def intAddBits (x y : List Bool) : List Bool :=
  let w := x ++ y
  let ax := x.tail
  let ay := y.tail
  let sx := headTrue x
  let sy := headTrue y
  let sameSign := boolOr (boolAnd sx sy) (boolAnd (boolNot sx) (boolNot sy))
  let sumMag := addBits w ax ay
  let xGeY := leBits w ay ax
  let diffMag := bitIf xGeY (subBits w ax ay) (subBits w ay ax)
  let diffSign := bitIf xGeY sx sy
  let resSign := bitIf sameSign sx diffSign
  let resMag := bitIf sameSign sumMag diffMag
  normIntBits (bitIf resSign (true :: resMag) (false :: resMag))

theorem BitPoly.intAddBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intAddBits (x v) (y v)) := by
  have hw := BitPoly.append hx hy
  have hax := BitPoly.tail hx
  have hay := BitPoly.tail hy
  have hsx := BitPoly.headTrue hx
  have hsy := BitPoly.headTrue hy
  have hsame := BitPoly.boolOr (BitPoly.boolAnd hsx hsy) (BitPoly.boolAnd (BitPoly.boolNot hsx) (BitPoly.boolNot hsy))
  have hsum := BitPoly.addBits hw hax hay
  have hxge := BitPoly.leBits hw hay hax
  have hdiff := BitPoly.bitIf hxge (BitPoly.subBits hw hax hay) (BitPoly.subBits hw hay hax)
  have hdsign := BitPoly.bitIf hxge hsx hsy
  have hrsign := BitPoly.bitIf hsame hsx hdsign
  have hrmag := BitPoly.bitIf hsame hsum hdiff
  exact BitPoly.normIntBits (BitPoly.bitIf hrsign (BitPoly.cons true hrmag) (BitPoly.cons false hrmag))

theorem intAddBits_eq (a b : ℤ) : intAddBits (encodeInt a) (encodeInt b) = encodeInt (a + b) := by
  unfold intAddBits
  rw [normIntBits_eq_encodeInt]
  congr 1
  set x := encodeInt a
  set y := encodeInt b
  have hax_le : x.tail.length ≤ (x ++ y).length := by simp [x, encodeInt]; omega
  have hay_le : y.tail.length ≤ (x ++ y).length := by simp [y, encodeInt]; omega
  have hax_val : binVal x.tail = a.natAbs := by simp [x, encodeInt, binVal_natToBin]
  have hay_val : binVal y.tail = b.natAbs := by simp [y, encodeInt, binVal_natToBin]
  have hsum_val : binVal (addBits (x ++ y) x.tail y.tail) = a.natAbs + b.natAbs := by
    rw [addBits_val_of_le hax_le hay_le, hax_val, hay_val]
  have hle_eq : leBits (x ++ y) y.tail x.tail = if b.natAbs ≤ a.natAbs then [true] else [] := by
    rw [leBits_eq, List.take_of_length_le hay_le, List.take_of_length_le hax_le, hay_val, hax_val]
  have hsub1 : binVal (subBits (x ++ y) x.tail y.tail) = a.natAbs - b.natAbs := by
    rw [subBits_val, List.take_of_length_le hax_le, List.take_of_length_le hay_le, hax_val, hay_val]
  have hsub2 : binVal (subBits (x ++ y) y.tail x.tail) = b.natAbs - a.natAbs := by
    rw [subBits_val, List.take_of_length_le hay_le, List.take_of_length_le hax_le, hay_val, hax_val]
  dsimp only [x, y] at hsum_val hle_eq hsub1 hsub2 ⊢
  simp only [headTrue_encodeInt, hle_eq]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf_true, decodeInt]
    rw [hsum_val]; omega
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf_false]
    by_cases hba : b.natAbs ≤ a.natAbs
    · simp only [hba, ↓reduceIte, bitIf_true, decodeInt]; rw [hsub1]; omega
    · simp only [hba, ↓reduceIte, bitIf_false, decodeInt]; rw [hsub2]; omega
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf_false]
    by_cases hba : b.natAbs ≤ a.natAbs
    · simp only [hba, ↓reduceIte, bitIf_true, bitIf_false, decodeInt]; rw [hsub1]; omega
    · simp only [hba, ↓reduceIte, bitIf_false, bitIf_true, decodeInt]; rw [hsub2]; omega
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf_true, bitIf_false, decodeInt]
    rw [hsum_val]; omega

/-- Signed integer subtraction. -/
def intSubBits (x y : List Bool) : List Bool := intAddBits x (intNegBits y)

theorem BitPoly.intSubBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intSubBits (x v) (y v)) :=
  BitPoly.intAddBits hx (BitPoly.intNegBits hy)

theorem intSubBits_eq (a b : ℤ) : intSubBits (encodeInt a) (encodeInt b) = encodeInt (a - b) := by
  unfold intSubBits
  rw [intNegBits_eq, intAddBits_eq, sub_eq_add_neg]

/-- Signed integer multiplication. -/
def intMulBits (x y : List Bool) : List Bool :=
  let w := x ++ y
  let prod := mulBits w x.tail y.tail
  let sx := headTrue x
  let sy := headTrue y
  let negSign := boolOr (boolAnd sx (boolNot sy)) (boolAnd (boolNot sx) sy)
  normIntBits (bitIf negSign (true :: prod) (false :: prod))

theorem BitPoly.intMulBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intMulBits (x v) (y v)) := by
  have hw := BitPoly.append hx hy
  have hprod := BitPoly.mulBits hw (BitPoly.tail hx) (BitPoly.tail hy)
  have hsx := BitPoly.headTrue hx
  have hsy := BitPoly.headTrue hy
  have hneg := BitPoly.boolOr (BitPoly.boolAnd hsx (BitPoly.boolNot hsy))
    (BitPoly.boolAnd (BitPoly.boolNot hsx) hsy)
  exact BitPoly.normIntBits (BitPoly.bitIf hneg (BitPoly.cons true hprod) (BitPoly.cons false hprod))

theorem intMulBits_eq (a b : ℤ) : intMulBits (encodeInt a) (encodeInt b) = encodeInt (a * b) := by
  unfold intMulBits
  rw [normIntBits_eq_encodeInt]
  congr 1
  set x := encodeInt a
  set y := encodeInt b
  have hprod : binVal (mulBits (x ++ y) x.tail y.tail) = a.natAbs * b.natAbs := by
    rw [mulBits_val (by simp [x, encodeInt]; omega) (by simp [y, encodeInt]; omega)]
    simp [x, y, encodeInt, binVal_natToBin]
  dsimp only [x, y] at hprod ⊢
  simp only [headTrue_encodeInt]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf, decodeInt, hprod]
    have ha' : (a.natAbs : ℤ) = -a := by omega
    have hb' : (b.natAbs : ℤ) = -b := by omega
    rw [Nat.cast_mul, ha', hb']; ring
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf, decodeInt, hprod]
    have ha' : (a.natAbs : ℤ) = -a := by omega
    have hb' : (b.natAbs : ℤ) = b := by omega
    rw [Nat.cast_mul, ha', hb']; ring
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf, decodeInt, hprod]
    have ha' : (a.natAbs : ℤ) = a := by omega
    have hb' : (b.natAbs : ℤ) = -b := by omega
    rw [Nat.cast_mul, ha', hb']; ring
  · simp only [ha, hb, ↓reduceIte, boolAnd, boolOr, boolNot, bitIf, decodeInt, hprod]
    have ha' : (a.natAbs : ℤ) = a := by omega
    have hb' : (b.natAbs : ℤ) = b := by omega
    rw [Nat.cast_mul, ha', hb']

/-- Signed integer `<` (`[true]` iff `a < b`). -/
def intLtBits (x y : List Bool) : List Bool :=
  headTrue (intSubBits x y)

theorem BitPoly.intLtBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intLtBits (x v) (y v)) :=
  BitPoly.headTrue (BitPoly.intSubBits hx hy)

theorem intLtBits_eq (a b : ℤ) :
    intLtBits (encodeInt a) (encodeInt b) = if a < b then [true] else [] := by
  unfold intLtBits
  rw [intSubBits_eq, headTrue_encodeInt]
  by_cases h : a < b
  · have hsub : a - b < 0 := by omega
    simp [h, hsub]
  · have hsub : ¬ (a - b < 0) := by omega
    simp [h, hsub]

/-- Signed integer `≤` (`[true]` iff `a ≤ b`). -/
def intLeBits (x y : List Bool) : List Bool := boolNot (intLtBits y x)

theorem BitPoly.intLeBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intLeBits (x v) (y v)) :=
  BitPoly.boolNot (BitPoly.intLtBits hy hx)

theorem intLeBits_eq (a b : ℤ) :
    intLeBits (encodeInt a) (encodeInt b) = if a ≤ b then [true] else [] := by
  unfold intLeBits
  rw [intLtBits_eq]
  by_cases h : a ≤ b
  · have : ¬ (b < a) := by omega
    simp [h, this, boolNot]
  · have : b < a := by omega
    simp [h, this, boolNot]

/-- Signed integer `=` (`[true]` iff `a = b`). -/
def intEqBits (x y : List Bool) : List Bool := boolAnd (intLeBits x y) (intLeBits y x)

theorem BitPoly.intEqBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intEqBits (x v) (y v)) :=
  BitPoly.boolAnd (BitPoly.intLeBits hx hy) (BitPoly.intLeBits hy hx)

theorem intEqBits_eq (a b : ℤ) :
    intEqBits (encodeInt a) (encodeInt b) = if a = b then [true] else [] := by
  unfold intEqBits
  rw [intLeBits_eq, intLeBits_eq]
  by_cases h : a = b
  · simp [h, boolAnd]
  · by_cases h1 : a ≤ b
    · have h2 : ¬ (b ≤ a) := by omega
      simp [h, h1, h2, boolAnd]
    · simp [h, h1, boolAnd]

/-- Signed integer `min` and `max`. -/
def intMinBits (x y : List Bool) : List Bool := bitIf (intLeBits x y) x y
def intMaxBits (x y : List Bool) : List Bool := bitIf (intLeBits x y) y x

theorem BitPoly.intMinBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intMinBits (x v) (y v)) :=
  BitPoly.bitIf (BitPoly.intLeBits hx hy) hx hy

theorem BitPoly.intMaxBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.intMaxBits (x v) (y v)) :=
  BitPoly.bitIf (BitPoly.intLeBits hx hy) hy hx

theorem intMinBits_eq (a b : ℤ) : intMinBits (encodeInt a) (encodeInt b) = encodeInt (min a b) := by
  unfold intMinBits; rw [intLeBits_eq]; split_ifs with h
  · simp [bitIf_true, min_eq_left h]
  · simp [bitIf_false, min_eq_right (le_of_not_ge h)]

theorem intMaxBits_eq (a b : ℤ) : intMaxBits (encodeInt a) (encodeInt b) = encodeInt (max a b) := by
  unfold intMaxBits; rw [intLeBits_eq]; split_ifs with h
  · simp [bitIf_true, max_eq_right h]
  · simp [bitIf_false, max_eq_left (le_of_not_ge h)]

/-- Floor division `a / d` for `a : ℤ` and positive `d : ℕ` (given as little-endian binary `d_bin`),
matching `Int.ediv a (d : ℤ)` (`⌊a / d⌋`). -/
def intDivPosBits (x d_bin : List Bool) : List Bool :=
  let w := x ++ d_bin
  let q := divBits w x.tail d_bin
  let r := modBits w x.tail d_bin
  let rZero := leBits w r []
  let sx := match x with | true :: _ => [true] | _ => []
  let qPlus1 := addBits (q ++ [true]) q [true]
  let negMag := bitIf rZero q qPlus1
  bitIf sx (normIntBits (true :: negMag)) (normIntBits (false :: q))

theorem BitPoly.intDivPosBits {m : ℕ} {x d_bin : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hd : BitPoly d_bin) :
    BitPoly (fun v => BitPolyFearnleyPrim.intDivPosBits (x v) (d_bin v)) := by
  have hw := BitPoly.append hx hd
  have hq := BitPoly.divBits hw (BitPoly.tail hx) hd
  have hr := BitPoly.modBits hw (BitPoly.tail hx) hd
  have hr0 := BitPoly.leBits hw hr (BitPoly.nil (m := m))
  have hsx : BitPoly (fun v => match x v with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hx (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])).of_eq fun v => by
      cases x v with | nil => rfl | cons b bs => cases b <;> rfl
  have hq1 := BitPoly.addBits (BitPoly.append hq (BitPoly.const [true])) hq (BitPoly.const [true])
  have hneg := BitPoly.bitIf hr0 hq hq1
  exact BitPoly.bitIf hsx (BitPoly.normIntBits (BitPoly.cons true hneg))
    (BitPoly.normIntBits (BitPoly.cons false hq))

/-! ## 5. `Option ℤ` Encoding & Floyd–Warshall Tropical Semiring Ops -/

/-- Canonical encoding of `Option ℤ`: `none ↦ []`, `some z ↦ true :: encodeInt z`. -/
def encodeOptInt : Option ℤ → List Bool
  | none => []
  | some z => true :: encodeInt z

def optIntMinBits (x y : List Bool) : List Bool :=
  match x with
  | [] => y
  | _ :: _ =>
    match y with
    | [] => x
    | _ :: _ => true :: intMinBits x.tail y.tail

def optIntAddBits (x y : List Bool) : List Bool :=
  match x with
  | [] => []
  | _ :: _ =>
    match y with
    | [] => []
    | _ :: _ => true :: intAddBits x.tail y.tail

theorem BitPoly.optIntMinBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.optIntMinBits (x v) (y v)) := by
  have hboth := BitPoly.cons true (BitPoly.intMinBits (BitPoly.tail hx) (BitPoly.tail hy))
  have hinner := BitPoly.cond hy hx hboth hboth
  exact (BitPoly.cond hx hy hinner hinner).of_eq fun v => by
    unfold BitPolyFearnleyPrim.optIntMinBits
    cases x v with
    | nil => rfl
    | cons bx xs =>
      cases bx <;> cases y v with
      | nil => rfl
      | cons by_ ys => cases by_ <;> rfl

theorem BitPoly.optIntAddBits {m : ℕ} {x y : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => BitPolyFearnleyPrim.optIntAddBits (x v) (y v)) := by
  have hboth := BitPoly.cons true (BitPoly.intAddBits (BitPoly.tail hx) (BitPoly.tail hy))
  have hinner := BitPoly.cond hy (BitPoly.nil (m := m)) hboth hboth
  exact (BitPoly.cond hx (BitPoly.nil (m := m)) hinner hinner).of_eq fun v => by
    unfold BitPolyFearnleyPrim.optIntAddBits
    cases x v with
    | nil => rfl
    | cons bx xs =>
      cases bx <;> cases y v with
      | nil => rfl
      | cons by_ ys => cases by_ <;> rfl

def optMinZ : Option ℤ → Option ℤ → Option ℤ
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

def optAddZ : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (a + b)
  | _, _ => none

theorem optIntMinBits_eq (a b : Option ℤ) :
    optIntMinBits (encodeOptInt a) (encodeOptInt b) = encodeOptInt (optMinZ a b) := by
  cases a <;> cases b <;> simp [encodeOptInt, optIntMinBits, optMinZ, intMinBits_eq]

theorem optIntAddBits_eq (a b : Option ℤ) :
    optIntAddBits (encodeOptInt a) (encodeOptInt b) = encodeOptInt (optAddZ a b) := by
  cases a <;> cases b <;> simp [encodeOptInt, optIntAddBits, optAddZ, intAddBits_eq]

/-! ## 6. Unreduced Fraction Arithmetic `(num : ℤ, den : ℕ)` & `Nat.sqrt` -/

/-- Unreduced rational fraction `num / den` (`den > 0`) packed via `pack2 (encodeInt num) (natToBin den)`. -/
def encodeFrac (num : ℤ) (den : ℕ) : List Bool :=
  pack2 (encodeInt num) (natToBin den)

def fracAddBits (p q : List Bool) : List Bool :=
  let n1 := fstBits p; let d1 := sndBits p
  let n2 := fstBits q; let d2 := sndBits q
  let num := intAddBits (intMulBits n1 (false :: d2)) (intMulBits n2 (false :: d1))
  let den := stripTrailingFalse (mulBits (d1 ++ d2) d1 d2)
  pack2 num den

def fracSubBits (p q : List Bool) : List Bool :=
  let n1 := fstBits p; let d1 := sndBits p
  let n2 := fstBits q; let d2 := sndBits q
  let num := intSubBits (intMulBits n1 (false :: d2)) (intMulBits n2 (false :: d1))
  let den := stripTrailingFalse (mulBits (d1 ++ d2) d1 d2)
  pack2 num den

def fracMulBits (p q : List Bool) : List Bool :=
  let n1 := fstBits p; let d1 := sndBits p
  let n2 := fstBits q; let d2 := sndBits q
  let num := intMulBits n1 n2
  let den := stripTrailingFalse (mulBits (d1 ++ d2) d1 d2)
  pack2 num den

def fracLtBits (p q : List Bool) : List Bool :=
  intLtBits (intMulBits (fstBits p) (false :: sndBits q))
            (intMulBits (fstBits q) (false :: sndBits p))

def fracLeBits (p q : List Bool) : List Bool :=
  intLeBits (intMulBits (fstBits p) (false :: sndBits q))
            (intMulBits (fstBits q) (false :: sndBits p))

theorem BitPoly.fracAddBits {m : ℕ} {p q : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hq : BitPoly q) :
    BitPoly (fun v => BitPolyFearnleyPrim.fracAddBits (p v) (q v)) := by
  have hn1 := BitPoly.fstBits hp; have hd1 := BitPoly.sndBits hp
  have hn2 := BitPoly.fstBits hq; have hd2 := BitPoly.sndBits hq
  exact BitPoly.pack2
    (BitPoly.intAddBits (BitPoly.intMulBits hn1 (BitPoly.cons false hd2))
                        (BitPoly.intMulBits hn2 (BitPoly.cons false hd1)))
    (BitPoly.stripTrailingFalse (BitPoly.mulBits (BitPoly.append hd1 hd2) hd1 hd2))

theorem BitPoly.fracSubBits {m : ℕ} {p q : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hq : BitPoly q) :
    BitPoly (fun v => BitPolyFearnleyPrim.fracSubBits (p v) (q v)) := by
  have hn1 := BitPoly.fstBits hp; have hd1 := BitPoly.sndBits hp
  have hn2 := BitPoly.fstBits hq; have hd2 := BitPoly.sndBits hq
  exact BitPoly.pack2
    (BitPoly.intSubBits (BitPoly.intMulBits hn1 (BitPoly.cons false hd2))
                        (BitPoly.intMulBits hn2 (BitPoly.cons false hd1)))
    (BitPoly.stripTrailingFalse (BitPoly.mulBits (BitPoly.append hd1 hd2) hd1 hd2))

theorem BitPoly.fracMulBits {m : ℕ} {p q : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hq : BitPoly q) :
    BitPoly (fun v => BitPolyFearnleyPrim.fracMulBits (p v) (q v)) := by
  have hn1 := BitPoly.fstBits hp; have hd1 := BitPoly.sndBits hp
  have hn2 := BitPoly.fstBits hq; have hd2 := BitPoly.sndBits hq
  exact BitPoly.pack2 (BitPoly.intMulBits hn1 hn2)
    (BitPoly.stripTrailingFalse (BitPoly.mulBits (BitPoly.append hd1 hd2) hd1 hd2))

theorem BitPoly.fracLtBits {m : ℕ} {p q : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hq : BitPoly q) :
    BitPoly (fun v => BitPolyFearnleyPrim.fracLtBits (p v) (q v)) :=
  BitPoly.intLtBits
    (BitPoly.intMulBits (BitPoly.fstBits hp) (BitPoly.cons false (BitPoly.sndBits hq)))
    (BitPoly.intMulBits (BitPoly.fstBits hq) (BitPoly.cons false (BitPoly.sndBits hp)))

theorem BitPoly.fracLeBits {m : ℕ} {p q : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hq : BitPoly q) :
    BitPoly (fun v => BitPolyFearnleyPrim.fracLeBits (p v) (q v)) :=
  BitPoly.intLeBits
    (BitPoly.intMulBits (BitPoly.fstBits hp) (BitPoly.cons false (BitPoly.sndBits hq)))
    (BitPoly.intMulBits (BitPoly.fstBits hq) (BitPoly.cons false (BitPoly.sndBits hp)))

/-- Binary search `Nat.sqrt` on little-endian binary `a` (`|a|` steps, each O(`|a|^2`) bits). -/
def natSqrtBits (a : List Bool) : List Bool :=
  let w := a ++ [true]
  let init := pack2 [] (addBits w a [true])
  let step : List Bool → List Bool → List Bool := fun _ st =>
    let lo := fstBits st
    let hi := sndBits st
    let sum := addBits w lo hi
    let mid := sum.tail
    let sq := mulBits w mid mid
    let ok := leBits (sq ++ a) sq a
    bitIf ok (pack2 mid hi) (pack2 lo mid)
  let bound := w ++ w ++ w ++ w ++ [true, true, true, true, true, true, true, true]
  fstBits (clampedLoop bound step init w)

theorem BitPoly.natSqrtBits {m : ℕ} {a : (Fin m → List Bool) → List Bool} (ha : BitPoly a) :
    BitPoly (fun v => BitPolyFearnleyPrim.natSqrtBits (a v)) := by
  have hw := BitPoly.append ha (BitPoly.const [true])
  have hinit := BitPoly.pack2 (BitPoly.nil (m := m)) (BitPoly.addBits hw ha (BitPoly.const [true]))
  have hbound := BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hw hw) hw) hw)
    (BitPoly.const [true, true, true, true, true, true, true, true])
  have hstep : BitPoly (fun u : Fin (m + 2) → List Bool =>
      let av := a (Fin.tail (Fin.tail u))
      let wv := av ++ [true]
      let st := u 1
      let lo := BitPolyFearnleyPrim.fstBits st
      let hi := BitPolyFearnleyPrim.sndBits st
      let mid := (addBits wv lo hi).tail
      let sq := mulBits wv mid mid
      let ok := leBits (sq ++ av) sq av
      bitIf ok (BitPolyFearnleyPrim.pack2 mid hi) (BitPolyFearnleyPrim.pack2 lo mid)) := by
    have ha2 : BitPoly (fun u : Fin (m + 2) → List Bool => a (Fin.tail (Fin.tail u))) :=
      BitPoly.comp ha (fun i => BitPoly.proj i.succ.succ)
    have hw2 := BitPoly.append ha2 (BitPoly.const [true])
    have hst : BitPoly (fun u : Fin (m + 2) → List Bool => u 1) := BitPoly.proj 1
    have hlo := BitPoly.fstBits hst
    have hhi := BitPoly.sndBits hst
    have hmid := BitPoly.tail (BitPoly.addBits hw2 hlo hhi)
    have hsq := BitPoly.mulBits hw2 hmid hmid
    have hok := BitPoly.leBits (BitPoly.append hsq ha2) hsq ha2
    exact BitPoly.bitIf hok (BitPoly.pack2 hmid hhi) (BitPoly.pack2 hlo hmid)
  exact BitPoly.fstBits (BitPoly.clampedLoop hbound hw hinit hstep)

/-! ## 7. Polynomial Unary Clock Builders -/

/-- Doubles a unary list `s ↦ s ++ s`. -/
def doubleUnary (s : List Bool) : List Bool := s ++ s

theorem BitPoly.doubleUnary {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.doubleUnary (f v)) :=
  BitPoly.append hf hf

/-- Multiplies unary length by `2^10 = 1024`. -/
def mul1024Unary (s : List Bool) : List Bool :=
  doubleUnary (doubleUnary (doubleUnary (doubleUnary (doubleUnary
    (doubleUnary (doubleUnary (doubleUnary (doubleUnary (doubleUnary s)))))))))

theorem BitPoly.mul1024Unary {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.mul1024Unary (f v)) := by
  unfold BitPolyFearnleyPrim.mul1024Unary
  repeat apply BitPoly.doubleUnary
  exact hf

theorem mul1024Unary_length (s : List Bool) : (mul1024Unary s).length = 1024 * s.length := by
  unfold mul1024Unary doubleUnary; simp only [List.length_append]; omega

/-- Raises unary length to the 128th power (`|s|^128`) via 7 squarings of `unaryMul`. -/
def pow128Unary (s : List Bool) : List Bool :=
  let s2 := EntropyGames.BitPolyFaddeev.unaryMul s s
  let s4 := EntropyGames.BitPolyFaddeev.unaryMul s2 s2
  let s8 := EntropyGames.BitPolyFaddeev.unaryMul s4 s4
  let s16 := EntropyGames.BitPolyFaddeev.unaryMul s8 s8
  let s32 := EntropyGames.BitPolyFaddeev.unaryMul s16 s16
  let s64 := EntropyGames.BitPolyFaddeev.unaryMul s32 s32
  EntropyGames.BitPolyFaddeev.unaryMul s64 s64

theorem BitPoly.pow128Unary {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyFearnleyPrim.pow128Unary (f v)) := by
  unfold BitPolyFearnleyPrim.pow128Unary
  have h2 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul hf hf
  have h4 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h2 h2
  have h8 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h4 h4
  have h16 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h8 h8
  have h32 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h16 h16
  have h64 := EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h32 h32
  exact EntropyGames.BitPolyFaddeev.BitPoly.unaryMul h64 h64

theorem pow128Unary_length (s : List Bool) : (pow128Unary s).length = s.length ^ 128 := by
  unfold pow128Unary
  simp only [EntropyGames.BitPolyFaddeev.unaryMul_length]
  ring

end BitPolyFearnleyPrim
end EntropyGames.TM2
