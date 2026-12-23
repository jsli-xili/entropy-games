import EntropyGames.TM2.BitPolyFearnleySum
import EntropyGames.TM2.BitPolyFaddeevBits

/-!
# BitPoly Compilation of Fearnley's Compressed Bettor State (`BitPolyFearnleyState`)

Compiles Fearnley's pruned `CompressedState` representation and all state transitions
(`initCompressedState`, `scaleCompressedState cFrac`, `updateCompressedThresholdsPruned`,
`roundCompressedUpdatePruned`) into `BitPoly` bitstring functions using exact fixed-scale
integer weights `wInt : ℤ` representing `wInt / Q_denom` (where `Q_denom = 2 ^ Q_exp`):

1. **Framed-List Combinators**: `mulUnary`, `pad1024`, `framedFilterBits`, `framedMapBits`,
   `framedFlatMapBits`, `framedFoldBits`, `framedZipWithBits`, `framedCartProdBits`.
2. **Pure-`ℤ` Scaled State (`ZCompressedState`)**: exact mirror of `CompressedState` with
   `wInt : ℤ` cell weights, proving exact commutation with `CompressedState` under
   power-of-2 divisibility (`16384 ∣ wInt` for scaling, `2^18 ∣ wInt` for round updates).
3. **BitPoly State Transitions**: `initZStateBits`, `scaleZState14Bits`,
   `updateZThresholdsPrunedBits`, `roundZUpdatePrunedBits` — all proved `BitPoly` with
   exact `*_eq` theorems.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyState

open BitPolyAlgebra BitPolyArith EntropyGames.BitPolyFaddeev BitPolyFearnleyPrim BitPolyFearnleyDBM
  BitPolyFearnleyCells BitPolyFearnleySum
open EntropyGames.Fearnley

/-! ## 1. Unary Multiplication, Padding & Framed-List Combinators -/

@[simp] theorem unaryConst_length (n : ℕ) : (unaryConst n).length = n := List.length_replicate

/-- Unary multiplication: returns a bitstring of length `a.length * b.length`. -/
def mulUnary (a b : List Bool) : List Bool :=
  fixedLoop (fun _ acc => acc ++ b) [] a

theorem mulUnary_length (a b : List Bool) : (mulUnary a b).length = a.length * b.length := by
  unfold mulUnary
  induction a with
  | nil => simp [fixedLoop]
  | cons _ cs ih =>
    simp only [fixedLoop, List.length_append, List.length_cons, ih]
    ring

theorem BitPoly.mulUnary {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.mulUnary (a v) (b v)) := by
  obtain ⟨Cb, Db, hCb⟩ := hb.length_poly
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      w 1 ++ b (Fin.tail (Fin.tail w))) :=
    BitPoly.append (BitPoly.proj 1) (BitPoly.comp hb (fun i => BitPoly.proj i.succ.succ))
  refine (BitPoly.fixedLoop Cb (Db + 1) ha (BitPoly.nil (m := m)) hstep ?_).of_eq fun v => rfl
  intro c v
  have hlen : (fixedLoop (fun cs acc => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
      b (Fin.tail (Fin.tail (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool)))) [] c).length =
      c.length * (b v).length := by
    have hfl : ∀ (c' : List Bool),
        fixedLoop (fun cs acc => (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool) 1 ++
          b (Fin.tail (Fin.tail (Fin.cons cs (Fin.cons acc v) : Fin (m + 2) → List Bool)))) [] c' =
          fixedLoop (fun _ acc => acc ++ b v) [] c' := by
      intro c'; induction c' with
      | nil => rfl
      | cons _ cs ih => simp only [fixedLoop, ih]; rfl
    rw [hfl c]
    exact mulUnary_length c (b v)
  rw [hlen]
  have hb_le : (b v).length ≤ Cb * (tupleLen v + 1) ^ Db := hCb v
  have hc_le : c.length ≤ c.length + tupleLen v + 1 := by omega
  have htv_le : tupleLen v + 1 ≤ c.length + tupleLen v + 1 := by omega
  calc c.length * (b v).length
      ≤ (c.length + tupleLen v + 1) * (Cb * (tupleLen v + 1) ^ Db) :=
        Nat.mul_le_mul hc_le hb_le
    _ = Cb * ((c.length + tupleLen v + 1) * (tupleLen v + 1) ^ Db) := by ring
    _ ≤ Cb * ((c.length + tupleLen v + 1) * (c.length + tupleLen v + 1) ^ Db) :=
        Nat.mul_le_mul_left Cb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htv_le Db))
    _ = Cb * (c.length + tupleLen v + 1) ^ (Db + 1) := by rw [pow_succ']

/-- Generous unary padding: length `1024 * (x.length + 1)`. -/
def pad1024 (x : List Bool) : List Bool :=
  mul1024Unary (x ++ unaryConst 1)

theorem pad1024_length (x : List Bool) : (pad1024 x).length = 1024 * (x.length + 1) := by
  unfold pad1024
  rw [mul1024Unary_length, List.length_append, unaryConst_length]

theorem BitPoly.pad1024 {m : ℕ} {x : (Fin m → List Bool) → List Bool} (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFearnleyState.pad1024 (x v)) :=
  BitPoly.mul1024Unary (BitPoly.append hx (BitPoly.const _))

/-- Unary equality test on two unary bitstrings `a, b` (`[true]` iff `a.length = b.length`). -/
def unaryToIntBits (a : List Bool) : List Bool :=
  false :: stripTrailingFalse (unaryToBinLoop a)

theorem BitPoly.unaryToIntBits {m : ℕ} {a : (Fin m → List Bool) → List Bool} (ha : BitPoly a) :
    BitPoly (fun v => BitPolyFearnleyState.unaryToIntBits (a v)) :=
  BitPoly.cons false (BitPoly.stripTrailingFalse (BitPoly.comp unaryToBinLoop_bitPoly1 (fun _ => ha)))

theorem unaryToIntBits_eq (a : List Bool) :
    unaryToIntBits a = encZ (a.length : ℤ) := by
  unfold unaryToIntBits encZ BitPolyFearnleyPrim.encodeInt
  rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val]
  simp

def unaryEqBits (a b : List Bool) : List Bool :=
  intEqBits (unaryToIntBits a) (unaryToIntBits b)

theorem BitPoly.unaryEqBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.unaryEqBits (a v) (b v)) :=
  BitPoly.intEqBits (BitPoly.unaryToIntBits ha) (BitPoly.unaryToIntBits hb)

theorem unaryEqBits_eq (a b : List Bool) :
    unaryEqBits a b = if a.length = b.length then [true] else [] := by
  unfold unaryEqBits
  rw [unaryToIntBits_eq, unaryToIntBits_eq, intEqBits_eq]
  simp

theorem frame_length_ge_two (x : List Bool) : 2 ≤ (frame x).length := by
  rw [frame_eq, List.length_append]
  have h2 := EntropyGames.encodeNat_length_ge_two x.length
  omega

theorem encodeFramedList_length_ge (xs : List (List Bool)) :
    xs.length ≤ (encodeFramedList xs).length := by
  induction xs with
  | nil => simp [encodeFramedList]
  | cons a t ih =>
    simp only [encodeFramedList, List.length_append, List.length_cons]
    have := frame_length_ge_two a
    omega

theorem encodeFramedList_append_singleton (xs : List (List Bool)) (y : List Bool) :
    encodeFramedList (xs ++ [y]) = encodeFramedList xs ++ frame y := by
  rw [encodeFramedList_append, encodeFramedList_cons, encodeFramedList_nil, List.append_nil]

theorem pack2_length_le (a b : List Bool) :
    (pack2 a b).length ≤ 3 * a.length + b.length + 4 := by
  unfold pack2
  rw [List.length_append]
  have := frame_length_le a
  omega

theorem pack3_length_le (a b c : List Bool) :
    (pack3 a b c).length ≤ 3 * a.length + 3 * b.length + c.length + 8 := by
  unfold pack3
  have h1 := pack2_length_le a (pack2 b c)
  have h2 := pack2_length_le b c
  omega

/-- Generic `BitPoly`-friendly framed-list fold using `clampedLoop`. -/
def framedFoldBits (bound : List Bool) (step : List Bool → List Bool → List Bool)
    (init xs : List Bool) : List Bool :=
  sndBits (clampedLoop bound
    (fun _ st =>
      let rem := fstBits st
      let acc := sndBits st
      bitIf (framedNonEmpty rem)
        (pack2 (unframeRest rem) (step acc (unframeHead rem)))
        st)
    (pack2 xs init) xs)

theorem BitPoly.framedFoldBits {m : ℕ}
    {bound init xs : (Fin m → List Bool) → List Bool}
    {step : (Fin (m + 2) → List Bool) → List Bool}
    (hbound : BitPoly bound) (hinit : BitPoly init) (hxs : BitPoly xs)
    (hstep : BitPoly step) :
    BitPoly (fun v =>
      BitPolyFearnleyState.framedFoldBits (bound v)
        (fun acc elem => step (Fin.cons acc (Fin.cons elem v))) (init v) (xs v)) := by
  have hrem : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (w 1)) :=
    BitPoly.fstBits (BitPoly.proj 1)
  have hacc : BitPoly (fun w : Fin (m + 2) → List Bool => sndBits (w 1)) :=
    BitPoly.sndBits (BitPoly.proj 1)
  have hcall : BitPoly (fun w : Fin (m + 2) → List Bool =>
      step (Fin.cons (sndBits (w 1)) (Fin.cons (unframeHead (fstBits (w 1))) (Fin.tail (Fin.tail w))))) :=
    BitPoly.comp hstep (fun i =>
      Fin.cases hacc (fun j => Fin.cases (BitPoly.unframeHead hrem) (fun k => BitPoly.proj k.succ.succ) j) i)
  have hloop_step : BitPoly (fun w : Fin (m + 2) → List Bool =>
      let rem := fstBits (w 1)
      let acc := sndBits (w 1)
      bitIf (framedNonEmpty rem)
        (pack2 (unframeRest rem) (step (Fin.cons acc (Fin.cons (unframeHead rem) (Fin.tail (Fin.tail w))))))
        (w 1)) :=
    BitPoly.bitIf (BitPoly.framedNonEmpty hrem)
      (BitPoly.pack2 (BitPoly.unframeRest hrem) hcall)
      (BitPoly.proj 1)
  exact BitPoly.sndBits (BitPoly.clampedLoop hbound hxs (BitPoly.pack2 hxs hinit) hloop_step)

theorem framedFoldBits_eq {bound : List Bool} {step : List Bool → List Bool → List Bool}
    {init : List Bool} {L : List (List Bool)}
    (hlen : ∀ k ≤ L.length,
      (pack2 (encodeFramedList (L.drop k)) ((L.take k).foldl step init)).length ≤ bound.length) :
    framedFoldBits bound step init (encodeFramedList L) = L.foldl step init := by
  unfold framedFoldBits
  set xs := encodeFramedList L
  set fstep : List Bool → List Bool → List Bool := fun _ st =>
    let rem := fstBits st
    let acc := sndBits st
    bitIf (framedNonEmpty rem)
      (pack2 (unframeRest rem) (step acc (unframeHead rem)))
      st
  have hcl : ∀ (c : List Bool),
      clampedLoop bound fstep (pack2 xs init) c =
        pack2 (encodeFramedList (L.drop c.length)) ((L.take c.length).foldl step init) := by
    intro c
    induction c with
    | nil =>
      simp only [clampedLoop, fixedLoop, List.length_nil, List.drop_zero, List.take_zero, List.foldl_nil]
      have h0 := hlen 0 (Nat.zero_le _)
      simp only [List.drop_zero, List.take_zero, List.foldl_nil] at h0
      exact List.take_of_length_le h0
    | cons _ cs ih =>
      simp only [clampedLoop, fixedLoop] at ih ⊢
      rw [ih]
      dsimp only [fstep]
      rw [fstBits_pack2, sndBits_pack2, framedNonEmpty_encodeFramedList]
      by_cases hlt : cs.length < L.length
      · have hne : (L.drop cs.length).isEmpty = false := by
          cases hd : L.drop cs.length with
          | nil => have := congrArg List.length hd; simp at this; omega
          | cons _ _ => rfl
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte, bitIf]
        have hcons : L.drop cs.length = L[cs.length]'hlt :: L.drop (cs.length + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hcons, unframeHead_framedList_cons, unframeRest_framedList_cons]
        have htake : L.take (cs.length + 1) = L.take cs.length ++ [L[cs.length]'hlt] :=
          List.take_succ_eq_append_getElem hlt
        have hlen1 := hlen (cs.length + 1) (by omega)
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil] at hlen1
        rw [List.length_cons, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact List.take_of_length_le hlen1
      · have hle : L.length ≤ cs.length := Nat.le_of_not_lt hlt
        have hd : L.drop cs.length = [] := List.drop_of_length_le hle
        have hd1 : L.drop (cs.length + 1) = [] := List.drop_of_length_le (by omega)
        have ht : L.take cs.length = L := List.take_of_length_le hle
        have ht1 : L.take (cs.length + 1) = L := List.take_of_length_le (by omega)
        rw [hd]
        simp only [List.isEmpty_nil, ↓reduceIte, bitIf]
        rw [List.length_cons, hd1, ht, ht1]
        have hL := hlen L.length (le_refl _)
        rw [List.drop_of_length_le (le_refl _), List.take_of_length_le (le_refl _)] at hL
        exact List.take_of_length_le hL
  rw [hcl xs]
  have hge : L.length ≤ xs.length := encodeFramedList_length_ge L
  rw [sndBits_pack2, List.take_of_length_le hge]

/-- `BitPoly` framed-list filter (self-bounding). -/
def framedFilterBits (p : List Bool → List Bool) (xs : List Bool) : List Bool :=
  let bound := xs ++ xs ++ xs ++ xs ++ unaryConst 16
  framedFoldBits bound (fun acc elem => bitIf (p elem) (acc ++ frame elem) acc) [] xs

theorem BitPoly.framedFilterBits {m : ℕ}
    {p : (Fin (m + 1) → List Bool) → List Bool}
    {xs : (Fin m → List Bool) → List Bool}
    (hp : BitPoly p) (hxs : BitPoly xs) :
    BitPoly (fun v =>
      BitPolyFearnleyState.framedFilterBits (fun elem => p (Fin.cons elem v)) (xs v)) := by
  have hbound : BitPoly (fun v => xs v ++ xs v ++ xs v ++ xs v ++ unaryConst 16) :=
    BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hxs hxs) hxs) hxs) (BitPoly.const _)
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      bitIf (p (Fin.cons (w 1) (Fin.tail (Fin.tail w))))
        (w 0 ++ frame (w 1)) (w 0)) :=
    BitPoly.bitIf
      (BitPoly.comp hp (fun i => Fin.cases (BitPoly.proj 1) (fun j => BitPoly.proj j.succ.succ) i))
      (BitPoly.append (BitPoly.proj 0) (BitPoly.frame (BitPoly.proj 1)))
      (BitPoly.proj 0)
  exact (BitPoly.framedFoldBits hbound (BitPoly.nil (m := m)) hxs hstep).of_eq fun _ => rfl

private theorem foldl_filter_framed (p : List Bool → List Bool) (pb : List Bool → Bool)
    (hp : ∀ x, p x = if pb x then [true] else []) (L : List (List Bool)) (acc : List (List Bool)) :
    L.foldl (fun a elem => bitIf (p elem) (a ++ frame elem) a) (encodeFramedList acc) =
      encodeFramedList (acc ++ L.filter pb) := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.filter_cons, hp x]
    cases pb x with
    | false => simpa [bitIf] using ih acc
    | true =>
      simp only [↓reduceIte, bitIf]
      rw [← encodeFramedList_append_singleton]
      exact (ih (acc ++ [x])).trans (by simp [List.append_assoc])

private theorem encodeFramedList_length_mono_sublist {L1 L2 : List (List Bool)}
    (h : L1.Sublist L2) : (encodeFramedList L1).length ≤ (encodeFramedList L2).length := by
  induction h with
  | slnil => exact le_refl _
  | cons a _ ih => simp only [encodeFramedList, List.length_append]; omega
  | cons_cons a _ ih => simp only [encodeFramedList, List.length_append]; omega

theorem framedFilterBits_eq {p : List Bool → List Bool} {pb : List Bool → Bool}
    (hp : ∀ x, p x = if pb x then [true] else []) (L : List (List Bool)) :
    framedFilterBits p (encodeFramedList L) = encodeFramedList (L.filter pb) := by
  unfold framedFilterBits
  rw [framedFoldBits_eq]
  · simpa [encodeFramedList] using foldl_filter_framed p pb hp L []
  · intro k _
    have hacc : (L.take k).foldl (fun a elem => bitIf (p elem) (a ++ frame elem) a) [] =
        encodeFramedList ((L.take k).filter pb) := by
      simpa [encodeFramedList] using foldl_filter_framed p pb hp (L.take k) []
    rw [hacc]
    have h1 := pack2_length_le (encodeFramedList (L.drop k)) (encodeFramedList ((L.take k).filter pb))
    have hdrop : (encodeFramedList (L.drop k)).length ≤ (encodeFramedList L).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k L)
    have hfilt : (encodeFramedList ((L.take k).filter pb)).length ≤ (encodeFramedList L).length :=
      encodeFramedList_length_mono_sublist ((List.filter_sublist).trans (List.take_sublist k L))
    simp only [List.length_append, unaryConst_length]
    omega

/-- `BitPoly` framed-list map using `framedFoldBits`. -/
def framedMapBits (bound : List Bool) (f : List Bool → List Bool) (xs : List Bool) : List Bool :=
  framedFoldBits bound (fun acc elem => acc ++ frame (f elem)) [] xs

theorem BitPoly.framedMapBits {m : ℕ}
    {bound xs : (Fin m → List Bool) → List Bool}
    {f : (Fin (m + 1) → List Bool) → List Bool}
    (hbound : BitPoly bound) (hf : BitPoly f) (hxs : BitPoly xs) :
    BitPoly (fun v =>
      BitPolyFearnleyState.framedMapBits (bound v)
        (fun elem => f (Fin.cons elem v)) (xs v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      w 0 ++ frame (f (Fin.cons (w 1) (Fin.tail (Fin.tail w))))) :=
    BitPoly.append (BitPoly.proj 0)
      (BitPoly.frame (BitPoly.comp hf
        (fun i => Fin.cases (BitPoly.proj 1) (fun j => BitPoly.proj j.succ.succ) i)))
  exact (BitPoly.framedFoldBits hbound (BitPoly.nil (m := m)) hxs hstep).of_eq fun _ => rfl

private theorem foldl_map_framed (f : List Bool → List Bool)
    (L : List (List Bool)) (acc : List (List Bool)) :
    L.foldl (fun a elem => a ++ frame (f elem)) (encodeFramedList acc) =
      encodeFramedList (acc ++ L.map f) := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [← encodeFramedList_append_singleton, ih (acc ++ [f x])]
    simp [List.append_assoc]

theorem framedMapBits_eq {bound : List Bool} {f : List Bool → List Bool} {L : List (List Bool)}
    (hlen : 3 * (encodeFramedList L).length + (encodeFramedList (L.map f)).length + 4 ≤ bound.length) :
    framedMapBits bound f (encodeFramedList L) = encodeFramedList (L.map f) := by
  unfold framedMapBits
  rw [framedFoldBits_eq]
  · have h := foldl_map_framed f L []; simpa [encodeFramedList_nil] using h
  · intro k _
    have hacc : (L.take k).foldl (fun a elem => a ++ frame (f elem)) [] =
        encodeFramedList ((L.take k).map f) := by
      have h := foldl_map_framed f (L.take k) []; simpa [encodeFramedList_nil] using h
    rw [hacc]
    have h1 := pack2_length_le (encodeFramedList (L.drop k)) (encodeFramedList ((L.take k).map f))
    have hdrop : (encodeFramedList (L.drop k)).length ≤ (encodeFramedList L).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k L)
    have hmap : (encodeFramedList ((L.take k).map f)).length ≤ (encodeFramedList (L.map f)).length :=
      encodeFramedList_length_mono_sublist (List.Sublist.map f (List.take_sublist k L))
    omega

/-- `BitPoly` framed-list `flatMap` using `framedFoldBits`. -/
def framedFlatMapBits (bound : List Bool) (f : List Bool → List Bool) (xs : List Bool) : List Bool :=
  framedFoldBits bound (fun acc elem => acc ++ f elem) [] xs

theorem BitPoly.framedFlatMapBits {m : ℕ}
    {bound xs : (Fin m → List Bool) → List Bool}
    {f : (Fin (m + 1) → List Bool) → List Bool}
    (hbound : BitPoly bound) (hf : BitPoly f) (hxs : BitPoly xs) :
    BitPoly (fun v =>
      BitPolyFearnleyState.framedFlatMapBits (bound v)
        (fun elem => f (Fin.cons elem v)) (xs v)) := by
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      w 0 ++ f (Fin.cons (w 1) (Fin.tail (Fin.tail w)))) :=
    BitPoly.append (BitPoly.proj 0)
      (BitPoly.comp hf
        (fun i => Fin.cases (BitPoly.proj 1) (fun j => BitPoly.proj j.succ.succ) i))
  exact (BitPoly.framedFoldBits hbound (BitPoly.nil (m := m)) hxs hstep).of_eq fun _ => rfl

theorem framedFlatMapBits_eq {bound : List Bool} {f : List Bool → List Bool}
    {fl : List Bool → List (List Bool)} {L : List (List Bool)}
    (hf : ∀ x ∈ L, f x = encodeFramedList (fl x))
    (hlen : 3 * (encodeFramedList L).length + (encodeFramedList (L.flatMap fl)).length + 4 ≤ bound.length) :
    framedFlatMapBits bound f (encodeFramedList L) = encodeFramedList (L.flatMap fl) := by
  unfold framedFlatMapBits
  have hfold_eq : ∀ (M : List (List Bool)), (∀ x ∈ M, f x = encodeFramedList (fl x)) →
      M.foldl (fun a elem => a ++ f elem) [] = encodeFramedList (M.flatMap fl) := by
    intro M hM
    have haux : ∀ (acc : List (List Bool)),
        M.foldl (fun a elem => a ++ f elem) (encodeFramedList acc) =
          encodeFramedList (acc ++ M.flatMap fl) := by
      induction M with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, List.flatMap_cons]
        rw [hM x (List.mem_cons_self ..), ← encodeFramedList_append]
        rw [ih (fun y hy => hM y (List.mem_cons_of_mem x hy)) (acc ++ fl x)]
        simp [List.append_assoc]
    have h0 := haux []; simpa [encodeFramedList_nil] using h0
  rw [framedFoldBits_eq]
  · exact hfold_eq L hf
  · intro k _
    have htake_eq : (L.take k).foldl (fun a elem => a ++ f elem) [] =
        encodeFramedList ((L.take k).flatMap fl) :=
      hfold_eq (L.take k) (fun x hx => hf x (List.mem_of_mem_take hx))
    rw [htake_eq]
    have h1 := pack2_length_le (encodeFramedList (L.drop k)) (encodeFramedList ((L.take k).flatMap fl))
    have hdrop : (encodeFramedList (L.drop k)).length ≤ (encodeFramedList L).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k L)
    have hfm : (encodeFramedList ((L.take k).flatMap fl)).length ≤ (encodeFramedList (L.flatMap fl)).length := by
      have hsub : ((L.take k).flatMap fl).Sublist (L.flatMap fl) := by
        have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
        conv_rhs => rw [hsp, List.flatMap_append]
        exact List.sublist_append_left _ _
      exact encodeFramedList_length_mono_sublist hsub
    omega

/-- `BitPoly` framed-list zipWith using `clampedLoop` (clock = `xs`). -/
def framedZipWithBits (bound : List Bool) (f : List Bool → List Bool → List Bool)
    (xs ys : List Bool) : List Bool :=
  p3_3 (clampedLoop bound
    (fun _ st =>
      let rx := p3_1 st
      let ry := p3_2 st
      let acc := p3_3 st
      bitIf (boolAnd (framedNonEmpty rx) (framedNonEmpty ry))
        (pack3 (unframeRest rx) (unframeRest ry) (acc ++ frame (f (unframeHead rx) (unframeHead ry))))
        st)
    (pack3 xs ys []) xs)

theorem BitPoly.framedZipWithBits {m : ℕ}
    {bound xs ys : (Fin m → List Bool) → List Bool}
    {f : (Fin (m + 2) → List Bool) → List Bool}
    (hbound : BitPoly bound) (hf : BitPoly f) (hxs : BitPoly xs) (hys : BitPoly ys) :
    BitPoly (fun v =>
      BitPolyFearnleyState.framedZipWithBits (bound v)
        (fun a b => f (Fin.cons a (Fin.cons b v))) (xs v) (ys v)) := by
  have hrx : BitPoly (fun w : Fin (m + 2) → List Bool => p3_1 (w 1)) := BitPoly.p3_1 (BitPoly.proj 1)
  have hry : BitPoly (fun w : Fin (m + 2) → List Bool => p3_2 (w 1)) := BitPoly.p3_2 (BitPoly.proj 1)
  have hacc : BitPoly (fun w : Fin (m + 2) → List Bool => p3_3 (w 1)) := BitPoly.p3_3 (BitPoly.proj 1)
  have hcall : BitPoly (fun w : Fin (m + 2) → List Bool =>
      f (Fin.cons (unframeHead (p3_1 (w 1))) (Fin.cons (unframeHead (p3_2 (w 1))) (Fin.tail (Fin.tail w))))) :=
    BitPoly.comp hf (fun i =>
      Fin.cases (BitPoly.unframeHead hrx)
        (fun j => Fin.cases (BitPoly.unframeHead hry) (fun k => BitPoly.proj k.succ.succ) j) i)
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      bitIf (boolAnd (framedNonEmpty (p3_1 (w 1))) (framedNonEmpty (p3_2 (w 1))))
        (pack3 (unframeRest (p3_1 (w 1))) (unframeRest (p3_2 (w 1)))
          (p3_3 (w 1) ++ frame (f (Fin.cons (unframeHead (p3_1 (w 1))) (Fin.cons (unframeHead (p3_2 (w 1))) (Fin.tail (Fin.tail w)))))))
        (w 1)) :=
    BitPoly.bitIf
      (BitPoly.boolAnd (BitPoly.framedNonEmpty hrx) (BitPoly.framedNonEmpty hry))
      (BitPoly.pack3 (BitPoly.unframeRest hrx) (BitPoly.unframeRest hry)
        (BitPoly.append hacc (BitPoly.frame hcall)))
      (BitPoly.proj 1)
  exact BitPoly.p3_3 (BitPoly.clampedLoop hbound hxs (BitPoly.pack3 hxs hys (BitPoly.nil (m := m))) hstep)

theorem framedZipWithBits_eq {bound : List Bool} {f : List Bool → List Bool → List Bool}
    {L1 L2 : List (List Bool)} (heqLen : L1.length = L2.length)
    (hlen : 3 * (encodeFramedList L1).length + 3 * (encodeFramedList L2).length +
      (encodeFramedList (List.zipWith f L1 L2)).length + 12 ≤ bound.length) :
    framedZipWithBits bound f (encodeFramedList L1) (encodeFramedList L2) =
      encodeFramedList (List.zipWith f L1 L2) := by
  unfold framedZipWithBits
  set xs := encodeFramedList L1
  set ys := encodeFramedList L2
  have hstep_len : ∀ k ≤ L1.length,
      (pack3 (encodeFramedList (L1.drop k)) (encodeFramedList (L2.drop k))
        (encodeFramedList (List.zipWith f (L1.take k) (L2.take k)))).length ≤ bound.length := by
    intro k hk
    have h1 := pack3_length_le (encodeFramedList (L1.drop k)) (encodeFramedList (L2.drop k))
      (encodeFramedList (List.zipWith f (L1.take k) (L2.take k)))
    have hd1 : (encodeFramedList (L1.drop k)).length ≤ (encodeFramedList L1).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k L1)
    have hd2 : (encodeFramedList (L2.drop k)).length ≤ (encodeFramedList L2).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k L2)
    have hz : (encodeFramedList (List.zipWith f (L1.take k) (L2.take k))).length ≤
        (encodeFramedList (List.zipWith f L1 L2)).length := by
      have hsub : (List.zipWith f (L1.take k) (L2.take k)).Sublist (List.zipWith f L1 L2) := by
        rw [← List.take_zipWith]; exact List.take_sublist k _
      exact encodeFramedList_length_mono_sublist hsub
    dsimp only [xs, ys] at hlen
    omega
  set fstep : List Bool → List Bool → List Bool := fun _ st =>
    let rx := p3_1 st
    let ry := p3_2 st
    let acc := p3_3 st
    bitIf (boolAnd (framedNonEmpty rx) (framedNonEmpty ry))
      (pack3 (unframeRest rx) (unframeRest ry) (acc ++ frame (f (unframeHead rx) (unframeHead ry))))
      st
  have hcl : ∀ (c : List Bool),
      clampedLoop bound fstep (pack3 xs ys []) c =
        pack3 (encodeFramedList (L1.drop c.length)) (encodeFramedList (L2.drop c.length))
          (encodeFramedList (List.zipWith f (L1.take c.length) (L2.take c.length))) := by
    intro c
    induction c with
    | nil =>
      simp only [clampedLoop, fixedLoop, List.length_nil, List.drop_zero, List.take_zero, List.zipWith_nil_left]
      have h0 := hstep_len 0 (Nat.zero_le _); simp only [List.drop_zero, List.take_zero, List.zipWith_nil_left, encodeFramedList_nil] at h0; exact List.take_of_length_le h0
    | cons _ cs ih =>
      simp only [clampedLoop, fixedLoop] at ih ⊢
      rw [ih]
      dsimp only [fstep]
      rw [p3_1_pack3, p3_2_pack3, p3_3_pack3, framedNonEmpty_encodeFramedList, framedNonEmpty_encodeFramedList]
      by_cases hlt : cs.length < L1.length
      · have hlt2 : cs.length < L2.length := by omega
        have hne1 : (L1.drop cs.length).isEmpty = false := by
          cases hd : L1.drop cs.length with
          | nil => have := congrArg List.length hd; simp at this; omega
          | cons _ _ => rfl
        have hne2 : (L2.drop cs.length).isEmpty = false := by
          cases hd : L2.drop cs.length with
          | nil => have := congrArg List.length hd; simp at this; omega
          | cons _ _ => rfl
        rw [hne1, hne2]
        simp only [Bool.false_eq_true, ↓reduceIte, boolAnd, bitIf]
        have hc1 := List.drop_eq_getElem_cons hlt
        have hc2 := List.drop_eq_getElem_cons hlt2
        rw [hc1, hc2, unframeHead_framedList_cons, unframeRest_framedList_cons,
            unframeHead_framedList_cons, unframeRest_framedList_cons,
            ← encodeFramedList_append_singleton]
        have hzw : List.zipWith f (L1.take (cs.length + 1)) (L2.take (cs.length + 1)) =
            List.zipWith f (L1.take cs.length) (L2.take cs.length) ++ [f (L1[cs.length]'hlt) (L2[cs.length]'hlt2)] := by
          rw [List.take_succ_eq_append_getElem hlt, List.take_succ_eq_append_getElem hlt2]
          rw [List.zipWith_append (by simp [List.length_take]; omega)]
          simp
        have hlen1 := hstep_len (cs.length + 1) (by omega)
        rw [hzw] at hlen1
        rw [List.length_cons, hzw]
        exact List.take_of_length_le hlen1
      · have hle1 : L1.length ≤ cs.length := Nat.le_of_not_lt hlt
        have hle2 : L2.length ≤ cs.length := by omega
        rw [List.drop_of_length_le hle1, List.drop_of_length_le hle2]
        simp only [List.isEmpty_nil, ↓reduceIte, boolAnd, bitIf]
        rw [List.length_cons, List.drop_of_length_le (by omega : L1.length ≤ cs.length + 1),
            List.drop_of_length_le (by omega : L2.length ≤ cs.length + 1),
            List.take_of_length_le hle1, List.take_of_length_le hle2,
            List.take_of_length_le (by omega : L1.length ≤ cs.length + 1),
            List.take_of_length_le (by omega : L2.length ≤ cs.length + 1)]
        have hL := hstep_len L1.length (le_refl _)
        rw [List.drop_of_length_le (le_refl _), List.drop_of_length_le (by omega : L2.length ≤ L1.length),
            List.take_of_length_le (le_refl _), List.take_of_length_le (by omega : L2.length ≤ L1.length)] at hL
        exact List.take_of_length_le hL
  rw [hcl xs, p3_3_pack3]
  have hge1 : L1.length ≤ xs.length := encodeFramedList_length_ge L1
  have hge2 : L2.length ≤ xs.length := by omega
  rw [List.take_of_length_le hge1, List.take_of_length_le hge2]

/-- Self-bounding Cartesian product of two framed lists: `[pack2 a b | a ∈ xs, b ∈ ys]`. -/
def framedCartProdBits (xs ys : List Bool) : List Bool :=
  let bOuter := pad1024 (mulUnary (xs ++ unaryConst 1) (ys ++ unaryConst 1))
  framedFlatMapBits bOuter (fun a =>
    let bInner := pad1024 (mulUnary (a ++ unaryConst 1) (ys ++ unaryConst 1))
    framedMapBits bInner (fun b => pack2 a b) ys) xs

theorem BitPoly.framedCartProdBits {m : ℕ} {xs ys : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hys : BitPoly ys) :
    BitPoly (fun v => BitPolyFearnleyState.framedCartProdBits (xs v) (ys v)) := by
  have hbOuter : BitPoly (fun v => BitPolyFearnleyState.pad1024
      (BitPolyFearnleyState.mulUnary (xs v ++ unaryConst 1) (ys v ++ unaryConst 1))) :=
    BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append hxs (BitPoly.const _)) (BitPoly.append hys (BitPoly.const _)))
  have hys1 : BitPoly (fun w : Fin (m + 1) → List Bool => ys (Fin.tail w)) :=
    BitPoly.comp hys (fun i => BitPoly.proj i.succ)
  have hbInner : BitPoly (fun w : Fin (m + 1) → List Bool =>
      BitPolyFearnleyState.pad1024
        (BitPolyFearnleyState.mulUnary (w 0 ++ unaryConst 1) (ys (Fin.tail w) ++ unaryConst 1))) :=
    BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append (BitPoly.proj 0) (BitPoly.const _))
      (BitPoly.append hys1 (BitPoly.const _)))
  have hpack : BitPoly (fun u : Fin (m + 2) → List Bool => pack2 (u 1) (u 0)) :=
    BitPoly.pack2 (BitPoly.proj 1) (BitPoly.proj 0)
  have hinner : BitPoly (fun w : Fin (m + 1) → List Bool =>
      BitPolyFearnleyState.framedMapBits
        (BitPolyFearnleyState.pad1024
          (BitPolyFearnleyState.mulUnary (w 0 ++ unaryConst 1) (ys (Fin.tail w) ++ unaryConst 1)))
        (fun b => pack2 (w 0) b) (ys (Fin.tail w))) :=
    (BitPoly.framedMapBits hbInner hpack hys1).of_eq fun _ => rfl
  exact (BitPoly.framedFlatMapBits hbOuter hinner hxs).of_eq fun _ => rfl

private theorem encodeFramedList_map_pack2_length_le (a : List Bool) (L2 : List (List Bool)) :
    (encodeFramedList (L2.map fun b => pack2 a b)).length ≤
      (9 * a.length + 19) * (encodeFramedList L2).length := by
  induction L2 with
  | nil => simp [encodeFramedList]
  | cons b bs ih =>
    simp only [List.map_cons, encodeFramedList_cons, List.length_append]
    have hfb := frame_length_ge_two b
    have hbl : b.length ≤ (frame b).length := by rw [frame_eq, List.length_append]; omega
    have h1 := frame_length_le (pack2 a b)
    have h2 := pack2_length_le a b
    have hstep : (frame (pack2 a b)).length ≤ (9 * a.length + 19) * (frame b).length := by
      have : (frame (pack2 a b)).length ≤ 9 * a.length + 3 * (frame b).length + 16 := by omega
      nlinarith
    nlinarith

theorem framedCartProdBits_eq (L1 L2 : List (List Bool)) :
    framedCartProdBits (encodeFramedList L1) (encodeFramedList L2) =
      encodeFramedList (L1.flatMap fun a => L2.map fun b => pack2 a b) := by
  unfold framedCartProdBits
  have hinner : ∀ a ∈ L1,
      framedMapBits (pad1024 (mulUnary (a ++ unaryConst 1) (encodeFramedList L2 ++ unaryConst 1)))
        (fun b => pack2 a b) (encodeFramedList L2) =
      encodeFramedList (L2.map fun b => pack2 a b) := by
    intro a _
    apply framedMapBits_eq
    have hle := encodeFramedList_map_pack2_length_le a L2
    simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
    nlinarith
  apply framedFlatMapBits_eq hinner
  have houter : (encodeFramedList (L1.flatMap fun a => L2.map fun b => pack2 a b)).length ≤
      28 * (encodeFramedList L1).length * (encodeFramedList L2).length := by
    clear hinner
    induction L1 with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.flatMap_cons, encodeFramedList_append, encodeFramedList_cons, List.length_append]
      have h1 := encodeFramedList_map_pack2_length_le a L2
      have hfa := frame_length_ge_two a
      have hal : a.length ≤ (frame a).length := by rw [frame_eq, List.length_append]; omega
      have h19 : 9 * a.length + 19 ≤ 28 * (frame a).length := by omega
      calc (encodeFramedList (L2.map fun b => pack2 a b)).length +
            (encodeFramedList (as.flatMap fun a => L2.map fun b => pack2 a b)).length
          ≤ (9 * a.length + 19) * (encodeFramedList L2).length +
            28 * (encodeFramedList as).length * (encodeFramedList L2).length := Nat.add_le_add h1 ih
        _ ≤ 28 * (frame a).length * (encodeFramedList L2).length +
            28 * (encodeFramedList as).length * (encodeFramedList L2).length :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ h19) _
        _ = 28 * ((frame a).length + (encodeFramedList as).length) * (encodeFramedList L2).length := by ring
  simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
  nlinarith

/-! ## 2. Encodings for Directions, Vectors, and Cell Regimes -/

def encodeSignedCoord {d : ℕ} (sc : SignedCoord d) : List Bool :=
  pack2 (unaryConst sc.1.val) (if sc.2 then [true] else [])

def encodeDirs4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) : List Bool :=
  encodeFramedList ((List.finRange 4).map fun m => encodeSignedCoord (dirs m))

def encodeDirs5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) : List Bool :=
  pack2 (encodeDirs4 dirs) (encodeSignedCoord dir5)

def encodeVecNat {d : ℕ} (x : Fin d → ℕ) : List Bool :=
  encodeFramedList ((List.finRange d).map fun i => encZ (x i : ℤ))

def encodeVecSign {d : ℕ} (v : Fin d → Sign) : List Bool :=
  encodeFramedList ((List.finRange d).map fun i => if v i then [true] else [])

def encodeVecZ {d : ℕ} (v : Fin d → ℤ) : List Bool :=
  encodeFramedList ((List.finRange d).map fun i => encZ (v i))

def encodeRegime : CellRegime → List Bool
  | .constTau τ0 => false :: encZ τ0
  | .dynTau zAnc => true :: encZ zAnc

def allSignedCoords (d : ℕ) : List (SignedCoord d) :=
  (List.finRange d).flatMap fun i => [(i, false), (i, true)]

def allDirs4 (d : ℕ) : List (Fin 4 → SignedCoord d) :=
  (allSignedCoords d).flatMap fun s0 =>
    (allSignedCoords d).flatMap fun s1 =>
      (allSignedCoords d).flatMap fun s2 =>
        (allSignedCoords d).map fun s3 =>
          ![s0, s1, s2, s3]

def allDynKeys (d D : ℕ) : List (Fin D × (Fin 4 → SignedCoord d) × SignedCoord d) :=
  (List.finRange D).flatMap fun dep =>
    (allDirs4 d).flatMap fun dirs =>
      (allSignedCoords d).map fun dir5 => (dep, dirs, dir5)

theorem allSignedCoords_mem {d : ℕ} (sc : SignedCoord d) : sc ∈ allSignedCoords d := by
  unfold allSignedCoords; rw [List.mem_flatMap]
  refine ⟨sc.1, List.mem_finRange _, ?_⟩
  rcases sc with ⟨i, b⟩; cases b <;> simp

theorem allSignedCoords_nodup (d : ℕ) : (allSignedCoords d).Nodup := by
  unfold allSignedCoords; rw [List.nodup_flatMap]
  refine ⟨fun i _ => by simp, (List.nodup_finRange d).imp fun {a b} hne x hx hy => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with h | h <;> injection h with h1 <;> exact hne h1

theorem allDirs4_mem {d : ℕ} (dirs : Fin 4 → SignedCoord d) : dirs ∈ allDirs4 d := by
  unfold allDirs4
  rw [List.mem_flatMap]; refine ⟨dirs 0, allSignedCoords_mem _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨dirs 1, allSignedCoords_mem _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨dirs 2, allSignedCoords_mem _, ?_⟩
  rw [List.mem_map]; refine ⟨dirs 3, allSignedCoords_mem _, ?_⟩
  funext m; fin_cases m <;> rfl

theorem allDirs4_nodup (d : ℕ) : (allDirs4 d).Nodup := by
  unfold allDirs4
  have hsc := allSignedCoords_nodup d
  rw [List.nodup_flatMap]
  refine ⟨fun s0 _ => ?_, hsc.imp fun {a b} hne x hx hy => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun s1 _ => ?_, hsc.imp fun {a b} hne x hx hy => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun s2 _ => ?_, hsc.imp fun {a b} hne x hx hy => ?_⟩
      · exact hsc.map fun x y h => by have := congrFun h 3; simpa using this
      · rw [List.mem_map] at hx hy
        rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩
        exact hne (by simpa using (congrFun h 2).symm)
    · simp only [List.mem_flatMap, List.mem_map] at hx hy
      rcases hx with ⟨_, _, _, _, rfl⟩; rcases hy with ⟨_, _, _, _, h⟩
      exact hne (by simpa using (congrFun h 1).symm)
  · simp only [List.mem_flatMap, List.mem_map] at hx hy
    rcases hx with ⟨_, _, _, _, _, _, rfl⟩; rcases hy with ⟨_, _, _, _, _, _, h⟩
    exact hne (by simpa using (congrFun h 0).symm)

theorem allDynKeys_mem {d D : ℕ} (k : Fin D × (Fin 4 → SignedCoord d) × SignedCoord d) :
    k ∈ allDynKeys d D := by
  unfold allDynKeys
  rw [List.mem_flatMap]; refine ⟨k.1, List.mem_finRange _, ?_⟩
  rw [List.mem_flatMap]; refine ⟨k.2.1, allDirs4_mem _, ?_⟩
  rw [List.mem_map]; exact ⟨k.2.2, allSignedCoords_mem _, rfl⟩

theorem allDynKeys_nodup (d D : ℕ) : (allDynKeys d D).Nodup := by
  unfold allDynKeys
  have hsc := allSignedCoords_nodup d
  have hd4 := allDirs4_nodup d
  rw [List.nodup_flatMap]
  refine ⟨fun dep _ => ?_, (List.nodup_finRange D).imp fun {a b} hne x hx hy => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun dirs _ => ?_, hd4.imp fun {a b} hne x hx hy => ?_⟩
    · exact hsc.map fun x y h => by injection h with _ h2; injection h2
    · rw [List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, h⟩
      injection h with _ h2; injection h2 with h3 _; exact hne h3.symm
  · simp only [List.mem_flatMap, List.mem_map] at hx hy
    rcases hx with ⟨_, _, _, _, rfl⟩; rcases hy with ⟨_, _, _, _, h⟩
    injection h with h1 _; exact hne h1.symm

/-! ## 3. Pure-`ℤ` Scaled `ZCompressedState` & Exact Commutation with `CompressedState` -/

structure ZDefaultCell where
  dbm : DBM 4
  wInt : ℤ
  τ0 : ℤ

structure ZDynamicCell where
  dbm : DBM 5
  wInt : ℤ
  regime : CellRegime

structure ZCompressedState (N d D : ℕ) where
  defaultCells : (Fin 4 → SignedCoord d) → List ZDefaultCell
  dynamicCells : Fin D → (Fin 4 → SignedCoord d) → SignedCoord d → List ZDynamicCell

def ZDefaultCell.toDefaultCell (Q_denom : ℕ) (c : ZDefaultCell) : DefaultCell where
  dbm := c.dbm
  weight := (c.wInt : ℚ) / (Q_denom : ℚ)
  τ0 := c.τ0

def ZDynamicCell.toDynamicCell (Q_denom : ℕ) (c : ZDynamicCell) : DynamicCell where
  dbm := c.dbm
  weight := (c.wInt : ℚ) / (Q_denom : ℚ)
  regime := c.regime

def ZCompressedState.toCompressedState {N d D : ℕ} (Q_denom : ℕ)
    (zst : ZCompressedState N d D) : CompressedState N d D where
  defaultCells := fun dirs => (zst.defaultCells dirs).map (ZDefaultCell.toDefaultCell Q_denom)
  dynamicCells := fun dep dirs dir5 =>
    (zst.dynamicCells dep dirs dir5).map (ZDynamicCell.toDynamicCell Q_denom)

def ZCompressedState.DivisibleBy {N d D : ℕ} (M : ℤ) (zst : ZCompressedState N d D) : Prop :=
  (∀ dirs, ∀ c ∈ zst.defaultCells dirs, M ∣ c.wInt) ∧
  (∀ dep dirs dir5, ∀ c ∈ zst.dynamicCells dep dirs dir5, M ∣ c.wInt)

def initZState (N d D : ℕ) (wInit : ℤ) : ZCompressedState N d D where
  defaultCells := fun dirs => [{ dbm := boxDBM4 N dirs, wInt := wInit, τ0 := 1 }]
  dynamicCells := fun _ dirs dir5 => [{ dbm := boxDBM5 N dirs dir5, wInt := wInit, regime := .constTau N }]

theorem toCompressedState_initZState {N d D Q_denom : ℕ} (hQ : 0 < Q_denom) :
    (initZState N d D (Q_denom : ℤ)).toCompressedState Q_denom = initCompressedState N d D := by
  have hQ0 : (Q_denom : ℚ) ≠ 0 := by positivity
  unfold ZCompressedState.toCompressedState initZState initCompressedState
  congr 1
  · funext dirs; simp [ZDefaultCell.toDefaultCell, div_self hQ0]
  · funext dep dirs dir5; simp [ZDynamicCell.toDynamicCell, div_self hQ0]

def scaleZState14 {N d D : ℕ} (zst : ZCompressedState N d D) : ZCompressedState N d D where
  defaultCells := fun dirs => (zst.defaultCells dirs).map fun c => { c with wInt := c.wInt / 16384 }
  dynamicCells := fun dep dirs dir5 =>
    (zst.dynamicCells dep dirs dir5).map fun c => { c with wInt := c.wInt / 16384 }

private theorem rat_div_16384_of_dvd {w : ℤ} {Q_denom : ℕ} (hdvd : (16384 : ℤ) ∣ w) :
    ((w / 16384 : ℤ) : ℚ) / (Q_denom : ℚ) = cFrac * ((w : ℚ) / (Q_denom : ℚ)) := by
  obtain ⟨k, rfl⟩ := hdvd
  rw [Int.mul_ediv_cancel_left k (by decide : (16384 : ℤ) ≠ 0)]
  unfold cFrac; push_cast; ring

theorem toCompressedState_scaleZState14 {N d D Q_denom : ℕ}
    (zst : ZCompressedState N d D) (hdvd : zst.DivisibleBy 16384) :
    (scaleZState14 zst).toCompressedState Q_denom =
      scaleCompressedState cFrac (zst.toCompressedState Q_denom) := by
  unfold ZCompressedState.toCompressedState scaleZState14 scaleCompressedState
  congr 1
  · funext dirs
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro c hc
    simp only [Function.comp_apply, ZDefaultCell.toDefaultCell]
    congr 1; exact rat_div_16384_of_dvd (hdvd.1 dirs c hc)
  · funext dep dirs dir5
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro c hc
    simp only [Function.comp_apply, ZDynamicCell.toDynamicCell]
    congr 1; exact rat_div_16384_of_dvd (hdvd.2 dep dirs dir5 c hc)

def updateZThresholdsPruned {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ)
    (zst : ZCompressedState N d D) : ZCompressedState N d D where
  defaultCells := fun dirs => (zst.defaultCells dirs).filter fun c => c.dbm.isNonEmpty
  dynamicCells := fun dep dirs dir5 =>
    let cells :=
      if dep.val = j then
        let zAnc : ℤ := signValZ dir5.2 * (x dir5.1 : ℤ)
        let cut : ℤ := (1 + zAnc) / 2
        (zst.dynamicCells dep dirs dir5).flatMap fun c =>
          [ { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
            { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ]
      else zst.dynamicCells dep dirs dir5
    cells.filter fun c => c.dbm.isNonEmpty

theorem toCompressedState_updateZThresholdsPruned {N d D Q_denom : ℕ}
    (j : ℕ) (x : Fin d → ℕ) (zst : ZCompressedState N d D) :
    (updateZThresholdsPruned j x zst).toCompressedState Q_denom =
      updateCompressedThresholdsPruned j x (zst.toCompressedState Q_denom) := by
  unfold ZCompressedState.toCompressedState updateZThresholdsPruned
    updateCompressedThresholdsPruned pruneCompressedState updateCompressedThresholds
    pruneDefaultCells pruneDynamicCells
  congr 1
  · funext dirs
    simp only [List.filter_map, Function.comp_def, ZDefaultCell.toDefaultCell]
  · funext dep dirs dir5
    dsimp only; split_ifs with hdep
    · have hfm : ∀ L : List ZDynamicCell,
          (L.filter fun c => c.dbm.isNonEmpty).map (ZDynamicCell.toDynamicCell Q_denom) =
            (L.map (ZDynamicCell.toDynamicCell Q_denom)).filter fun c => c.dbm.isNonEmpty := by
        intro L; rw [List.filter_map]; rfl
      rw [hfm]; congr 1
      rw [List.map_flatMap, List.flatMap_map]
      apply List.flatMap_congr; intro c _
      rfl
    · simp only [List.filter_map, Function.comp_def, ZDynamicCell.toDynamicCell]

def inMask4Z (mask : ℕ) (m : Fin 4) : Bool := ((mask >>> m.val) % 2) == 1

def minMask4Z (mask : ℕ) : Fin 4 :=
  if inMask4Z mask 0 then 0
  else if inMask4Z mask 1 then 1
  else if inMask4Z mask 2 then 2
  else 3

def nonEmptyMasks4Z : List ℕ := List.range' 1 15

def restrictArgmaxMaskZ {k : ℕ} (emb : Fin 4 → Fin k) (c : Fin 4 → ℤ)
    (M : DBM k) (mask : ℕ) : Option (DBM k) :=
  let m0 := minMask4Z mask
  (List.finRange 4).foldl (fun acc m =>
    acc.bind fun cur =>
      if m = m0 then some cur
      else if inMask4Z mask m then
        let diff := c m - c m0
        if diff % 2 = 0 then
          some ((cur.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
        else none
      else
        some (cur.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2))) (some M)

def maskAllAgreeZ {d : ℕ} (dirs : Fin 4 → SignedCoord d) (v' : Fin d → Sign) (mask : ℕ) : Bool :=
  (List.finRange 4).all (fun m => !inMask4Z mask m || decide (v' (dirs m).1 = (dirs m).2))

def scalePayoffZ (wInt : ℤ) (pay16 : ℤ) : ℤ :=
  (16383 * wInt * pay16) / 262144

private theorem rat_scalePayoffZ_of_dvd {w : ℤ} {Q_denom : ℕ} (pay : ℤ)
    (hdvd : (262144 : ℤ) ∣ w) :
    ((scalePayoffZ w (16 + pay) : ℤ) : ℚ) / (Q_denom : ℚ) =
      (1 - cFrac) * ((w : ℚ) / (Q_denom : ℚ)) * (1 + (pay : ℚ) / 16) := by
  obtain ⟨k, rfl⟩ := hdvd
  unfold scalePayoffZ cFrac
  have hmul : 16383 * (262144 * k) * (16 + pay) = 262144 * (16383 * k * (16 + pay)) := by ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (262144 : ℤ) ≠ 0)]
  push_cast; ring

def splitZDefaultByPayoff {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDefaultCell) : List ZDefaultCell :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  nonEmptyMasks4Z.flatMap fun mask =>
    match restrictArgmaxMaskZ id offs c.dbm mask with
    | none => []
    | some M =>
      let m0 := minMask4Z mask
      let agree := maskAllAgreeZ dirs v' mask
      let target := offs m0 + c.τ0
      let payGt16 : ℤ := if agree then 17 else 15
      let cellGt : ZDefaultCell :=
        { dbm := M.addLo m0 (target / 2 + 1),
          wInt := scalePayoffZ c.wInt payGt16,
          τ0 := c.τ0 }
      let payEq16 : ℤ := if agree then 16 else 15
      let cellEq : List ZDefaultCell :=
        if target % 2 = 0 then
          [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2),
             wInt := scalePayoffZ c.wInt payEq16,
             τ0 := c.τ0 }]
        else []
      let cellLt : ZDefaultCell :=
        { dbm := M.addHi m0 ((target - 1) / 2),
          wInt := scalePayoffZ c.wInt 16,
          τ0 := c.τ0 }
      cellGt :: cellEq ++ [cellLt]

def splitZDynamicByPayoff {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDynamicCell) : List ZDynamicCell :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  nonEmptyMasks4Z.flatMap fun mask =>
    match restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
    | none => []
    | some M =>
      let m0 := minMask4Z mask
      let agree := maskAllAgreeZ dirs v' mask
      let payGt16 : ℤ := if agree then 17 else 15
      let payEq16 : ℤ := if agree then 16 else 15
      match c.regime with
      | .constTau τ0 =>
        let target := offs m0 + τ0
        let cellGt : ZDynamicCell :=
          { dbm := M.addLo m0.castSucc (target / 2 + 1),
            wInt := scalePayoffZ c.wInt payGt16,
            regime := c.regime }
        let cellEq : List ZDynamicCell :=
          if target % 2 = 0 then
            [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2),
               wInt := scalePayoffZ c.wInt payEq16,
               regime := c.regime }]
          else []
        let cellLt : ZDynamicCell :=
          { dbm := M.addHi m0.castSucc ((target - 1) / 2),
            wInt := scalePayoffZ c.wInt 16,
            regime := c.regime }
        cellGt :: cellEq ++ [cellLt]
      | .dynTau zAnc =>
        let diff := offs m0 - zAnc
        let cellGt : ZDynamicCell :=
          { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2),
            wInt := scalePayoffZ c.wInt payGt16,
            regime := c.regime }
        let cellEq : List ZDynamicCell :=
          if diff % 2 = 0 then
            [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)),
               wInt := scalePayoffZ c.wInt payEq16,
               regime := c.regime }]
          else []
        let cellLt : ZDynamicCell :=
          { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2),
            wInt := scalePayoffZ c.wInt 16,
            regime := c.regime }
        cellGt :: cellEq ++ [cellLt]

def addZDefaultCellLists (L1 L2 : List ZDefaultCell) : List ZDefaultCell :=
  L1.flatMap fun c1 =>
    L2.map fun c2 =>
      { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, τ0 := c1.τ0 }

def addZDynamicCellLists (L1 L2 : List ZDynamicCell) : List ZDynamicCell :=
  L1.flatMap fun c1 =>
    L2.map fun c2 =>
      { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, regime := c1.regime }

def roundZUpdatePruned {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (zst zstRet : ZCompressedState N d D) : ZCompressedState N d D where
  defaultCells := fun dirs =>
    (addZDefaultCellLists
      ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
      (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty
  dynamicCells := fun dep dirs dir5 =>
    (addZDynamicCellLists
      ((zst.dynamicCells dep dirs dir5).flatMap (splitZDynamicByPayoff dirs x v'))
      (zstRet.dynamicCells dep dirs dir5)).filter fun c => c.dbm.isNonEmpty

private theorem splitZDefaultByPayoff_toDefaultCell {d Q_denom : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign)
    (c : ZDefaultCell) (hdvd : (262144 : ℤ) ∣ c.wInt) :
    (splitZDefaultByPayoff dirs x v' c).map (ZDefaultCell.toDefaultCell Q_denom) =
      splitDefaultByPayoff dirs x v' (c.toDefaultCell Q_denom) := by
  unfold splitZDefaultByPayoff splitDefaultByPayoff
  rw [List.map_flatMap]
  congr 1; funext mask
  change (match restrictArgmaxMaskZ id (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
    | none => [] | some M => _).map (ZDefaultCell.toDefaultCell Q_denom) =
    match restrictArgmaxMaskZ id (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
    | none => [] | some M => _
  cases restrictArgmaxMaskZ id (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
  | none => rfl
  | some M =>
    dsimp only
    have hgt : ((scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15) : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) *
          (1 + (if maskAllAgreeZ dirs v' mask then (1 : ℚ) else -1) / 16) := by
      cases maskAllAgreeZ dirs v' mask
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) (-1) hdvd
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 1 hdvd
    have heq : ((scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15) : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) *
          (1 + (if maskAllAgreeZ dirs v' mask then (0 : ℚ) else -1) / 16) := by
      cases maskAllAgreeZ dirs v' mask
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) (-1) hdvd
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 0 hdvd
    have hlt : ((scalePayoffZ c.wInt 16 : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) * (1 + (0 : ℚ) / 16) := by
      simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 0 hdvd
    simp only [List.map_cons, List.map_append, List.map_nil, apply_ite (List.map (ZDefaultCell.toDefaultCell Q_denom)),
      ZDefaultCell.toDefaultCell, hgt, heq, hlt]
    rfl

private theorem splitZDynamicByPayoff_toDynamicCell {d Q_denom : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign)
    (c : ZDynamicCell) (hdvd : (262144 : ℤ) ∣ c.wInt) :
    (splitZDynamicByPayoff dirs x v' c).map (ZDynamicCell.toDynamicCell Q_denom) =
      splitDynamicByPayoff dirs x v' (c.toDynamicCell Q_denom) := by
  unfold splitZDynamicByPayoff splitDynamicByPayoff
  rw [List.map_flatMap]
  congr 1; funext mask
  change (match restrictArgmaxMaskZ Fin.castSucc (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
    | none => [] | some M => _).map (ZDynamicCell.toDynamicCell Q_denom) =
    match restrictArgmaxMaskZ Fin.castSucc (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
    | none => [] | some M => _
  cases restrictArgmaxMaskZ Fin.castSucc (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c.dbm mask with
  | none => rfl
  | some M =>
    dsimp only
    have hgt : ((scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15) : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) *
          (1 + (if maskAllAgreeZ dirs v' mask then (1 : ℚ) else -1) / 16) := by
      cases maskAllAgreeZ dirs v' mask
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) (-1) hdvd
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 1 hdvd
    have heq : ((scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15) : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) *
          (1 + (if maskAllAgreeZ dirs v' mask then (0 : ℚ) else -1) / 16) := by
      cases maskAllAgreeZ dirs v' mask
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) (-1) hdvd
      · simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 0 hdvd
    have hlt : ((scalePayoffZ c.wInt 16 : ℤ) : ℚ) / (Q_denom : ℚ) =
        (1 - cFrac) * ((c.wInt : ℚ) / (Q_denom : ℚ)) * (1 + (0 : ℚ) / 16) := by
      simpa using rat_scalePayoffZ_of_dvd (Q_denom := Q_denom) 0 hdvd
    rcases c with ⟨dbm, wInt, reg⟩
    cases reg with
    | constTau τ0 =>
      dsimp only [ZDynamicCell.toDynamicCell] at hgt heq hlt ⊢
      simp only [List.map_cons, List.map_append, List.map_nil, apply_ite (List.map (ZDynamicCell.toDynamicCell Q_denom)),
        ZDynamicCell.toDynamicCell, hgt, heq, hlt]
      rfl
    | dynTau zAnc =>
      dsimp only [ZDynamicCell.toDynamicCell] at hgt heq hlt ⊢
      simp only [List.map_cons, List.map_append, List.map_nil, apply_ite (List.map (ZDynamicCell.toDynamicCell Q_denom)),
        ZDynamicCell.toDynamicCell, hgt, heq, hlt]
      rfl

theorem toCompressedState_roundZUpdatePruned {N d D Q_denom : ℕ}
    (x : Fin d → ℕ) (v' : Fin d → Sign)
    (zst zstRet : ZCompressedState N d D) (hdvd : zst.DivisibleBy 262144) :
    (roundZUpdatePruned x v' zst zstRet).toCompressedState Q_denom =
      roundCompressedUpdatePruned x v' (zst.toCompressedState Q_denom) (zstRet.toCompressedState Q_denom) := by
  unfold ZCompressedState.toCompressedState roundZUpdatePruned roundCompressedUpdatePruned
    pruneCompressedState roundCompressedUpdate pruneDefaultCells pruneDynamicCells
    addZDefaultCellLists addDefaultCellLists addZDynamicCellLists addDynamicCellLists
  congr 1
  · funext dirs
    dsimp only
    have hfm : ∀ L : List ZDefaultCell,
        (L.filter fun c => c.dbm.isNonEmpty).map (ZDefaultCell.toDefaultCell Q_denom) =
          (L.map (ZDefaultCell.toDefaultCell Q_denom)).filter fun c => c.dbm.isNonEmpty := by
      intro L; rw [List.filter_map]; rfl
    rw [hfm]; congr 1
    rw [List.map_flatMap, List.flatMap_map]
    have hsp : ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v')).map
        (ZDefaultCell.toDefaultCell Q_denom) =
        (zst.defaultCells dirs).flatMap fun c => splitDefaultByPayoff dirs x v' (c.toDefaultCell Q_denom) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr; intro c hc
      exact splitZDefaultByPayoff_toDefaultCell dirs x v' c (hdvd.1 dirs c hc)
    rw [← hsp, List.flatMap_map]
    apply List.flatMap_congr; intro c1 _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro c2 _
    simp only [Function.comp_apply, ZDefaultCell.toDefaultCell, Int.cast_add, add_div]
  · funext dep dirs dir5
    dsimp only
    have hfm : ∀ L : List ZDynamicCell,
        (L.filter fun c => c.dbm.isNonEmpty).map (ZDynamicCell.toDynamicCell Q_denom) =
          (L.map (ZDynamicCell.toDynamicCell Q_denom)).filter fun c => c.dbm.isNonEmpty := by
      intro L; rw [List.filter_map]; rfl
    rw [hfm]; congr 1
    rw [List.map_flatMap, List.flatMap_map]
    have hsp : ((zst.dynamicCells dep dirs dir5).flatMap (splitZDynamicByPayoff dirs x v')).map
        (ZDynamicCell.toDynamicCell Q_denom) =
        (zst.dynamicCells dep dirs dir5).flatMap fun c => splitDynamicByPayoff dirs x v' (c.toDynamicCell Q_denom) := by
      rw [List.map_flatMap]
      apply List.flatMap_congr; intro c hc
      exact splitZDynamicByPayoff_toDynamicCell dirs x v' c (hdvd.2 dep dirs dir5 c hc)
    rw [← hsp, List.flatMap_map]
    apply List.flatMap_congr; intro c1 _
    rw [List.map_map, List.map_map]
    apply List.map_congr_left; intro c2 _
    simp only [Function.comp_apply, ZDynamicCell.toDynamicCell, Int.cast_add, add_div]

/-! ## 4. Bitstring Encoding of `ZCompressedState` & `BitPoly` State Transitions -/

def encodeZDefaultCell (c : ZDefaultCell) : List Bool :=
  pack3 (encodeDBM c.dbm) (encZ c.wInt) (encZ c.τ0)

def encodeZDynamicCell (c : ZDynamicCell) : List Bool :=
  pack3 (encodeDBM c.dbm) (encZ c.wInt) (encodeRegime c.regime)

def encodeZState {N d D : ℕ} (zst : ZCompressedState N d D) : List Bool :=
  let defBuckets := encodeFramedList ((allDirs4 d).map fun dirs =>
    pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
  let dynBuckets := encodeFramedList ((allDynKeys d D).map fun k =>
    pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
      (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
  pack2 defBuckets dynBuckets

/-! ### 4a. `initZStateBits` -/

def dirLoBits (encN sig : List Bool) : List Bool :=
  bitIf sig (encZ 1) (intNegBits (intFloorDivPosBits encN (natToBin 2)))

def dirHiBits (encN sig : List Bool) : List Bool :=
  bitIf sig (intFloorDivPosBits encN (natToBin 2)) (encZ (-1))

theorem BitPoly.dirLoBits {m : ℕ} {encN sig : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hs : BitPoly sig) :
    BitPoly (fun v => BitPolyFearnleyState.dirLoBits (encN v) (sig v)) :=
  BitPoly.bitIf hs (BitPoly.const _)
    (BitPoly.intNegBits (BitPoly.intFloorDivPosBits hN (BitPoly.const _)))

theorem BitPoly.dirHiBits {m : ℕ} {encN sig : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hs : BitPoly sig) :
    BitPoly (fun v => BitPolyFearnleyState.dirHiBits (encN v) (sig v)) :=
  BitPoly.bitIf hs (BitPoly.intFloorDivPosBits hN (BitPoly.const _)) (BitPoly.const _)

theorem dirLoBits_eq (N : ℕ) (σ : Sign) :
    dirLoBits (encZ (N : ℤ)) (if σ then [true] else []) = encZ (dirLo N σ) := by
  unfold dirLoBits dirLo
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte, bitIf]
    rw [intFloorDivPosBits_eq (N : ℤ) 2 (by norm_num), intNegBits_eq]
    rfl
  · simp [bitIf]

theorem dirHiBits_eq (N : ℕ) (σ : Sign) :
    dirHiBits (encZ (N : ℤ)) (if σ then [true] else []) = encZ (dirHi N σ) := by
  unfold dirHiBits dirHi
  cases σ
  · simp [bitIf]
  · simp only [↓reduceIte, bitIf]
    rw [intFloorDivPosBits_eq (N : ℤ) 2 (by norm_num)]
    rfl

def boxDBM4Bits (encN encDirs4 : List Bool) : List Bool :=
  let los := encodeFramedList ((List.finRange 4).map fun m =>
    dirLoBits encN (sndBits (framedNth encDirs4 (unaryConst m.val))))
  let his := encodeFramedList ((List.finRange 4).map fun m =>
    dirHiBits encN (sndBits (framedNth encDirs4 (unaryConst m.val))))
  let diffs := encodeFramedList ((List.finRange 4).map fun i =>
    encodeFramedList ((List.finRange 4).map fun j =>
      intSubBits (dirHiBits encN (sndBits (framedNth encDirs4 (unaryConst i.val))))
        (dirLoBits encN (sndBits (framedNth encDirs4 (unaryConst j.val))))))
  pack3 los his diffs

theorem BitPoly.boxDBM4Bits {m : ℕ} {encN encD : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD : BitPoly encD) :
    BitPoly (fun v => BitPolyFearnleyState.boxDBM4Bits (encN v) (encD v)) := by
  have hlo : ∀ i : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyState.dirLoBits (encN v) (sndBits (framedNth (encD v) (unaryConst i.val)))) :=
    fun i => BitPoly.dirLoBits hN (BitPoly.sndBits (BitPoly.framedNth hD (BitPoly.const _)))
  have hhi : ∀ i : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyState.dirHiBits (encN v) (sndBits (framedNth (encD v) (unaryConst i.val)))) :=
    fun i => BitPoly.dirHiBits hN (BitPoly.sndBits (BitPoly.framedNth hD (BitPoly.const _)))
  exact (BitPoly.pack3
    (BitPoly.encodeFramedList_fin (fun i v => _) hlo)
    (BitPoly.encodeFramedList_fin (fun i v => _) hhi)
    (BitPoly.encodeFramedList_fin (fun i v => _) fun i =>
      BitPoly.encodeFramedList_fin (fun j v => _) fun j =>
        BitPoly.intSubBits (hhi i) (hlo j))).of_eq fun _ => rfl

theorem boxDBM4Bits_eq {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) :
    boxDBM4Bits (encZ (N : ℤ)) (encodeDirs4 dirs) = encodeDBM (boxDBM4 N dirs) := by
  unfold boxDBM4Bits encodeDBM encodeDirs4 boxDBM4
  have hnth : ∀ m : Fin 4,
      sndBits (framedNth (encodeFramedList ((List.finRange 4).map fun r => encodeSignedCoord (dirs r)))
        (unaryConst m.val)) = if (dirs m).2 then [true] else [] := by
    intro m
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length, encodeSignedCoord]
  simp only [hnth, dirLoBits_eq, dirHiBits_eq, intSubBits_eq]

def boxDBM5Bits (encN encDirs5 : List Bool) : List Bool :=
  let encD4 := fstBits encDirs5
  let encD5 := sndBits encDirs5
  let sigOf : Fin 5 → List Bool := fun r =>
    if h : r.val < 4 then sndBits (framedNth encD4 (unaryConst r.val))
    else sndBits encD5
  let los := encodeFramedList ((List.finRange 5).map fun r => dirLoBits encN (sigOf r))
  let his := encodeFramedList ((List.finRange 5).map fun r => dirHiBits encN (sigOf r))
  let diffs := encodeFramedList ((List.finRange 5).map fun i =>
    encodeFramedList ((List.finRange 5).map fun j =>
      intSubBits (dirHiBits encN (sigOf i)) (dirLoBits encN (sigOf j))))
  pack3 los his diffs

theorem BitPoly.boxDBM5Bits {m : ℕ} {encN encD5 : (Fin m → List Bool) → List Bool}
    (hN : BitPoly encN) (hD5 : BitPoly encD5) :
    BitPoly (fun v => BitPolyFearnleyState.boxDBM5Bits (encN v) (encD5 v)) := by
  have hsig : ∀ r : Fin 5, BitPoly (fun v =>
      if h : r.val < 4 then sndBits (framedNth (fstBits (encD5 v)) (unaryConst r.val))
      else sndBits (sndBits (encD5 v))) := by
    intro r; by_cases h : r.val < 4
    · simp only [h, ↓reduceDIte]
      exact BitPoly.sndBits (BitPoly.framedNth (BitPoly.fstBits hD5) (BitPoly.const _))
    · simp only [h, ↓reduceDIte]
      exact BitPoly.sndBits (BitPoly.sndBits hD5)
  exact (BitPoly.pack3
    (BitPoly.encodeFramedList_fin (fun r v => _) fun r => BitPoly.dirLoBits hN (hsig r))
    (BitPoly.encodeFramedList_fin (fun r v => _) fun r => BitPoly.dirHiBits hN (hsig r))
    (BitPoly.encodeFramedList_fin (fun i v => _) fun i =>
      BitPoly.encodeFramedList_fin (fun j v => _) fun j =>
        BitPoly.intSubBits (BitPoly.dirHiBits hN (hsig i)) (BitPoly.dirLoBits hN (hsig j)))).of_eq fun _ => rfl

theorem boxDBM5Bits_eq {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) :
    boxDBM5Bits (encZ (N : ℤ)) (encodeDirs5 dirs dir5) = encodeDBM (boxDBM5 N dirs dir5) := by
  unfold boxDBM5Bits encodeDBM encodeDirs5 boxDBM5
  rw [fstBits_pack2, sndBits_pack2]
  have hsig : ∀ r : Fin 5,
      (if h : r.val < 4 then sndBits (framedNth (encodeDirs4 dirs) (unaryConst r.val))
       else sndBits (encodeSignedCoord dir5)) =
      if (if h : r.val < 4 then (dirs ⟨r.val, h⟩).2 else dir5.2) then [true] else [] := by
    intro r
    by_cases h : r.val < 4
    · simp only [h, ↓reduceDIte, encodeDirs4]
      rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length]; exact h)]
      simp [unaryConst_length, encodeSignedCoord]
    · simp only [h, ↓reduceDIte, encodeSignedCoord, sndBits_pack2]
  simp only [hsig, dirLoBits_eq, dirHiBits_eq, intSubBits_eq]
  rfl

/-- `BitPoly` builder for `encodeFramedList ((List.finRange D).map fun i => unaryConst i.val)`. -/
def unaryRangeBits (D_u : List Bool) : List Bool :=
  let bound := pad1024 (mulUnary (D_u ++ unaryConst 1) (D_u ++ unaryConst 1))
  sndBits (clampedLoop bound
    (fun _ st =>
      let i_u := fstBits st
      let acc := sndBits st
      pack2 (true :: i_u) (acc ++ frame i_u))
    (pack2 [] []) D_u)

theorem BitPoly.unaryRangeBits {m : ℕ} {D_u : (Fin m → List Bool) → List Bool} (hD : BitPoly D_u) :
    BitPoly (fun v => BitPolyFearnleyState.unaryRangeBits (D_u v)) := by
  have hbound : BitPoly (fun v => BitPolyFearnleyState.pad1024
      (BitPolyFearnleyState.mulUnary (D_u v ++ unaryConst 1) (D_u v ++ unaryConst 1))) :=
    BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append hD (BitPoly.const (unaryConst 1)))
      (BitPoly.append hD (BitPoly.const (unaryConst 1))))
  have hi : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (w 1)) := BitPoly.fstBits (BitPoly.proj 1)
  have hacc : BitPoly (fun w : Fin (m + 2) → List Bool => sndBits (w 1)) := BitPoly.sndBits (BitPoly.proj 1)
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      pack2 (true :: fstBits (w 1)) (sndBits (w 1) ++ frame (fstBits (w 1)))) :=
    BitPoly.pack2 (BitPoly.append (BitPoly.const [true]) hi) (BitPoly.append hacc (BitPoly.frame hi))
  exact (BitPoly.sndBits (BitPoly.clampedLoop hbound hD (BitPoly.const _) hstep)).of_eq fun _ => rfl

theorem unaryRangeBits_eq (D : ℕ) :
    unaryRangeBits (unaryConst D) =
      encodeFramedList ((List.finRange D).map fun i => unaryConst i.val) := by
  unfold unaryRangeBits
  set D_u := unaryConst D
  set bound := pad1024 (mulUnary (D_u ++ unaryConst 1) (D_u ++ unaryConst 1))
  have hblen : bound.length = 1024 * ((D + 1) * (D + 1) + 1) := by
    simp only [bound, pad1024_length, mulUnary_length, List.length_append, unaryConst_length, D_u]
  set fstep : List Bool → List Bool → List Bool := fun _ st =>
    pack2 (true :: fstBits st) (sndBits st ++ frame (fstBits st))
  have hpref_len : ∀ k : ℕ,
      (encodeFramedList ((List.range k).map unaryConst)).length ≤ k * (3 * k + 4) := by
    intro k
    induction k with
    | zero => simp [encodeFramedList]
    | succ k' ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, encodeFramedList_append_singleton,
          List.length_append]
      have h1 := frame_length_le (unaryConst k')
      rw [unaryConst_length] at h1
      nlinarith
  have hcl : ∀ (c : List Bool), c.length ≤ D →
      clampedLoop bound fstep (pack2 [] []) c =
        pack2 (unaryConst c.length) (encodeFramedList ((List.range c.length).map unaryConst)) := by
    intro c
    induction c with
    | nil =>
      intro _
      simp only [clampedLoop, fixedLoop, List.length_nil, List.range_zero, List.map_nil, encodeFramedList_nil]
      apply List.take_of_length_le
      have h1 := pack2_length_le [] []
      simp only [List.length_nil] at h1
      rw [hblen]; nlinarith
    | cons _ cs ih =>
      intro hle
      simp only [clampedLoop, fixedLoop] at ih ⊢
      rw [ih (by simp at hle; omega)]
      dsimp only [fstep]
      rw [fstBits_pack2, sndBits_pack2, List.length_cons]
      have huc : true :: unaryConst cs.length = unaryConst (cs.length + 1) := by
        simp [unaryConst, List.replicate_succ]
      rw [huc, ← encodeFramedList_append_singleton, ← List.map_singleton, ← List.map_append, ← List.range_succ]
      apply List.take_of_length_le
      have h1 := pack2_length_le (unaryConst (cs.length + 1))
        (encodeFramedList ((List.range (cs.length + 1)).map unaryConst))
      have h2 := hpref_len (cs.length + 1)
      rw [unaryConst_length] at h1
      simp only [List.length_cons] at hle
      rw [hblen]; nlinarith
  change sndBits (clampedLoop bound fstep (pack2 [] []) D_u) = _
  rw [hcl D_u (by simp [D_u, unaryConst_length]), sndBits_pack2]
  simp only [D_u, unaryConst_length]
  congr 1
  rw [List.finRange_eq_pmap_range, List.map_pmap]
  simp [List.pmap_eq_map]

/-- `BitPoly` builder for `encodeFramedList ((allSignedCoords d).map encodeSignedCoord)`. -/
def allSignedCoordsBits (d_u : List Bool) : List Bool :=
  let bound := pad1024 (mulUnary (d_u ++ unaryConst 1) (d_u ++ unaryConst 1))
  sndBits (clampedLoop bound
    (fun _ st =>
      let i_u := fstBits st
      let acc := sndBits st
      pack2 (true :: i_u) (acc ++ frame (pack2 i_u []) ++ frame (pack2 i_u [true])))
    (pack2 [] []) d_u)

theorem BitPoly.allSignedCoordsBits {m : ℕ} {d_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) :
    BitPoly (fun v => BitPolyFearnleyState.allSignedCoordsBits (d_u v)) := by
  have hbound : BitPoly (fun v => BitPolyFearnleyState.pad1024
      (BitPolyFearnleyState.mulUnary (d_u v ++ unaryConst 1) (d_u v ++ unaryConst 1))) :=
    BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append hd (BitPoly.const (unaryConst 1)))
      (BitPoly.append hd (BitPoly.const (unaryConst 1))))
  have hi : BitPoly (fun w : Fin (m + 2) → List Bool => fstBits (w 1)) := BitPoly.fstBits (BitPoly.proj 1)
  have hacc : BitPoly (fun w : Fin (m + 2) → List Bool => sndBits (w 1)) := BitPoly.sndBits (BitPoly.proj 1)
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      pack2 (true :: fstBits (w 1))
        (sndBits (w 1) ++ frame (pack2 (fstBits (w 1)) []) ++ frame (pack2 (fstBits (w 1)) [true]))) :=
    BitPoly.pack2
      (BitPoly.append (BitPoly.const [true]) hi)
      (BitPoly.append
        (BitPoly.append hacc (BitPoly.frame (BitPoly.pack2 hi (BitPoly.nil (m := m + 2)))))
        (BitPoly.frame (BitPoly.pack2 hi (BitPoly.const [true]))))
  exact (BitPoly.sndBits (BitPoly.clampedLoop hbound hd (BitPoly.const _) hstep)).of_eq fun _ => rfl

theorem allSignedCoordsBits_eq (d : ℕ) :
    allSignedCoordsBits (unaryConst d) =
      encodeFramedList ((allSignedCoords d).map encodeSignedCoord) := by
  unfold allSignedCoordsBits
  set d_u := unaryConst d
  set bound := pad1024 (mulUnary (d_u ++ unaryConst 1) (d_u ++ unaryConst 1))
  have hblen : bound.length = 1024 * ((d + 1) * (d + 1) + 1) := by
    simp only [bound, pad1024_length, mulUnary_length, List.length_append, unaryConst_length, d_u]
  set fstep : List Bool → List Bool → List Bool := fun _ st =>
    pack2 (true :: fstBits st)
      (sndBits st ++ frame (pack2 (fstBits st) []) ++ frame (pack2 (fstBits st) [true]))
  have hpref_len : ∀ k : ℕ,
      (encodeFramedList ((List.range k).flatMap fun i =>
        [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]])).length ≤ k * (18 * k + 40) := by
    intro k
    induction k with
    | zero => simp [encodeFramedList]
    | succ k' ih =>
      rw [List.range_succ, List.flatMap_append, encodeFramedList_append, List.length_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil]
      have hF := frame_length_le (pack2 (unaryConst k') [])
      have hT := frame_length_le (pack2 (unaryConst k') [true])
      have hpF := pack2_length_le (unaryConst k') []
      have hpT := pack2_length_le (unaryConst k') [true]
      simp only [unaryConst_length, List.length_nil, List.length_cons] at hpF hpT
      nlinarith
  have hcl : ∀ (c : List Bool), c.length ≤ d →
      clampedLoop bound fstep (pack2 [] []) c =
        pack2 (unaryConst c.length)
          (encodeFramedList ((List.range c.length).flatMap fun i =>
            [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]])) := by
    intro c
    induction c with
    | nil =>
      intro _
      simp only [clampedLoop, fixedLoop, List.length_nil, List.range_zero, List.flatMap_nil, encodeFramedList_nil]
      apply List.take_of_length_le
      have h1 := pack2_length_le [] []
      simp only [List.length_nil] at h1
      rw [hblen]; nlinarith
    | cons _ cs ih =>
      intro hle
      simp only [clampedLoop, fixedLoop] at ih ⊢
      rw [ih (by simp at hle; omega)]
      dsimp only [fstep]
      rw [fstBits_pack2, sndBits_pack2, List.length_cons]
      have huc : true :: unaryConst cs.length = unaryConst (cs.length + 1) := by
        simp [unaryConst, List.replicate_succ]
      rw [huc, List.append_assoc,
          show frame (pack2 (unaryConst cs.length) []) ++ frame (pack2 (unaryConst cs.length) [true]) =
            encodeFramedList [pack2 (unaryConst cs.length) [], pack2 (unaryConst cs.length) [true]] by
              simp [encodeFramedList],
          ← encodeFramedList_append]
      have hfm : ((List.range cs.length).flatMap fun i => [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]]) ++
          [pack2 (unaryConst cs.length) [], pack2 (unaryConst cs.length) [true]] =
          (List.range (cs.length + 1)).flatMap fun i => [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]] := by
        rw [List.range_succ, List.flatMap_append]; simp
      rw [hfm]
      apply List.take_of_length_le
      have h1 := pack2_length_le (unaryConst (cs.length + 1)) (encodeFramedList ((List.range (cs.length + 1)).flatMap fun i => [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]]))
      have h2 := hpref_len (cs.length + 1)
      rw [unaryConst_length] at h1
      simp only [List.length_cons] at hle
      rw [hblen]; nlinarith
  change sndBits (clampedLoop bound fstep (pack2 [] []) d_u) = _
  rw [hcl d_u (by simp [d_u, unaryConst_length]), sndBits_pack2]
  simp only [d_u, unaryConst_length]
  congr 1
  unfold allSignedCoords
  rw [List.map_flatMap, List.finRange_eq_pmap_range]
  have haux : ∀ (l : List ℕ) (hl : ∀ a ∈ l, a < d),
      (l.pmap (fun a ha => (⟨a, ha⟩ : Fin d)) hl).flatMap
        (fun i => [encodeSignedCoord (i, false), encodeSignedCoord (i, true)]) =
      l.flatMap (fun i => [pack2 (unaryConst i) [], pack2 (unaryConst i) [true]]) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a t ih =>
      intro hl
      simp only [List.pmap_cons, List.flatMap_cons]
      rw [ih (fun b hb => hl b (List.mem_cons_of_mem a hb))]
      simp [encodeSignedCoord]
  have hfinal := haux (List.range d) (fun a ha => List.mem_range.mp ha)
  simpa [List.map_cons, List.map_nil] using hfinal.symm


/-! ### Generic Length Bounds for `framedMapBits`, `framedFlatMapBits`, and `encZ` -/

theorem encodeFramedList_map_length_le_linear {L : List (List Bool)} {f : List Bool → List Bool}
    {K C : ℕ} (hf : ∀ x ∈ L, (f x).length ≤ K * x.length + C) :
    (encodeFramedList (L.map f)).length ≤ (3 * K + 2 * C + 2) * (encodeFramedList L).length := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons a as ih =>
    simp only [List.map_cons, encodeFramedList_cons, List.length_append]
    have hfa := frame_length_le (f a)
    have hfa_ge := frame_length_ge_two a
    have ha_le : a.length ≤ (frame a).length := by rw [frame_eq, List.length_append]; omega
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hstep : (frame (f a)).length ≤ (3 * K + 2 * C + 2) * (frame a).length := by nlinarith
    have hdist : (3 * K + 2 * C + 2) * ((frame a).length + (encodeFramedList as).length) =
        (3 * K + 2 * C + 2) * (frame a).length + (3 * K + 2 * C + 2) * (encodeFramedList as).length := by ring
    omega

theorem encodeFramedList_flatMap_length_le_linear {L : List (List Bool)}
    {fl : List Bool → List (List Bool)} {K C : ℕ}
    (hf : ∀ x ∈ L, (encodeFramedList (fl x)).length ≤ K * x.length + C) :
    (encodeFramedList (L.flatMap fl)).length ≤ (K + C) * (encodeFramedList L).length := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons a as ih =>
    simp only [List.flatMap_cons, encodeFramedList_append, encodeFramedList_cons, List.length_append]
    have hfa_ge := frame_length_ge_two a
    have ha_le : a.length ≤ (frame a).length := by rw [frame_eq, List.length_append]; omega
    have h1 := hf a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem a hx))
    have hstep : (encodeFramedList (fl a)).length ≤ (K + C) * (frame a).length := by nlinarith
    have hdist : (K + C) * ((frame a).length + (encodeFramedList as).length) =
        (K + C) * (frame a).length + (K + C) * (encodeFramedList as).length := by ring
    omega

theorem nat_lt_two_pow_natToBin_length (n : ℕ) : n < 2 ^ (natToBin n).length := by
  have h := binVal_lt_two_pow (natToBin n)
  rwa [binVal_natToBin] at h

theorem natToBin_length_le_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) :
    (natToBin n).length ≤ k := by
  by_cases hn : n = 0
  · subst hn; simp [natToBin]
  · have hlog : Nat.log 2 n < k := (Nat.log_lt_iff_lt_pow (by norm_num) hn).mpr h
    have hle := natToBin_length_le n
    omega

theorem encZ_length_le_of_natAbs_lt_two_pow {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) :
    (encZ z).length ≤ k + 1 := by
  unfold encZ BitPolyFearnleyPrim.encodeInt
  simp only [List.length_cons]
  have := natToBin_length_le_of_lt_two_pow h
  omega

theorem encZ_length_le_add_of_natAbs_le {a b : ℤ} (h : a.natAbs ≤ b.natAbs) :
    (encZ a).length ≤ (encZ b).length := by
  have hb := nat_lt_two_pow_natToBin_length b.natAbs
  have ha : a.natAbs < 2 ^ (natToBin b.natAbs).length := lt_of_le_of_lt h hb
  unfold encZ BitPolyFearnleyPrim.encodeInt
  simp only [List.length_cons]
  have := natToBin_length_le_of_lt_two_pow ha
  omega

theorem encZ_length_add_le (a b : ℤ) :
    (encZ (a + b)).length ≤ (encZ a).length + (encZ b).length + 1 := by
  have ha := nat_lt_two_pow_natToBin_length a.natAbs
  have hb := nat_lt_two_pow_natToBin_length b.natAbs
  have hsum : (a + b).natAbs < 2 ^ ((natToBin a.natAbs).length + (natToBin b.natAbs).length + 1) := by
    have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
    have h2 : 2 ^ (natToBin a.natAbs).length ≤ 2 ^ ((natToBin a.natAbs).length + (natToBin b.natAbs).length) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
    have h3 : 2 ^ (natToBin b.natAbs).length ≤ 2 ^ ((natToBin a.natAbs).length + (natToBin b.natAbs).length) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _)
    rw [pow_succ]; omega
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hsum
  unfold encZ BitPolyFearnleyPrim.encodeInt at hlen ⊢
  simp only [List.length_cons] at hlen ⊢
  omega

theorem encZ_length_neg_eq (a : ℤ) : (encZ (-a)).length = (encZ a).length := by
  unfold encZ BitPolyFearnleyPrim.encodeInt
  simp [Int.natAbs_neg]

theorem encZ_length_sub_le (a b : ℤ) :
    (encZ (a - b)).length ≤ (encZ a).length + (encZ b).length + 1 := by
  rw [sub_eq_add_neg]
  have h := encZ_length_add_le a (-b)
  rwa [encZ_length_neg_eq] at h

theorem encZ_length_mul_le (a b : ℤ) :
    (encZ (a * b)).length ≤ (encZ a).length + (encZ b).length := by
  have ha := nat_lt_two_pow_natToBin_length a.natAbs
  have hb := nat_lt_two_pow_natToBin_length b.natAbs
  have hmul : (a * b).natAbs < 2 ^ ((natToBin a.natAbs).length + (natToBin b.natAbs).length) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hmul
  unfold encZ BitPolyFearnleyPrim.encodeInt at hlen ⊢
  simp only [List.length_cons] at hlen ⊢
  omega

theorem encZ_length_div_pos_le (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (encZ (a / (d : ℤ))).length ≤ (encZ a).length + 1 := by
  have ha := nat_lt_two_pow_natToBin_length a.natAbs
  have hdiv : (a / (d : ℤ)).natAbs < 2 ^ ((natToBin a.natAbs).length + 1) := by
    have hd1 : (1 : ℤ) ≤ d := by omega
    have hle : (a / (d : ℤ)).natAbs ≤ a.natAbs + 1 := by
      cases a with
      | ofNat n =>
        change (n / d) ≤ n + 1
        exact Nat.le_trans (Nat.div_le_self n d) (Nat.le_succ n)
      | negSucc n =>
        have h1 : (Int.negSucc n / (d : ℤ)) = Int.negSucc (n / d) := by cases d with | zero => omega | succ d' => rfl
        rw [h1]
        change n / d + 1 ≤ (n + 1) + 1
        have := Nat.div_le_self n d
        omega
    rw [pow_succ]; have hpow : 1 ≤ 2 ^ (natToBin a.natAbs).length := Nat.one_le_two_pow
    omega
  have hlen := encZ_length_le_of_natAbs_lt_two_pow hdiv
  unfold encZ BitPolyFearnleyPrim.encodeInt at hlen ⊢
  simp only [List.length_cons] at hlen ⊢
  omega

/-! ### 4a (continued). `allDirs4Bits`, `allDynKeysBits`, and `initZStateBits` -/

/-- `BitPoly` builder for `encodeFramedList ((allDirs4 d).map encodeDirs4)`. -/
def allDirs4Bits (d_u : List Bool) : List Bool :=
  let sc := allSignedCoordsBits d_u
  let p2 := framedCartProdBits sc sc
  let p3 := framedCartProdBits sc p2
  let p4 := framedCartProdBits sc p3
  framedMapBits (pad1024 p4) (fun x =>
    let s0 := fstBits x
    let r1 := sndBits x
    let s1 := fstBits r1
    let r2 := sndBits r1
    let s2 := fstBits r2
    let s3 := sndBits r2
    encodeFramedList [s0, s1, s2, s3]) p4

theorem BitPoly.allDirs4Bits {m : ℕ} {d_u : (Fin m → List Bool) → List Bool} (hd : BitPoly d_u) :
    BitPoly (fun v => BitPolyFearnleyState.allDirs4Bits (d_u v)) := by
  have hsc : BitPoly (fun v => BitPolyFearnleyState.allSignedCoordsBits (d_u v)) :=
    BitPoly.allSignedCoordsBits hd
  have hp2 : BitPoly (fun v => BitPolyFearnleyState.framedCartProdBits
      (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
      (BitPolyFearnleyState.allSignedCoordsBits (d_u v))) :=
    BitPoly.framedCartProdBits hsc hsc
  have hp3 : BitPoly (fun v => BitPolyFearnleyState.framedCartProdBits
      (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
      (BitPolyFearnleyState.framedCartProdBits
        (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
        (BitPolyFearnleyState.allSignedCoordsBits (d_u v)))) :=
    BitPoly.framedCartProdBits hsc hp2
  have hp4 : BitPoly (fun v => BitPolyFearnleyState.framedCartProdBits
      (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
      (BitPolyFearnleyState.framedCartProdBits
        (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
        (BitPolyFearnleyState.framedCartProdBits
          (BitPolyFearnleyState.allSignedCoordsBits (d_u v))
          (BitPolyFearnleyState.allSignedCoordsBits (d_u v))))) :=
    BitPoly.framedCartProdBits hsc hp3
  have hbound := BitPoly.pad1024 hp4
  have hmap : BitPoly (fun w : Fin (m + 1) → List Bool =>
      encodeFramedList [fstBits (w 0), fstBits (sndBits (w 0)),
        fstBits (sndBits (sndBits (w 0))), sndBits (sndBits (sndBits (w 0)))]) := by
    have hs0 : BitPoly (fun w : Fin (m + 1) → List Bool => fstBits (w 0)) := BitPoly.fstBits (BitPoly.proj 0)
    have hr1 : BitPoly (fun w : Fin (m + 1) → List Bool => sndBits (w 0)) := BitPoly.sndBits (BitPoly.proj 0)
    have hs1 : BitPoly (fun w : Fin (m + 1) → List Bool => fstBits (sndBits (w 0))) := BitPoly.fstBits hr1
    have hr2 : BitPoly (fun w : Fin (m + 1) → List Bool => sndBits (sndBits (w 0))) := BitPoly.sndBits hr1
    have hs2 : BitPoly (fun w : Fin (m + 1) → List Bool => fstBits (sndBits (sndBits (w 0)))) := BitPoly.fstBits hr2
    have hs3 : BitPoly (fun w : Fin (m + 1) → List Bool => sndBits (sndBits (sndBits (w 0)))) := BitPoly.sndBits hr2
    exact (BitPoly.encodeFramedList_list [_, _, _, _] (by
      intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl <;> assumption)).of_eq fun _ => rfl
  exact (BitPoly.framedMapBits hbound hmap hp4).of_eq fun _ => rfl

theorem allDirs4Bits_eq (d : ℕ) :
    allDirs4Bits (unaryConst d) = encodeFramedList ((allDirs4 d).map encodeDirs4) := by
  unfold allDirs4Bits
  rw [allSignedCoordsBits_eq]
  dsimp only
  set scL := (allSignedCoords d).map encodeSignedCoord
  rw [framedCartProdBits_eq, framedCartProdBits_eq, framedCartProdBits_eq]
  set p4L := scL.flatMap fun a => (scL.flatMap fun b => (scL.flatMap fun c => scL.map fun e => pack2 c e).map fun bc => pack2 b bc).map fun bce => pack2 a bce
  set f : List Bool → List Bool := fun x =>
    encodeFramedList [fstBits x, fstBits (sndBits x), fstBits (sndBits (sndBits x)), sndBits (sndBits (sndBits x))]
  have hf_len : ∀ x ∈ p4L, (f x).length ≤ 3 * x.length + 16 := by
    intro x hx
    simp only [p4L, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨s0, _, _, ⟨s1, _, _, ⟨s2, _, s3, _, rfl⟩, rfl⟩, rfl⟩
    simp only [f, fstBits_pack2, sndBits_pack2, encodeFramedList_cons, encodeFramedList_nil,
      List.length_append, List.length_nil]
    have h0 := frame_length_le s0
    have h1 := frame_length_le s1
    have h2 := frame_length_le s2
    have h3 := frame_length_le s3
    have hpack : s0.length + s1.length + s2.length + s3.length ≤
        (pack2 s0 (pack2 s1 (pack2 s2 s3))).length := by
      simp only [pack2, List.length_append]
      have a0 : s0.length ≤ (frame s0).length := by rw [frame_eq, List.length_append]; omega
      have a1 : s1.length ≤ (frame s1).length := by rw [frame_eq, List.length_append]; omega
      have a2 : s2.length ≤ (frame s2).length := by rw [frame_eq, List.length_append]; omega
      omega
    omega
  rw [framedMapBits_eq (by
    have hm := encodeFramedList_map_length_le_linear hf_len
    rw [pad1024_length]
    omega)]
  congr 1
  unfold allDirs4
  simp only [p4L, scL, List.map_flatMap, List.flatMap_map, List.map_map]
  apply List.flatMap_congr; intro s0 _
  apply List.flatMap_congr; intro s1 _
  apply List.flatMap_congr; intro s2 _
  apply List.map_congr_left; intro s3 _
  simp only [Function.comp_apply, f, fstBits_pack2, sndBits_pack2, encodeDirs4, List.finRange]
  rfl

/-- `BitPoly` builder for
`encodeFramedList ((allDynKeys d D).map fun k => pack2 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2))`. -/
def allDynKeysBits (d_u D_u : List Bool) : List Bool :=
  let deps := unaryRangeBits D_u
  let d4 := allDirs4Bits d_u
  let sc := allSignedCoordsBits d_u
  let d5 := framedCartProdBits d4 sc
  framedCartProdBits deps d5

theorem BitPoly.allDynKeysBits {m : ℕ} {d_u D_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) :
    BitPoly (fun v => BitPolyFearnleyState.allDynKeysBits (d_u v) (D_u v)) :=
  (BitPoly.framedCartProdBits (BitPoly.unaryRangeBits hD)
    (BitPoly.framedCartProdBits (BitPoly.allDirs4Bits hd) (BitPoly.allSignedCoordsBits hd))).of_eq
    fun _ => rfl

theorem allDynKeysBits_eq (d D : ℕ) :
    allDynKeysBits (unaryConst d) (unaryConst D) =
      encodeFramedList ((allDynKeys d D).map fun k =>
        pack2 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)) := by
  unfold allDynKeysBits
  dsimp only
  rw [unaryRangeBits_eq, allDirs4Bits_eq, allSignedCoordsBits_eq,
      framedCartProdBits_eq, framedCartProdBits_eq]
  congr 1
  unfold allDynKeys
  simp only [List.map_flatMap, List.flatMap_map, List.map_map]
  apply List.flatMap_congr; intro dep _
  apply List.flatMap_congr; intro dirs _
  apply List.map_congr_left; intro dir5 _
  rfl

private theorem boxDBM4_length_le {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) :
    (encodeDBM (boxDBM4 N dirs)).length ≤ 2000 * ((encZ (N : ℤ)).length + 1) := by
  have hdirLo : ∀ (σ : Sign), (encZ (dirLo N σ)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro σ; unfold dirLo; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [encZ_length_neg_eq]
      have h := encZ_length_div_pos_le (N : ℤ) (d := 2) (by norm_num); norm_cast at h; omega
    · simp only [↓reduceIte]
      have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      have h2 : 1 ≤ (encZ (N : ℤ)).length := by simp [encZ, BitPolyFearnleyPrim.encodeInt]
      omega
  have hdirHi : ∀ (σ : Sign), (encZ (dirHi N σ)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro σ; unfold dirHi; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (encZ (-1)).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      have h2 : 1 ≤ (encZ (N : ℤ)).length := by simp [encZ, BitPolyFearnleyPrim.encodeInt]
      omega
    · simp only [↓reduceIte]
      have h := encZ_length_div_pos_le (N : ℤ) (d := 2) (by norm_num); norm_cast at h; omega
  have hlo : ∀ m : Fin 4, (encZ ((boxDBM4 N dirs).lo m)).length ≤ (encZ (N : ℤ)).length + 2 :=
    fun m => hdirLo (dirs m).2
  have hhi : ∀ m : Fin 4, (encZ ((boxDBM4 N dirs).hi m)).length ≤ (encZ (N : ℤ)).length + 2 :=
    fun m => hdirHi (dirs m).2
  have hdiff : ∀ i j : Fin 4, (encZ ((boxDBM4 N dirs).diffHi i j)).length ≤ 2 * (encZ (N : ℤ)).length + 5 := by
    intro i j
    have hsub := encZ_length_sub_le ((boxDBM4 N dirs).hi i) ((boxDBM4 N dirs).lo j)
    have h1 := hhi i; have h2 := hlo j
    change (encZ ((boxDBM4 N dirs).hi i - (boxDBM4 N dirs).lo j)).length ≤ _
    omega
  unfold encodeDBM
  have hp3 := pack3_length_le
    (encodeFramedList ((List.finRange 4).map fun m => encZ ((boxDBM4 N dirs).lo m)))
    (encodeFramedList ((List.finRange 4).map fun m => encZ ((boxDBM4 N dirs).hi m)))
    (encodeFramedList ((List.finRange 4).map fun i =>
      encodeFramedList ((List.finRange 4).map fun j => encZ ((boxDBM4 N dirs).diffHi i j))))
  have hfin4 : ∀ (g : Fin 4 → List Bool) (B : ℕ), (∀ i, (g i).length ≤ B) →
      (encodeFramedList ((List.finRange 4).map g)).length ≤ 4 * (3 * B + 4) := by
    intro g B hB
    have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
    rw [hfr]; simp only [List.map_cons, List.map_nil, encodeFramedList_cons, encodeFramedList_nil,
      List.length_append, List.length_nil]
    have f0 := frame_length_le (g 0); have f1 := frame_length_le (g 1)
    have f2 := frame_length_le (g 2); have f3 := frame_length_le (g 3)
    have b0 := hB 0; have b1 := hB 1; have b2 := hB 2; have b3 := hB 3
    omega
  have hl1 := hfin4 _ ((encZ (N : ℤ)).length + 2) hlo
  have hl2 := hfin4 _ ((encZ (N : ℤ)).length + 2) hhi
  have hl3 := hfin4 _ (4 * (3 * (2 * (encZ (N : ℤ)).length + 5) + 4)) (fun i =>
    hfin4 _ (2 * (encZ (N : ℤ)).length + 5) (hdiff i))
  omega

private theorem boxDBM5_length_le {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) :
    (encodeDBM (boxDBM5 N dirs dir5)).length ≤ 3000 * ((encZ (N : ℤ)).length + 1) := by
  have hdirLo : ∀ (σ : Sign), (encZ (dirLo N σ)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro σ; unfold dirLo; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [encZ_length_neg_eq]
      have h := encZ_length_div_pos_le (N : ℤ) (d := 2) (by norm_num); norm_cast at h; omega
    · simp only [↓reduceIte]
      have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      have h2 : 1 ≤ (encZ (N : ℤ)).length := by simp [encZ, BitPolyFearnleyPrim.encodeInt]
      omega
  have hdirHi : ∀ (σ : Sign), (encZ (dirHi N σ)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro σ; unfold dirHi; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (encZ (-1)).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      have h2 : 1 ≤ (encZ (N : ℤ)).length := by simp [encZ, BitPolyFearnleyPrim.encodeInt]
      omega
    · simp only [↓reduceIte]
      have h := encZ_length_div_pos_le (N : ℤ) (d := 2) (by norm_num); norm_cast at h; omega
  have hlo : ∀ m : Fin 5, (encZ ((boxDBM5 N dirs dir5).lo m)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro m; unfold boxDBM5; fin_cases m <;> exact hdirLo _
  have hhi : ∀ m : Fin 5, (encZ ((boxDBM5 N dirs dir5).hi m)).length ≤ (encZ (N : ℤ)).length + 2 := by
    intro m; unfold boxDBM5; fin_cases m <;> exact hdirHi _
  have hdiff : ∀ i j : Fin 5, (encZ ((boxDBM5 N dirs dir5).diffHi i j)).length ≤ 2 * (encZ (N : ℤ)).length + 5 := by
    intro i j
    have hsub := encZ_length_sub_le ((boxDBM5 N dirs dir5).hi i) ((boxDBM5 N dirs dir5).lo j)
    have h1 := hhi i; have h2 := hlo j
    change (encZ ((boxDBM5 N dirs dir5).hi i - (boxDBM5 N dirs dir5).lo j)).length ≤ _
    omega
  unfold encodeDBM
  have hp3 := pack3_length_le
    (encodeFramedList ((List.finRange 5).map fun m => encZ ((boxDBM5 N dirs dir5).lo m)))
    (encodeFramedList ((List.finRange 5).map fun m => encZ ((boxDBM5 N dirs dir5).hi m)))
    (encodeFramedList ((List.finRange 5).map fun i =>
      encodeFramedList ((List.finRange 5).map fun j => encZ ((boxDBM5 N dirs dir5).diffHi i j))))
  have hfin5 : ∀ (g : Fin 5 → List Bool) (B : ℕ), (∀ i, (g i).length ≤ B) →
      (encodeFramedList ((List.finRange 5).map g)).length ≤ 5 * (3 * B + 4) := by
    intro g B hB
    have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
    rw [hfr]; simp only [List.map_cons, List.map_nil, encodeFramedList_cons, encodeFramedList_nil,
      List.length_append, List.length_nil]
    have f0 := frame_length_le (g 0); have f1 := frame_length_le (g 1)
    have f2 := frame_length_le (g 2); have f3 := frame_length_le (g 3)
    have f4 := frame_length_le (g 4)
    have b0 := hB 0; have b1 := hB 1; have b2 := hB 2; have b3 := hB 3; have b4 := hB 4
    omega
  have hl1 := hfin5 _ ((encZ (N : ℤ)).length + 2) hlo
  have hl2 := hfin5 _ ((encZ (N : ℤ)).length + 2) hhi
  have hl3 := hfin5 _ (5 * (3 * (2 * (encZ (N : ℤ)).length + 5) + 4)) (fun i =>
    hfin5 _ (2 * (encZ (N : ℤ)).length + 5) (hdiff i))
  omega

/-- `BitPoly` initial compressed state builder. -/
def initZStateBits (d_u D_u encN encQ : List Bool) : List Bool :=
  let defKeys := allDirs4Bits d_u
  let bDef := pad1024 (mulUnary (defKeys ++ unaryConst 1)
    (pad1024 (encN ++ encQ ++ unaryConst 1)))
  let defBuckets := framedMapBits bDef (fun dirs =>
    pack2 dirs (encodeFramedList [pack3 (boxDBM4Bits encN dirs) encQ (encZ 1)])) defKeys
  let dynKeys := allDynKeysBits d_u D_u
  let bDyn := pad1024 (mulUnary (dynKeys ++ unaryConst 1)
    (pad1024 (encN ++ encQ ++ unaryConst 1)))
  let dynBuckets := framedMapBits bDyn (fun k =>
    let dep := fstBits k
    let d5 := sndBits k
    pack3 dep d5 (encodeFramedList [pack3 (boxDBM5Bits encN d5) encQ (false :: encN)])) dynKeys
  pack2 defBuckets dynBuckets

theorem BitPoly.initZStateBits {m : ℕ} {d_u D_u encN encQ : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) (hN : BitPoly encN) (hQ : BitPoly encQ) :
    BitPoly (fun v => BitPolyFearnleyState.initZStateBits (d_u v) (D_u v) (encN v) (encQ v)) := by
  have hdefKeys := BitPoly.allDirs4Bits hd
  have hNQ : BitPoly (fun v => BitPolyFearnleyState.pad1024 (encN v ++ encQ v ++ unaryConst 1)) :=
    BitPoly.pad1024 (BitPoly.append (BitPoly.append hN hQ) (BitPoly.const (unaryConst 1)))
  have hbDef := BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append hdefKeys (BitPoly.const (unaryConst 1))) hNQ)
  have hN1 : BitPoly (fun w : Fin (m + 1) → List Bool => encN (Fin.tail w)) :=
    BitPoly.comp hN (fun i => BitPoly.proj i.succ)
  have hQ1 : BitPoly (fun w : Fin (m + 1) → List Bool => encQ (Fin.tail w)) :=
    BitPoly.comp hQ (fun i => BitPoly.proj i.succ)
  have hdefMap : BitPoly (fun w : Fin (m + 1) → List Bool =>
      pack2 (w 0) (encodeFramedList [pack3 (BitPolyFearnleyState.boxDBM4Bits (encN (Fin.tail w)) (w 0))
        (encQ (Fin.tail w)) (encZ 1)])) :=
    BitPoly.pack2 (BitPoly.proj 0)
      (BitPoly.encodeFramedList_list [_] (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact BitPoly.pack3 (BitPoly.boxDBM4Bits hN1 (BitPoly.proj 0)) hQ1 (BitPoly.const _)))
  have hdefBuckets := BitPoly.framedMapBits hbDef hdefMap hdefKeys
  have hdynKeys := BitPoly.allDynKeysBits hd hD
  have hbDyn := BitPoly.pad1024 (BitPoly.mulUnary (BitPoly.append hdynKeys (BitPoly.const (unaryConst 1))) hNQ)
  have hdynMap : BitPoly (fun w : Fin (m + 1) → List Bool =>
      pack3 (fstBits (w 0)) (sndBits (w 0))
        (encodeFramedList [pack3 (BitPolyFearnleyState.boxDBM5Bits (encN (Fin.tail w)) (sndBits (w 0)))
          (encQ (Fin.tail w)) (false :: encN (Fin.tail w))])) :=
    BitPoly.pack3 (BitPoly.fstBits (BitPoly.proj 0)) (BitPoly.sndBits (BitPoly.proj 0))
      (BitPoly.encodeFramedList_list [_] (by
        intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; subst hg
        exact BitPoly.pack3 (BitPoly.boxDBM5Bits hN1 (BitPoly.sndBits (BitPoly.proj 0)))
          hQ1 (BitPoly.cons false hN1)))
  have hdynBuckets := BitPoly.framedMapBits hbDyn hdynMap hdynKeys
  exact (BitPoly.pack2 hdefBuckets hdynBuckets).of_eq fun _ => rfl

theorem initZStateBits_eq (N d D Q_denom : ℕ) :
    initZStateBits (unaryConst d) (unaryConst D) (encZ (N : ℤ)) (encZ (Q_denom : ℤ)) =
      encodeZState (initZState N d D Q_denom) := by
  unfold initZStateBits encodeZState initZState
  dsimp only
  rw [allDirs4Bits_eq, allDynKeysBits_eq]
  congr 1
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro dirs _
      simp only [Function.comp_apply, List.map_cons, List.map_nil, encodeZDefaultCell, boxDBM4Bits_eq]
    · have hf : ∀ x ∈ (allDirs4 d).map encodeDirs4,
          (pack2 x (encodeFramedList [pack3 (boxDBM4Bits (encZ (N : ℤ)) x) (encZ (Q_denom : ℤ)) (encZ 1)])).length ≤
            3 * x.length + (25000 * ((encZ (N : ℤ)).length + (encZ (Q_denom : ℤ)).length + 1)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨dirs, _, rfl⟩
        rw [boxDBM4Bits_eq]
        have hdbm := boxDBM4_length_le N dirs
        have hp2 := pack2_length_le (encodeDirs4 dirs)
          (encodeFramedList [pack3 (encodeDBM (boxDBM4 N dirs)) (encZ (Q_denom : ℤ)) (encZ 1)])
        have hfr := frame_length_le (pack3 (encodeDBM (boxDBM4 N dirs)) (encZ (Q_denom : ℤ)) (encZ 1))
        have hp3 := pack3_length_le (encodeDBM (boxDBM4 N dirs)) (encZ (Q_denom : ℤ)) (encZ 1)
        have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
        have hef : (encodeFramedList [pack3 (encodeDBM (boxDBM4 N dirs)) (encZ (Q_denom : ℤ)) (encZ 1)]).length =
            (frame (pack3 (encodeDBM (boxDBM4 N dirs)) (encZ (Q_denom : ℤ)) (encZ 1))).length := by
          simp [encodeFramedList]
        omega
      have hm := encodeFramedList_map_length_le_linear hf
      simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
      nlinarith
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro k _
      rcases k with ⟨dep, dirs, dir5⟩
      simp only [Function.comp_apply, fstBits_pack2, sndBits_pack2, List.map_cons, List.map_nil,
        encodeZDynamicCell, encodeRegime, boxDBM5Bits_eq]
    · have hf : ∀ x ∈ (allDynKeys d D).map (fun k => pack2 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)),
          (pack3 (fstBits x) (sndBits x)
            (encodeFramedList [pack3 (boxDBM5Bits (encZ (N : ℤ)) (sndBits x)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ))])).length ≤
            3 * x.length + (35000 * ((encZ (N : ℤ)).length + (encZ (Q_denom : ℤ)).length + 1)) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨⟨dep, dirs, dir5⟩, _, rfl⟩
        simp only [fstBits_pack2, sndBits_pack2, boxDBM5Bits_eq]
        have hdbm := boxDBM5_length_le N dirs dir5
        have hp3_out := pack3_length_le (unaryConst dep.val) (encodeDirs5 dirs dir5)
          (encodeFramedList [pack3 (encodeDBM (boxDBM5 N dirs dir5)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ))])
        have hef : (encodeFramedList [pack3 (encodeDBM (boxDBM5 N dirs dir5)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ))]).length =
            (frame (pack3 (encodeDBM (boxDBM5 N dirs dir5)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ)))).length := by
          simp [encodeFramedList]
        have hfr := frame_length_le (pack3 (encodeDBM (boxDBM5 N dirs dir5)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ)))
        have hp3_in := pack3_length_le (encodeDBM (boxDBM5 N dirs dir5)) (encZ (Q_denom : ℤ)) (false :: encZ (N : ℤ))
        have hpack : (unaryConst dep.val).length + (encodeDirs5 dirs dir5).length ≤
            (pack2 (unaryConst dep.val) (encodeDirs5 dirs dir5)).length := by
          simp only [pack2, List.length_append]
          have : (unaryConst dep.val).length ≤ (frame (unaryConst dep.val)).length := by
            rw [frame_eq, List.length_append]; omega
          omega
        have h1 : (false :: encZ (N : ℤ)).length = (encZ (N : ℤ)).length + 1 := List.length_cons
        omega
      have hm := encodeFramedList_map_length_le_linear hf
      simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
      nlinarith

/-! ### 4b. `scaleZState14Bits` -/

/-- Scale a single encoded cell's integer weight by `1 / 16384`. -/
def scaleZCell14Bits (encCell : List Bool) : List Bool :=
  pack3 (p3_1 encCell) (intFloorDivPosBits (p3_2 encCell) (natToBin 16384)) (p3_3 encCell)

theorem BitPoly.scaleZCell14Bits {m : ℕ} {encC : (Fin m → List Bool) → List Bool} (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.scaleZCell14Bits (encC v)) :=
  BitPoly.pack3 (BitPoly.p3_1 hC)
    (BitPoly.intFloorDivPosBits (BitPoly.p3_2 hC) (BitPoly.const _))
    (BitPoly.p3_3 hC)

def scaleZDefBucketBits (b : List Bool) : List Bool :=
  pack2 (fstBits b) (framedMapBits (pad1024 (sndBits b)) scaleZCell14Bits (sndBits b))

def scaleZDynBucketBits (b : List Bool) : List Bool :=
  pack3 (p3_1 b) (p3_2 b) (framedMapBits (pad1024 (p3_3 b)) scaleZCell14Bits (p3_3 b))

theorem BitPoly.scaleZDefBucketBits {m : ℕ} {b : (Fin m → List Bool) → List Bool} (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.scaleZDefBucketBits (b v)) :=
  (BitPoly.pack2 (BitPoly.fstBits hb)
    (BitPoly.framedMapBits (BitPoly.pad1024 (BitPoly.sndBits hb))
      (BitPoly.scaleZCell14Bits (BitPoly.proj 0)) (BitPoly.sndBits hb))).of_eq fun _ => rfl

theorem BitPoly.scaleZDynBucketBits {m : ℕ} {b : (Fin m → List Bool) → List Bool} (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.scaleZDynBucketBits (b v)) :=
  (BitPoly.pack3 (BitPoly.p3_1 hb) (BitPoly.p3_2 hb)
    (BitPoly.framedMapBits (BitPoly.pad1024 (BitPoly.p3_3 hb))
      (BitPoly.scaleZCell14Bits (BitPoly.proj 0)) (BitPoly.p3_3 hb))).of_eq fun _ => rfl

/-- `BitPoly` scaling of all cells in `ZCompressedState` by `1 / 16384`. -/
def scaleZState14Bits (encSt : List Bool) : List Bool :=
  let defBuckets := fstBits encSt
  let dynBuckets := sndBits encSt
  pack2
    (framedMapBits (pad1024 defBuckets) scaleZDefBucketBits defBuckets)
    (framedMapBits (pad1024 dynBuckets) scaleZDynBucketBits dynBuckets)

theorem BitPoly.scaleZState14Bits {m : ℕ} {encSt : (Fin m → List Bool) → List Bool} (hSt : BitPoly encSt) :
    BitPoly (fun v => BitPolyFearnleyState.scaleZState14Bits (encSt v)) := by
  have hdef := BitPoly.fstBits hSt
  have hdyn := BitPoly.sndBits hSt
  exact (BitPoly.pack2
    (BitPoly.framedMapBits (BitPoly.pad1024 hdef) (BitPoly.scaleZDefBucketBits (BitPoly.proj 0)) hdef)
    (BitPoly.framedMapBits (BitPoly.pad1024 hdyn) (BitPoly.scaleZDynBucketBits (BitPoly.proj 0)) hdyn)).of_eq
    fun _ => rfl

private theorem scaleZCell14_length_le {a b : List Bool} (w : ℤ) :
    (pack3 a (encZ (w / 16384)) b).length ≤ 3 * (pack3 a (encZ w) b).length + 7 := by
  have hw := encZ_length_div_pos_le w (d := 16384) (by norm_num); norm_cast at hw
  have h1 : (pack3 a (encZ (w / 16384)) b).length =
      (frame a).length + (frame (encZ (w / 16384))).length + b.length := by
    simp [pack3, pack2, List.length_append, Nat.add_assoc]
  have h2 : (pack3 a (encZ w) b).length =
      (frame a).length + (frame (encZ w)).length + b.length := by
    simp [pack3, pack2, List.length_append, Nat.add_assoc]
  have hfr := frame_length_le (encZ (w / 16384))
  have hw_le : (encZ w).length ≤ (frame (encZ w)).length := by rw [frame_eq, List.length_append]; omega
  omega

theorem scaleZState14Bits_eq {N d D : ℕ} (zst : ZCompressedState N d D) :
    scaleZState14Bits (encodeZState zst) = encodeZState (scaleZState14 zst) := by
  unfold scaleZState14Bits encodeZState scaleZState14
  dsimp only
  rw [fstBits_pack2, sndBits_pack2]
  have hdefBucket : ∀ dirs,
      let cells := encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)
      framedMapBits (pad1024 cells) scaleZCell14Bits cells =
        encodeFramedList (((zst.defaultCells dirs).map fun c => { c with wInt := c.wInt / 16384 }).map
          encodeZDefaultCell) := by
    intro dirs; dsimp only
    rw [framedMapBits_eq]
    · congr 1; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      simp only [Function.comp_apply, scaleZCell14Bits, encodeZDefaultCell, p3_1_pack3, p3_2_pack3,
        p3_3_pack3, intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]; rfl
    · have hf : ∀ x ∈ (zst.defaultCells dirs).map encodeZDefaultCell,
          (scaleZCell14Bits x).length ≤ 3 * x.length + 7 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        simp only [scaleZCell14Bits, encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3,
          intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]
        exact scaleZCell14_length_le c.wInt
      have hm := encodeFramedList_map_length_le_linear hf
      rw [pad1024_length]; omega
  have hdynBucket : ∀ (dep : Fin D) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d),
      let cells := encodeFramedList ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell)
      framedMapBits (pad1024 cells) scaleZCell14Bits cells =
        encodeFramedList (((zst.dynamicCells dep dirs dir5).map fun c => { c with wInt := c.wInt / 16384 }).map
          encodeZDynamicCell) := by
    intro dep dirs dir5; dsimp only
    rw [framedMapBits_eq]
    · congr 1; rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
      simp only [Function.comp_apply, scaleZCell14Bits, encodeZDynamicCell, p3_1_pack3, p3_2_pack3,
        p3_3_pack3, intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]; rfl
    · have hf : ∀ x ∈ (zst.dynamicCells dep dirs dir5).map encodeZDynamicCell,
          (scaleZCell14Bits x).length ≤ 3 * x.length + 7 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
        simp only [scaleZCell14Bits, encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3,
          intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]
        exact scaleZCell14_length_le c.wInt
      have hm := encodeFramedList_map_length_le_linear hf
      rw [pad1024_length]; omega
  congr 1
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro dirs _
      simp only [Function.comp_apply, scaleZDefBucketBits, fstBits_pack2, sndBits_pack2, hdefBucket dirs]
    · have hf : ∀ x ∈ (allDirs4 d).map (fun dirs =>
          pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))),
          (scaleZDefBucketBits x).length ≤
            25 * x.length + 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨dirs, _, rfl⟩
        simp only [scaleZDefBucketBits, fstBits_pack2, sndBits_pack2, hdefBucket dirs]
        have hf_in : ∀ y ∈ (zst.defaultCells dirs).map encodeZDefaultCell,
            (scaleZCell14Bits y).length ≤ 3 * y.length + 7 := by
          intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
          simp only [scaleZCell14Bits, encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3,
            intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]
          exact scaleZCell14_length_le c.wInt
        have hmap_eq : ((zst.defaultCells dirs).map fun c => { c with wInt := c.wInt / 16384 }).map encodeZDefaultCell =
            ((zst.defaultCells dirs).map encodeZDefaultCell).map scaleZCell14Bits := by
          rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
          simp only [Function.comp_apply, scaleZCell14Bits, encodeZDefaultCell, p3_1_pack3, p3_2_pack3,
            p3_3_pack3, intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]; rfl
        rw [hmap_eq]
        have hm := encodeFramedList_map_length_le_linear hf_in
        simp only [pack2, List.length_append]
        omega
      have hm := encodeFramedList_map_length_le_linear hf
      rw [pad1024_length]; omega
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro k _
      rcases k with ⟨dep, dirs, dir5⟩
      simp only [Function.comp_apply, scaleZDynBucketBits, p3_1_pack3, p3_2_pack3, p3_3_pack3, hdynBucket dep dirs dir5]
    · have hf : ∀ x ∈ (allDynKeys d D).map (fun k =>
          pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
            (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))),
          (scaleZDynBucketBits x).length ≤
            25 * x.length + 0 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨⟨dep, dirs, dir5⟩, _, rfl⟩
        simp only [scaleZDynBucketBits, p3_1_pack3, p3_2_pack3, p3_3_pack3, hdynBucket dep dirs dir5]
        have hf_in : ∀ y ∈ (zst.dynamicCells dep dirs dir5).map encodeZDynamicCell,
            (scaleZCell14Bits y).length ≤ 3 * y.length + 7 := by
          intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
          simp only [scaleZCell14Bits, encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3,
            intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]
          exact scaleZCell14_length_le c.wInt
        have hmap_eq : ((zst.dynamicCells dep dirs dir5).map fun c => { c with wInt := c.wInt / 16384 }).map encodeZDynamicCell =
            ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell).map scaleZCell14Bits := by
          rw [List.map_map, List.map_map]; apply List.map_congr_left; intro c _
          simp only [Function.comp_apply, scaleZCell14Bits, encodeZDynamicCell, p3_1_pack3, p3_2_pack3,
            p3_3_pack3, intFloorDivPosBits_eq c.wInt 16384 (by norm_num)]; rfl
        rw [hmap_eq]
        have hm := encodeFramedList_map_length_le_linear hf_in
        simp only [pack3, pack2, List.length_append, Nat.add_assoc]
        omega
      have hm := encodeFramedList_map_length_le_linear hf
      rw [pad1024_length]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hm _) 4) (by omega)


/-! ### 4c. `framedFilterBits_map_eq`, DBM Length Lemmas & `updateZThresholdsPrunedBits` -/

private theorem foldl_filter_map_framed {α : Type*} (enc : α → List Bool) (p : List Bool → List Bool)
    (pb : α → Bool) (L : List α) (hp : ∀ a ∈ L, p (enc a) = if pb a then [true] else [])
    (acc : List (List Bool)) :
    (L.map enc).foldl (fun a elem => bitIf (p elem) (a ++ frame elem) a) (encodeFramedList acc) =
      encodeFramedList (acc ++ (L.filter pb).map enc) := by
  induction L generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, List.filter_cons, hp x (List.mem_cons_self ..)]
    cases pb x with
    | false =>
      simpa [bitIf] using ih (fun a ha => hp a (List.mem_cons_of_mem x ha)) acc
    | true =>
      simp only [↓reduceIte, bitIf, List.map_cons]
      rw [← encodeFramedList_append_singleton]
      exact (ih (fun a ha => hp a (List.mem_cons_of_mem x ha)) (acc ++ [enc x])).trans
        (by simp [List.append_assoc])

theorem framedFilterBits_map_eq {α : Type*} (enc : α → List Bool) (p : List Bool → List Bool)
    (pb : α → Bool) (L : List α)
    (hp : ∀ a ∈ L, p (enc a) = if pb a then [true] else []) :
    framedFilterBits p (encodeFramedList (L.map enc)) = encodeFramedList ((L.filter pb).map enc) := by
  unfold framedFilterBits
  rw [framedFoldBits_eq]
  · simpa [encodeFramedList] using foldl_filter_map_framed enc p pb L hp []
  · intro k _
    have htake : (L.map enc).take k = (L.take k).map enc := (List.map_take ..).symm
    rw [htake]
    have hacc : ((L.take k).map enc).foldl (fun a elem => bitIf (p elem) (a ++ frame elem) a) [] =
        encodeFramedList (((L.take k).filter pb).map enc) := by
      simpa [encodeFramedList] using foldl_filter_map_framed enc p pb (L.take k)
        (fun a ha => hp a (List.mem_of_mem_take ha)) []
    rw [hacc]
    have h1 := pack2_length_le (encodeFramedList ((L.map enc).drop k))
      (encodeFramedList (((L.take k).filter pb).map enc))
    have hdrop : (encodeFramedList ((L.map enc).drop k)).length ≤ (encodeFramedList (L.map enc)).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k _)
    have hfilt : (encodeFramedList (((L.take k).filter pb).map enc)).length ≤
        (encodeFramedList (L.map enc)).length :=
      encodeFramedList_length_mono_sublist
        (List.Sublist.map enc ((List.filter_sublist).trans (List.take_sublist k L)))
    simp only [List.length_append, unaryConst_length]
    omega

private theorem frame_encZ_max_le (a b : ℤ) :
    (frame (encZ (max a b))).length ≤ (frame (encZ a)).length + (frame (encZ b)).length := by
  rcases max_choice a b with h | h <;> rw [h] <;> omega

private theorem frame_encZ_min_le (a b : ℤ) :
    (frame (encZ (min a b))).length ≤ (frame (encZ a)).length + (frame (encZ b)).length := by
  rcases min_choice a b with h | h <;> rw [h] <;> omega

private theorem encodeFramedList_map_add_le {α : Type*} (L : List α) (f g h : α → List Bool)
    (hstep : ∀ x ∈ L, (frame (f x)).length ≤ (frame (g x)).length + (frame (h x)).length) :
    (encodeFramedList (L.map f)).length ≤
      (encodeFramedList (L.map g)).length + (encodeFramedList (L.map h)).length := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons a as ih =>
    simp only [List.map_cons, encodeFramedList_cons, List.length_append]
    have h1 := hstep a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hstep x (List.mem_cons_of_mem a hx))
    omega

theorem encodeDBM_addLo_length_le {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) :
    (encodeDBM (M.addLo i c)).length ≤ 3 * (encodeDBM M).length + 9 * (encZ c).length + 16 := by
  unfold encodeDBM DBM.addLo
  have h1 : (encodeFramedList ((List.finRange k).map fun r => encZ (if r = i then max (M.lo r) c else M.lo r))).length ≤
      (encodeFramedList ((List.finRange k).map fun r => encZ (M.lo r))).length + (frame (encZ c)).length := by
    have hstep : ∀ (L : List (Fin k)), L.Nodup →
        (encodeFramedList (L.map fun r => encZ (if r = i then max (M.lo r) c else M.lo r))).length ≤
          (encodeFramedList (L.map fun r => encZ (M.lo r))).length + (frame (encZ c)).length := by
      intro L hnd
      induction L with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        by_cases hai : a = i
        · subst hai; simp only [↓reduceIte]
          have hrest : (as.map fun r => encZ (if r = a then max (M.lo r) c else M.lo r)) =
              as.map fun r => encZ (M.lo r) := by
            apply List.map_congr_left; intro r hr
            have hne : r ≠ a := fun h => hnd.1 (h ▸ hr)
            simp [hne]
          rw [hrest]
          have hm := frame_encZ_max_le (M.lo a) c
          omega
        · simp only [hai, ↓reduceIte]
          have h2 := ih hnd.2; omega
    exact hstep (List.finRange k) (List.nodup_finRange k)
  simp only [pack3, pack2, List.length_append]
  have hfr_new := frame_length_le (encodeFramedList ((List.finRange k).map fun r =>
    encZ (if r = i then max (M.lo r) c else M.lo r)))
  have hfr_c := frame_length_le (encZ c)
  have hlo_le : (encodeFramedList ((List.finRange k).map fun r => encZ (M.lo r))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun r => encZ (M.lo r)))).length := by
    rw [frame_eq, List.length_append]; omega
  omega

theorem encodeDBM_addHi_length_le {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) :
    (encodeDBM (M.addHi i c)).length ≤ 3 * (encodeDBM M).length + 9 * (encZ c).length + 16 := by
  unfold encodeDBM DBM.addHi
  have h1 : (encodeFramedList ((List.finRange k).map fun r => encZ (if r = i then min (M.hi r) c else M.hi r))).length ≤
      (encodeFramedList ((List.finRange k).map fun r => encZ (M.hi r))).length + (frame (encZ c)).length := by
    have hstep : ∀ (L : List (Fin k)), L.Nodup →
        (encodeFramedList (L.map fun r => encZ (if r = i then min (M.hi r) c else M.hi r))).length ≤
          (encodeFramedList (L.map fun r => encZ (M.hi r))).length + (frame (encZ c)).length := by
      intro L hnd
      induction L with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        by_cases hai : a = i
        · subst hai; simp only [↓reduceIte]
          have hrest : (as.map fun r => encZ (if r = a then min (M.hi r) c else M.hi r)) =
              as.map fun r => encZ (M.hi r) := by
            apply List.map_congr_left; intro r hr
            have hne : r ≠ a := fun h => hnd.1 (h ▸ hr)
            simp [hne]
          rw [hrest]
          have hm := frame_encZ_min_le (M.hi a) c
          omega
        · simp only [hai, ↓reduceIte]
          have h2 := ih hnd.2; omega
    exact hstep (List.finRange k) (List.nodup_finRange k)
  simp only [pack3, pack2, List.length_append]
  have hfr_new := frame_length_le (encodeFramedList ((List.finRange k).map fun r =>
    encZ (if r = i then min (M.hi r) c else M.hi r)))
  have hfr_c := frame_length_le (encZ c)
  have hhi_le : (encodeFramedList ((List.finRange k).map fun r => encZ (M.hi r))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun r => encZ (M.hi r)))).length := by
    rw [frame_eq, List.length_append]; omega
  omega

theorem encodeDBM_addDiff_length_le {k : ℕ} (M : DBM k) (i j : Fin k) (c : ℤ) :
    (encodeDBM (M.addDiff i j c)).length ≤ 3 * (encodeDBM M).length + 9 * (encZ c).length + 16 := by
  unfold encodeDBM DBM.addDiff
  have hrow : (encodeFramedList ((List.finRange k).map fun s =>
      encZ (if i = i ∧ s = j then min (M.diffHi i s) c else M.diffHi i s))).length ≤
      (encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi i s))).length + (frame (encZ c)).length := by
    have hstep : ∀ (L : List (Fin k)), L.Nodup →
        (encodeFramedList (L.map fun s => encZ (if i = i ∧ s = j then min (M.diffHi i s) c else M.diffHi i s))).length ≤
          (encodeFramedList (L.map fun s => encZ (M.diffHi i s))).length + (frame (encZ c)).length := by
      intro L hnd
      induction L with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        by_cases haj : a = j
        · subst haj; simp only [true_and, ↓reduceIte]
          have hrest : (as.map fun s => encZ (if s = a then min (M.diffHi i s) c else M.diffHi i s)) =
              as.map fun s => encZ (M.diffHi i s) := by
            apply List.map_congr_left; intro s hs
            have hne : s ≠ a := fun h => hnd.1 (h ▸ hs)
            simp [hne]
          rw [hrest]
          have hm := frame_encZ_min_le (M.diffHi i a) c
          omega
        · simp only [true_and, haj, ↓reduceIte]
          have h2 := ih hnd.2
          simp only [true_and] at h2
          omega
    exact hstep (List.finRange k) (List.nodup_finRange k)
  have hmat : (encodeFramedList ((List.finRange k).map fun r =>
      encodeFramedList ((List.finRange k).map fun s =>
        encZ (if r = i ∧ s = j then min (M.diffHi r s) c else M.diffHi r s)))).length ≤
      3 * (encodeFramedList ((List.finRange k).map fun r =>
        encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi r s)))).length +
      3 * (frame (encZ c)).length + 4 := by
    have hstep : ∀ (L : List (Fin k)), L.Nodup →
        (encodeFramedList (L.map fun r =>
          encodeFramedList ((List.finRange k).map fun s =>
            encZ (if r = i ∧ s = j then min (M.diffHi r s) c else M.diffHi r s)))).length ≤
          3 * (encodeFramedList (L.map fun r =>
            encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi r s)))).length +
          3 * (frame (encZ c)).length + 4 := by
      intro L hnd
      induction L with
      | nil => simp [encodeFramedList]
      | cons a as ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        by_cases hai : a = i
        · subst hai
          have hrest : (as.map fun r => encodeFramedList ((List.finRange k).map fun s =>
              encZ (if r = a ∧ s = j then min (M.diffHi r s) c else M.diffHi r s))) =
              as.map fun r => encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi r s)) := by
            apply List.map_congr_left; intro r hr
            have hne : r ≠ a := fun h => hnd.1 (h ▸ hr)
            congr 1; apply List.map_congr_left; intro s _; simp [hne]
          rw [hrest]
          have hfr := frame_length_le (encodeFramedList ((List.finRange k).map fun s =>
            encZ (if a = a ∧ s = j then min (M.diffHi a s) c else M.diffHi a s)))
          have hle : (encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi a s))).length ≤
              (frame (encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi a s)))).length := by
            rw [frame_eq, List.length_append]; omega
          omega
        · have ha_eq : (encodeFramedList ((List.finRange k).map fun s =>
              encZ (if a = i ∧ s = j then min (M.diffHi a s) c else M.diffHi a s))) =
              encodeFramedList ((List.finRange k).map fun s => encZ (M.diffHi a s)) := by
            congr 1; apply List.map_congr_left; intro s _; simp [hai]
          rw [ha_eq]
          have h2 := ih hnd.2
          omega
    exact hstep (List.finRange k) (List.nodup_finRange k)
  simp only [pack3, pack2, List.length_append]
  have hfr_c := frame_length_le (encZ c)
  omega

theorem encodeDBM_inter_length_le {k : ℕ} (M1 M2 : DBM k) :
    (encodeDBM (dbmInter M1 M2)).length ≤
      3 * (encodeDBM M1).length + 3 * (encodeDBM M2).length + 12 * k + 12 := by
  unfold encodeDBM dbmInter
  have hlo : (encodeFramedList ((List.finRange k).map fun i => encZ (max (M1.lo i) (M2.lo i)))).length ≤
      (encodeFramedList ((List.finRange k).map fun i => encZ (M1.lo i))).length +
      (encodeFramedList ((List.finRange k).map fun i => encZ (M2.lo i))).length :=
    encodeFramedList_map_add_le _ _ _ _ fun i _ => frame_encZ_max_le (M1.lo i) (M2.lo i)
  have hhi : (encodeFramedList ((List.finRange k).map fun i => encZ (min (M1.hi i) (M2.hi i)))).length ≤
      (encodeFramedList ((List.finRange k).map fun i => encZ (M1.hi i))).length +
      (encodeFramedList ((List.finRange k).map fun i => encZ (M2.hi i))).length :=
    encodeFramedList_map_add_le _ _ _ _ fun i _ => frame_encZ_min_le (M1.hi i) (M2.hi i)
  have hdiff : (encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (min (M1.diffHi i j) (M2.diffHi i j))))).length ≤
      3 * (encodeFramedList ((List.finRange k).map fun i =>
        encodeFramedList ((List.finRange k).map fun j => encZ (M1.diffHi i j)))).length +
      3 * (encodeFramedList ((List.finRange k).map fun i =>
        encodeFramedList ((List.finRange k).map fun j => encZ (M2.diffHi i j)))).length + 4 * k := by
    have hstep : ∀ (L : List (Fin k)),
        (encodeFramedList (L.map fun i =>
          encodeFramedList ((List.finRange k).map fun j => encZ (min (M1.diffHi i j) (M2.diffHi i j))))).length ≤
          3 * (encodeFramedList (L.map fun i =>
            encodeFramedList ((List.finRange k).map fun j => encZ (M1.diffHi i j)))).length +
          3 * (encodeFramedList (L.map fun i =>
            encodeFramedList ((List.finRange k).map fun j => encZ (M2.diffHi i j)))).length + 4 * L.length := by
      intro L
      induction L with
      | nil => simp [encodeFramedList]
      | cons i is ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
        have hr := encodeFramedList_map_add_le (List.finRange k)
          (fun j => encZ (min (M1.diffHi i j) (M2.diffHi i j)))
          (fun j => encZ (M1.diffHi i j))
          (fun j => encZ (M2.diffHi i j))
          (fun j _ => frame_encZ_min_le (M1.diffHi i j) (M2.diffHi i j))
        have hfr := frame_length_le (encodeFramedList ((List.finRange k).map fun j =>
          encZ (min (M1.diffHi i j) (M2.diffHi i j))))
        have h1 : (encodeFramedList ((List.finRange k).map fun j => encZ (M1.diffHi i j))).length ≤
            (frame (encodeFramedList ((List.finRange k).map fun j => encZ (M1.diffHi i j)))).length := by
          rw [frame_eq, List.length_append]; omega
        have h2 : (encodeFramedList ((List.finRange k).map fun j => encZ (M2.diffHi i j))).length ≤
            (frame (encodeFramedList ((List.finRange k).map fun j => encZ (M2.diffHi i j)))).length := by
          rw [frame_eq, List.length_append]; omega
        omega
    simpa [List.length_finRange] using hstep (List.finRange k)
  simp only [pack3, pack2, List.length_append]
  have hfr_lo := frame_length_le (encodeFramedList ((List.finRange k).map fun i => encZ (max (M1.lo i) (M2.lo i))))
  have hfr_hi := frame_length_le (encodeFramedList ((List.finRange k).map fun i => encZ (min (M1.hi i) (M2.hi i))))
  have hlo1 : (encodeFramedList ((List.finRange k).map fun i => encZ (M1.lo i))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun i => encZ (M1.lo i)))).length := by
    rw [frame_eq, List.length_append]; omega
  have hlo2 : (encodeFramedList ((List.finRange k).map fun i => encZ (M2.lo i))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun i => encZ (M2.lo i)))).length := by
    rw [frame_eq, List.length_append]; omega
  have hhi1 : (encodeFramedList ((List.finRange k).map fun i => encZ (M1.hi i))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun i => encZ (M1.hi i)))).length := by
    rw [frame_eq, List.length_append]; omega
  have hhi2 : (encodeFramedList ((List.finRange k).map fun i => encZ (M2.hi i))).length ≤
      (frame (encodeFramedList ((List.finRange k).map fun i => encZ (M2.hi i)))).length := by
    rw [frame_eq, List.length_append]; omega
  omega

/-- Signed value `signValZ dir.2 * x[dir.1]` from encoded `dir` and `encX`. -/
def signedCoordValBits (encX encDir : List Bool) : List Bool :=
  let xv := framedNth encX (fstBits encDir)
  bitIf (sndBits encDir) xv (intNegBits xv)

theorem BitPoly.signedCoordValBits {m : ℕ} {encX encDir : (Fin m → List Bool) → List Bool}
    (hX : BitPoly encX) (hD : BitPoly encDir) :
    BitPoly (fun v => BitPolyFearnleyState.signedCoordValBits (encX v) (encDir v)) :=
  BitPoly.bitIf (BitPoly.sndBits hD)
    (BitPoly.framedNth hX (BitPoly.fstBits hD))
    (BitPoly.intNegBits (BitPoly.framedNth hX (BitPoly.fstBits hD)))

theorem signedCoordValBits_eq {d : ℕ} (x : Fin d → ℕ) (sc : SignedCoord d) :
    signedCoordValBits (encodeVecNat x) (encodeSignedCoord sc) =
      encZ (signValZ sc.2 * (x sc.1 : ℤ)) := by
  rcases sc with ⟨⟨i, hi⟩, b⟩
  unfold signedCoordValBits encodeVecNat encodeSignedCoord
  rw [fstBits_pack2, sndBits_pack2]
  rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length, hi])]
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, unaryConst_length]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bitIf, intNegBits_eq, signValZ]
    unfold encZ; congr 1; ring
  · simp only [↓reduceIte, bitIf, signValZ]
    unfold encZ; congr 1; ring

def updateZDefBucketBits (b : List Bool) : List Bool :=
  pack2 (fstBits b) (framedFilterBits (fun c => dbmIsNonEmptyBits 4 (p3_1 c)) (sndBits b))

theorem BitPoly.updateZDefBucketBits {m : ℕ} {b : (Fin m → List Bool) → List Bool} (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.updateZDefBucketBits (b v)) :=
  (BitPoly.pack2 (BitPoly.fstBits hb)
    (BitPoly.framedFilterBits (BitPoly.dbmIsNonEmptyBits 4 (BitPoly.p3_1 (BitPoly.proj 0)))
      (BitPoly.sndBits hb))).of_eq fun _ => rfl

def splitZThreshCellBits (cut cut1 zAnc encCell : List Bool) : List Bool :=
  let M := p3_1 encCell
  let w := p3_2 encCell
  let c1 := pack3 (dbmAddHiBits 5 (Fin.last 4) M cut) w (false :: encZ 1)
  let c2 := pack3 (dbmAddLoBits 5 (Fin.last 4) M cut1) w (true :: zAnc)
  encodeFramedList [c1, c2]

theorem BitPoly.splitZThreshCellBits {m : ℕ}
    {cut cut1 zAnc encC : (Fin m → List Bool) → List Bool}
    (hcut : BitPoly cut) (hcut1 : BitPoly cut1) (hz : BitPoly zAnc) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.splitZThreshCellBits (cut v) (cut1 v) (zAnc v) (encC v)) :=
  (BitPoly.encodeFramedList_list [_, _] (by
    intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact BitPoly.pack3 (BitPoly.dbmAddHiBits 5 (Fin.last 4) (BitPoly.p3_1 hC) hcut)
        (BitPoly.p3_2 hC) (BitPoly.const _)
    · exact BitPoly.pack3 (BitPoly.dbmAddLoBits 5 (Fin.last 4) (BitPoly.p3_1 hC) hcut1)
        (BitPoly.p3_2 hC) (BitPoly.cons true hz))).of_eq fun _ => rfl

def updateZDynBucketBits (j_u encX b : List Bool) : List Bool :=
  let dep := p3_1 b
  let d5 := p3_2 b
  let cells := p3_3 b
  let dir5 := sndBits d5
  let zAnc := signedCoordValBits encX dir5
  let cut := intFloorDivPosBits (intAddBits (encZ 1) zAnc) (natToBin 2)
  let cut1 := intAddBits cut (encZ 1)
  let bExp := pad1024 (mulUnary (cells ++ unaryConst 1) (pad1024 (encX ++ unaryConst 1)))
  let expanded := framedFlatMapBits bExp (fun c => splitZThreshCellBits cut cut1 zAnc c) cells
  let chosen := bitIf (unaryEqBits dep j_u) expanded cells
  pack3 dep d5 (framedFilterBits (fun c => dbmIsNonEmptyBits 5 (p3_1 c)) chosen)

theorem BitPoly.updateZDynBucketBits {m : ℕ}
    {j_u encX b : (Fin m → List Bool) → List Bool}
    (hj : BitPoly j_u) (hX : BitPoly encX) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.updateZDynBucketBits (j_u v) (encX v) (b v)) := by
  have hdep := BitPoly.p3_1 hb
  have hd5 := BitPoly.p3_2 hb
  have hcells := BitPoly.p3_3 hb
  have hz := BitPoly.signedCoordValBits hX (BitPoly.sndBits hd5)
  have hcut := BitPoly.intFloorDivPosBits (BitPoly.intAddBits (BitPoly.const (encZ 1)) hz) (BitPoly.const (natToBin 2))
  have hcut1 := BitPoly.intAddBits hcut (BitPoly.const (encZ 1))
  have hbExp := BitPoly.pad1024 (BitPoly.mulUnary
    (BitPoly.append hcells (BitPoly.const (unaryConst 1)))
    (BitPoly.pad1024 (BitPoly.append hX (BitPoly.const (unaryConst 1)))))
  have hcut' : BitPoly (fun w : Fin (m + 1) → List Bool =>
      intFloorDivPosBits (intAddBits (encZ 1) (BitPolyFearnleyState.signedCoordValBits (encX (Fin.tail w)) (sndBits (p3_2 (b (Fin.tail w)))))) (natToBin 2)) :=
    BitPoly.comp hcut (fun i => BitPoly.proj i.succ)
  have hcut1' : BitPoly (fun w : Fin (m + 1) → List Bool =>
      intAddBits (intFloorDivPosBits (intAddBits (encZ 1) (BitPolyFearnleyState.signedCoordValBits (encX (Fin.tail w)) (sndBits (p3_2 (b (Fin.tail w)))))) (natToBin 2)) (encZ 1)) :=
    BitPoly.comp hcut1 (fun i => BitPoly.proj i.succ)
  have hz' : BitPoly (fun w : Fin (m + 1) → List Bool =>
      BitPolyFearnleyState.signedCoordValBits (encX (Fin.tail w)) (sndBits (p3_2 (b (Fin.tail w))))) :=
    BitPoly.comp hz (fun i => BitPoly.proj i.succ)
  have hexp := BitPoly.framedFlatMapBits hbExp
    (BitPoly.splitZThreshCellBits hcut' hcut1' hz' (BitPoly.proj 0)) hcells
  have hchosen := BitPoly.bitIf (BitPoly.unaryEqBits hdep hj) hexp hcells
  have hfilt := BitPoly.framedFilterBits
    (BitPoly.dbmIsNonEmptyBits 5 (BitPoly.p3_1 (BitPoly.proj 0))) hchosen
  exact (BitPoly.pack3 hdep hd5 hfilt).of_eq fun _ => rfl

/-- `BitPoly` threshold update + pruning of `ZCompressedState`. -/
def updateZThresholdsPrunedBits (j_u encX encSt : List Bool) : List Bool :=
  let defBuckets := fstBits encSt
  let dynBuckets := sndBits encSt
  let defOut := framedMapBits (pad1024 defBuckets) updateZDefBucketBits defBuckets
  let bDyn := pad1024 (mulUnary (dynBuckets ++ unaryConst 1) (pad1024 (encX ++ unaryConst 1)))
  let dynOut := framedMapBits bDyn (fun b => updateZDynBucketBits j_u encX b) dynBuckets
  pack2 defOut dynOut

theorem BitPoly.updateZThresholdsPrunedBits {m : ℕ}
    {j_u encX encSt : (Fin m → List Bool) → List Bool}
    (hj : BitPoly j_u) (hX : BitPoly encX) (hSt : BitPoly encSt) :
    BitPoly (fun v => BitPolyFearnleyState.updateZThresholdsPrunedBits (j_u v) (encX v) (encSt v)) := by
  have hdef := BitPoly.fstBits hSt
  have hdyn := BitPoly.sndBits hSt
  have hdefOut := BitPoly.framedMapBits (BitPoly.pad1024 hdef)
    (BitPoly.updateZDefBucketBits (BitPoly.proj 0)) hdef
  have hbDyn := BitPoly.pad1024 (BitPoly.mulUnary
    (BitPoly.append hdyn (BitPoly.const (unaryConst 1)))
    (BitPoly.pad1024 (BitPoly.append hX (BitPoly.const (unaryConst 1)))))
  have hj1 : BitPoly (fun w : Fin (m + 1) → List Bool => j_u (Fin.tail w)) :=
    BitPoly.comp hj (fun i => BitPoly.proj i.succ)
  have hX1 : BitPoly (fun w : Fin (m + 1) → List Bool => encX (Fin.tail w)) :=
    BitPoly.comp hX (fun i => BitPoly.proj i.succ)
  have hdynOut := BitPoly.framedMapBits hbDyn
    (BitPoly.updateZDynBucketBits hj1 hX1 (BitPoly.proj 0)) hdyn
  exact (BitPoly.pack2 hdefOut hdynOut).of_eq fun _ => rfl

private theorem encZ_vecNat_entry_le {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    (encZ (x i : ℤ)).length ≤ (encodeVecNat x).length := by
  unfold encodeVecNat
  have hmem : encZ (x i : ℤ) ∈ (List.finRange d).map (fun r => encZ (x r : ℤ)) :=
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have haux : ∀ (L : List (List Bool)) (y : List Bool), y ∈ L → y.length ≤ (encodeFramedList L).length := by
    intro L y hy
    induction L with
    | nil => cases hy
    | cons a as ih =>
      simp only [encodeFramedList_cons, List.length_append]
      rcases List.mem_cons.mp hy with rfl | hmem'
      · have : y.length ≤ (frame y).length := by rw [frame_eq, List.length_append]; omega
        omega
      · have := ih hmem'; omega
  exact haux _ _ hmem

private theorem splitZThreshCell_length_le {d : ℕ} (x : Fin d → ℕ) (dir5 : SignedCoord d) (c : ZDynamicCell) :
    let zAnc := signValZ dir5.2 * (x dir5.1 : ℤ)
    let cut := (1 + zAnc) / 2
    (encodeFramedList [
      encodeZDynamicCell { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
      encodeZDynamicCell { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc }
    ]).length ≤ 54 * (encodeZDynamicCell c).length + 1300 * ((encodeVecNat x).length + 1) := by
  intro zAnc cut
  have hxz : (encZ zAnc).length ≤ (encodeVecNat x).length := by
    have h := encZ_vecNat_entry_le x dir5.1
    cases hsig : dir5.2
    · have hz : zAnc = -(x dir5.1 : ℤ) := by simp [zAnc, hsig, signValZ]
      rw [hz, encZ_length_neg_eq]; exact h
    · have hz : zAnc = (x dir5.1 : ℤ) := by simp [zAnc, hsig, signValZ]
      rw [hz]; exact h
  have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
  have hcut : (encZ cut).length ≤ (encodeVecNat x).length + 4 := by
    have hadd := encZ_length_add_le 1 zAnc
    have hdiv := encZ_length_div_pos_le (1 + zAnc) (d := 2) (by norm_num); norm_cast at hdiv
    change (encZ ((1 + zAnc) / 2)).length ≤ _
    omega
  have hcut1 : (encZ (cut + 1)).length ≤ (encodeVecNat x).length + 7 := by
    have := encZ_length_add_le cut 1; omega
  have hhi := encodeDBM_addHi_length_le c.dbm (Fin.last 4) cut
  have hlo := encodeDBM_addLo_length_le c.dbm (Fin.last 4) (cut + 1)
  simp only [encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil]
  have hfr1 := frame_length_le (encodeZDynamicCell { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 })
  have hfr2 := frame_length_le (encodeZDynamicCell { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc })
  have hp1 := pack3_length_le (encodeDBM (c.dbm.addHi (Fin.last 4) cut)) (encZ c.wInt) (false :: encZ 1)
  have hp2 := pack3_length_le (encodeDBM (c.dbm.addLo (Fin.last 4) (cut + 1))) (encZ c.wInt) (true :: encZ zAnc)
  have hc_parts : (encodeDBM c.dbm).length + (encZ c.wInt).length ≤ (encodeZDynamicCell c).length := by
    unfold encodeZDynamicCell pack3 pack2
    simp only [List.length_append]
    have a1 : (encodeDBM c.dbm).length ≤ (frame (encodeDBM c.dbm)).length := by rw [frame_eq, List.length_append]; omega
    have a2 : (encZ c.wInt).length ≤ (frame (encZ c.wInt)).length := by rw [frame_eq, List.length_append]; omega
    omega
  simp only [encodeZDynamicCell, encodeRegime] at hfr1 hfr2 hc_parts ⊢
  simp only [List.length_cons] at hp1 hp2
  omega

theorem updateZThresholdsPrunedBits_eq {N d D : ℕ}
    (j : ℕ) (x : Fin d → ℕ) (zst : ZCompressedState N d D) :
    updateZThresholdsPrunedBits (unaryConst j) (encodeVecNat x) (encodeZState zst) =
      encodeZState (updateZThresholdsPruned j x zst) := by
  unfold updateZThresholdsPrunedBits encodeZState updateZThresholdsPruned
  dsimp only
  rw [fstBits_pack2, sndBits_pack2]
  have hdefBucket : ∀ dirs,
      updateZDefBucketBits
        (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))) =
      pack2 (encodeDirs4 dirs)
        (encodeFramedList (((zst.defaultCells dirs).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)) := by
    intro dirs
    unfold updateZDefBucketBits
    rw [fstBits_pack2, sndBits_pack2]
    congr 1
    exact framedFilterBits_map_eq encodeZDefaultCell _ (fun c => c.dbm.isNonEmpty) _ fun c _ => by
      simp only [encodeZDefaultCell, p3_1_pack3, dbmIsNonEmptyBits_eq]
  have hdynBucket : ∀ (dep : Fin D) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d),
      updateZDynBucketBits (unaryConst j) (encodeVecNat x)
        (pack3 (unaryConst dep.val) (encodeDirs5 dirs dir5)
          (encodeFramedList ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell))) =
      pack3 (unaryConst dep.val) (encodeDirs5 dirs dir5)
        (encodeFramedList ((((if dep.val = j then
          (zst.dynamicCells dep dirs dir5).flatMap fun c =>
            let zAnc := signValZ dir5.2 * (x dir5.1 : ℤ)
            let cut := (1 + zAnc) / 2
            [ { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
              { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ]
          else zst.dynamicCells dep dirs dir5).filter fun c => c.dbm.isNonEmpty)).map encodeZDynamicCell)) := by
    intro dep dirs dir5
    unfold updateZDynBucketBits
    dsimp only
    rw [p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeDirs5, sndBits_pack2, signedCoordValBits_eq,
        intAddBits_eq, intFloorDivPosBits_eq (1 + signValZ dir5.2 * (x dir5.1 : ℤ)) 2 (by norm_num),
        intAddBits_eq, unaryEqBits_eq, unaryConst_length, unaryConst_length]
    simp only [Nat.cast_ofNat]
    set zAnc := signValZ dir5.2 * (x dir5.1 : ℤ)
    set cut := (1 + zAnc) / 2
    have hexp : framedFlatMapBits
        (pad1024 (mulUnary (encodeFramedList ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell) ++ unaryConst 1)
          (pad1024 (encodeVecNat x ++ unaryConst 1))))
        (fun c => splitZThreshCellBits (encZ cut) (encZ (cut + 1)) (encZ zAnc) c)
        (encodeFramedList ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell)) =
      encodeFramedList (((zst.dynamicCells dep dirs dir5).flatMap fun c =>
        [ { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
          { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ]).map
        encodeZDynamicCell) := by
      set fl : List Bool → List (List Bool) := fun y =>
        [ pack3 (dbmAddHiBits 5 (Fin.last 4) (p3_1 y) (encZ cut)) (p3_2 y) (false :: encZ 1),
          pack3 (dbmAddLoBits 5 (Fin.last 4) (p3_1 y) (encZ (cut + 1))) (p3_2 y) (true :: encZ zAnc) ]
      rw [framedFlatMapBits_eq (fl := fl) (fun y _ => by unfold splitZThreshCellBits; rfl)]
      · congr 1; rw [List.map_flatMap, List.flatMap_map]
        apply List.flatMap_congr; intro c _
        simp only [fl, encodeZDynamicCell, p3_1_pack3, p3_2_pack3, dbmAddHiBits_eq, dbmAddLoBits_eq,
          List.map_cons, List.map_nil, encodeRegime]
      · have hfl_len : ∀ y ∈ (zst.dynamicCells dep dirs dir5).map encodeZDynamicCell,
            (encodeFramedList (fl y)).length ≤ 54 * y.length + 1300 * ((encodeVecNat x).length + 1) := by
          intro y hy; rcases List.mem_map.mp hy with ⟨c, _, rfl⟩
          have heq_fl : fl (encodeZDynamicCell c) =
              [ encodeZDynamicCell { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
                encodeZDynamicCell { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ] := by
            simp only [fl, encodeZDynamicCell, p3_1_pack3, p3_2_pack3, dbmAddHiBits_eq, dbmAddLoBits_eq, encodeRegime]
          rw [heq_fl]
          exact splitZThreshCell_length_le x dir5 c
        have hm := encodeFramedList_flatMap_length_le_linear hfl_len
        simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
        nlinarith
    change pack3 _ _ (framedFilterBits _ (bitIf _ (framedFlatMapBits _ (fun c => splitZThreshCellBits (encZ cut) (encZ (cut + 1)) (encZ zAnc) c) _) _)) = _
    rw [hexp]
    congr 1
    by_cases hdep : dep.val = j
    · simp only [hdep, ↓reduceIte, bitIf]
      exact framedFilterBits_map_eq encodeZDynamicCell _ (fun c => c.dbm.isNonEmpty) _ fun c _ => by
        simp only [encodeZDynamicCell, p3_1_pack3, dbmIsNonEmptyBits_eq]
    · simp only [hdep, ↓reduceIte, bitIf]
      exact framedFilterBits_map_eq encodeZDynamicCell _ (fun c => c.dbm.isNonEmpty) _ fun c _ => by
        simp only [encodeZDynamicCell, p3_1_pack3, dbmIsNonEmptyBits_eq]
  congr 1
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro dirs _
      simp only [Function.comp_apply, hdefBucket dirs]
    · have hf : ∀ y ∈ (allDirs4 d).map (fun dirs =>
          pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))),
          (updateZDefBucketBits y).length ≤ 1 * y.length + 0 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨dirs, _, rfl⟩
        rw [hdefBucket dirs]
        have hsub := encodeFramedList_length_mono_sublist
          (List.Sublist.map encodeZDefaultCell (List.filter_sublist (l := zst.defaultCells dirs) (p := fun c => c.dbm.isNonEmpty)))
        simp only [pack2, List.length_append]; omega
      have hm := encodeFramedList_map_length_le_linear hf
      rw [pad1024_length]; omega
  · rw [framedMapBits_eq]
    · congr 1; rw [List.map_map]; apply List.map_congr_left; intro k _
      simp only [Function.comp_apply, hdynBucket k.1 k.2.1 k.2.2]
    · have hf : ∀ y ∈ (allDynKeys d D).map (fun k =>
          pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
            (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))),
          (updateZDynBucketBits (unaryConst j) (encodeVecNat x) y).length ≤
            1400 * ((encodeVecNat x).length + 1) * y.length + 0 := by
        intro y hy; rcases List.mem_map.mp hy with ⟨⟨dep, dirs, dir5⟩, _, rfl⟩
        rw [hdynBucket dep dirs dir5]
        set zAnc := signValZ dir5.2 * (x dir5.1 : ℤ)
        set cut := (1 + zAnc) / 2
        have hsub : (encodeFramedList ((((if dep.val = j then
            (zst.dynamicCells dep dirs dir5).flatMap fun c =>
              [ { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
                { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ]
            else zst.dynamicCells dep dirs dir5).filter fun c => c.dbm.isNonEmpty)).map encodeZDynamicCell)).length ≤
            (54 + 1300 * ((encodeVecNat x).length + 1)) *
              (encodeFramedList ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell)).length := by
          refine Nat.le_trans (encodeFramedList_length_mono_sublist
            (List.Sublist.map encodeZDynamicCell List.filter_sublist)) ?_
          by_cases hdep : dep.val = j
          · simp only [hdep, ↓reduceIte]
            have hfl_eq : ((zst.dynamicCells dep dirs dir5).flatMap fun c =>
                [ { dbm := c.dbm.addHi (Fin.last 4) cut, wInt := c.wInt, regime := .constTau 1 },
                  { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), wInt := c.wInt, regime := .dynTau zAnc } ]).map encodeZDynamicCell =
                ((zst.dynamicCells dep dirs dir5).map encodeZDynamicCell).flatMap fun y =>
                  [ pack3 (dbmAddHiBits 5 (Fin.last 4) (p3_1 y) (encZ cut)) (p3_2 y) (false :: encZ 1),
                    pack3 (dbmAddLoBits 5 (Fin.last 4) (p3_1 y) (encZ (cut + 1))) (p3_2 y) (true :: encZ zAnc) ] := by
              rw [List.map_flatMap, List.flatMap_map]
              apply List.flatMap_congr; intro c _
              simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, dbmAddHiBits_eq, dbmAddLoBits_eq,
                List.map_cons, List.map_nil, encodeRegime]
            rw [hfl_eq]
            apply encodeFramedList_flatMap_length_le_linear
            intro z hz; rcases List.mem_map.mp hz with ⟨c, _, rfl⟩
            simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, dbmAddHiBits_eq, dbmAddLoBits_eq]
            exact splitZThreshCell_length_le x dir5 c
          · simp only [hdep, ↓reduceIte]; nlinarith
        simp only [pack3, pack2, List.length_append]
        nlinarith
      have hm := encodeFramedList_map_length_le_linear hf
      simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
      nlinarith


/-! ### 4d. `roundZUpdatePrunedBits` -/

/-- `BitPoly` generous bilinear pad: length `≥ 10^12 * (a.length + 1) * (b.length + 1)`. -/
def padGiga2 (a b : List Bool) : List Bool :=
  pad1024 (pad1024 (mulUnary (pad1024 (a ++ unaryConst 1)) (pad1024 (b ++ unaryConst 1))))

theorem BitPoly.padGiga2 {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.padGiga2 (a v) (b v)) :=
  BitPoly.pad1024 (BitPoly.pad1024 (BitPoly.mulUnary
    (BitPoly.pad1024 (BitPoly.append ha (BitPoly.const (unaryConst 1))))
    (BitPoly.pad1024 (BitPoly.append hb (BitPoly.const (unaryConst 1))))))

theorem padGiga2_length_ge (a b : List Bool) :
    1000000000000 * (a.length + 1) * (b.length + 1) ≤ (padGiga2 a b).length := by
  unfold padGiga2
  simp only [pad1024_length, mulUnary_length, List.length_append, unaryConst_length]
  nlinarith

/-- Parity test: `[true]` iff `z % 2 = 0`. -/
def isEvenIntBits (encZVal : List Bool) : List Bool :=
  intEqBits (intSubBits encZVal (intMulBits (encZ 2) (intFloorDivPosBits encZVal (natToBin 2)))) (encZ 0)

theorem BitPoly.isEvenIntBits {m : ℕ} {z : (Fin m → List Bool) → List Bool} (hz : BitPoly z) :
    BitPoly (fun v => BitPolyFearnleyState.isEvenIntBits (z v)) :=
  BitPoly.intEqBits
    (BitPoly.intSubBits hz (BitPoly.intMulBits (BitPoly.const (encZ 2))
      (BitPoly.intFloorDivPosBits hz (BitPoly.const (natToBin 2)))))
    (BitPoly.const (encZ 0))

theorem isEvenIntBits_eq (z : ℤ) :
    isEvenIntBits (encZ z) = if z % 2 = 0 then [true] else [] := by
  unfold isEvenIntBits
  rw [intFloorDivPosBits_eq z 2 (by norm_num)]
  simp only [Nat.cast_ofNat]
  rw [intMulBits_eq, intSubBits_eq, intEqBits_eq]
  have hmod : (z - 2 * (z / 2) = 0) ↔ (z % 2 = 0) := by omega
  by_cases h : z % 2 = 0
  · simp [h, hmod.mpr h]
  · simp [h, mt hmod.mp h]

/-- Boolean equality on `[true]` / `[]` bitstrings. -/
def boolEqBits (a b : List Bool) : List Bool :=
  bitIf a b (bitIf b [] [true])

theorem BitPoly.boolEqBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleyState.boolEqBits (a v) (b v)) :=
  BitPoly.bitIf ha hb (BitPoly.bitIf hb (BitPoly.nil (m := m)) (BitPoly.const [true]))

theorem boolEqBits_eq (a b : Bool) :
    boolEqBits (if a then [true] else []) (if b then [true] else []) =
      if a = b then [true] else [] := by
  cases a <;> cases b <;> simp [boolEqBits, bitIf]

/-- `BitPoly` exact `scalePayoffZ`: `(16383 * wInt * pay16) / 262144`. -/
def scalePayoffZBits (encW encP16 : List Bool) : List Bool :=
  intFloorDivPosBits (intMulBits (intMulBits (encZ 16383) encW) encP16) (natToBin 262144)

theorem BitPoly.scalePayoffZBits {m : ℕ} {w p16 : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hp : BitPoly p16) :
    BitPoly (fun v => BitPolyFearnleyState.scalePayoffZBits (w v) (p16 v)) :=
  BitPoly.intFloorDivPosBits
    (BitPoly.intMulBits (BitPoly.intMulBits (BitPoly.const (encZ 16383)) hw) hp)
    (BitPoly.const (natToBin 262144))

theorem scalePayoffZBits_eq (w p16 : ℤ) :
    scalePayoffZBits (encZ w) (encZ p16) = encZ (scalePayoffZ w p16) := by
  unfold scalePayoffZBits scalePayoffZ
  rw [intMulBits_eq, intMulBits_eq, intFloorDivPosBits_eq _ 262144 (by norm_num)]
  simp only [Nat.cast_ofNat]

/-- `BitPoly` `maskAllAgreeZ` for a fixed constant `mask : ℕ`. -/
def maskAllAgreeBits (encDirs4 encV : List Bool) (mask : ℕ) : List Bool :=
  (List.finRange 4).foldl (fun acc m =>
    if inMask4Z mask m then
      let dir := framedNth encDirs4 (unaryConst m.val)
      let vm := framedNth encV (fstBits dir)
      boolAnd acc (boolEqBits vm (sndBits dir))
    else acc) [true]

theorem BitPoly.maskAllAgreeBits {m : ℕ} (mask : ℕ)
    {encD encV : (Fin m → List Bool) → List Bool} (hD : BitPoly encD) (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleyState.maskAllAgreeBits (encD v) (encV v) mask) := by
  unfold BitPolyFearnleyState.maskAllAgreeBits
  have hfold : ∀ (L : List (Fin 4)) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc r =>
        if inMask4Z mask r then
          let dir := framedNth (encD v) (unaryConst r.val)
          let vm := framedNth (encV v) (fstBits dir)
          boolAnd acc (BitPolyFearnleyState.boolEqBits vm (sndBits dir))
        else acc) (init v)) := by
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons r rs ih =>
      intro init hinit
      simp only [List.foldl_cons]
      by_cases hr : inMask4Z mask r = true
      · simp only [hr, ↓reduceIte]
        have hdir := BitPoly.framedNth hD (BitPoly.const (unaryConst r.val))
        have hvm := BitPoly.framedNth hV (BitPoly.fstBits hdir)
        exact ih _ (BitPoly.boolAnd hinit (BitPoly.boolEqBits hvm (BitPoly.sndBits hdir)))
      · simp only [hr, ↓reduceIte]
        exact ih _ hinit
  exact hfold (List.finRange 4) (fun _ => [true]) (BitPoly.const [true])

theorem maskAllAgreeBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (v' : Fin d → Sign) (mask : ℕ) :
    maskAllAgreeBits (encodeDirs4 dirs) (encodeVecSign v') mask =
      if maskAllAgreeZ dirs v' mask then [true] else [] := by
  unfold maskAllAgreeBits maskAllAgreeZ
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hv : ∀ (sc : SignedCoord d), framedNth (encodeVecSign v') (unaryConst sc.1.val) =
      if v' sc.1 then [true] else [] := by
    intro ⟨⟨i, hi⟩, b⟩; unfold encodeVecSign
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length, hi])]
    simp [unaryConst_length, Fin.cast_mk]
  have hfold : ∀ (L : List (Fin 4)) (b : Bool),
      L.foldl (fun acc r =>
        if inMask4Z mask r then
          let dir := framedNth (encodeDirs4 dirs) (unaryConst r.val)
          let vm := framedNth (encodeVecSign v') (fstBits dir)
          boolAnd acc (boolEqBits vm (sndBits dir))
        else acc) (if b then [true] else []) =
      if (b && L.all fun r => !inMask4Z mask r || decide (v' (dirs r).1 = (dirs r).2)) then [true] else [] := by
    intro L
    induction L with
    | nil => intro b; simp
    | cons r rs ih =>
      intro b
      simp only [List.foldl_cons, List.all_cons]
      by_cases hm : inMask4Z mask r = true
      · simp only [hm, ↓reduceIte, hdir r, encodeSignedCoord, fstBits_pack2, sndBits_pack2, hv (dirs r),
          boolEqBits_eq, Bool.not_true, Bool.false_or]
        have hstep : boolAnd (if b then [true] else []) (if v' (dirs r).1 = (dirs r).2 then [true] else []) =
            if (b && decide (v' (dirs r).1 = (dirs r).2)) then [true] else [] := by
          cases b <;> by_cases he : v' (dirs r).1 = (dirs r).2 <;> simp [boolAnd, he]
        rw [hstep, ih (b && decide (v' (dirs r).1 = (dirs r).2))]
        cases b <;> by_cases he : v' (dirs r).1 = (dirs r).2 <;> simp [he]
      · have hmf : inMask4Z mask r = false := Bool.eq_false_iff.mpr hm
        simp only [hmf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_or, Bool.and_true]
        exact ih b
  simpa using hfold (List.finRange 4) true

/-- `BitPoly` `restrictArgmaxMaskZ` for a fixed `k`, `emb`, and `mask`.
Returns `pack2 [true] (encodeDBM M)` for `some M` and `pack2 [] []` for `none`. -/
def restrictArgmaxMaskBits {k : ℕ} (emb : Fin 4 → Fin k) (mask : ℕ)
    (offsBits : Fin 4 → List Bool) (encM : List Bool) : List Bool :=
  let m0 := minMask4Z mask
  (List.finRange 4).foldl (fun acc m =>
    let ok := fstBits acc
    let cur := sndBits acc
    if m = m0 then acc
    else if inMask4Z mask m then
      let diff := intSubBits (offsBits m) (offsBits m0)
      let half := intFloorDivPosBits diff (natToBin 2)
      let cur' := dbmAddDiffBits k (emb m0) (emb m)
        (dbmAddDiffBits k (emb m) (emb m0) cur half) (intNegBits half)
      bitIf (boolAnd ok (isEvenIntBits diff)) (pack2 [true] cur') (pack2 [] [])
    else
      let diff1 := intSubBits (intSubBits (offsBits m) (offsBits m0)) (encZ 1)
      let half1 := intFloorDivPosBits diff1 (natToBin 2)
      let cur' := dbmAddDiffBits k (emb m) (emb m0) cur half1
      bitIf ok (pack2 [true] cur') (pack2 [] [])) (pack2 [true] encM)

theorem BitPoly.restrictArgmaxMaskBits {n k : ℕ} (emb : Fin 4 → Fin k) (mask : ℕ)
    {offsBits : Fin 4 → (Fin n → List Bool) → List Bool}
    {encM : (Fin n → List Bool) → List Bool}
    (hoffs : ∀ r, BitPoly (offsBits r)) (hM : BitPoly encM) :
    BitPoly (fun v => BitPolyFearnleyState.restrictArgmaxMaskBits emb mask (fun r => offsBits r v) (encM v)) := by
  unfold BitPolyFearnleyState.restrictArgmaxMaskBits
  set m0 := minMask4Z mask
  have hfold : ∀ (L : List (Fin 4)) (init : (Fin n → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc m =>
        let ok := fstBits acc
        let cur := sndBits acc
        if m = m0 then acc
        else if inMask4Z mask m then
          let diff := intSubBits (offsBits m v) (offsBits m0 v)
          let half := intFloorDivPosBits diff (natToBin 2)
          let cur' := dbmAddDiffBits k (emb m0) (emb m)
            (dbmAddDiffBits k (emb m) (emb m0) cur half) (intNegBits half)
          bitIf (boolAnd ok (BitPolyFearnleyState.isEvenIntBits diff)) (pack2 [true] cur') (pack2 [] [])
        else
          let diff1 := intSubBits (intSubBits (offsBits m v) (offsBits m0 v)) (encZ 1)
          let half1 := intFloorDivPosBits diff1 (natToBin 2)
          let cur' := dbmAddDiffBits k (emb m) (emb m0) cur half1
          bitIf ok (pack2 [true] cur') (pack2 [] [])) (init v)) := by
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons m ms ih =>
      intro init hinit
      simp only [List.foldl_cons]
      by_cases hm0 : m = m0
      · simp only [hm0, ↓reduceIte]; exact ih _ hinit
      · simp only [hm0, ↓reduceIte]
        by_cases hin : inMask4Z mask m = true
        · simp only [hin, ↓reduceIte]
          have hok := BitPoly.fstBits hinit
          have hcur := BitPoly.sndBits hinit
          have hdiff := BitPoly.intSubBits (hoffs m) (hoffs m0)
          have hhalf := BitPoly.intFloorDivPosBits hdiff (BitPoly.const (natToBin 2))
          have hcur' := BitPoly.dbmAddDiffBits k (emb m0) (emb m)
            (BitPoly.dbmAddDiffBits k (emb m) (emb m0) hcur hhalf) (BitPoly.intNegBits hhalf)
          exact ih _ (BitPoly.bitIf (BitPoly.boolAnd hok (BitPoly.isEvenIntBits hdiff))
            (BitPoly.pack2 (BitPoly.const [true]) hcur') (BitPoly.const (pack2 [] [])))
        · simp only [hin, ↓reduceIte]
          have hok := BitPoly.fstBits hinit
          have hcur := BitPoly.sndBits hinit
          have hdiff1 := BitPoly.intSubBits (BitPoly.intSubBits (hoffs m) (hoffs m0)) (BitPoly.const (encZ 1))
          have hhalf1 := BitPoly.intFloorDivPosBits hdiff1 (BitPoly.const (natToBin 2))
          have hcur' := BitPoly.dbmAddDiffBits k (emb m) (emb m0) hcur hhalf1
          exact ih _ (BitPoly.bitIf hok (BitPoly.pack2 (BitPoly.const [true]) hcur') (BitPoly.const (pack2 [] [])))
  exact hfold (List.finRange 4) (fun v => pack2 [true] (encM v)) (BitPoly.pack2 (BitPoly.const [true]) hM)

private theorem bitIf_true_cons (t a b : List Bool) : bitIf (true :: t) a b = a := rfl
private theorem bitIf_false_cons (t a b : List Bool) : bitIf (false :: t) a b = b := rfl
private theorem bitIf_nil (a b : List Bool) : bitIf [] a b = b := rfl
private theorem boolAnd_nil (b : List Bool) : boolAnd [] b = [] := rfl
private theorem boolAnd_true_true : boolAnd [true] [true] = [true] := rfl
private theorem boolAnd_true_nil : boolAnd [true] [] = [] := rfl

def encodeOptDBM {k : ℕ} : Option (DBM k) → List Bool
  | none => pack2 [] []
  | some M => pack2 [true] (encodeDBM M)

private theorem foldl_hom {α β γ : Type} (h : β → γ) (f : γ → α → γ) (g : β → α → β)
    (hstep : ∀ b a, f (h b) a = h (g b a)) (L : List α) (init : β) :
    L.foldl f (h init) = h (L.foldl g init) := by
  induction L generalizing init with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, hstep, ih]

theorem restrictArgmaxMaskBits_eq {k : ℕ} (emb : Fin 4 → Fin k) (c : Fin 4 → ℤ)
    (M : DBM k) (mask : ℕ) :
    restrictArgmaxMaskBits emb mask (fun r => encZ (c r)) (encodeDBM M) =
      encodeOptDBM (restrictArgmaxMaskZ emb c M mask) := by
  unfold restrictArgmaxMaskBits restrictArgmaxMaskZ
  set m0 := minMask4Z mask
  dsimp only
  change List.foldl _ (encodeOptDBM (some M)) _ = _
  apply foldl_hom encodeOptDBM
  intro acc m
  cases acc with
  | none =>
    simp only [encodeOptDBM, fstBits_pack2, sndBits_pack2, Option.bind_none]
    by_cases hm0 : m = m0
    · simp only [hm0, ↓reduceIte, encodeOptDBM]
    · simp only [hm0, ↓reduceIte]
      by_cases hin : inMask4Z mask m = true
      · simp only [hin, ↓reduceIte, boolAnd_nil, bitIf_nil, encodeOptDBM]
      · have hinf : inMask4Z mask m = false := Bool.eq_false_iff.mpr hin
        simp only [hinf, Bool.false_eq_true, ↓reduceIte, bitIf_nil, encodeOptDBM]
  | some cur =>
    simp only [encodeOptDBM, fstBits_pack2, sndBits_pack2, Option.bind_some]
    by_cases hm0 : m = m0
    · simp only [hm0, ↓reduceIte, encodeOptDBM]
    · simp only [hm0, ↓reduceIte]
      by_cases hin : inMask4Z mask m = true
      · simp only [hin, ↓reduceIte, intSubBits_eq]
        rw [intFloorDivPosBits_eq (c m - c m0) 2 (by norm_num), isEvenIntBits_eq]
        simp only [Nat.cast_ofNat, intNegBits_eq, dbmAddDiffBits_eq]
        by_cases hev : (c m - c m0) % 2 = 0
        · simp only [hev, ↓reduceIte, boolAnd_true_true, bitIf_true_cons, encodeOptDBM]
        · simp only [hev, ↓reduceIte, boolAnd_true_nil, bitIf_nil, encodeOptDBM]
      · have hinf : inMask4Z mask m = false := Bool.eq_false_iff.mpr hin
        simp only [hinf, Bool.false_eq_true, ↓reduceIte, intSubBits_eq]
        rw [intFloorDivPosBits_eq (c m - c m0 - 1) 2 (by norm_num)]
        simp only [Nat.cast_ofNat, dbmAddDiffBits_eq, bitIf_true_cons, encodeOptDBM]

/-- Single-mask branch of `splitZDefaultByPayoffBits`. -/
def splitZDefMaskBits (mask : ℕ) (encDirs4 encX encV encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordValBits encX (framedNth encDirs4 (unaryConst r.val))
  let optM := restrictArgmaxMaskBits id mask offs (p3_1 encCell)
  let M := sndBits optM
  let m0 := minMask4Z mask
  let agree := maskAllAgreeBits encDirs4 encV mask
  let w := p3_2 encCell
  let τ0 := p3_3 encCell
  let target := intAddBits (offs m0) τ0
  let half := intFloorDivPosBits target (natToBin 2)
  let half1 := intAddBits half (encZ 1)
  let halfLt := intFloorDivPosBits (intSubBits target (encZ 1)) (natToBin 2)
  let payGt16 := bitIf agree (encZ 17) (encZ 15)
  let payEq16 := bitIf agree (encZ 16) (encZ 15)
  let cellGt := pack3 (dbmAddLoBits 4 m0 M half1) (scalePayoffZBits w payGt16) τ0
  let cellEq := pack3 (dbmAddHiBits 4 m0 (dbmAddLoBits 4 m0 M half) half) (scalePayoffZBits w payEq16) τ0
  let cellLt := pack3 (dbmAddHiBits 4 m0 M halfLt) (scalePayoffZBits w (encZ 16)) τ0
  let res := frame cellGt ++ bitIf (isEvenIntBits target) (frame cellEq) [] ++ frame cellLt
  bitIf (fstBits optM) res []

theorem BitPoly.splitZDefMaskBits {m : ℕ} (mask : ℕ)
    {encD encX encV encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hX : BitPoly encX) (hV : BitPoly encV) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.splitZDefMaskBits mask (encD v) (encX v) (encV v) (encC v)) := by
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyState.signedCoordValBits (encX v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordValBits hX (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hopt := BitPoly.restrictArgmaxMaskBits id mask hoffs (BitPoly.p3_1 hC)
  have hM := BitPoly.sndBits hopt
  set m0 := minMask4Z mask
  have hagree := BitPoly.maskAllAgreeBits mask hD hV
  have hw := BitPoly.p3_2 hC
  have hτ := BitPoly.p3_3 hC
  have htarget := BitPoly.intAddBits (hoffs m0) hτ
  have hhalf := BitPoly.intFloorDivPosBits htarget (BitPoly.const (natToBin 2))
  have hhalf1 := BitPoly.intAddBits hhalf (BitPoly.const (encZ 1))
  have hhalfLt := BitPoly.intFloorDivPosBits (BitPoly.intSubBits htarget (BitPoly.const (encZ 1))) (BitPoly.const (natToBin 2))
  have hpGt := BitPoly.bitIf hagree (BitPoly.const (encZ 17)) (BitPoly.const (encZ 15))
  have hpEq := BitPoly.bitIf hagree (BitPoly.const (encZ 16)) (BitPoly.const (encZ 15))
  have hcGt := BitPoly.pack3 (BitPoly.dbmAddLoBits 4 m0 hM hhalf1) (BitPoly.scalePayoffZBits hw hpGt) hτ
  have hcEq := BitPoly.pack3 (BitPoly.dbmAddHiBits 4 m0 (BitPoly.dbmAddLoBits 4 m0 hM hhalf) hhalf)
    (BitPoly.scalePayoffZBits hw hpEq) hτ
  have hcLt := BitPoly.pack3 (BitPoly.dbmAddHiBits 4 m0 hM hhalfLt)
    (BitPoly.scalePayoffZBits hw (BitPoly.const (encZ 16))) hτ
  have hres := BitPoly.append (BitPoly.append (BitPoly.frame hcGt)
    (BitPoly.bitIf (BitPoly.isEvenIntBits htarget) (BitPoly.frame hcEq) (BitPoly.nil (m := m))))
    (BitPoly.frame hcLt)
  exact (BitPoly.bitIf (BitPoly.fstBits hopt) hres (BitPoly.nil (m := m))).of_eq fun _ => rfl

/-- Complete `BitPoly` `splitZDefaultByPayoff` (unrolled over the 15 masks). -/
def splitZDefaultByPayoffBits (encDirs4 encX encV encCell : List Bool) : List Bool :=
  nonEmptyMasks4Z.foldl (fun acc mask => acc ++ splitZDefMaskBits mask encDirs4 encX encV encCell) []

theorem BitPoly.splitZDefaultByPayoffBits {m : ℕ}
    {encD encX encV encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hX : BitPoly encX) (hV : BitPoly encV) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.splitZDefaultByPayoffBits (encD v) (encX v) (encV v) (encC v)) := by
  unfold BitPolyFearnleyState.splitZDefaultByPayoffBits
  have hfold : ∀ (L : List ℕ) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc mask =>
        acc ++ BitPolyFearnleyState.splitZDefMaskBits mask (encD v) (encX v) (encV v) (encC v)) (init v)) := by
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons mask ms ih =>
      intro init hinit
      simp only [List.foldl_cons]
      exact ih _ (BitPoly.append hinit (BitPoly.splitZDefMaskBits mask hD hX hV hC))
  exact hfold nonEmptyMasks4Z (fun _ => []) (BitPoly.nil (m := m))

theorem splitZDefaultByPayoffBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDefaultCell) :
    splitZDefaultByPayoffBits (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDefaultCell c) =
      encodeFramedList ((splitZDefaultByPayoff dirs x v' c).map encodeZDefaultCell) := by
  unfold splitZDefaultByPayoffBits splitZDefaultByPayoff
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hmask : ∀ mask : ℕ,
      splitZDefMaskBits mask (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDefaultCell c) =
      encodeFramedList ((match restrictArgmaxMaskZ id offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let target := offs m0 + c.τ0
          let payGt16 : ℤ := if agree then 17 else 15
          let cellGt : ZDefaultCell := { dbm := M.addLo m0 (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, τ0 := c.τ0 }
          let payEq16 : ℤ := if agree then 16 else 15
          let cellEq : List ZDefaultCell := if target % 2 = 0 then
            [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2), wInt := scalePayoffZ c.wInt payEq16, τ0 := c.τ0 }] else []
          let cellLt : ZDefaultCell := { dbm := M.addHi m0 ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, τ0 := c.τ0 }
          cellGt :: cellEq ++ [cellLt]).map encodeZDefaultCell) := by
    intro mask
    unfold splitZDefMaskBits
    dsimp only
    have hoffs : (fun r => signedCoordValBits (encodeVecNat x) (framedNth (encodeDirs4 dirs) (unaryConst r.val))) =
        (fun r => encZ (offs r)) := by
      funext r; rw [hdir r, signedCoordValBits_eq]
    rw [hoffs]
    simp only [encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, restrictArgmaxMaskBits_eq, maskAllAgreeBits_eq]
    cases hopt : restrictArgmaxMaskZ id offs c.dbm mask with
    | none => simp [encodeOptDBM, fstBits_pack2, bitIf, encodeFramedList]
    | some M =>
      simp only [encodeOptDBM, fstBits_pack2, sndBits_pack2, bitIf_true_cons, hdir, signedCoordValBits_eq,
        intAddBits_eq, intSubBits_eq]
      set m0 := minMask4Z mask
      set target := offs m0 + c.τ0
      rw [intFloorDivPosBits_eq target 2 (by norm_num),
          intFloorDivPosBits_eq (target - 1) 2 (by norm_num),
          isEvenIntBits_eq]
      simp only [Nat.cast_ofNat, intAddBits_eq]
      have hpg : bitIf (if maskAllAgreeZ dirs v' mask then [true] else []) (encZ 17) (encZ 15) =
          encZ (if maskAllAgreeZ dirs v' mask then 17 else 15) := by
        cases maskAllAgreeZ dirs v' mask <;> rfl
      have hpe : bitIf (if maskAllAgreeZ dirs v' mask then [true] else []) (encZ 16) (encZ 15) =
          encZ (if maskAllAgreeZ dirs v' mask then 16 else 15) := by
        cases maskAllAgreeZ dirs v' mask <;> rfl
      rw [hpg, hpe, scalePayoffZBits_eq, scalePayoffZBits_eq, scalePayoffZBits_eq,
          dbmAddLoBits_eq, dbmAddLoBits_eq, dbmAddHiBits_eq, dbmAddHiBits_eq]
      by_cases hpar : target % 2 = 0
      · simp only [hpar, ↓reduceIte, bitIf_true_cons, List.cons_append, List.nil_append, List.map_cons,
          List.map_nil, encodeFramedList, encodeZDefaultCell, List.append_nil, List.append_assoc]
      · simp only [hpar, ↓reduceIte, bitIf_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          encodeFramedList, encodeZDefaultCell, List.append_nil, List.append_assoc]
  have hfold : ∀ (L : List ℕ) (acc : List (List Bool)),
      L.foldl (fun a mask => a ++ splitZDefMaskBits mask (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDefaultCell c))
        (encodeFramedList acc) =
      encodeFramedList (acc ++ (L.flatMap fun mask =>
        match restrictArgmaxMaskZ id offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let target := offs m0 + c.τ0
          let payGt16 : ℤ := if agree then 17 else 15
          let cellGt : ZDefaultCell := { dbm := M.addLo m0 (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, τ0 := c.τ0 }
          let payEq16 : ℤ := if agree then 16 else 15
          let cellEq : List ZDefaultCell := if target % 2 = 0 then
            [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2), wInt := scalePayoffZ c.wInt payEq16, τ0 := c.τ0 }] else []
          let cellLt : ZDefaultCell := { dbm := M.addHi m0 ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, τ0 := c.τ0 }
          cellGt :: cellEq ++ [cellLt]).map encodeZDefaultCell) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons mask ms ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, List.map_append, hmask mask, ← encodeFramedList_append]
      rw [ih]; simp [List.append_assoc]
  have h0 := hfold nonEmptyMasks4Z []
  rw [encodeFramedList_nil, List.nil_append] at h0
  exact h0

/-- Single-mask branch of `splitZDynamicByPayoffBits`. -/
def splitZDynMaskBits (mask : ℕ) (encDirs4 encX encV encCell : List Bool) : List Bool :=
  let offs : Fin 4 → List Bool := fun r => signedCoordValBits encX (framedNth encDirs4 (unaryConst r.val))
  let optM := restrictArgmaxMaskBits Fin.castSucc mask offs (p3_1 encCell)
  let M := sndBits optM
  let m0 := minMask4Z mask
  let agree := maskAllAgreeBits encDirs4 encV mask
  let w := p3_2 encCell
  let reg := p3_3 encCell
  let regVal := reg.tail
  let payGt16 := bitIf agree (encZ 17) (encZ 15)
  let payEq16 := bitIf agree (encZ 16) (encZ 15)
  let wGt := scalePayoffZBits w payGt16
  let wEq := scalePayoffZBits w payEq16
  let wLt := scalePayoffZBits w (encZ 16)
  -- constTau branch
  let target := intAddBits (offs m0) regVal
  let halfC := intFloorDivPosBits target (natToBin 2)
  let halfC1 := intAddBits halfC (encZ 1)
  let halfCLt := intFloorDivPosBits (intSubBits target (encZ 1)) (natToBin 2)
  let cGtC := pack3 (dbmAddLoBits 5 m0.castSucc M halfC1) wGt reg
  let cEqC := pack3 (dbmAddHiBits 5 m0.castSucc (dbmAddLoBits 5 m0.castSucc M halfC) halfC) wEq reg
  let cLtC := pack3 (dbmAddHiBits 5 m0.castSucc M halfCLt) wLt reg
  let resC := frame cGtC ++ bitIf (isEvenIntBits target) (frame cEqC) [] ++ frame cLtC
  -- dynTau branch
  let diff := intSubBits (offs m0) regVal
  let halfD := intFloorDivPosBits diff (natToBin 2)
  let halfDGt := intFloorDivPosBits (intSubBits (intSubBits regVal (offs m0)) (encZ 1)) (natToBin 2)
  let halfDLt := intFloorDivPosBits (intSubBits diff (encZ 1)) (natToBin 2)
  let cGtD := pack3 (dbmAddDiffBits 5 (Fin.last 4) m0.castSucc M halfDGt) wGt reg
  let cEqD := pack3 (dbmAddDiffBits 5 (Fin.last 4) m0.castSucc
    (dbmAddDiffBits 5 m0.castSucc (Fin.last 4) M halfD) (intNegBits halfD)) wEq reg
  let cLtD := pack3 (dbmAddDiffBits 5 m0.castSucc (Fin.last 4) M halfDLt) wLt reg
  let resD := frame cGtD ++ bitIf (isEvenIntBits diff) (frame cEqD) [] ++ frame cLtD
  bitIf (fstBits optM) (bitIf reg resD resC) []

theorem BitPoly.splitZDynMaskBits {m : ℕ} (mask : ℕ)
    {encD encX encV encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hX : BitPoly encX) (hV : BitPoly encV) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.splitZDynMaskBits mask (encD v) (encX v) (encV v) (encC v)) := by
  have hoffs : ∀ r : Fin 4, BitPoly (fun v =>
      BitPolyFearnleyState.signedCoordValBits (encX v) (framedNth (encD v) (unaryConst r.val))) :=
    fun r => BitPoly.signedCoordValBits hX (BitPoly.framedNth hD (BitPoly.const (unaryConst r.val)))
  have hopt := BitPoly.restrictArgmaxMaskBits Fin.castSucc mask hoffs (BitPoly.p3_1 hC)
  have hM := BitPoly.sndBits hopt
  set m0 := minMask4Z mask
  have hagree := BitPoly.maskAllAgreeBits mask hD hV
  have hw := BitPoly.p3_2 hC
  have hreg := BitPoly.p3_3 hC
  have hregVal := BitPoly.tail hreg
  have hpGt := BitPoly.bitIf hagree (BitPoly.const (encZ 17)) (BitPoly.const (encZ 15))
  have hpEq := BitPoly.bitIf hagree (BitPoly.const (encZ 16)) (BitPoly.const (encZ 15))
  have hwGt := BitPoly.scalePayoffZBits hw hpGt
  have hwEq := BitPoly.scalePayoffZBits hw hpEq
  have hwLt := BitPoly.scalePayoffZBits hw (BitPoly.const (encZ 16))
  have htarget := BitPoly.intAddBits (hoffs m0) hregVal
  have hhalfC := BitPoly.intFloorDivPosBits htarget (BitPoly.const (natToBin 2))
  have hhalfC1 := BitPoly.intAddBits hhalfC (BitPoly.const (encZ 1))
  have hhalfCLt := BitPoly.intFloorDivPosBits (BitPoly.intSubBits htarget (BitPoly.const (encZ 1))) (BitPoly.const (natToBin 2))
  have hcGtC := BitPoly.pack3 (BitPoly.dbmAddLoBits 5 m0.castSucc hM hhalfC1) hwGt hreg
  have hcEqC := BitPoly.pack3 (BitPoly.dbmAddHiBits 5 m0.castSucc (BitPoly.dbmAddLoBits 5 m0.castSucc hM hhalfC) hhalfC) hwEq hreg
  have hcLtC := BitPoly.pack3 (BitPoly.dbmAddHiBits 5 m0.castSucc hM hhalfCLt) hwLt hreg
  have hresC := BitPoly.append (BitPoly.append (BitPoly.frame hcGtC)
    (BitPoly.bitIf (BitPoly.isEvenIntBits htarget) (BitPoly.frame hcEqC) (BitPoly.nil (m := m))))
    (BitPoly.frame hcLtC)
  have hdiff := BitPoly.intSubBits (hoffs m0) hregVal
  have hhalfD := BitPoly.intFloorDivPosBits hdiff (BitPoly.const (natToBin 2))
  have hhalfDGt := BitPoly.intFloorDivPosBits
    (BitPoly.intSubBits (BitPoly.intSubBits hregVal (hoffs m0)) (BitPoly.const (encZ 1))) (BitPoly.const (natToBin 2))
  have hhalfDLt := BitPoly.intFloorDivPosBits (BitPoly.intSubBits hdiff (BitPoly.const (encZ 1))) (BitPoly.const (natToBin 2))
  have hcGtD := BitPoly.pack3 (BitPoly.dbmAddDiffBits 5 (Fin.last 4) m0.castSucc hM hhalfDGt) hwGt hreg
  have hcEqD := BitPoly.pack3 (BitPoly.dbmAddDiffBits 5 (Fin.last 4) m0.castSucc
    (BitPoly.dbmAddDiffBits 5 m0.castSucc (Fin.last 4) hM hhalfD) (BitPoly.intNegBits hhalfD)) hwEq hreg
  have hcLtD := BitPoly.pack3 (BitPoly.dbmAddDiffBits 5 m0.castSucc (Fin.last 4) hM hhalfDLt) hwLt hreg
  have hresD := BitPoly.append (BitPoly.append (BitPoly.frame hcGtD)
    (BitPoly.bitIf (BitPoly.isEvenIntBits hdiff) (BitPoly.frame hcEqD) (BitPoly.nil (m := m))))
    (BitPoly.frame hcLtD)
  exact (BitPoly.bitIf (BitPoly.fstBits hopt) (BitPoly.bitIf hreg hresD hresC) (BitPoly.nil (m := m))).of_eq fun _ => rfl

/-- Complete `BitPoly` `splitZDynamicByPayoff` (unrolled over the 15 masks). -/
def splitZDynamicByPayoffBits (encDirs4 encX encV encCell : List Bool) : List Bool :=
  nonEmptyMasks4Z.foldl (fun acc mask => acc ++ splitZDynMaskBits mask encDirs4 encX encV encCell) []

theorem BitPoly.splitZDynamicByPayoffBits {m : ℕ}
    {encD encX encV encC : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (hX : BitPoly encX) (hV : BitPoly encV) (hC : BitPoly encC) :
    BitPoly (fun v => BitPolyFearnleyState.splitZDynamicByPayoffBits (encD v) (encX v) (encV v) (encC v)) := by
  unfold BitPolyFearnleyState.splitZDynamicByPayoffBits
  have hfold : ∀ (L : List ℕ) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun v => L.foldl (fun acc mask =>
        acc ++ BitPolyFearnleyState.splitZDynMaskBits mask (encD v) (encX v) (encV v) (encC v)) (init v)) := by
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons mask ms ih =>
      intro init hinit
      simp only [List.foldl_cons]
      exact ih _ (BitPoly.append hinit (BitPoly.splitZDynMaskBits mask hD hX hV hC))
  exact hfold nonEmptyMasks4Z (fun _ => []) (BitPoly.nil (m := m))

theorem splitZDynamicByPayoffBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDynamicCell) :
    splitZDynamicByPayoffBits (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDynamicCell c) =
      encodeFramedList ((splitZDynamicByPayoff dirs x v' c).map encodeZDynamicCell) := by
  unfold splitZDynamicByPayoffBits splitZDynamicByPayoff
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  have hdir : ∀ r : Fin 4, framedNth (encodeDirs4 dirs) (unaryConst r.val) = encodeSignedCoord (dirs r) := by
    intro r; unfold encodeDirs4
    rw [framedNth_encodeFramedList _ _ (by simp [unaryConst_length])]
    simp [unaryConst_length]
  have hmask : ∀ mask : ℕ,
      splitZDynMaskBits mask (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDynamicCell c) =
      encodeFramedList ((match restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let payGt16 : ℤ := if agree then 17 else 15
          let payEq16 : ℤ := if agree then 16 else 15
          match c.regime with
          | .constTau τ0 =>
            let target := offs m0 + τ0
            let cellGt : ZDynamicCell := { dbm := M.addLo m0.castSucc (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if target % 2 = 0 then
              [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addHi m0.castSucc ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]
          | .dynTau zAnc =>
            let diff := offs m0 - zAnc
            let cellGt : ZDynamicCell := { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if diff % 2 = 0 then
              [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]).map encodeZDynamicCell) := by
    intro mask
    unfold splitZDynMaskBits
    dsimp only
    have hoffs : (fun r => signedCoordValBits (encodeVecNat x) (framedNth (encodeDirs4 dirs) (unaryConst r.val))) =
        (fun r => encZ (offs r)) := by
      funext r; rw [hdir r, signedCoordValBits_eq]
    rw [hoffs]
    simp only [encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, restrictArgmaxMaskBits_eq, maskAllAgreeBits_eq]
    cases hopt : restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
    | none => simp [encodeOptDBM, fstBits_pack2, bitIf, encodeFramedList]
    | some M =>
      simp only [encodeOptDBM, fstBits_pack2, sndBits_pack2, bitIf_true_cons, hdir, signedCoordValBits_eq]
      have hpg : bitIf (if maskAllAgreeZ dirs v' mask then [true] else []) (encZ 17) (encZ 15) =
          encZ (if maskAllAgreeZ dirs v' mask then 17 else 15) := by
        cases maskAllAgreeZ dirs v' mask <;> rfl
      have hpe : bitIf (if maskAllAgreeZ dirs v' mask then [true] else []) (encZ 16) (encZ 15) =
          encZ (if maskAllAgreeZ dirs v' mask then 16 else 15) := by
        cases maskAllAgreeZ dirs v' mask <;> rfl
      rw [hpg, hpe, scalePayoffZBits_eq, scalePayoffZBits_eq, scalePayoffZBits_eq]
      rcases c with ⟨dbm, wInt, reg⟩
      cases reg with
      | constTau τ0 =>
        simp only [encodeRegime, List.tail_cons, bitIf_false_cons, intAddBits_eq, intSubBits_eq]
        set m0 := minMask4Z mask
        set target := offs m0 + τ0
        rw [intFloorDivPosBits_eq target 2 (by norm_num),
            intFloorDivPosBits_eq (target - 1) 2 (by norm_num),
            isEvenIntBits_eq]
        simp only [Nat.cast_ofNat, intAddBits_eq, dbmAddLoBits_eq, dbmAddHiBits_eq]
        by_cases hpar : target % 2 = 0
        · simp only [hpar, ↓reduceIte, bitIf_true_cons, List.cons_append, List.nil_append, List.map_cons,
            List.map_nil, encodeFramedList, encodeZDynamicCell, encodeRegime, List.append_nil, List.append_assoc]
        · simp only [hpar, ↓reduceIte, bitIf_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList, encodeZDynamicCell, encodeRegime, List.append_nil, List.append_assoc]
      | dynTau zAnc =>
        simp only [encodeRegime, List.tail_cons, bitIf_true_cons, intSubBits_eq]
        set m0 := minMask4Z mask
        set diff := offs m0 - zAnc
        rw [intFloorDivPosBits_eq diff 2 (by norm_num),
            intFloorDivPosBits_eq (zAnc - offs m0 - 1) 2 (by norm_num),
            intFloorDivPosBits_eq (diff - 1) 2 (by norm_num),
            isEvenIntBits_eq]
        simp only [Nat.cast_ofNat, intNegBits_eq, dbmAddDiffBits_eq]
        by_cases hpar : diff % 2 = 0
        · simp only [hpar, ↓reduceIte, bitIf_true_cons, List.cons_append, List.nil_append, List.map_cons,
            List.map_nil, encodeFramedList, encodeZDynamicCell, encodeRegime, List.append_nil, List.append_assoc]
        · simp only [hpar, ↓reduceIte, bitIf_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList, encodeZDynamicCell, encodeRegime, List.append_nil, List.append_assoc]
  have hfold : ∀ (L : List ℕ) (acc : List (List Bool)),
      L.foldl (fun a mask => a ++ splitZDynMaskBits mask (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') (encodeZDynamicCell c))
        (encodeFramedList acc) =
      encodeFramedList (acc ++ (L.flatMap fun mask =>
        match restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let payGt16 : ℤ := if agree then 17 else 15
          let payEq16 : ℤ := if agree then 16 else 15
          match c.regime with
          | .constTau τ0 =>
            let target := offs m0 + τ0
            let cellGt : ZDynamicCell := { dbm := M.addLo m0.castSucc (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if target % 2 = 0 then
              [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addHi m0.castSucc ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]
          | .dynTau zAnc =>
            let diff := offs m0 - zAnc
            let cellGt : ZDynamicCell := { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if diff % 2 = 0 then
              [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]).map encodeZDynamicCell) := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons mask ms ih =>
      intro acc
      simp only [List.foldl_cons, List.flatMap_cons, List.map_append, hmask mask, ← encodeFramedList_append]
      rw [ih]; simp [List.append_assoc]
  have h0 := hfold nonEmptyMasks4Z []
  rw [encodeFramedList_nil, List.nil_append] at h0
  exact h0

/-- Merge a packed pair of encoded cells `(c1, c2)` of dimension `k` by DBM intersection + weight sum. -/
def mergeZCellPairBits (k : ℕ) (pair : List Bool) : List Bool :=
  let c1 := fstBits pair
  let c2 := sndBits pair
  pack3 (dbmInterBits k (p3_1 c1) (p3_1 c2)) (intAddBits (p3_2 c1) (p3_2 c2)) (p3_3 c1)

theorem BitPoly.mergeZCellPairBits {m : ℕ} (k : ℕ) {pair : (Fin m → List Bool) → List Bool}
    (hp : BitPoly pair) :
    BitPoly (fun v => BitPolyFearnleyState.mergeZCellPairBits k (pair v)) :=
  (BitPoly.pack3
    (BitPoly.dbmInterBits k (BitPoly.p3_1 (BitPoly.fstBits hp)) (BitPoly.p3_1 (BitPoly.sndBits hp)))
    (BitPoly.intAddBits (BitPoly.p3_2 (BitPoly.fstBits hp)) (BitPoly.p3_2 (BitPoly.sndBits hp)))
    (BitPoly.p3_3 (BitPoly.fstBits hp))).of_eq fun _ => rfl

/-- `BitPoly` pairwise intersection + weight addition + non-emptiness pruning for cell lists. -/
def addZCellListsPrunedBits (k : ℕ) (cs1 cs2 : List Bool) : List Bool :=
  let cp := framedCartProdBits cs1 cs2
  let merged := framedMapBits (pad1024 cp) (mergeZCellPairBits k) cp
  framedFilterBits (fun c => dbmIsNonEmptyBits k (p3_1 c)) merged

theorem BitPoly.addZCellListsPrunedBits {m : ℕ} (k : ℕ)
    {cs1 cs2 : (Fin m → List Bool) → List Bool} (h1 : BitPoly cs1) (h2 : BitPoly cs2) :
    BitPoly (fun v => BitPolyFearnleyState.addZCellListsPrunedBits k (cs1 v) (cs2 v)) := by
  have hcp := BitPoly.framedCartProdBits h1 h2
  have hm := BitPoly.framedMapBits (BitPoly.pad1024 hcp)
    (BitPoly.mergeZCellPairBits k (BitPoly.proj 0)) hcp
  exact (BitPoly.framedFilterBits
    (BitPoly.dbmIsNonEmptyBits k (BitPoly.p3_1 (BitPoly.proj 0))) hm).of_eq fun _ => rfl

theorem addZCellListsPrunedBits_def_eq (cs1 cs2 : List ZDefaultCell) :
    addZCellListsPrunedBits 4
      (encodeFramedList (cs1.map encodeZDefaultCell))
      (encodeFramedList (cs2.map encodeZDefaultCell)) =
    encodeFramedList (((addZDefaultCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell) := by
  unfold addZCellListsPrunedBits addZDefaultCellLists
  dsimp only
  rw [framedCartProdBits_eq]
  have hmap_len : ∀ x ∈ (cs1.map encodeZDefaultCell).flatMap (fun a => (cs2.map encodeZDefaultCell).map fun b => pack2 a b),
      (mergeZCellPairBits 4 x).length ≤ 10 * x.length + 200 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨c1, _, rfl⟩, _, ⟨c2, _, rfl⟩, rfl⟩
    have hpair : (encodeZDefaultCell c1).length + (encodeZDefaultCell c2).length ≤
        (pack2 (encodeZDefaultCell c1) (encodeZDefaultCell c2)).length := by
      unfold pack2; simp only [List.length_append]
      have a1 : (encodeZDefaultCell c1).length ≤ (frame (encodeZDefaultCell c1)).length := by rw [frame_eq, List.length_append]; omega
      omega
    have hlhs : mergeZCellPairBits 4 (pack2 (encodeZDefaultCell c1) (encodeZDefaultCell c2)) =
        pack3 (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encZ c1.τ0) := by
      simp only [mergeZCellPairBits, fstBits_pack2, sndBits_pack2, encodeZDefaultCell,
        p3_1_pack3, p3_2_pack3, p3_3_pack3, dbmInterBits_eq, intAddBits_eq]
    rw [hlhs]
    have hdbm := encodeDBM_inter_length_le c1.dbm c2.dbm
    have hw := encZ_length_add_le c1.wInt c2.wInt
    have hp3 := pack3_length_le (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encZ c1.τ0)
    have hc1 : (encodeDBM c1.dbm).length + (encZ c1.wInt).length + (encZ c1.τ0).length ≤
        (encodeZDefaultCell c1).length := by
      unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
      have a1 : (encodeDBM c1.dbm).length ≤ (frame (encodeDBM c1.dbm)).length := by rw [frame_eq, List.length_append]; omega
      have a2 : (encZ c1.wInt).length ≤ (frame (encZ c1.wInt)).length := by rw [frame_eq, List.length_append]; omega
      omega
    have hc2 : (encodeDBM c2.dbm).length + (encZ c2.wInt).length ≤ (encodeZDefaultCell c2).length := by
      unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
      have a1 : (encodeDBM c2.dbm).length ≤ (frame (encodeDBM c2.dbm)).length := by rw [frame_eq, List.length_append]; omega
      have a2 : (encZ c2.wInt).length ≤ (frame (encZ c2.wInt)).length := by rw [frame_eq, List.length_append]; omega
      omega
    omega
  rw [framedMapBits_eq (by
    have hm := encodeFramedList_map_length_le_linear hmap_len
    rw [pad1024_length]; omega)]
  have hmerge_eq : ((cs1.map encodeZDefaultCell).flatMap (fun a => (cs2.map encodeZDefaultCell).map fun b => pack2 a b)).map
      (mergeZCellPairBits 4) =
      (cs1.flatMap fun c1 => cs2.map fun c2 =>
        { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, τ0 := c1.τ0 : ZDefaultCell }).map encodeZDefaultCell := by
    simp only [List.map_flatMap, List.flatMap_map, List.map_map]
    apply List.flatMap_congr; intro c1 _
    apply List.map_congr_left; intro c2 _
    simp only [Function.comp_apply, mergeZCellPairBits, fstBits_pack2, sndBits_pack2,
      encodeZDefaultCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, dbmInterBits_eq, intAddBits_eq]
  rw [hmerge_eq]
  exact framedFilterBits_map_eq encodeZDefaultCell _ (fun c => c.dbm.isNonEmpty) _ fun c _ => by
    simp only [encodeZDefaultCell, p3_1_pack3, dbmIsNonEmptyBits_eq]

theorem addZCellListsPrunedBits_dyn_eq (cs1 cs2 : List ZDynamicCell) :
    addZCellListsPrunedBits 5
      (encodeFramedList (cs1.map encodeZDynamicCell))
      (encodeFramedList (cs2.map encodeZDynamicCell)) =
    encodeFramedList (((addZDynamicCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell) := by
  unfold addZCellListsPrunedBits addZDynamicCellLists
  dsimp only
  rw [framedCartProdBits_eq]
  have hmap_len : ∀ x ∈ (cs1.map encodeZDynamicCell).flatMap (fun a => (cs2.map encodeZDynamicCell).map fun b => pack2 a b),
      (mergeZCellPairBits 5 x).length ≤ 10 * x.length + 250 := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, ⟨c1, _, rfl⟩, _, ⟨c2, _, rfl⟩, rfl⟩
    have hpair : (encodeZDynamicCell c1).length + (encodeZDynamicCell c2).length ≤
        (pack2 (encodeZDynamicCell c1) (encodeZDynamicCell c2)).length := by
      unfold pack2; simp only [List.length_append]
      have a1 : (encodeZDynamicCell c1).length ≤ (frame (encodeZDynamicCell c1)).length := by rw [frame_eq, List.length_append]; omega
      omega
    have hlhs : mergeZCellPairBits 5 (pack2 (encodeZDynamicCell c1) (encodeZDynamicCell c2)) =
        pack3 (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encodeRegime c1.regime) := by
      simp only [mergeZCellPairBits, fstBits_pack2, sndBits_pack2, encodeZDynamicCell,
        p3_1_pack3, p3_2_pack3, p3_3_pack3, dbmInterBits_eq, intAddBits_eq]
    rw [hlhs]
    have hdbm := encodeDBM_inter_length_le c1.dbm c2.dbm
    have hw := encZ_length_add_le c1.wInt c2.wInt
    have hp3 := pack3_length_le (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encodeRegime c1.regime)
    have hc1 : (encodeDBM c1.dbm).length + (encZ c1.wInt).length + (encodeRegime c1.regime).length ≤
        (encodeZDynamicCell c1).length := by
      unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
      have a1 : (encodeDBM c1.dbm).length ≤ (frame (encodeDBM c1.dbm)).length := by rw [frame_eq, List.length_append]; omega
      have a2 : (encZ c1.wInt).length ≤ (frame (encZ c1.wInt)).length := by rw [frame_eq, List.length_append]; omega
      omega
    have hc2 : (encodeDBM c2.dbm).length + (encZ c2.wInt).length ≤ (encodeZDynamicCell c2).length := by
      unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
      have a1 : (encodeDBM c2.dbm).length ≤ (frame (encodeDBM c2.dbm)).length := by rw [frame_eq, List.length_append]; omega
      have a2 : (encZ c2.wInt).length ≤ (frame (encZ c2.wInt)).length := by rw [frame_eq, List.length_append]; omega
      omega
    omega
  rw [framedMapBits_eq (by
    have hm := encodeFramedList_map_length_le_linear hmap_len
    rw [pad1024_length]; omega)]
  have hmerge_eq : ((cs1.map encodeZDynamicCell).flatMap (fun a => (cs2.map encodeZDynamicCell).map fun b => pack2 a b)).map
      (mergeZCellPairBits 5) =
      (cs1.flatMap fun c1 => cs2.map fun c2 =>
        { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, regime := c1.regime : ZDynamicCell }).map encodeZDynamicCell := by
    simp only [List.map_flatMap, List.flatMap_map, List.map_map]
    apply List.flatMap_congr; intro c1 _
    apply List.map_congr_left; intro c2 _
    simp only [Function.comp_apply, mergeZCellPairBits, fstBits_pack2, sndBits_pack2,
      encodeZDynamicCell, p3_1_pack3, p3_2_pack3, p3_3_pack3, dbmInterBits_eq, intAddBits_eq]
  rw [hmerge_eq]
  exact framedFilterBits_map_eq encodeZDynamicCell _ (fun c => c.dbm.isNonEmpty) _ fun c _ => by
    simp only [encodeZDynamicCell, p3_1_pack3, dbmIsNonEmptyBits_eq]

/-- Per-bucket default round update + pruning. -/
def roundZDefBucketBits (encX encV b1 b2 : List Bool) : List Bool :=
  let dirs := fstBits b1
  let cs1 := sndBits b1
  let cs2 := sndBits b2
  let sp := framedFlatMapBits (padGiga2 cs1 encX)
    (fun c => splitZDefaultByPayoffBits dirs encX encV c) cs1
  pack2 dirs (addZCellListsPrunedBits 4 sp cs2)

theorem BitPoly.roundZDefBucketBits {m : ℕ}
    {encX encV b1 b2 : (Fin m → List Bool) → List Bool}
    (hX : BitPoly encX) (hV : BitPoly encV) (h1 : BitPoly b1) (h2 : BitPoly b2) :
    BitPoly (fun v => BitPolyFearnleyState.roundZDefBucketBits (encX v) (encV v) (b1 v) (b2 v)) := by
  have hdirs := BitPoly.fstBits h1
  have hcs1 := BitPoly.sndBits h1
  have hcs2 := BitPoly.sndBits h2
  have hdirs1 : BitPoly (fun w : Fin (m + 1) → List Bool => fstBits (b1 (Fin.tail w))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ)
  have hX1 : BitPoly (fun w : Fin (m + 1) → List Bool => encX (Fin.tail w)) :=
    BitPoly.comp hX (fun i => BitPoly.proj i.succ)
  have hV1 : BitPoly (fun w : Fin (m + 1) → List Bool => encV (Fin.tail w)) :=
    BitPoly.comp hV (fun i => BitPoly.proj i.succ)
  have hsp := BitPoly.framedFlatMapBits (BitPoly.padGiga2 hcs1 hX)
    (BitPoly.splitZDefaultByPayoffBits hdirs1 hX1 hV1 (BitPoly.proj 0)) hcs1
  exact (BitPoly.pack2 hdirs (BitPoly.addZCellListsPrunedBits 4 hsp hcs2)).of_eq fun _ => rfl

/-- Per-bucket dynamic round update + pruning. -/
def roundZDynBucketBits (encX encV b1 b2 : List Bool) : List Bool :=
  let dep := p3_1 b1
  let d5 := p3_2 b1
  let dirs := fstBits d5
  let cs1 := p3_3 b1
  let cs2 := p3_3 b2
  let sp := framedFlatMapBits (padGiga2 cs1 encX)
    (fun c => splitZDynamicByPayoffBits dirs encX encV c) cs1
  pack3 dep d5 (addZCellListsPrunedBits 5 sp cs2)

theorem BitPoly.roundZDynBucketBits {m : ℕ}
    {encX encV b1 b2 : (Fin m → List Bool) → List Bool}
    (hX : BitPoly encX) (hV : BitPoly encV) (h1 : BitPoly b1) (h2 : BitPoly b2) :
    BitPoly (fun v => BitPolyFearnleyState.roundZDynBucketBits (encX v) (encV v) (b1 v) (b2 v)) := by
  have hdep := BitPoly.p3_1 h1
  have hd5 := BitPoly.p3_2 h1
  have hdirs := BitPoly.fstBits hd5
  have hcs1 := BitPoly.p3_3 h1
  have hcs2 := BitPoly.p3_3 h2
  have hdirs1 : BitPoly (fun w : Fin (m + 1) → List Bool => fstBits (p3_2 (b1 (Fin.tail w)))) :=
    BitPoly.comp hdirs (fun i => BitPoly.proj i.succ)
  have hX1 : BitPoly (fun w : Fin (m + 1) → List Bool => encX (Fin.tail w)) :=
    BitPoly.comp hX (fun i => BitPoly.proj i.succ)
  have hV1 : BitPoly (fun w : Fin (m + 1) → List Bool => encV (Fin.tail w)) :=
    BitPoly.comp hV (fun i => BitPoly.proj i.succ)
  have hsp := BitPoly.framedFlatMapBits (BitPoly.padGiga2 hcs1 hX)
    (BitPoly.splitZDynamicByPayoffBits hdirs1 hX1 hV1 (BitPoly.proj 0)) hcs1
  exact (BitPoly.pack3 hdep hd5 (BitPoly.addZCellListsPrunedBits 5 hsp hcs2)).of_eq fun _ => rfl

/-- Complete `BitPoly` `roundZUpdatePruned`: splits every cell by payoff, intersects with
returned state, sums integer weights, and prunes empty cells. -/
def roundZUpdatePrunedBits (encX encV encSt encStRet : List Bool) : List Bool :=
  let def1 := fstBits encSt
  let def2 := fstBits encStRet
  let dyn1 := sndBits encSt
  let dyn2 := sndBits encStRet
  let bDef := padGiga2 (mulUnary (def1 ++ unaryConst 1) (def2 ++ unaryConst 1)) (pad1024 encX)
  let bDyn := padGiga2 (mulUnary (dyn1 ++ unaryConst 1) (dyn2 ++ unaryConst 1)) (pad1024 encX)
  let defOut := framedZipWithBits bDef (fun b1 b2 => roundZDefBucketBits encX encV b1 b2) def1 def2
  let dynOut := framedZipWithBits bDyn (fun b1 b2 => roundZDynBucketBits encX encV b1 b2) dyn1 dyn2
  pack2 defOut dynOut

theorem BitPoly.roundZUpdatePrunedBits {m : ℕ}
    {encX encV encSt encStRet : (Fin m → List Bool) → List Bool}
    (hX : BitPoly encX) (hV : BitPoly encV) (hSt : BitPoly encSt) (hRet : BitPoly encStRet) :
    BitPoly (fun v => BitPolyFearnleyState.roundZUpdatePrunedBits (encX v) (encV v) (encSt v) (encStRet v)) := by
  have hdef1 := BitPoly.fstBits hSt
  have hdef2 := BitPoly.fstBits hRet
  have hdyn1 := BitPoly.sndBits hSt
  have hdyn2 := BitPoly.sndBits hRet
  have hbDef := BitPoly.padGiga2
    (BitPoly.mulUnary (BitPoly.append hdef1 (BitPoly.const (unaryConst 1)))
      (BitPoly.append hdef2 (BitPoly.const (unaryConst 1))))
    (BitPoly.pad1024 hX)
  have hbDyn := BitPoly.padGiga2
    (BitPoly.mulUnary (BitPoly.append hdyn1 (BitPoly.const (unaryConst 1)))
      (BitPoly.append hdyn2 (BitPoly.const (unaryConst 1))))
    (BitPoly.pad1024 hX)
  have hX2 : BitPoly (fun w : Fin (m + 2) → List Bool => encX (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hX (fun i => BitPoly.proj i.succ.succ)
  have hV2 : BitPoly (fun w : Fin (m + 2) → List Bool => encV (Fin.tail (Fin.tail w))) :=
    BitPoly.comp hV (fun i => BitPoly.proj i.succ.succ)
  have hdefOut := BitPoly.framedZipWithBits hbDef
    (BitPoly.roundZDefBucketBits hX2 hV2 (BitPoly.proj 0) (BitPoly.proj 1)) hdef1 hdef2
  have hdynOut := BitPoly.framedZipWithBits hbDyn
    (BitPoly.roundZDynBucketBits hX2 hV2 (BitPoly.proj 0) (BitPoly.proj 1)) hdyn1 hdyn2
  exact (BitPoly.pack2 hdefOut hdynOut).of_eq fun _ => rfl

/-! ### 4e. Exactness of `roundZUpdatePrunedBits` -/

private theorem frame_length_ge_add_one (x : List Bool) : x.length + 1 ≤ (frame x).length := by
  rw [frame_eq, List.length_append]
  have h : 1 ≤ (EntropyGames.encodeNat x.length).length := by
    unfold EntropyGames.encodeNat; simp
  omega

private theorem pack2_length_ge_add (a b : List Bool) : a.length + b.length ≤ (pack2 a b).length := by
  unfold pack2; simp only [List.length_append]
  have h := frame_length_ge_add_one a; omega

private theorem pack3_length_ge_add (a b c : List Bool) : a.length + b.length + c.length ≤ (pack3 a b c).length := by
  unfold pack3
  have h1 := pack2_length_ge_add a (pack2 b c)
  have h2 := pack2_length_ge_add b c
  omega

theorem framedFlatMapBits_map_eq {α β : Type} (encA : α → List Bool) (encB : β → List Bool)
    {bound : List Bool} (f : List Bool → List Bool) (g : α → List β) (L : List α)
    (hf : ∀ a ∈ L, f (encA a) = encodeFramedList ((g a).map encB))
    (hlen : 3 * (encodeFramedList (L.map encA)).length +
      (encodeFramedList ((L.flatMap g).map encB)).length + 4 ≤ bound.length) :
    framedFlatMapBits bound f (encodeFramedList (L.map encA)) =
      encodeFramedList ((L.flatMap g).map encB) := by
  unfold framedFlatMapBits
  have hfold_eq : ∀ (M : List α), (∀ a ∈ M, f (encA a) = encodeFramedList ((g a).map encB)) →
      (M.map encA).foldl (fun a elem => a ++ f elem) [] = encodeFramedList ((M.flatMap g).map encB) := by
    intro M hM
    have haux : ∀ (acc : List (List Bool)),
        (M.map encA).foldl (fun a elem => a ++ f elem) (encodeFramedList acc) =
          encodeFramedList (acc ++ (M.flatMap g).map encB) := by
      induction M with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, List.map_append]
        rw [hM x (List.mem_cons_self ..), ← encodeFramedList_append]
        rw [ih (fun y hy => hM y (List.mem_cons_of_mem x hy)) (acc ++ (g x).map encB)]
        simp [List.append_assoc]
    have h0 := haux []; rw [encodeFramedList_nil, List.nil_append] at h0; exact h0
  rw [framedFoldBits_eq]
  · exact hfold_eq L hf
  · intro k _
    have htake_eq : ((L.map encA).take k).foldl (fun a elem => a ++ f elem) [] =
        encodeFramedList (((L.take k).flatMap g).map encB) := by
      rw [← List.map_take]
      exact hfold_eq (L.take k) (fun x hx => hf x (List.mem_of_mem_take hx))
    rw [htake_eq]
    have h1 := pack2_length_le (encodeFramedList ((L.map encA).drop k))
      (encodeFramedList (((L.take k).flatMap g).map encB))
    have hdrop : (encodeFramedList ((L.map encA).drop k)).length ≤ (encodeFramedList (L.map encA)).length :=
      encodeFramedList_length_mono_sublist (List.drop_sublist k (L.map encA))
    have hfm : (encodeFramedList (((L.take k).flatMap g).map encB)).length ≤
        (encodeFramedList ((L.flatMap g).map encB)).length := by
      have hsub : (((L.take k).flatMap g).map encB).Sublist ((L.flatMap g).map encB) := by
        have hsp : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
        conv_rhs => rw [hsp, List.flatMap_append, List.map_append]
        exact List.sublist_append_left _ _
      exact encodeFramedList_length_mono_sublist hsub
    omega

private theorem encodeFramedList_mem_length_le {L : List (List Bool)} {a : List Bool} (ha : a ∈ L) :
    a.length ≤ (encodeFramedList L).length := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [encodeFramedList_cons, List.length_append]
    rcases List.mem_cons.mp ha with rfl | hx
    · rw [frame_eq, List.length_append]; omega
    · have := ih hx; omega

private theorem encZ_signedCoordVal_length_le {d : ℕ} (x : Fin d → ℕ) (sc : SignedCoord d) :
    (encZ (signValZ sc.2 * (x sc.1 : ℤ))).length ≤ (encodeVecNat x).length + 2 := by
  have hmem : encZ (x sc.1 : ℤ) ∈ (List.finRange d).map (fun i => encZ (x i : ℤ)) :=
    List.mem_map.mpr ⟨sc.1, List.mem_finRange _, rfl⟩
  have hle := encodeFramedList_mem_length_le hmem
  have hval : (encZ (signValZ sc.2 * (x sc.1 : ℤ))).length = (encZ (x sc.1 : ℤ)).length := by
    cases sc.2 <;> simp [signValZ, encZ_length_neg_eq]
  change (encZ (signValZ sc.2 * (x sc.1 : ℤ))).length ≤
    (encodeFramedList ((List.finRange d).map fun i => encZ (x i : ℤ))).length + 2
  omega

private theorem encZ_scalePayoffZ_length_le (w p16 : ℤ) (hp : p16.natAbs ≤ 17) :
    (encZ (scalePayoffZ w p16)).length ≤ (encZ w).length + 6 := by
  unfold scalePayoffZ
  have hnat : (16383 * w * p16 / (262144 : ℤ)).natAbs ≤ ((2 * w.natAbs + 1 : ℕ) : ℤ).natAbs := by
    have habs : (16383 * w * p16).natAbs ≤ 278511 * w.natAbs := by
      have h1 : (16383 * w * p16).natAbs = 16383 * w.natAbs * p16.natAbs := by
        simp [Int.natAbs_mul]
      have h2 := Nat.mul_le_mul_left (16383 * w.natAbs) hp
      omega
    have hdiv := Int.emod_add_mul_ediv (16383 * w * p16) 262144
    have hrem1 : 0 ≤ (16383 * w * p16) % 262144 := Int.emod_nonneg _ (by norm_num)
    have hrem2 : (16383 * w * p16) % 262144 < 262144 := Int.emod_lt_of_pos _ (by norm_num)
    simp only [Int.natAbs_natCast]
    rcases Int.natAbs_eq (16383 * w * p16) with ha | ha <;>
    rcases Int.natAbs_eq (16383 * w * p16 / 262144) with hq | hq <;> omega
  have hle := encZ_length_le_add_of_natAbs_le hnat
  have h2w : (encZ (2 * w.natAbs + 1 : ℕ)).length ≤ (encZ w).length + 6 := by
    have hm := encZ_length_mul_le 2 (w.natAbs : ℤ)
    have ha := encZ_length_add_le (2 * (w.natAbs : ℤ)) 1
    have hw : (encZ (w.natAbs : ℤ)).length = (encZ w).length := by
      unfold encZ BitPolyFearnleyPrim.encodeInt; simp only [List.length_cons, Int.natAbs_natCast]
    have h2 : (encZ 2).length = 3 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
    have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
    have hcast : ((2 * w.natAbs + 1 : ℕ) : ℤ) = 2 * (w.natAbs : ℤ) + 1 := by push_cast; ring
    rw [hcast]; omega
  omega

private theorem encodeDBM_restrictArgmaxMaskZ_length_le {k : ℕ} (emb : Fin 4 → Fin k)
    (c : Fin 4 → ℤ) (M M' : DBM k) (mask : ℕ) (B : ℕ)
    (hc : ∀ r : Fin 4, (encZ (c r)).length ≤ B)
    (h : restrictArgmaxMaskZ emb c M mask = some M') :
    (encodeDBM M').length ≤ 729 * (encodeDBM M).length + 72900 * (B + 3) := by
  unfold restrictArgmaxMaskZ at h
  set m0 := minMask4Z mask
  have hfold : ∀ (L : List (Fin 4)) (acc : Option (DBM k)) (cur M' : DBM k),
      acc = some cur →
      L.foldl (fun a m =>
        a.bind fun cur =>
          if m = m0 then some cur
          else if inMask4Z mask m then
            let diff := c m - c m0
            if diff % 2 = 0 then
              some ((cur.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
            else none
          else
            some (cur.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2))) acc = some M' →
      (encodeDBM M').length ≤
        9 ^ (L.countP (fun m => decide (m ≠ m0))) * (encodeDBM cur).length +
        100 * 9 ^ (L.countP (fun m => decide (m ≠ m0))) * (B + 3) := by
    intro L
    induction L with
    | nil =>
      intro acc cur M' hacc hres
      subst hacc; simp only [List.foldl_nil, Option.some.injEq] at hres
      subst hres; simp only [List.countP_nil, pow_zero, one_mul]; omega
    | cons m ms ih =>
      intro acc cur M' hacc hres
      subst hacc
      simp only [List.foldl_cons, Option.bind_some, List.countP_cons] at hres ⊢
      by_cases hm0 : m = m0
      · simp only [hm0, ↓reduceIte, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, add_zero] at hres ⊢
        exact ih (some cur) cur M' rfl hres
      · simp only [hm0, ↓reduceIte, ne_eq, not_false_eq_true, decide_true] at hres ⊢
        set n := ms.countP (fun r => decide (r ≠ m0))
        have hcm := hc m; have hcm0 := hc m0
        by_cases hin : inMask4Z mask m = true
        · simp only [hin, ↓reduceIte] at hres
          by_cases hev : (c m - c m0) % 2 = 0
          · simp only [hev, ↓reduceIte] at hres
            set M1 := (cur.addDiff (emb m) (emb m0) ((c m - c m0) / 2)).addDiff (emb m0) (emb m) (-((c m - c m0) / 2))
            have hih := ih (some M1) M1 M' rfl hres
            have hd1 := encodeDBM_addDiff_length_le cur (emb m) (emb m0) ((c m - c m0) / 2)
            have hd2 := encodeDBM_addDiff_length_le (cur.addDiff (emb m) (emb m0) ((c m - c m0) / 2))
              (emb m0) (emb m) (-((c m - c m0) / 2))
            have hsub := encZ_length_sub_le (c m) (c m0)
            have hdiv := encZ_length_div_pos_le (c m - c m0) (d := 2) (by norm_num)
            have hneg := encZ_length_neg_eq ((c m - c m0) / 2)
            simp only [Nat.cast_ofNat] at hdiv
            have hstep : (encodeDBM M1).length ≤ 9 * (encodeDBM cur).length + 100 * (B + 3) := by dsimp only [M1]; omega
            have hpow : 9 ^ (n + 1) = 9 * 9 ^ n := by ring
            rw [hpow]; nlinarith [Nat.one_le_pow n 9 (by norm_num)]
          · simp only [hev, ↓reduceIte] at hres
            have hnone : ∀ (K : List (Fin 4)),
                K.foldl (fun a m =>
                  a.bind fun (cur : DBM k) =>
                    if m = m0 then some cur
                    else if inMask4Z mask m then
                      let diff := c m - c m0
                      if diff % 2 = 0 then
                        some ((cur.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
                      else none
                    else
                      some (cur.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2))) none = none := by
              intro K; induction K with | nil => rfl | cons _ _ ihK => simpa using ihK
            rw [hnone] at hres; cases hres
        · simp only [hin, ↓reduceIte] at hres
          set M1 := cur.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2)
          have hih := ih (some M1) M1 M' rfl hres
          have hd1 := encodeDBM_addDiff_length_le cur (emb m) (emb m0) ((c m - c m0 - 1) / 2)
          have hsub1 := encZ_length_sub_le (c m) (c m0)
          have hsub2 := encZ_length_sub_le (c m - c m0) 1
          have hdiv := encZ_length_div_pos_le (c m - c m0 - 1) (d := 2) (by norm_num)
          have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
          simp only [Nat.cast_ofNat] at hdiv
          have hstep : (encodeDBM M1).length ≤ 9 * (encodeDBM cur).length + 100 * (B + 3) := by dsimp only [M1]; omega
          have hpow : 9 ^ (n + 1) = 9 * 9 ^ n := by ring
          rw [hpow]; nlinarith [Nat.one_le_pow n 9 (by norm_num)]
  have hcnt : ∀ x : Fin 4, (List.finRange 4).countP (fun m => decide (m ≠ x)) = 3 := by decide
  have hres := hfold (List.finRange 4) (some M) M M' rfl h
  rw [hcnt m0] at hres
  norm_num at hres
  omega

private theorem splitZDefaultByPayoff_framed_length_le {d : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDefaultCell) :
    (encodeFramedList ((splitZDefaultByPayoff dirs x v' c).map encodeZDefaultCell)).length ≤
      10000000 * (encodeZDefaultCell c).length + 1000000000 * ((encodeVecNat x).length + 5) := by
  unfold splitZDefaultByPayoff
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  have hoffs : ∀ r : Fin 4, (encZ (offs r)).length ≤ (encodeVecNat x).length + 2 :=
    fun r => encZ_signedCoordVal_length_le x (dirs r)
  have hc_parts : (encodeDBM c.dbm).length + (encZ c.wInt).length + (encZ c.τ0).length ≤
      (encodeZDefaultCell c).length := by
    unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
    have a1 : (encodeDBM c.dbm).length ≤ (frame (encodeDBM c.dbm)).length := by rw [frame_eq, List.length_append]; omega
    have a2 : (encZ c.wInt).length ≤ (frame (encZ c.wInt)).length := by rw [frame_eq, List.length_append]; omega
    omega
  have hmask : ∀ mask : ℕ,
      (encodeFramedList ((match restrictArgmaxMaskZ id offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let target := offs m0 + c.τ0
          let payGt16 : ℤ := if agree then 17 else 15
          let cellGt : ZDefaultCell := { dbm := M.addLo m0 (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, τ0 := c.τ0 }
          let payEq16 : ℤ := if agree then 16 else 15
          let cellEq : List ZDefaultCell := if target % 2 = 0 then
            [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2), wInt := scalePayoffZ c.wInt payEq16, τ0 := c.τ0 }] else []
          let cellLt : ZDefaultCell := { dbm := M.addHi m0 ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, τ0 := c.τ0 }
          cellGt :: cellEq ++ [cellLt]).map encodeZDefaultCell)).length ≤
      500000 * (encodeZDefaultCell c).length + 50000000 * ((encodeVecNat x).length + 5) := by
    intro mask
    cases hopt : restrictArgmaxMaskZ id offs c.dbm mask with
    | none => simp [encodeFramedList]
    | some M =>
      dsimp only
      have hM := encodeDBM_restrictArgmaxMaskZ_length_le id offs c.dbm M mask ((encodeVecNat x).length + 2) hoffs hopt
      set m0 := minMask4Z mask
      set target := offs m0 + c.τ0
      have htm := encZ_length_add_le (offs m0) c.τ0
      have hoff0 := hoffs m0
      have hdiv1 := encZ_length_div_pos_le target (d := 2) (by norm_num)
      have hdiv2 := encZ_length_div_pos_le (target - 1) (d := 2) (by norm_num)
      have hsub1 := encZ_length_sub_le target 1
      have hadd1 := encZ_length_add_le (target / 2) 1
      have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      simp only [Nat.cast_ofNat] at hdiv1 hdiv2
      have hlo1 := encodeDBM_addLo_length_le M m0 (target / 2 + 1)
      have hlo2 := encodeDBM_addLo_length_le M m0 (target / 2)
      have hhi2 := encodeDBM_addHi_length_le (M.addLo m0 (target / 2)) m0 (target / 2)
      have hhi3 := encodeDBM_addHi_length_le M m0 ((target - 1) / 2)
      have hw1 := encZ_scalePayoffZ_length_le c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15) (by cases maskAllAgreeZ dirs v' mask <;> decide)
      have hw2 := encZ_scalePayoffZ_length_le c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15) (by cases maskAllAgreeZ dirs v' mask <;> decide)
      have hw3 := encZ_scalePayoffZ_length_le c.wInt 16 (by decide)
      have hp1 := pack3_length_le (encodeDBM (M.addLo m0 (target / 2 + 1))) (encZ (scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encZ c.τ0)
      have hp2 := pack3_length_le (encodeDBM ((M.addLo m0 (target / 2)).addHi m0 (target / 2))) (encZ (scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encZ c.τ0)
      have hp3 := pack3_length_le (encodeDBM (M.addHi m0 ((target - 1) / 2))) (encZ (scalePayoffZ c.wInt 16)) (encZ c.τ0)
      have hf1 := frame_length_le (pack3 (encodeDBM (M.addLo m0 (target / 2 + 1))) (encZ (scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encZ c.τ0))
      have hf2 := frame_length_le (pack3 (encodeDBM ((M.addLo m0 (target / 2)).addHi m0 (target / 2))) (encZ (scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encZ c.τ0))
      have hf3 := frame_length_le (pack3 (encodeDBM (M.addHi m0 ((target - 1) / 2))) (encZ (scalePayoffZ c.wInt 16)) (encZ c.τ0))
      have hb1 : (frame (encodeZDefaultCell { dbm := M.addLo m0 (target / 2 + 1), wInt := scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15), τ0 := c.τ0 })).length ≤
          150000 * (encodeZDefaultCell c).length + 15000000 * ((encodeVecNat x).length + 5) := by
        change (frame (pack3 _ _ _)).length ≤ _; linarith
      have hb2 : (frame (encodeZDefaultCell { dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2), wInt := scalePayoffZ c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15), τ0 := c.τ0 })).length ≤
          150000 * (encodeZDefaultCell c).length + 15000000 * ((encodeVecNat x).length + 5) := by
        change (frame (pack3 _ _ _)).length ≤ _; linarith
      have hb3 : (frame (encodeZDefaultCell { dbm := M.addHi m0 ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, τ0 := c.τ0 })).length ≤
          150000 * (encodeZDefaultCell c).length + 15000000 * ((encodeVecNat x).length + 5) := by
        change (frame (pack3 _ _ _)).length ≤ _; linarith
      by_cases hpar : target % 2 = 0
      · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
        linarith
      · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
        linarith
  have hfm : ∀ (L : List ℕ),
      (encodeFramedList ((L.flatMap fun mask =>
        match restrictArgmaxMaskZ id offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let target := offs m0 + c.τ0
          let payGt16 : ℤ := if agree then 17 else 15
          let cellGt : ZDefaultCell := { dbm := M.addLo m0 (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, τ0 := c.τ0 }
          let payEq16 : ℤ := if agree then 16 else 15
          let cellEq : List ZDefaultCell := if target % 2 = 0 then
            [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2), wInt := scalePayoffZ c.wInt payEq16, τ0 := c.τ0 }] else []
          let cellLt : ZDefaultCell := { dbm := M.addHi m0 ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, τ0 := c.τ0 }
          cellGt :: cellEq ++ [cellLt]).map encodeZDefaultCell)).length ≤
      L.length * (500000 * (encodeZDefaultCell c).length + 50000000 * ((encodeVecNat x).length + 5)) := by
    intro L; induction L with
    | nil => simp [encodeFramedList]
    | cons m ms ih =>
      simp only [List.flatMap_cons, List.map_append, encodeFramedList_append, List.length_append, List.length_cons]
      have hm := hmask m
      linarith
  have h15 : nonEmptyMasks4Z.length = 15 := by decide
  have hres := hfm nonEmptyMasks4Z
  rw [h15] at hres
  linarith

private theorem splitZDynamicByPayoff_framed_length_le {d : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign) (c : ZDynamicCell) :
    (encodeFramedList ((splitZDynamicByPayoff dirs x v' c).map encodeZDynamicCell)).length ≤
      10000000 * (encodeZDynamicCell c).length + 1000000000 * ((encodeVecNat x).length + 5) := by
  unfold splitZDynamicByPayoff
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  have hoffs : ∀ r : Fin 4, (encZ (offs r)).length ≤ (encodeVecNat x).length + 2 :=
    fun r => encZ_signedCoordVal_length_le x (dirs r)
  have hc_parts : (encodeDBM c.dbm).length + (encZ c.wInt).length + (encodeRegime c.regime).length ≤
      (encodeZDynamicCell c).length := by
    unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
    have a1 : (encodeDBM c.dbm).length ≤ (frame (encodeDBM c.dbm)).length := by rw [frame_eq, List.length_append]; omega
    have a2 : (encZ c.wInt).length ≤ (frame (encZ c.wInt)).length := by rw [frame_eq, List.length_append]; omega
    omega
  have hmask : ∀ mask : ℕ,
      (encodeFramedList ((match restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let payGt16 : ℤ := if agree then 17 else 15
          let payEq16 : ℤ := if agree then 16 else 15
          match c.regime with
          | .constTau τ0 =>
            let target := offs m0 + τ0
            let cellGt : ZDynamicCell := { dbm := M.addLo m0.castSucc (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if target % 2 = 0 then
              [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addHi m0.castSucc ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]
          | .dynTau zAnc =>
            let diff := offs m0 - zAnc
            let cellGt : ZDynamicCell := { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if diff % 2 = 0 then
              [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]).map encodeZDynamicCell)).length ≤
      500000 * (encodeZDynamicCell c).length + 50000000 * ((encodeVecNat x).length + 5) := by
    intro mask
    cases hopt : restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
    | none => simp [encodeFramedList]
    | some M =>
      dsimp only
      have hM := encodeDBM_restrictArgmaxMaskZ_length_le Fin.castSucc offs c.dbm M mask ((encodeVecNat x).length + 2) hoffs hopt
      set m0 := minMask4Z mask
      have hoff0 := hoffs m0
      have hw1 := encZ_scalePayoffZ_length_le c.wInt (if maskAllAgreeZ dirs v' mask then 17 else 15) (by cases maskAllAgreeZ dirs v' mask <;> decide)
      have hw2 := encZ_scalePayoffZ_length_le c.wInt (if maskAllAgreeZ dirs v' mask then 16 else 15) (by cases maskAllAgreeZ dirs v' mask <;> decide)
      have hw3 := encZ_scalePayoffZ_length_le c.wInt 16 (by decide)
      have h1 : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
      rcases c with ⟨dbm, wInt, reg⟩
      cases reg with
      | constTau τ0 =>
        dsimp only
        have hreg_len : (encodeRegime (.constTau τ0)).length = (encZ τ0).length + 1 := by simp [encodeRegime]
        set target := offs m0 + τ0
        have htm := encZ_length_add_le (offs m0) τ0
        have hdiv1 := encZ_length_div_pos_le target (d := 2) (by norm_num)
        have hdiv2 := encZ_length_div_pos_le (target - 1) (d := 2) (by norm_num)
        have hsub1 := encZ_length_sub_le target 1
        have hadd1 := encZ_length_add_le (target / 2) 1
        simp only [Nat.cast_ofNat] at hdiv1 hdiv2
        have hlo1 := encodeDBM_addLo_length_le M m0.castSucc (target / 2 + 1)
        have hlo2 := encodeDBM_addLo_length_le M m0.castSucc (target / 2)
        have hhi2 := encodeDBM_addHi_length_le (M.addLo m0.castSucc (target / 2)) m0.castSucc (target / 2)
        have hhi3 := encodeDBM_addHi_length_le M m0.castSucc ((target - 1) / 2)
        have hp1 := pack3_length_le (encodeDBM (M.addLo m0.castSucc (target / 2 + 1))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encodeRegime (.constTau τ0))
        have hp2 := pack3_length_le (encodeDBM ((M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encodeRegime (.constTau τ0))
        have hp3 := pack3_length_le (encodeDBM (M.addHi m0.castSucc ((target - 1) / 2))) (encZ (scalePayoffZ wInt 16)) (encodeRegime (.constTau τ0))
        dsimp only at hc_parts hM hw1 hw2 hw3
        have hf1 := frame_length_le (pack3 (encodeDBM (M.addLo m0.castSucc (target / 2 + 1))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encodeRegime (.constTau τ0)))
        have hf2 := frame_length_le (pack3 (encodeDBM ((M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encodeRegime (.constTau τ0)))
        have hf3 := frame_length_le (pack3 (encodeDBM (M.addHi m0.castSucc ((target - 1) / 2))) (encZ (scalePayoffZ wInt 16)) (encodeRegime (.constTau τ0)))
        have hb1 : (frame (encodeZDynamicCell { dbm := M.addLo m0.castSucc (target / 2 + 1), wInt := scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15), regime := .constTau τ0 })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .constTau τ0 }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        have hb2 : (frame (encodeZDynamicCell { dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2), wInt := scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15), regime := .constTau τ0 })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .constTau τ0 }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        have hb3 : (frame (encodeZDynamicCell { dbm := M.addHi m0.castSucc ((target - 1) / 2), wInt := scalePayoffZ wInt 16, regime := .constTau τ0 })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .constTau τ0 }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        by_cases hpar : target % 2 = 0
        · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
          linarith
        · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
          linarith
      | dynTau zAnc =>
        dsimp only
        have hreg_len : (encodeRegime (.dynTau zAnc)).length = (encZ zAnc).length + 1 := by simp [encodeRegime]
        set diff := offs m0 - zAnc
        have hdm := encZ_length_sub_le (offs m0) zAnc
        have hdm2 := encZ_length_sub_le zAnc (offs m0)
        have hdm3 := encZ_length_sub_le (zAnc - offs m0) 1
        have hsub1 := encZ_length_sub_le diff 1
        have hdiv1 := encZ_length_div_pos_le diff (d := 2) (by norm_num)
        have hdiv2 := encZ_length_div_pos_le (zAnc - offs m0 - 1) (d := 2) (by norm_num)
        have hdiv3 := encZ_length_div_pos_le (diff - 1) (d := 2) (by norm_num)
        have hneg := encZ_length_neg_eq (diff / 2)
        simp only [Nat.cast_ofNat] at hdiv1 hdiv2 hdiv3
        have hd1 := encodeDBM_addDiff_length_le M (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2)
        have hd2a := encodeDBM_addDiff_length_le M m0.castSucc (Fin.last 4) (diff / 2)
        have hd2b := encodeDBM_addDiff_length_le (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)) (Fin.last 4) m0.castSucc (-(diff / 2))
        have hd3 := encodeDBM_addDiff_length_le M m0.castSucc (Fin.last 4) ((diff - 1) / 2)
        have hp1 := pack3_length_le (encodeDBM (M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encodeRegime (.dynTau zAnc))
        have hp2 := pack3_length_le (encodeDBM ((M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encodeRegime (.dynTau zAnc))
        have hp3 := pack3_length_le (encodeDBM (M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2))) (encZ (scalePayoffZ wInt 16)) (encodeRegime (.dynTau zAnc))
        dsimp only at hc_parts hM hw1 hw2 hw3
        have hf1 := frame_length_le (pack3 (encodeDBM (M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15))) (encodeRegime (.dynTau zAnc)))
        have hf2 := frame_length_le (pack3 (encodeDBM ((M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)))) (encZ (scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15))) (encodeRegime (.dynTau zAnc)))
        have hf3 := frame_length_le (pack3 (encodeDBM (M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2))) (encZ (scalePayoffZ wInt 16)) (encodeRegime (.dynTau zAnc)))
        have hb1 : (frame (encodeZDynamicCell { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2), wInt := scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 17 else 15), regime := .dynTau zAnc })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .dynTau zAnc }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        have hb2 : (frame (encodeZDynamicCell { dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)), wInt := scalePayoffZ wInt (if maskAllAgreeZ dirs v' mask then 16 else 15), regime := .dynTau zAnc })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .dynTau zAnc }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        have hb3 : (frame (encodeZDynamicCell { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2), wInt := scalePayoffZ wInt 16, regime := .dynTau zAnc })).length ≤
            150000 * (encodeZDynamicCell { dbm := dbm, wInt := wInt, regime := .dynTau zAnc }).length + 15000000 * ((encodeVecNat x).length + 5) := by change (frame (pack3 _ _ _)).length ≤ _; linarith
        by_cases hpar : diff % 2 = 0
        · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
          linarith
        · simp only [hpar, ↓reduceIte, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
            encodeFramedList_cons, encodeFramedList_nil, List.length_append, List.length_nil, add_zero]
          linarith
  have hfm : ∀ (L : List ℕ),
      (encodeFramedList ((L.flatMap fun mask =>
        match restrictArgmaxMaskZ Fin.castSucc offs c.dbm mask with
        | none => []
        | some M =>
          let m0 := minMask4Z mask
          let agree := maskAllAgreeZ dirs v' mask
          let payGt16 : ℤ := if agree then 17 else 15
          let payEq16 : ℤ := if agree then 16 else 15
          match c.regime with
          | .constTau τ0 =>
            let target := offs m0 + τ0
            let cellGt : ZDynamicCell := { dbm := M.addLo m0.castSucc (target / 2 + 1), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if target % 2 = 0 then
              [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addHi m0.castSucc ((target - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]
          | .dynTau zAnc =>
            let diff := offs m0 - zAnc
            let cellGt : ZDynamicCell := { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2), wInt := scalePayoffZ c.wInt payGt16, regime := c.regime }
            let cellEq : List ZDynamicCell := if diff % 2 = 0 then
              [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)), wInt := scalePayoffZ c.wInt payEq16, regime := c.regime }] else []
            let cellLt : ZDynamicCell := { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2), wInt := scalePayoffZ c.wInt 16, regime := c.regime }
            cellGt :: cellEq ++ [cellLt]).map encodeZDynamicCell)).length ≤
      L.length * (500000 * (encodeZDynamicCell c).length + 50000000 * ((encodeVecNat x).length + 5)) := by
    intro L; induction L with
    | nil => simp [encodeFramedList]
    | cons m ms ih =>
      simp only [List.flatMap_cons, List.map_append, encodeFramedList_append, List.length_append, List.length_cons]
      have hm := hmask m
      linarith
  have h15 : nonEmptyMasks4Z.length = 15 := by decide
  have hres := hfm nonEmptyMasks4Z
  rw [h15] at hres
  linarith

private theorem encodeFramedList_flatMap_splitDef_length_le {d : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign) (cs : List ZDefaultCell) :
    (encodeFramedList ((cs.flatMap (splitZDefaultByPayoff dirs x v')).map encodeZDefaultCell)).length ≤
      1000000000 * ((encodeFramedList (cs.map encodeZDefaultCell)).length + 1) * ((encodeVecNat x).length + 5) := by
  induction cs with
  | nil => simp [encodeFramedList]
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, encodeFramedList_append,
      encodeFramedList_cons, List.length_append]
    have hc := splitZDefaultByPayoff_framed_length_le dirs x v' c
    have hfr := frame_length_ge_add_one (encodeZDefaultCell c)
    nlinarith

private theorem encodeFramedList_flatMap_splitDyn_length_le {d : ℕ}
    (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign) (cs : List ZDynamicCell) :
    (encodeFramedList ((cs.flatMap (splitZDynamicByPayoff dirs x v')).map encodeZDynamicCell)).length ≤
      1000000000 * ((encodeFramedList (cs.map encodeZDynamicCell)).length + 1) * ((encodeVecNat x).length + 5) := by
  induction cs with
  | nil => simp [encodeFramedList]
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, encodeFramedList_append,
      encodeFramedList_cons, List.length_append]
    have hc := splitZDynamicByPayoff_framed_length_le dirs x v' c
    have hfr := frame_length_ge_add_one (encodeZDynamicCell c)
    nlinarith

private theorem roundZDefBucketBits_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (cs1 cs2 : List ZDefaultCell) :
    roundZDefBucketBits (encodeVecNat x) (encodeVecSign v')
      (pack2 (encodeDirs4 dirs) (encodeFramedList (cs1.map encodeZDefaultCell)))
      (pack2 (encodeDirs4 dirs) (encodeFramedList (cs2.map encodeZDefaultCell))) =
    pack2 (encodeDirs4 dirs) (encodeFramedList
      (((addZDefaultCellLists (cs1.flatMap (splitZDefaultByPayoff dirs x v')) cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)) := by
  unfold roundZDefBucketBits
  dsimp only
  simp only [fstBits_pack2, sndBits_pack2]
  have hsp := framedFlatMapBits_map_eq encodeZDefaultCell encodeZDefaultCell
    (bound := padGiga2 (encodeFramedList (cs1.map encodeZDefaultCell)) (encodeVecNat x))
    (fun c => splitZDefaultByPayoffBits (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') c)
    (splitZDefaultByPayoff dirs x v') cs1
    (fun c _ => splitZDefaultByPayoffBits_eq dirs x v' c)
    (by
      have h1 := encodeFramedList_flatMap_splitDef_length_le dirs x v' cs1
      have h2 := padGiga2_length_ge (encodeFramedList (cs1.map encodeZDefaultCell)) (encodeVecNat x)
      nlinarith)
  rw [hsp, addZCellListsPrunedBits_def_eq]

private theorem roundZDynBucketBits_eq {d : ℕ} (dep : ℕ) (dirs : Fin 4 → SignedCoord d)
    (dir5 : SignedCoord d) (x : Fin d → ℕ) (v' : Fin d → Sign) (cs1 cs2 : List ZDynamicCell) :
    roundZDynBucketBits (encodeVecNat x) (encodeVecSign v')
      (pack3 (unaryConst dep) (encodeDirs5 dirs dir5) (encodeFramedList (cs1.map encodeZDynamicCell)))
      (pack3 (unaryConst dep) (encodeDirs5 dirs dir5) (encodeFramedList (cs2.map encodeZDynamicCell))) =
    pack3 (unaryConst dep) (encodeDirs5 dirs dir5) (encodeFramedList
      (((addZDynamicCellLists (cs1.flatMap (splitZDynamicByPayoff dirs x v')) cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)) := by
  unfold roundZDynBucketBits
  dsimp only
  simp only [p3_1_pack3, p3_2_pack3, p3_3_pack3, encodeDirs5, fstBits_pack2]
  have hsp := framedFlatMapBits_map_eq encodeZDynamicCell encodeZDynamicCell
    (bound := padGiga2 (encodeFramedList (cs1.map encodeZDynamicCell)) (encodeVecNat x))
    (fun c => splitZDynamicByPayoffBits (encodeDirs4 dirs) (encodeVecNat x) (encodeVecSign v') c)
    (splitZDynamicByPayoff dirs x v') cs1
    (fun c _ => splitZDynamicByPayoffBits_eq dirs x v' c)
    (by
      have h1 := encodeFramedList_flatMap_splitDyn_length_le dirs x v' cs1
      have h2 := padGiga2_length_ge (encodeFramedList (cs1.map encodeZDynamicCell)) (encodeVecNat x)
      nlinarith)
  rw [hsp, addZCellListsPrunedBits_dyn_eq]

private theorem addZDefaultCellLists_framed_length_le (cs1 cs2 : List ZDefaultCell) :
    (encodeFramedList (((addZDefaultCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)).length ≤
      1000 * ((encodeFramedList (cs1.map encodeZDefaultCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) := by
  have hsub : (encodeFramedList (((addZDefaultCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)).length ≤
      (encodeFramedList ((addZDefaultCellLists cs1 cs2).map encodeZDefaultCell)).length :=
    encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.filter_sublist))
  suffices h : (encodeFramedList ((addZDefaultCellLists cs1 cs2).map encodeZDefaultCell)).length ≤
      1000 * ((encodeFramedList (cs1.map encodeZDefaultCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) by omega
  clear hsub
  unfold addZDefaultCellLists
  induction cs1 with
  | nil => simp [encodeFramedList]
  | cons c1 rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, encodeFramedList_append,
      encodeFramedList_cons, List.length_append]
    have hc1_le := frame_length_ge_add_one (encodeZDefaultCell c1)
    have hrow : (encodeFramedList ((cs2.map fun c2 =>
        { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, τ0 := c1.τ0 : ZDefaultCell }).map encodeZDefaultCell)).length ≤
        1000 * ((encodeZDefaultCell c1).length + 1) * ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) := by
      clear ih; induction cs2 with
      | nil => simp [encodeFramedList]
      | cons c2 r2 ih2 =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        have hdbm := encodeDBM_inter_length_le c1.dbm c2.dbm
        have hw := encZ_length_add_le c1.wInt c2.wInt
        have hp3 := pack3_length_le (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encZ c1.τ0)
        have hfr := frame_length_le (pack3 (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encZ c1.τ0))
        have hc1p : (encodeDBM c1.dbm).length + (encZ c1.wInt).length + (encZ c1.τ0).length ≤ (encodeZDefaultCell c1).length := by
          unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
          have a1 : (encodeDBM c1.dbm).length ≤ (frame (encodeDBM c1.dbm)).length := by rw [frame_eq, List.length_append]; omega
          have a2 : (encZ c1.wInt).length ≤ (frame (encZ c1.wInt)).length := by rw [frame_eq, List.length_append]; omega
          omega
        have hc2p : (encodeDBM c2.dbm).length + (encZ c2.wInt).length ≤ (encodeZDefaultCell c2).length := by
          unfold encodeZDefaultCell pack3 pack2; simp only [List.length_append]
          have a1 : (encodeDBM c2.dbm).length ≤ (frame (encodeDBM c2.dbm)).length := by rw [frame_eq, List.length_append]; omega
          have a2 : (encZ c2.wInt).length ≤ (frame (encZ c2.wInt)).length := by rw [frame_eq, List.length_append]; omega
          omega
        have hc2_fr := frame_length_ge_add_one (encodeZDefaultCell c2)
        have hcell_le : (frame (encodeZDefaultCell { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, τ0 := c1.τ0 })).length ≤
            1000 * ((encodeZDefaultCell c1).length + 1) * ((encodeZDefaultCell c2).length + 1) := by
          change (frame (pack3 _ _ _)).length ≤ _; nlinarith
        have hstep := Nat.mul_le_mul_left (1000 * ((encodeZDefaultCell c1).length + 1))
          (show ((encodeZDefaultCell c2).length + 1) + ((encodeFramedList (r2.map encodeZDefaultCell)).length + 1) ≤
            (frame (encodeZDefaultCell c2)).length + (encodeFramedList (r2.map encodeZDefaultCell)).length + 1 by omega)
        rw [Nat.mul_add] at hstep; linarith
    have hstep := Nat.mul_le_mul_right ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1)
      (Nat.mul_le_mul_left 1000
        (show ((encodeZDefaultCell c1).length + 1) + ((encodeFramedList (rest.map encodeZDefaultCell)).length + 1) ≤
          (frame (encodeZDefaultCell c1)).length + (encodeFramedList (rest.map encodeZDefaultCell)).length + 1 by omega))
    have hstep2 : 1000 * ((encodeZDefaultCell c1).length + 1) * ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) +
        1000 * ((encodeFramedList (rest.map encodeZDefaultCell)).length + 1) * ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) ≤
        1000 * ((frame (encodeZDefaultCell c1)).length + (encodeFramedList (rest.map encodeZDefaultCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) := by
      calc _ = 1000 * (((encodeZDefaultCell c1).length + 1) + ((encodeFramedList (rest.map encodeZDefaultCell)).length + 1)) * ((encodeFramedList (cs2.map encodeZDefaultCell)).length + 1) := by ring
        _ ≤ _ := hstep
    exact le_trans (Nat.add_le_add hrow ih) hstep2

private theorem addZDynamicCellLists_framed_length_le (cs1 cs2 : List ZDynamicCell) :
    (encodeFramedList (((addZDynamicCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)).length ≤
      1000 * ((encodeFramedList (cs1.map encodeZDynamicCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) := by
  have hsub : (encodeFramedList (((addZDynamicCellLists cs1 cs2).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)).length ≤
      (encodeFramedList ((addZDynamicCellLists cs1 cs2).map encodeZDynamicCell)).length :=
    encodeFramedList_length_mono_sublist (List.Sublist.map _ (List.filter_sublist))
  suffices h : (encodeFramedList ((addZDynamicCellLists cs1 cs2).map encodeZDynamicCell)).length ≤
      1000 * ((encodeFramedList (cs1.map encodeZDynamicCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) by omega
  clear hsub
  unfold addZDynamicCellLists
  induction cs1 with
  | nil => simp [encodeFramedList]
  | cons c1 rest ih =>
    simp only [List.flatMap_cons, List.map_cons, List.map_append, encodeFramedList_append,
      encodeFramedList_cons, List.length_append]
    have hc1_le := frame_length_ge_add_one (encodeZDynamicCell c1)
    have hrow : (encodeFramedList ((cs2.map fun c2 =>
        { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, regime := c1.regime : ZDynamicCell }).map encodeZDynamicCell)).length ≤
        1000 * ((encodeZDynamicCell c1).length + 1) * ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) := by
      clear ih; induction cs2 with
      | nil => simp [encodeFramedList]
      | cons c2 r2 ih2 =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append]
        have hdbm := encodeDBM_inter_length_le c1.dbm c2.dbm
        have hw := encZ_length_add_le c1.wInt c2.wInt
        have hp3 := pack3_length_le (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encodeRegime c1.regime)
        have hfr := frame_length_le (pack3 (encodeDBM (dbmInter c1.dbm c2.dbm)) (encZ (c1.wInt + c2.wInt)) (encodeRegime c1.regime))
        have hc1p : (encodeDBM c1.dbm).length + (encZ c1.wInt).length + (encodeRegime c1.regime).length ≤ (encodeZDynamicCell c1).length := by
          unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
          have a1 : (encodeDBM c1.dbm).length ≤ (frame (encodeDBM c1.dbm)).length := by rw [frame_eq, List.length_append]; omega
          have a2 : (encZ c1.wInt).length ≤ (frame (encZ c1.wInt)).length := by rw [frame_eq, List.length_append]; omega
          omega
        have hc2p : (encodeDBM c2.dbm).length + (encZ c2.wInt).length ≤ (encodeZDynamicCell c2).length := by
          unfold encodeZDynamicCell pack3 pack2; simp only [List.length_append]
          have a1 : (encodeDBM c2.dbm).length ≤ (frame (encodeDBM c2.dbm)).length := by rw [frame_eq, List.length_append]; omega
          have a2 : (encZ c2.wInt).length ≤ (frame (encZ c2.wInt)).length := by rw [frame_eq, List.length_append]; omega
          omega
        have hc2_fr := frame_length_ge_add_one (encodeZDynamicCell c2)
        have hcell_le : (frame (encodeZDynamicCell { dbm := dbmInter c1.dbm c2.dbm, wInt := c1.wInt + c2.wInt, regime := c1.regime })).length ≤
            1000 * ((encodeZDynamicCell c1).length + 1) * ((encodeZDynamicCell c2).length + 1) := by
          change (frame (pack3 _ _ _)).length ≤ _; nlinarith
        have hstep := Nat.mul_le_mul_left (1000 * ((encodeZDynamicCell c1).length + 1))
          (show ((encodeZDynamicCell c2).length + 1) + ((encodeFramedList (r2.map encodeZDynamicCell)).length + 1) ≤
            (frame (encodeZDynamicCell c2)).length + (encodeFramedList (r2.map encodeZDynamicCell)).length + 1 by omega)
        rw [Nat.mul_add] at hstep; linarith
    have hstep := Nat.mul_le_mul_right ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1)
      (Nat.mul_le_mul_left 1000
        (show ((encodeZDynamicCell c1).length + 1) + ((encodeFramedList (rest.map encodeZDynamicCell)).length + 1) ≤
          (frame (encodeZDynamicCell c1)).length + (encodeFramedList (rest.map encodeZDynamicCell)).length + 1 by omega))
    have hstep2 : 1000 * ((encodeZDynamicCell c1).length + 1) * ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) +
        1000 * ((encodeFramedList (rest.map encodeZDynamicCell)).length + 1) * ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) ≤
        1000 * ((frame (encodeZDynamicCell c1)).length + (encodeFramedList (rest.map encodeZDynamicCell)).length + 1) *
        ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) := by
      calc _ = 1000 * (((encodeZDynamicCell c1).length + 1) + ((encodeFramedList (rest.map encodeZDynamicCell)).length + 1)) * ((encodeFramedList (cs2.map encodeZDynamicCell)).length + 1) := by ring
        _ ≤ _ := hstep
    exact le_trans (Nat.add_le_add hrow ih) hstep2

theorem roundZUpdatePrunedBits_eq {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (zst zstRet : ZCompressedState N d D) :
    roundZUpdatePrunedBits (encodeVecNat x) (encodeVecSign v')
      (encodeZState zst) (encodeZState zstRet) =
    encodeZState (roundZUpdatePruned x v' zst zstRet) := by
  unfold roundZUpdatePrunedBits encodeZState roundZUpdatePruned
  dsimp only
  simp only [fstBits_pack2, sndBits_pack2]
  have hdef_zip : List.zipWith (roundZDefBucketBits (encodeVecNat x) (encodeVecSign v'))
      ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
      ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell))) =
      (allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList
        (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
          (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)) := by
    have haux : ∀ (L : List (Fin 4 → SignedCoord d)),
        List.zipWith (roundZDefBucketBits (encodeVecNat x) (encodeVecSign v'))
          (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
          (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell))) =
        L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList
          (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
            (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)) := by
      intro L; induction L with
      | nil => rfl
      | cons dirs rest ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, roundZDefBucketBits_eq, ih]
    exact haux (allDirs4 d)
  have hdyn_zip : List.zipWith (roundZDynBucketBits (encodeVecNat x) (encodeVecSign v'))
      ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
      ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) =
      (allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
        (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
          (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)) := by
    have haux : ∀ (L : List (Fin D × (Fin 4 → SignedCoord d) × SignedCoord d)),
        List.zipWith (roundZDynBucketBits (encodeVecNat x) (encodeVecSign v'))
          (L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
          (L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) =
        L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
          (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
            (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)) := by
      intro L; induction L with
      | nil => rfl
      | cons k rest ih =>
        simp only [List.map_cons, List.zipWith_cons_cons, roundZDynBucketBits_eq, ih]
    exact haux (allDynKeys d D)
  have hdef_len : ∀ (L : List (Fin 4 → SignedCoord d)),
      (encodeFramedList (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList
        (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
          (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)))).length ≤
      10000000000000 *
        ((encodeFramedList (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length + 1) *
        ((encodeFramedList (L.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))).length + 1) *
        ((encodeVecNat x).length + 5) := by
    intro L; induction L with
    | nil => simp [encodeFramedList]
    | cons dirs rest ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append]
      have hsp := encodeFramedList_flatMap_splitDef_length_le dirs x v' (zst.defaultCells dirs)
      have hadd := addZDefaultCellLists_framed_length_le ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v')) (zstRet.defaultCells dirs)
      have hp2 := pack2_length_le (encodeDirs4 dirs) (encodeFramedList
        (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
          (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell))
      have hfr := frame_length_le (pack2 (encodeDirs4 dirs) (encodeFramedList
        (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
          (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)))
      have hb1 : (encodeDirs4 dirs).length + (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length + 1 ≤
          (frame (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length := by
        have a0 := frame_length_ge_add_one (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
        have a1 := pack2_length_ge_add (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))
        omega
      have hb2 : (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)).length + 1 ≤
          (frame (pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))).length := by
        have a0 := frame_length_ge_add_one (pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))
        have a1 := pack2_length_ge_add (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell))
        omega
      set A1 := (frame (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length
      set A2 := (encodeFramedList (rest.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length
      set B1 := (frame (pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))).length
      set B2 := (encodeFramedList (rest.map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))).length
      set X := (encodeVecNat x).length + 5
      have hcur : (frame (pack2 (encodeDirs4 dirs) (encodeFramedList
          (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
            (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)))).length ≤
          10000000000000 * A1 * B1 * X := by
        have h1 : (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length + 1 ≤ A1 := by omega
        have h2 : (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)).length + 1 ≤ B1 := by omega
        have h3 : (encodeDirs4 dirs).length ≤ A1 := by omega
        have hsp' : (encodeFramedList (((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v')).map encodeZDefaultCell)).length + 1 ≤
            1000000001 * A1 * X := by
          have := Nat.mul_le_mul_right X (Nat.mul_le_mul_left 1000000000 h1)
          have hA1 : 1 ≤ A1 := by omega
          have hX : 1 ≤ X := by omega
          have : 1 ≤ A1 * X := Nat.mul_pos hA1 hX
          linarith
        have hadd' : (encodeFramedList (((addZDefaultCellLists ((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v'))
            (zstRet.defaultCells dirs)).filter fun c => c.dbm.isNonEmpty).map encodeZDefaultCell)).length ≤
            1000 * (1000000001 * A1 * X) * B1 := by
          calc _ ≤ 1000 * ((encodeFramedList (((zst.defaultCells dirs).flatMap (splitZDefaultByPayoff dirs x v')).map encodeZDefaultCell)).length + 1) *
                ((encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)).length + 1) := hadd
            _ ≤ 1000 * (1000000001 * A1 * X) * B1 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hsp') h2
        have hA1 : 1 ≤ A1 := by omega
        have hB1 : 1 ≤ B1 := by omega
        have hX : 1 ≤ X := by omega
        have hABX : A1 ≤ A1 * B1 * X := by
          calc A1 = A1 * 1 * 1 := by ring
            _ ≤ A1 * B1 * X := Nat.mul_le_mul (Nat.mul_le_mul_left A1 hB1) hX
        have h1ABX : 1 ≤ A1 * B1 * X := le_trans hA1 hABX
        linarith
      have hcomb : A1 * B1 + (A2 + 1) * (B2 + 1) ≤ (A1 + A2 + 1) * (B1 + B2 + 1) := by nlinarith
      have hcomb2 := Nat.mul_le_mul_right X (Nat.mul_le_mul_left 10000000000000 hcomb)
      linarith
  have hdyn_len : ∀ (L : List (Fin D × (Fin 4 → SignedCoord d) × SignedCoord d)),
      (encodeFramedList (L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
        (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
          (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)))).length ≤
      10000000000000 *
        ((encodeFramedList (L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length + 1) *
        ((encodeFramedList (L.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length + 1) *
        ((encodeVecNat x).length + 5) := by
    intro L; induction L with
    | nil => simp [encodeFramedList]
    | cons k rest ih =>
      simp only [List.map_cons, encodeFramedList_cons, List.length_append]
      have hsp := encodeFramedList_flatMap_splitDyn_length_le k.2.1 x v' (zst.dynamicCells k.1 k.2.1 k.2.2)
      have hadd := addZDynamicCellLists_framed_length_le ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v')) (zstRet.dynamicCells k.1 k.2.1 k.2.2)
      have hp3 := pack3_length_le (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
        (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
          (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell))
      have hfr := frame_length_le (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
        (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
          (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)))
      have hb1 : (unaryConst k.1.val).length + (encodeDirs5 k.2.1 k.2.2).length + (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length + 1 ≤
          (frame (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length := by
        have a0 := frame_length_ge_add_one (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
        have a1 := pack3_length_ge_add (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))
        omega
      have hb2 : (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length + 1 ≤
          (frame (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length := by
        have a0 := frame_length_ge_add_one (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
        have a1 := pack3_length_ge_add (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))
        omega
      set A1 := (frame (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
      set A2 := (encodeFramedList (rest.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
      set B1 := (frame (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
      set B2 := (encodeFramedList (rest.map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
      set X := (encodeVecNat x).length + 5
      have hcur : (frame (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList
          (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
            (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)))).length ≤
          10000000000000 * A1 * B1 * X := by
        have h1 : (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length + 1 ≤ A1 := by omega
        have h2 : (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length + 1 ≤ B1 := by omega
        have h3 : (unaryConst k.1.val).length + (encodeDirs5 k.2.1 k.2.2).length ≤ A1 := by omega
        have hsp' : (encodeFramedList (((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v')).map encodeZDynamicCell)).length + 1 ≤
            1000000001 * A1 * X := by
          have := Nat.mul_le_mul_right X (Nat.mul_le_mul_left 1000000000 h1)
          have hA1 : 1 ≤ A1 := by omega
          have hX : 1 ≤ X := by omega
          have : 1 ≤ A1 * X := Nat.mul_pos hA1 hX
          linarith
        have hadd' : (encodeFramedList (((addZDynamicCellLists ((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v'))
            (zstRet.dynamicCells k.1 k.2.1 k.2.2)).filter fun c => c.dbm.isNonEmpty).map encodeZDynamicCell)).length ≤
            1000 * (1000000001 * A1 * X) * B1 := by
          calc _ ≤ 1000 * ((encodeFramedList (((zst.dynamicCells k.1 k.2.1 k.2.2).flatMap (splitZDynamicByPayoff k.2.1 x v')).map encodeZDynamicCell)).length + 1) *
                ((encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length + 1) := hadd
            _ ≤ 1000 * (1000000001 * A1 * X) * B1 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 1000 hsp') h2
        have hA1 : 1 ≤ A1 := by omega
        have hB1 : 1 ≤ B1 := by omega
        have hX : 1 ≤ X := by omega
        have hABX : A1 ≤ A1 * B1 * X := by
          calc A1 = A1 * 1 * 1 := by ring
            _ ≤ A1 * B1 * X := Nat.mul_le_mul (Nat.mul_le_mul_left A1 hB1) hX
        have h1ABX : 1 ≤ A1 * B1 * X := le_trans hA1 hABX
        linarith
      have hcomb : A1 * B1 + (A2 + 1) * (B2 + 1) ≤ (A1 + A2 + 1) * (B1 + B2 + 1) := by nlinarith
      have hcomb2 := Nat.mul_le_mul_right X (Nat.mul_le_mul_left 10000000000000 hcomb)
      linarith
  rw [framedZipWithBits_eq (by simp) (by
    rw [hdef_zip]
    have h1 := hdef_len (allDirs4 d)
    have h2 := padGiga2_length_ge
      (mulUnary
        (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))) ++ unaryConst 1)
        (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell))) ++ unaryConst 1))
      (pad1024 (encodeVecNat x))
    simp only [mulUnary_length, pad1024_length, List.length_append, unaryConst_length] at h2
    set A := (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))).length
    set B := (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zstRet.defaultCells dirs).map encodeZDefaultCell)))).length
    set X := (encodeVecNat x).length
    have hAB : 1 ≤ (A + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos A) (Nat.succ_pos B)
    have hA : A ≤ (A + 1) * (B + 1) := le_trans (Nat.le_succ A) (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
    have hB : B ≤ (A + 1) * (B + 1) := le_trans (Nat.le_succ B) (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
    have hstep1 : 10000000000000 * (A + 1) * (B + 1) * (X + 5) + 3 * A + 3 * B + 12 ≤
        100000000000000 * ((A + 1) * (B + 1)) * (X + 5) := by
      have h18 : 3 * A + 3 * B + 12 ≤ 18 * ((A + 1) * (B + 1)) := by linarith
      have : 3 * A + 3 * B + 12 ≤ 18 * ((A + 1) * (B + 1)) * (X + 5) :=
        le_trans h18 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      linarith
    have hstep2 : 100000000000000 * ((A + 1) * (B + 1)) * (X + 5) ≤
        1000000000000 * ((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1) := by
      have hm1 : ((A + 1) * (B + 1)) ≤ ((A + 1) * (B + 1) + 1) := Nat.le_succ _
      have hm2 : 100 * (X + 5) ≤ 1024 * X + 1024 + 1 := by linarith
      have hm3 := Nat.mul_le_mul hm1 hm2
      calc 100000000000000 * ((A + 1) * (B + 1)) * (X + 5)
          = 1000000000000 * (((A + 1) * (B + 1)) * (100 * (X + 5))) := by ring
        _ ≤ 1000000000000 * (((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1)) := Nat.mul_le_mul_left _ hm3
        _ = 1000000000000 * ((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1) := by ring
    linarith)]
  rw [framedZipWithBits_eq (by simp) (by
    rw [hdyn_zip]
    have h1 := hdyn_len (allDynKeys d D)
    have h2 := padGiga2_length_ge
      (mulUnary
        (encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) ++ unaryConst 1)
        (encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))) ++ unaryConst 1))
      (pad1024 (encodeVecNat x))
    simp only [mulUnary_length, pad1024_length, List.length_append, unaryConst_length] at h2
    set A := (encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
    set B := (encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2) (encodeFramedList ((zstRet.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))).length
    set X := (encodeVecNat x).length
    have hAB : 1 ≤ (A + 1) * (B + 1) := Nat.mul_pos (Nat.succ_pos A) (Nat.succ_pos B)
    have hA : A ≤ (A + 1) * (B + 1) := le_trans (Nat.le_succ A) (Nat.le_mul_of_pos_right _ (Nat.succ_pos B))
    have hB : B ≤ (A + 1) * (B + 1) := le_trans (Nat.le_succ B) (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
    have hstep1 : 10000000000000 * (A + 1) * (B + 1) * (X + 5) + 3 * A + 3 * B + 12 ≤
        100000000000000 * ((A + 1) * (B + 1)) * (X + 5) := by
      have h18 : 3 * A + 3 * B + 12 ≤ 18 * ((A + 1) * (B + 1)) := by linarith
      have : 3 * A + 3 * B + 12 ≤ 18 * ((A + 1) * (B + 1)) * (X + 5) :=
        le_trans h18 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      linarith
    have hstep2 : 100000000000000 * ((A + 1) * (B + 1)) * (X + 5) ≤
        1000000000000 * ((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1) := by
      have hm1 : ((A + 1) * (B + 1)) ≤ ((A + 1) * (B + 1) + 1) := Nat.le_succ _
      have hm2 : 100 * (X + 5) ≤ 1024 * X + 1024 + 1 := by linarith
      have hm3 := Nat.mul_le_mul hm1 hm2
      calc 100000000000000 * ((A + 1) * (B + 1)) * (X + 5)
          = 1000000000000 * (((A + 1) * (B + 1)) * (100 * (X + 5))) := by ring
        _ ≤ 1000000000000 * (((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1)) := Nat.mul_le_mul_left _ hm3
        _ = 1000000000000 * ((A + 1) * (B + 1) + 1) * (1024 * X + 1024 + 1) := by ring
    linarith)]
  rw [hdef_zip, hdyn_zip]

end BitPolyFearnleyState
end EntropyGames.TM2
