import EntropyGames.TM2.BitPolyFearnleyRec
import EntropyGames.TM2.BitPolyOracleEval
import EntropyGames.TM2.BitPolyRatSolver

/-!
# Bit-Level Monolithic Zero-Oracle Fearnley Contraction Solver (`Turing.FinTM2`)

This module compiles the explicit-call-stack Fearnley contraction solver
(`BitPolyFearnleyRec.solverStep`) and the integer/rational zero-oracle monolithic
entropy-game solvers into `BitPoly` bitstring functions and applies
`BitStackTM.bitPoly_soundness_time_space` to obtain single concrete finite-alphabet
`Turing.FinTM2` machines with simultaneous polynomial bit-time and peak stack space.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleySolver

open BitPolyAlgebra BitPolyArith EntropyGames.BitPolyFaddeev
open EntropyGames
open EntropyGames.Fearnley
open EntropyGames.TM2.BitPolyDyadicBits
open EntropyGames.TM2.BitPolyFearnleyPrim
open EntropyGames.TM2.BitPolyFearnleyDBM
open EntropyGames.TM2.BitPolyFearnleyState
open EntropyGames.TM2.BitPolyFearnleyEllipsoid
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyFearnleyRec
open EntropyGames.TM2.BitPolyInputParse
open EntropyGames.TM2.BitPolyOracleEval
open EntropyGames.TM2.BitPolyRatSolver

/-! ## 0. Small Unary & Framed-List Utilities -/

private lemma clampedLoop_eq_fixedLoop_of_drop {bound : List Bool}
    {step : List Bool → List Bool → List Bool} {init clock : List Bool}
    (h : ∀ k ≤ clock.length, (fixedLoop step init (clock.drop k)).length ≤ bound.length) :
    clampedLoop bound step init clock = fixedLoop step init clock := by
  unfold clampedLoop
  induction clock with
  | nil => exact List.take_of_length_le (h 0 (le_refl _))
  | cons b cs ih =>
    simp only [fixedLoop]
    rw [ih (fun k hk => by simpa [List.drop_succ_cons] using h (k + 1) (Nat.succ_le_succ hk))]
    exact List.take_of_length_le (h 0 (Nat.zero_le _))

private lemma natToBin_succ (m : ℕ) :
    natToBin (m + 1) = (decide ((m + 1) % 2 = 1)) :: natToBin ((m + 1) / 2) := by
  conv_lhs => unfold natToBin
  simp only [List.cons.injEq, and_true]
  cases h : ((m + 1) % 2 == 1) <;> simp_all

private lemma encodeInt_natCast (n : ℕ) :
    BitPolyFearnleyPrim.encodeInt (n : ℤ) = false :: natToBin n := by
  unfold BitPolyFearnleyPrim.encodeInt
  simp [Int.natAbs_natCast]

private lemma natToBin_length_eq : ∀ n : ℕ, n ≠ 0 → (natToBin n).length = Nat.log2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [natToBin_succ, List.length_cons]
    by_cases h1 : m = 0
    · subst h1; have h0 : (0 + 1) / 2 = 0 := rfl; rw [h0]; simp [natToBin, Nat.log2]; rfl
    · have h2 : 2 ≤ m + 1 := by omega
      have hdiv : (m + 1) / 2 ≠ 0 := by omega
      have hrec := ih ((m + 1) / 2) (by omega) hdiv
      rw [hrec]
      conv_rhs => rw [Nat.log2_def]
      simp [h2]

private lemma natToBin_length_mono {a b : ℕ} (h : a ≤ b) :
    (natToBin a).length ≤ (natToBin b).length := by
  by_cases ha : a = 0
  · subst ha; simp [natToBin]
  · have hb : b ≠ 0 := by omega
    rw [natToBin_length_eq a ha, natToBin_length_eq b hb, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    have := Nat.log_mono_right (b := 2) h
    omega

/-- Unary check `xs ≠ []` via `fixedLoop` (returns `[true]` if `xs ≠ []`, `[]` if `xs = []`). -/
def nonNilBits (xs : List Bool) : List Bool :=
  fixedLoop (fun _ _ => [true]) [] xs

theorem BitPoly.nonNilBits {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleySolver.nonNilBits (xs v)) := by
  refine (BitPoly.fixedLoop 1 0 hxs (BitPoly.const []) (BitPoly.const [true]) ?_).of_eq fun _ => rfl
  intro c _; cases c <;> simp [fixedLoop]

theorem nonNilBits_eq (xs : List Bool) :
    nonNilBits xs = if xs = [] then [] else [true] := by
  cases xs with
  | nil => simp [nonNilBits, fixedLoop]
  | cons _ _ => simp [nonNilBits, fixedLoop]


/-- Convert any bitstring `u` into canonical unary `unaryConst u.length` (all `true`s). -/
def toUnaryBits (u : List Bool) : List Bool :=
  mulUnary u [true]

theorem BitPoly.toUnaryBits {m : ℕ} {u : (Fin m → List Bool) → List Bool} (hu : BitPoly u) :
    BitPoly (fun v => BitPolyFearnleySolver.toUnaryBits (u v)) :=
  BitPolyFearnleyState.BitPoly.mulUnary hu (BitPoly.const [true])

theorem toUnaryBits_eq (u : List Bool) :
    toUnaryBits u = unaryConst u.length := by
  unfold toUnaryBits mulUnary unaryConst
  induction u with
  | nil => simp [fixedLoop]
  | cons _ us ih => simp [fixedLoop, ih, List.replicate_succ']

/-- Unary `max` of two arbitrary lists (by length), returning the longer list. -/
def maxUnaryLen (a b : List Bool) : List Bool :=
  bitIf (nonNilBits (dropUnary b a)) a b

theorem BitPoly.maxUnaryLen {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleySolver.maxUnaryLen (a v) (b v)) :=
  BitPoly.bitIf (BitPoly.nonNilBits (BitPolyDyadicBits.dropUnary_bitPoly hb ha)) ha hb

theorem maxUnaryLen_length (a b : List Bool) :
    (maxUnaryLen a b).length = max a.length b.length := by
  unfold maxUnaryLen
  rw [nonNilBits_eq, dropUnary_eq]
  by_cases h : a.length ≤ b.length
  · have hd : a.drop b.length = [] := List.drop_eq_nil_of_le h
    simp [hd, bitIf, max_eq_right h]
  · have hne : a.drop b.length ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_drop, List.length_nil] at this; omega
    simp [hne, bitIf, max_eq_left (Nat.le_of_not_ge h)]

theorem maxUnaryLen_eq (m n : ℕ) :
    maxUnaryLen (unaryConst m) (unaryConst n) = unaryConst (max m n) := by
  unfold maxUnaryLen
  rw [nonNilBits_eq, dropUnary_eq]
  by_cases h : m ≤ n
  · have hd : (unaryConst m).drop (unaryConst n).length = [] := by
      apply List.drop_eq_nil_of_le; simp [unaryConst_length]; exact h
    rw [hd]; simp [bitIf, max_eq_right h]
  · have hne : (unaryConst m).drop (unaryConst n).length ≠ [] := by
      intro h0
      have := congrArg List.length h0
      simp only [List.length_drop, List.length_nil, unaryConst_length] at this; omega
    simp only [hne, ↓reduceIte, bitIf, max_eq_left (Nat.le_of_not_ge h)]

/-- `s.length ^ 5` in unary. -/
def pow5Unary (s : List Bool) : List Bool :=
  let s2 := mulUnary s s
  let s4 := mulUnary s2 s2
  mulUnary s4 s

theorem BitPoly.pow5Unary {m : ℕ} {s : (Fin m → List Bool) → List Bool} (hs : BitPoly s) :
    BitPoly (fun v => BitPolyFearnleySolver.pow5Unary (s v)) := by
  have h2 := BitPolyFearnleyState.BitPoly.mulUnary hs hs
  have h4 := BitPolyFearnleyState.BitPoly.mulUnary h2 h2
  exact BitPolyFearnleyState.BitPoly.mulUnary h4 hs

theorem pow5Unary_length (s : List Bool) : (pow5Unary s).length = s.length ^ 5 := by
  unfold pow5Unary; simp only [mulUnary_length]; ring

/-- `s.length ^ 30` in unary. -/
def pow30Unary (s : List Bool) : List Bool :=
  let s2 := mulUnary s s
  let s4 := mulUnary s2 s2
  let s8 := mulUnary s4 s4
  let s16 := mulUnary s8 s8
  let s14 := mulUnary s8 (mulUnary s4 s2)
  mulUnary s16 s14

theorem BitPoly.pow30Unary {m : ℕ} {s : (Fin m → List Bool) → List Bool} (hs : BitPoly s) :
    BitPoly (fun v => BitPolyFearnleySolver.pow30Unary (s v)) := by
  have h2 := BitPolyFearnleyState.BitPoly.mulUnary hs hs
  have h4 := BitPolyFearnleyState.BitPoly.mulUnary h2 h2
  have h8 := BitPolyFearnleyState.BitPoly.mulUnary h4 h4
  have h16 := BitPolyFearnleyState.BitPoly.mulUnary h8 h8
  have h14 := BitPolyFearnleyState.BitPoly.mulUnary h8 (BitPolyFearnleyState.BitPoly.mulUnary h4 h2)
  exact BitPolyFearnleyState.BitPoly.mulUnary h16 h14

theorem pow30Unary_length (s : List Bool) : (pow30Unary s).length = s.length ^ 30 := by
  unfold pow30Unary; simp only [mulUnary_length]; ring

/-- `s.length ^ 80` in unary. -/
def pow80Unary (s : List Bool) : List Bool :=
  let s2 := mulUnary s s
  let s4 := mulUnary s2 s2
  let s8 := mulUnary s4 s4
  let s16 := mulUnary s8 s8
  let s32 := mulUnary s16 s16
  let s64 := mulUnary s32 s32
  mulUnary s64 s16

theorem BitPoly.pow80Unary {m : ℕ} {s : (Fin m → List Bool) → List Bool} (hs : BitPoly s) :
    BitPoly (fun v => BitPolyFearnleySolver.pow80Unary (s v)) := by
  have h2 := BitPolyFearnleyState.BitPoly.mulUnary hs hs
  have h4 := BitPolyFearnleyState.BitPoly.mulUnary h2 h2
  have h8 := BitPolyFearnleyState.BitPoly.mulUnary h4 h4
  have h16 := BitPolyFearnleyState.BitPoly.mulUnary h8 h8
  have h32 := BitPolyFearnleyState.BitPoly.mulUnary h16 h16
  have h64 := BitPolyFearnleyState.BitPoly.mulUnary h32 h32
  exact BitPolyFearnleyState.BitPoly.mulUnary h64 h16

theorem pow80Unary_length (s : List Bool) : (pow80Unary s).length = s.length ^ 80 := by
  unfold pow80Unary; simp only [mulUnary_length]; ring

/-- Length of a framed list in unary (`unaryConst L.length`). -/
def framedLenUnaryBits (xs : List Bool) : List Bool :=
  framedFoldBits (pad1024 xs) (fun acc _ => true :: acc) [] xs

theorem BitPoly.framedLenUnaryBits {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleySolver.framedLenUnaryBits (xs v)) :=
  (BitPolyFearnleyState.BitPoly.framedFoldBits
    (BitPolyFearnleyState.BitPoly.pad1024 hxs) (BitPoly.const []) hxs
    (BitPoly.cons true (BitPoly.proj 0))).of_eq fun _ => rfl

private lemma encodeFramedList_drop_length_le (L : List (List Bool)) (k : ℕ) :
    (encodeFramedList (L.drop k)).length ≤ (encodeFramedList L).length := by
  induction L generalizing k with
  | nil => simp [encodeFramedList]
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, encodeFramedList_cons, List.length_append]
      have := ih k'; omega

private lemma length_le_encodeFramedList (L : List (List Bool)) :
    L.length ≤ (encodeFramedList L).length := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons x xs ih =>
    simp only [encodeFramedList_cons, List.length_append, List.length_cons]
    have hfr : 1 ≤ (frame x).length := by
      rw [frame_eq, List.length_append]
      unfold EntropyGames.encodeNat
      simp only [List.length_append, List.length_cons]
      omega
    omega

theorem framedLenUnaryBits_eq (L : List (List Bool)) :
    framedLenUnaryBits (encodeFramedList L) = unaryConst L.length := by
  unfold framedLenUnaryBits
  have hfold_eq : ∀ (n : ℕ) (M : List (List Bool)),
      M.foldl (fun acc _ => true :: acc) (unaryConst n) = unaryConst (n + M.length) := by
    intro n M; induction M generalizing n with
    | nil => simp [unaryConst]
    | cons _ _ ihM =>
      simp only [List.foldl_cons, List.length_cons]
      have h1 : true :: unaryConst n = unaryConst (n + 1) := by
        simp [unaryConst, List.replicate_succ]
      rw [h1, ihM]; congr 1; omega
  rw [framedFoldBits_eq (by
    intro k hk
    have h1 := pack2_length_le (encodeFramedList (L.drop k))
      ((L.take k).foldl (fun acc _ => true :: acc) [])
    have h2 := encodeFramedList_drop_length_le L k
    have h3 : ((L.take k).foldl (fun acc _ => true :: acc) []).length = (L.take k).length := by
      have h0 : ([] : List Bool) = unaryConst 0 := rfl
      rw [h0, hfold_eq 0 (L.take k), unaryConst_length, zero_add]
    have h4 : (L.take k).length ≤ (encodeFramedList L).length :=
      le_trans (by simp) (length_le_encodeFramedList L)
    have hbd := pad1024_length (encodeFramedList L)
    omega)]
  have h0 : ([] : List Bool) = unaryConst 0 := rfl
  rw [h0, hfold_eq 0 L, zero_add]

/-- Halve a unary number (`unaryConst (n / 2)` from `unaryConst n`). -/
def halfUnaryBits (u : List Bool) : List Bool :=
  let step : List Bool → List Bool → List Bool := fun _ acc =>
    let parity := fstBits acc
    let res := sndBits acc
    bitIf parity (pack2 [] (true :: res)) (pack2 [true] res)
  sndBits (clampedLoop (pad1024 u) step (pack2 [] []) u)

theorem BitPoly.halfUnaryBits {m : ℕ} {u : (Fin m → List Bool) → List Bool} (hu : BitPoly u) :
    BitPoly (fun v => BitPolyFearnleySolver.halfUnaryBits (u v)) := by
  have hacc := BitPoly.proj (m := m + 2) 1
  have hpar := BitPolyFearnleyPrim.BitPoly.fstBits hacc
  have hres := BitPolyFearnleyPrim.BitPoly.sndBits hacc
  have hstep := BitPoly.bitIf hpar
    (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.const []) (BitPoly.cons true hres))
    (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.const [true]) hres)
  exact BitPolyFearnleyPrim.BitPoly.sndBits
    ((BitPolyFearnleyPrim.BitPoly.clampedLoop
      (BitPolyFearnleyState.BitPoly.pad1024 hu) hu (BitPoly.const (pack2 [] [])) hstep).of_eq fun _ => rfl)

theorem halfUnaryBits_eq (n : ℕ) :
    halfUnaryBits (unaryConst n) = unaryConst (n / 2) := by
  unfold halfUnaryBits
  dsimp only
  set bd := pad1024 (unaryConst n)
  set step : List Bool → List Bool → List Bool := fun _ acc =>
    let parity := fstBits acc
    let res := sndBits acc
    bitIf parity (pack2 [] (true :: res)) (pack2 [true] res)
  have hfix : ∀ k : ℕ,
      fixedLoop step (pack2 [] []) (unaryConst k) =
        pack2 (if k % 2 = 1 then [true] else []) (unaryConst (k / 2)) := by
    intro k
    induction k with
    | zero => simp [unaryConst, fixedLoop]
    | succ k' ih =>
      have hsucc : unaryConst (k' + 1) = true :: unaryConst k' := rfl
      rw [hsucc, fixedLoop, ih]
      dsimp only [step]
      simp only [fstBits_pack2, sndBits_pack2]
      by_cases hodd : k' % 2 = 1
      · have hev : (k' + 1) % 2 ≠ 1 := by omega
        have hdiv : (k' + 1) / 2 = k' / 2 + 1 := by omega
        simp [hodd, hev, hdiv, bitIf, unaryConst, List.replicate_succ]
      · have hodd' : (k' + 1) % 2 = 1 := by omega
        have hdiv : (k' + 1) / 2 = k' / 2 := by omega
        simp [hodd, hodd', hdiv, bitIf]
  rw [clampedLoop_eq_fixedLoop_of_drop (by
    intro k hk
    have hdrop : (unaryConst n).drop k = unaryConst (n - k) := by
      simp [unaryConst, List.drop_replicate]
    rw [hdrop, hfix (n - k)]
    have hp := pack2_length_le (if (n - k) % 2 = 1 then [true] else []) (unaryConst ((n - k) / 2))
    have hpar : (if (n - k) % 2 = 1 then [true] else ([] : List Bool)).length ≤ 1 := by split_ifs <;> simp
    have hbd : bd.length = 1024 * (n + 1) := by
      rw [show bd = pad1024 (unaryConst n) from rfl, pad1024_length, unaryConst_length]
    simp only [unaryConst_length] at hp; omega)]
  rw [hfix n, sndBits_pack2]

/-- Reverse a framed list (`encodeFramedList L.reverse` from `encodeFramedList L`). -/
def framedReverseBits (xs : List Bool) : List Bool :=
  framedFoldBits (pad1024 xs) (fun acc x => frame x ++ acc) [] xs

theorem BitPoly.framedReverseBits {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleySolver.framedReverseBits (xs v)) :=
  (BitPolyFearnleyState.BitPoly.framedFoldBits
    (BitPolyFearnleyState.BitPoly.pad1024 hxs) (BitPoly.const []) hxs
    (BitPoly.append (BitPolyFearnleyPrim.BitPoly.frame (BitPoly.proj 1)) (BitPoly.proj 0))).of_eq fun _ => rfl

/-! ## 1. `BitPoly` Dyadic Rational Encoder (`encodeDyadicRatBits`) -/

/-- One reduction step for a nonnegative dyadic rational `(num_bin, k_u)` representing
`binVal num_bin / 2 ^ k_u.length`: if `num_bin` starts with `false` (even) and `k_u` is
non-empty, divide numerator by 2 (`num_bin.tail`) and decrement exponent (`k_u.tail`). -/
def dyadicReduceStepBits (acc : List Bool) : List Bool :=
  let num := fstBits acc
  let ku := sndBits acc
  let canDiv := boolAnd (boolAnd (nonNilBits num) (boolNot (headTrue num)))
    (headTrue ku)
  bitIf canDiv (pack2 num.tail ku.tail) acc

theorem BitPoly.dyadicReduceStepBits {m : ℕ} {acc : (Fin m → List Bool) → List Bool}
    (hacc : BitPoly acc) :
    BitPoly (fun v => BitPolyFearnleySolver.dyadicReduceStepBits (acc v)) := by
  have hnum := BitPolyFearnleyPrim.BitPoly.fstBits hacc
  have hku := BitPolyFearnleyPrim.BitPoly.sndBits hacc
  have hcan := BitPoly.boolAnd
    (BitPoly.boolAnd (BitPolyFearnleySolver.BitPoly.nonNilBits hnum)
      (BitPoly.boolNot (BitPolyFearnleyPrim.BitPoly.headTrue hnum)))
    (BitPolyFearnleyPrim.BitPoly.headTrue hku)
  exact BitPoly.bitIf hcan
    (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.tail hnum) (BitPoly.tail hku)) hacc

/-- Encode a nonnegative dyadic rational `(binVal a_bin : ℚ) / 2 ^ k_u.length` in exact
reduced `EntropyGames.encodeRat` format. -/
def encodeDyadicRatBits (a_bin k_u : List Bool) : List Bool :=
  let init := pack2 a_bin k_u
  let bd := pad1024 (a_bin ++ k_u)
  let red := clampedLoop bd (fun _ acc => dyadicReduceStepBits acc) init k_u
  let num := stripTrailingFalse (fstBits red)
  let ku := sndBits red
  let isZero := boolNot (nonNilBits num)
  bitIf isZero
    (EntropyGames.encodeRat 0)
    ((false :: encodeNatFromBin num) ++ encodeNatFromBin (twoPowBinBits ku))

theorem BitPoly.encodeDyadicRatBits {m : ℕ} {a_bin k_u : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a_bin) (hk : BitPoly k_u) :
    BitPoly (fun v => BitPolyFearnleySolver.encodeDyadicRatBits (a_bin v) (k_u v)) := by
  have hinit := BitPolyFearnleyPrim.BitPoly.pack2 ha hk
  have hbd := BitPolyFearnleyState.BitPoly.pad1024 (BitPoly.append ha hk)
  have hred := (BitPolyFearnleyPrim.BitPoly.clampedLoop hbd hk hinit
    (BitPolyFearnleySolver.BitPoly.dyadicReduceStepBits (BitPoly.proj 1))).of_eq fun _ => rfl
  have hnum := BitPoly.stripTrailingFalse (BitPolyFearnleyPrim.BitPoly.fstBits hred)
  have hku := BitPolyFearnleyPrim.BitPoly.sndBits hred
  have hzero := BitPoly.boolNot (BitPolyFearnleySolver.BitPoly.nonNilBits hnum)
  have hnumEnc := BitPoly.cons false (BitPoly.encodeNatFromBin hnum)
  have hdenEnc := BitPoly.encodeNatFromBin (BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits hku)
  exact BitPoly.bitIf hzero (BitPoly.const (EntropyGames.encodeRat 0))
    (BitPoly.append hnumEnc hdenEnc)

/-- Pure single-step dyadic reduction on `(a, k)`. -/
def dyadicStepNat (p : ℕ × ℕ) : ℕ × ℕ :=
  if 0 < p.1 ∧ p.1 % 2 = 0 ∧ 0 < p.2 then (p.1 / 2, p.2 - 1) else p

private lemma dyadicStepNat_le (p : ℕ × ℕ) :
    (dyadicStepNat p).1 ≤ p.1 ∧ (dyadicStepNat p).2 ≤ p.2 := by
  unfold dyadicStepNat; split_ifs
  · exact ⟨Nat.div_le_self _ _, Nat.sub_le _ _⟩
  · exact ⟨le_refl _, le_refl _⟩

private lemma dyadicStepNat_val (p : ℕ × ℕ) :
    ((dyadicStepNat p).1 : ℚ) / (2 : ℚ) ^ (dyadicStepNat p).2 = (p.1 : ℚ) / (2 : ℚ) ^ p.2 := by
  unfold dyadicStepNat; split_ifs with h
  · obtain ⟨_, heven, hkpos⟩ := h
    have ha2 : (p.1 : ℚ) = 2 * ((p.1 / 2 : ℕ) : ℚ) := by
      have : p.1 = 2 * (p.1 / 2) := by omega
      exact_mod_cast this
    have hk2 : (2 : ℚ) ^ p.2 = 2 * (2 : ℚ) ^ (p.2 - 1) := by
      conv_lhs => rw [show p.2 = (p.2 - 1) + 1 by omega, pow_succ]
      ring
    rw [ha2, hk2]; field_simp
  · rfl

private lemma dyadicStepNat_iter_spec (steps : ℕ) (p : ℕ × ℕ) :
    let q := dyadicStepNat^[steps] p
    q.1 ≤ p.1 ∧ q.2 ≤ p.2 ∧
    ((q.1 : ℚ) / (2 : ℚ) ^ q.2 = (p.1 : ℚ) / (2 : ℚ) ^ p.2) ∧
    (steps ≥ p.2 → q.1 = 0 ∨ q.2 = 0 ∨ q.1 % 2 = 1) := by
  induction steps generalizing p with
  | zero =>
    dsimp only [Function.iterate_zero, id_eq]
    exact ⟨le_refl _, le_refl _, rfl, fun h => Or.inr (Or.inl (Nat.eq_zero_of_le_zero h))⟩
  | succ s ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    obtain ⟨h1, h2, hval, hterm⟩ := ih (dyadicStepNat p)
    obtain ⟨hs1, hs2⟩ := dyadicStepNat_le p
    refine ⟨le_trans h1 hs1, le_trans h2 hs2, hval.trans (dyadicStepNat_val p), fun hs => ?_⟩
    by_cases hc : 0 < p.1 ∧ p.1 % 2 = 0 ∧ 0 < p.2
    · have hstep : dyadicStepNat p = (p.1 / 2, p.2 - 1) := by simp [dyadicStepNat, hc]
      have hterm' : (dyadicStepNat^[s] (p.1 / 2, p.2 - 1)).1 = 0 ∨
          (dyadicStepNat^[s] (p.1 / 2, p.2 - 1)).2 = 0 ∨
          (dyadicStepNat^[s] (p.1 / 2, p.2 - 1)).1 % 2 = 1 := by
        rw [hstep] at hterm; exact hterm (by dsimp only; omega)
      rw [hstep]; exact hterm'
    · have hfix : dyadicStepNat p = p := by simp [dyadicStepNat, hc]
      have hstay : dyadicStepNat^[s] (dyadicStepNat p) = p := by
        rw [hfix]
        clear h1 h2 hval hterm ih hs
        induction s with
        | zero => rfl
        | succ s' ihs => rw [Function.iterate_succ_apply, hfix, ihs]
      rw [hstay]
      by_cases ha0 : p.1 = 0
      · exact Or.inl ha0
      · by_cases hk0 : p.2 = 0
        · exact Or.inr (Or.inl hk0)
        · exact Or.inr (Or.inr (by omega))

private lemma dyadicReduceStepBits_eq (p : ℕ × ℕ) :
    dyadicReduceStepBits (pack2 (natToBin p.1) (unaryConst p.2)) =
      pack2 (natToBin (dyadicStepNat p).1) (unaryConst (dyadicStepNat p).2) := by
  unfold dyadicReduceStepBits dyadicStepNat
  simp only [fstBits_pack2, sndBits_pack2, nonNilBits_eq]
  by_cases ha0 : p.1 = 0
  · simp [ha0, natToBin, boolNot, boolAnd, bitIf]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    by_cases heven : p.1 % 2 = 0
    · have hhead : natToBin p.1 = false :: natToBin (p.1 / 2) := by
        rw [hm, natToBin_succ]
        have : (m + 1) % 2 ≠ 1 := by omega
        simp [this]
      by_cases hk0 : p.2 = 0
      · simp [hk0, hhead, unaryConst, headTrue, boolNot, boolAnd, bitIf]
      · have hk_eq : unaryConst p.2 = true :: unaryConst (p.2 - 1) := by
          obtain ⟨k', hk'⟩ : ∃ k', p.2 = k' + 1 := ⟨p.2 - 1, by omega⟩
          rw [hk']; simp [unaryConst, List.replicate_succ]
        have hcond : 0 < p.1 ∧ p.1 % 2 = 0 ∧ 0 < p.2 := ⟨by omega, heven, by omega⟩
        simp [hhead, hk_eq, headTrue, boolNot, boolAnd, bitIf, hcond]
    · have hmod : p.1 % 2 = 1 := by omega
      have hhead : natToBin p.1 = true :: natToBin (p.1 / 2) := by
        rw [hm, natToBin_succ]
        have : (m + 1) % 2 = 1 := by omega
        simp [this]
      simp [hhead, headTrue, boolNot, boolAnd, bitIf, heven]

private lemma rat_num_den_of_coprime {a d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime a d) :
    ((a : ℚ) / (d : ℚ)).num = (a : ℤ) ∧ ((a : ℚ) / (d : ℚ)).den = d := by
  set r : ℚ := (a : ℚ) / (d : ℚ)
  have hmul : (r.num : ℚ) * (d : ℚ) = (a : ℚ) * (r.den : ℚ) := by
    have hr : (r.num : ℚ) = r * (r.den : ℚ) := by
      have := Rat.mul_den_eq_num r
      exact this.symm
    rw [hr]; dsimp only [r]; field_simp
  have hmulZ : r.num * (d : ℤ) = (a : ℤ) * (r.den : ℤ) := by exact_mod_cast hmul
  have hr_nonneg : 0 ≤ r := by positivity
  have hnum_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr_nonneg
  have hmulN : r.num.natAbs * d = a * r.den := by
    have h1 : ((r.num.natAbs : ℤ)) = r.num := Int.natAbs_of_nonneg hnum_nonneg
    have : ((r.num.natAbs * d : ℕ) : ℤ) = ((a * r.den : ℕ) : ℤ) := by
      push_cast; rw [abs_of_nonneg hnum_nonneg]; exact hmulZ
    exact_mod_cast this
  have hdvd1 : r.den ∣ d := by
    have h1 : r.den ∣ r.num.natAbs * d := ⟨a, by linarith⟩
    exact (r.reduced.symm.dvd_of_dvd_mul_left h1)
  have hdvd2 : d ∣ r.den := by
    have h1 : d ∣ a * r.den := ⟨r.num.natAbs, by linarith⟩
    exact (hcop.symm.dvd_of_dvd_mul_left h1)
  have hden_eq : r.den = d := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_nat : r.num.natAbs = a := by
    rw [hden_eq] at hmulN
    exact Nat.eq_of_mul_eq_mul_right hd hmulN
  have hnum_eq : r.num = (a : ℤ) := by
    rw [← Int.natAbs_of_nonneg hnum_nonneg, hnum_nat]
  exact ⟨hnum_eq, hden_eq⟩

theorem encodeDyadicRatBits_eq (a k : ℕ) :
    encodeDyadicRatBits (natToBin a) (unaryConst k) =
      EntropyGames.encodeRat ((a : ℚ) / (2 : ℚ) ^ k) := by
  unfold encodeDyadicRatBits
  dsimp only
  set init := pack2 (natToBin a) (unaryConst k)
  set bd := pad1024 (natToBin a ++ unaryConst k)
  have hfix : ∀ steps : ℕ,
      fixedLoop (fun _ acc => dyadicReduceStepBits acc) init (unaryConst steps) =
      pack2 (natToBin (dyadicStepNat^[steps] (a, k)).1) (unaryConst (dyadicStepNat^[steps] (a, k)).2) := by
    intro steps
    induction steps with
    | zero => simp [unaryConst, fixedLoop, init]
    | succ s ih =>
      have hsucc : unaryConst (s + 1) = true :: unaryConst s := rfl
      rw [hsucc, fixedLoop, ih, dyadicReduceStepBits_eq, ← Function.iterate_succ_apply' dyadicStepNat s (a, k)]
  rw [clampedLoop_eq_fixedLoop_of_drop (by
    intro m hm
    have hdrop : (unaryConst k).drop m = unaryConst (k - m) := by simp [unaryConst, List.drop_replicate]
    rw [hdrop, hfix (k - m)]
    obtain ⟨h1, h2, _, _⟩ := dyadicStepNat_iter_spec (k - m) (a, k)
    dsimp only at h1 h2
    have hp := pack2_length_le (natToBin (dyadicStepNat^[k - m] (a, k)).1)
      (unaryConst (dyadicStepNat^[k - m] (a, k)).2)
    have hl1 := natToBin_length_mono h1
    have hbd : bd.length = 1024 * ((natToBin a).length + k + 1) := by
      rw [show bd = pad1024 (natToBin a ++ unaryConst k) from rfl, pad1024_length,
        List.length_append, unaryConst_length]
    simp only [unaryConst_length] at hp
    omega)]
  rw [hfix k, fstBits_pack2, sndBits_pack2]
  set q := dyadicStepNat^[k] (a, k)
  obtain ⟨_, _, hval, hterm⟩ := dyadicStepNat_iter_spec k (a, k)
  have hstrip : stripTrailingFalse (natToBin q.1) = natToBin q.1 := by
    rw [stripTrailingFalse_eq_natToBin, binVal_natToBin]
  rw [hstrip, nonNilBits_eq]
  rw [← hval]
  rcases hterm (le_refl k) with h0 | hk0 | hodd
  · rw [h0]; simp [natToBin, boolNot, bitIf]
  · by_cases hq0 : q.1 = 0
    · rw [hq0]; simp [natToBin, boolNot, bitIf]
    · have hne : natToBin q.1 ≠ [] := by
        intro hnil; have := binVal_natToBin q.1; rw [hnil] at this; simp [binVal] at this; omega
      simp only [hne, ↓reduceIte, boolNot, bitIf]
      have hq2 : q.2 = 0 := hk0
      rw [hq2, twoPowBinBits_eq, pow_zero, pow_zero, div_one, encodeNatFromBin_eq, encodeNatFromBin_eq,
        binVal_natToBin, binVal_natToBin]
      have hnum : ((q.1 : ℚ)).num = (q.1 : ℤ) := Rat.num_natCast q.1
      have hden : ((q.1 : ℚ)).den = 1 := Rat.den_natCast q.1
      unfold EntropyGames.encodeRat EntropyGames.encodeInt
      rw [hnum, hden]
      simp
  · have hq0 : q.1 ≠ 0 := by intro hz; rw [hz] at hodd; omega
    have hne : natToBin q.1 ≠ [] := by
      intro hnil; have := binVal_natToBin q.1; rw [hnil] at this; simp [binVal] at this; omega
    simp only [hne, ↓reduceIte, boolNot, bitIf]
    rw [twoPowBinBits_eq, encodeNatFromBin_eq, encodeNatFromBin_eq,
      binVal_natToBin, binVal_natToBin]
    have hcop : Nat.Coprime q.1 (2 ^ q.2) :=
      Nat.Coprime.pow_right q.2 (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd))
    obtain ⟨hnum, hden⟩ := rat_num_den_of_coprime (d := 2 ^ q.2) (by positivity) hcop
    have hcast : ((2 ^ q.2 : ℕ) : ℚ) = (2 : ℚ) ^ q.2 := by push_cast; rfl
    rw [hcast] at hnum hden
    unfold EntropyGames.encodeRat EntropyGames.encodeInt
    rw [hnum, hden]
    simp

/-! ## 2. Fearnley Parameter Extractors (`BitPoly`) -/

/-- Exact unary `fearnleyMeshK G = 3 * canonicalDyadicK G + canonicalBitWidth G + 5`. -/
def fearnleyMeshK_u (xs : List Bool) : List Bool :=
  let ku := parseK_u xs
  ku ++ ku ++ ku ++ parseB_u xs ++ unaryConst 5

theorem BitPoly.fearnleyMeshK_u {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleySolver.fearnleyMeshK_u (xs v)) := by
  have hk := parseK_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hk hk) hk) hb)
    (BitPoly.const (unaryConst 5))

/-- Exact unary `recDepth d = 4 * (Nat.log2 (2 * d) + 1) + 1` for `d ≥ 1`. -/
def recDepth_u (d_u : List Bool) : List Bool :=
  let b := stripTrailingFalse (unaryToBinLoop (d_u ++ d_u))
  b ++ b ++ b ++ b ++ [true]

theorem BitPoly.recDepth_u {m : ℕ} {d_u : (Fin m → List Bool) → List Bool} (hd : BitPoly d_u) :
    BitPoly (fun v => BitPolyFearnleySolver.recDepth_u (d_u v)) := by
  have hb := BitPoly.stripTrailingFalse
    (BitPoly.comp unaryToBinLoop_bitPoly1 (fun _ => BitPoly.append hd hd))
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hb hb) hb) hb)
    (BitPoly.const [true])

theorem recDepth_u_length {d : ℕ} (hd : 1 ≤ d) :
    (recDepth_u (unaryConst d)).length = recDepth d := by
  unfold recDepth_u recDepth
  dsimp only
  have h2d : 2 * d ≠ 0 := by omega
  have hbin : stripTrailingFalse (unaryToBinLoop (unaryConst d ++ unaryConst d)) = natToBin (2 * d) := by
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, List.length_append, unaryConst_length]
    congr 1; omega
  rw [hbin]
  simp only [List.length_append, List.length_singleton, natToBin_length_eq (2 * d) h2d]
  omega

/-- Exact binary `N = 2 ^ k + 1` from unary `k_u`. -/
def fearnleyN_bin (k_u : List Bool) : List Bool :=
  (intAddBits (false :: twoPowBinBits k_u) (encZ 1)).tail

theorem BitPoly.fearnleyN_bin {m : ℕ} {k_u : (Fin m → List Bool) → List Bool} (hk : BitPoly k_u) :
    BitPoly (fun v => BitPolyFearnleySolver.fearnleyN_bin (k_u v)) :=
  BitPoly.tail (BitPolyFearnleyPrim.BitPoly.intAddBits
    (BitPoly.cons false (BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits hk)) (BitPoly.const (encZ 1)))

theorem fearnleyN_bin_eq (k : ℕ) :
    fearnleyN_bin (unaryConst k) = natToBin (2 ^ k + 1) := by
  unfold fearnleyN_bin
  rw [twoPowBinBits_eq]
  have h1 : false :: natToBin (2 ^ k) = BitPolyFearnleyPrim.encodeInt ((2 ^ k : ℕ) : ℤ) := by
    unfold BitPolyFearnleyPrim.encodeInt; simp
  have h2 : encZ 1 = BitPolyFearnleyPrim.encodeInt (1 : ℤ) := rfl
  rw [h1, h2, intAddBits_eq]
  have h3 : ((2 ^ k : ℕ) : ℤ) + 1 = ((2 ^ k + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [h3, encodeInt_natCast]; rfl

/-- Exact binary `bettorCardExact N d D = (2 * d * (N / 2)) ^ 4 * (1 + D * (2 * d * (N / 2)))`. -/
def bettorCardBinBits (d_u D_u encN_bin : List Bool) : List Bool :=
  let d_z := BitPolyFearnleyState.unaryToIntBits d_u
  let D_z := BitPolyFearnleyState.unaryToIntBits D_u
  let nhalf_z := false :: encN_bin.tail
  let t := intMulBits (intMulBits (encZ 2) d_z) nhalf_z
  let t2 := intMulBits t t
  let t4 := intMulBits t2 t2
  let factor := intAddBits (encZ 1) (intMulBits D_z t)
  (intMulBits t4 factor).tail

theorem BitPoly.bettorCardBinBits {m : ℕ}
    {d_u D_u encN_bin : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) (hN : BitPoly encN_bin) :
    BitPoly (fun v => BitPolyFearnleySolver.bettorCardBinBits (d_u v) (D_u v) (encN_bin v)) := by
  unfold BitPolyFearnleySolver.bettorCardBinBits
  dsimp only
  have hdz := BitPolyFearnleyState.BitPoly.unaryToIntBits hd
  have hDz := BitPolyFearnleyState.BitPoly.unaryToIntBits hD
  have hnh := BitPoly.cons false (BitPoly.tail hN)
  have ht := BitPolyFearnleyPrim.BitPoly.intMulBits
    (BitPolyFearnleyPrim.BitPoly.intMulBits (BitPoly.const (encZ 2)) hdz) hnh
  have ht2 := BitPolyFearnleyPrim.BitPoly.intMulBits ht ht
  have ht4 := BitPolyFearnleyPrim.BitPoly.intMulBits ht2 ht2
  have hfac := BitPolyFearnleyPrim.BitPoly.intAddBits (BitPoly.const (encZ 1))
    (BitPolyFearnleyPrim.BitPoly.intMulBits hDz ht)
  exact BitPoly.tail (BitPolyFearnleyPrim.BitPoly.intMulBits ht4 hfac)

theorem bettorCardBinBits_eq (N d D : ℕ) :
    bettorCardBinBits (unaryConst d) (unaryConst D) (natToBin N) =
      natToBin (bettorCardExact N d D) := by
  unfold bettorCardBinBits bettorCardExact
  dsimp only
  rw [BitPolyFearnleyState.unaryToIntBits_eq, BitPolyFearnleyState.unaryToIntBits_eq,
    unaryConst_length, unaryConst_length]
  have hnh : false :: (natToBin N).tail = encZ ((N / 2 : ℕ) : ℤ) := by
    have htail : (natToBin N).tail = natToBin (N / 2) := by
      cases N with
      | zero => simp [natToBin]
      | succ m => rw [natToBin_succ]; rfl
    rw [htail]; exact (encodeInt_natCast (N / 2)).symm
  rw [hnh]
  simp only [encZ, intMulBits_eq, intAddBits_eq]
  have hcast :
      (((2 : ℤ) * (d : ℤ) * ((N / 2 : ℕ) : ℤ) * ((2 : ℤ) * (d : ℤ) * ((N / 2 : ℕ) : ℤ))) *
        ((2 : ℤ) * (d : ℤ) * ((N / 2 : ℕ) : ℤ) * ((2 : ℤ) * (d : ℤ) * ((N / 2 : ℕ) : ℤ)))) *
        (1 + (D : ℤ) * ((2 : ℤ) * (d : ℤ) * ((N / 2 : ℕ) : ℤ))) =
      (((2 * d * (N / 2)) ^ 4 * (1 + D * (2 * d * (N / 2))) : ℕ) : ℤ) := by
    push_cast; ring
  rw [hcast, encodeInt_natCast]; rfl

/-- Compact unary representation of `innerRounds = 524289 = 512 * 1024 + 1` (avoids huge list literals). -/
def innerRounds_u : List Bool :=
  let u8 := unaryConst 8
  let u16 := unaryConst 16
  mulUnary u16 (mulUnary u16 (mulUnary u16 (mulUnary u16 u8))) ++ [true]

theorem BitPoly.innerRounds_u {m : ℕ} :
    BitPoly (fun _ : Fin m → List Bool => BitPolyFearnleySolver.innerRounds_u) := by
  unfold BitPolyFearnleySolver.innerRounds_u
  have h8 : BitPoly (fun _ : Fin m → List Bool => unaryConst 8) := BitPoly.const (unaryConst 8)
  have h16 : BitPoly (fun _ : Fin m → List Bool => unaryConst 16) := BitPoly.const (unaryConst 16)
  exact BitPoly.append
    (BitPolyFearnleyState.BitPoly.mulUnary h16
      (BitPolyFearnleyState.BitPoly.mulUnary h16
        (BitPolyFearnleyState.BitPoly.mulUnary h16
          (BitPolyFearnleyState.BitPoly.mulUnary h16 h8))))
    (BitPoly.const [true])

theorem innerRounds_u_length : innerRounds_u.length = innerRounds := by
  unfold innerRounds_u innerRounds
  simp [mulUnary_length, unaryConst_length]

/-- Exact unary `outerRounds N d D = max innerRounds (2 * (3 * 1024 * (Nat.log2 (1 + W) + 1)) + 1)`. -/
def outerRounds_u (d_u D_u encN_bin : List Bool) : List Bool :=
  let W_bin := bettorCardBinBits d_u D_u encN_bin
  let W1_bin := (intAddBits (encZ 1) (false :: W_bin)).tail
  let u6144 := mulUnary (unaryConst 64) (unaryConst 96)
  let cand := mulUnary u6144 W1_bin ++ [true]
  maxUnaryLen innerRounds_u cand

theorem BitPoly.outerRounds_u {m : ℕ}
    {d_u D_u encN_bin : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) (hN : BitPoly encN_bin) :
    BitPoly (fun v => BitPolyFearnleySolver.outerRounds_u (d_u v) (D_u v) (encN_bin v)) := by
  have hW := BitPolyFearnleySolver.BitPoly.bettorCardBinBits hd hD hN
  have hW1 := BitPoly.tail (BitPolyFearnleyPrim.BitPoly.intAddBits (BitPoly.const (encZ 1)) (BitPoly.cons false hW))
  have h6144 : BitPoly (fun _ : Fin m → List Bool => mulUnary (unaryConst 64) (unaryConst 96)) :=
    BitPolyFearnleyState.BitPoly.mulUnary
      (BitPoly.const (unaryConst 64)) (BitPoly.const (unaryConst 96))
  have hcand := BitPoly.append
    (BitPolyFearnleyState.BitPoly.mulUnary h6144 hW1) (BitPoly.const [true])
  exact BitPolyFearnleySolver.BitPoly.maxUnaryLen BitPolyFearnleySolver.BitPoly.innerRounds_u hcand

theorem outerRounds_u_length (N d D : ℕ) :
    (outerRounds_u (unaryConst d) (unaryConst D) (natToBin N)).length = outerRounds N d D := by
  unfold outerRounds_u outerRounds
  dsimp only
  rw [bettorCardBinBits_eq, bettorCardExact_eq]
  set W := bettorCardExact N d D
  have hW1 : (intAddBits (encZ 1) (false :: natToBin W)).tail = natToBin (1 + W) := by
    have h1 : encZ 1 = BitPolyFearnleyPrim.encodeInt 1 := rfl
    have h2 : false :: natToBin W = BitPolyFearnleyPrim.encodeInt (W : ℤ) := by
      unfold BitPolyFearnleyPrim.encodeInt; simp
    rw [h1, h2, intAddBits_eq]
    have h3 : (1 : ℤ) + (W : ℤ) = ((1 + W : ℕ) : ℤ) := by push_cast; rfl
    rw [h3, encodeInt_natCast]; rfl
  rw [hW1, maxUnaryLen_length, innerRounds_u_length]
  have hlog : (natToBin (1 + W)).length = Nat.log2 (1 + W) + 1 :=
    natToBin_length_eq (1 + W) (by omega)
  have hcand : (mulUnary (mulUnary (unaryConst 64) (unaryConst 96)) (natToBin (1 + W)) ++ [true]).length =
      2 * (3 * 1024 * (Nat.log2 (1 + W) + 1)) + 1 := by
    simp only [List.length_append, mulUnary_length, unaryConst_length, List.length_singleton, hlog]
    ring
  rw [hcand]

/-- Exact unary `qExpBound N d D D` (computed in `D` steps using `clampedLoop`). -/
def qExpBound_u (d_u D_u outer_u : List Bool) : List Bool :=
  let bd := mulUnary (unaryConst 64) (mulUnary outer_u (pow80Unary (mulUnary (unaryConst 4) d_u)))
  let innerStep : List Bool → List Bool → List Bool := fun _ acc =>
    mulUnary innerRounds_u (maxUnaryLen (unaryConst 18) (unaryConst 14 ++ acc))
  let qSub := clampedLoop bd innerStep [] D_u.tail
  mulUnary outer_u (maxUnaryLen (unaryConst 18) (unaryConst 14 ++ qSub))

theorem BitPoly.qExpBound_u {m : ℕ}
    {d_u D_u outer_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) (ho : BitPoly outer_u) :
    BitPoly (fun v => BitPolyFearnleySolver.qExpBound_u (d_u v) (D_u v) (outer_u v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 64))
    (BitPolyFearnleyState.BitPoly.mulUnary ho
      (BitPolyFearnleySolver.BitPoly.pow80Unary
        (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 4)) hd)))
  have hstep : BitPoly (fun w : Fin (m + 2) → List Bool =>
      mulUnary BitPolyFearnleySolver.innerRounds_u
        (BitPolyFearnleySolver.maxUnaryLen (unaryConst 18) (unaryConst 14 ++ w 1))) :=
    BitPolyFearnleyState.BitPoly.mulUnary BitPolyFearnleySolver.BitPoly.innerRounds_u
      (BitPolyFearnleySolver.BitPoly.maxUnaryLen (BitPoly.const (unaryConst 18))
        (BitPoly.append (BitPoly.const (unaryConst 14)) (BitPoly.proj 1)))
  have hqSub := (BitPolyFearnleyPrim.BitPoly.clampedLoop hbd (BitPoly.tail hD) (BitPoly.const []) hstep).of_eq
    fun _ => rfl
  exact BitPolyFearnleyState.BitPoly.mulUnary ho
    (BitPolyFearnleySolver.BitPoly.maxUnaryLen (BitPoly.const (unaryConst 18))
      (BitPoly.append (BitPoly.const (unaryConst 14)) hqSub))

private lemma qExpBound_u_aux {N d : ℕ} (hd : 1 ≤ d)
    {bd ir_u D_u outer_u : List Bool}
    (hD : D_u.length = recDepth d)
    (ho : outer_u.length = outerRounds N d (recDepth d))
    (hir : ir_u.length = innerRounds)
    (hbd : bd.length = 64 * outerRounds N d (recDepth d) * (4 * d) ^ 80) :
    let innerStep : List Bool → List Bool → List Bool := fun _ acc =>
      mulUnary ir_u (maxUnaryLen (unaryConst 18) (unaryConst 14 ++ acc))
    let qSub := clampedLoop bd innerStep [] D_u.tail
    (mulUnary outer_u (maxUnaryLen (unaryConst 18) (unaryConst 14 ++ qSub))).length =
      qExpBound N d (recDepth d) (recDepth d) := by
  dsimp only
  set D := recDepth d
  have hDpos : 1 ≤ D := recDepth_pos d
  set innerStep : List Bool → List Bool → List Bool := fun _ acc =>
    mulUnary ir_u (maxUnaryLen (unaryConst 18) (unaryConst 14 ++ acc))
  have hfix : ∀ (L : List Bool), L.length ≤ D - 1 →
      (fixedLoop innerStep [] L).length = qExpBound N d D L.length := by
    intro L
    induction L with
    | nil => intro _; simp [fixedLoop, qExpBound]
    | cons _ ls ih =>
      intro hlt
      simp only [fixedLoop, List.length_cons]
      have hsub := ih (by simp at hlt; omega)
      dsimp only [innerStep]
      rw [mulUnary_length, hir, maxUnaryLen_length, unaryConst_length,
        List.length_append, unaryConst_length, hsub]
      have hstep_eq : qExpBound N d D (ls.length + 1) =
          (if D - (ls.length + 1) = 0 then outerRounds N d D else innerRounds) *
            max 18 (14 + qExpBound N d D ls.length) := rfl
      rw [hstep_eq]
      have hj : D - (ls.length + 1) ≠ 0 := by simp at hlt; omega
      simp only [hj, ↓reduceIte]
  have hqMono : ∀ a b, a ≤ b → qExpBound N d D a ≤ qExpBound N d D b := by
    intro a b hab
    have hstep_mono : ∀ r, qExpBound N d D r ≤ qExpBound N d D (r + 1) := by
      intro r
      have h1 : qExpBound N d D (r + 1) =
          (if D - (r + 1) = 0 then outerRounds N d D else innerRounds) *
            max 18 (14 + qExpBound N d D r) := rfl
      rw [h1]
      have hIR1 : 1 ≤ innerRounds := by unfold innerRounds; omega
      have hk1 : 1 ≤ (if D - (r + 1) = 0 then outerRounds N d D else innerRounds) := by
        split_ifs
        · exact le_trans hIR1 (le_max_left _ _)
        · exact hIR1
      have hle : qExpBound N d D r ≤ max 18 (14 + qExpBound N d D r) :=
        le_trans (by omega) (le_max_right 18 _)
      exact le_trans hle (Nat.le_mul_of_pos_left _ hk1)
    induction b, hab using Nat.le_induction with
    | base => exact le_refl _
    | succ m _ ih => exact le_trans ih (hstep_mono m)
  rw [clampedLoop_eq_fixedLoop_of_drop (by
    intro k hk
    have hdl : (D_u.tail.drop k).length ≤ D - 1 := by simp [hD]; omega
    rw [hfix _ hdl, hbd]
    exact le_trans (hqMono _ D (by omega)) (qExpBound_poly_bound N d hd))]
  have htail_len : D_u.tail.length = D - 1 := by simp [hD]
  rw [mulUnary_length, ho, maxUnaryLen_length, unaryConst_length, List.length_append,
    unaryConst_length, hfix D_u.tail (le_of_eq htail_len), htail_len]
  obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
  have hsub1 : D - 1 = k := by omega
  rw [hsub1]
  have htop : qExpBound N d D D = outerRounds N d D * max 18 (14 + qExpBound N d D k) := by
    have hstep_eq : qExpBound N d D (k + 1) =
        (if D - (k + 1) = 0 then outerRounds N d D else innerRounds) *
          max 18 (14 + qExpBound N d D k) := rfl
    have hj0 : D - (k + 1) = 0 := by omega
    rw [hj0, if_pos rfl] at hstep_eq
    have heq : qExpBound N d D D = qExpBound N d D (k + 1) := congrArg (qExpBound N d D) hk
    exact heq.trans hstep_eq
  rw [htop]

theorem qExpBound_u_length {N d : ℕ} (hd : 1 ≤ d)
    {D_u outer_u : List Bool} (hD : D_u.length = recDepth d)
    (ho : outer_u.length = outerRounds N d (recDepth d)) :
    (qExpBound_u (unaryConst d) D_u outer_u).length =
      qExpBound N d (recDepth d) (recDepth d) := by
  unfold qExpBound_u
  exact qExpBound_u_aux hd hD ho innerRounds_u_length (by
    simp only [mulUnary_length, pow80Unary_length, unaryConst_length, ho]
    rw [mul_assoc])

/-- Polynomial unary upper bound `≥ stackSteps N d D D + 1`. -/
def totalStepsBound_u (d_u outer_u : List Bool) : List Bool :=
  mulUnary (unaryConst 16) (mulUnary outer_u (pow80Unary (mulUnary (unaryConst 4) d_u))) ++ unaryConst 16

theorem BitPoly.totalStepsBound_u {m : ℕ}
    {d_u outer_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (ho : BitPoly outer_u) :
    BitPoly (fun v => BitPolyFearnleySolver.totalStepsBound_u (d_u v) (outer_u v)) :=
  BitPoly.append
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 16))
      (BitPolyFearnleyState.BitPoly.mulUnary ho
        (BitPolyFearnleySolver.BitPoly.pow80Unary
          (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 4)) hd))))
    (BitPoly.const (unaryConst 16))

theorem stackSteps_le_totalRecSteps (N d D rem : ℕ) :
    stackSteps N d D rem ≤ 6 * totalRecSteps N d D rem + 2 := by
  induction rem with
  | zero => simp [stackSteps, totalRecSteps]
  | succ rem ih =>
    simp only [stackSteps, totalRecSteps]
    set j := D - (rem + 1)
    set K := if j = 0 then outerRounds N d D else innerRounds
    have hK1 : 1 ≤ K := by
      dsimp only [K]; split_ifs
      · unfold outerRounds innerRounds; omega
      · unfold innerRounds; omega
    have h1 : 2 + stackSteps N d D rem ≤ 6 * (1 + totalRecSteps N d D rem) := by omega
    have hmul := Nat.mul_le_mul_left K h1
    linarith

theorem totalStepsBound_u_ge {N d : ℕ} (hd : 1 ≤ d)
    {outer_u : List Bool} (ho : outer_u.length = outerRounds N d (recDepth d)) :
    stackSteps N d (recDepth d) (recDepth d) + 1 ≤
      (totalStepsBound_u (unaryConst d) outer_u).length := by
  have h1 := stackSteps_le_totalRecSteps N d (recDepth d) (recDepth d)
  have h2 := totalRecSteps_poly_bound N d hd
  have hlen : (totalStepsBound_u (unaryConst d) outer_u).length =
      16 * outerRounds N d (recDepth d) * (4 * d) ^ 80 + 16 := by
    unfold totalStepsBound_u
    simp only [List.length_append, mulUnary_length, pow80Unary_length, unaryConst_length, ho]
    rw [mul_assoc]
  linarith

/-- Polynomial unary upper bound on `(encodeSolverState s).length` along the entire trajectory. -/
def solverSpaceBound_u (d_u D_u k_u outer_u : List Bool) : List Bool :=
  let tBound := totalStepsBound_u d_u outer_u
  let cBound := mulUnary (unaryConst 8) tBound ++ unaryConst 4
  let bW := mulUnary (unaryConst 66) tBound ++ unaryConst 2
  let bN := k_u ++ unaryConst 4
  let vMax := mulUnary d_u (mulUnary (unaryConst 3) (bN ++ unaryConst 2) ++ unaryConst 4)
  let u4M := mulUnary (unaryConst 100) (mulUnary (unaryConst 200) (unaryConst 200))
  let zMax := mulUnary u4M
    (mulUnary (D_u ++ unaryConst 1)
      (mulUnary (pow5Unary (d_u ++ d_u ++ unaryConst 1))
        (mulUnary (pow30Unary (cBound ++ unaryConst 1))
          (d_u ++ D_u ++ bN ++ bW ++ unaryConst 20))))
  mulUnary (unaryConst 400)
    (mulUnary (D_u ++ unaryConst 2)
      (D_u ++ outer_u ++ zMax ++
        mulUnary (D_u ++ outer_u ++ unaryConst 2) (mulUnary (unaryConst 3) vMax ++ unaryConst 4) ++
        unaryConst 100))

theorem BitPoly.solverSpaceBound_u {m : ℕ}
    {d_u D_u k_u outer_u : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hD : BitPoly D_u) (hk : BitPoly k_u) (ho : BitPoly outer_u) :
    BitPoly (fun v => BitPolyFearnleySolver.solverSpaceBound_u (d_u v) (D_u v) (k_u v) (outer_u v)) := by
  have ht := BitPolyFearnleySolver.BitPoly.totalStepsBound_u hd ho
  have hc := BitPoly.append (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 8)) ht)
    (BitPoly.const (unaryConst 4))
  have hbW := BitPoly.append (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 66)) ht)
    (BitPoly.const (unaryConst 2))
  have hbN := BitPoly.append hk (BitPoly.const (unaryConst 4))
  have hv := BitPolyFearnleyState.BitPoly.mulUnary hd
    (BitPoly.append (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 3))
      (BitPoly.append hbN (BitPoly.const (unaryConst 2)))) (BitPoly.const (unaryConst 4)))
  have hu4M : BitPoly (fun _ : Fin m → List Bool => mulUnary (unaryConst 100) (mulUnary (unaryConst 200) (unaryConst 200))) := BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 100)) (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 200)) (BitPoly.const (unaryConst 200)))
  have hz := BitPolyFearnleyState.BitPoly.mulUnary hu4M
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hD (BitPoly.const (unaryConst 1)))
      (BitPolyFearnleyState.BitPoly.mulUnary
        (BitPolyFearnleySolver.BitPoly.pow5Unary (BitPoly.append (BitPoly.append hd hd) (BitPoly.const (unaryConst 1))))
        (BitPolyFearnleyState.BitPoly.mulUnary
          (BitPolyFearnleySolver.BitPoly.pow30Unary (BitPoly.append hc (BitPoly.const (unaryConst 1))))
          (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hd hD) hbN) hbW)
            (BitPoly.const (unaryConst 20))))))
  exact BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 400))
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hD (BitPoly.const (unaryConst 2)))
      (BitPoly.append
        (BitPoly.append (BitPoly.append (BitPoly.append hD ho) hz)
          (BitPolyFearnleyState.BitPoly.mulUnary
            (BitPoly.append (BitPoly.append hD ho) (BitPoly.const (unaryConst 2)))
            (BitPoly.append (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.const (unaryConst 3)) hv)
              (BitPoly.const (unaryConst 4)))))
        (BitPoly.const (unaryConst 100))))

/-! ## 3. List Median, Coordinate Median, Modified Feedback & Even Recovery -/

/-- Insert an encoded integer `encX` into a sorted framed list `encL`. -/
def insertSortedIntBits (bd encX encL : List Bool) : List Bool :=
  let step : List Bool → List Bool → List Bool := fun acc elem =>
    let ins := fstBits acc
    let out := sndBits acc
    bitIf ins
      (pack2 [true] (out ++ frame elem))
      (bitIf (intLeBits encX elem)
        (pack2 [true] (out ++ frame encX ++ frame elem))
        (pack2 [] (out ++ frame elem)))
  let res := framedFoldBits bd step (pack2 [] []) encL
  bitIf (fstBits res) (sndBits res) (sndBits res ++ frame encX)

theorem BitPoly.insertSortedIntBits {m : ℕ}
    {bd encX encL : (Fin m → List Bool) → List Bool}
    (hbd : BitPoly bd) (hX : BitPoly encX) (hL : BitPoly encL) :
    BitPoly (fun v => BitPolyFearnleySolver.insertSortedIntBits (bd v) (encX v) (encL v)) := by
  have hX2 : BitPoly (fun w : Fin (m + 2) → List Bool => encX (Fin.tail (Fin.tail w))) :=
    hX.comp (fun j => BitPoly.proj j.succ.succ)
  have hacc := BitPoly.proj (m := m + 2) 0
  have helem := BitPoly.proj (m := m + 2) 1
  have hins := BitPolyFearnleyPrim.BitPoly.fstBits hacc
  have hout := BitPolyFearnleyPrim.BitPoly.sndBits hacc
  have hstep := BitPoly.bitIf hins
    (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.const [true])
      (BitPoly.append hout (BitPolyFearnleyPrim.BitPoly.frame helem)))
    (BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.intLeBits hX2 helem)
      (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.const [true])
        (BitPoly.append (BitPoly.append hout (BitPolyFearnleyPrim.BitPoly.frame hX2))
          (BitPolyFearnleyPrim.BitPoly.frame helem)))
      (BitPolyFearnleyPrim.BitPoly.pack2 (BitPoly.const [])
        (BitPoly.append hout (BitPolyFearnleyPrim.BitPoly.frame helem))))
  have hres := (BitPolyFearnleyState.BitPoly.framedFoldBits hbd (BitPoly.const (pack2 [] [])) hL hstep).of_eq
    fun _ => rfl
  exact BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.fstBits hres)
    (BitPolyFearnleyPrim.BitPoly.sndBits hres)
    (BitPoly.append (BitPolyFearnleyPrim.BitPoly.sndBits hres) (BitPolyFearnleyPrim.BitPoly.frame hX))

/-- Sort a framed list of encoded integers via insertion sort. -/
def sortIntListBits (encL : List Bool) : List Bool :=
  let bd := pad1024 encL
  framedFoldBits bd (fun acc x => insertSortedIntBits bd x acc) [] encL

theorem BitPoly.sortIntListBits {m : ℕ} {encL : (Fin m → List Bool) → List Bool}
    (hL : BitPoly encL) :
    BitPoly (fun v => BitPolyFearnleySolver.sortIntListBits (encL v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.pad1024 hL
  have hbd2 : BitPoly (fun w : Fin (m + 2) → List Bool =>
      BitPolyFearnleyState.pad1024 (encL (Fin.tail (Fin.tail w)))) :=
    hbd.comp (fun j => BitPoly.proj j.succ.succ)
  exact (BitPolyFearnleyState.BitPoly.framedFoldBits hbd (BitPoly.const []) hL
    (BitPolyFearnleySolver.BitPoly.insertSortedIntBits hbd2 (BitPoly.proj 1) (BitPoly.proj 0))).of_eq
    fun _ => rfl

/-- Bit-level `listMedian`: sort `encL` and pick element at index `len / 2` (default `encZ 1`). -/
def listMedianBits (encL : List Bool) : List Bool :=
  let sorted := sortIntListBits encL
  let len_u := framedLenUnaryBits sorted
  let half_u := halfUnaryBits len_u
  bitIf (nonNilBits sorted) (framedNth sorted half_u) (encZ 1)

theorem BitPoly.listMedianBits {m : ℕ} {encL : (Fin m → List Bool) → List Bool} (hL : BitPoly encL) :
    BitPoly (fun v => BitPolyFearnleySolver.listMedianBits (encL v)) := by
  have hs := BitPolyFearnleySolver.BitPoly.sortIntListBits hL
  have hlen := BitPolyFearnleySolver.BitPoly.framedLenUnaryBits hs
  have hhalf := BitPolyFearnleySolver.BitPoly.halfUnaryBits hlen
  exact BitPoly.bitIf (BitPolyFearnleySolver.BitPoly.nonNilBits hs)
    (BitPolyFearnleyPrim.BitPoly.framedNth hs hhalf) (BitPoly.const (encZ 1))

/-- Bit-level `coordMedian`: for each coordinate `i < d`, collect the `i`-th coordinate of
every vector in `encXs` and take `listMedianBits`. -/
def coordMedianBits (d_u encXs : List Bool) : List Bool :=
  let bdCoord := pad1024 (mulUnary (d_u ++ [true]) (d_u ++ encXs ++ unaryConst 16))
  framedMapBits bdCoord (fun i_u =>
    let col := framedMapBits bdCoord (fun encX => framedNth encX i_u) encXs
    listMedianBits col)
    (unaryRangeBits d_u)

theorem BitPoly.coordMedianBits {m : ℕ} {d_u encXs : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hXs : BitPoly encXs) :
    BitPoly (fun v => BitPolyFearnleySolver.coordMedianBits (d_u v) (encXs v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append hd hXs) (BitPoly.const (unaryConst 16))))
  have hbd1 := hbd.comp (fun j => BitPoly.proj (m := m + 1) j.succ)
  have hXs1 : BitPoly (fun w : Fin (m + 1) → List Bool => encXs (Fin.tail w)) :=
    hXs.comp (fun j => BitPoly.proj j.succ)
  have hi2 : BitPoly (fun w : Fin (m + 2) → List Bool => w 1) := BitPoly.proj 1
  have hcol := (BitPolyFearnleyState.BitPoly.framedMapBits hbd1
    (BitPolyFearnleyPrim.BitPoly.framedNth (BitPoly.proj 0) hi2) hXs1).of_eq fun _ => rfl
  exact (BitPolyFearnleyState.BitPoly.framedMapBits hbd
    (BitPolyFearnleySolver.BitPoly.listMedianBits hcol)
    (BitPolyFearnleyState.BitPoly.unaryRangeBits hd)).of_eq fun _ => rfl

/-- Bit-level `modFeedback x y v`: returns a framed list of `d` sign bits (`[true]`/`[]`). -/
def modFeedbackBits (d_u encX encY encV : List Bool) : List Bool :=
  let bd := pad1024 (mulUnary (d_u ++ [true]) (d_u ++ encX ++ encY ++ encV ++ unaryConst 16))
  framedMapBits bd (fun i_u =>
    let xi := framedNth encX i_u
    let yi := framedNth encY i_u
    let vi := framedNth encV i_u
    bitIf (intLtBits xi yi) [true] (bitIf (intLtBits yi xi) [] vi))
    (unaryRangeBits d_u)

theorem BitPoly.modFeedbackBits {m : ℕ}
    {d_u encX encY encV : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hX : BitPoly encX) (hY : BitPoly encY) (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleySolver.modFeedbackBits (d_u v) (encX v) (encY v) (encV v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hd hX) hY) hV)
        (BitPoly.const (unaryConst 16))))
  have hX1 : BitPoly (fun w : Fin (m + 1) → List Bool => encX (Fin.tail w)) := hX.comp (fun j => BitPoly.proj j.succ)
  have hY1 : BitPoly (fun w : Fin (m + 1) → List Bool => encY (Fin.tail w)) := hY.comp (fun j => BitPoly.proj j.succ)
  have hV1 : BitPoly (fun w : Fin (m + 1) → List Bool => encV (Fin.tail w)) := hV.comp (fun j => BitPoly.proj j.succ)
  have hxi := BitPolyFearnleyPrim.BitPoly.framedNth hX1 (BitPoly.proj 0)
  have hyi := BitPolyFearnleyPrim.BitPoly.framedNth hY1 (BitPoly.proj 0)
  have hvi := BitPolyFearnleyPrim.BitPoly.framedNth hV1 (BitPoly.proj 0)
  have hbody := BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.intLtBits hxi hyi) (BitPoly.const [true])
    (BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.intLtBits hyi hxi) (BitPoly.const []) hvi)
  exact (BitPolyFearnleyState.BitPoly.framedMapBits hbd hbody
    (BitPolyFearnleyState.BitPoly.unaryRangeBits hd)).of_eq fun _ => rfl

/-- Bit-level `recoverEven y v`: for each coordinate `i`, if `y_i` is even keep `y_i`,
else `y_i + 1` if `v_i = true`, else `y_i - 1`. -/
def recoverEvenBits (d_u encY encV : List Bool) : List Bool :=
  let bd := pad1024 (mulUnary (d_u ++ [true]) (d_u ++ encY ++ encV ++ unaryConst 16))
  framedMapBits bd (fun i_u =>
    let yi := framedNth encY i_u
    let vi := framedNth encV i_u
    let isOdd := headTrue yi.tail
    bitIf isOdd
      (bitIf vi (intAddBits yi (encZ 1)) (intSubBits yi (encZ 1)))
      yi)
    (unaryRangeBits d_u)

theorem BitPoly.recoverEvenBits {m : ℕ}
    {d_u encY encV : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hY : BitPoly encY) (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleySolver.recoverEvenBits (d_u v) (encY v) (encV v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append (BitPoly.append hd hY) hV) (BitPoly.const (unaryConst 16))))
  have hY1 : BitPoly (fun w : Fin (m + 1) → List Bool => encY (Fin.tail w)) := hY.comp (fun j => BitPoly.proj j.succ)
  have hV1 : BitPoly (fun w : Fin (m + 1) → List Bool => encV (Fin.tail w)) := hV.comp (fun j => BitPoly.proj j.succ)
  have hyi := BitPolyFearnleyPrim.BitPoly.framedNth hY1 (BitPoly.proj 0)
  have hvi := BitPolyFearnleyPrim.BitPoly.framedNth hV1 (BitPoly.proj 0)
  have hodd := BitPolyFearnleyPrim.BitPoly.headTrue (BitPoly.tail hyi)
  have hbody := BitPoly.bitIf hodd
    (BitPoly.bitIf hvi
      (BitPolyFearnleyPrim.BitPoly.intAddBits hyi (BitPoly.const (encZ 1)))
      (BitPolyFearnleyPrim.BitPoly.intSubBits hyi (BitPoly.const (encZ 1))))
    hyi
  exact (BitPolyFearnleyState.BitPoly.framedMapBits hbd hbody
    (BitPolyFearnleyState.BitPoly.unaryRangeBits hd)).of_eq fun _ => rfl

/-- Bit-level `Option.or` on `encodeOptVecNat` (`[]` = `none`, `true :: encX` = `some x`). -/
def optVecOrBits (a b : List Bool) : List Bool :=
  bitIf (headTrue a) a b

theorem BitPoly.optVecOrBits {m : ℕ} {a b : (Fin m → List Bool) → List Bool}
    (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyFearnleySolver.optVecOrBits (a v) (b v)) :=
  BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue ha) ha hb

theorem optVecOrBits_eq {d : ℕ} (a b : Option (Fin d → ℕ)) :
    optVecOrBits (encodeOptVecNat a) (encodeOptVecNat b) = encodeOptVecNat (a.or b) := by
  cases a <;> simp [optVecOrBits, encodeOptVecNat, headTrue, bitIf]


/-! ### Correctness Lemmas for Section 3 Utilities -/

theorem framedReverseBits_eq (L : List (List Bool)) :
    framedReverseBits (encodeFramedList L) = encodeFramedList L.reverse := by
  unfold framedReverseBits
  have hfold : ∀ (M acc : List (List Bool)),
      M.foldl (fun a x => frame x ++ a) (encodeFramedList acc) =
        encodeFramedList (M.reverse ++ acc) := by
    intro M
    induction M with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [← encodeFramedList_cons, ih (x :: acc)]
  have hlen_app : ∀ (A B : List (List Bool)),
      (encodeFramedList (A ++ B)).length =
        (encodeFramedList A).length + (encodeFramedList B).length := by
    intro A B; induction A with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.cons_append, encodeFramedList_cons, List.length_append, ih]; omega
  have hlen_rev : ∀ (M : List (List Bool)),
      (encodeFramedList M.reverse).length = (encodeFramedList M).length := by
    intro M; induction M with
    | nil => simp [encodeFramedList]
    | cons a as ih =>
      simp only [List.reverse_cons, hlen_app, encodeFramedList_cons, encodeFramedList,
        List.length_append, List.length_nil, ih]; omega
  rw [framedFoldBits_eq (by
    intro k hk
    have h1 := pack2_length_le (encodeFramedList (L.drop k))
      ((L.take k).foldl (fun a x => frame x ++ a) [])
    have h2 := encodeFramedList_drop_length_le L k
    have h3 : ((L.take k).foldl (fun a x => frame x ++ a) []).length ≤ (encodeFramedList L).length := by
      have h0 : ([] : List Bool) = encodeFramedList [] := rfl
      rw [h0, hfold (L.take k) [], List.append_nil, hlen_rev]
      have hsp := List.take_append_drop k L
      have hL := congrArg (fun M => (encodeFramedList M).length) hsp
      rw [hlen_app] at hL; omega
    have hbd := pad1024_length (encodeFramedList L)
    omega)]
  have h0 : ([] : List Bool) = encodeFramedList [] := rfl
  rw [h0, hfold L [], List.append_nil]

/-- Pure insertion into a list of integers (sorted ascending). -/
def insertSortedInt (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSortedInt x as

/-- Pure insertion sort on `List ℤ`. -/
def insertionSortInt (L : List ℤ) : List ℤ :=
  L.foldl (fun acc x => insertSortedInt x acc) []

private lemma insertSortedInt_perm (x : ℤ) (L : List ℤ) :
    (insertSortedInt x L).Perm (x :: L) := by
  induction L with
  | nil => simp [insertSortedInt]
  | cons a as ih =>
    unfold insertSortedInt; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons a).trans (List.Perm.swap x a as)

private lemma insertSortedInt_pairwise (x : ℤ) {L : List ℤ} (hL : L.Pairwise (· ≤ ·)) :
    (insertSortedInt x L).Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp [insertSortedInt]
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    unfold insertSortedInt; split_ifs with hxa
    · rw [List.pairwise_cons]
      exact ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxa
        · exact le_trans hxa (hL.1 y hy'),
        List.pairwise_cons.mpr hL⟩
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, ih hL.2⟩
      have hmem := (insertSortedInt_perm x as).subset hy
      rcases List.mem_cons.mp hmem with rfl | hy'
      · omega
      · exact hL.1 y hy'

private lemma insertionSortInt_perm (L : List ℤ) : (insertionSortInt L).Perm L := by
  have hgen : ∀ (M acc : List ℤ),
      (M.foldl (fun a x => insertSortedInt x a) acc).Perm (M ++ acc) := by
    intro M; induction M with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.cons_append]
      exact (ih _).trans ((List.Perm.append_left xs (insertSortedInt_perm x acc)).trans
        List.perm_middle)
  simpa [insertionSortInt] using hgen L []

private lemma insertionSortInt_pairwise (L : List ℤ) : (insertionSortInt L).Pairwise (· ≤ ·) := by
  have hgen : ∀ (M acc : List ℤ), acc.Pairwise (· ≤ ·) →
      (M.foldl (fun a x => insertSortedInt x a) acc).Pairwise (· ≤ ·) := by
    intro M; induction M with
    | nil => intro acc h; exact h
    | cons x xs ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (insertSortedInt_pairwise x h)
  exact hgen L [] List.Pairwise.nil

private lemma insertionSortInt_map_natCast (L : List ℕ) :
    insertionSortInt (L.map (fun n : ℕ => (n : ℤ))) =
      (L.mergeSort (fun a b => decide (a ≤ b))).map (fun n : ℕ => (n : ℤ)) := by
  have hp1 : (insertionSortInt (L.map (fun n : ℕ => (n : ℤ)))).Pairwise (· ≤ ·) :=
    insertionSortInt_pairwise _
  have hms_pw : (L.mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) := by
    have hp := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by by_cases h : a ≤ b <;> simp [h] <;> omega) L
    exact hp.imp fun h => of_decide_eq_true h
  have hp2 : ((L.mergeSort (fun a b => decide (a ≤ b))).map (fun n : ℕ => (n : ℤ))).Pairwise (· ≤ ·) :=
    hms_pw.map (fun n : ℕ => (n : ℤ)) (fun _ _ h => Int.ofNat_le.mpr h)
  have hperm : (insertionSortInt (L.map (fun n : ℕ => (n : ℤ)))).Perm
      ((L.mergeSort (fun a b => decide (a ≤ b))).map (fun n : ℕ => (n : ℤ))) :=
    (insertionSortInt_perm _).trans ((List.mergeSort_perm L _).symm.map _)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hp1 hp2

private lemma encodeFramedList_append (A B : List (List Bool)) :
    encodeFramedList (A ++ B) = encodeFramedList A ++ encodeFramedList B := by
  induction A with
  | nil => simp [encodeFramedList]
  | cons a as ih => simp [encodeFramedList_cons, ih, List.append_assoc]

private lemma insertSortedIntBits_eq {bd : List Bool} (x : ℤ) (L : List ℤ)
    (hbd : 4 * (encodeFramedList (L.map encZ)).length + (frame (encZ x)).length + 14 ≤ bd.length) :
    insertSortedIntBits bd (encZ x) (encodeFramedList (L.map encZ)) =
      encodeFramedList ((insertSortedInt x L).map encZ) := by
  unfold insertSortedIntBits
  dsimp only
  set step : List Bool → List Bool → List Bool := fun acc elem =>
    let ins := fstBits acc
    let out := sndBits acc
    bitIf ins
      (pack2 [true] (out ++ frame elem))
      (bitIf (intLeBits (encZ x) elem)
        (pack2 [true] (out ++ frame (encZ x) ++ frame elem))
        (pack2 [] (out ++ frame elem)))
  have hfold_true : ∀ (M : List ℤ) (out : List Bool),
      (M.map encZ).foldl step (pack2 [true] out) =
        pack2 [true] (out ++ encodeFramedList (M.map encZ)) := by
    intro M; induction M with
    | nil => intro out; simp [encodeFramedList]
    | cons a as ih =>
      intro out
      simp only [List.map_cons, List.foldl_cons, encodeFramedList_cons]
      have hs : step (pack2 [true] out) (encZ a) = pack2 [true] (out ++ frame (encZ a)) := by
        simp [step, fstBits_pack2, sndBits_pack2, bitIf]
      rw [hs, ih, List.append_assoc]
  have hfold_false : ∀ (M : List ℤ) (out : List Bool),
      (M.map encZ).foldl step (pack2 [] out) =
        if ∃ a ∈ M, x ≤ a then
          pack2 [true] (out ++ encodeFramedList ((insertSortedInt x M).map encZ))
        else
          pack2 [] (out ++ encodeFramedList (M.map encZ)) := by
    intro M; induction M with
    | nil => intro out; simp [encodeFramedList]
    | cons a as ih =>
      intro out
      simp only [List.map_cons, List.foldl_cons]
      have hle : intLeBits (encZ x) (encZ a) = if x ≤ a then [true] else [] := by
        unfold encZ; exact intLeBits_eq x a
      by_cases hxa : x ≤ a
      · have hs : step (pack2 [] out) (encZ a) =
            pack2 [true] (out ++ frame (encZ x) ++ frame (encZ a)) := by
          simp [step, fstBits_pack2, sndBits_pack2, hle, hxa, bitIf]
        have hex : ∃ b ∈ a :: as, x ≤ b := ⟨a, List.mem_cons_self .., hxa⟩
        rw [hs, hfold_true, if_pos hex]
        simp [insertSortedInt, hxa, encodeFramedList_cons, List.append_assoc]
      · have hs : step (pack2 [] out) (encZ a) = pack2 [] (out ++ frame (encZ a)) := by
          simp [step, fstBits_pack2, sndBits_pack2, hle, hxa, bitIf]
        rw [hs, ih]
        by_cases hex : ∃ b ∈ as, x ≤ b
        · have hex' : ∃ b ∈ a :: as, x ≤ b := by
            obtain ⟨b, hb, hxb⟩ := hex; exact ⟨b, List.mem_cons_of_mem a hb, hxb⟩
          rw [if_pos hex, if_pos hex']
          simp [insertSortedInt, hxa, encodeFramedList_cons, List.append_assoc]
        · have hex' : ¬ ∃ b ∈ a :: as, x ≤ b := by
            rintro ⟨b, hb, hxb⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hxa hxb
            · exact hex ⟨b, hb', hxb⟩
          rw [if_neg hex, if_neg hex']
          simp [encodeFramedList_cons, List.append_assoc]
  have hlen_ins : ∀ (M : List ℤ),
      (encodeFramedList ((insertSortedInt x M).map encZ)).length =
        (encodeFramedList (M.map encZ)).length + (frame (encZ x)).length := by
    intro M; induction M with
    | nil => simp [insertSortedInt, encodeFramedList]
    | cons a as ih =>
      unfold insertSortedInt; split_ifs
      · simp [encodeFramedList_cons, List.length_append]; omega
      · simp [encodeFramedList_cons, List.length_append, ih]; omega
  rw [framedFoldBits_eq (by
    intro k hk
    have htk : (L.map encZ).take k = (L.take k).map encZ := (List.map_take ..).symm
    rw [htk, hfold_false (L.take k) []]
    have hdrop := encodeFramedList_drop_length_le (L.map encZ) k
    have htake_le : (encodeFramedList ((L.take k).map encZ)).length ≤
        (encodeFramedList (L.map encZ)).length := by
      have hsp := congrArg (fun M => (encodeFramedList (M.map encZ)).length) (List.take_append_drop k L)
      rw [List.map_append, encodeFramedList_append, List.length_append] at hsp; omega
    simp only [List.nil_append]
    split_ifs
    · have hp1 := pack2_length_le (encodeFramedList ((L.map encZ).drop k))
        (pack2 [true] (encodeFramedList ((insertSortedInt x (L.take k)).map encZ)))
      have hp2 := pack2_length_le [true] (encodeFramedList ((insertSortedInt x (L.take k)).map encZ))
      simp only [List.length_cons, List.length_nil, hlen_ins] at hp2
      omega
    · have hp1 := pack2_length_le (encodeFramedList ((L.map encZ).drop k))
        (pack2 [] (encodeFramedList ((L.take k).map encZ)))
      have hp2 := pack2_length_le [] (encodeFramedList ((L.take k).map encZ))
      simp only [List.length_nil] at hp2
      omega)]
  rw [hfold_false L []]
  split_ifs with hex
  · simp [fstBits_pack2, sndBits_pack2, bitIf]
  · simp only [fstBits_pack2, sndBits_pack2, List.nil_append, bitIf]
    have hins_end : ∀ M : List ℤ, (¬ ∃ a ∈ M, x ≤ a) → insertSortedInt x M = M ++ [x] := by
      intro M; induction M with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hno
        have hxa : ¬ x ≤ a := fun h => hno ⟨a, List.mem_cons_self .., h⟩
        have hno' : ¬ ∃ b ∈ as, x ≤ b := fun ⟨b, hb, hxb⟩ => hno ⟨b, List.mem_cons_of_mem a hb, hxb⟩
        simp [insertSortedInt, hxa, ih hno']
    rw [hins_end L hex, List.map_append, encodeFramedList_append]
    simp [encodeFramedList]

theorem sortIntListBits_eq (L : List ℤ) :
    sortIntListBits (encodeFramedList (L.map encZ)) =
      encodeFramedList ((insertionSortInt L).map encZ) := by
  unfold sortIntListBits
  dsimp only
  set bd := pad1024 (encodeFramedList (L.map encZ))
  have hbd_len : bd.length = 1024 * ((encodeFramedList (L.map encZ)).length + 1) :=
    pad1024_length _
  have hlen_perm : ∀ {A B : List ℤ}, A.Perm B →
      (encodeFramedList (A.map encZ)).length = (encodeFramedList (B.map encZ)).length := by
    intro A B hP
    induction hP with
    | nil => rfl
    | cons x _ ih => simp [encodeFramedList_cons, List.length_append, ih]
    | swap x y _ => simp [encodeFramedList_cons, List.length_append]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have htake_le : ∀ k, (encodeFramedList ((L.take k).map encZ)).length ≤
      (encodeFramedList (L.map encZ)).length := by
    intro k
    have hsp := congrArg (fun M => (encodeFramedList (M.map encZ)).length) (List.take_append_drop k L)
    rw [List.map_append, encodeFramedList_append, List.length_append] at hsp; omega
  have hfold_eq : ∀ (k : ℕ) (hk : k ≤ L.length),
      ((L.take k).map encZ).foldl (fun acc x => insertSortedIntBits bd x acc) [] =
        encodeFramedList ((insertionSortInt (L.take k)).map encZ) := by
    intro k
    induction k with
    | zero => intro _; simp [insertionSortInt, encodeFramedList]
    | succ k' ih =>
      intro hk
      have htake_succ : L.take (k' + 1) = L.take k' ++ [L[k']] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
      rw [htake_succ, List.map_append, List.foldl_append, ih (by omega)]
      simp only [List.map_singleton, List.foldl_cons, List.foldl_nil]
      have hmem_le : (frame (encZ L[k'])).length ≤ (encodeFramedList (L.map encZ)).length := by
        have hsp := congrArg (fun M => (encodeFramedList (M.map encZ)).length) (List.take_append_drop (k' + 1) L)
        rw [htake_succ, List.map_append, List.map_append, encodeFramedList_append,
          encodeFramedList_append, List.length_append, List.length_append] at hsp
        simp only [List.map_singleton, encodeFramedList_cons, encodeFramedList,
          List.append_nil] at hsp
        omega
      have hperm_len : (encodeFramedList ((insertionSortInt (L.take k')).map encZ)).length ≤
          (encodeFramedList (L.map encZ)).length := by
        rw [hlen_perm (insertionSortInt_perm _)]; exact htake_le k'
      rw [insertSortedIntBits_eq L[k'] (insertionSortInt (L.take k')) (by omega)]
      have hfold_step : insertSortedInt L[k'] (insertionSortInt (L.take k')) =
          insertionSortInt (L.take (k' + 1)) := by
        unfold insertionSortInt; rw [htake_succ, List.foldl_append]; rfl
      rw [hfold_step, htake_succ]
  rw [framedFoldBits_eq (by
    intro k hk
    have htk : (L.map encZ).take k = (L.take k).map encZ := (List.map_take ..).symm
    have hkl : k ≤ L.length := by simp at hk; exact hk
    rw [htk, hfold_eq k hkl]
    have hp := pack2_length_le (encodeFramedList ((L.map encZ).drop k))
      (encodeFramedList ((insertionSortInt (L.take k)).map encZ))
    have hdrop := encodeFramedList_drop_length_le (L.map encZ) k
    have hperm_len : (encodeFramedList ((insertionSortInt (L.take k)).map encZ)).length ≤
        (encodeFramedList (L.map encZ)).length := by
      rw [hlen_perm (insertionSortInt_perm _)]; exact htake_le k
    omega)]
  have hall := hfold_eq L.length (le_refl _)
  simpa [List.take_length] using hall

theorem listMedianBits_eq (L : List ℕ) :
    listMedianBits (encodeFramedList (L.map (fun n : ℕ => encZ (n : ℤ)))) =
      encZ (listMedian L : ℤ) := by
  unfold listMedianBits listMedian
  dsimp only
  have hmap : L.map (fun n : ℕ => encZ (n : ℤ)) = (L.map (fun n : ℕ => (n : ℤ))).map encZ := by
    rw [List.map_map]; rfl
  rw [hmap, sortIntListBits_eq, insertionSortInt_map_natCast, List.map_map]
  set S := L.mergeSort (fun a b => decide (a ≤ b))
  have hSlen : S.length = L.length := (List.mergeSort_perm L _).length_eq
  rw [framedLenUnaryBits_eq, List.length_map, halfUnaryBits_eq, nonNilBits_eq]
  cases hS : S with
  | nil =>
    simp [encodeFramedList, bitIf]
  | cons a as =>
    have hne : encodeFramedList ((a :: as).map (encZ ∘ fun n : ℕ => (n : ℤ))) ≠ [] := by
      simp [encodeFramedList_cons, frame_eq, EntropyGames.encodeNat]
    have hlen_eq : (a :: as).length = L.length := by rw [← hS, hSlen]
    simp only [hne, ↓reduceIte, bitIf, hlen_eq]
    have hidx : L.length / 2 < (a :: as).length := by
      rw [hlen_eq]; exact Nat.div_lt_self (by simp [← hlen_eq]) (by norm_num)
    have hnth := framedNth_encodeFramedList ((a :: as).map (encZ ∘ fun n : ℕ => (n : ℤ)))
      (unaryConst (L.length / 2)) (by simp only [unaryConst_length, List.length_map]; exact hidx)
    rw [hnth]
    simp only [unaryConst_length, List.getElem_map, Function.comp_apply,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]

private lemma encodeVecNat_nth {d : ℕ} (x : Fin d → ℕ) (i : Fin d) :
    framedNth (encodeVecNat x) (unaryConst i.val) = encZ (x i : ℤ) := by
  unfold encodeVecNat
  rw [framedNth_encodeFramedList _ (unaryConst i.val) (by simp [unaryConst_length])]
  simp [unaryConst_length]

private lemma encodeVecSign_nth {d : ℕ} (v : Fin d → Sign) (i : Fin d) :
    framedNth (encodeVecSign v) (unaryConst i.val) = if v i then [true] else [] := by
  unfold encodeVecSign
  rw [framedNth_encodeFramedList _ (unaryConst i.val) (by simp [unaryConst_length])]
  simp [unaryConst_length]

private lemma encodeFramedList_length_le {L : List (List Bool)} {B : ℕ}
    (h : ∀ s ∈ L, s.length ≤ B) :
    (encodeFramedList L).length ≤ L.length * (3 * B + 4) := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons x xs ih =>
    simp only [encodeFramedList_cons, List.length_append, List.length_cons]
    have h1 := frame_length_le x
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun s hs => h s (List.mem_cons_of_mem x hs))
    nlinarith

private lemma unaryRange_length_le (d : ℕ) :
    (encodeFramedList ((List.finRange d).map fun i => unaryConst i.val)).length ≤
      d * (3 * d + 4) := by
  have h := encodeFramedList_length_le
    (L := (List.finRange d).map fun i => unaryConst i.val) (B := d)
    (fun s hs => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      rw [unaryConst_length]; omega)
  simpa [List.length_map, List.length_finRange] using h

private lemma frame_mem_encodeFramedList_le {M : List (List Bool)} {e : List Bool} (he : e ∈ M) :
    (frame e).length ≤ (encodeFramedList M).length := by
  induction M with
  | nil => cases he
  | cons a as ih =>
    simp only [encodeFramedList_cons, List.length_append]
    rcases List.mem_cons.mp he with rfl | he'
    · omega
    · have := ih he'; omega

theorem coordMedianBits_eq {d : ℕ} (xs : List (Fin d → ℕ)) :
    coordMedianBits (unaryConst d) (encodeFramedList (xs.map encodeVecNat)) =
      encodeVecNat (coordMedian xs) := by
  unfold coordMedianBits
  dsimp only
  set encXs := encodeFramedList (xs.map encodeVecNat)
  set bd := pad1024 (mulUnary (unaryConst d ++ [true]) (unaryConst d ++ encXs ++ unaryConst 16))
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + encXs.length + 16) + 1) := by
    rw [show bd = _ from rfl, pad1024_length, mulUnary_length, List.length_append,
      List.length_append, List.length_append, unaryConst_length, unaryConst_length,
      List.length_singleton]
  have hcol : ∀ i : Fin d,
      framedMapBits bd (fun encX => framedNth encX (unaryConst i.val)) encXs =
      encodeFramedList ((xs.map (fun x => x i)).map (fun n : ℕ => encZ (n : ℤ))) := by
    intro i
    have hmap_len : (encodeFramedList ((xs.map encodeVecNat).map
        (fun encX => framedNth encX (unaryConst i.val)))).length ≤ encXs.length := by
      have hgen : ∀ M : List (Fin d → ℕ),
          (encodeFramedList ((M.map encodeVecNat).map
            (fun encX => framedNth encX (unaryConst i.val)))).length ≤
          (encodeFramedList (M.map encodeVecNat)).length := by
        intro M; induction M with
        | nil => simp [encodeFramedList]
        | cons x xs' ih =>
          simp only [List.map_cons, encodeFramedList_cons, List.length_append, encodeVecNat_nth]
          have hmem : encZ (x i : ℤ) ∈ (List.finRange d).map (fun j => encZ (x j : ℤ)) :=
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
          have hf1 : (frame (encZ (x i : ℤ))).length ≤ (encodeVecNat x).length :=
            frame_mem_encodeFramedList_le hmem
          have hf2 : (encodeVecNat x).length ≤ (frame (encodeVecNat x)).length := by
            rw [frame_eq, List.length_append]; omega
          omega
      exact hgen xs
    rw [framedMapBits_eq (by nlinarith)]
    rw [List.map_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro x _; exact encodeVecNat_nth x i
  have hcoord_len : ∀ i : Fin d, (frame (encZ (coordMedian xs i : ℤ))).length ≤ encXs.length + 16 := by
    intro i
    unfold coordMedian listMedian
    set L := xs.map (fun x => x i)
    set S := L.mergeSort (fun a b => decide (a ≤ b))
    cases hS : S with
    | nil =>
      have h1 : (frame (encZ (1 : ℤ))).length ≤ 16 := by
        have hf := frame_length_le (encZ 1)
        have hl : (encZ 1).length = 2 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
        omega
      simp [List.getD_eq_getElem?_getD]; omega
    | cons a as =>
      have hidx : L.length / 2 < (a :: as).length := by
        have hlen_eq : (a :: as).length = L.length := by rw [← hS]; exact (List.mergeSort_perm L _).length_eq
        rw [hlen_eq]; exact Nat.div_lt_self (by simp [← hlen_eq]) (by norm_num)
      have hmemS : (a :: as)[L.length / 2] ∈ S := by rw [hS]; exact List.getElem_mem hidx
      have hmemL : (a :: as)[L.length / 2] ∈ L := (List.mergeSort_perm L _).subset hmemS
      obtain ⟨x, hx, hxi⟩ := List.mem_map.mp hmemL
      have hget : (a :: as).getD (L.length / 2) 1 = x i := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, hxi]
      rw [hget]
      have hmem1 : encZ (x i : ℤ) ∈ (List.finRange d).map (fun j => encZ (x j : ℤ)) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hmem2 : encodeVecNat x ∈ xs.map encodeVecNat := List.mem_map.mpr ⟨x, hx, rfl⟩
      have h1 : (frame (encZ (x i : ℤ))).length ≤ (encodeVecNat x).length := frame_mem_encodeFramedList_le hmem1
      have h2 : (encodeVecNat x).length ≤ (frame (encodeVecNat x)).length := by
        rw [frame_eq, List.length_append]; omega
      have h3 : (frame (encodeVecNat x)).length ≤ encXs.length := frame_mem_encodeFramedList_le hmem2
      omega
  rw [unaryRangeBits_eq]
  have hrng := unaryRange_length_le d
  have hout_len : (encodeFramedList (((List.finRange d).map fun i => unaryConst i.val).map
      (fun i_u => listMedianBits (framedMapBits bd (fun encX => framedNth encX i_u) encXs)))).length ≤
      d * (encXs.length + 16) := by
    rw [List.map_map]
    have hmap_eq : ((List.finRange d).map ((fun i_u =>
        listMedianBits (framedMapBits bd (fun encX => framedNth encX i_u) encXs)) ∘
        fun i : Fin d => unaryConst i.val)) =
      (List.finRange d).map (fun i => encZ (coordMedian xs i : ℤ)) := by
      apply List.map_congr_left
      intro i _; simp only [Function.comp_apply, hcol i, listMedianBits_eq]; rfl
    rw [hmap_eq]
    have hgen : ∀ M : List (Fin d),
        (encodeFramedList (M.map fun i => encZ (coordMedian xs i : ℤ))).length ≤
        M.length * (encXs.length + 16) := by
      intro M; induction M with
      | nil => simp [encodeFramedList]
      | cons j js ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
        have := hcoord_len j; nlinarith
    simpa [List.length_finRange] using hgen (List.finRange d)
  rw [framedMapBits_eq (by nlinarith)]
  rw [List.map_map]; unfold encodeVecNat; congr 1
  apply List.map_congr_left
  intro i _; simp only [Function.comp_apply, hcol i, listMedianBits_eq]; rfl

theorem modFeedbackBits_eq {d : ℕ} (x y : Fin d → ℕ) (v : Fin d → Sign) :
    modFeedbackBits (unaryConst d) (encodeVecNat x) (encodeVecNat y) (encodeVecSign v) =
      encodeVecSign (modFeedback x y v) := by
  unfold modFeedbackBits
  dsimp only
  set bd := pad1024 (mulUnary (unaryConst d ++ [true])
    (unaryConst d ++ encodeVecNat x ++ encodeVecNat y ++ encodeVecSign v ++ unaryConst 16))
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + (encodeVecNat x).length +
      (encodeVecNat y).length + (encodeVecSign v).length + 16) + 1) := by
    rw [show bd = _ from rfl, pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  rw [unaryRangeBits_eq]
  have hstep_eq : ∀ i : Fin d,
      (let xi := framedNth (encodeVecNat x) (unaryConst i.val)
       let yi := framedNth (encodeVecNat y) (unaryConst i.val)
       let vi := framedNth (encodeVecSign v) (unaryConst i.val)
       bitIf (intLtBits xi yi) [true] (bitIf (intLtBits yi xi) [] vi)) =
      if modFeedback x y v i then [true] else [] := by
    intro i
    dsimp only
    rw [encodeVecNat_nth, encodeVecNat_nth, encodeVecSign_nth]
    unfold encZ modFeedback
    rw [intLtBits_eq, intLtBits_eq]
    by_cases h1 : x i < y i
    · have h1z : ((x i : ℤ) < (y i : ℤ)) := by omega
      simp [h1, h1z, bitIf]
    · by_cases h2 : y i < x i
      · have h1z : ¬ ((x i : ℤ) < (y i : ℤ)) := by omega
        have h2z : ((y i : ℤ) < (x i : ℤ)) := by omega
        simp [h1, h2, h1z, h2z, bitIf]
      · have h1z : ¬ ((x i : ℤ) < (y i : ℤ)) := by omega
        have h2z : ¬ ((y i : ℤ) < (x i : ℤ)) := by omega
        simp [h1, h2, h1z, h2z, bitIf]
  have hrng := unaryRange_length_le d
  have hout_len : (encodeFramedList (((List.finRange d).map fun i => unaryConst i.val).map fun i_u =>
      let xi := framedNth (encodeVecNat x) i_u
      let yi := framedNth (encodeVecNat y) i_u
      let vi := framedNth (encodeVecSign v) i_u
      bitIf (intLtBits xi yi) [true] (bitIf (intLtBits yi xi) [] vi))).length ≤ 10 * d := by
    rw [List.map_map]
    have h1 := encodeFramedList_length_le
      (L := (List.finRange d).map fun i => if modFeedback x y v i then [true] else []) (B := 1)
      (fun s hs => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; split_ifs <;> simp)
    have hmap : ((List.finRange d).map ((fun i_u =>
        let xi := framedNth (encodeVecNat x) i_u
        let yi := framedNth (encodeVecNat y) i_u
        let vi := framedNth (encodeVecSign v) i_u
        bitIf (intLtBits xi yi) [true] (bitIf (intLtBits yi xi) [] vi)) ∘
        fun i : Fin d => unaryConst i.val)) =
      (List.finRange d).map (fun i => if modFeedback x y v i then [true] else []) := by
      apply List.map_congr_left; intro i _; exact hstep_eq i
    rw [hmap]; simp only [List.length_map, List.length_finRange] at h1; omega
  rw [framedMapBits_eq (by nlinarith)]
  rw [List.map_map]; unfold encodeVecSign; congr 1
  apply List.map_congr_left; intro i _; exact hstep_eq i

theorem recoverEvenBits_eq {d : ℕ} (y : Fin d → ℕ) (v : Fin d → Sign) (hy : ∀ i, 1 ≤ y i) :
    recoverEvenBits (unaryConst d) (encodeVecNat y) (encodeVecSign v) =
      encodeVecNat (recoverEven y v) := by
  unfold recoverEvenBits
  dsimp only
  set bd := pad1024 (mulUnary (unaryConst d ++ [true])
    (unaryConst d ++ encodeVecNat y ++ encodeVecSign v ++ unaryConst 16))
  have hbd_len : bd.length = 1024 * ((d + 1) * (d + (encodeVecNat y).length +
      (encodeVecSign v).length + 16) + 1) := by
    rw [show bd = _ from rfl, pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  rw [unaryRangeBits_eq]
  have hstep_eq : ∀ i : Fin d,
      (let yi := framedNth (encodeVecNat y) (unaryConst i.val)
       let vi := framedNth (encodeVecSign v) (unaryConst i.val)
       let isOdd := headTrue yi.tail
       bitIf isOdd (bitIf vi (intAddBits yi (encZ 1)) (intSubBits yi (encZ 1))) yi) =
      encZ (recoverEven y v i : ℤ) := by
    intro i
    dsimp only
    rw [encodeVecNat_nth, encodeVecSign_nth]
    have hy1 := hy i
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y i ≠ 0)
    have hy_enc : encZ (y i : ℤ) = false :: (decide (y i % 2 = 1)) :: natToBin (y i / 2) := by
      unfold encZ; rw [encodeInt_natCast, hm, natToBin_succ]
    have hodd : headTrue (encZ (y i : ℤ)).tail = if Even (y i) then [] else [true] := by
      rw [hy_enc]; simp only [List.tail_cons, headTrue]
      by_cases he : Even (y i)
      · have hmod : y i % 2 = 0 := Nat.even_iff.mp he
        simp [he, hmod]
      · have hmod : y i % 2 = 1 := by
          have := Nat.even_iff.not.mp he; omega
        simp [he, hmod]
    rw [hodd]
    unfold recoverEven
    by_cases he : Even (y i)
    · simp [he, bitIf]
    · simp only [he, ↓reduceIte, bitIf]
      cases hv : v i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold encZ; rw [intSubBits_eq]
        congr 1; omega
      · simp only [↓reduceIte]
        unfold encZ; rw [intAddBits_eq]
        congr 1
  have hrng := unaryRange_length_le d
  have hout_len : (encodeFramedList (((List.finRange d).map fun i => unaryConst i.val).map fun i_u =>
      let yi := framedNth (encodeVecNat y) i_u
      let vi := framedNth (encodeVecSign v) i_u
      let isOdd := headTrue yi.tail
      bitIf isOdd (bitIf vi (intAddBits yi (encZ 1)) (intSubBits yi (encZ 1))) yi)).length ≤
      d * (3 * (encodeVecNat y).length + 16) := by
    rw [List.map_map]
    have hmap : ((List.finRange d).map ((fun i_u =>
        let yi := framedNth (encodeVecNat y) i_u
        let vi := framedNth (encodeVecSign v) i_u
        let isOdd := headTrue yi.tail
        bitIf isOdd (bitIf vi (intAddBits yi (encZ 1)) (intSubBits yi (encZ 1))) yi) ∘
        fun i : Fin d => unaryConst i.val)) =
      (List.finRange d).map (fun i => encZ (recoverEven y v i : ℤ)) := by
      apply List.map_congr_left; intro i _; exact hstep_eq i
    rw [hmap]
    have hgen2 : ∀ M : List (Fin d),
        (encodeFramedList (M.map fun i => encZ (recoverEven y v i : ℤ))).length ≤
        M.length * (3 * (encodeVecNat y).length + 16) := by
      intro M; induction M with
      | nil => simp [encodeFramedList]
      | cons j js ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons]
        have hle_val : recoverEven y v j ≤ y j + 1 := by unfold recoverEven; split_ifs <;> omega
        have hbin_le : (natToBin (recoverEven y v j)).length ≤ (natToBin (y j)).length + 1 := by
          by_cases h0 : recoverEven y v j = 0
          · rw [h0]; simp [natToBin]
          · have hy0 : y j ≠ 0 := by have := hy j; omega
            rw [natToBin_length_eq _ h0, natToBin_length_eq _ hy0, Nat.log2_eq_log_two, Nat.log2_eq_log_two]
            have hlog1 : Nat.log 2 (recoverEven y v j) ≤ Nat.log 2 (2 * y j) :=
              Nat.log_mono_right (by have := hy j; omega)
            have hlog2 : Nat.log 2 (2 * y j) = Nat.log 2 (y j) + 1 := by
              rw [mul_comm, Nat.log_mul_base (by norm_num) hy0]
            omega
        have henc_le : (encZ (recoverEven y v j : ℤ)).length ≤ (encZ (y j : ℤ)).length + 1 := by
          unfold encZ; rw [encodeInt_natCast, encodeInt_natCast]
          simp only [List.length_cons]; omega
        have hfr_le := frame_length_le (encZ (recoverEven y v j : ℤ))
        have hmem : encZ (y j : ℤ) ∈ (List.finRange d).map (fun l => encZ (y l : ℤ)) :=
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
        have hyl : (encZ (y j : ℤ)).length ≤ (encodeVecNat y).length := by
          have h1 := frame_mem_encodeFramedList_le hmem
          have h2 : (encZ (y j : ℤ)).length ≤ (frame (encZ (y j : ℤ))).length := by
            rw [frame_eq, List.length_append]; omega
          exact le_trans h2 h1
        nlinarith
    simpa [List.length_finRange] using hgen2 (List.finRange d)
  rw [framedMapBits_eq (by nlinarith)]
  rw [List.map_map]; unfold encodeVecNat; congr 1
  apply List.map_congr_left; intro i _; exact hstep_eq i

/-! ## 4. Contraction Verifier & Sign Oracle (`contractionHV_V_Bits`, `contractionHV_f_Bits`) -/

/-- Bit-level integer absolute value `|x|` on `BitPolyFearnleyPrim.encodeInt`. -/
def intAbsBits (x : List Bool) : List Bool :=
  bitIf (headTrue x) (intNegBits x) x

theorem BitPoly.intAbsBits {m : ℕ} {x : (Fin m → List Bool) → List Bool} (hx : BitPoly x) :
    BitPoly (fun v => BitPolyFearnleySolver.intAbsBits (x v)) :=
  BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue hx)
    (BitPolyFearnleyPrim.BitPoly.intNegBits hx) hx

theorem intAbsBits_eq (z : ℤ) :
    intAbsBits (encZ z) = encZ |z| := by
  unfold intAbsBits encZ
  by_cases hz : z < 0
  · have hh : headTrue (BitPolyFearnleyPrim.encodeInt z) = [true] := by
      unfold BitPolyFearnleyPrim.encodeInt; simp [hz, headTrue]
    rw [hh]; simp only [bitIf, intNegBits_eq, abs_of_neg hz]
  · have hh : headTrue (BitPolyFearnleyPrim.encodeInt z) = [] := by
      unfold BitPolyFearnleyPrim.encodeInt; simp [hz, headTrue]
    rw [hh]; simp only [bitIf, abs_of_nonneg (by omega : 0 ≤ z)]

/-- Build the `encodeOracleQueryInput` bitstring for game `xs = encodeIntGame G`,
grid vector `encX = encodeVecNat x`, dimension `d_u = unaryConst n`, and mesh `k_u = unaryConst k`. -/
def gridToQueryInputBits (xs d_u k_u encX : List Bool) : List Bool :=
  let bd := pad1024 (mulUnary (d_u ++ [true]) (k_u ++ encX ++ unaryConst 16))
  let encLen := encodeNatFromBin (stripTrailingFalse (unaryToBinLoop d_u))
  let flatRats := framedFoldBits bd
    (fun acc xi =>
      let xm1_bin := (intSubBits xi (encZ 1)).tail
      acc ++ encodeDyadicRatBits xm1_bin k_u)
    [] encX
  xs ++ encLen ++ flatRats ++ k_u

theorem BitPoly.gridToQueryInputBits {m : ℕ}
    {xs d_u k_u encX : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hd : BitPoly d_u) (hk : BitPoly k_u) (hX : BitPoly encX) :
    BitPoly (fun v => BitPolyFearnleySolver.gridToQueryInputBits (xs v) (d_u v) (k_u v) (encX v)) := by
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append hk hX) (BitPoly.const (unaryConst 16))))
  have hlen := BitPoly.encodeNatFromBin
    (BitPoly.stripTrailingFalse (BitPoly.comp unaryToBinLoop_bitPoly1 (fun _ => hd)))
  have hk2 : BitPoly (fun w : Fin (m + 2) → List Bool => k_u (Fin.tail (Fin.tail w))) :=
    hk.comp (fun j => BitPoly.proj j.succ.succ)
  have hxm1 := BitPoly.tail (BitPolyFearnleyPrim.BitPoly.intSubBits (BitPoly.proj (m := m + 2) 1) (BitPoly.const (encZ 1)))
  have hstep := BitPoly.append (BitPoly.proj 0)
    (BitPolyFearnleySolver.BitPoly.encodeDyadicRatBits hxm1 hk2)
  have hflat := (BitPolyFearnleyState.BitPoly.framedFoldBits hbd (BitPoly.const []) hX hstep).of_eq
    fun _ => rfl
  exact BitPoly.append (BitPoly.append (BitPoly.append hxs hlen) hflat) hk

private lemma BitPoly.evalDyadicRescaledBits {m : ℕ}
    {a b : (Fin m → List Bool) → List Bool} (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => evalDyadicRescaledBits (a v) (b v)) := by
  have hargs : ∀ k : Fin 2, BitPoly (fun v => if k.val = 0 then b v else a v) := by
    intro k; fin_cases k
    · simpa using hb
    · simpa using ha
  exact (BitPoly.comp evalDyadicRescaledBits_bitPoly2 hargs).of_eq fun _ => rfl

/-- Bit-level `contractionHV_f G x`: returns `encodeVecSign (contractionHV_f G x)`. -/
def contractionHV_f_Bits (xs d_u k_u encX : List Bool) : List Bool :=
  let qInp := gridToQueryInputBits xs d_u k_u encX
  let bd := pad1024 (mulUnary (d_u ++ [true]) (d_u ++ encX ++ unaryConst 16))
  framedMapBits bd (fun i_u =>
    let yIntEnc := evalDyadicRescaledBits qInp i_u
    let yInt_z := false :: decodePrefixNatVal yIntEnc
    let xi := framedNth encX i_u
    let twoXm1_z := intMulBits (encZ 2) (intSubBits xi (encZ 1))
    intLeBits twoXm1_z yInt_z)
    (unaryRangeBits d_u)

theorem BitPoly.contractionHV_f_Bits {m : ℕ}
    {xs d_u k_u encX : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hd : BitPoly d_u) (hk : BitPoly k_u) (hX : BitPoly encX) :
    BitPoly (fun v => BitPolyFearnleySolver.contractionHV_f_Bits (xs v) (d_u v) (k_u v) (encX v)) := by
  unfold BitPolyFearnleySolver.contractionHV_f_Bits
  dsimp only
  have hq := BitPolyFearnleySolver.BitPoly.gridToQueryInputBits hxs hd hk hX
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append hd hX) (BitPoly.const (unaryConst 16))))
  have hq1 := hq.comp (fun j => BitPoly.proj (m := m + 1) j.succ)
  have hX1 := hX.comp (fun j => BitPoly.proj (m := m + 1) j.succ)
  have hyEnc := BitPoly.evalDyadicRescaledBits hq1 (BitPoly.proj (m := m + 1) 0)
  have hyZ := BitPoly.cons false (BitPoly.decodePrefixNatVal hyEnc)
  have hxi := BitPolyFearnleyPrim.BitPoly.framedNth hX1 (BitPoly.proj 0)
  have h2x := BitPolyFearnleyPrim.BitPoly.intMulBits (BitPoly.const (encZ 2))
    (BitPolyFearnleyPrim.BitPoly.intSubBits hxi (BitPoly.const (encZ 1)))
  exact (BitPolyFearnleyState.BitPoly.framedMapBits hbd
    (BitPolyFearnleyPrim.BitPoly.intLeBits h2x hyZ)
    (BitPolyFearnleyState.BitPoly.unaryRangeBits hd)).of_eq fun _ => rfl

/-- Bit-level `contractionHV_V G x`: returns `[true]` iff `contractionHV_V G x = true`, else `[]`. -/
def contractionHV_V_Bits (xs d_u k0_u B_u k_u encX : List Bool) : List Bool :=
  let qInp := gridToQueryInputBits xs d_u k_u encX
  let B_z := BitPolyFearnleyState.unaryToIntBits B_u
  let pow2k0_z := false :: twoPowBinBits (k0_u ++ k0_u)
  let scale_z := intMulBits (encZ 4) (intMulBits B_z pow2k0_z)
  let rhs_z := false :: twoPowBinBits (true :: k_u)
  let bd := pad1024 (mulUnary (d_u ++ [true]) (d_u ++ unaryConst 16))
  framedFoldBits bd (fun acc i_u =>
    let yIntEnc := evalDyadicRescaledBits qInp i_u
    let yInt_z := false :: decodePrefixNatVal yIntEnc
    let xi := framedNth encX i_u
    let twoXm1_z := intMulBits (encZ 2) (intSubBits xi (encZ 1))
    let absDiff_z := intAbsBits (intSubBits yInt_z twoXm1_z)
    let ok := intLeBits (intMulBits absDiff_z scale_z) rhs_z
    boolAnd acc ok)
    [true] (unaryRangeBits d_u)

theorem BitPoly.contractionHV_V_Bits {m : ℕ}
    {xs d_u k0_u B_u k_u encX : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hd : BitPoly d_u) (hk0 : BitPoly k0_u)
    (hB : BitPoly B_u) (hk : BitPoly k_u) (hX : BitPoly encX) :
    BitPoly (fun v => BitPolyFearnleySolver.contractionHV_V_Bits
      (xs v) (d_u v) (k0_u v) (B_u v) (k_u v) (encX v)) := by
  unfold BitPolyFearnleySolver.contractionHV_V_Bits
  dsimp only
  have hq := BitPolyFearnleySolver.BitPoly.gridToQueryInputBits hxs hd hk hX
  have hBz := BitPolyFearnleyState.BitPoly.unaryToIntBits hB
  have hpow := BitPoly.cons false (BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits (BitPoly.append hk0 hk0))
  have hscale := BitPolyFearnleyPrim.BitPoly.intMulBits (BitPoly.const (encZ 4))
    (BitPolyFearnleyPrim.BitPoly.intMulBits hBz hpow)
  have hrhs := BitPoly.cons false (BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits (BitPoly.cons true hk))
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append hd (BitPoly.const (unaryConst 16))))
  have hq2 := hq.comp (fun j => BitPoly.proj (m := m + 2) j.succ.succ)
  have hX2 := hX.comp (fun j => BitPoly.proj (m := m + 2) j.succ.succ)
  have hscale2 := hscale.comp (fun j => BitPoly.proj (m := m + 2) j.succ.succ)
  have hrhs2 := hrhs.comp (fun j => BitPoly.proj (m := m + 2) j.succ.succ)
  have hyEnc := BitPoly.evalDyadicRescaledBits hq2 (BitPoly.proj (m := m + 2) 1)
  have hyZ := BitPoly.cons false (BitPoly.decodePrefixNatVal hyEnc)
  have hxi := BitPolyFearnleyPrim.BitPoly.framedNth hX2 (BitPoly.proj 1)
  have h2x := BitPolyFearnleyPrim.BitPoly.intMulBits (BitPoly.const (encZ 2))
    (BitPolyFearnleyPrim.BitPoly.intSubBits hxi (BitPoly.const (encZ 1)))
  have habs := BitPolyFearnleySolver.BitPoly.intAbsBits (BitPolyFearnleyPrim.BitPoly.intSubBits hyZ h2x)
  have hok := BitPolyFearnleyPrim.BitPoly.intLeBits (BitPolyFearnleyPrim.BitPoly.intMulBits habs hscale2) hrhs2
  have hstep := BitPoly.boolAnd (BitPoly.proj 0) hok
  exact (BitPolyFearnleyState.BitPoly.framedFoldBits hbd (BitPoly.const [true])
    (BitPolyFearnleyState.BitPoly.unaryRangeBits hd) hstep).of_eq fun _ => rfl


/-! ### Correctness Theorems for Section 4 (`contractionHV_f_Bits`, `contractionHV_V_Bits`) -/

private lemma encodeDyadicRatBits_length_le (a k : ℕ) :
    (encodeDyadicRatBits (natToBin a) (unaryConst k)).length ≤
      3 * ((natToBin a).length + k) + 20 := by
  rw [encodeDyadicRatBits_eq]
  set r : ℚ := (a : ℚ) / (2 : ℚ) ^ k
  have hnum_le : r.num.natAbs ≤ a := by
    have hmul : (r.num : ℚ) * (2 : ℚ) ^ k = (a : ℚ) * (r.den : ℚ) := by
      have hr : (r.num : ℚ) = r * (r.den : ℚ) := (Rat.mul_den_eq_num r).symm
      rw [hr]; dsimp only [r]; field_simp
    have hmulZ : r.num * ((2 ^ k : ℕ) : ℤ) = (a : ℤ) * (r.den : ℤ) := by
      have : ((2 ^ k : ℕ) : ℚ) = (2 : ℚ) ^ k := by push_cast; rfl
      rw [← this] at hmul; exact_mod_cast hmul
    have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (by dsimp only [r]; positivity)
    have hmulN : r.num.natAbs * 2 ^ k = a * r.den := by
      have : ((r.num.natAbs * 2 ^ k : ℕ) : ℤ) = ((a * r.den : ℕ) : ℤ) := by
        push_cast; rw [abs_of_nonneg hnn]; exact hmulZ
      exact_mod_cast this
    have hden_dvd : r.den ∣ 2 ^ k := by
      have h1 : r.den ∣ r.num.natAbs * 2 ^ k := ⟨a, by linarith⟩
      exact r.reduced.symm.dvd_of_dvd_mul_left h1
    have hden_le : r.den ≤ 2 ^ k := Nat.le_of_dvd (by positivity) hden_dvd
    have h1 : r.num.natAbs * 2 ^ k ≤ a * 2 ^ k := by
      rw [hmulN]; exact Nat.mul_le_mul_left a hden_le
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hden_le : r.den ≤ 2 ^ k := by
    have hmul : (r.num : ℚ) * (2 : ℚ) ^ k = (a : ℚ) * (r.den : ℚ) := by
      have hr : (r.num : ℚ) = r * (r.den : ℚ) := (Rat.mul_den_eq_num r).symm
      rw [hr]; dsimp only [r]; field_simp
    have hmulZ : r.num * ((2 ^ k : ℕ) : ℤ) = (a : ℤ) * (r.den : ℤ) := by
      have : ((2 ^ k : ℕ) : ℚ) = (2 : ℚ) ^ k := by push_cast; rfl
      rw [← this] at hmul; exact_mod_cast hmul
    have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (by dsimp only [r]; positivity)
    have hmulN : r.num.natAbs * 2 ^ k = a * r.den := by
      have : ((r.num.natAbs * 2 ^ k : ℕ) : ℤ) = ((a * r.den : ℕ) : ℤ) := by
        push_cast; rw [abs_of_nonneg hnn]; exact hmulZ
      exact_mod_cast this
    have hden_dvd : r.den ∣ 2 ^ k := by
      have h1 : r.den ∣ r.num.natAbs * 2 ^ k := ⟨a, by linarith⟩
      exact r.reduced.symm.dvd_of_dvd_mul_left h1
    exact Nat.le_of_dvd (by positivity) hden_dvd
  have hencNatBits_len : ∀ n : ℕ, (EntropyGames.encodeNatBits n).length ≤ 2 * (natToBin n).length := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [EntropyGames.encodeNatBits]
      | succ m =>
        rw [EntropyGames.encodeNatBits, natToBin]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
        have hih := ih _ hlt
        simp only [List.length_cons]; omega
  have hencNat_le : ∀ n : ℕ, (EntropyGames.encodeNat n).length ≤ 2 * (natToBin n).length + 4 := by
    intro n; unfold EntropyGames.encodeNat
    have h1 := hencNatBits_len n
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hnum_bin : (natToBin r.num.natAbs).length ≤ (natToBin a).length := natToBin_length_mono hnum_le
  have hden_bin : (natToBin r.den).length ≤ k + 1 := by
    have h1 := natToBin_length_mono hden_le
    have h2 : (natToBin (2 ^ k)).length = k + 1 := by
      rw [natToBin_length_eq (2 ^ k) (by positivity), Nat.log2_eq_log_two, Nat.log_pow (by norm_num)]
    omega
  unfold EntropyGames.encodeRat EntropyGames.encodeInt
  simp only [List.length_append, List.length_cons]
  have h1 := hencNat_le r.num.natAbs
  have h2 := hencNat_le r.den
  omega

theorem gridToQueryInputBits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ) (hx : ∀ i, 1 ≤ x i) :
    let k := fearnleyMeshK G
    let inp : OracleQueryInput :=
      { n := n, m := m, r := r,
        game := G, queryVec := gridToUnitQ k x, prec := k }
    gridToQueryInputBits (encodeIntGame G) (unaryConst n) (unaryConst k) (encodeVecNat x) =
      encodeOracleQueryInput inp := by
  dsimp only
  set k := fearnleyMeshK G
  unfold gridToQueryInputBits encodeOracleQueryInput encodeList
  dsimp only
  have hlen_enc : encodeNatFromBin (stripTrailingFalse (unaryToBinLoop (unaryConst n))) =
      EntropyGames.encodeNat n := by
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, unaryConst_length,
      encodeNatFromBin_eq, binVal_natToBin]
  rw [hlen_enc]
  set bd := pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst k ++ encodeVecNat x ++ unaryConst 16))
  have hbd_len : bd.length = 1024 * ((n + 1) * (k + (encodeVecNat x).length + 16) + 1) := by
    rw [show bd = _ from rfl, pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  set step : List Bool → List Bool → List Bool := fun acc xi =>
    acc ++ encodeDyadicRatBits (intSubBits xi (encZ 1)).tail (unaryConst k)
  have hstep_eq : ∀ i : Fin n,
      encodeDyadicRatBits (intSubBits (encZ (x i : ℤ)) (encZ 1)).tail (unaryConst k) =
        EntropyGames.encodeRat (gridToUnitQ k x i) := by
    intro i
    have hsub : (intSubBits (encZ (x i : ℤ)) (encZ 1)).tail = natToBin (x i - 1) := by
      unfold encZ; rw [intSubBits_eq]
      have h1 : (x i : ℤ) - 1 = ((x i - 1 : ℕ) : ℤ) := by have := hx i; omega
      rw [h1, encodeInt_natCast]; rfl
    rw [hsub, encodeDyadicRatBits_eq]; rfl
  have hfold_eq : ∀ (M : List (Fin n)) (acc : List Bool),
      (M.map fun i => encZ (x i : ℤ)).foldl step acc =
        acc ++ (M.map (gridToUnitQ k x)).flatMap EntropyGames.encodeRat := by
    intro M; induction M with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, step, hstep_eq i]
      rw [ih, List.append_assoc]
  have hrat_len : ∀ M : List (Fin n),
      ((M.map (gridToUnitQ k x)).flatMap EntropyGames.encodeRat).length ≤
        M.length * (3 * ((encodeVecNat x).length + k) + 20) := by
    intro M; induction M with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (EntropyGames.encodeRat (gridToUnitQ k x i)).length ≤
          3 * ((natToBin (x i - 1)).length + k) + 20 := by
        rw [← hstep_eq i]
        have hsub : (intSubBits (encZ (x i : ℤ)) (encZ 1)).tail = natToBin (x i - 1) := by
          unfold encZ; rw [intSubBits_eq]
          have h1 : (x i : ℤ) - 1 = ((x i - 1 : ℕ) : ℤ) := by have := hx i; omega
          rw [h1, encodeInt_natCast]; rfl
        rw [hsub]; exact encodeDyadicRatBits_length_le (x i - 1) k
      have h2 : (natToBin (x i - 1)).length ≤ (encodeVecNat x).length := by
        have hle := natToBin_length_mono (Nat.sub_le (x i) 1)
        have hmem : encZ (x i : ℤ) ∈ (List.finRange n).map (fun j => encZ (x j : ℤ)) :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hfr := frame_mem_encodeFramedList_le hmem
        have hfr2 : (encZ (x i : ℤ)).length ≤ (frame (encZ (x i : ℤ))).length := by
          rw [frame_eq, List.length_append]; omega
        have hbin : (natToBin (x i)).length ≤ (encZ (x i : ℤ)).length := by
          unfold encZ; rw [encodeInt_natCast]; simp
        unfold encodeVecNat at *; omega
      nlinarith
  unfold encodeVecNat
  rw [framedFoldBits_eq (by
    intro idx hidx
    have htk : ((List.finRange n).map fun i => encZ (x i : ℤ)).take idx =
        ((List.finRange n).take idx).map fun i => encZ (x i : ℤ) := (List.map_take ..).symm
    rw [htk, hfold_eq, List.nil_append]
    have hp := pack2_length_le
      (encodeFramedList (((List.finRange n).map fun i => encZ (x i : ℤ)).drop idx))
      ((((List.finRange n).take idx).map (gridToUnitQ k x)).flatMap EntropyGames.encodeRat)
    have hdrop := encodeFramedList_drop_length_le ((List.finRange n).map fun i => encZ (x i : ℤ)) idx
    have hrl := hrat_len ((List.finRange n).take idx)
    have htkL : ((List.finRange n).take idx).length ≤ n := by simp
    have hrl' : ((((List.finRange n).take idx).map (gridToUnitQ k x)).flatMap EntropyGames.encodeRat).length ≤
        n * (3 * ((encodeVecNat x).length + k) + 20) :=
      le_trans hrl (Nat.mul_le_mul_right _ htkL)
    unfold encodeVecNat at hbd_len hrl'
    nlinarith)]
  rw [hfold_eq, List.nil_append]
  simp only [List.length_map, List.length_finRange, unaryConst, List.append_assoc]

private theorem contraction_f_iff (k a y : ℕ) (ha : 1 ≤ a) :
    (2 : ℤ) * ((a : ℤ) - 1) ≤ (y : ℤ) ↔
      ((a - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k ≤ (y : ℚ) / (2 : ℚ) ^ (k + 1) := by
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have h2 : ((a - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k = (2 * ((a - 1 : ℕ) : ℚ)) / (2 : ℚ) ^ (k + 1) := by
    rw [pow_succ]; field_simp
  rw [h2, div_le_div_iff_of_pos_right hpos]
  have hcast : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 := by omega
  have hq : (2 : ℚ) * ((a - 1 : ℕ) : ℚ) = (((2 : ℤ) * ((a : ℤ) - 1)) : ℚ) := by
    have hq1 : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by exact_mod_cast hcast
    rw [hq1]; push_cast; rfl
  have hy : (y : ℚ) = ((y : ℤ) : ℚ) := by push_cast; rfl
  rw [hq, hy]
  exact_mod_cast Iff.rfl

private theorem contraction_V_iff (k k0 B a y : ℕ) (ha : 1 ≤ a) (hB : 0 < B) :
    |(y : ℤ) - 2 * ((a : ℤ) - 1)| * (4 * ((B : ℤ) * ((2 ^ (2 * k0) : ℕ) : ℤ))) ≤
        ((2 ^ (k + 1) : ℕ) : ℤ) ↔
      |(y : ℚ) / (2 : ℚ) ^ (k + 1) - ((a - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k| ≤
        (((2 : ℚ)⁻¹ ^ k0) ^ 2 / (2 * (B : ℚ))) / 2 := by
  have hBpos : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
  have h2kpos : (0 : ℚ) < (2 : ℚ) ^ (k + 1) := by positivity
  have hcast_xm1 : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
    exact_mod_cast (by omega : ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1)
  have hdiff : (y : ℚ) / (2 : ℚ) ^ (k + 1) - ((a - 1 : ℕ) : ℚ) / (2 : ℚ) ^ k =
      ((y : ℚ) - 2 * ((a : ℚ) - 1)) / (2 : ℚ) ^ (k + 1) := by
    rw [hcast_xm1, pow_succ]; field_simp
  rw [hdiff, abs_div, abs_of_pos h2kpos]
  have heps : (((2 : ℚ)⁻¹ ^ k0) ^ 2 / (2 * (B : ℚ))) / 2 =
      1 / (4 * (B : ℚ) * (2 : ℚ) ^ (2 * k0)) := by
    rw [inv_pow, inv_pow, ← pow_mul, mul_comm k0 2]
    field_simp; ring
  rw [heps, div_le_div_iff₀ h2kpos (by positivity), one_mul]
  have hcast_lhs : ((|(y : ℤ) - 2 * ((a : ℤ) - 1)| *
      (4 * ((B : ℤ) * ((2 ^ (2 * k0) : ℕ) : ℤ))) : ℤ) : ℚ) =
      |(y : ℚ) - 2 * ((a : ℚ) - 1)| * (4 * (B : ℚ) * (2 : ℚ) ^ (2 * k0)) := by
    push_cast; ring
  have hcast_rhs : (((2 ^ (k + 1) : ℕ) : ℤ) : ℚ) = (2 : ℚ) ^ (k + 1) := by push_cast; rfl
  rw [← hcast_lhs, ← hcast_rhs]
  exact_mod_cast Iff.rfl

theorem contractionHV_f_Bits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ)
    (hx : InGrid (2 ^ fearnleyMeshK G + 1) n x) :
    contractionHV_f_Bits (encodeIntGame G) (unaryConst n) (unaryConst (fearnleyMeshK G)) (encodeVecNat x) =
      encodeVecSign (contractionHV_f G x) := by
  unfold contractionHV_f_Bits
  dsimp only
  have hx1 : ∀ i, 1 ≤ x i := fun i => (hx i).1
  have hz : ∀ j, 0 ≤ gridToUnitQ (fearnleyMeshK G) x j ∧ gridToUnitQ (fearnleyMeshK G) x j ≤ 1 := by
    intro j; unfold gridToUnitQ
    have hxj := hx j
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : x j - 1 ≤ 2 ^ fearnleyMeshK G := by omega
      exact_mod_cast this
  let inp : OracleQueryInput :=
    { n := n, m := m, r := r, game := G,
      queryVec := gridToUnitQ (fearnleyMeshK G) x, prec := fearnleyMeshK G }
  rw [gridToQueryInputBits_eq hn hm hr G x hx1, unaryRangeBits_eq]
  let fstep : List Bool → List Bool := fun i_u =>
    let yIntEnc := evalDyadicRescaledBits (encodeOracleQueryInput inp) i_u
    let yInt_z := false :: decodePrefixNatVal yIntEnc
    let xi := framedNth (encodeVecNat x) i_u
    let twoXm1_z := intMulBits (encZ 2) (intSubBits xi (encZ 1))
    intLeBits twoXm1_z yInt_z
  have hstep_eq : ∀ i : Fin n, fstep (unaryConst i.val) =
      if contractionHV_f G x i then [true] else [] := by
    intro i
    dsimp only [fstep]
    have hi : (unaryConst i.val).length < inp.n := by rw [unaryConst_length]; exact i.isLt
    rw [evalDyadicRescaledBits_eq inp hz (unaryConst i.val) hi]
    have hfin : (⟨(unaryConst i.val).length, hi⟩ : Fin n) = i := by
      ext; exact unaryConst_length i.val
    rw [hfin]
    have hdec : decodePrefixNatVal (EntropyGames.encodeNat (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i)) =
        natToBin (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) := by
      simpa using decodePrefixNatVal_encodeNat_append (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) []
    rw [hdec, encodeVecNat_nth]
    have hyZ : false :: natToBin (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) =
        encZ (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) :=
      (encodeInt_natCast _).symm
    rw [hyZ]
    unfold encZ; rw [intSubBits_eq, intMulBits_eq, intLeBits_eq]
    have hiff := contraction_f_iff (fearnleyMeshK G) (x i)
      (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) (hx1 i)
    have hcf : contractionHV_f G x i =
        decide (((x i - 1 : ℕ) : ℚ) / (2 : ℚ) ^ fearnleyMeshK G ≤
          (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℚ) /
            (2 : ℚ) ^ (fearnleyMeshK G + 1)) := rfl
    rw [hcf]
    by_cases h : (2 : ℤ) * ((x i : ℤ) - 1) ≤ (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ)
    · rw [if_pos h, decide_eq_true (hiff.mp h)]; rfl
    · rw [if_neg h, decide_eq_false (fun hc => h (hiff.mpr hc))]; rfl
  have hrng := unaryRange_length_le n
  have hbd_len : (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst n ++ encodeVecNat x ++ unaryConst 16))).length =
      1024 * ((n + 1) * (n + (encodeVecNat x).length + 16) + 1) := by
    rw [pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  have hmap_gen : ∀ M : List (Fin n),
      ((M.map fun i => unaryConst i.val).map fstep) =
        M.map (fun i => if contractionHV_f G x i then [true] else []) := by
    intro M; induction M with
    | nil => rfl
    | cons i is ih =>
      simp only [List.map_cons, ih, hstep_eq i]
  have hmap := hmap_gen (List.finRange n)
  have hout_len : (encodeFramedList (((List.finRange n).map fun i => unaryConst i.val).map fstep)).length ≤ 10 * n := by
    rw [hmap]
    have hlen1 : ∀ b : Bool, (if b then [true] else ([] : List Bool)).length ≤ 1 := by
      intro b; cases b <;> simp
    have h1 := encodeFramedList_length_le
      (L := (List.finRange n).map fun i => if contractionHV_f G x i then [true] else []) (B := 1)
      (fun s hs => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact hlen1 _)
    simp only [List.length_map, List.length_finRange] at h1; omega
  change framedMapBits (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst n ++ encodeVecNat x ++ unaryConst 16)))
    fstep (encodeFramedList ((List.finRange n).map fun i => unaryConst i.val)) = _
  rw [framedMapBits_eq (by
    rw [hbd_len]
    have hrng' : (encodeFramedList ((List.finRange n).map fun i => unaryConst i.val)).length ≤
        n * (3 * n + 4) := by simpa [unaryRangeBits_eq] using hrng
    nlinarith)]
  rw [hmap]; rfl

theorem contractionHV_V_Bits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) (x : Fin n → ℕ)
    (hx : InGrid (2 ^ fearnleyMeshK G + 1) n x) :
    contractionHV_V_Bits (encodeIntGame G) (unaryConst n) (unaryConst (canonicalDyadicK G))
      (unaryConst (canonicalBitWidth G)) (unaryConst (fearnleyMeshK G)) (encodeVecNat x) =
      if contractionHV_V G x then [true] else [] := by
  unfold contractionHV_V_Bits
  dsimp only
  have hx1 : ∀ i, 1 ≤ x i := fun i => (hx i).1
  have hz : ∀ j, 0 ≤ gridToUnitQ (fearnleyMeshK G) x j ∧ gridToUnitQ (fearnleyMeshK G) x j ≤ 1 := by
    intro j; unfold gridToUnitQ
    have hxj := hx j
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      have : x j - 1 ≤ 2 ^ fearnleyMeshK G := by omega
      exact_mod_cast this
  let inp : OracleQueryInput :=
    { n := n, m := m, r := r, game := G,
      queryVec := gridToUnitQ (fearnleyMeshK G) x, prec := fearnleyMeshK G }
  rw [gridToQueryInputBits_eq hn hm hr G x hx1, unaryRangeBits_eq]
  have hBz : BitPolyFearnleyState.unaryToIntBits (unaryConst (canonicalBitWidth G)) =
      encZ (canonicalBitWidth G : ℤ) := by
    rw [BitPolyFearnleyState.unaryToIntBits_eq, unaryConst_length]
  have hpow : false :: twoPowBinBits (unaryConst (canonicalDyadicK G) ++ unaryConst (canonicalDyadicK G)) =
      encZ ((2 ^ (2 * canonicalDyadicK G) : ℕ) : ℤ) := by
    have hu : unaryConst (canonicalDyadicK G) ++ unaryConst (canonicalDyadicK G) =
        unaryConst (2 * canonicalDyadicK G) := by
      unfold unaryConst; rw [← List.replicate_add]; congr 1; omega
    rw [hu, twoPowBinBits_eq]; exact (encodeInt_natCast _).symm
  have hrhs : false :: twoPowBinBits (true :: unaryConst (fearnleyMeshK G)) =
      encZ ((2 ^ (fearnleyMeshK G + 1) : ℕ) : ℤ) := by
    have hu : true :: unaryConst (fearnleyMeshK G) = unaryConst (fearnleyMeshK G + 1) := by
      simp [unaryConst, List.replicate_succ]
    rw [hu, twoPowBinBits_eq]; exact (encodeInt_natCast _).symm
  rw [hBz, hpow, hrhs]
  have hBpos : 0 < canonicalBitWidth G := by unfold canonicalBitWidth; positivity
  have hok_eq : ∀ i : Fin n,
      (let yIntEnc := evalDyadicRescaledBits (encodeOracleQueryInput inp) (unaryConst i.val)
       let yInt_z := false :: decodePrefixNatVal yIntEnc
       let xi := framedNth (encodeVecNat x) (unaryConst i.val)
       let twoXm1_z := intMulBits (encZ 2) (intSubBits xi (encZ 1))
       let absDiff_z := intAbsBits (intSubBits yInt_z twoXm1_z)
       intLeBits (intMulBits absDiff_z (intMulBits (encZ 4)
           (intMulBits (encZ (canonicalBitWidth G : ℤ)) (encZ ((2 ^ (2 * canonicalDyadicK G) : ℕ) : ℤ)))))
         (encZ ((2 ^ (fearnleyMeshK G + 1) : ℕ) : ℤ))) =
      if decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2) then [true] else [] := by
    intro i
    dsimp only
    have hi : (unaryConst i.val).length < inp.n := by rw [unaryConst_length]; exact i.isLt
    rw [evalDyadicRescaledBits_eq inp hz (unaryConst i.val) hi]
    have hfin : (⟨(unaryConst i.val).length, hi⟩ : Fin n) = i := by ext; exact unaryConst_length i.val
    rw [hfin]
    have hdec : decodePrefixNatVal (EntropyGames.encodeNat (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i)) =
        natToBin (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) := by
      simpa using decodePrefixNatVal_encodeNat_append (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) []
    rw [hdec, encodeVecNat_nth]
    have hyZ : false :: natToBin (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) =
        encZ (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) :=
      (encodeInt_natCast _).symm
    rw [hyZ]
    simp only [encZ, intSubBits_eq, intMulBits_eq]
    rw [show BitPolyFearnleyPrim.encodeInt ((evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) - 2 * ((x i : ℤ) - 1)) =
        encZ ((evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) - 2 * ((x i : ℤ) - 1)) from rfl,
      intAbsBits_eq]
    simp only [encZ, intMulBits_eq, intLeBits_eq]
    have hiff := contraction_V_iff (fearnleyMeshK G) (canonicalDyadicK G) (canonicalBitWidth G) (x i)
      (evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i) (hx1 i) hBpos
    have hgoal_iff :
        |(evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) - 2 * ((x i : ℤ) - 1)| *
            (4 * ((canonicalBitWidth G : ℤ) * ((2 ^ (2 * canonicalDyadicK G) : ℕ) : ℤ))) ≤
          ((2 ^ (fearnleyMeshK G + 1) : ℕ) : ℤ) ↔
        |contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2 := hiff
    by_cases h : |(evalDiscountedFPQ G (gridToUnitQ (fearnleyMeshK G) x) (fearnleyMeshK G) i : ℤ) - 2 * ((x i : ℤ) - 1)| *
          (4 * ((canonicalBitWidth G : ℤ) * ((2 ^ (2 * canonicalDyadicK G) : ℕ) : ℤ))) ≤
        ((2 ^ (fearnleyMeshK G + 1) : ℕ) : ℤ)
    · rw [if_pos h, decide_eq_true (hgoal_iff.mp h)]; rfl
    · rw [if_neg h, decide_eq_false (fun hc => h (hgoal_iff.mpr hc))]; rfl
  let step : List Bool → List Bool → List Bool := fun acc i_u =>
    let yIntEnc := evalDyadicRescaledBits (encodeOracleQueryInput inp) i_u
    let yInt_z := false :: decodePrefixNatVal yIntEnc
    let xi := framedNth (encodeVecNat x) i_u
    let twoXm1_z := intMulBits (encZ 2) (intSubBits xi (encZ 1))
    let absDiff_z := intAbsBits (intSubBits yInt_z twoXm1_z)
    let ok := intLeBits (intMulBits absDiff_z (intMulBits (encZ 4)
        (intMulBits (encZ (canonicalBitWidth G : ℤ)) (encZ ((2 ^ (2 * canonicalDyadicK G) : ℕ) : ℤ)))))
      (encZ ((2 ^ (fearnleyMeshK G + 1) : ℕ) : ℤ))
    boolAnd acc ok
  have hfold_eq : ∀ (M : List (Fin n)) (b : Bool),
      (M.map fun i => unaryConst i.val).foldl step (if b then [true] else []) =
        if b && M.all (fun i => decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2))
        then [true] else [] := by
    intro M; induction M with
    | nil => intro b; simp
    | cons i is ih =>
      intro b
      simp only [List.map_cons, List.foldl_cons, List.all_cons]
      have hs : step (if b then [true] else []) (unaryConst i.val) =
          if (b && decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2))
          then [true] else [] := by
        dsimp only [step]; rw [hok_eq i]
        cases b <;> cases decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2) <;> rfl
      rw [hs, ih]; simp [Bool.and_assoc]
  have hrng := unaryRange_length_le n
  have hbd_len : (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst n ++ unaryConst 16))).length =
      1024 * ((n + 1) * (n + 16) + 1) := by
    rw [pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  change framedFoldBits (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst n ++ unaryConst 16)))
    step [true] (encodeFramedList ((List.finRange n).map fun i => unaryConst i.val)) = _
  rw [framedFoldBits_eq (by
    intro idx hidx
    have htk : ((List.finRange n).map fun i => unaryConst i.val).take idx =
        ((List.finRange n).take idx).map fun i => unaryConst i.val := (List.map_take ..).symm
    have hfold_true : ((List.take idx (List.finRange n)).map fun i => unaryConst i.val).foldl step [true] =
        if (true && (List.take idx (List.finRange n)).all fun i =>
            decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2))
        then [true] else [] := hfold_eq (List.take idx (List.finRange n)) true
    rw [htk, hfold_true]
    have hp := pack2_length_le
      (encodeFramedList (((List.finRange n).map fun i => unaryConst i.val).drop idx))
      (if (true && ((List.finRange n).take idx).all fun i =>
          decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2)) then [true] else [])
    have hdrop := encodeFramedList_drop_length_le ((List.finRange n).map fun i => unaryConst i.val) idx
    have hbl : (if (true && ((List.finRange n).take idx).all fun i =>
          decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2))
          then [true] else ([] : List Bool)).length ≤ 1 := by split_ifs <;> simp
    have hrng' : (encodeFramedList ((List.finRange n).map fun i => unaryConst i.val)).length ≤
        n * (3 * n + 4) := by
      simpa [unaryRangeBits_eq] using hrng
    rw [hbd_len]
    nlinarith)]
  have htrue : ([true] : List Bool) = if true then [true] else [] := rfl
  rw [htrue, hfold_eq]
  simp only [Bool.true_and, contractionHV_V]
  cases ((List.finRange n).all fun i =>
      decide (|contractionEvalQ G x i - gridToUnitQ (fearnleyMeshK G) x i| ≤ targetEpsQ G / 2)) <;> rfl

/-! ## 5. Single-Step Explicit-Call-Stack Transition (`solverStepBits`) -/

/-- Convert `encodeVecZ v` (`Fin d → ℤ`) to `encodeVecNat (fun i => (v i).toNat)` by clamping
negative coordinates to `encZ 0`. -/
def vecIntToNatBits (encV : List Bool) : List Bool :=
  framedMapBits (pad1024 encV) (fun zi => bitIf (headTrue zi) (encZ 0) zi) encV

theorem BitPoly.vecIntToNatBits {m : ℕ} {encV : (Fin m → List Bool) → List Bool} (hV : BitPoly encV) :
    BitPoly (fun v => BitPolyFearnleySolver.vecIntToNatBits (encV v)) :=
  (BitPolyFearnleyState.BitPoly.framedMapBits (BitPolyFearnleyState.BitPoly.pad1024 hV)
    (BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue (BitPoly.proj 0))
      (BitPoly.const (encZ 0)) (BitPoly.proj 0)) hV).of_eq fun _ => rfl

theorem vecIntToNatBits_eq {d : ℕ} (v : Fin d → ℤ) :
    vecIntToNatBits (encodeVecZ v) = encodeVecNat (fun i => (v i).toNat) := by
  unfold vecIntToNatBits encodeVecZ encodeVecNat
  have hstep : ∀ z : ℤ, bitIf (headTrue (encZ z)) (encZ 0) (encZ z) = encZ (z.toNat : ℤ) := by
    intro z
    by_cases hz : z < 0
    · have hh : headTrue (encZ z) = [true] := by unfold encZ BitPolyFearnleyPrim.encodeInt; simp [hz, headTrue]
      have ht : z.toNat = 0 := Int.toNat_of_nonpos (by omega)
      rw [hh, ht]; rfl
    · have hh : headTrue (encZ z) = [] := by unfold encZ BitPolyFearnleyPrim.encodeInt; simp [hz, headTrue]
      have ht : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
      rw [hh, ht]; rfl
  have hmap_len : (encodeFramedList (((List.finRange d).map fun i => encZ (v i)).map
      fun zi => bitIf (headTrue zi) (encZ 0) zi)).length ≤
      2 * (encodeFramedList ((List.finRange d).map fun i => encZ (v i))).length + 8 * d := by
    have hgen : ∀ M : List (Fin d),
        (encodeFramedList ((M.map fun i => encZ (v i)).map fun zi => bitIf (headTrue zi) (encZ 0) zi)).length ≤
        2 * (encodeFramedList (M.map fun i => encZ (v i))).length + 8 * M.length := by
      intro M; induction M with
      | nil => simp [encodeFramedList]
      | cons j js ih =>
        simp only [List.map_cons, encodeFramedList_cons, List.length_append, List.length_cons, hstep]
        by_cases hj : v j < 0
        · have ht : (v j).toNat = 0 := Int.toNat_of_nonpos (by omega)
          rw [ht, Nat.cast_zero]
          have hf0 : (frame (encZ (0 : ℤ))).length ≤ 8 := by
            have h1 := frame_length_le (encZ 0)
            have h2 : (encZ 0).length = 1 := by simp [encZ, BitPolyFearnleyPrim.encodeInt, natToBin]
            omega
          omega
        · have ht : ((v j).toNat : ℤ) = v j := Int.toNat_of_nonneg (by omega)
          rw [ht]; omega
    simpa [List.length_finRange] using hgen (List.finRange d)
  have hd_le : d ≤ (encodeFramedList ((List.finRange d).map fun i => encZ (v i))).length := by
    have h := length_le_encodeFramedList ((List.finRange d).map fun i => encZ (v i))
    simpa [List.length_map, List.length_finRange] using h
  have hbd := pad1024_length (encodeFramedList ((List.finRange d).map fun i => encZ (v i)))
  rw [framedMapBits_eq (by omega)]
  rw [List.map_map]; congr 1
  apply List.map_congr_left; intro i _; exact hstep (v i)

/-- Bit-level single transition of `solverStep (contractionHV_f G) (contractionHV_V G) W_nat Q_denom`
on `encodeSolverState st`. -/
def solverStepBits (xs d_u k0_u B_u k_u D_u outer_u encN_bin encW_bin encQ_bin st : List Bool) : List Bool :=
  let b0 := headTrue st
  let b1 := headTrue st.tail
  let payload := st.tail.tail
  -- Branch 1: `[false, false]` = `.call rem anc zst stack`
  let callHead := fstBits payload
  let callStack := sndBits payload
  let callRem := p3_1 callHead
  let callAnc := p3_2 callHead
  let callZst := p3_3 callHead
  let callBranch :=
    bitIf (headTrue callRem)
      (let rem' := callRem.tail
       let j_u := dropUnary callRem D_u
       let K_u := bitIf (headTrue j_u) innerRounds_u outer_u
       false :: true ::
         pack2 (pack3 rem' j_u K_u)
           (pack2 (pack2 callAnc callZst) (pack3 [] [] callStack)))
      (true :: false ::
         pack2 (pack3 (coordMedianBits d_u callAnc) callZst []) callStack)
  -- Branch 2: `[false, true]` = `.loop rem j k anc zstCur ysRev found stack`
  let loopA := fstBits payload
  let loopB := sndBits payload
  let loopRem := p3_1 loopA
  let loopJ := p3_2 loopA
  let loopK := p3_3 loopA
  let loopB1 := fstBits loopB
  let loopB2 := sndBits loopB
  let loopAnc := fstBits loopB1
  let loopZst := sndBits loopB1
  let loopYsRev := p3_1 loopB2
  let loopFound := p3_2 loopB2
  let loopStack := p3_3 loopB2
  let loopBranch :=
    bitIf (headTrue loopK)
      (let k' := loopK.tail
       let x := vecIntToNatBits (ellipsoidBalOracleRoundedZBits d_u encN_bin encW_bin encQ_bin loopZst)
       let zstChild := updateZThresholdsPrunedBits loopJ x (scaleZState14Bits loopZst)
       let fr := pack2 (pack3 loopRem loopJ k')
         (pack2 (pack3 loopAnc x loopZst) (pack2 loopYsRev loopFound))
       false :: false ::
         pack2 (pack3 loopRem (loopAnc ++ frame x) zstChild) (frame fr ++ loopStack))
      (true :: false ::
         pack2 (pack3 (coordMedianBits d_u (framedReverseBits loopYsRev)) loopZst loopFound) loopStack)
  -- Branch 3: `[true, false]` = `.ret y zstRet found stack`
  let retHead := fstBits payload
  let retStack := sndBits payload
  let retY := p3_1 retHead
  let retZst := p3_2 retHead
  let retFound := p3_3 retHead
  let retBranch :=
    bitIf (nonNilBits retStack)
      (let fr := unframeHead retStack
       let restStack := unframeRest retStack
       let frA := fstBits fr
       let frB := sndBits fr
       let frRem := p3_1 frA
       let frJ := p3_2 frA
       let frK := p3_3 frA
       let frB1 := fstBits frB
       let frB2 := sndBits frB
       let frAnc := p3_1 frB1
       let frX := p3_2 frB1
       let frZst := p3_3 frB1
       let frYsRev := fstBits frB2
       let frFound := sndBits frB2
       let vyOpt := bitIf (contractionHV_V_Bits xs d_u k0_u B_u k_u retY) (true :: retY) []
       let found1 := optVecOrBits frFound (optVecOrBits retFound vyOpt)
       let v' := modFeedbackBits d_u frX retY (contractionHV_f_Bits xs d_u k_u retY)
       let zstNext := roundZUpdatePrunedBits frX v' frZst retZst
       false :: true ::
         pack2 (pack3 frRem frJ frK)
           (pack2 (pack2 frAnc zstNext) (pack3 (frame retY ++ frYsRev) found1 restStack)))
      (true :: true :: pack3 retY retZst retFound)
  -- Dispatch on 2-bit tag `(b0, b1)`
  bitIf b0
    (bitIf b1 st retBranch)
    (bitIf b1 loopBranch callBranch)

theorem BitPoly.solverStepBits {m : ℕ}
    {xs d_u k0_u B_u k_u D_u outer_u encN_bin encW_bin encQ_bin st : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hd : BitPoly d_u) (hk0 : BitPoly k0_u) (hB : BitPoly B_u)
    (hk : BitPoly k_u) (hD : BitPoly D_u) (ho : BitPoly outer_u)
    (hN : BitPoly encN_bin) (hW : BitPoly encW_bin) (hQ : BitPoly encQ_bin)
    (hst : BitPoly st) :
    BitPoly (fun v => BitPolyFearnleySolver.solverStepBits
      (xs v) (d_u v) (k0_u v) (B_u v) (k_u v) (D_u v) (outer_u v)
      (encN_bin v) (encW_bin v) (encQ_bin v) (st v)) := by
  unfold BitPolyFearnleySolver.solverStepBits
  dsimp only
  have hb0 := BitPolyFearnleyPrim.BitPoly.headTrue hst
  have hb1 := BitPolyFearnleyPrim.BitPoly.headTrue (BitPoly.tail hst)
  have hpay := BitPoly.tail (BitPoly.tail hst)
  -- Branch 1: call
  have hcHead := BitPolyFearnleyPrim.BitPoly.fstBits hpay
  have hcStk := BitPolyFearnleyPrim.BitPoly.sndBits hpay
  have hcRem := BitPolyFearnleyPrim.BitPoly.p3_1 hcHead
  have hcAnc := BitPolyFearnleyPrim.BitPoly.p3_2 hcHead
  have hcZst := BitPolyFearnleyPrim.BitPoly.p3_3 hcHead
  have hj_u := BitPolyDyadicBits.dropUnary_bitPoly hcRem hD
  have hK_u := BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue hj_u)
    BitPolyFearnleySolver.BitPoly.innerRounds_u ho
  have hcallB := BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue hcRem)
    (BitPoly.cons false (BitPoly.cons true
      (BitPolyFearnleyPrim.BitPoly.pack2
        (BitPolyFearnleyPrim.BitPoly.pack3 (BitPoly.tail hcRem) hj_u hK_u)
        (BitPolyFearnleyPrim.BitPoly.pack2
          (BitPolyFearnleyPrim.BitPoly.pack2 hcAnc hcZst)
          (BitPolyFearnleyPrim.BitPoly.pack3 (BitPoly.const []) (BitPoly.const []) hcStk)))))
    (BitPoly.cons true (BitPoly.cons false
      (BitPolyFearnleyPrim.BitPoly.pack2
        (BitPolyFearnleyPrim.BitPoly.pack3
          (BitPolyFearnleySolver.BitPoly.coordMedianBits hd hcAnc) hcZst (BitPoly.const []))
        hcStk)))
  -- Branch 2: loop
  have hlA := BitPolyFearnleyPrim.BitPoly.fstBits hpay
  have hlB := BitPolyFearnleyPrim.BitPoly.sndBits hpay
  have hlRem := BitPolyFearnleyPrim.BitPoly.p3_1 hlA
  have hlJ := BitPolyFearnleyPrim.BitPoly.p3_2 hlA
  have hlK := BitPolyFearnleyPrim.BitPoly.p3_3 hlA
  have hlB1 := BitPolyFearnleyPrim.BitPoly.fstBits hlB
  have hlB2 := BitPolyFearnleyPrim.BitPoly.sndBits hlB
  have hlAnc := BitPolyFearnleyPrim.BitPoly.fstBits hlB1
  have hlZst := BitPolyFearnleyPrim.BitPoly.sndBits hlB1
  have hlYs := BitPolyFearnleyPrim.BitPoly.p3_1 hlB2
  have hlFd := BitPolyFearnleyPrim.BitPoly.p3_2 hlB2
  have hlStk := BitPolyFearnleyPrim.BitPoly.p3_3 hlB2
  have hlX := BitPolyFearnleySolver.BitPoly.vecIntToNatBits
    (BitPolyFearnleyEllipsoid.BitPoly.ellipsoidBalOracleRoundedZBits hd hN hW hQ hlZst)
  have hlZChild := BitPolyFearnleyState.BitPoly.updateZThresholdsPrunedBits hlJ hlX
    (BitPolyFearnleyState.BitPoly.scaleZState14Bits hlZst)
  have hlFr := BitPolyFearnleyPrim.BitPoly.pack2
    (BitPolyFearnleyPrim.BitPoly.pack3 hlRem hlJ (BitPoly.tail hlK))
    (BitPolyFearnleyPrim.BitPoly.pack2
      (BitPolyFearnleyPrim.BitPoly.pack3 hlAnc hlX hlZst)
      (BitPolyFearnleyPrim.BitPoly.pack2 hlYs hlFd))
  have hloopB := BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue hlK)
    (BitPoly.cons false (BitPoly.cons false
      (BitPolyFearnleyPrim.BitPoly.pack2
        (BitPolyFearnleyPrim.BitPoly.pack3 hlRem
          (BitPoly.append hlAnc (BitPolyFearnleyPrim.BitPoly.frame hlX)) hlZChild)
        (BitPoly.append (BitPolyFearnleyPrim.BitPoly.frame hlFr) hlStk))))
    (BitPoly.cons true (BitPoly.cons false
      (BitPolyFearnleyPrim.BitPoly.pack2
        (BitPolyFearnleyPrim.BitPoly.pack3
          (BitPolyFearnleySolver.BitPoly.coordMedianBits hd
            (BitPolyFearnleySolver.BitPoly.framedReverseBits hlYs))
          hlZst hlFd)
        hlStk)))
  -- Branch 3: ret
  have hrHead := BitPolyFearnleyPrim.BitPoly.fstBits hpay
  have hrStk := BitPolyFearnleyPrim.BitPoly.sndBits hpay
  have hrY := BitPolyFearnleyPrim.BitPoly.p3_1 hrHead
  have hrZst := BitPolyFearnleyPrim.BitPoly.p3_2 hrHead
  have hrFd := BitPolyFearnleyPrim.BitPoly.p3_3 hrHead
  have hfr := BitPolyFearnleyPrim.BitPoly.unframeHead hrStk
  have hrestStk := BitPolyFearnleyPrim.BitPoly.unframeRest hrStk
  have hfrA := BitPolyFearnleyPrim.BitPoly.fstBits hfr
  have hfrB := BitPolyFearnleyPrim.BitPoly.sndBits hfr
  have hfrRem := BitPolyFearnleyPrim.BitPoly.p3_1 hfrA
  have hfrJ := BitPolyFearnleyPrim.BitPoly.p3_2 hfrA
  have hfrK := BitPolyFearnleyPrim.BitPoly.p3_3 hfrA
  have hfrB1 := BitPolyFearnleyPrim.BitPoly.fstBits hfrB
  have hfrB2 := BitPolyFearnleyPrim.BitPoly.sndBits hfrB
  have hfrAnc := BitPolyFearnleyPrim.BitPoly.p3_1 hfrB1
  have hfrX := BitPolyFearnleyPrim.BitPoly.p3_2 hfrB1
  have hfrZst := BitPolyFearnleyPrim.BitPoly.p3_3 hfrB1
  have hfrYs := BitPolyFearnleyPrim.BitPoly.fstBits hfrB2
  have hfrFd := BitPolyFearnleyPrim.BitPoly.sndBits hfrB2
  have hvyOpt := BitPoly.bitIf
    (BitPolyFearnleySolver.BitPoly.contractionHV_V_Bits hxs hd hk0 hB hk hrY)
    (BitPoly.cons true hrY) (BitPoly.const [])
  have hfd1 := BitPolyFearnleySolver.BitPoly.optVecOrBits hfrFd
    (BitPolyFearnleySolver.BitPoly.optVecOrBits hrFd hvyOpt)
  have hv' := BitPolyFearnleySolver.BitPoly.modFeedbackBits hd hfrX hrY
    (BitPolyFearnleySolver.BitPoly.contractionHV_f_Bits hxs hd hk hrY)
  have hzNext := BitPolyFearnleyState.BitPoly.roundZUpdatePrunedBits hfrX hv' hfrZst hrZst
  have hretB := BitPoly.bitIf (BitPolyFearnleySolver.BitPoly.nonNilBits hrStk)
    (BitPoly.cons false (BitPoly.cons true
      (BitPolyFearnleyPrim.BitPoly.pack2
        (BitPolyFearnleyPrim.BitPoly.pack3 hfrRem hfrJ hfrK)
        (BitPolyFearnleyPrim.BitPoly.pack2
          (BitPolyFearnleyPrim.BitPoly.pack2 hfrAnc hzNext)
          (BitPolyFearnleyPrim.BitPoly.pack3
            (BitPoly.append (BitPolyFearnleyPrim.BitPoly.frame hrY) hfrYs) hfd1 hrestStk)))))
    (BitPoly.cons true (BitPoly.cons true
      (BitPolyFearnleyPrim.BitPoly.pack3 hrY hrZst hrFd)))
  exact BitPoly.bitIf hb0 (BitPoly.bitIf hb1 hst hretB) (BitPoly.bitIf hb1 hloopB hcallB)

private lemma bisect1D_inBox {N D : ℕ} (hN : 1 ≤ N) (st : CompressedState N 1 D) (steps : ℕ) :
    ∀ i : Fin 1, 1 ≤ bisect1D st steps i ∧ bisect1D st steps i ≤ (N : ℚ) := by
  have hloop : ∀ (k : ℕ) (lo hi : ℚ), 1 ≤ lo → lo ≤ hi → hi ≤ (N : ℚ) →
      1 ≤ bisect1D.loop st k lo hi ∧ bisect1D.loop st k lo hi ≤ (N : ℚ) := by
    intro k; induction k with
    | zero => intro lo hi h1 h2 h3; unfold bisect1D.loop; constructor <;> linarith
    | succ k ih =>
      intro lo hi h1 h2 h3
      unfold bisect1D.loop; dsimp only
      split_ifs
      · constructor <;> linarith
      · exact ih lo ((lo + hi) / 2) h1 (by linarith) (by linarith)
      · exact ih ((lo + hi) / 2) hi (by linarith) (by linarith) h3
  intro i
  exact hloop steps 1 (N : ℚ) (le_refl 1) (by exact_mod_cast hN) (le_refl _)

private lemma ellipsoidMinimizeRounded_inBox {N d D : ℕ} (hN : 1 ≤ N)
    (st : CompressedState N d D) (steps prec : ℕ) :
    ∀ i : Fin d, 1 ≤ ellipsoidMinimizeRounded st steps prec i ∧
      ellipsoidMinimizeRounded st steps prec i ≤ (N : ℚ) := by
  have hloop : ∀ (k : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ)
      (uBest : Fin d → ℚ) (vBest : ℚ),
      (∀ i, 1 ≤ uBest i ∧ uBest i ≤ (N : ℚ)) →
      ∀ i, 1 ≤ ellipsoidMinimizeRounded.loop st prec k c A uBest vBest i ∧
        ellipsoidMinimizeRounded.loop st prec k c A uBest vBest i ≤ (N : ℚ) := by
    intro k; induction k with
    | zero => intro c A uBest vBest hu; exact hu
    | succ k ih =>
      intro c A uBest vBest hu
      unfold ellipsoidMinimizeRounded.loop; dsimp only
      cases hsep : boxSepOracle N c with
      | some g => exact ih _ _ uBest vBest hu
      | none =>
        have hc : ∀ i, 1 ≤ c i ∧ c i ≤ (N : ℚ) := (boxSepOracle_spec N c).1 hsep
        dsimp only
        by_cases hlt : (evalPhiAndSubgrad st c).1 < vBest
        · simp only [hlt, ite_true]
          by_cases hg : (evalPhiAndSubgrad st c).2 = 0
          · simp only [hg, ite_true]; exact hc
          · simp only [hg, ite_false]; exact ih _ _ c _ hc
        · simp only [hlt, ite_false]
          by_cases hg : (evalPhiAndSubgrad st c).2 = 0
          · simp only [hg, ite_true]; exact hu
          · simp only [hg, ite_false]; exact ih _ _ uBest vBest hu
  refine hloop steps _ _ _ _ (fun _ => ?_)
  have hN' : (1 : ℚ) ≤ (N : ℚ) := by exact_mod_cast hN
  constructor <;> linarith

private lemma ellipsoidBalOracleRounded_inGrid_any {N d D : ℕ} (hN : 1 ≤ N)
    (st : CompressedState N d D) (W_nat Q_denom : ℕ) :
    InGrid N d (ellipsoidBalOracleRounded st W_nat Q_denom) := by
  unfold ellipsoidBalOracleRounded
  rcases d with _ | _ | k
  · intro i; exact i.elim0
  · exact bestRoundedGrid_inGrid hN st _ (bisect1D_inBox hN st _)
  · exact bestRoundedGrid_inGrid hN st _ (ellipsoidMinimizeRounded_inBox hN st _ _)

private lemma coordMedian_inGrid_any {N d : ℕ} (hN : 1 ≤ N) {L : List (Fin d → ℕ)}
    (hL : ∀ z ∈ L, InGrid N d z) : InGrid N d (coordMedian L) := by
  by_cases hne : L = []
  · subst hne; intro i; unfold coordMedian listMedian; simp [hN]
  · exact coordMedian_mem_inGrid hne hL

/-- Inductive grid-membership and depth-bound invariant for `SolverState`. -/
def FrameInGrid {N d D : ℕ} (fr : SolverFrame N d D) : Prop :=
  fr.rem ≤ D ∧ fr.j ≤ D ∧
  (∀ z ∈ fr.anc, InGrid N d z) ∧
  InGrid N d fr.x ∧
  (∀ z ∈ fr.ysRev, InGrid N d z) ∧
  (∀ z, fr.found = some z → InGrid N d z)

def StateInGrid {N d D : ℕ} : SolverState N d D → Prop
  | .call rem anc _ stack =>
      rem ≤ D ∧ (∀ z ∈ anc, InGrid N d z) ∧ (∀ fr ∈ stack, FrameInGrid fr)
  | .loop rem j _ anc _ ysRev found stack =>
      rem ≤ D ∧ j ≤ D ∧ (∀ z ∈ anc, InGrid N d z) ∧
      (∀ z ∈ ysRev, InGrid N d z) ∧
      (∀ z, found = some z → InGrid N d z) ∧
      (∀ fr ∈ stack, FrameInGrid fr)
  | .ret y _ found stack =>
      InGrid N d y ∧ (∀ z, found = some z → InGrid N d z) ∧
      (∀ fr ∈ stack, FrameInGrid fr)
  | .done y _ found =>
      InGrid N d y ∧ (∀ z, found = some z → InGrid N d z)

theorem solverStep_preserves_inGrid {N d : ℕ} (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) (hQ : 0 < Q_denom)
    {st : SolverState N d (recDepth d)} (h : StateInGrid st) :
    StateInGrid (solverStep f V W_nat Q_denom st) := by
  cases st with
  | call rem anc zst stack =>
    obtain ⟨hrem, hanc, hstk⟩ := h
    cases rem with
    | zero =>
      exact ⟨coordMedian_inGrid_any hN hanc, (fun _ hc => by cases hc), hstk⟩
    | succ rem =>
      exact ⟨by omega, by omega, hanc, (fun _ hc => by cases hc), (fun _ hc => by cases hc), hstk⟩
  | loop rem j k anc zstCur ysRev found stack =>
    obtain ⟨hrem, hj, hanc, hys, hfd, hstk⟩ := h
    cases k with
    | zero =>
      refine ⟨coordMedian_inGrid_any hN (fun z hz => hys z (List.mem_reverse.mp hz)), hfd, hstk⟩
    | succ k =>
      have hx : InGrid N d (fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat) := by
        have heq : (fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat) =
            ellipsoidBalOracleRounded (zstCur.toCompressedState Q_denom) W_nat Q_denom := by
          funext i; rw [← ellipsoidBalOracleRoundedZ_eq hN hQ zstCur W_nat i, Int.toNat_natCast]
        rw [heq]; exact ellipsoidBalOracleRounded_inGrid_any hN _ W_nat Q_denom
      refine ⟨hrem, ?_, ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hanc z hz
        · rw [List.mem_singleton.mp hz]; exact hx
      · intro fr hfr
        rcases List.mem_cons.mp hfr with rfl | hfr
        · exact ⟨hrem, hj, hanc, hx, hys, hfd⟩
        · exact hstk fr hfr
  | ret y zstRet found stack =>
    obtain ⟨hy, hfd, hstk⟩ := h
    cases stack with
    | nil => exact ⟨hy, hfd⟩
    | cons fr rest =>
      have hfr := hstk fr List.mem_cons_self
      have hrest : ∀ fr' ∈ rest, FrameInGrid fr' := fun fr' h' => hstk fr' (List.mem_cons_of_mem _ h')
      refine ⟨hfr.1, hfr.2.1, hfr.2.2.1, ?_, ?_, hrest⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact hfr.2.2.2.2.1 z hz
      · intro z hz
        cases hf1 : fr.found with
        | some z1 =>
          rw [hf1] at hz; simp only [Option.or, Option.some.injEq] at hz
          subst hz; exact hfr.2.2.2.2.2 z1 hf1
        | none =>
          rw [hf1] at hz; simp only [Option.or] at hz
          cases hf2 : found with
          | some z2 =>
            rw [hf2] at hz; simp only [Option.some.injEq] at hz
            subst hz; exact hfd z2 hf2
          | none =>
            rw [hf2] at hz
            split_ifs at hz
            · cases hz; exact hy
  | done y zstOut found => exact h

theorem solverStep_trajectory_inGrid {N d : ℕ} (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) (hQ : 0 < Q_denom) (t : ℕ) :
    StateInGrid ((solverStep f V W_nat Q_denom)^[t]
      (.call (recDepth d) [] (initZState N d (recDepth d) (Q_denom : ℤ)) [])) := by
  induction t with
  | zero => exact ⟨le_refl _, (fun _ hc => by cases hc), (fun _ hc => by cases hc)⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact solverStep_preserves_inGrid hN f V W_nat Q_denom hQ ih

private lemma headTrue_unaryConst (k : ℕ) :
    headTrue (unaryConst k) = if k = 0 then [] else [true] := by
  cases k with
  | zero => rfl
  | succ m => simp [unaryConst, List.replicate_succ, headTrue]

private lemma dropUnary_unaryConst (a b : ℕ) :
    dropUnary (unaryConst a) (unaryConst b) = unaryConst (b - a) := by
  unfold dropUnary
  have hgen : ∀ (k : ℕ) (l : List Bool), fixedLoop (fun _ acc => acc.tail) l (unaryConst k) = l.drop k := by
    intro k; induction k with
    | zero => intro l; rfl
    | succ k ih =>
      intro l
      change fixedLoop (fun _ acc => acc.tail) l (true :: unaryConst k) = l.drop (k + 1)
      simp only [fixedLoop]
      rw [ih]
      cases l <;> simp
  rw [hgen, unaryConst, unaryConst, List.drop_replicate]

private lemma mulUnary_all_true (a b : List Bool) (hb : ∀ x ∈ b, x = true) :
    ∀ x ∈ mulUnary a b, x = true := by
  unfold mulUnary
  have hgen : ∀ (c acc : List Bool), (∀ x ∈ acc, x = true) →
      ∀ x ∈ fixedLoop (fun _ acc => acc ++ b) acc c, x = true := by
    intro c; induction c with
    | nil => intro acc hacc; exact hacc
    | cons _ t ih =>
      intro acc hacc x hx
      simp only [fixedLoop] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact ih acc hacc x hx
      · exact hb x hx
  exact hgen a [] (fun _ h => by cases h)

private lemma innerRounds_u_eq : innerRounds_u = unaryConst innerRounds := by
  apply List.eq_replicate_iff.mpr
  refine ⟨innerRounds_u_length, ?_⟩
  unfold innerRounds_u
  dsimp only
  intro x hx
  have h8 : ∀ y ∈ unaryConst 8, y = true := fun y hy => List.eq_of_mem_replicate hy
  have h1 := mulUnary_all_true (unaryConst 16) (unaryConst 8) h8
  have h2 := mulUnary_all_true (unaryConst 16) _ h1
  have h3 := mulUnary_all_true (unaryConst 16) _ h2
  have h4 := mulUnary_all_true (unaryConst 16) _ h3
  rcases List.mem_append.mp hx with hx | hx
  · exact h4 x hx
  · exact List.mem_singleton.mp hx

private lemma bitIf_nil_eq (a b : List Bool) : bitIf [] a b = b := rfl
private lemma bitIf_true_eq (t a b : List Bool) : bitIf (true :: t) a b = a := rfl
private lemma headTrue_false_eq (t : List Bool) : headTrue (false :: t) = [] := rfl
private lemma headTrue_true_eq (t : List Bool) : headTrue (true :: t) = [true] := rfl

theorem solverStepBits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r))
    (W_nat Q_denom : ℕ) (hQ : 0 < Q_denom)
    (st : SolverState (2 ^ fearnleyMeshK G + 1) n (recDepth n))
    (hst : StateInGrid st) :
    solverStepBits (encodeIntGame G) (unaryConst n) (unaryConst (canonicalDyadicK G))
      (unaryConst (canonicalBitWidth G)) (unaryConst (fearnleyMeshK G))
      (unaryConst (recDepth n))
      (unaryConst (outerRounds (2 ^ fearnleyMeshK G + 1) n (recDepth n)))
      (natToBin (2 ^ fearnleyMeshK G + 1)) (natToBin W_nat) (natToBin Q_denom)
      (encodeSolverState st) =
    encodeSolverState (solverStep (contractionHV_f G) (contractionHV_V G) W_nat Q_denom st) := by
  have hN1 : 1 ≤ 2 ^ fearnleyMeshK G + 1 := Nat.succ_le_succ (Nat.zero_le _)
  cases st with
  | call rem anc zst stack =>
    unfold solverStepBits encodeSolverState
    simp only [headTrue_false_eq, headTrue_true_eq, List.tail_cons, bitIf_nil_eq, bitIf_true_eq,
      fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3, p3_3_pack3]
    cases rem with
    | zero =>
      rw [headTrue_unaryConst]
      simp only [ite_true, bitIf_nil_eq, solverStep, encodeSolverState, encodeOptVecNat]
      rw [coordMedianBits_eq anc]
    | succ rem =>
      rw [headTrue_unaryConst, dropUnary_unaryConst]
      have hne0 : rem + 1 ≠ 0 := Nat.succ_ne_zero rem
      have htl : (unaryConst (rem + 1)).tail = unaryConst rem := by simp [unaryConst, List.replicate_succ]
      simp only [hne0, ite_false, bitIf_true_eq, htl, solverStep, encodeSolverState, encodeOptVecNat]
      rw [headTrue_unaryConst]
      by_cases hj : recDepth n - (rem + 1) = 0
      · simp [hj, bitIf_nil_eq, encodeFramedList]
      · simp [hj, bitIf_true_eq, innerRounds_u_eq, encodeFramedList]
  | loop rem j k anc zstCur ysRev found stack =>
    unfold solverStepBits encodeSolverState
    simp only [headTrue_false_eq, headTrue_true_eq, List.tail_cons, bitIf_nil_eq, bitIf_true_eq,
      fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3, p3_3_pack3]
    cases k with
    | zero =>
      rw [headTrue_unaryConst]
      simp only [ite_true, bitIf_nil_eq, solverStep, encodeSolverState]
      rw [framedReverseBits_eq, ← List.map_reverse, coordMedianBits_eq ysRev.reverse]
    | succ k =>
      rw [headTrue_unaryConst]
      have hne0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      have htl : (unaryConst (k + 1)).tail = unaryConst k := by simp [unaryConst, List.replicate_succ]
      simp only [hne0, ite_false, bitIf_true_eq, htl, solverStep, encodeSolverState]
      rw [ellipsoidBalOracleRoundedZBits_eq hN1 zstCur W_nat hQ]
      have hvecZ : BitPolyFearnleyEval.encodeVecInt (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom) =
          encodeVecZ (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom) := rfl
      rw [hvecZ, vecIntToNatBits_eq, scaleZState14Bits_eq, updateZThresholdsPrunedBits_eq]
      simp only [List.map_append, List.map_singleton, List.map_nil, encodeFramedList_append,
        encodeFramedList_cons, encodeFramedList_nil, List.append_nil, List.map_cons]
      have hfr_eq : encodeSolverFrame
          ({ rem := rem, j := j, k := k, anc := anc,
             x := fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat,
             zstCur := zstCur, ysRev := ysRev, found := found } :
            SolverFrame (2 ^ fearnleyMeshK G + 1) n (recDepth n)) =
          pack2 (pack3 (unaryConst rem) (unaryConst j) (unaryConst k))
            (pack2
              (pack3 (encodeFramedList (anc.map encodeVecNat))
                (encodeVecNat (fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat))
                (encodeZState zstCur))
              (pack2 (encodeFramedList (ysRev.map encodeVecNat)) (encodeOptVecNat found))) := rfl
      rw [hfr_eq]
  | ret y zstRet found stack =>
    obtain ⟨hy, _, _⟩ := hst
    unfold solverStepBits encodeSolverState
    simp only [headTrue_false_eq, headTrue_true_eq, List.tail_cons, bitIf_nil_eq, bitIf_true_eq,
      fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3, p3_3_pack3]
    cases stack with
    | nil =>
      simp only [List.map_nil, encodeFramedList_nil, nonNilBits, fixedLoop, bitIf_nil_eq,
        solverStep, encodeSolverState]
    | cons fr rest =>
      simp only [List.map_cons, encodeFramedList_cons]
      have hne : nonNilBits (frame (encodeSolverFrame fr) ++ encodeFramedList (rest.map encodeSolverFrame)) = [true] := by
        have hlen : 0 < (frame (encodeSolverFrame fr) ++ encodeFramedList (rest.map encodeSolverFrame)).length := by
          rw [List.length_append, frame_eq, List.length_append]
          have : 0 < (EntropyGames.encodeNat (encodeSolverFrame fr).length).length := by
            unfold EntropyGames.encodeNat; simp
          omega
        cases hL : frame (encodeSolverFrame fr) ++ encodeFramedList (rest.map encodeSolverFrame) with
        | nil => simp [hL] at hlen
        | cons _ _ => rfl
      rw [hne]; simp only [bitIf_true_eq, unframeHead_frame_append, unframeRest_frame_append]
      have hfr_def : encodeSolverFrame fr =
          pack2 (pack3 (unaryConst fr.rem) (unaryConst fr.j) (unaryConst fr.k))
            (pack2
              (pack3 (encodeFramedList (fr.anc.map encodeVecNat)) (encodeVecNat fr.x) (encodeZState fr.zstCur))
              (pack2 (encodeFramedList (fr.ysRev.map encodeVecNat)) (encodeOptVecNat fr.found))) := rfl
      rw [hfr_def]
      simp only [fstBits_pack2, sndBits_pack2, p3_1_pack3, p3_2_pack3, p3_3_pack3,
        solverStep, encodeSolverState]
      rw [contractionHV_V_Bits_eq hn hm hr G y hy,
        contractionHV_f_Bits_eq hn hm hr G y hy,
        modFeedbackBits_eq fr.x y (contractionHV_f G y),
        roundZUpdatePrunedBits_eq]
      have hvy : bitIf (if contractionHV_V G y = true then [true] else []) (true :: encodeVecNat y) [] =
          encodeOptVecNat (if contractionHV_V G y = true then some y else none) := by
        cases contractionHV_V G y <;> rfl
      rw [hvy, optVecOrBits_eq, optVecOrBits_eq]
      simp only [List.map_cons, encodeFramedList_cons]
  | done y zstOut found =>
    unfold solverStepBits encodeSolverState
    simp only [headTrue_true_eq, List.tail_cons, bitIf_true_eq, solverStep]

/-! ## 6. Complete Zero-Oracle Fearnley Solver in `BitPoly` (`fearnleyOracleIntBits`) -/

/-- Encode `encodeList encodeRat ((List.finRange n).map (fun i => B * gridToUnitQ k xGrid i))`
from `d_u = unaryConst n`, `B_u = unaryConst B`, `k_u = unaryConst k`, and `xGrid = encodeVecNat x`. -/
def encodeFearnleyAnswerBits (d_u B_u k_u xGrid : List Bool) : List Bool :=
  let B_z := BitPolyFearnleyState.unaryToIntBits B_u
  let bd := pad1024 (mulUnary (d_u ++ [true]) (k_u ++ B_u ++ xGrid ++ unaryConst 32))
  let body := framedFoldBits bd
    (fun acc xi => acc ++ encodeDyadicRatBits (intMulBits B_z (intSubBits xi (encZ 1))).tail k_u)
    [] xGrid
  encodeNatFromBin (stripTrailingFalse (unaryToBinLoop d_u)) ++ body

theorem BitPoly.encodeFearnleyAnswerBits {m : ℕ}
    {d_u B_u k_u xGrid : (Fin m → List Bool) → List Bool}
    (hd : BitPoly d_u) (hB : BitPoly B_u) (hk : BitPoly k_u) (hx : BitPoly xGrid) :
    BitPoly (fun v => BitPolyFearnleySolver.encodeFearnleyAnswerBits (d_u v) (B_u v) (k_u v) (xGrid v)) := by
  unfold BitPolyFearnleySolver.encodeFearnleyAnswerBits; dsimp only
  have hBz := BitPolyFearnleyState.BitPoly.unaryToIntBits hB
  have hbd := BitPolyFearnleyState.BitPoly.pad1024
    (BitPolyFearnleyState.BitPoly.mulUnary (BitPoly.append hd (BitPoly.const [true]))
      (BitPoly.append (BitPoly.append (BitPoly.append hk hB) hx) (BitPoly.const (unaryConst 32))))
  have hstep : BitPoly (fun u : Fin (m + 2) → List Bool =>
      u 0 ++ BitPolyFearnleySolver.encodeDyadicRatBits
        (BitPolyFearnleyPrim.intMulBits (BitPolyFearnleyState.unaryToIntBits (B_u (fun j => u j.succ.succ)))
          (BitPolyFearnleyPrim.intSubBits (u 1) (encZ 1))).tail
        (k_u (fun j => u j.succ.succ))) := by
    have hBz' := BitPoly.comp hBz (fun j => BitPoly.proj j.succ.succ)
    have hk' := BitPoly.comp hk (fun j => BitPoly.proj j.succ.succ)
    exact BitPoly.append (BitPoly.proj 0)
      (BitPolyFearnleySolver.BitPoly.encodeDyadicRatBits
        (BitPoly.tail (BitPolyFearnleyPrim.BitPoly.intMulBits hBz'
          (BitPolyFearnleyPrim.BitPoly.intSubBits (BitPoly.proj 1) (BitPoly.const (encZ 1)))))
        hk')
  have hbody := BitPolyFearnleyState.BitPoly.framedFoldBits hbd (BitPoly.const []) hx hstep
  have hlen := BitPoly.encodeNatFromBin (BitPoly.stripTrailingFalse
    (BitPoly.comp unaryToBinLoop_bitPoly1 (fun _ => hd)))
  exact (BitPoly.append hlen hbody).of_eq fun _ => rfl

private lemma natToBin_mul_length_le (a b : ℕ) :
    (natToBin (a * b)).length ≤ (natToBin a).length + (natToBin b).length + 1 := by
  by_cases ha : a = 0
  · subst ha; simp [natToBin]
  · by_cases hb : b = 0
    · subst hb; simp [natToBin]
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      rw [natToBin_length_eq (a * b) hab, natToBin_length_eq a ha, natToBin_length_eq b hb]
      have h1 : a < 2 ^ (Nat.log2 a + 1) := by
        rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) a
      have h2 : b < 2 ^ (Nat.log2 b + 1) := by
        rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by norm_num) b
      have hmul : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        have hp : 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [← hp]; exact Nat.mul_lt_mul'' h1 h2
      have hlog : Nat.log 2 (a * b) < Nat.log2 a + Nat.log2 b + 2 :=
        (Nat.log_lt_iff_lt_pow (by norm_num) hab).mpr hmul
      rw [Nat.log2_eq_log_two]; omega

private lemma natToBin_length_le_val (a : ℕ) : (natToBin a).length ≤ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    cases a with
    | zero => simp [natToBin]
    | succ m =>
      rw [natToBin_succ, List.length_cons]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hih := ih _ hlt
      omega

theorem encodeFearnleyAnswerBits_eq {n : ℕ} (B k : ℕ) (x : Fin n → ℕ) (hx : ∀ i, 1 ≤ x i) :
    encodeFearnleyAnswerBits (unaryConst n) (unaryConst B) (unaryConst k) (encodeVecNat x) =
      EntropyGames.encodeList EntropyGames.encodeRat
        ((List.finRange n).map fun i => (B : ℚ) * gridToUnitQ k x i) := by
  unfold encodeFearnleyAnswerBits EntropyGames.encodeList
  dsimp only
  have hlen_enc : encodeNatFromBin (stripTrailingFalse (unaryToBinLoop (unaryConst n))) =
      EntropyGames.encodeNat n := by
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, unaryConst_length,
      encodeNatFromBin_eq, binVal_natToBin]
  have hBz : BitPolyFearnleyState.unaryToIntBits (unaryConst B) = encZ (B : ℤ) := by
    rw [BitPolyFearnleyState.unaryToIntBits_eq, unaryConst_length]
  rw [hlen_enc, hBz]
  have hstep_eq : ∀ i : Fin n,
      encodeDyadicRatBits (intMulBits (encZ (B : ℤ)) (intSubBits (encZ (x i : ℤ)) (encZ 1))).tail (unaryConst k) =
        EntropyGames.encodeRat ((B : ℚ) * gridToUnitQ k x i) := by
    intro i
    have hsub : intSubBits (encZ (x i : ℤ)) (encZ 1) = encZ ((x i - 1 : ℕ) : ℤ) := by
      unfold encZ; rw [intSubBits_eq]
      congr 1; have := hx i; omega
    have hmul : (intMulBits (encZ (B : ℤ)) (encZ ((x i - 1 : ℕ) : ℤ))).tail = natToBin (B * (x i - 1)) := by
      unfold encZ; rw [intMulBits_eq]
      have hc : (B : ℤ) * ((x i - 1 : ℕ) : ℤ) = ((B * (x i - 1) : ℕ) : ℤ) := by push_cast; rfl
      rw [hc, encodeInt_natCast]; rfl
    rw [hsub, hmul, encodeDyadicRatBits_eq]
    congr 1; unfold gridToUnitQ; push_cast; ring
  let step : List Bool → List Bool → List Bool := fun acc xi =>
    acc ++ encodeDyadicRatBits (intMulBits (encZ (B : ℤ)) (intSubBits xi (encZ 1))).tail (unaryConst k)
  have hfold_eq : ∀ (M : List (Fin n)) (acc : List Bool),
      (M.map fun i => encZ (x i : ℤ)).foldl step acc =
        acc ++ (M.map fun i => (B : ℚ) * gridToUnitQ k x i).flatMap EntropyGames.encodeRat := by
    intro M; induction M with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, List.flatMap_cons, step, hstep_eq i]
      rw [ih, List.append_assoc]
  have hrat_len : ∀ M : List (Fin n),
      ((M.map fun i => (B : ℚ) * gridToUnitQ k x i).flatMap EntropyGames.encodeRat).length ≤
        M.length * (3 * (B + (encodeVecNat x).length + 1 + k) + 20) := by
    intro M; induction M with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons]
      have h1 : (EntropyGames.encodeRat ((B : ℚ) * gridToUnitQ k x i)).length ≤
          3 * ((natToBin (B * (x i - 1))).length + k) + 20 := by
        rw [← hstep_eq i]
        have hsub : intSubBits (encZ (x i : ℤ)) (encZ 1) = encZ ((x i - 1 : ℕ) : ℤ) := by
          unfold encZ; rw [intSubBits_eq]; congr 1; have := hx i; omega
        have hmul : (intMulBits (encZ (B : ℤ)) (encZ ((x i - 1 : ℕ) : ℤ))).tail = natToBin (B * (x i - 1)) := by
          unfold encZ; rw [intMulBits_eq]
          have hc : (B : ℤ) * ((x i - 1 : ℕ) : ℤ) = ((B * (x i - 1) : ℕ) : ℤ) := by push_cast; rfl
          rw [hc, encodeInt_natCast]; rfl
        rw [hsub, hmul]; exact encodeDyadicRatBits_length_le (B * (x i - 1)) k
      have h2 : (natToBin (B * (x i - 1))).length ≤ B + (encodeVecNat x).length + 1 := by
        have hm := natToBin_mul_length_le B (x i - 1)
        have hBl := natToBin_length_le_val B
        have hle := natToBin_length_mono (Nat.sub_le (x i) 1)
        have hmem : encZ (x i : ℤ) ∈ (List.finRange n).map (fun j => encZ (x j : ℤ)) :=
          List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
        have hfr := frame_mem_encodeFramedList_le hmem
        have hfr2 : (encZ (x i : ℤ)).length ≤ (frame (encZ (x i : ℤ))).length := by
          rw [frame_eq, List.length_append]; omega
        have hbin : (natToBin (x i)).length ≤ (encZ (x i : ℤ)).length := by
          unfold encZ; rw [encodeInt_natCast]; simp
        unfold encodeVecNat at *; omega
      nlinarith
  have hbd_len : (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst k ++ unaryConst B ++ encodeVecNat x ++ unaryConst 32))).length =
      1024 * ((n + 1) * (k + B + (encodeVecNat x).length + 32) + 1) := by
    rw [pad1024_length, mulUnary_length]
    simp only [List.length_append, unaryConst_length, List.length_singleton]
  change EntropyGames.encodeNat n ++
    framedFoldBits (pad1024 (mulUnary (unaryConst n ++ [true]) (unaryConst k ++ unaryConst B ++ encodeVecNat x ++ unaryConst 32)))
      step [] (encodeFramedList ((List.finRange n).map fun i => encZ (x i : ℤ))) = _
  rw [framedFoldBits_eq (by
    intro idx hidx
    have htk : ((List.finRange n).map fun i => encZ (x i : ℤ)).take idx =
        ((List.finRange n).take idx).map fun i => encZ (x i : ℤ) := (List.map_take ..).symm
    rw [htk, hfold_eq, List.nil_append, hbd_len]
    have hp := pack2_length_le
      (encodeFramedList (((List.finRange n).map fun i => encZ (x i : ℤ)).drop idx))
      ((((List.finRange n).take idx).map fun i => (B : ℚ) * gridToUnitQ k x i).flatMap EntropyGames.encodeRat)
    have hdrop := encodeFramedList_drop_length_le ((List.finRange n).map fun i => encZ (x i : ℤ)) idx
    have hrl := hrat_len ((List.finRange n).take idx)
    have htkL : ((List.finRange n).take idx).length ≤ n := by simp
    have hrl' : ((((List.finRange n).take idx).map fun i => (B : ℚ) * gridToUnitQ k x i).flatMap EntropyGames.encodeRat).length ≤
        n * (3 * (B + (encodeVecNat x).length + 1 + k) + 20) :=
      le_trans hrl (Nat.mul_le_mul_right _ htkL)
    unfold encodeVecNat at hrl' ⊢
    nlinarith)]
  rw [hfold_eq, List.nil_append]
  simp only [List.length_map, List.length_finRange]

/-- **Complete Zero-Oracle Fearnley Contraction Oracle in `BitPoly`**:
given ONLY `xs = encodeIntGame G` (NO oracle vector in the input!), runs the explicit-call-stack
rounded-Ellipsoid Fearnley solver in simultaneous polynomial bit-time and peak stack space, and
outputs `encodeList encodeRat ((List.finRange n).map (fearnleyContractionAnswerPoly G))`. -/
def fearnleyLoopFinalBits (xs d_u k0_u B_u k_u : List Bool) : List Bool :=
  let D_u := toUnaryBits (recDepth_u d_u)
  let encN_bin := fearnleyN_bin k_u
  let outer_u := toUnaryBits (outerRounds_u d_u D_u encN_bin)
  let Q_exp_u := toUnaryBits (qExpBound_u d_u D_u outer_u)
  let encW_bin := bettorCardBinBits d_u D_u encN_bin
  let encQ_bin := twoPowBinBits Q_exp_u
  let steps_u := totalStepsBound_u d_u outer_u
  let space_u := solverSpaceBound_u d_u D_u k_u outer_u
  let initSt := false :: false ::
    pack2 (pack3 D_u [] (initZStateBits d_u D_u (false :: encN_bin) (false :: encQ_bin))) []
  clampedLoop space_u
    (fun _ st => solverStepBits xs d_u k0_u B_u k_u D_u outer_u encN_bin encW_bin encQ_bin st)
    initSt steps_u

set_option maxRecDepth 2000 in
theorem BitPoly.fearnleyLoopFinalBits_5 :
    BitPoly (fun v : Fin 5 → List Bool =>
      BitPolyFearnleySolver.fearnleyLoopFinalBits (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold BitPolyFearnleySolver.fearnleyLoopFinalBits; dsimp only
  have hxs : BitPoly (fun v : Fin 5 → List Bool => v 0) := BitPoly.proj 0
  have hd : BitPoly (fun v : Fin 5 → List Bool => v 1) := BitPoly.proj 1
  have hk0 : BitPoly (fun v : Fin 5 → List Bool => v 2) := BitPoly.proj 2
  have hB : BitPoly (fun v : Fin 5 → List Bool => v 3) := BitPoly.proj 3
  have hk : BitPoly (fun v : Fin 5 → List Bool => v 4) := BitPoly.proj 4
  have hD := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.recDepth_u hd)
  have hN := BitPolyFearnleySolver.BitPoly.fearnleyN_bin hk
  have ho := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.outerRounds_u hd hD hN)
  have hQe := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.qExpBound_u hd hD ho)
  have hW := BitPolyFearnleySolver.BitPoly.bettorCardBinBits hd hD hN
  have hQ := BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits hQe
  have hsteps := BitPolyFearnleySolver.BitPoly.totalStepsBound_u hd ho
  have hspace := BitPolyFearnleySolver.BitPoly.solverSpaceBound_u hd hD hk ho
  have hinit := BitPoly.cons false (BitPoly.cons false
    (BitPolyFearnleyPrim.BitPoly.pack2
      (BitPolyFearnleyPrim.BitPoly.pack3 hD (BitPoly.const [])
        (BitPolyFearnleyState.BitPoly.initZStateBits hd hD (BitPoly.cons false hN) (BitPoly.cons false hQ)))
      (BitPoly.const [])))
  have hstep : BitPoly (fun u : Fin 7 → List Bool =>
      BitPolyFearnleySolver.solverStepBits
        (u 2) (u 3) (u 4) (u 5) (u 6)
        (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.recDepth_u (u 3)))
        (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.outerRounds_u (u 3)
          (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.recDepth_u (u 3)))
          (BitPolyFearnleySolver.fearnleyN_bin (u 6))))
        (BitPolyFearnleySolver.fearnleyN_bin (u 6))
        (BitPolyFearnleySolver.bettorCardBinBits (u 3)
          (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.recDepth_u (u 3)))
          (BitPolyFearnleySolver.fearnleyN_bin (u 6)))
        (twoPowBinBits (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.qExpBound_u (u 3)
          (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.recDepth_u (u 3)))
          (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.outerRounds_u (u 3)
            (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.recDepth_u (u 3)))
            (BitPolyFearnleySolver.fearnleyN_bin (u 6)))))))
        (u 1)) := by
    have hD' := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.recDepth_u (BitPoly.proj (m := 7) 3))
    have hN' := BitPolyFearnleySolver.BitPoly.fearnleyN_bin (BitPoly.proj (m := 7) 6)
    have ho' := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.outerRounds_u (BitPoly.proj 3) hD' hN')
    have hQe' := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.qExpBound_u (BitPoly.proj 3) hD' ho')
    have hW' := BitPolyFearnleySolver.BitPoly.bettorCardBinBits (BitPoly.proj 3) hD' hN'
    have hQ' := BitPolyFearnleyEllipsoid.BitPoly.twoPowBinBits hQe'
    exact BitPolyFearnleySolver.BitPoly.solverStepBits
      (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4) (BitPoly.proj 5) (BitPoly.proj 6)
      hD' ho' hN' hW' hQ' (BitPoly.proj 1)
  exact (BitPolyFearnleyPrim.BitPoly.clampedLoop hspace hsteps hinit hstep).of_eq fun _ => rfl

def fearnleyOracleIntBits (xs : List Bool) : List Bool :=
  let d_u := toUnaryBits (parseN_u xs)
  let k0_u := toUnaryBits (parseK_u xs)
  let B_u := toUnaryBits (parseB_u xs)
  let k_u := toUnaryBits (fearnleyMeshK_u xs)
  let finalSt := fearnleyLoopFinalBits xs d_u k0_u B_u k_u
  let payload := finalSt.tail.tail
  let y := p3_1 payload
  let found := p3_3 payload
  let xGrid := bitIf (headTrue found) found.tail
    (bitIf (contractionHV_V_Bits xs d_u k0_u B_u k_u y) y
      (recoverEvenBits d_u y (contractionHV_f_Bits xs d_u k_u y)))
  encodeFearnleyAnswerBits d_u B_u k_u xGrid

theorem BitPoly.fearnleyOracleIntBits {m : ℕ}
    {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => BitPolyFearnleySolver.fearnleyOracleIntBits (xs v)) := by
  unfold BitPolyFearnleySolver.fearnleyOracleIntBits; dsimp only
  have hd := BitPolyFearnleySolver.BitPoly.toUnaryBits (parseN_u_bitPoly hxs)
  have hk0 := BitPolyFearnleySolver.BitPoly.toUnaryBits (parseK_u_bitPoly hxs)
  have hB := BitPolyFearnleySolver.BitPoly.toUnaryBits (parseB_u_bitPoly hxs)
  have hk := BitPolyFearnleySolver.BitPoly.toUnaryBits (BitPolyFearnleySolver.BitPoly.fearnleyMeshK_u hxs)
  let hs5 : Fin 5 → (Fin m → List Bool) → List Bool := fun j =>
    match j.val with
    | 0 => xs
    | 1 => fun v => BitPolyFearnleySolver.toUnaryBits (parseN_u (xs v))
    | 2 => fun v => BitPolyFearnleySolver.toUnaryBits (parseK_u (xs v))
    | 3 => fun v => BitPolyFearnleySolver.toUnaryBits (parseB_u (xs v))
    | _ => fun v => BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.fearnleyMeshK_u (xs v))
  have hhs5 : ∀ j : Fin 5, BitPoly (hs5 j) := by
    intro j
    rcases j with ⟨j, hj⟩
    match j with
    | 0 => exact hxs
    | 1 => exact hd
    | 2 => exact hk0
    | 3 => exact hB
    | 4 => exact hk
    | _ + 5 => omega
  have hfinal : BitPoly (fun v => BitPolyFearnleySolver.fearnleyLoopFinalBits
      (xs v) (BitPolyFearnleySolver.toUnaryBits (parseN_u (xs v)))
      (BitPolyFearnleySolver.toUnaryBits (parseK_u (xs v)))
      (BitPolyFearnleySolver.toUnaryBits (parseB_u (xs v)))
      (BitPolyFearnleySolver.toUnaryBits (BitPolyFearnleySolver.fearnleyMeshK_u (xs v)))) :=
    (BitPoly.comp (hs := hs5) BitPolyFearnleySolver.BitPoly.fearnleyLoopFinalBits_5 hhs5).of_eq fun _ => rfl
  have hpay := BitPoly.tail (BitPoly.tail hfinal)
  have hy := BitPolyFearnleyPrim.BitPoly.p3_1 hpay
  have hfd := BitPolyFearnleyPrim.BitPoly.p3_3 hpay
  have hxGrid := BitPoly.bitIf (BitPolyFearnleyPrim.BitPoly.headTrue hfd) (BitPoly.tail hfd)
    (BitPoly.bitIf (BitPolyFearnleySolver.BitPoly.contractionHV_V_Bits hxs hd hk0 hB hk hy) hy
      (BitPolyFearnleySolver.BitPoly.recoverEvenBits hd hy
        (BitPolyFearnleySolver.BitPoly.contractionHV_f_Bits hxs hd hk hy)))
  exact BitPolyFearnleySolver.BitPoly.encodeFearnleyAnswerBits hd hB hk hxGrid

private lemma encodeList_length_ge_len {α : Type} (enc : α → List Bool)
    (hge : ∀ a, 1 ≤ (enc a).length) (L : List α) :
    L.length ≤ (EntropyGames.encodeList enc L).length := by
  unfold EntropyGames.encodeList
  rw [List.length_append]
  have hfm : L.length ≤ (L.flatMap enc).length := by
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := hge a; omega
  omega

private lemma parseIntGame_params {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    let xs := encodeIntGame G
    (parseN_u xs).length = n ∧
    (parseL_u xs).length = explicitIntGameSize G ∧
    (parseB_u xs).length = canonicalBitWidth G ∧
    (parseK_u xs).length = canonicalDyadicK G ∧
    (fearnleyMeshK_u xs).length = fearnleyMeshK G := by
  dsimp only
  set xs := encodeIntGame G
  have hxs_eq : xs = EntropyGames.encodeNat n ++
      (EntropyGames.encodeNat m ++
      (EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val) ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j))))) := by
    simp only [xs, encodeIntGame, List.append_assoc]
  have hn_le : n ≤ xs.length := by
    rw [hxs_eq]
    have h1 := encodeList_length_ge_len (EntropyGames.encodeList EntropyGames.encodeNat)
      (fun l => by unfold EntropyGames.encodeList EntropyGames.encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val)
    simp only [List.length_map, List.length_finRange] at h1
    simp only [List.length_append]; omega
  have hr1 : parseR1 xs = EntropyGames.encodeNat m ++
      (EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val) ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j)))) := by
    unfold parseR1; rw [hxs_eq, decodePrefixNatRest_encodeNat_append]
  have hr2 : parseR2 xs = EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val) ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j))) := by
    unfold parseR2; rw [hr1, decodePrefixNatRest_encodeNat_append]
  have hT : parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val) ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j)) := by
    unfold parseNextTStream; rw [hr2, decodePrefixNatRest_encodeNat_append]
  have hP : parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val) ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j) := by
    unfold parseNextPStream; rw [hT, skipNatListList_encodeList]
  have hW : parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j) := by
    unfold parseWeightStream; rw [hP, skipNatListList_encodeList]
  have hO : parseOracleStream xs = [] := by
    unfold parseOracleStream; rw [hW]
    simpa only [List.append_nil] using skipNatListList_encodeList
      ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j) []
  have hn : (parseN_u xs).length = n := by
    unfold parseN_u
    rw [hxs_eq, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin, ← hxs_eq]; exact hn_le), binVal_natToBin]
  have hL : (parseL_u xs).length = explicitIntGameSize G := by
    unfold parseL_u explicitIntGameSize
    rw [hO]; rfl
  have hB : (parseB_u xs).length = canonicalBitWidth G := by
    unfold parseB_u canonicalBitWidth
    simp only [List.length_append, List.length_singleton, hL]; omega
  have hK : (parseK_u xs).length = canonicalDyadicK G := by
    unfold parseK_u canonicalDyadicK polyDyadicK
    simp only [List.length_append, List.length_replicate, List.length_cons,
      unaryMul_length, hn, hB]; ring
  have hMK : (fearnleyMeshK_u xs).length = fearnleyMeshK G := by
    unfold fearnleyMeshK_u fearnleyMeshK
    simp only [List.length_append, unaryConst_length, hK, hB]; omega
  exact ⟨hn, hL, hB, hK, hMK⟩

theorem solverSpaceBound_u_ge (k d : ℕ) (hd : 0 < d) :
    let N := 2 ^ k + 1
    let D := recDepth d
    let K_max := outerRounds N d D
    let Q_exp := qExpBound N d D D
    let T_rec := totalRecSteps N d D D
    let C_max := 2 + 7 * T_rec
    let bN := k + 4
    let bW := Q_exp + 2 * T_rec + 1
    let Z_max := 4000000 * (D + 1) * (2 * d + 1) ^ 5 * (C_max + 1) ^ 30 * (d + D + bN + bW + 20)
    let V_max := d * (3 * (bN + 2) + 4)
    400 * (D + 2) * (D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 100) ≤
      (solverSpaceBound_u (unaryConst d) (unaryConst D) (unaryConst k) (unaryConst K_max)).length := by
  intro N D K_max Q_exp T_rec C_max bN bW Z_max V_max
  unfold solverSpaceBound_u
  dsimp only
  simp only [mulUnary_length, List.length_append, unaryConst_length,
    pow5Unary_length, pow30Unary_length]
  have ht_len : (totalStepsBound_u (unaryConst d) (unaryConst K_max)).length =
      16 * (K_max * (4 * d) ^ 80) + 16 := by
    unfold totalStepsBound_u
    simp only [mulUnary_length, List.length_append, unaryConst_length, pow80Unary_length]
  have hT_le : T_rec ≤ 2 * (K_max * (4 * d) ^ 80) := by
    simpa [Nat.mul_assoc] using totalRecSteps_poly_bound N d hd
  have hQ_le : Q_exp ≤ 64 * (K_max * (4 * d) ^ 80) := by
    simpa [Nat.mul_assoc] using qExpBound_poly_bound N d hd
  set tB := (totalStepsBound_u (unaryConst d) (unaryConst K_max)).length
  have hc_le : C_max + 1 ≤ 8 * tB + 4 + 1 := by
    dsimp only [C_max]; omega
  have hbW_le : bW ≤ 66 * tB + 2 := by
    dsimp only [bW]; omega
  have hpow30 : (C_max + 1) ^ 30 ≤ (8 * tB + 4 + 1) ^ 30 :=
    Nat.pow_le_pow_left hc_le 30
  have h4M : 100 * (200 * 200) = 4000000 := by norm_num
  have hd2 : d + d + 1 = 2 * d + 1 := by omega
  rw [h4M, hd2]
  have hz_le : Z_max ≤
      4000000 * ((D + 1) * ((2 * d + 1) ^ 5 *
        ((8 * tB + 4 + 1) ^ 30 * (d + D + (k + 4) + (66 * tB + 2) + 20)))) := by
    dsimp only [Z_max, bN]
    have hlin : d + D + (k + 4) + bW + 20 ≤
        d + D + (k + 4) + (66 * tB + 2) + 20 := by omega
    have h1 := Nat.mul_le_mul hpow30 hlin
    have h2 := Nat.mul_le_mul_left ((2 * d + 1) ^ 5) h1
    have h3 := Nat.mul_le_mul_left (D + 1) h2
    have h4 := Nat.mul_le_mul_left 4000000 h3
    simpa [Nat.mul_assoc] using h4
  have hV_eq : V_max = d * (3 * (k + 4 + 2) + 4) := rfl
  rw [← hV_eq]
  have hinner : D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 100 ≤
      D + K_max +
        4000000 * ((D + 1) * ((2 * d + 1) ^ 5 *
          ((8 * tB + 4 + 1) ^ 30 * (d + D + (k + 4) + (66 * tB + 2) + 20)))) +
        (D + K_max + 2) * (3 * V_max + 4) + 100 := by omega
  have hmul1 := Nat.mul_le_mul_left (D + 2) hinner
  have hmul2 := Nat.mul_le_mul_left 400 hmul1
  simpa [Nat.mul_assoc] using hmul2

theorem fearnleyLoopFinalBits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    let k := fearnleyMeshK G
    let N := 2 ^ k + 1
    let D := recDepth n
    let W_nat := bettorCardExact N n D
    let Q_denom := 2 ^ qExpBound N n D D
    let rZ := recSolveCompressedPolyZ (contractionHV_f G) (contractionHV_V G) W_nat Q_denom D []
      (initZState N n D (Q_denom : ℤ))
    fearnleyLoopFinalBits (encodeIntGame G) (unaryConst n) (unaryConst (canonicalDyadicK G))
      (unaryConst (canonicalBitWidth G)) (unaryConst k) =
    encodeSolverState (.done rZ.1 rZ.2.1 rZ.2.2) := by
  dsimp only
  unfold fearnleyLoopFinalBits
  dsimp only
  set k := fearnleyMeshK G
  set k0 := canonicalDyadicK G
  set B := canonicalBitWidth G
  set N := 2 ^ k + 1
  set D := recDepth n
  set K_max := outerRounds N n D
  set W_nat := bettorCardExact N n D
  set Q_exp := qExpBound N n D D
  set Q_denom := 2 ^ Q_exp
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN2 : 2 ≤ N := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega
  have hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
  have hD_eq : toUnaryBits (recDepth_u (unaryConst n)) = unaryConst D := by
    rw [toUnaryBits_eq, recDepth_u_length hn]
  have hN_eq : fearnleyN_bin (unaryConst k) = natToBin N := fearnleyN_bin_eq k
  rw [hD_eq, hN_eq]
  have ho_eq : toUnaryBits (outerRounds_u (unaryConst n) (unaryConst D) (natToBin N)) =
      unaryConst K_max := by
    rw [toUnaryBits_eq, outerRounds_u_length N n D]
  rw [ho_eq]
  have hQe_eq : toUnaryBits (qExpBound_u (unaryConst n) (unaryConst D) (unaryConst K_max)) =
      unaryConst Q_exp := by
    rw [toUnaryBits_eq, qExpBound_u_length (N := N) hn (unaryConst_length D) (unaryConst_length K_max)]
  have hW_eq : bettorCardBinBits (unaryConst n) (unaryConst D) (natToBin N) = natToBin W_nat :=
    bettorCardBinBits_eq N n D
  rw [hQe_eq, hW_eq, twoPowBinBits_eq]
  have hN_z : false :: natToBin N = encZ (N : ℤ) := (encodeInt_natCast N).symm
  have hQ_z : false :: natToBin Q_denom = encZ (Q_denom : ℤ) := (encodeInt_natCast Q_denom).symm
  rw [hN_z, hQ_z, initZStateBits_eq]
  set initSt : SolverState N n D := .call D [] (initZState N n D (Q_denom : ℤ)) []
  have hinit_enc :
      false :: false :: pack2 (pack3 (unaryConst D) [] (encodeZState (initZState N n D (Q_denom : ℤ)))) [] =
        encodeSolverState initSt := rfl
  rw [hinit_enc]
  let fstep := solverStep (N := N) (contractionHV_f G) (contractionHV_V G) W_nat Q_denom
  let bstep := solverStepBits (encodeIntGame G) (unaryConst n) (unaryConst k0) (unaryConst B)
    (unaryConst k) (unaryConst D) (unaryConst K_max) (natToBin N) (natToBin W_nat) (natToBin Q_denom)
  have hfix : ∀ c : List Bool,
      fixedLoop (fun _ st => bstep st) (encodeSolverState initSt) c =
        encodeSolverState (fstep^[c.length] initSt) := by
    intro c; induction c with
    | nil => rfl
    | cons _ cs ih =>
      simp only [fixedLoop, List.length_cons, ih, Function.iterate_succ_apply']
      exact solverStepBits_eq hn hm hr G W_nat Q_denom hQpos _
        (solverStep_trajectory_inGrid hN1 (contractionHV_f G) (contractionHV_V G) W_nat Q_denom hQpos cs.length)
  have hbN : 2 * N + 2 < 2 ^ (k + 4) := by
    have h1 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; norm_num; ring
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    dsimp only [N]; omega
  have htraj := solverStep_trajectory_bounded hn hN2 (contractionHV_f G) (contractionHV_V G) (k + 4) hbN
  have hsp := solverSpaceBound_u_ge k n hn
  have hclamp : clampedLoop (solverSpaceBound_u (unaryConst n) (unaryConst D) (unaryConst k) (unaryConst K_max))
      (fun _ st => bstep st) (encodeSolverState initSt) (totalStepsBound_u (unaryConst n) (unaryConst K_max)) =
      encodeSolverState (fstep^[(totalStepsBound_u (unaryConst n) (unaryConst K_max)).length] initSt) := by
    rw [clampedLoop_eq_fixedLoop_of_drop (by
      intro idx _
      rw [hfix]
      exact le_trans (encodeSolverState_length_le (htraj _)) hsp)]
    exact hfix _
  refine hclamp.trans ?_
  have hsteps_ge : stackSteps N n D D + 1 ≤ (totalStepsBound_u (unaryConst n) (unaryConst K_max)).length := by
    have h1 := stackSteps_le_totalRecSteps N n D D
    have h2 : totalRecSteps N n D D ≤ 2 * (K_max * (4 * n) ^ 80) := by
      simpa [Nat.mul_assoc] using totalRecSteps_poly_bound N n hn
    unfold totalStepsBound_u
    simp only [mulUnary_length, List.length_append, unaryConst_length, pow80Unary_length]
    omega
  set rZ := recSolveCompressedPolyZ (contractionHV_f G) (contractionHV_V G) W_nat Q_denom D []
    (initZState N n D (Q_denom : ℤ))
  have hdone : fstep^[(totalStepsBound_u (unaryConst n) (unaryConst K_max)).length] initSt =
      .done rZ.1 rZ.2.1 rZ.2.2 := by
    have hsplit : (totalStepsBound_u (unaryConst n) (unaryConst K_max)).length =
        ((totalStepsBound_u (unaryConst n) (unaryConst K_max)).length - (stackSteps N n D D + 1)) +
        (1 + stackSteps N n D D) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply]
    have hsim : fstep^[stackSteps N n D D] initSt = .ret rZ.1 rZ.2.1 rZ.2.2 [] :=
      solverStep_simulates (contractionHV_f G) (contractionHV_V G) W_nat Q_denom
        D [] (initZState N n D (Q_denom : ℤ)) []
    have hret : fstep^[1] (.ret rZ.1 rZ.2.1 rZ.2.2 []) = .done rZ.1 rZ.2.1 rZ.2.2 := rfl
    rw [hsim, hret]
    exact solverStep_done_fixed ..
  exact congrArg encodeSolverState hdone

/-- **Bit-for-Bit Soundness of `fearnleyOracleIntBits`**:
for every integer entropy game `G` with `0 < n, m, r`, `fearnleyOracleIntBits (encodeIntGame G)`
outputs the exact prefix-free binary encoding of `fearnleyContractionAnswerPoly G`! -/
theorem fearnleyOracleIntBits_eq {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    fearnleyOracleIntBits (encodeIntGame G) =
      EntropyGames.encodeList EntropyGames.encodeRat
        ((List.finRange n).map (fearnleyContractionAnswerPoly G)) := by
  unfold fearnleyOracleIntBits
  dsimp only
  obtain ⟨hn_len, _, hB_len, hk0_len, hk_len⟩ := parseIntGame_params G
  set k := fearnleyMeshK G
  set k0 := canonicalDyadicK G
  set B := canonicalBitWidth G
  set N := 2 ^ k + 1
  set D := recDepth n
  set W_nat := bettorCardExact N n D
  set Q_exp := qExpBound N n D D
  set Q_denom := 2 ^ Q_exp
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
  have hd_eq : toUnaryBits (parseN_u (encodeIntGame G)) = unaryConst n := by
    rw [toUnaryBits_eq, hn_len]
  have hk0_eq : toUnaryBits (parseK_u (encodeIntGame G)) = unaryConst k0 := by
    rw [toUnaryBits_eq, hk0_len]
  have hB_eq : toUnaryBits (parseB_u (encodeIntGame G)) = unaryConst B := by
    rw [toUnaryBits_eq, hB_len]
  have hk_eq : toUnaryBits (fearnleyMeshK_u (encodeIntGame G)) = unaryConst k := by
    rw [toUnaryBits_eq, hk_len]
  rw [hd_eq, hk0_eq, hB_eq, hk_eq, fearnleyLoopFinalBits_eq hn hm hr G]
  set rZ := recSolveCompressedPolyZ (contractionHV_f G) (contractionHV_V G) W_nat Q_denom D []
    (initZState N n D (Q_denom : ℤ))
  have hr1_grid : InGrid N n rZ.1 := by
    have hsim := solverStep_simulates (contractionHV_f G) (contractionHV_V G) W_nat Q_denom
      D [] (initZState N n D (Q_denom : ℤ)) []
    have hig := solverStep_trajectory_inGrid hN1 (contractionHV_f G) (contractionHV_V G)
      W_nat Q_denom hQpos (stackSteps N n D D)
    rw [hsim] at hig
    exact hig.1
  unfold encodeSolverState
  simp only [List.tail_cons, p3_1_pack3, p3_3_pack3]
  have hdiv_init : (initZState N n D (Q_denom : ℤ)).DivisibleByPow2 Q_exp := by
    refine ⟨fun _ c hc => ?_, fun _ _ _ c hc => ?_⟩
    · simp only [initZState, List.mem_singleton] at hc; subst hc
      dsimp only [Q_denom]; push_cast; exact dvd_refl _
    · simp only [initZState, List.mem_singleton] at hc; subst hc
      dsimp only [Q_denom]; push_cast; exact dvd_refl _
  have hsimZ := recSolveCompressedPolyZ_simulates hN1 (contractionHV_f G) (contractionHV_V G)
    W_nat Q_denom hQpos D [] (initZState N n D (Q_denom : ℤ)) Q_exp hdiv_init (le_refl Q_exp)
  rw [toCompressedState_initZState hQpos] at hsimZ
  set rP := recSolveCompressedPoly (contractionHV_f G) (contractionHV_V G) W_nat Q_denom D []
    (initCompressedState N n D)
  have hr1_eq : rZ.1 = rP.1 := hsimZ.1
  have hrfd_eq : rZ.2.2 = rP.2.2 := hsimZ.2.1
  set xGrid := fearnleySolveMultiSolHV_poly (N := N) (d := n) (contractionHV_f G) (contractionHV_V G)
  have hxGrid_eq :
      bitIf (headTrue (encodeOptVecNat rZ.2.2)) (encodeOptVecNat rZ.2.2).tail
        (bitIf (contractionHV_V_Bits (encodeIntGame G) (unaryConst n) (unaryConst k0)
            (unaryConst B) (unaryConst k) (encodeVecNat rZ.1))
          (encodeVecNat rZ.1)
          (recoverEvenBits (unaryConst n) (encodeVecNat rZ.1)
            (contractionHV_f_Bits (encodeIntGame G) (unaryConst n) (unaryConst k) (encodeVecNat rZ.1)))) =
      encodeVecNat xGrid := by
    unfold xGrid fearnleySolveMultiSolHV_poly; dsimp only
    rw [← hr1_eq, ← hrfd_eq]
    cases hfd : rZ.2.2 with
    | some q =>
      simp only [encodeOptVecNat, headTrue_true_eq, bitIf_true_eq, List.tail_cons]
    | none =>
      simp only [encodeOptVecNat, headTrue, bitIf_nil_eq]
      rw [contractionHV_V_Bits_eq hn hm hr G rZ.1 hr1_grid,
        contractionHV_f_Bits_eq hn hm hr G rZ.1 hr1_grid,
        recoverEvenBits_eq rZ.1 (contractionHV_f G rZ.1) (fun i => (hr1_grid i).1)]
      cases contractionHV_V G rZ.1 <;> rfl
  have hxGrid_in : ∀ i, 1 ≤ xGrid i := by
    have ⟨⟨h, hhGrid, hheven, hVh, horacle⟩, _⟩ := entropyGame_to_multiSolHV G
    have ⟨hxg, _⟩ := fearnleySolveMultiSolHV_poly_valid (N := N) hn hN1
      (contractionHV_f G) (contractionHV_V G) h hhGrid hheven hVh horacle
    exact fun i => (hxg i).1
  rw [hxGrid_eq, encodeFearnleyAnswerBits_eq B k xGrid hxGrid_in]
  rfl

/-! ## 7. Monolithic Zero-Oracle `Turing.FinTM2` Solvers & Strict MMN-Parity Theorems -/

/-- **Monolithic Zero-Oracle Integer-Weight Entropy-Game Solver (`BitPoly`)**:
takes ONLY `encodeIntGame G` (ZERO oracle vector in the input!) and outputs the exact
binary encoding of `(despotPolicy, tribunePolicy, stateCharPolys)`. -/
def monolithicIntSolverBits (xs : List Bool) : List Bool :=
  BitPolySolver.entropyGameSolverBits (xs ++ fearnleyOracleIntBits xs)

theorem monolithicIntSolverBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => monolithicIntSolverBits (v 0)) :=
  (BitPoly.comp BitPolySolver.entropyGameSolverBits_bitPoly
    (fun _ => BitPoly.append (BitPoly.proj 0)
      (BitPolyFearnleySolver.BitPoly.fearnleyOracleIntBits (BitPoly.proj 0)))).of_eq fun _ => rfl

theorem monolithicIntSolverBits_correct {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    monolithicIntSolverBits (encodeIntGame G) =
      encodeExactSolution (solveIntGameFast G (fearnleyContractionAnswerPoly G)) := by
  unfold monolithicIntSolverBits
  rw [fearnleyOracleIntBits_eq hn hm hr G]
  let inp : BundledOracleInput :=
    { n := n, m := m, r := r, game := G, oracleVec := fearnleyContractionAnswerPoly G }
  exact BitPolySolver.entropyGameSolverBits_correct inp (fearnleyContractionAnswerPoly_valid hn G)

/-- **Monolithic Zero-Oracle Rational-Weight Entropy-Game Solver (`BitPoly`)**:
takes ONLY `encodeRatGame R ++ encodeRat q` (ZERO oracle vector in the input!) and outputs:
- optimal positional strategies `(s*, t*)` against all history-dependent opponents,
- exact monic integer characteristic polynomials `P_i(X)` for every state `i`,
- exact statewise threshold decisions `v_i ⋚ q` for every state `i`, and
- exact free-initial-state threshold decision `max_i v_i ⋚ q`. -/
def monolithicRatSolverBits (xs : List Bool) : List Bool :=
  let encQ := parseRatOracleStream xs
  let encR := xs.take (dropUnary encQ xs).length
  let n_u := parseN_u xs
  let dummyOracle := encodeNatFromBin (stripTrailingFalse (unaryToBinLoop n_u)) ++
    mulUnary n_u (EntropyGames.encodeRat 0)
  let scaledDummy := scaleRatToIntBundledBits (encR ++ dummyOracle ++ encQ)
  let encIntG := scaledDummy.take (dropUnary (parseOracleStream scaledDummy) scaledDummy).length
  let oracleBits := fearnleyOracleIntBits encIntG
  ratEntropyGameFullWithFreeBits (encR ++ oracleBits ++ encQ)

theorem monolithicRatSolverBits_bitPoly :
    BitPoly (fun v : Fin 1 → List Bool => monolithicRatSolverBits (v 0)) := by
  unfold monolithicRatSolverBits; dsimp only
  have hxs := BitPoly.proj (m := 1) 0
  have hencQ := parseRatOracleStream_bitPoly hxs
  have hencR := BitPoly.take (BitPolyDyadicBits.dropUnary_bitPoly hencQ hxs) hxs
  have hn_u := parseN_u_bitPoly hxs
  have hdummy := BitPoly.append
    (BitPoly.encodeNatFromBin (BitPoly.stripTrailingFalse
      (BitPoly.comp unaryToBinLoop_bitPoly1 (fun _ => hn_u))))
    (BitPolyFearnleyState.BitPoly.mulUnary hn_u (BitPoly.const (EntropyGames.encodeRat 0)))
  have hscaled := scaleRatToIntBundledBits_bitPoly
    (BitPoly.append (BitPoly.append hencR hdummy) hencQ)
  have hencIntG := BitPoly.take
    (BitPolyDyadicBits.dropUnary_bitPoly (parseOracleStream_bitPoly hscaled) hscaled) hscaled
  have horacle := BitPolyFearnleySolver.BitPoly.fearnleyOracleIntBits hencIntG
  exact (BitPoly.comp ratEntropyGameFullWithFreeBits_bitPoly
    (fun _ => BitPoly.append (BitPoly.append hencR horacle) hencQ)).of_eq fun _ => rfl

private lemma mulUnary_eq_flatMap_const {α : Type} (L : List α) (c : List Bool) :
    mulUnary (List.replicate L.length true) c = L.flatMap (fun _ => c) := by
  unfold mulUnary
  induction L with
  | nil => rfl
  | cons _ t ih =>
    simp only [List.length_cons, List.replicate_succ, fixedLoop, List.flatMap_cons]
    have hcomm : ∀ (k : ℕ), fixedLoop (fun _ acc => acc ++ c) [] (List.replicate k true) ++ c =
        c ++ fixedLoop (fun _ acc => acc ++ c) [] (List.replicate k true) := by
      intro k; induction k with
      | zero => simp [fixedLoop]
      | succ k ihk =>
        simp only [List.replicate_succ, fixedLoop]
        rw [← List.append_assoc, ihk]
    rw [hcomm, ih]

private lemma mulUnary_len_eq_flatMap_const {α : Type} (u : List Bool) (L : List α) (c : List Bool)
    (hu : u.length = L.length) :
    mulUnary u c = L.flatMap (fun _ => c) := by
  have hgen : ∀ (a : List Bool), mulUnary a c = mulUnary (List.replicate a.length true) c := by
    intro a; unfold mulUnary; induction a with
    | nil => rfl
    | cons _ t ih => simp only [List.length_cons, List.replicate_succ, fixedLoop, ih]
  rw [hgen, hu, mulUnary_eq_flatMap_const]

theorem monolithicRatSolverBits_correct {n m r : ℕ} (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (R : RatGame (Fin n) (Fin m) (Fin r)) (q : ℚ) :
    let inp : BundledRatOracleInput :=
      { n := n, m := m, r := r, game := R,
        oracleVec := fearnleyContractionAnswerPoly R.toIntGame, threshold := q }
    monolithicRatSolverBits (encodeRatGame R ++ EntropyGames.encodeRat q) =
      ratEntropyGameFullWithFreeBits (encodeBundledRatOracleInput inp) := by
  dsimp only
  unfold monolithicRatSolverBits; dsimp only
  set xs := encodeRatGame R ++ EntropyGames.encodeRat q
  have hxs_eq : xs = EntropyGames.encodeNat n ++
      (EntropyGames.encodeNat m ++
      (EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((R.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q))))) := by
    simp only [xs, encodeRatGame, List.append_assoc]
  have hR_len : n ≤ xs.length := by
    rw [hxs_eq]
    have h1 := encodeList_length_ge_len (EntropyGames.encodeList EntropyGames.encodeNat)
      (fun l => by unfold EntropyGames.encodeList EntropyGames.encodeNat; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val)
    simp only [List.length_map, List.length_finRange] at h1
    simp only [List.length_append]; omega
  have hr1 : parseR1 xs = EntropyGames.encodeNat m ++
      (EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((R.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q)))) := by
    unfold parseR1; rw [hxs_eq, decodePrefixNatRest_encodeNat_append]
  have hr2 : parseR2 xs = EntropyGames.encodeNat r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((R.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q))) := by
    unfold parseR2; rw [hr1, decodePrefixNatRest_encodeNat_append]
  have hT : parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((R.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q)) := by
    unfold parseNextTStream; rw [hr2, decodePrefixNatRest_encodeNat_append]
  have hP : parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange m).map fun a => ((R.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q) := by
    unfold parseNextPStream; rw [hT, skipNatListList_encodeList]
  have hW : parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeRat)
        ((List.finRange r).map fun p => (List.finRange n).map fun j => R.weight p j) ++
      EntropyGames.encodeRat q := by
    unfold parseWeightStream; rw [hP, skipNatListList_encodeList]
  have hQ_eq : parseRatOracleStream xs = EntropyGames.encodeRat q := by
    unfold parseRatOracleStream; rw [hW, skipRatListList_encodeList]
  have hR_eq : xs.take (dropUnary (parseRatOracleStream xs) xs).length = encodeRatGame R := by
    rw [hQ_eq, BitPolyDyadicBits.dropUnary_eq, List.length_drop]
    simp only [xs, List.length_append, Nat.add_sub_cancel, List.take_left]
  have hn_len : (parseN_u xs).length = n := by
    unfold parseN_u
    rw [hxs_eq, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin, ← hxs_eq]; exact hR_len), binVal_natToBin]
  have hdummy_eq :
      encodeNatFromBin (stripTrailingFalse (unaryToBinLoop (parseN_u xs))) ++
        mulUnary (parseN_u xs) (EntropyGames.encodeRat 0) =
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ)) := by
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, hn_len,
      encodeNatFromBin_eq, binVal_natToBin]
    unfold EntropyGames.encodeList
    simp only [List.length_map, List.length_finRange, List.flatMap_map]
    rw [mulUnary_len_eq_flatMap_const (parseN_u xs) (List.finRange n) (EntropyGames.encodeRat 0)
      (by simp [hn_len])]
  rw [hR_eq, hQ_eq, hdummy_eq]
  let dummyInp : BundledRatOracleInput :=
    { n := n, m := m, r := r, game := R, oracleVec := fun _ => 0, threshold := q }
  have hscaled_eq : scaleRatToIntBundledBits (encodeRatGame R ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ)) ++
      EntropyGames.encodeRat q) =
      encodeBundledOracleInput dummyInp.toIntInput := by
    simpa [dummyInp, encodeBundledRatOracleInput, List.append_assoc] using
      scaleRatToIntBundledBits_eq dummyInp
  rw [hscaled_eq]
  have hO_dummy : parseOracleStream (encodeBundledOracleInput dummyInp.toIntInput) =
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ)) :=
    (parseBundled_streams dummyInp.toIntInput).2.2.2.2.2.2
  have hentG_eq :
      (encodeBundledOracleInput dummyInp.toIntInput).take
        (dropUnary (parseOracleStream (encodeBundledOracleInput dummyInp.toIntInput))
          (encodeBundledOracleInput dummyInp.toIntInput)).length =
      encodeIntGame R.toIntGame := by
    rw [hO_dummy, BitPolyDyadicBits.dropUnary_eq, List.length_drop]
    change (encodeIntGame R.toIntGame ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ))).take
      ((encodeIntGame R.toIntGame ++
        EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ))).length -
        (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange n).map fun _ => (0 : ℚ))).length) = _
    simp only [List.length_append, Nat.add_sub_cancel, List.take_left]
  rw [hentG_eq, fearnleyOracleIntBits_eq hn hm hr R.toIntGame]
  simp only [encodeBundledRatOracleInput, List.append_assoc]

/-- **Main Theorem 1 (Monolithic Zero-Oracle `Turing.FinTM2` — Integer-Weight Games, Simultaneous
Polynomial Bit-Time & Peak Total Stack Space)**:
There exists a **single** concrete finite-alphabet `Turing.FinTM2` machine `M` and fixed universal
constants `C, D : ℕ` (independent of all games, dimensions, and weights) that takes **ONLY**
`encodeIntGame G` (**NO oracle vector in the input!**), halts within `C * (|encodeIntGame G| + 1)^D`
atomic `TM2` steps AND peak total stack space `C * (|encodeIntGame G| + 1)^D`, and outputs
`encodeExactSolution (solveIntGameFast G (fearnleyContractionAnswerPoly G))`, yielding optimal
positional strategies `(s*, t*)` against all history-dependent opponents and exact monic integer
characteristic polynomials `p_i(x)` of degree `≤ n` whose maximum real root is `stateRadius Mmat i`. -/
theorem paper_theorem1_monolithic_zero_oracle_finTM2_time_space_int :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ {n m r : ℕ} (_hn : 0 < n) (_hm : 0 < m) (_hr : 0 < r)
        (G : Game (Fin n) (Fin m) (Fin r)),
        let x := encodeIntGame G
        let sol := solveIntGameFast G (fearnleyContractionAnswerPoly G)
        let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
        Nonempty (BitStackTM.TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeExactSolution sol).map M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
            historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
         (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
            stateRadius Mmat i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space monolithicIntSolverBits_bitPoly
  refine ⟨M, C, D, fun {n m r} hn hm hr G => ?_⟩
  dsimp only
  have hval := fearnleyContractionAnswerPoly_valid hn G
  have hrun := hTM (encodeIntGame G)
    (C * ((encodeIntGame G).length + 1) ^ D)
    (C * ((encodeIntGame G).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq : monolithicIntSolverBits (![encodeIntGame G] 0) =
      encodeExactSolution (solveIntGameFast G (fearnleyContractionAnswerPoly G)) :=
    monolithicIntSolverBits_correct hn hm hr G
  rw [heq] at hrun
  exact ⟨hrun, solveIntGameFast_correct G (fearnleyContractionAnswerPoly G) hval⟩

/-- **Main Theorem 1 (Monolithic Zero-Oracle `Turing.FinTM2` — Rational-Weight Games with
Statewise AND Free-Initial-State Threshold Decisions, Simultaneous Polynomial Bit-Time & Space)**:
There exists a **single** concrete finite-alphabet `Turing.FinTM2` machine `M` and fixed universal
constants `C, D : ℕ` (independent of all games, dimensions, weights, and thresholds) that takes
**ONLY** `encodeRatGame R ++ encodeRat q` (**NO oracle vector in the input!**), halts within
`C * (|x| + 1)^D` atomic `TM2` steps AND peak total stack space `C * (|x| + 1)^D`, and outputs
the exact binary encoding of:
1. optimal positional strategies `(s*, t*)` against all history-dependent opponents,
2. exact monic integer characteristic polynomials `p_i(x)` for every state `i`,
3. exact statewise threshold decisions `v_i ⋚ q` for every state `i`, and
4. exact free-initial-state threshold decision `max_i v_i ⋚ q`. -/
theorem paper_theorem1_monolithic_zero_oracle_finTM2_time_space_rat :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ {n m r : ℕ} (hn : 0 < n) (_hm : 0 < m) (_hr : 0 < r)
        (R : RatGame (Fin n) (Fin m) (Fin r)) (q : ℚ),
        let x := encodeRatGame R ++ EntropyGames.encodeRat q
        let sol := solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame)
        let Mmat := R.toIntGame.roundMatrix sol.despotPolicy sol.tribunePolicy
        let K : ℝ := (R.commonDenom : ℝ)
        let ord : Fin n → Ordering := fun i =>
          compareStateRadiusRat Mmat i (canonicalRowBound R.toIntGame)
            ((R.commonDenom : ℚ) * q)
        Nonempty (BitStackTM.TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((encodeRatFullSolution sol ord ++
              BitPolyThreshold.encodeOrdering (freeInitialOrdering ord)).map
            M.outputAlphabet.invFun))
          (C * (x.length + 1) ^ D)
          (C * (x.length + 1) ^ D)) ∧
        ((∀ (τ : TribuneHistoryStrategy R.toIntGame) (i : Fin n),
            ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              stateRadius Mmat i / K) ∧
         (∀ (σ : DespotHistoryStrategy R.toIntGame) (i : Fin n),
            stateRadius Mmat i / K ≤
              ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
        (∀ i : Fin n,
          let p := polyListToPoly (sol.valuePolyCoeffs i)
          p.Monic ∧
          p.natDegree ≤ n ∧
          (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
          (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) ∧
        (∀ i : Fin n,
          (ord i = Ordering.lt → stateRadius Mmat i / K < (q : ℝ)) ∧
          (ord i = Ordering.eq → stateRadius Mmat i / K = (q : ℝ)) ∧
          (ord i = Ordering.gt → (q : ℝ) < stateRadius Mmat i / K)) ∧
        ((∀ (i : Fin n) (τ : TribuneHistoryStrategy R.toIntGame),
            ratHistoryPayoff R (DespotPolicy.toHistory sol.despotPolicy) τ i ≤
              freeInitialValue R hn sol.despotPolicy sol.tribunePolicy) ∧
         (∃ i_star : Fin n, ∀ (σ : DespotHistoryStrategy R.toIntGame),
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy ≤
              ratHistoryPayoff R σ (TribunePolicy.toHistory sol.tribunePolicy) i_star) ∧
         (freeInitialOrdering ord = Ordering.lt →
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy < (q : ℝ)) ∧
         (freeInitialOrdering ord = Ordering.eq →
            freeInitialValue R hn sol.despotPolicy sol.tribunePolicy = (q : ℝ)) ∧
         (freeInitialOrdering ord = Ordering.gt →
            (q : ℝ) < freeInitialValue R hn sol.despotPolicy sol.tribunePolicy)) := by
  obtain ⟨M, C, D, hTM⟩ := BitStackTM.bitPoly_soundness_time_space monolithicRatSolverBits_bitPoly
  obtain ⟨_, _, _, _, _, _, hRatFull⟩ := BitPolyOracleEval.entropy_games_rat_fearnley_reduction_finTM2_time_space
  refine ⟨M, C, D, fun {n m r} hn hm hr R q => ?_⟩
  dsimp only
  have hval := fearnleyContractionAnswerPoly_valid hn R.toIntGame
  let inp : BundledRatOracleInput :=
    { n := n, m := m, r := r, game := R,
      oracleVec := fearnleyContractionAnswerPoly R.toIntGame, threshold := q }
  have hrun := hTM (encodeRatGame R ++ EntropyGames.encodeRat q)
    (C * ((encodeRatGame R ++ EntropyGames.encodeRat q).length + 1) ^ D)
    (C * ((encodeRatGame R ++ EntropyGames.encodeRat q).length + 1) ^ D)
    (le_refl _) (le_refl _)
  have heq : monolithicRatSolverBits (![encodeRatGame R ++ EntropyGames.encodeRat q] 0) =
      encodeRatFullSolution
        (solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame))
        (fun i => compareStateRadiusRat
          (R.toIntGame.roundMatrix
            (solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame)).despotPolicy
            (solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame)).tribunePolicy)
          i (canonicalRowBound R.toIntGame) ((R.commonDenom : ℚ) * q)) ++
      BitPolyThreshold.encodeOrdering
        (freeInitialOrdering fun i => compareStateRadiusRat
          (R.toIntGame.roundMatrix
            (solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame)).despotPolicy
            (solveIntGameFast R.toIntGame (fearnleyContractionAnswerPoly R.toIntGame)).tribunePolicy)
          i (canonicalRowBound R.toIntGame) ((R.commonDenom : ℚ) * q)) := by
    change monolithicRatSolverBits (encodeRatGame R ++ EntropyGames.encodeRat q) = _
    rw [monolithicRatSolverBits_correct hn hm hr R q]
    unfold ratEntropyGameFullWithFreeBits
    rw [ratEntropyGameSolverBits_correct inp hval, freeInitialThresholdBits_correct inp hval]
  rw [heq] at hrun
  obtain ⟨_, hopt, hpoly, hord, hfree⟩ := hRatFull inp hval
  exact ⟨hrun, hopt, hpoly, hord, hfree hn⟩

end BitPolyFearnleySolver
end EntropyGames.TM2
