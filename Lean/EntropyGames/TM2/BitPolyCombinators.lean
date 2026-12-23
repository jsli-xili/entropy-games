/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitPolyCore
import Mathlib.Computability.Encoding

/-!
# Bitstring arithmetic and stream parsing

Unary comparisons, Boolean gates, binomial coefficients, binary increment and input decoding.
-/
namespace EntropyGames.TM2
namespace BitPolyAlgebra

/-! ## Boolean gates and unary comparisons -/

/-- Boolean negation on truthy-head bitstrings (`true :: _` vs everything else). -/
def boolNot (x : List Bool) : List Bool :=
  match x with
  | true :: _ => []
  | _ => [true]

theorem BitPoly.boolNot {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => boolNot (f v)) := by
  refine (BitPoly.cond hf (BitPoly.const [true]) (BitPoly.const [true]) (BitPoly.nil (m := m))).of_eq fun v => ?_
  cases h : f v with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Boolean conjunction on truthy-head bitstrings. -/
def boolAnd (x y : List Bool) : List Bool :=
  match x with
  | true :: _ => match y with | true :: _ => [true] | _ => []
  | _ => []

theorem BitPoly.boolAnd {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => boolAnd (f v) (g v)) := by
  have hinner := BitPoly.cond hg (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])
  refine (BitPoly.cond hf (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) hinner).of_eq fun v => ?_
  cases hf' : f v with
  | nil => rfl
  | cons b bs =>
    cases b with
    | false => rfl
    | true =>
      cases hg' : g v with
      | nil => rfl
      | cons c cs => cases c <;> rfl

/-- Boolean disjunction on truthy-head bitstrings. -/
def boolOr (x y : List Bool) : List Bool :=
  match x with
  | true :: _ => [true]
  | _ => match y with | true :: _ => [true] | _ => []

theorem BitPoly.boolOr {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => boolOr (f v) (g v)) := by
  have hinner := BitPoly.cond hg (BitPoly.nil (m := m)) (BitPoly.nil (m := m)) (BitPoly.const [true])
  refine (BitPoly.cond hf hinner hinner (BitPoly.const [true])).of_eq fun v => ?_
  cases hf' : f v with
  | nil =>
    cases hg' : g v with
    | nil => rfl
    | cons c cs => cases c <;> rfl
  | cons b bs =>
    cases b with
    | true => rfl
    | false =>
      cases hg' : g v with
      | nil => rfl
      | cons c cs => cases c <;> rfl

/-- Unary `u.length ≤ v.length` as `[true]` or `[]`. -/
def unaryLe (u v : List Bool) : List Bool :=
  match u.drop v.length with
  | [] => [true]
  | _ :: _ => []

theorem unaryLe_eq (u v : List Bool) :
    unaryLe u v = if u.length ≤ v.length then [true] else [] := by
  unfold unaryLe
  cases h : u.drop v.length with
  | nil =>
    have hle : u.length ≤ v.length := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    simp [hle]
  | cons b bs =>
    have hgt : ¬ u.length ≤ v.length := by
      have := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at this
      omega
    simp [hgt]

theorem BitPoly.unaryLe {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => unaryLe (f v) (g v)) := by
  refine (BitPoly.cond (BitPoly.drop hg hf) (BitPoly.const [true])
    (BitPoly.nil (m := m)) (BitPoly.nil (m := m))).of_eq fun v => ?_
  unfold BitPolyAlgebra.unaryLe
  cases (f v).drop (g v).length with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-- Unary `u.length < v.length` as `[true]` or `[]`. -/
def unaryLt (u v : List Bool) : List Bool := unaryLe (true :: u) v

theorem unaryLt_eq (u v : List Bool) :
    unaryLt u v = if u.length < v.length then [true] else [] := by
  unfold unaryLt
  rw [unaryLe_eq]
  simp only [List.length_cons]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

theorem BitPoly.unaryLt {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => unaryLt (f v) (g v)) :=
  BitPoly.unaryLe (BitPoly.cons true hf) hg

/-- Unary `u.length = v.length` as `[true]` or `[]`. -/
def unaryEq (u v : List Bool) : List Bool := boolAnd (unaryLe u v) (unaryLe v u)

theorem unaryEq_eq (u v : List Bool) :
    unaryEq u v = if u.length = v.length then [true] else [] := by
  unfold unaryEq
  rw [unaryLe_eq, unaryLe_eq]
  by_cases h : u.length = v.length
  · simp [h, boolAnd]
  · by_cases h1 : u.length ≤ v.length
    · have h2 : ¬ v.length ≤ u.length := by omega
      simp [h, h1, h2, boolAnd]
    · simp [h, h1, boolAnd]

theorem BitPoly.unaryEq {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => unaryEq (f v) (g v)) :=
  BitPoly.boolAnd (BitPoly.unaryLe hf hg) (BitPoly.unaryLe hg hf)

/-- Bit at unary index `i_u.length` of `xs`, returning `[true]` if `xs[i_u.length]? = some true`, else `[]`. -/
def nthBit (xs i_u : List Bool) : List Bool :=
  match xs.drop i_u.length with
  | true :: _ => [true]
  | _ => []

theorem nthBit_eq (xs i_u : List Bool) :
    nthBit xs i_u = if xs[i_u.length]?.getD false then [true] else [] := by
  unfold nthBit
  by_cases h : i_u.length < xs.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    have hdrop : xs.drop i_u.length = xs[i_u.length]'h :: xs.drop (i_u.length + 1) :=
      List.drop_eq_getElem_cons h
    rw [hdrop]
    cases xs[i_u.length]'h <;> rfl
  · have hge : xs.length ≤ i_u.length := Nat.le_of_not_lt h
    rw [List.getElem?_eq_none hge, Option.getD_none, List.drop_eq_nil_of_le hge]
    rfl

theorem BitPoly.nthBit {m : ℕ} {f g : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) (hg : BitPoly g) :
    BitPoly (fun v => nthBit (f v) (g v)) := by
  refine (BitPoly.cond (BitPoly.drop hg hf) (BitPoly.nil (m := m))
    (BitPoly.nil (m := m)) (BitPoly.const [true])).of_eq fun v => ?_
  unfold BitPolyAlgebra.nthBit
  cases (f v).drop (g v).length with
  | nil => rfl
  | cons b bs => cases b <;> rfl

/-! ## Unary `n.choose 2` and `outputBound` -/

private def choose2Rec : List Bool → List Bool
  | [] => []
  | _ :: xs => List.replicate xs.length true ++ choose2Rec xs

private theorem choose2Rec_eq (u : List Bool) :
    choose2Rec u = List.replicate (u.length.choose 2) true := by
  induction u with
  | nil => rfl
  | cons _ xs ih =>
    rw [choose2Rec, ih, ← List.replicate_add]
    congr 1
    simp only [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right]

private theorem choose2Rec_eq_recBits (clock : List Bool) :
    recBits (fun _ : Fin 0 → List Bool => [])
      (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1)
      (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1)
      clock ![] = choose2Rec clock := by
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;>
      (change List.replicate cs.length true ++
          recBits (fun _ : Fin 0 → List Bool => [])
            (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1)
            (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1) cs ![] = _
       rw [ih, choose2Rec])

theorem BitPoly.unaryChoose2 {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => List.replicate ((f v).length.choose 2) true) := by
  have hstep : BitPoly (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1) :=
    BitPoly.append (BitPoly.replicateTrue (BitPoly.proj 0)) (BitPoly.proj 1)
  have hrec : BitPoly (fun v : Fin 1 → List Bool =>
      recBits (fun _ : Fin 0 → List Bool => [])
        (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1)
        (fun w : Fin 2 → List Bool => List.replicate (w 0).length true ++ w 1)
        (v 0) (Fin.tail v)) := by
    apply BitPoly.boundedRec 1 2 (BitPoly.nil (m := 0)) hstep hstep
    intro clock v
    have hv : v = ![] := Subsingleton.elim _ _
    subst hv
    rw [choose2Rec_eq_recBits, choose2Rec_eq, List.length_replicate]
    have hle : clock.length.choose 2 ≤ clock.length * clock.length := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h1 : clock.length * clock.length ≤ (clock.length + tupleLen (![] : Fin 0 → List Bool) + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    simpa using hle.trans h1
  have hcore : BitPoly (fun v : Fin 1 → List Bool => List.replicate ((v 0).length.choose 2) true) := by
    refine hrec.of_eq fun v => ?_
    have hv : Fin.tail v = ![] := Subsingleton.elim _ _
    rw [hv, choose2Rec_eq_recBits, choose2Rec_eq]
  exact (BitPoly.comp1 hcore hf).of_eq fun _ => rfl

/-! ## Exact LSB-first binary increment (`binSucc`) and `Computability.encodeNat` in `BitPoly` -/

/-- LSB-first binary successor matching `Computability.encodeNat`. -/
def binSucc : List Bool → List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: binSucc rest

theorem binSucc_length_le (ds : List Bool) : (binSucc ds).length ≤ ds.length + 1 := by
  induction ds with
  | nil => simp [binSucc]
  | cons b bs ih =>
    cases b with
    | false => simp [binSucc]
    | true => simp only [binSucc, List.length_cons]; omega

private theorem binSucc_encodePosNum (p : PosNum) :
    binSucc (Computability.encodePosNum p) = Computability.encodePosNum p.succ := by
  induction p with
  | one => rfl
  | bit0 p _ => rfl
  | bit1 p ih =>
    simp only [Computability.encodePosNum, PosNum.succ, binSucc, ih]

private theorem binSucc_encodeNum (x : Num) :
    binSucc (Computability.encodeNum x) = Computability.encodeNum x.succ := by
  cases x with
  | zero => rfl
  | pos p => exact binSucc_encodePosNum p

theorem binSucc_encodeNat (n : ℕ) :
    binSucc (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  unfold Computability.encodeNat
  rw [binSucc_encodeNum]
  congr 1
  simp [Nat.cast_add, Nat.cast_one, Num.add_one]

private theorem binSucc_eq_recBits (xs : List Bool) :
    recBits (fun _ : Fin 0 → List Bool => [true])
      (fun w : Fin 2 → List Bool => true :: w 0)
      (fun w : Fin 2 → List Bool => false :: w 1)
      xs ![] = binSucc xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false => rfl
    | true =>
      change false :: recBits _ _ _ bs ![] = false :: binSucc bs
      rw [ih]

theorem BitPoly.binSucc {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => binSucc (f v)) := by
  have hcore : BitPoly (fun v : Fin 1 → List Bool => BitPolyAlgebra.binSucc (v 0)) := by
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [true])
          (fun w : Fin 2 → List Bool => true :: w 0)
          (fun w : Fin 2 → List Bool => false :: w 1)
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.const [true])
        (BitPoly.cons true (BitPoly.proj 0))
        (BitPoly.cons false (BitPoly.proj 1))
      intro clock v
      have h0 : v = ![] := Subsingleton.elim _ _
      subst h0
      rw [binSucc_eq_recBits]
      have h := binSucc_length_le clock
      simp only [pow_one, one_mul]
      omega
    refine hrec.of_eq fun v => ?_
    have h0 : Fin.tail v = ![] := Subsingleton.elim _ _
    rw [h0, binSucc_eq_recBits]
  exact (BitPoly.comp1 hcore hf).of_eq fun _ => rfl

/-- Unary-to-binary conversion matching `Computability.encodeNat u.length`. -/
def encodeNatUnary : List Bool → List Bool
  | [] => []
  | _ :: xs => binSucc (encodeNatUnary xs)

theorem encodeNatUnary_eq (u : List Bool) :
    encodeNatUnary u = Computability.encodeNat u.length := by
  induction u with
  | nil => rfl
  | cons _ xs ih =>
    rw [encodeNatUnary, ih, binSucc_encodeNat, List.length_cons]

theorem encodeNatUnary_length_le (u : List Bool) :
    (encodeNatUnary u).length ≤ u.length := by
  induction u with
  | nil => simp [encodeNatUnary]
  | cons _ xs ih =>
    rw [encodeNatUnary]
    exact (binSucc_length_le _).trans (Nat.succ_le_succ ih)

theorem BitPoly.encodeNatUnary {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => encodeNatUnary (f v)) := by
  have hcore : BitPoly (fun v : Fin 1 → List Bool => BitPolyAlgebra.encodeNatUnary (v 0)) := by
    have hstep : BitPoly (fun w : Fin 2 → List Bool => BitPolyAlgebra.binSucc (w 1)) :=
      BitPoly.binSucc (BitPoly.proj 1)
    have hrec : BitPoly (fun v : Fin 1 → List Bool =>
        recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => BitPolyAlgebra.binSucc (w 1))
          (fun w : Fin 2 → List Bool => BitPolyAlgebra.binSucc (w 1))
          (v 0) (Fin.tail v)) := by
      apply BitPoly.boundedRec 1 1 (BitPoly.nil (m := 0)) hstep hstep
      intro clock v
      have h0 : v = ![] := Subsingleton.elim _ _
      subst h0
      have hEq : recBits (fun _ : Fin 0 → List Bool => [])
          (fun w : Fin 2 → List Bool => BitPolyAlgebra.binSucc (w 1))
          (fun w : Fin 2 → List Bool => BitPolyAlgebra.binSucc (w 1))
          clock ![] = BitPolyAlgebra.encodeNatUnary clock := by
        induction clock with
        | nil => rfl
        | cons b cs ih =>
          cases b <;>
            (change BitPolyAlgebra.binSucc (recBits _ _ _ cs ![]) = BitPolyAlgebra.binSucc (BitPolyAlgebra.encodeNatUnary cs)
             rw [ih])
      rw [hEq]
      have h := encodeNatUnary_length_le clock
      simp only [pow_one, one_mul]
      omega
    refine hrec.of_eq fun v => ?_
    have h0 : Fin.tail v = ![] := Subsingleton.elim _ _
    rw [h0]
    generalize v 0 = clock
    induction clock with
    | nil => rfl
    | cons b cs ih =>
      cases b <;>
        (change BitPolyAlgebra.binSucc (recBits _ _ _ cs ![]) = BitPolyAlgebra.binSucc (BitPolyAlgebra.encodeNatUnary cs)
         rw [ih])
  exact (BitPoly.comp1 hcore hf).of_eq fun _ => rfl

/-- Self-delimiting binary encoding of a unary natural number, matching `encodeBinaryNat u.length`. -/
def encodeUnaryNatBits (u : List Bool) : List Bool :=
  let ds := encodeNatUnary u
  List.replicate ds.length true ++ [false] ++ ds

theorem BitPoly.encodeUnaryNatBits {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => encodeUnaryNatBits (f v)) :=
  BitPoly.append
    (BitPoly.append (BitPoly.replicateTrue (BitPoly.encodeNatUnary hf)) (BitPoly.const [false]))
    (BitPoly.encodeNatUnary hf)

/-! ## Unary stream parsing helpers -/

/-- Returns `[true]` iff `xs` contains at least one `false` terminator (so `readUnary xs` succeeds). -/
def readUnaryOk (xs : List Bool) : List Bool :=
  match xs.drop (leadingTrues xs).length with
  | false :: _ => [true]
  | _ => []

/-- Returns the unary prefix `leadingTrues xs` (whose length is the decoded Nat when `readUnaryOk xs = [true]`). -/
def readUnaryVal (xs : List Bool) : List Bool := leadingTrues xs

/-- Returns the remainder of `xs` after `leadingTrues xs` and its `false` terminator. -/
def readUnaryRest (xs : List Bool) : List Bool := (xs.drop (leadingTrues xs).length).tail

theorem BitPoly.readUnaryVal {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => readUnaryVal (f v)) :=
  BitPoly.leadingTrues hf

theorem BitPoly.readUnaryRest {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => readUnaryRest (f v)) :=
  BitPoly.tail (BitPoly.drop (BitPoly.leadingTrues hf) hf)

theorem BitPoly.readUnaryOk {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => readUnaryOk (f v)) := by
  refine (BitPoly.cond (BitPoly.drop (BitPoly.leadingTrues hf) hf)
    (BitPoly.nil (m := m)) (BitPoly.const [true]) (BitPoly.nil (m := m))).of_eq fun v => ?_
  unfold BitPolyAlgebra.readUnaryOk
  cases (f v).drop (BitPolyAlgebra.leadingTrues (f v)).length with
  | nil => rfl
  | cons b bs => cases b <;> rfl

end BitPolyAlgebra
end EntropyGames.TM2
