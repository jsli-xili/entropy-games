/-
Copyright (c) 2026 Jiashuo Li, Haoran Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EntropyGames.TM2.BitPolyCombinators
import EntropyGames.ExplicitEncoding

/-!
# Polynomial-Time Fixed-Width Binary Arithmetic and Prefix-Free Codecs in `BitPoly`

Provides:
1. Core `BitPoly` combinators (`let_bind`, `lift1`, `fixedLoop`, `bitIf`).
2. Fixed-width little-endian unsigned binary arithmetic (`padFalse`, `addBits`, `subBits`,
   `ltBits`, `leBits`, `mulBits`, `divBits`, `modBits`) with exact `binVal` semantics and
   `BitPoly` membership proofs.
3. Exact `BitPoly` codecs bridging raw little-endian binary words and
   `EntropyGames.encodeNat` / `EntropyGames.encodeInt`.
-/

namespace EntropyGames.TM2

open BitPolyAlgebra

namespace BitPolyArith

/-! ## 1. Core `BitPoly` Structural Combinators -/

theorem BitPoly.lift1 {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun u : Fin (m + 1) → List Bool => f (Fin.tail u)) :=
  BitPoly.comp hf (hs := fun j u => u j.succ) (fun _ => BitPoly.proj _)

theorem BitPoly.let_bind {m : ℕ} {e : (Fin m → List Bool) → List Bool}
    {body : (Fin (m + 1) → List Bool) → List Bool}
    (he : BitPoly e) (hb : BitPoly body) :
    BitPoly (fun v => body (Fin.cons (e v) v)) :=
  (BitPoly.comp hb (hs := Fin.cases e (fun j v => v j))
    (fun j => Fin.cases he (fun i => BitPoly.proj i) j)).of_eq fun v => by
    congr 1; funext i; cases i using Fin.cases <;> rfl

theorem BitPoly.comp3 {m : ℕ} {g : (Fin 3 → List Bool) → List Bool}
    {f0 f1 f2 : (Fin m → List Bool) → List Bool}
    (hg : BitPoly g) (h0 : BitPoly f0) (h1 : BitPoly f1) (h2 : BitPoly f2) :
    BitPoly (fun v => g ![f0 v, f1 v, f2 v]) :=
  (BitPoly.comp hg (hs := ![f0, f1, f2]) (fun j => by
    fin_cases j <;> assumption)).of_eq fun v => by
    congr 1; funext j; fin_cases j <;> rfl

theorem BitPoly.comp4 {m : ℕ} {g : (Fin 4 → List Bool) → List Bool}
    {f0 f1 f2 f3 : (Fin m → List Bool) → List Bool}
    (hg : BitPoly g) (h0 : BitPoly f0) (h1 : BitPoly f1) (h2 : BitPoly f2) (h3 : BitPoly f3) :
    BitPoly (fun v => g ![f0 v, f1 v, f2 v, f3 v]) :=
  (BitPoly.comp hg (hs := ![f0, f1, f2, f3]) (fun j => by
    fin_cases j <;> assumption)).of_eq fun v => by
    congr 1; funext j; fin_cases j <;> rfl

/-- Bounded iteration of `step` over a bitstring `clock` starting from `init`. -/
def fixedLoop (step : List Bool → List Bool → List Bool) (init : List Bool) :
    List Bool → List Bool
  | [] => init
  | _ :: cs => step cs (fixedLoop step init cs)

theorem fixedLoop_eq_recBits {m : ℕ}
    (init : (Fin m → List Bool) → List Bool)
    (step : (Fin (m + 2) → List Bool) → List Bool)
    (clock : List Bool) (v : Fin m → List Bool) :
    fixedLoop (fun cs acc => step (Fin.cons cs (Fin.cons acc v))) (init v) clock =
      recBits init step step clock v := by
  induction clock with
  | nil => rfl
  | cons b cs ih =>
    cases b <;> simp [fixedLoop, recBits, ih]

theorem BitPoly.fixedLoop {m : ℕ} (C D : ℕ)
    {clock init : (Fin m → List Bool) → List Bool}
    {step : (Fin (m + 2) → List Bool) → List Bool}
    (hclock : BitPoly clock) (hinit : BitPoly init)
    (hstep : BitPoly step)
    (hlen : ∀ (c : List Bool) (v : Fin m → List Bool),
      (BitPolyArith.fixedLoop (fun cs acc => step (Fin.cons cs (Fin.cons acc v))) (init v) c).length ≤
        C * (c.length + tupleLen v + 1) ^ D) :
    BitPoly (fun v =>
      BitPolyArith.fixedLoop (fun cs acc => step (Fin.cons cs (Fin.cons acc v))) (init v) (clock v)) := by
  have hrec := BitPoly.boundedRec C D hinit hstep hstep (fun c v => by
    rw [← fixedLoop_eq_recBits]
    exact hlen c v)
  have hcomp := BitPoly.comp hrec (hs := Fin.cases clock (fun j v => v j))
    (fun j => Fin.cases hclock (fun i => BitPoly.proj i) j)
  exact hcomp.of_eq fun v => by
    have htail : Fin.tail (fun i => Fin.cases (motive := fun _ => (Fin m → List Bool) → List Bool)
        clock (fun j v => v j) i v) = v := by
      funext i; rfl
    dsimp only
    rw [Fin.cases_zero, htail, ← fixedLoop_eq_recBits]

/-- `if-then-else` driven by truthy-head bitstring (`true :: _` vs everything else). -/
def bitIf (c t e : List Bool) : List Bool :=
  match c with
  | true :: _ => t
  | _ => e

theorem bitIf_true (t e : List Bool) : bitIf [true] t e = t := rfl
theorem bitIf_false (t e : List Bool) : bitIf [] t e = e := rfl
theorem bitIf_bool (b : Bool) (t e : List Bool) :
    bitIf (if b then [true] else []) t e = if b then t else e := by
  cases b <;> rfl

theorem BitPoly.bitIf {m : ℕ} {c t e : (Fin m → List Bool) → List Bool}
    (hc : BitPoly c) (ht : BitPoly t) (he : BitPoly e) :
    BitPoly (fun v => BitPolyArith.bitIf (c v) (t v) (e v)) :=
  (BitPoly.cond hc he he ht).of_eq fun v => by
    cases c v with
    | nil => rfl
    | cons b bs => cases b <;> rfl

/-! ## 2. Little-Endian Unsigned Binary Value Semantics -/

/-- Little-endian unsigned integer value of a bit list. -/
def binVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * binVal bs

theorem binVal_nil : binVal [] = 0 := rfl
theorem binVal_cons (b : Bool) (bs : List Bool) :
    binVal (b :: bs) = b.toNat + 2 * binVal bs := rfl

theorem binVal_append (a b : List Bool) :
    binVal (a ++ b) = binVal a + 2 ^ a.length * binVal b := by
  induction a with
  | nil => simp [binVal]
  | cons x xs ih =>
    simp only [List.cons_append, binVal, List.length_cons, pow_succ', ih]
    ring

theorem binVal_replicate_false (k : ℕ) : binVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, binVal, ih]

theorem binVal_lt_two_pow (bs : List Bool) : binVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [binVal]
  | cons b bs ih =>
    simp only [binVal, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Pad or truncate a bitstring `x` to length `w.length` with trailing `false` bits. -/
def padFalse (w x : List Bool) : List Bool :=
  (x ++ List.replicate w.length false).take w.length

theorem padFalse_length (w x : List Bool) : (padFalse w x).length = w.length := by
  unfold padFalse
  rw [List.length_take]
  have : w.length ≤ (x ++ List.replicate w.length false).length := by simp
  omega

theorem padFalse_val_of_le {w x : List Bool} (h : x.length ≤ w.length) :
    binVal (padFalse w x) = binVal x := by
  unfold padFalse
  have htake : (x ++ List.replicate w.length false).take w.length =
      x ++ List.replicate (w.length - x.length) false := by
    rw [List.take_append, List.take_of_length_le h, List.take_replicate, Nat.min_eq_left (by omega)]
  rw [htake, binVal_append, binVal_replicate_false, mul_zero, add_zero]

/-- Replicate `false` to length `w.length` (in `BitPoly`). -/
def replicateFalse (w : List Bool) : List Bool :=
  List.replicate w.length false

theorem replicateFalse_bitPoly1 : BitPoly (fun v : Fin 1 → List Bool => replicateFalse (v 0)) := by
  have h := BitPoly.fixedLoop 1 1
    (clock := fun v : Fin 1 → List Bool => v 0)
    (init := fun _ => [])
    (step := fun u => false :: u 1)
    (BitPoly.proj 0) (BitPoly.const [])
    (BitPoly.cons false (BitPoly.proj 1))
    (fun c v => by
      have hlen : ∀ l : List Bool,
          (fixedLoop (fun cs acc => false :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [] l).length = l.length := by
        intro l; induction l with
        | nil => rfl
        | cons _ ls ih =>
          change (false :: fixedLoop (fun cs acc => false :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [] ls).length = ls.length + 1
          rw [List.length_cons, ih]
      rw [hlen]; simp; omega)
  exact h.of_eq fun v => by
    suffices ∀ l : List Bool,
        fixedLoop (fun cs acc => false :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [] l = List.replicate l.length false from
      this (v 0)
    intro l; induction l with
    | nil => rfl
    | cons _ ls ih =>
      change false :: fixedLoop (fun cs acc => false :: (Fin.cons cs (Fin.cons acc v) : Fin 3 → List Bool) 1) [] ls = false :: List.replicate ls.length false
      rw [ih]

theorem BitPoly.replicateFalse {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyArith.replicateFalse (f v)) :=
  BitPoly.comp1 replicateFalse_bitPoly1 hf

theorem BitPoly.padFalse {m : ℕ} {w x : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (hx : BitPoly x) :
    BitPoly (fun v => BitPolyArith.padFalse (w v) (x v)) :=
  BitPoly.take hw (BitPoly.append hx (BitPoly.replicateFalse hw))

/-- Canonical little-endian binary encoding of `n : ℕ` (no trailing `false`). -/
def natToBin : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
    ((n + 1) % 2 == 1) :: natToBin ((n + 1) / 2)

theorem binVal_natToBin (n : ℕ) : binVal (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [natToBin, binVal]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      rw [natToBin, binVal, ih ((m + 1) / 2) hlt]
      have hmod := Nat.div_add_mod (m + 1) 2
      have hlt2 := Nat.mod_lt (m + 1) (by norm_num : 0 < 2)
      by_cases h1 : (m + 1) % 2 = 1
      · simp [h1]; omega
      · have h0 : (m + 1) % 2 = 0 := by omega
        simp [h0]; omega

theorem natToBin_length_le (n : ℕ) : (natToBin n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [natToBin]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      rw [natToBin, List.length_cons]
      by_cases h0 : (m + 1) / 2 = 0
      · rw [h0, natToBin]; simp
      · have hih := ih ((m + 1) / 2) hlt
        have hlog : Nat.log 2 ((m + 1) / 2) + 1 = Nat.log 2 (m + 1) := by
          have hge1 : 1 ≤ Nat.log 2 (m + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have := Nat.log_div_base 2 (m + 1)
          omega
        omega

/-! ## 3. Exact `BitPoly` Addition, Subtraction, Comparison -/

private def addLoopStep (a b cs acc : List Bool) : List Bool :=
  let ca := match acc with | true :: _ => true | _ => false
  let bits := acc.tail
  let ba := match a.drop cs.length with | true :: _ => true | _ => false
  let bb := match b.drop cs.length with | true :: _ => true | _ => false
  let s := xor (xor ba bb) ca
  let c' := (ba && bb) || (ca && (ba || bb))
  c' :: s :: bits

private def addLoopAux (a b : List Bool) : List Bool → List Bool
  | [] => [false]
  | _ :: cs => addLoopStep a b cs (addLoopAux a b cs)

/-- `w`-bit unsigned binary addition with carry-out: returns `(w.length + 1)` bits. -/
def addBits (w a b : List Bool) : List Bool :=
  let res := addLoopAux a b w
  res.tail.reverse ++ [match res with | true :: _ => true | _ => false]

private lemma addLoopAux_length (a b w : List Bool) :
    (addLoopAux a b w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ ws ih => simp [addLoopAux, addLoopStep, ih]

private lemma binVal_take_succ (xs : List Bool) (k : ℕ) :
    binVal (xs.take (k + 1)) =
    binVal (xs.take k) +
      2 ^ k * (match xs.drop k with | true :: _ => 1 | _ => 0) := by
  by_cases hlt : k < xs.length
  · have h1 : xs.take (k + 1) = xs.take k ++ [xs[k]] :=
      List.take_succ_eq_append_getElem hlt
    have h2 : xs.drop k = xs[k] :: xs.drop (k + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [h1, h2, binVal_append, List.length_take_of_le (Nat.le_of_lt hlt)]
    cases xs[k] <;> simp [binVal]
  · have hge : xs.length ≤ k := Nat.le_of_not_lt hlt
    rw [List.take_of_length_le (by omega), List.take_of_length_le hge,
      List.drop_of_length_le hge]
    simp

private lemma addLoopAux_spec (a b w : List Bool) :
    binVal (addLoopAux a b w).tail.reverse +
      2 ^ w.length * (match addLoopAux a b w with | true :: _ => 1 | _ => 0) =
    binVal (a.take w.length) + binVal (b.take w.length) := by
  induction w with
  | nil => simp [addLoopAux, binVal]
  | cons _ ws ih =>
    simp only [addLoopAux, addLoopStep, List.tail_cons, List.reverse_cons, binVal_append,
      binVal_cons, binVal_nil, mul_zero, add_zero, List.length_reverse, List.length_cons]
    have hlen : (addLoopAux a b ws).tail.length = ws.length := by
      have := addLoopAux_length a b ws
      cases h : addLoopAux a b ws <;> simp_all
    rw [hlen, binVal_take_succ a ws.length, binVal_take_succ b ws.length]
    have hca : (match addLoopAux a b ws with | true :: _ => 1 | _ => 0) =
        (match addLoopAux a b ws with | true :: _ => true | _ => false).toNat := by
      cases addLoopAux a b ws with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    have hba : (match a.drop ws.length with | true :: _ => 1 | _ => 0) =
        (match a.drop ws.length with | true :: _ => true | _ => false).toNat := by
      cases a.drop ws.length with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    have hbb : (match b.drop ws.length with | true :: _ => 1 | _ => 0) =
        (match b.drop ws.length with | true :: _ => true | _ => false).toNat := by
      cases b.drop ws.length with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    rw [hca] at ih
    rw [hba, hbb]
    generalize hca_v : (match addLoopAux a b ws with | true :: _ => true | _ => false) = ca at ih ⊢
    generalize hba_v : (match a.drop ws.length with | true :: _ => true | _ => false) = ba
    generalize hbb_v : (match b.drop ws.length with | true :: _ => true | _ => false) = bb
    rw [pow_succ']
    cases ca <;> cases ba <;> cases bb <;> simp at ih ⊢ <;> omega

theorem addBits_val (w a b : List Bool) :
    binVal (addBits w a b) = binVal (a.take w.length) + binVal (b.take w.length) := by
  unfold addBits
  rw [binVal_append, List.length_reverse]
  have hlen : (addLoopAux a b w).tail.length = w.length := by
    have := addLoopAux_length a b w
    cases h : addLoopAux a b w <;> simp_all
  rw [hlen]
  have hspec := addLoopAux_spec a b w
  cases h : addLoopAux a b w with
  | nil =>
    have := addLoopAux_length a b w; rw [h] at this; simp at this
  | cons c cs =>
    rw [h] at hspec
    cases c <;> simpa [binVal] using hspec

theorem addBits_val_of_le {w a b : List Bool} (ha : a.length ≤ w.length) (hb : b.length ≤ w.length) :
    binVal (addBits w a b) = binVal a + binVal b := by
  rw [addBits_val, List.take_of_length_le ha, List.take_of_length_le hb]

theorem addBits_length (w a b : List Bool) : (addBits w a b).length = w.length + 1 := by
  unfold addBits
  have hlen : (addLoopAux a b w).tail.length = w.length := by
    have := addLoopAux_length a b w
    cases h : addLoopAux a b w <;> simp_all
  simp [hlen]

private lemma headTrue_match_eq (xs : List Bool) :
    (match xs with | true :: _ => [true] | _ => []) =
      if (match xs with | true :: _ => true | _ => false) then [true] else [] := by
  cases xs with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem addLoopStep_bitPoly :
    BitPoly (fun u : Fin 4 → List Bool => addLoopStep (u 2) (u 3) (u 0) (u 1)) := by
  have h_ca : BitPoly (fun u : Fin 4 → List Bool =>
      match u 1 with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.proj 1) (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases u 1 with | nil => rfl | cons b _ => cases b <;> rfl
  have h_ba : BitPoly (fun u : Fin 4 → List Bool =>
      match (u 2).drop (u 0).length with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.drop (BitPoly.proj 0) (BitPoly.proj 2))
      (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases (u 2).drop (u 0).length with | nil => rfl | cons b _ => cases b <;> rfl
  have h_bb : BitPoly (fun u : Fin 4 → List Bool =>
      match (u 3).drop (u 0).length with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.drop (BitPoly.proj 0) (BitPoly.proj 3))
      (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases (u 3).drop (u 0).length with | nil => rfl | cons b _ => cases b <;> rfl
  let hxor := fun {f g : (Fin 4 → List Bool) → List Bool} (hf : BitPoly f) (hg : BitPoly g) =>
    BitPoly.boolOr (BitPoly.boolAnd hf (BitPoly.boolNot hg))
                   (BitPoly.boolAnd (BitPoly.boolNot hf) hg)
  have h_s := hxor (hxor h_ba h_bb) h_ca
  have h_c' := BitPoly.boolOr (BitPoly.boolAnd h_ba h_bb)
                (BitPoly.boolAnd h_ca (BitPoly.boolOr h_ba h_bb))
  have h_tail : BitPoly (fun u : Fin 4 → List Bool => (u 1).tail) := BitPoly.tail (BitPoly.proj 1)
  have h_sb := BitPoly.bitIf h_s (BitPoly.cons true h_tail) (BitPoly.cons false h_tail)
  have h_res := BitPoly.bitIf h_c' (BitPoly.cons true h_sb) (BitPoly.cons false h_sb)
  exact h_res.of_eq fun u => by
    unfold addLoopStep
    rw [headTrue_match_eq (u 1), headTrue_match_eq ((u 2).drop (u 0).length),
      headTrue_match_eq ((u 3).drop (u 0).length)]
    set ca := match u 1 with | true :: _ => true | _ => false
    set ba := match (u 2).drop (u 0).length with | true :: _ => true | _ => false
    set bb := match (u 3).drop (u 0).length with | true :: _ => true | _ => false
    cases ca <;> cases ba <;> cases bb <;> rfl

theorem addBits_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => addBits (v 0) (v 1) (v 2)) := by
  have hloop : BitPoly (fun v : Fin 3 → List Bool => addLoopAux (v 1) (v 2) (v 0)) := by
    have h := BitPoly.fixedLoop 1 1
      (clock := fun v : Fin 3 → List Bool => v 0)
      (init := fun _ => [false])
      (step := fun u : Fin 5 → List Bool => addLoopStep (u 3) (u 4) (u 0) (u 1))
      (BitPoly.proj 0) (BitPoly.const [false])
      (BitPoly.comp4 addLoopStep_bitPoly (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 3) (BitPoly.proj 4))
      (fun c v => by
        have heq : fixedLoop
            (fun cs acc => addLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
            [false] c = addLoopAux (v 1) (v 2) c := by
          induction c with
          | nil => rfl
          | cons _ cs ih =>
            change addLoopStep (v 1) (v 2) cs (fixedLoop
              (fun cs acc => addLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
              [false] cs) = addLoopStep (v 1) (v 2) cs (addLoopAux (v 1) (v 2) cs)
            rw [ih]
        rw [heq, addLoopAux_length]; simp)
    exact h.of_eq fun v => by
      suffices ∀ c, fixedLoop
          (fun cs acc => addLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
          [false] c = addLoopAux (v 1) (v 2) c from this (v 0)
      intro c; induction c with
      | nil => rfl
      | cons _ cs ih =>
        change addLoopStep (v 1) (v 2) cs (fixedLoop
          (fun cs acc => addLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
          [false] cs) = addLoopStep (v 1) (v 2) cs (addLoopAux (v 1) (v 2) cs)
        rw [ih]
  have hcarry : BitPoly (fun v : Fin 3 → List Bool =>
      [match addLoopAux (v 1) (v 2) (v 0) with | true :: _ => true | _ => false]) :=
    (BitPoly.cond hloop (BitPoly.const [false]) (BitPoly.const [false]) (BitPoly.const [true])).of_eq fun v => by
      cases addLoopAux (v 1) (v 2) (v 0) with | nil => rfl | cons b _ => cases b <;> rfl
  exact (BitPoly.append (BitPoly.reverse (BitPoly.tail hloop)) hcarry).of_eq fun v => rfl

theorem BitPoly.addBits {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyArith.addBits (w v) (a v) (b v)) :=
  BitPoly.comp3 addBits_bitPoly3 hw ha hb

private def subLoopStep (a b cs acc : List Bool) : List Bool :=
  let borrow := match acc with | true :: _ => true | _ => false
  let bits := acc.tail
  let ba := match a.drop cs.length with | true :: _ => true | _ => false
  let bb := match b.drop cs.length with | true :: _ => true | _ => false
  let d := xor (xor ba bb) borrow
  let borrow' := ((!ba) && (bb || borrow)) || (bb && borrow)
  borrow' :: d :: bits

private def subLoopAux (a b : List Bool) : List Bool → List Bool
  | [] => [false]
  | _ :: cs => subLoopStep a b cs (subLoopAux a b cs)

/-- `w`-bit unsigned binary subtraction: returns `borrow :: diffBits` where `diffBits` has length `w.length`. -/
def subBitsWithBorrow (w a b : List Bool) : List Bool :=
  let res := subLoopAux a b w
  (match res with | true :: _ => true | _ => false) :: res.tail.reverse

/-- `w`-bit unsigned comparison `a < b`. -/
def ltBits (w a b : List Bool) : List Bool :=
  match subBitsWithBorrow w a b with
  | true :: _ => [true]
  | _ => []

/-- `w`-bit unsigned comparison `a ≤ b`. -/
def leBits (w a b : List Bool) : List Bool :=
  boolNot (ltBits w b a)

/-- `w`-bit unsigned saturating subtraction `a - b` (returns `0` if `a < b`). -/
def subBits (w a b : List Bool) : List Bool :=
  let res := subBitsWithBorrow w a b
  bitIf (match res with | true :: _ => [true] | _ => []) (replicateFalse w) res.tail

private lemma subLoopAux_length (a b w : List Bool) :
    (subLoopAux a b w).length = w.length + 1 := by
  induction w with
  | nil => rfl
  | cons _ ws ih => simp [subLoopAux, subLoopStep, ih]

private lemma subLoopAux_spec (a b w : List Bool) :
    binVal (subLoopAux a b w).tail.reverse + binVal (b.take w.length) =
    binVal (a.take w.length) +
      2 ^ w.length * (match subLoopAux a b w with | true :: _ => 1 | _ => 0) := by
  induction w with
  | nil => simp [subLoopAux, binVal]
  | cons _ ws ih =>
    simp only [subLoopAux, subLoopStep, List.tail_cons, List.reverse_cons, binVal_append,
      binVal_cons, binVal_nil, mul_zero, add_zero, List.length_reverse, List.length_cons]
    have hlen : (subLoopAux a b ws).tail.length = ws.length := by
      have := subLoopAux_length a b ws
      cases h : subLoopAux a b ws <;> simp_all
    rw [hlen, binVal_take_succ a ws.length, binVal_take_succ b ws.length]
    have hbr : (match subLoopAux a b ws with | true :: _ => 1 | _ => 0) =
        (match subLoopAux a b ws with | true :: _ => true | _ => false).toNat := by
      cases subLoopAux a b ws with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    have hba : (match a.drop ws.length with | true :: _ => 1 | _ => 0) =
        (match a.drop ws.length with | true :: _ => true | _ => false).toNat := by
      cases a.drop ws.length with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    have hbb : (match b.drop ws.length with | true :: _ => 1 | _ => 0) =
        (match b.drop ws.length with | true :: _ => true | _ => false).toNat := by
      cases b.drop ws.length with
      | nil => rfl
      | cons c _ => cases c <;> rfl
    rw [hbr] at ih
    rw [hba, hbb]
    generalize hbr_v : (match subLoopAux a b ws with | true :: _ => true | _ => false) = br at ih ⊢
    generalize hba_v : (match a.drop ws.length with | true :: _ => true | _ => false) = ba
    generalize hbb_v : (match b.drop ws.length with | true :: _ => true | _ => false) = bb
    rw [pow_succ']
    cases br <;> cases ba <;> cases bb <;> simp at ih ⊢ <;> omega

theorem ltBits_eq (w a b : List Bool) :
    ltBits w a b = if binVal (a.take w.length) < binVal (b.take w.length) then [true] else [] := by
  unfold ltBits subBitsWithBorrow
  have hspec := subLoopAux_spec a b w
  have hlen : (subLoopAux a b w).tail.reverse.length = w.length := by
    rw [List.length_reverse]
    have := subLoopAux_length a b w
    cases h : subLoopAux a b w <;> simp_all
  have hlt := binVal_lt_two_pow (subLoopAux a b w).tail.reverse
  rw [hlen] at hlt
  cases h : subLoopAux a b w with
  | nil =>
    have := subLoopAux_length a b w; rw [h] at this; simp at this
  | cons br rest =>
    rw [h] at hspec hlt
    cases br <;> simp only [List.tail_cons] at hspec hlt ⊢
    · have : ¬ binVal (a.take w.length) < binVal (b.take w.length) := by omega
      simp [this]
    · have : binVal (a.take w.length) < binVal (b.take w.length) := by omega
      simp [this]

theorem leBits_eq (w a b : List Bool) :
    leBits w a b = if binVal (a.take w.length) ≤ binVal (b.take w.length) then [true] else [] := by
  unfold leBits
  rw [ltBits_eq]
  by_cases h : binVal (a.take w.length) ≤ binVal (b.take w.length)
  · have : ¬ binVal (b.take w.length) < binVal (a.take w.length) := by omega
    simp [h, this, boolNot]
  · have : binVal (b.take w.length) < binVal (a.take w.length) := by omega
    simp [h, this, boolNot]

theorem subBits_val (w a b : List Bool) :
    binVal (subBits w a b) = binVal (a.take w.length) - binVal (b.take w.length) := by
  unfold subBits subBitsWithBorrow
  have hspec := subLoopAux_spec a b w
  have hlen : (subLoopAux a b w).tail.reverse.length = w.length := by
    rw [List.length_reverse]
    have := subLoopAux_length a b w
    cases h : subLoopAux a b w <;> simp_all
  have hlt := binVal_lt_two_pow (subLoopAux a b w).tail.reverse
  rw [hlen] at hlt
  cases h : subLoopAux a b w with
  | nil =>
    have := subLoopAux_length a b w; rw [h] at this; simp at this
  | cons br rest =>
    rw [h] at hspec hlt
    cases br <;> simp only [List.tail_cons] at hspec hlt ⊢
    · simp only [bitIf]
      omega
    · simp only [bitIf, replicateFalse, binVal_replicate_false]
      omega

theorem subBits_length (w a b : List Bool) : (subBits w a b).length = w.length := by
  unfold subBits subBitsWithBorrow
  have hlen : (subLoopAux a b w).tail.length = w.length := by
    have := subLoopAux_length a b w
    cases h : subLoopAux a b w <;> simp_all
  cases h : subLoopAux a b w with
  | nil =>
    have := subLoopAux_length a b w; rw [h] at this; simp at this
  | cons br rest =>
    rw [h] at hlen
    cases br
    · simp only [bitIf, List.tail_cons, List.length_reverse]
      exact hlen
    · simp [bitIf, replicateFalse]

private theorem subLoopStep_bitPoly :
    BitPoly (fun u : Fin 4 → List Bool => subLoopStep (u 2) (u 3) (u 0) (u 1)) := by
  have h_br : BitPoly (fun u : Fin 4 → List Bool =>
      match u 1 with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.proj 1) (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases u 1 with | nil => rfl | cons b _ => cases b <;> rfl
  have h_ba : BitPoly (fun u : Fin 4 → List Bool =>
      match (u 2).drop (u 0).length with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.drop (BitPoly.proj 0) (BitPoly.proj 2))
      (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases (u 2).drop (u 0).length with | nil => rfl | cons b _ => cases b <;> rfl
  have h_bb : BitPoly (fun u : Fin 4 → List Bool =>
      match (u 3).drop (u 0).length with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond (BitPoly.drop (BitPoly.proj 0) (BitPoly.proj 3))
      (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun u => by
      cases (u 3).drop (u 0).length with | nil => rfl | cons b _ => cases b <;> rfl
  let hxor := fun {f g : (Fin 4 → List Bool) → List Bool} (hf : BitPoly f) (hg : BitPoly g) =>
    BitPoly.boolOr (BitPoly.boolAnd hf (BitPoly.boolNot hg))
                   (BitPoly.boolAnd (BitPoly.boolNot hf) hg)
  have h_d := hxor (hxor h_ba h_bb) h_br
  have h_br' := BitPoly.boolOr
    (BitPoly.boolAnd (BitPoly.boolNot h_ba) (BitPoly.boolOr h_bb h_br))
    (BitPoly.boolAnd h_bb h_br)
  have h_tail : BitPoly (fun u : Fin 4 → List Bool => (u 1).tail) := BitPoly.tail (BitPoly.proj 1)
  have h_db := BitPoly.bitIf h_d (BitPoly.cons true h_tail) (BitPoly.cons false h_tail)
  have h_res := BitPoly.bitIf h_br' (BitPoly.cons true h_db) (BitPoly.cons false h_db)
  exact h_res.of_eq fun u => by
    unfold subLoopStep
    rw [headTrue_match_eq (u 1), headTrue_match_eq ((u 2).drop (u 0).length),
      headTrue_match_eq ((u 3).drop (u 0).length)]
    set br := match u 1 with | true :: _ => true | _ => false
    set ba := match (u 2).drop (u 0).length with | true :: _ => true | _ => false
    set bb := match (u 3).drop (u 0).length with | true :: _ => true | _ => false
    cases br <;> cases ba <;> cases bb <;> rfl

theorem subBitsWithBorrow_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => subBitsWithBorrow (v 0) (v 1) (v 2)) := by
  have hloop : BitPoly (fun v : Fin 3 → List Bool => subLoopAux (v 1) (v 2) (v 0)) := by
    have h := BitPoly.fixedLoop 1 1
      (clock := fun v : Fin 3 → List Bool => v 0)
      (init := fun _ => [false])
      (step := fun u : Fin 5 → List Bool => subLoopStep (u 3) (u 4) (u 0) (u 1))
      (BitPoly.proj 0) (BitPoly.const [false])
      (BitPoly.comp4 subLoopStep_bitPoly (BitPoly.proj 0) (BitPoly.proj 1) (BitPoly.proj 3) (BitPoly.proj 4))
      (fun c v => by
        have heq : fixedLoop
            (fun cs acc => subLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
              ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
            [false] c = subLoopAux (v 1) (v 2) c := by
          induction c with
          | nil => rfl
          | cons _ cs ih =>
            change subLoopStep (v 1) (v 2) cs (fixedLoop
              (fun cs acc => subLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
                ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
              [false] cs) = subLoopStep (v 1) (v 2) cs (subLoopAux (v 1) (v 2) cs)
            rw [ih]
        rw [heq, subLoopAux_length]; simp)
    exact h.of_eq fun v => by
      suffices ∀ c, fixedLoop
          (fun cs acc => subLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
          [false] c = subLoopAux (v 1) (v 2) c from this (v 0)
      intro c; induction c with
      | nil => rfl
      | cons _ cs ih =>
        change subLoopStep (v 1) (v 2) cs (fixedLoop
          (fun cs acc => subLoopStep ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 3)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 4)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 0)
            ((Fin.cons cs (Fin.cons acc v) : Fin 5 → List Bool) 1))
          [false] cs) = subLoopStep (v 1) (v 2) cs (subLoopAux (v 1) (v 2) cs)
        rw [ih]
  have hrev := BitPoly.reverse (BitPoly.tail hloop)
  exact (BitPoly.cond hloop (BitPoly.cons false hrev) (BitPoly.cons false hrev) (BitPoly.cons true hrev)).of_eq fun v => by
    unfold subBitsWithBorrow
    cases subLoopAux (v 1) (v 2) (v 0) with | nil => rfl | cons b _ => cases b <;> rfl

theorem BitPoly.ltBits {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyArith.ltBits (w v) (a v) (b v)) := by
  have hs : BitPoly (fun v => subBitsWithBorrow (w v) (a v) (b v)) :=
    (BitPoly.comp3 subBitsWithBorrow_bitPoly3 hw ha hb).of_eq fun _ => rfl
  exact (BitPoly.cond hs (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
    unfold BitPolyArith.ltBits
    cases subBitsWithBorrow (w v) (a v) (b v) with | nil => rfl | cons b _ => cases b <;> rfl

theorem BitPoly.leBits {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyArith.leBits (w v) (a v) (b v)) :=
  BitPoly.boolNot (BitPoly.ltBits hw hb ha)

theorem BitPoly.subBits {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyArith.subBits (w v) (a v) (b v)) := by
  have hs : BitPoly (fun v => subBitsWithBorrow (w v) (a v) (b v)) :=
    (BitPoly.comp3 subBitsWithBorrow_bitPoly3 hw ha hb).of_eq fun _ => rfl
  have hbr : BitPoly (fun v => match subBitsWithBorrow (w v) (a v) (b v) with | true :: _ => [true] | _ => []) :=
    (BitPoly.cond hs (BitPoly.const []) (BitPoly.const []) (BitPoly.const [true])).of_eq fun v => by
      cases subBitsWithBorrow (w v) (a v) (b v) with | nil => rfl | cons b _ => cases b <;> rfl
  exact BitPoly.bitIf hbr (BitPoly.replicateFalse hw) (BitPoly.tail hs)

/-! ## 4. Fixed-Width Multiplication (`mulBits`) -/

private def mulLoopAux (w2 a : List Bool) : List Bool → List Bool
  | [] => replicateFalse w2
  | b :: bs =>
    let acc := mulLoopAux w2 a bs
    let doubled := (false :: acc).take w2.length
    if b then (addBits w2 doubled a).take w2.length else doubled

/-- Fixed-width unsigned binary multiplication: given width `w` and `a, b` with lengths `≤ w.length`,
returns a `2 * w.length`-bit binary word with exact value `binVal a * binVal b`. -/
def mulBits (w a b : List Bool) : List Bool :=
  mulLoopAux (w ++ w) (padFalse (w ++ w) a) (padFalse w b)

private lemma mulLoopAux_length (w2 a bs : List Bool) :
    (mulLoopAux w2 a bs).length = w2.length := by
  induction bs with
  | nil => simp [mulLoopAux, replicateFalse]
  | cons b bs ih =>
    unfold mulLoopAux
    by_cases hb : b = true
    · subst hb; simp [List.length_take, addBits_length]
    · have hb' : b = false := by cases b <;> simp_all
      subst hb'; simp [List.length_take, ih]

private lemma mulLoopAux_val (w2 a bs : List Bool)
    (ha : a.length ≤ w2.length)
    (hfit : binVal a * binVal bs < 2 ^ w2.length) :
    binVal (mulLoopAux w2 a bs) = binVal a * binVal bs := by
  induction bs with
  | nil => simp [mulLoopAux, replicateFalse, binVal_replicate_false, binVal]
  | cons b bs ih =>
    have hfit_bs : binVal a * binVal bs < 2 ^ w2.length := by
      simp only [binVal] at hfit
      have : binVal bs ≤ b.toNat + 2 * binVal bs := by omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ this) hfit
    have ih' := ih hfit_bs
    have hlen_acc : (mulLoopAux w2 a bs).length = w2.length := mulLoopAux_length w2 a bs
    have hdouble_lt : 2 * binVal (mulLoopAux w2 a bs) < 2 ^ w2.length := by
      rw [ih']
      simp only [binVal] at hfit
      have : 2 * (binVal a * binVal bs) ≤ binVal a * (b.toNat + 2 * binVal bs) := by
        cases b <;> simp <;> nlinarith
      exact lt_of_le_of_lt this hfit
    have hdouble_val : binVal ((false :: mulLoopAux w2 a bs).take w2.length) =
        2 * binVal (mulLoopAux w2 a bs) := by
      have hfull : binVal (false :: mulLoopAux w2 a bs) = 2 * binVal (mulLoopAux w2 a bs) := by
        simp [binVal]
      have hsplit : false :: mulLoopAux w2 a bs =
          (false :: mulLoopAux w2 a bs).take w2.length ++ (false :: mulLoopAux w2 a bs).drop w2.length :=
        (List.take_append_drop w2.length _).symm
      have hval_split := congrArg binVal hsplit
      rw [binVal_append, List.length_take_of_le (by simp [hlen_acc])] at hval_split
      have hdrop0 : binVal ((false :: mulLoopAux w2 a bs).drop w2.length) = 0 := by
        by_contra hne
        have hge : 1 ≤ binVal ((false :: mulLoopAux w2 a bs).drop w2.length) := Nat.pos_of_ne_zero hne
        have : 2 ^ w2.length ≤ binVal (false :: mulLoopAux w2 a bs) := by nlinarith
        omega
      rw [hdrop0, mul_zero, add_zero] at hval_split
      omega
    unfold mulLoopAux
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, hdouble_val, ih', binVal, Bool.toNat_false, zero_add]
      ring
    · simp only [↓reduceIte]
      have hadd_val : binVal (addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a) =
          2 * (binVal a * binVal bs) + binVal a := by
        rw [addBits_val_of_le (by simp [List.length_take]) ha, hdouble_val, ih']
      have hadd_lt : binVal (addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a) < 2 ^ w2.length := by
        rw [hadd_val]; simp only [binVal, Bool.toNat_true] at hfit; nlinarith
      have hsplit := (List.take_append_drop w2.length
        (addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a)).symm
      have hval_split := congrArg binVal hsplit
      rw [binVal_append, List.length_take_of_le (by rw [addBits_length]; omega)] at hval_split
      have hdrop0 : binVal ((addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a).drop w2.length) = 0 := by
        by_contra hne
        have hge : 1 ≤ binVal ((addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a).drop w2.length) :=
          Nat.pos_of_ne_zero hne
        have : 2 ^ w2.length ≤ binVal (addBits w2 ((false :: mulLoopAux w2 a bs).take w2.length) a) := by nlinarith
        omega
      rw [hdrop0, mul_zero, add_zero] at hval_split
      rw [← hval_split, hadd_val]
      simp only [binVal, Bool.toNat_true]
      ring

theorem mulBits_val {w a b : List Bool} (ha : a.length ≤ w.length) (hb : b.length ≤ w.length) :
    binVal (mulBits w a b) = binVal a * binVal b := by
  unfold mulBits
  have h1 : binVal (padFalse (w ++ w) a) = binVal a :=
    padFalse_val_of_le (by simp; omega)
  have h2 : binVal (padFalse w b) = binVal b :=
    padFalse_val_of_le hb
  rw [mulLoopAux_val (w ++ w) (padFalse (w ++ w) a) (padFalse w b)
    (by rw [padFalse_length]) (by
      rw [h1, h2, List.length_append, pow_add]
      have ha' := lt_of_lt_of_le (binVal_lt_two_pow a) (Nat.pow_le_pow_right (by norm_num) ha)
      have hb' := lt_of_lt_of_le (binVal_lt_two_pow b) (Nat.pow_le_pow_right (by norm_num) hb)
      exact Nat.mul_lt_mul_of_lt_of_lt ha' hb')]
  rw [h1, h2]

theorem mulBits_length (w a b : List Bool) : (mulBits w a b).length = 2 * w.length := by
  unfold mulBits
  rw [mulLoopAux_length, List.length_append]
  omega

private lemma mulLoopAux_eq_recBits (c : List Bool) (v : Fin 2 → List Bool) :
    recBits
      (fun v : Fin 2 → List Bool => replicateFalse (v 0))
      (fun u : Fin 4 → List Bool => (false :: u 1).take (u 2).length)
      (fun u : Fin 4 → List Bool =>
        (addBits (u 2) ((false :: u 1).take (u 2).length) (u 3)).take (u 2).length)
      c v = mulLoopAux (v 0) (v 1) c := by
  induction c with
  | nil => rfl
  | cons b bs ih =>
    have h2 : (Fin.cons bs (Fin.cons (mulLoopAux (v 0) (v 1) bs) v) : Fin 4 → List Bool) 2 = v 0 := rfl
    have h3 : (Fin.cons bs (Fin.cons (mulLoopAux (v 0) (v 1) bs) v) : Fin 4 → List Bool) 3 = v 1 := rfl
    cases b <;> simp [recBits, mulLoopAux, ih, h2, h3]

private theorem mulLoopAux_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => mulLoopAux (v 0) (v 1) (v 2)) := by
  have hrec := BitPoly.boundedRec 1 1
    (base := fun v : Fin 2 → List Bool => replicateFalse (v 0))
    (step0 := fun u : Fin 4 → List Bool => (false :: u 1).take (u 2).length)
    (step1 := fun u : Fin 4 → List Bool =>
      (addBits (u 2) ((false :: u 1).take (u 2).length) (u 3)).take (u 2).length)
    (BitPoly.replicateFalse (BitPoly.proj 0))
    (BitPoly.take (BitPoly.proj 2) (BitPoly.cons false (BitPoly.proj 1)))
    (BitPoly.take (BitPoly.proj 2)
      (BitPoly.addBits (BitPoly.proj 2)
        (BitPoly.take (BitPoly.proj 2) (BitPoly.cons false (BitPoly.proj 1)))
        (BitPoly.proj 3)))
    (fun c v => by
      rw [mulLoopAux_eq_recBits, mulLoopAux_length]
      have h0 := length_le_tupleLen v 0
      simp; omega)
  exact (BitPoly.comp3 hrec (BitPoly.proj 2) (BitPoly.proj 0) (BitPoly.proj 1)).of_eq fun v => by
    rw [mulLoopAux_eq_recBits]
    rfl

theorem BitPoly.mulBits {m : ℕ} {w a b : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hb : BitPoly b) :
    BitPoly (fun v => BitPolyArith.mulBits (w v) (a v) (b v)) :=
  BitPoly.comp3 mulLoopAux_bitPoly3
    (BitPoly.append hw hw)
    (BitPoly.padFalse (BitPoly.append hw hw) ha)
    (BitPoly.padFalse hw hb)

/-! ## 5. Restoring Binary Long Division (`divBits`, `modBits`) -/

private def divLoopStep (w1 d : List Bool) (b : Bool) (st : List Bool) : List Bool :=
  let rem := unpackFst st
  let quot := unpackSnd st
  let rem' := (b :: rem).take w1.length
  let ge := leBits w1 d rem'
  let newRem := bitIf ge (subBits w1 rem' d) rem'
  let newQuot := bitIf ge (true :: quot) (false :: quot)
  packPair newRem newQuot

private def divLoopAux (w1 d : List Bool) : List Bool → List Bool
  | [] => packPair (replicateFalse w1) []
  | b :: bs => divLoopStep w1 d b (divLoopAux w1 d bs)

/-- Fixed-width unsigned integer quotient `a / d` for `w`-bit `a` and `d` (`d > 0`). -/
def divBits (w a d : List Bool) : List Bool :=
  unpackSnd (divLoopAux (true :: w) (padFalse (true :: w) d) (padFalse w a))

/-- Fixed-width unsigned integer remainder `a % d` for `w`-bit `a` and `d` (`d > 0`). -/
def modBits (w a d : List Bool) : List Bool :=
  (unpackFst (divLoopAux (true :: w) (padFalse (true :: w) d) (padFalse w a))).take w.length

private lemma divLoopAux_lengths (w1 d a : List Bool) :
    (unpackFst (divLoopAux w1 d a)).length = w1.length ∧
    (unpackSnd (divLoopAux w1 d a)).length = a.length := by
  induction a with
  | nil =>
    simp [divLoopAux, unpackFst_packPair, unpackSnd_packPair, replicateFalse]
  | cons b bs ih =>
    rcases ih with ⟨h1, h2⟩
    simp only [divLoopAux, divLoopStep, unpackFst_packPair, unpackSnd_packPair, List.length_cons]
    set ge := leBits w1 d ((b :: unpackFst (divLoopAux w1 d bs)).take w1.length)
    cases ge with
    | nil => simp [bitIf, List.length_take, h1, h2]
    | cons g gs =>
      cases g
      · simp [bitIf, List.length_take, h1, h2]
      · simp [bitIf, subBits_length, h2]

private lemma divLoopAux_length (w1 d a : List Bool) :
    (divLoopAux w1 d a).length = 2 * w1.length + 1 + a.length := by
  have h12 := divLoopAux_lengths w1 d a
  cases a with
  | nil =>
    simp [divLoopAux, packPair_length, replicateFalse]
  | cons b bs =>
    simp only [divLoopAux, divLoopStep, packPair_length]
    have h1 : (unpackFst (divLoopAux w1 d (b :: bs))).length = w1.length := h12.1
    have h2 : (unpackSnd (divLoopAux w1 d (b :: bs))).length = (b :: bs).length := h12.2
    simp only [divLoopAux, divLoopStep, unpackFst_packPair, unpackSnd_packPair] at h1 h2
    omega

private lemma divLoopAux_spec (w1 d a : List Bool)
    (hd_len : d.length ≤ w1.length)
    (hd_pos : 0 < binVal d) (hd_lt : binVal d < 2 ^ (w1.length - 1)) (hw1 : 1 ≤ w1.length) :
    binVal (unpackFst (divLoopAux w1 d a)) < binVal d ∧
    binVal a = binVal (unpackSnd (divLoopAux w1 d a)) * binVal d +
               binVal (unpackFst (divLoopAux w1 d a)) := by
  induction a with
  | nil =>
    simp [divLoopAux, unpackFst_packPair, unpackSnd_packPair, replicateFalse,
      binVal_replicate_false, binVal, hd_pos]
  | cons b bs ih =>
    rcases ih with ⟨hrem_lt, hdiv_eq⟩
    have hrem_len : (unpackFst (divLoopAux w1 d bs)).length = w1.length :=
      (divLoopAux_lengths w1 d bs).1
    simp only [divLoopAux, divLoopStep, unpackFst_packPair, unpackSnd_packPair]
    set rem := unpackFst (divLoopAux w1 d bs)
    set quot := unpackSnd (divLoopAux w1 d bs)
    set rem' := (b :: rem).take w1.length
    have hrem'_lt : b.toNat + 2 * binVal rem < 2 ^ w1.length := by
      have h1 : binVal rem < 2 ^ (w1.length - 1) := lt_trans hrem_lt hd_lt
      have h2 : 2 ^ w1.length = 2 * 2 ^ (w1.length - 1) := by
        cases hw : w1.length with
        | zero => omega
        | succ k => simp [pow_succ']
      cases b <;> simp <;> omega
    have hrem'_val : binVal rem' = b.toNat + 2 * binVal rem := by
      have hfull : binVal (b :: rem) = b.toNat + 2 * binVal rem := rfl
      have hsplit := (List.take_append_drop w1.length (b :: rem)).symm
      have hval_split := congrArg binVal hsplit
      rw [binVal_append, List.length_take_of_le (by simp [hrem_len])] at hval_split
      have hdrop0 : binVal ((b :: rem).drop w1.length) = 0 := by
        by_contra hne
        have hge : 1 ≤ binVal ((b :: rem).drop w1.length) := Nat.pos_of_ne_zero hne
        have : 2 ^ w1.length ≤ binVal (b :: rem) := by nlinarith
        omega
      rw [hdrop0, mul_zero, add_zero] at hval_split
      exact hval_split.symm.trans hfull
    have hrem'_len : rem'.length = w1.length := by
      simp [rem', List.length_take, hrem_len]
    have hge_eq : leBits w1 d rem' = if binVal d ≤ binVal rem' then [true] else [] := by
      rw [leBits_eq, List.take_of_length_le hd_len, List.take_of_length_le (le_of_eq hrem'_len)]
    rw [hge_eq]
    by_cases hge : binVal d ≤ binVal rem'
    · simp only [hge, ↓reduceIte, bitIf]
      have hsub : binVal (subBits w1 rem' d) = binVal rem' - binVal d := by
        rw [subBits_val, List.take_of_length_le (le_of_eq hrem'_len), List.take_of_length_le hd_len]
      rw [hsub]
      constructor
      · have : b.toNat ≤ 1 := by cases b <;> simp
        omega
      · simp only [binVal, Bool.toNat_true]
        have hmul : (1 + 2 * binVal quot) * binVal d = binVal d + 2 * (binVal quot * binVal d) := by ring
        rw [hmul]; omega
    · simp only [hge, ↓reduceIte, bitIf]
      constructor
      · omega
      · simp only [binVal, Bool.toNat_false, zero_add]
        have hmul : (2 * binVal quot) * binVal d = 2 * (binVal quot * binVal d) := by ring
        rw [hmul]; omega

theorem divBits_val {w a d : List Bool}
    (ha : a.length ≤ w.length) (hd : d.length ≤ w.length) (hd_pos : 0 < binVal d) :
    binVal (divBits w a d) = binVal a / binVal d := by
  unfold divBits
  have h1 : binVal (padFalse (true :: w) d) = binVal d :=
    padFalse_val_of_le (by simp; omega)
  have h2 : binVal (padFalse w a) = binVal a := padFalse_val_of_le ha
  have hd_lt : binVal (padFalse (true :: w) d) < 2 ^ ((true :: w).length - 1) := by
    rw [h1]; simp only [List.length_cons, Nat.add_sub_cancel]
    exact lt_of_lt_of_le (binVal_lt_two_pow d) (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨hrem_lt, hdiv_eq⟩ := divLoopAux_spec (true :: w) (padFalse (true :: w) d) (padFalse w a)
    (by rw [padFalse_length]) (by rw [h1]; exact hd_pos) hd_lt (by simp)
  rw [h1] at hrem_lt hdiv_eq
  rw [h2] at hdiv_eq
  have hq : binVal a / binVal d =
      (binVal (unpackSnd (divLoopAux (true :: w) (padFalse (true :: w) d) (padFalse w a))) * binVal d +
       binVal (unpackFst (divLoopAux (true :: w) (padFalse (true :: w) d) (padFalse w a)))) / binVal d :=
    congrArg (· / binVal d) hdiv_eq
  rw [Nat.mul_comm _ (binVal d), Nat.mul_add_div hd_pos, Nat.div_eq_of_lt hrem_lt, add_zero] at hq
  exact hq.symm

theorem divBits_length (w a d : List Bool) : (divBits w a d).length = w.length := by
  unfold divBits
  rw [(divLoopAux_lengths _ _ _).2, padFalse_length]

private theorem divLoopStep_bitPoly (b : Bool) :
    BitPoly (fun u : Fin 3 → List Bool => divLoopStep (u 0) (u 1) b (u 2)) := by
  have hrem : BitPoly (fun u : Fin 3 → List Bool => unpackFst (u 2)) :=
    BitPoly.unpackFst (BitPoly.proj (m := 3) 2)
  have hquot : BitPoly (fun u : Fin 3 → List Bool => unpackSnd (u 2)) :=
    BitPoly.unpackSnd (BitPoly.proj (m := 3) 2)
  have hrem' := BitPoly.take (BitPoly.proj (m := 3) 0) (BitPoly.cons b hrem)
  have hge := BitPoly.leBits (BitPoly.proj (m := 3) 0) (BitPoly.proj (m := 3) 1) hrem'
  have hnewRem := BitPoly.bitIf hge (BitPoly.subBits (BitPoly.proj (m := 3) 0) hrem' (BitPoly.proj (m := 3) 1)) hrem'
  have hnewQuot := BitPoly.bitIf hge (BitPoly.cons true hquot) (BitPoly.cons false hquot)
  exact (BitPoly.packPair hnewRem hnewQuot).of_eq fun u => rfl

private lemma divLoopAux_eq_recBits (c : List Bool) (v : Fin 2 → List Bool) :
    recBits
      (fun v : Fin 2 → List Bool => packPair (replicateFalse (v 0)) [])
      (fun u : Fin 4 → List Bool => divLoopStep (u 2) (u 3) false (u 1))
      (fun u : Fin 4 → List Bool => divLoopStep (u 2) (u 3) true (u 1))
      c v = divLoopAux (v 0) (v 1) c := by
  induction c with
  | nil => rfl
  | cons b bs ih =>
    have h2 : (Fin.cons bs (Fin.cons (divLoopAux (v 0) (v 1) bs) v) : Fin 4 → List Bool) 2 = v 0 := rfl
    have h3 : (Fin.cons bs (Fin.cons (divLoopAux (v 0) (v 1) bs) v) : Fin 4 → List Bool) 3 = v 1 := rfl
    cases b <;> simp [recBits, divLoopAux, ih, h2, h3]

private theorem divLoopAux_bitPoly3 :
    BitPoly (fun v : Fin 3 → List Bool => divLoopAux (v 0) (v 1) (v 2)) := by
  have hrec := BitPoly.boundedRec 2 1
    (base := fun v : Fin 2 → List Bool => packPair (replicateFalse (v 0)) [])
    (step0 := fun u : Fin 4 → List Bool => divLoopStep (u 2) (u 3) false (u 1))
    (step1 := fun u : Fin 4 → List Bool => divLoopStep (u 2) (u 3) true (u 1))
    (BitPoly.packPair (BitPoly.replicateFalse (BitPoly.proj 0)) (BitPoly.const []))
    (BitPoly.comp3 (divLoopStep_bitPoly false) (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 1))
    (BitPoly.comp3 (divLoopStep_bitPoly true) (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 1))
    (fun c v => by
      rw [divLoopAux_eq_recBits, divLoopAux_length]
      have h0 := length_le_tupleLen v 0
      simp; omega)
  exact (BitPoly.comp3 hrec (BitPoly.proj 2) (BitPoly.proj 0) (BitPoly.proj 1)).of_eq fun v => by
    rw [divLoopAux_eq_recBits]
    rfl

theorem BitPoly.divBits {m : ℕ} {w a d : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hd : BitPoly d) :
    BitPoly (fun v => BitPolyArith.divBits (w v) (a v) (d v)) :=
  BitPoly.unpackSnd (BitPoly.comp3 divLoopAux_bitPoly3
    (BitPoly.cons true hw)
    (BitPoly.padFalse (BitPoly.cons true hw) hd)
    (BitPoly.padFalse hw ha))

theorem BitPoly.modBits {m : ℕ} {w a d : (Fin m → List Bool) → List Bool}
    (hw : BitPoly w) (ha : BitPoly a) (hd : BitPoly d) :
    BitPoly (fun v => BitPolyArith.modBits (w v) (a v) (d v)) :=
  BitPoly.take hw (BitPoly.unpackFst (BitPoly.comp3 divLoopAux_bitPoly3
    (BitPoly.cons true hw)
    (BitPoly.padFalse (BitPoly.cons true hw) hd)
    (BitPoly.padFalse hw ha)))

/-! ## 6. Exact Prefix-Free Codecs Matching `ExplicitEncoding.encodeNat` -/

/-- Strip leading `false` bits (in `BitPoly`). -/
def dropLeadingFalse : List Bool → List Bool
  | [] => []
  | false :: bs => dropLeadingFalse bs
  | true :: bs => true :: bs

theorem dropLeadingFalse_length_le (bs : List Bool) : (dropLeadingFalse bs).length ≤ bs.length := by
  induction bs with
  | nil => simp [dropLeadingFalse]
  | cons b bs ih => cases b <;> (simp [dropLeadingFalse]; try omega)

theorem dropLeadingFalse_bitPoly1 : BitPoly (fun v : Fin 1 → List Bool => dropLeadingFalse (v 0)) := by
  have hrec := BitPoly.boundedRec 1 1
    (base := fun _ : Fin 0 → List Bool => [])
    (step0 := fun u : Fin 2 → List Bool => u 1)
    (step1 := fun u : Fin 2 → List Bool => true :: u 0)
    (BitPoly.const []) (BitPoly.proj 1) (BitPoly.cons true (BitPoly.proj 0))
    (fun c v => by
      have heq : recBits (fun _ : Fin 0 → List Bool => [])
          (fun u : Fin 2 → List Bool => u 1)
          (fun u : Fin 2 → List Bool => true :: u 0) c v = dropLeadingFalse c := by
        induction c with
        | nil => rfl
        | cons b bs ih => cases b <;> simp [recBits, dropLeadingFalse, ih]
      rw [heq]
      have := dropLeadingFalse_length_le c
      simp; omega)
  exact hrec.of_eq fun v => by
    suffices ∀ c, recBits (fun _ : Fin 0 → List Bool => [])
        (fun u : Fin 2 → List Bool => u 1)
        (fun u : Fin 2 → List Bool => true :: u 0) c (Fin.tail v) = dropLeadingFalse c from
      this (v 0)
    intro c; induction c with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [recBits, dropLeadingFalse, ih]

/-- Strip trailing `false` bits from a little-endian binary word so it equals `natToBin (binVal bs)`. -/
def stripTrailingFalse (bs : List Bool) : List Bool :=
  (dropLeadingFalse bs.reverse).reverse

theorem BitPoly.stripTrailingFalse {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyArith.stripTrailingFalse (f v)) :=
  BitPoly.reverse (BitPoly.comp1 dropLeadingFalse_bitPoly1 (BitPoly.reverse hf))

private lemma stripTrailingFalse_cons (b : Bool) (bs : List Bool) :
    stripTrailingFalse (b :: bs) =
      if stripTrailingFalse bs = [] ∧ b = false then [] else b :: stripTrailingFalse bs := by
  unfold stripTrailingFalse
  simp only [List.reverse_cons]
  have hdrop : ∀ xs : List Bool, dropLeadingFalse (xs ++ [b]) =
      if dropLeadingFalse xs = [] then (if b then [true] else []) else dropLeadingFalse xs ++ [b] := by
    intro xs
    induction xs with
    | nil => cases b <;> simp [dropLeadingFalse]
    | cons x xs ih =>
      cases x
      · simp only [List.cons_append, dropLeadingFalse]; exact ih
      · simp [dropLeadingFalse]
  rw [hdrop bs.reverse]
  by_cases h : dropLeadingFalse bs.reverse = []
  · simp only [h, ↓reduceIte, List.reverse_nil, true_and]
    cases b <;> simp
  · have hrev : (dropLeadingFalse bs.reverse).reverse ≠ [] := by
      intro hc; exact h (by simpa using congrArg List.reverse hc)
    simp [h, hrev]

theorem stripTrailingFalse_eq_natToBin (bs : List Bool) :
    stripTrailingFalse bs = natToBin (binVal bs) := by
  induction bs with
  | nil => simp [stripTrailingFalse, dropLeadingFalse, natToBin, binVal]
  | cons b bs ih =>
    rw [stripTrailingFalse_cons, ih, binVal_cons]
    by_cases h0 : binVal bs = 0
    · rw [h0, natToBin]
      cases b <;> simp [natToBin]
    · have hne : natToBin (binVal bs) ≠ [] := by
        cases h : binVal bs with
        | zero => omega
        | succ m => rw [natToBin]; simp
      simp only [hne, false_and, ↓reduceIte]
      have hpos : 0 < b.toNat + 2 * binVal bs := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hk' : b.toNat + 2 * binVal bs = k + 1 := hk
      rw [hk', natToBin]
      have hdiv : (k + 1) / 2 = binVal bs := by
        rw [← hk']; cases b <;> (simp; try omega)
      have hmod : ((k + 1) % 2 == 1) = b := by
        rw [← hk']; cases b <;> (simp; try omega)
      rw [hdiv, hmod]

/-- Encode a little-endian binary word `bs` into `ExplicitEncoding.encodeNat (binVal bs)`. -/
def encodeNatFromBinAux : List Bool → List Bool
  | [] => []
  | b :: bs => false :: b :: encodeNatFromBinAux bs

def encodeNatFromBin (bs : List Bool) : List Bool :=
  encodeNatFromBinAux (stripTrailingFalse bs) ++ [true, true]

private lemma encodeNatFromBinAux_natToBin (n : ℕ) :
    encodeNatFromBinAux (natToBin n) = EntropyGames.encodeNatBits n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [natToBin, encodeNatFromBinAux, EntropyGames.encodeNatBits]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      rw [natToBin, EntropyGames.encodeNatBits, encodeNatFromBinAux, ih ((m + 1) / 2) hlt]

theorem encodeNatFromBin_eq (bs : List Bool) :
    encodeNatFromBin bs = EntropyGames.encodeNat (binVal bs) := by
  unfold encodeNatFromBin EntropyGames.encodeNat
  rw [stripTrailingFalse_eq_natToBin, encodeNatFromBinAux_natToBin]

theorem encodeNatFromBinAux_bitPoly1 :
    BitPoly (fun v : Fin 1 → List Bool => encodeNatFromBinAux (v 0)) := by
  have hrec := BitPoly.boundedRec 2 1
    (base := fun _ : Fin 0 → List Bool => [])
    (step0 := fun u : Fin 2 → List Bool => false :: false :: u 1)
    (step1 := fun u : Fin 2 → List Bool => false :: true :: u 1)
    (BitPoly.const [])
    (BitPoly.cons false (BitPoly.cons false (BitPoly.proj 1)))
    (BitPoly.cons false (BitPoly.cons true (BitPoly.proj 1)))
    (fun c v => by
      have heq : recBits (fun _ : Fin 0 → List Bool => [])
          (fun u : Fin 2 → List Bool => false :: false :: u 1)
          (fun u : Fin 2 → List Bool => false :: true :: u 1) c v = encodeNatFromBinAux c := by
        induction c with
        | nil => rfl
        | cons b bs ih => cases b <;> simp [recBits, encodeNatFromBinAux, ih]
      have hlen : ∀ l, (encodeNatFromBinAux l).length = 2 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons _ ls ih => simp [encodeNatFromBinAux, ih]; omega
      rw [heq, hlen]; simp; omega)
  exact hrec.of_eq fun v => by
    suffices ∀ c, recBits (fun _ : Fin 0 → List Bool => [])
        (fun u : Fin 2 → List Bool => false :: false :: u 1)
        (fun u : Fin 2 → List Bool => false :: true :: u 1) c (Fin.tail v) = encodeNatFromBinAux c from
      this (v 0)
    intro c; induction c with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [recBits, encodeNatFromBinAux, ih]

theorem BitPoly.encodeNatFromBin {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyArith.encodeNatFromBin (f v)) :=
  BitPoly.append (BitPoly.comp1 encodeNatFromBinAux_bitPoly1 (BitPoly.stripTrailingFalse hf))
    (BitPoly.const [true, true])

/-- Prefix-free decoder for `ExplicitEncoding.encodeNat` in `BitPoly`. -/
private def decodePrefixNatStep (b : Bool) (tail acc : List Bool) : List Bool :=
  let resTail := unpackFst acc
  let resTail2 := unpackSnd acc
  let resHere :=
    match b, tail with
    | true, true :: rest2 => packPair [] rest2
    | false, b1 :: _ => packPair (b1 :: unpackFst resTail2) (unpackSnd resTail2)
    | _, _ => packPair [] []
  packPair resHere resTail

private def decodePrefixNatAux : List Bool → List Bool
  | [] => packPair (packPair [] []) (packPair [] [])
  | b :: tail => decodePrefixNatStep b tail (decodePrefixNatAux tail)

/-- Decode the leading `ExplicitEncoding.encodeNat k` from `xs`:
returns `packPair (natToBin k) rest` when `xs = encodeNat k ++ rest`. -/
def decodePrefixNat (xs : List Bool) : List Bool :=
  unpackFst (decodePrefixNatAux xs)

def decodePrefixNatVal (xs : List Bool) : List Bool :=
  unpackFst (decodePrefixNat xs)

def decodePrefixNatRest (xs : List Bool) : List Bool :=
  unpackSnd (decodePrefixNat xs)

private lemma decodePrefixNatAux_inv (xs : List Bool) :
    (unpackFst (unpackFst (decodePrefixNatAux xs))).length ≤ xs.length ∧
    (unpackSnd (unpackFst (decodePrefixNatAux xs))).length ≤ xs.length ∧
    (unpackFst (unpackSnd (decodePrefixNatAux xs))).length ≤ xs.length ∧
    (unpackSnd (unpackSnd (decodePrefixNatAux xs))).length ≤ xs.length := by
  induction xs with
  | nil => simp [decodePrefixNatAux, unpackFst_packPair, unpackSnd_packPair]
  | cons b tail ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    simp only [decodePrefixNatAux, decodePrefixNatStep, unpackFst_packPair, unpackSnd_packPair,
      List.length_cons]
    refine ⟨?_, ?_, by omega, by omega⟩
    · cases b <;> cases tail with
      | nil => simp [unpackFst_packPair]
      | cons b1 rest2 => cases b1 <;> simp [unpackFst_packPair] <;> omega
    · cases b <;> cases tail with
      | nil => simp [unpackSnd_packPair]
      | cons b1 rest2 =>
        simp only [List.length_cons] at h4
        cases b1 <;> simp [unpackSnd_packPair] <;> omega

private lemma decodePrefixNatAux_length_le (xs : List Bool) :
    (decodePrefixNatAux xs).length ≤ 10 * (xs.length + 1) := by
  have h := decodePrefixNatAux_inv xs
  have hp : ∀ a b, (packPair a b).length = 2 * a.length + 1 + b.length := fun a b =>
    packPair_length a b
  cases xs with
  | nil => simp [decodePrefixNatAux, hp]
  | cons b tail =>
    have h1 := h.1
    have h2 := h.2.1
    have h3 := h.2.2.1
    have h4 := h.2.2.2
    have houter : decodePrefixNatAux (b :: tail) =
        packPair (unpackFst (decodePrefixNatAux (b :: tail)))
                 (unpackSnd (decodePrefixNatAux (b :: tail))) := by
      simp [decodePrefixNatAux, decodePrefixNatStep, unpackFst_packPair, unpackSnd_packPair]
    have hfst_is_pair : ∃ u v, unpackFst (decodePrefixNatAux (b :: tail)) = packPair u v := by
      simp only [decodePrefixNatAux, decodePrefixNatStep, unpackFst_packPair]
      cases b <;> cases tail with
      | nil => exact ⟨_, _, rfl⟩
      | cons b1 rest2 => cases b1 <;> exact ⟨_, _, rfl⟩
    have hsnd_is_pair : ∃ u v, unpackSnd (decodePrefixNatAux (b :: tail)) = packPair u v := by
      simp only [decodePrefixNatAux, decodePrefixNatStep, unpackSnd_packPair]
      cases tail with
      | nil => simp only [decodePrefixNatAux, unpackFst_packPair]; exact ⟨_, _, rfl⟩
      | cons b' t' =>
        simp only [decodePrefixNatAux, decodePrefixNatStep, unpackFst_packPair]
        cases b' <;> cases t' with
        | nil => exact ⟨_, _, rfl⟩
        | cons b2 rest3 => cases b2 <;> exact ⟨_, _, rfl⟩
    rcases hfst_is_pair with ⟨u1, v1, hf⟩
    rcases hsnd_is_pair with ⟨u2, v2, hs⟩
    rw [houter, hf, hs]
    rw [hf, unpackFst_packPair] at h1
    rw [hf, unpackSnd_packPair] at h2
    rw [hs, unpackFst_packPair] at h3
    rw [hs, unpackSnd_packPair] at h4
    simp only [hp, List.length_cons] at *
    omega

private lemma decodePrefixNatAux_encodeNatBits_append (k : ℕ) (rest : List Bool) :
    unpackFst (decodePrefixNatAux (EntropyGames.encodeNatBits k ++ [true, true] ++ rest)) =
      packPair (natToBin k) rest := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [EntropyGames.encodeNatBits, natToBin, decodePrefixNatAux, decodePrefixNatStep,
        unpackFst_packPair]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      rw [EntropyGames.encodeNatBits, natToBin]
      simp only [List.cons_append, decodePrefixNatAux, decodePrefixNatStep,
        unpackFst_packPair, unpackSnd_packPair]
      rw [ih ((m + 1) / 2) hlt, unpackFst_packPair, unpackSnd_packPair]

theorem decodePrefixNat_encodeNat_append (k : ℕ) (rest : List Bool) :
    decodePrefixNat (EntropyGames.encodeNat k ++ rest) = packPair (natToBin k) rest := by
  unfold decodePrefixNat EntropyGames.encodeNat
  simpa [List.append_assoc] using decodePrefixNatAux_encodeNatBits_append k rest

theorem decodePrefixNatVal_encodeNat_append (k : ℕ) (rest : List Bool) :
    decodePrefixNatVal (EntropyGames.encodeNat k ++ rest) = natToBin k := by
  simp [decodePrefixNatVal, decodePrefixNat_encodeNat_append, unpackFst_packPair]

theorem decodePrefixNatRest_encodeNat_append (k : ℕ) (rest : List Bool) :
    decodePrefixNatRest (EntropyGames.encodeNat k ++ rest) = rest := by
  simp [decodePrefixNatRest, decodePrefixNat_encodeNat_append, unpackSnd_packPair]

private theorem decodePrefixNatStep_bitPoly (b : Bool) :
    BitPoly (fun u : Fin 2 → List Bool => decodePrefixNatStep b (u 0) (u 1)) := by
  have hresTail : BitPoly (fun u : Fin 2 → List Bool => unpackFst (u 1)) :=
    BitPoly.unpackFst (BitPoly.proj (m := 2) 1)
  have hresTail2 : BitPoly (fun u : Fin 2 → List Bool => unpackSnd (u 1)) :=
    BitPoly.unpackSnd (BitPoly.proj (m := 2) 1)
  have hresHere : BitPoly (fun u : Fin 2 → List Bool =>
      match b, u 0 with
      | true, true :: rest2 => packPair [] rest2
      | false, b1 :: _ => packPair (b1 :: unpackFst (unpackSnd (u 1))) (unpackSnd (unpackSnd (u 1)))
      | _, _ => packPair [] []) := by
    cases b
    · exact (BitPoly.cond (BitPoly.proj (m := 2) 0)
        (BitPoly.const (packPair [] []))
        (BitPoly.packPair (BitPoly.cons false (BitPoly.unpackFst hresTail2)) (BitPoly.unpackSnd hresTail2))
        (BitPoly.packPair (BitPoly.cons true (BitPoly.unpackFst hresTail2)) (BitPoly.unpackSnd hresTail2))).of_eq fun u => by
        cases u 0 with | nil => rfl | cons b1 _ => cases b1 <;> rfl
    · exact (BitPoly.cond (BitPoly.proj (m := 2) 0)
        (BitPoly.const (packPair [] []))
        (BitPoly.const (packPair [] []))
        (BitPoly.packPair (BitPoly.const []) (BitPoly.tail (BitPoly.proj (m := 2) 0)))).of_eq fun u => by
        cases u 0 with | nil => rfl | cons b1 _ => cases b1 <;> rfl
  exact (BitPoly.packPair hresHere hresTail).of_eq fun u => rfl

theorem decodePrefixNat_bitPoly1 :
    BitPoly (fun v : Fin 1 → List Bool => decodePrefixNat (v 0)) := by
  have hrec := BitPoly.boundedRec 10 1
    (base := fun _ : Fin 0 → List Bool => packPair (packPair [] []) (packPair [] []))
    (step0 := fun u : Fin 2 → List Bool => decodePrefixNatStep false (u 0) (u 1))
    (step1 := fun u : Fin 2 → List Bool => decodePrefixNatStep true (u 0) (u 1))
    (BitPoly.const _)
    (decodePrefixNatStep_bitPoly false)
    (decodePrefixNatStep_bitPoly true)
    (fun c v => by
      have heq : recBits
          (fun _ : Fin 0 → List Bool => packPair (packPair [] []) (packPair [] []))
          (fun u : Fin 2 → List Bool => decodePrefixNatStep false (u 0) (u 1))
          (fun u : Fin 2 → List Bool => decodePrefixNatStep true (u 0) (u 1))
          c v = decodePrefixNatAux c := by
        induction c with
        | nil => rfl
        | cons b bs ih => cases b <;> simp [recBits, decodePrefixNatAux, ih]
      rw [heq]
      have := decodePrefixNatAux_length_le c
      simp; omega)
  exact (BitPoly.unpackFst hrec).of_eq fun v => by
    unfold decodePrefixNat
    congr 1
    suffices ∀ c, recBits
        (fun _ : Fin 0 → List Bool => packPair (packPair [] []) (packPair [] []))
        (fun u : Fin 2 → List Bool => decodePrefixNatStep false (u 0) (u 1))
        (fun u : Fin 2 → List Bool => decodePrefixNatStep true (u 0) (u 1))
        c (Fin.tail v) = decodePrefixNatAux c from this (v 0)
    intro c; induction c with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [recBits, decodePrefixNatAux, ih]

theorem BitPoly.decodePrefixNatVal {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyArith.decodePrefixNatVal (f v)) :=
  BitPoly.unpackFst (BitPoly.comp1 decodePrefixNat_bitPoly1 hf)

theorem BitPoly.decodePrefixNatRest {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    BitPoly (fun v => BitPolyArith.decodePrefixNatRest (f v)) :=
  BitPoly.unpackSnd (BitPoly.comp1 decodePrefixNat_bitPoly1 hf)

theorem decodePrefixNatVal_length_le (xs : List Bool) :
    (decodePrefixNatVal xs).length ≤ xs.length :=
  (decodePrefixNatAux_inv xs).1

theorem decodePrefixNatRest_length_le (xs : List Bool) :
    (decodePrefixNatRest xs).length ≤ xs.length :=
  (decodePrefixNatAux_inv xs).2.1

end BitPolyArith
end EntropyGames.TM2
