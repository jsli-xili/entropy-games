import EntropyGames.TM2.BitPolyFearnleyCells

/-!
# BitPoly Dense `ZPoly`, Exact `sumDBM60Bits`, `dbmCardBits` & `dbmSumCoordBits` (`BitPolyFearnleySum`)

Compiles `sumDBM60` for `k ≤ 5` into `BitPoly` using a fixed-size dense monomial basis
`monoList k d` of all exponent tuples `e : Fin k → ℕ` with `∑ i, e i ≤ d` (sizes 1, 6, 15,
20, 15, 6 along the elimination chain `k = 5 → 0`). Every polynomial operation is a fixed
finite fold with zero `clampedLoop`s and zero rational denominators, yielding `BitPoly`
compilers for:
- `intFloorDivPosBits`: exact floor division `a / d` (`Int.ediv`) for `a : ℤ`, `0 < d : ℕ`
- `dSumDBM60Bits k d` (`k + d ≤ 6`)
- `dbmCardBits k` (`k ≤ 6`): exact integer cardinality `|M.toFinset|`
- `dbmSumCoordBits k i` (`k ≤ 5`): exact integer coordinate sum `∑ z ∈ M.toFinset, z i`
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleySum

open BitPolyAlgebra BitPolyArith BitPolyFearnleyPrim BitPolyFearnleyDBM BitPolyFearnleyCells
open EntropyGames.Fearnley
open scoped BigOperators

set_option autoImplicit false

/-! ## 0. Exact Floor Division `intFloorDivPosBits` (`Int.ediv` by positive `d : ℕ`) -/

/-- Exact floor division `a / d` (`Int.ediv a (d : ℤ)`) for `a : ℤ` and positive `d : ℕ`
encoded as `natToBin d`. Uses `a.natAbs % d = 0 ↔ a.natAbs ≤ (a.natAbs / d) * d`. -/
def intFloorDivPosBits (x d_bin : List Bool) : List Bool :=
  let w := x ++ d_bin
  let q := divBits w x.tail d_bin
  let prod := mulBits w q d_bin
  let rZero := leBits (w ++ w) x.tail prod
  let sx := headTrue x
  let qPlus1 := addBits (q ++ [true]) q [true]
  let negMag := bitIf rZero q qPlus1
  bitIf sx (normIntBits (true :: negMag)) (normIntBits (false :: q))

theorem BitPoly.intFloorDivPosBits {m : ℕ} {x d_bin : (Fin m → List Bool) → List Bool}
    (hx : BitPoly x) (hd : BitPoly d_bin) :
    BitPoly (fun v => BitPolyFearnleySum.intFloorDivPosBits (x v) (d_bin v)) := by
  unfold BitPolyFearnleySum.intFloorDivPosBits
  have hw := BitPoly.append hx hd
  have hq := BitPoly.divBits hw (BitPoly.tail hx) hd
  have hprod := BitPoly.mulBits hw hq hd
  have hr0 := BitPoly.leBits (BitPoly.append hw hw) (BitPoly.tail hx) hprod
  have hsx := BitPoly.headTrue hx
  have hq1 := BitPoly.addBits (BitPoly.append hq (BitPoly.const [true])) hq (BitPoly.const [true])
  have hneg := BitPoly.bitIf hr0 hq hq1
  exact BitPoly.bitIf hsx (BitPoly.normIntBits (BitPoly.cons true hneg))
    (BitPoly.normIntBits (BitPoly.cons false hq))

theorem intFloorDivPosBits_eq (a : ℤ) (d : ℕ) (hd : 0 < d) :
    intFloorDivPosBits (encZ a) (natToBin d) = encZ (a / (d : ℤ)) := by
  unfold intFloorDivPosBits
  dsimp only
  set w := encZ a ++ natToBin d
  have htail : (encZ a).tail = natToBin a.natAbs := rfl
  have hlen_a : (natToBin a.natAbs).length ≤ w.length := by
    simp only [w, List.length_append, encZ, BitPolyFearnleyPrim.encodeInt, List.length_cons]; omega
  have hlen_d : (natToBin d).length ≤ w.length := by simp [w]
  have hdiv : binVal (divBits w (encZ a).tail (natToBin d)) = a.natAbs / d := by
    rw [htail, divBits_val hlen_a hlen_d (by rw [binVal_natToBin]; exact hd),
        binVal_natToBin, binVal_natToBin]
  have hq_len : (divBits w (encZ a).tail (natToBin d)).length = w.length := divBits_length _ _ _
  have hprod : binVal (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)) =
      (a.natAbs / d) * d := by
    rw [mulBits_val (le_of_eq hq_len) hlen_d, hdiv, binVal_natToBin]
  have hprod_len : (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)).length ≤ (w ++ w).length := by
    rw [mulBits_length, List.length_append (as := w) (bs := w)]; omega
  have hle_r : leBits (w ++ w) (encZ a).tail
      (mulBits w (divBits w (encZ a).tail (natToBin d)) (natToBin d)) =
      if a.natAbs % d = 0 then [true] else [] := by
    rw [leBits_eq,
        List.take_of_length_le (by rw [htail, List.length_append]; omega),
        List.take_of_length_le hprod_len, hprod, htail, binVal_natToBin]
    have hdm := Nat.div_add_mod a.natAbs d
    have hiff : a.natAbs ≤ (a.natAbs / d) * d ↔ a.natAbs % d = 0 := by
      have : (a.natAbs / d) * d = d * (a.natAbs / d) := Nat.mul_comm _ _
      omega
    by_cases h : a.natAbs % d = 0
    · rw [if_pos h, if_pos (hiff.mpr h)]
    · rw [if_neg h, if_neg (fun hc => h (hiff.mp hc))]
  rw [hle_r, headTrue_encodeInt]
  have hq1_val : binVal (addBits (divBits w (encZ a).tail (natToBin d) ++ [true])
      (divBits w (encZ a).tail (natToBin d)) [true]) = a.natAbs / d + 1 := by
    rw [addBits_val_of_le (by simp) (by simp), hdiv]; rfl
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte, bitIf]
    by_cases hrem : a.natAbs % d = 0
    · simp only [hrem, ↓reduceIte]
      rw [normIntBits_eq_encodeInt]
      congr 1
      unfold BitPolyFearnleyPrim.decodeInt; simp only [hdiv]
      set n := a.natAbs
      have ha_eq : a = -(n : ℤ) := Int.eq_neg_natAbs_of_nonpos (le_of_lt ha)
      have hmul : n = d * (n / d) := by have := Nat.div_add_mod n d; omega
      have ha_mul : a = (d : ℤ) * -((n / d : ℕ) : ℤ) := by
        have hmulz : (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) := by exact_mod_cast hmul
        rw [ha_eq, hmulz]; ring
      rw [ha_mul, Int.mul_ediv_cancel_left _ (by omega)]
    · simp only [hrem, ↓reduceIte]
      rw [normIntBits_eq_encodeInt]
      congr 1
      unfold BitPolyFearnleyPrim.decodeInt; simp only [hq1_val]
      set n := a.natAbs
      have ha_eq : a = -(n : ℤ) := Int.eq_neg_natAbs_of_nonpos (le_of_lt ha)
      have hdm := Nat.div_add_mod n d
      have hmod_lt := Nat.mod_lt n hd
      have hr_pos : 0 < n % d := Nat.pos_of_ne_zero hrem
      have hrepr : a = (d : ℤ) * -((n / d + 1 : ℕ) : ℤ) + ((d - n % d : ℕ) : ℤ) := by
        have hdmz : (d : ℤ) * (n / d : ℕ) + (n % d : ℕ) = (n : ℤ) := by exact_mod_cast hdm
        have hsub : ((d - n % d : ℕ) : ℤ) = (d : ℤ) - (n % d : ℕ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hmod_lt)
        rw [ha_eq, hsub]; push_cast; linarith
      rw [hrepr, Int.mul_add_ediv_left _ _ (by omega)]
      have hsmall : ((d - n % d : ℕ) : ℤ) / (d : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by omega)
      omega
  · simp only [ha, ↓reduceIte, bitIf]
    rw [normIntBits_eq_encodeInt]
    congr 1
    unfold BitPolyFearnleyPrim.decodeInt; simp only [Bool.false_eq_true, ↓reduceIte, hdiv]
    have ha_eq : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg (not_lt.mp ha)).symm
    rw [ha_eq]; exact_mod_cast (Int.natCast_ediv a.natAbs d).symm

/-! ## 1. Fixed-Size Dense Monomial Basis `monoList k d` -/

/-- Canonical list of all exponent tuples `e : Fin k → ℕ` with total degree `∑ i, e i ≤ d`. -/
def monoList : (k d : ℕ) → List (Fin k → ℕ)
  | 0, _ => [Fin.elim0]
  | k' + 1, d =>
    (List.range (d + 1)).flatMap fun r =>
      (monoList k' (d - r)).map fun e => Fin.snoc e r

theorem monoList_mem_iff : ∀ (k d : ℕ) (e : Fin k → ℕ),
    e ∈ monoList k d ↔ (∑ i : Fin k, e i) ≤ d
  | 0, d, e => by
    simp only [monoList, List.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le,
      iff_true]
    exact Subsingleton.elim e Fin.elim0
  | k' + 1, d, e => by
    simp only [monoList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨r, hr, e', he', rfl⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have h' := (monoList_mem_iff k' (d - r) e').mp he'
      omega
    · intro hle
      rw [Fin.sum_univ_castSucc] at hle
      refine ⟨e (Fin.last k'), by omega, fun i => e i.castSucc,
        (monoList_mem_iff k' (d - e (Fin.last k')) _).mpr (by omega), ?_⟩
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp

theorem monoList_nodup : ∀ (k d : ℕ), (monoList k d).Nodup
  | 0, _ => List.nodup_singleton _
  | k' + 1, d => by
    unfold monoList
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · refine (monoList_nodup k' (d - r)).map ?_
      intro e1 e2 h
      ext i
      have hi := congrFun h i.castSucc
      simpa using hi
    · refine List.nodup_range.pairwise_of_forall_ne fun r1 _ r2 _ hne => ?_
      intro e h1 h2
      rcases List.mem_map.mp h1 with ⟨e1, _, rfl⟩
      rcases List.mem_map.mp h2 with ⟨e2, _, hsnoc⟩
      have hlast := congrFun hsnoc (Fin.last k')
      simp only [Fin.snoc_last] at hlast
      exact hne hlast.symm

/-- Fixed compile-time index lookup in a list with `DecidableEq`. -/
def listIdxOf {α : Type*} [DecidableEq α] (a : α) : List α → ℕ
  | [] => 0
  | x :: xs => if x = a then 0 else listIdxOf a xs + 1

theorem listIdxOf_lt {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    listIdxOf a l < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold listIdxOf
    split_ifs with hxa
    · simp
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · have := ih hmem; simp; omega

theorem listIdxOf_getElem {α : Type*} [DecidableEq α] {a : α} {l : List α} (h : a ∈ l) :
    l[listIdxOf a l]'(listIdxOf_lt h) = a := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    unfold listIdxOf
    split_ifs with hxa
    · simpa using hxa
    · rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · simpa using ih hmem

/-! ## 2. Dense Integer Polynomial `DPoly k` & Exact Encoding -/

/-- Dense integer polynomial in `k` variables (represented as a function from exponent tuples to `ℤ`). -/
abbrev DPoly (k : ℕ) := (Fin k → ℕ) → ℤ

/-- Convert a `DPoly k` of degree `≤ d` into a `ZPoly k`. -/
def DPoly.toZPoly (k d : ℕ) (P : DPoly k) : ZPoly k :=
  (monoList k d).map fun e => (P e, e)

theorem DPoly.degLe_toZPoly (k d : ℕ) (P : DPoly k) : (DPoly.toZPoly k d P).DegLe d := by
  intro m hm
  rcases List.mem_map.mp hm with ⟨e, he, rfl⟩
  exact (monoList_mem_iff k d e).mp he

/-- Evaluate `DPoly k` of degree `≤ d` at `z : Fin k → ℤ`. -/
def DPoly.eval (k d : ℕ) (P : DPoly k) (z : Fin k → ℤ) : ℤ :=
  ZPoly.eval (DPoly.toZPoly k d P) z

theorem DPoly.eval_eq_list_sum (k d : ℕ) (P : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k d P z = ((monoList k d).map fun e => P e * ∏ i : Fin k, (z i) ^ (e i)).sum := by
  unfold DPoly.eval DPoly.toZPoly ZPoly.eval
  rw [List.map_map]; rfl

theorem DPoly.eval_eq_finset_sum (k d : ℕ) (P : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k d P z =
      ∑ e ∈ (monoList k d).toFinset, P e * ∏ i : Fin k, (z i) ^ (e i) := by
  rw [DPoly.eval_eq_list_sum, List.sum_toFinset _ (monoList_nodup k d)]

/-- Canonical framed-list bit encoding of a dense polynomial `P : DPoly k` of degree `≤ d`. -/
def encodeDPoly (k d : ℕ) (P : DPoly k) : List Bool :=
  encodeFramedList ((monoList k d).map fun e => encZ (P e))

/-- Extract the coefficient of exponent `e` from `encodeDPoly k d P` (returns `encZ 0` if `e ∉ monoList k d`). -/
def dPolyCoeffBits (k d : ℕ) (e : Fin k → ℕ) (encP : List Bool) : List Bool :=
  if e ∈ monoList k d then
    framedNth encP (unaryConst (listIdxOf e (monoList k d)))
  else encZ 0

theorem BitPoly.dPolyCoeffBits {m : ℕ} (k d : ℕ) (e : Fin k → ℕ)
    {encP : (Fin m → List Bool) → List Bool} (hP : BitPoly encP) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyCoeffBits k d e (encP x)) := by
  unfold BitPolyFearnleySum.dPolyCoeffBits
  split_ifs
  · exact BitPoly.framedNth hP (BitPoly.unaryConst (listIdxOf e (monoList k d)))
  · exact BitPoly.const (encZ 0)

theorem dPolyCoeffBits_eq (k d : ℕ) (e : Fin k → ℕ) (P : DPoly k) :
    dPolyCoeffBits k d e (encodeDPoly k d P) =
      encZ (if (∑ i : Fin k, e i) ≤ d then P e else 0) := by
  unfold dPolyCoeffBits encodeDPoly
  by_cases hmem : e ∈ monoList k d
  · have hdeg : (∑ i : Fin k, e i) ≤ d := (monoList_mem_iff k d e).mp hmem
    simp only [hmem, hdeg, ↓reduceIte]
    have hlt : (unaryConst (listIdxOf e (monoList k d))).length <
        ((monoList k d).map fun e' => encZ (P e')).length := by
      simp [unaryConst, listIdxOf_lt hmem]
    rw [framedNth_encodeFramedList _ _ hlt]
    simp only [unaryConst, List.length_replicate, List.getElem_map, listIdxOf_getElem hmem]
  · have hdeg : ¬ (∑ i : Fin k, e i) ≤ d := fun h => hmem ((monoList_mem_iff k d e).mpr h)
    simp only [hmem, hdeg, ↓reduceIte]

/-! ## 3. Dense Polynomial Algebra (`const`, `var`, `lift`, `add`, `scale`, `mul`, `pow`) -/

def DPoly.const {k : ℕ} (c : ℤ) : DPoly k :=
  fun e => if ∀ i : Fin k, e i = 0 then c else 0

def DPoly.var {k : ℕ} (j : Fin k) : DPoly k :=
  fun e => if e = (fun i => if i = j then 1 else 0) then 1 else 0

def DPoly.lift (k d1 : ℕ) (P : DPoly k) : DPoly k :=
  fun e => if (∑ i : Fin k, e i) ≤ d1 then P e else 0

def DPoly.add {k : ℕ} (P Q : DPoly k) : DPoly k :=
  fun e => P e + Q e

def DPoly.scale {k : ℕ} (c : ℤ) (P : DPoly k) : DPoly k :=
  fun e => c * P e

def DPoly.mul (k d1 d2 : ℕ) (P Q : DPoly k) : DPoly k :=
  fun e =>
    ((monoList k d1).map fun e1 =>
      if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
        P e1 * Q (fun i => e i - e1 i)
      else 0).sum

def DPoly.pow (k d : ℕ) (P : DPoly k) : ℕ → DPoly k
  | 0 => DPoly.const 1
  | n + 1 => DPoly.mul k d (n * d) P (DPoly.pow k d P n)

theorem DPoly.eval_const (k d : ℕ) (c : ℤ) (z : Fin k → ℤ) :
    DPoly.eval k d (DPoly.const c) z = c := by
  rw [DPoly.eval_eq_finset_sum]
  have hmem0 : (fun _ : Fin k => (0 : ℕ)) ∈ (monoList k d).toFinset := by
    rw [List.mem_toFinset, monoList_mem_iff]; simp
  rw [Finset.sum_eq_single (fun _ : Fin k => (0 : ℕ))]
  · simp [DPoly.const]
  · intro e _ hne
    have hnot : ¬ ∀ i : Fin k, e i = 0 := fun h => hne (funext h)
    simp [DPoly.const, hnot]
  · intro h; exact absurd hmem0 h

theorem DPoly.eval_var {k d : ℕ} (hd : 1 ≤ d) (j : Fin k) (z : Fin k → ℤ) :
    DPoly.eval k d (DPoly.var j) z = z j := by
  rw [DPoly.eval_eq_finset_sum]
  set ej : Fin k → ℕ := fun i => if i = j then 1 else 0
  have hmem : ej ∈ (monoList k d).toFinset := by
    rw [List.mem_toFinset, monoList_mem_iff]
    simp only [ej, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hd
  rw [Finset.sum_eq_single ej]
  · simp only [DPoly.var, ↓reduceIte, one_mul, ej]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro e _ hne; simp [DPoly.var, ej, hne]
  · intro h; exact absurd hmem h

theorem DPoly.eval_lift {k d1 d2 : ℕ} (hle : d1 ≤ d2) (P : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k d2 (DPoly.lift k d1 P) z = DPoly.eval k d1 P z := by
  rw [DPoly.eval_eq_finset_sum, DPoly.eval_eq_finset_sum]
  have hsub : (monoList k d1).toFinset ⊆ (monoList k d2).toFinset := by
    intro e he; rw [List.mem_toFinset, monoList_mem_iff] at he ⊢; omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl; intro e he
    have hdeg : (∑ i : Fin k, e i) ≤ d1 := (monoList_mem_iff k d1 e).mp (List.mem_toFinset.mp he)
    simp [DPoly.lift, hdeg]
  · intro e _ hnot
    have hdeg : ¬ (∑ i : Fin k, e i) ≤ d1 := fun h =>
      hnot (List.mem_toFinset.mpr ((monoList_mem_iff k d1 e).mpr h))
    simp [DPoly.lift, hdeg]

theorem DPoly.eval_add (k d : ℕ) (P Q : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k d (DPoly.add P Q) z = DPoly.eval k d P z + DPoly.eval k d Q z := by
  simp only [DPoly.eval_eq_finset_sum, DPoly.add, add_mul, Finset.sum_add_distrib]

theorem DPoly.eval_scale (k d : ℕ) (c : ℤ) (P : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k d (DPoly.scale c P) z = c * DPoly.eval k d P z := by
  simp only [DPoly.eval_eq_finset_sum, DPoly.scale, mul_assoc, Finset.mul_sum]

theorem DPoly.eval_mul (k d1 d2 : ℕ) (P Q : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k (d1 + d2) (DPoly.mul k d1 d2 P Q) z =
      DPoly.eval k d1 P z * DPoly.eval k d2 Q z := by
  rw [DPoly.eval_eq_finset_sum, DPoly.eval_eq_finset_sum, DPoly.eval_eq_finset_sum]
  rw [Finset.sum_mul]
  have hL : ∀ e ∈ (monoList k (d1 + d2)).toFinset,
      DPoly.mul k d1 d2 P Q e * ∏ i : Fin k, (z i) ^ (e i) =
        ∑ e1 ∈ (monoList k d1).toFinset,
          if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
            (P e1 * ∏ i : Fin k, (z i) ^ (e1 i)) *
              (Q (fun i => e i - e1 i) * ∏ i : Fin k, (z i) ^ (e i - e1 i))
          else 0 := by
    intro e _
    unfold DPoly.mul
    rw [← List.sum_toFinset _ (monoList_nodup k d1), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e1 _
    split_ifs with h
    · have hprod : (∏ i : Fin k, (z i) ^ (e i)) =
          (∏ i : Fin k, (z i) ^ (e1 i)) * (∏ i : Fin k, (z i) ^ (e i - e1 i)) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        rw [← pow_add, Nat.add_sub_of_le (h.1 i)]
      rw [hprod]; ring
    · simp
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e1 he1
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have he1_deg : (∑ i : Fin k, e1 i) ≤ d1 := (monoList_mem_iff k d1 e1).mp (List.mem_toFinset.mp he1)
  symm
  refine Finset.sum_nbij' (fun e2 => fun i => e1 i + e2 i) (fun e => fun i => e i - e1 i)
    ?_ ?_ ?_ ?_ ?_
  · intro e2 he2
    have he2_deg : (∑ i : Fin k, e2 i) ≤ d2 :=
      (monoList_mem_iff k d2 e2).mp (List.mem_toFinset.mp he2)
    rw [Finset.mem_filter, List.mem_toFinset, monoList_mem_iff]
    refine ⟨by rw [Finset.sum_add_distrib]; omega, fun i => Nat.le_add_right _ _, ?_⟩
    simpa [Nat.add_sub_cancel_left] using he2_deg
  · intro e he
    rw [Finset.mem_filter] at he
    rw [List.mem_toFinset, monoList_mem_iff]
    exact he.2.2
  · intro e2 _; ext i; exact Nat.add_sub_cancel_left _ _
  · intro e he; rw [Finset.mem_filter] at he; ext i; exact Nat.add_sub_of_le (he.2.1 i)
  · intro e2 _; simp

theorem DPoly.eval_pow (k d n : ℕ) (P : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k (n * d) (DPoly.pow k d P n) z = (DPoly.eval k d P z) ^ n := by
  induction n with
  | zero => simp [DPoly.pow, DPoly.eval_const]
  | succ m ih =>
    have hdeg : (m + 1) * d = d + m * d := by ring
    rw [hdeg, DPoly.pow, DPoly.eval_mul, ih, pow_succ']

/-! ## 4. `BitPoly` Dense Polynomial Algebra -/

/-- Helper: `BitPoly` for `encodeFramedList (l.map fun a => f a x)` for any fixed compile-time list `l`. -/
theorem BitPoly.encodeFramedList_map {α : Type*} {m : ℕ} (l : List α)
    (f : α → (Fin m → List Bool) → List Bool) (hf : ∀ a ∈ l, BitPoly (f a)) :
    BitPoly (fun x => encodeFramedList (l.map fun a => f a x)) := by
  have h := BitPoly.encodeFramedList_list (l.map f) (by
    intro g hg
    rcases List.mem_map.mp hg with ⟨a, ha, rfl⟩
    exact hf a ha)
  exact h.of_eq fun x => by simp only [List.map_map]; rfl

/-- Helper: `BitPoly` for folding a fixed compile-time list with `intAddBits`. -/
theorem BitPoly.foldl_intAdd {α : Type*} {m : ℕ} (l : List α)
    (f : α → (Fin m → List Bool) → List Bool) (hf : ∀ a ∈ l, BitPoly (f a))
    {init : (Fin m → List Bool) → List Bool} (hinit : BitPoly init) :
    BitPoly (fun x => l.foldl (fun acc a => intAddBits acc (f a x)) (init x)) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    apply ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    exact BitPoly.intAddBits hinit (hf a (List.mem_cons_self ..))

def dPolyConstBits (k d : ℕ) (encC : List Bool) : List Bool :=
  encodeFramedList ((monoList k d).map fun e => if ∀ i : Fin k, e i = 0 then encC else encZ 0)

theorem BitPoly.dPolyConstBits {m : ℕ} (k d : ℕ) {encC : (Fin m → List Bool) → List Bool}
    (hC : BitPoly encC) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyConstBits k d (encC x)) := by
  unfold BitPolyFearnleySum.dPolyConstBits
  refine BitPoly.encodeFramedList_map (monoList k d) _ fun e _ => ?_
  split_ifs
  · exact hC
  · exact BitPoly.const (encZ 0)

theorem dPolyConstBits_eq (k d : ℕ) (c : ℤ) :
    dPolyConstBits k d (encZ c) = encodeDPoly k d (DPoly.const c) := by
  unfold dPolyConstBits encodeDPoly DPoly.const
  congr 1; apply List.map_congr_left; intro e _; split_ifs <;> rfl

def dPolyVarBits (k d : ℕ) (j : Fin k) : List Bool :=
  encodeDPoly k d (DPoly.var j)

def dPolyLiftBits (k d1 d2 : ℕ) (encP : List Bool) : List Bool :=
  encodeFramedList ((monoList k d2).map fun e => dPolyCoeffBits k d1 e encP)

theorem BitPoly.dPolyLiftBits {m : ℕ} (k d1 d2 : ℕ) {encP : (Fin m → List Bool) → List Bool}
    (hP : BitPoly encP) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyLiftBits k d1 d2 (encP x)) :=
  BitPoly.encodeFramedList_map (monoList k d2) _ fun e _ => BitPoly.dPolyCoeffBits k d1 e hP

theorem dPolyLiftBits_eq (k d1 d2 : ℕ) (P : DPoly k) :
    dPolyLiftBits k d1 d2 (encodeDPoly k d1 P) = encodeDPoly k d2 (DPoly.lift k d1 P) := by
  unfold dPolyLiftBits DPoly.lift
  rw [show encodeDPoly k d2 (fun e => if ∑ i, e i ≤ d1 then P e else 0) =
      encodeFramedList ((monoList k d2).map fun e => encZ (if ∑ i, e i ≤ d1 then P e else 0)) from rfl]
  congr 1; apply List.map_congr_left; intro e _; exact dPolyCoeffBits_eq k d1 e P

def dPolyAddBits (k d : ℕ) (encP encQ : List Bool) : List Bool :=
  encodeFramedList ((monoList k d).map fun e =>
    intAddBits (dPolyCoeffBits k d e encP) (dPolyCoeffBits k d e encQ))

theorem BitPoly.dPolyAddBits {m : ℕ} (k d : ℕ)
    {encP encQ : (Fin m → List Bool) → List Bool} (hP : BitPoly encP) (hQ : BitPoly encQ) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyAddBits k d (encP x) (encQ x)) :=
  BitPoly.encodeFramedList_map (monoList k d) _ fun e _ =>
    BitPoly.intAddBits (BitPoly.dPolyCoeffBits k d e hP) (BitPoly.dPolyCoeffBits k d e hQ)

theorem dPolyAddBits_eq (k d : ℕ) (P Q : DPoly k) :
    dPolyAddBits k d (encodeDPoly k d P) (encodeDPoly k d Q) =
      encodeDPoly k d (DPoly.add P Q) := by
  unfold dPolyAddBits DPoly.add
  rw [show encodeDPoly k d (fun e => P e + Q e) =
      encodeFramedList ((monoList k d).map fun e => encZ (P e + Q e)) from rfl]
  congr 1; apply List.map_congr_left; intro e he
  have hdeg : (∑ i : Fin k, e i) ≤ d := (monoList_mem_iff k d e).mp he
  simp only [dPolyCoeffBits_eq, hdeg, ↓reduceIte, intAddBits_eq]

def dPolyScaleBits (k d : ℕ) (encC encP : List Bool) : List Bool :=
  encodeFramedList ((monoList k d).map fun e =>
    intMulBits encC (dPolyCoeffBits k d e encP))

theorem BitPoly.dPolyScaleBits {m : ℕ} (k d : ℕ)
    {encC encP : (Fin m → List Bool) → List Bool} (hC : BitPoly encC) (hP : BitPoly encP) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyScaleBits k d (encC x) (encP x)) :=
  BitPoly.encodeFramedList_map (monoList k d) _ fun e _ =>
    BitPoly.intMulBits hC (BitPoly.dPolyCoeffBits k d e hP)

theorem dPolyScaleBits_eq (k d : ℕ) (c : ℤ) (P : DPoly k) :
    dPolyScaleBits k d (encZ c) (encodeDPoly k d P) =
      encodeDPoly k d (DPoly.scale c P) := by
  unfold dPolyScaleBits DPoly.scale
  rw [show encodeDPoly k d (fun e => c * P e) =
      encodeFramedList ((monoList k d).map fun e => encZ (c * P e)) from rfl]
  congr 1; apply List.map_congr_left; intro e he
  have hdeg : (∑ i : Fin k, e i) ≤ d := (monoList_mem_iff k d e).mp he
  simp only [dPolyCoeffBits_eq, hdeg, ↓reduceIte, intMulBits_eq]

def dPolyMulBits (k d1 d2 : ℕ) (encP encQ : List Bool) : List Bool :=
  encodeFramedList ((monoList k (d1 + d2)).map fun e =>
    (monoList k d1).foldl (fun acc e1 =>
      intAddBits acc (
        if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
          intMulBits (dPolyCoeffBits k d1 e1 encP) (dPolyCoeffBits k d2 (fun i => e i - e1 i) encQ)
        else encZ 0)) (encZ 0))

theorem BitPoly.dPolyMulBits {m : ℕ} (k d1 d2 : ℕ)
    {encP encQ : (Fin m → List Bool) → List Bool} (hP : BitPoly encP) (hQ : BitPoly encQ) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyMulBits k d1 d2 (encP x) (encQ x)) := by
  unfold BitPolyFearnleySum.dPolyMulBits
  refine BitPoly.encodeFramedList_map (monoList k (d1 + d2)) _ fun e _ => ?_
  refine BitPoly.foldl_intAdd (monoList k d1) _ (fun e1 _ => ?_) (BitPoly.const (encZ 0))
  split_ifs
  · exact BitPoly.intMulBits (BitPoly.dPolyCoeffBits k d1 e1 hP)
      (BitPoly.dPolyCoeffBits k d2 (fun i => e i - e1 i) hQ)
  · exact BitPoly.const (encZ 0)

theorem dPolyMulBits_eq (k d1 d2 : ℕ) (P Q : DPoly k) :
    dPolyMulBits k d1 d2 (encodeDPoly k d1 P) (encodeDPoly k d2 Q) =
      encodeDPoly k (d1 + d2) (DPoly.mul k d1 d2 P Q) := by
  unfold dPolyMulBits
  rw [show encodeDPoly k (d1 + d2) (DPoly.mul k d1 d2 P Q) =
      encodeFramedList ((monoList k (d1 + d2)).map fun e => encZ (DPoly.mul k d1 d2 P Q e)) from rfl]
  congr 1; apply List.map_congr_left; intro e _
  unfold DPoly.mul
  have hfold : ∀ (l : List (Fin k → ℕ)) (_ : ∀ e1 ∈ l, (∑ i : Fin k, e1 i) ≤ d1) (acc : ℤ),
      l.foldl (fun a e1 =>
        intAddBits a (
          if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
            intMulBits (dPolyCoeffBits k d1 e1 (encodeDPoly k d1 P))
              (dPolyCoeffBits k d2 (fun i => e i - e1 i) (encodeDPoly k d2 Q))
          else encZ 0)) (encZ acc) =
      encZ (acc + (l.map fun e1 =>
        if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
          P e1 * Q (fun i => e i - e1 i)
        else 0).sum) := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons e1 es ih =>
      intro hl acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have he1 : (∑ i : Fin k, e1 i) ≤ d1 := hl e1 (List.mem_cons_self ..)
      have hterm : (if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
          intMulBits (dPolyCoeffBits k d1 e1 (encodeDPoly k d1 P))
            (dPolyCoeffBits k d2 (fun i => e i - e1 i) (encodeDPoly k d2 Q))
        else encZ 0) =
        encZ (if (∀ i : Fin k, e1 i ≤ e i) ∧ (∑ i : Fin k, (e i - e1 i)) ≤ d2 then
          P e1 * Q (fun i => e i - e1 i)
        else 0) := by
        split_ifs with h
        · simp only [dPolyCoeffBits_eq, he1, h.2, ↓reduceIte, intMulBits_eq]
        · rfl
      rw [hterm, intAddBits_eq, ih (fun x hx => hl x (List.mem_cons_of_mem e1 hx)), add_assoc]
  simpa using hfold (monoList k d1) (fun e1 he1 => (monoList_mem_iff k d1 e1).mp he1) 0

def dPolyPowBits (k d : ℕ) : ℕ → List Bool → List Bool
  | 0, _ => dPolyConstBits k 0 (encZ 1)
  | n + 1, encP => dPolyMulBits k d (n * d) encP (dPolyPowBits k d n encP)

theorem BitPoly.dPolyPowBits {m : ℕ} (k d : ℕ) :
    ∀ (n : ℕ) {encP : (Fin m → List Bool) → List Bool}, BitPoly encP →
      BitPoly (fun x => BitPolyFearnleySum.dPolyPowBits k d n (encP x))
  | 0, _, _ => BitPoly.const _
  | n + 1, _, hP =>
    BitPoly.dPolyMulBits k d (n * d) hP (BitPoly.dPolyPowBits k d n hP)

theorem dPolyPowBits_eq (k d : ℕ) :
    ∀ (n : ℕ) (P : DPoly k),
      dPolyPowBits k d n (encodeDPoly k d P) = encodeDPoly k (n * d) (DPoly.pow k d P n)
  | 0, _ => by simp [dPolyPowBits, DPoly.pow, dPolyConstBits_eq]
  | n + 1, P => by
    have hdeg : (n + 1) * d = d + n * d := by ring
    rw [hdeg, dPolyPowBits, DPoly.pow, dPolyPowBits_eq k d n P, dPolyMulBits_eq]

/-! ## 5. Dense `faulhaber60`, `sumPowIcc60`, `bound`, and `elimLast60` -/

/-- `60`-scaled Faulhaber polynomial on a degree-`≤ 1` `DPoly k`, returning a degree-`≤ r + 1` `DPoly k`. -/
def DPoly.faulhaber60 (k : ℕ) (r : ℕ) (n : DPoly k) : DPoly k :=
  let n1 := DPoly.add n (DPoly.const (-1))
  let n2 := DPoly.add (DPoly.scale 2 n) (DPoly.const (-1))
  let nSq := DPoly.mul k 1 1 n n
  let n1Sq := DPoly.mul k 1 1 n1 n1
  match r with
  | 0 => DPoly.scale 60 n
  | 1 => DPoly.scale 30 (DPoly.mul k 1 1 n n1)
  | 2 => DPoly.scale 10 (DPoly.mul k 2 1 (DPoly.mul k 1 1 n n1) n2)
  | 3 => DPoly.scale 15 (DPoly.mul k 2 2 nSq n1Sq)
  | 4 =>
    let q := DPoly.add (DPoly.add (DPoly.scale 3 nSq) (DPoly.lift k 1 (DPoly.scale (-3) n)))
      (DPoly.const (-1))
    DPoly.scale 2 (DPoly.mul k 3 2 (DPoly.mul k 2 1 (DPoly.mul k 1 1 n n1) n2) q)
  | 5 =>
    let q := DPoly.add (DPoly.add (DPoly.scale 2 nSq) (DPoly.lift k 1 (DPoly.scale (-2) n)))
      (DPoly.const (-1))
    DPoly.scale 5 (DPoly.mul k 4 2 (DPoly.mul k 2 2 nSq n1Sq) q)
  | _ => DPoly.const 0

theorem DPoly.eval_faulhaber60 (k r : ℕ) (n : DPoly k) (z : Fin k → ℤ) :
    DPoly.eval k (r + 1) (DPoly.faulhaber60 k r n) z =
      BitPolyFearnleyCells.faulhaber60 r (DPoly.eval k 1 n z) := by
  set n1 := DPoly.add n (DPoly.const (-1))
  set n2 := DPoly.add (DPoly.scale 2 n) (DPoly.const (-1))
  set nSq := DPoly.mul k 1 1 n n
  set n1Sq := DPoly.mul k 1 1 n1 n1
  have hn1 : DPoly.eval k 1 n1 z = DPoly.eval k 1 n z - 1 := by
    simp [n1, DPoly.eval_add, DPoly.eval_const]; ring
  have hn2 : DPoly.eval k 1 n2 z = 2 * DPoly.eval k 1 n z - 1 := by
    simp [n2, DPoly.eval_add, DPoly.eval_scale, DPoly.eval_const]; ring
  have hnSq : DPoly.eval k 2 nSq z = (DPoly.eval k 1 n z) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, DPoly.eval_mul]; ring
  have hn1Sq : DPoly.eval k 2 n1Sq z = (DPoly.eval k 1 n z - 1) ^ 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, DPoly.eval_mul, hn1]; ring
  have hnn1 : DPoly.eval k 2 (DPoly.mul k 1 1 n n1) z = DPoly.eval k 1 n z * (DPoly.eval k 1 n z - 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, DPoly.eval_mul, hn1]
  have hnn1n2 : DPoly.eval k 3 (DPoly.mul k 2 1 (DPoly.mul k 1 1 n n1) n2) z =
      DPoly.eval k 1 n z * (DPoly.eval k 1 n z - 1) * (2 * DPoly.eval k 1 n z - 1) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, DPoly.eval_mul, hnn1, hn2]
  have hsqsq : DPoly.eval k 4 (DPoly.mul k 2 2 nSq n1Sq) z =
      (DPoly.eval k 1 n z) ^ 2 * (DPoly.eval k 1 n z - 1) ^ 2 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, DPoly.eval_mul, hnSq, hn1Sq]
  have hnSq' : DPoly.eval k 2 (DPoly.mul k 1 1 n n) z = (DPoly.eval k 1 n z) ^ 2 := hnSq
  rcases r with _ | _ | _ | _ | _ | _ | r
  · simp [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]
  · simp only [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]; rw [hnn1]; ring
  · simp only [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]; rw [hnn1n2]; ring
  · simp only [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]; rw [hsqsq]; ring
  · simp only [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]
    rw [show (4 + 1 : ℕ) = 3 + 2 from rfl, DPoly.eval_mul, hnn1n2]
    simp only [DPoly.eval_add, DPoly.eval_scale, DPoly.eval_const,
      DPoly.eval_lift (by omega : 1 ≤ 2), hnSq']
    ring
  · simp only [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_scale]
    rw [show (5 + 1 : ℕ) = 4 + 2 from rfl, DPoly.eval_mul, hsqsq]
    simp only [DPoly.eval_add, DPoly.eval_scale, DPoly.eval_const,
      DPoly.eval_lift (by omega : 1 ≤ 2), hnSq']
    ring
  · simp [DPoly.faulhaber60, BitPolyFearnleyCells.faulhaber60, DPoly.eval_const]

def dPolyFaulhaber60Bits (k r : ℕ) (encN : List Bool) : List Bool :=
  let encN1 := dPolyAddBits k 1 encN (dPolyConstBits k 1 (encZ (-1)))
  let encN2 := dPolyAddBits k 1 (dPolyScaleBits k 1 (encZ 2) encN) (dPolyConstBits k 1 (encZ (-1)))
  let encNSq := dPolyMulBits k 1 1 encN encN
  let encN1Sq := dPolyMulBits k 1 1 encN1 encN1
  match r with
  | 0 => dPolyScaleBits k 1 (encZ 60) encN
  | 1 => dPolyScaleBits k 2 (encZ 30) (dPolyMulBits k 1 1 encN encN1)
  | 2 => dPolyScaleBits k 3 (encZ 10) (dPolyMulBits k 2 1 (dPolyMulBits k 1 1 encN encN1) encN2)
  | 3 => dPolyScaleBits k 4 (encZ 15) (dPolyMulBits k 2 2 encNSq encN1Sq)
  | 4 =>
    let encQ := dPolyAddBits k 2
      (dPolyAddBits k 2 (dPolyScaleBits k 2 (encZ 3) encNSq)
        (dPolyLiftBits k 1 2 (dPolyScaleBits k 1 (encZ (-3)) encN)))
      (dPolyConstBits k 2 (encZ (-1)))
    dPolyScaleBits k 5 (encZ 2)
      (dPolyMulBits k 3 2 (dPolyMulBits k 2 1 (dPolyMulBits k 1 1 encN encN1) encN2) encQ)
  | 5 =>
    let encQ := dPolyAddBits k 2
      (dPolyAddBits k 2 (dPolyScaleBits k 2 (encZ 2) encNSq)
        (dPolyLiftBits k 1 2 (dPolyScaleBits k 1 (encZ (-2)) encN)))
      (dPolyConstBits k 2 (encZ (-1)))
    dPolyScaleBits k 6 (encZ 5)
      (dPolyMulBits k 4 2 (dPolyMulBits k 2 2 encNSq encN1Sq) encQ)
  | r' + 6 => dPolyConstBits k (r' + 7) (encZ 0)

theorem BitPoly.dPolyFaulhaber60Bits {m : ℕ} (k r : ℕ)
    {encN : (Fin m → List Bool) → List Bool} (hN : BitPoly encN) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyFaulhaber60Bits k r (encN x)) := by
  unfold BitPolyFearnleySum.dPolyFaulhaber60Bits
  have hN1 := BitPoly.dPolyAddBits k 1 hN (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k 1 (encZ (-1))))
  have hN2 := BitPoly.dPolyAddBits k 1
    (BitPoly.dPolyScaleBits k 1 (BitPoly.const (encZ 2)) hN)
    (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k 1 (encZ (-1))))
  have hNSq := BitPoly.dPolyMulBits k 1 1 hN hN
  have hN1Sq := BitPoly.dPolyMulBits k 1 1 hN1 hN1
  match r with
  | 0 => exact BitPoly.dPolyScaleBits k 1 (BitPoly.const (encZ 60)) hN
  | 1 => exact BitPoly.dPolyScaleBits k 2 (BitPoly.const (encZ 30)) (BitPoly.dPolyMulBits k 1 1 hN hN1)
  | 2 =>
    exact BitPoly.dPolyScaleBits k 3 (BitPoly.const (encZ 10))
      (BitPoly.dPolyMulBits k 2 1 (BitPoly.dPolyMulBits k 1 1 hN hN1) hN2)
  | 3 => exact BitPoly.dPolyScaleBits k 4 (BitPoly.const (encZ 15)) (BitPoly.dPolyMulBits k 2 2 hNSq hN1Sq)
  | 4 =>
    have hQ := BitPoly.dPolyAddBits k 2
      (BitPoly.dPolyAddBits k 2 (BitPoly.dPolyScaleBits k 2 (BitPoly.const (encZ 3)) hNSq)
        (BitPoly.dPolyLiftBits k 1 2 (BitPoly.dPolyScaleBits k 1 (BitPoly.const (encZ (-3))) hN)))
      (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k 2 (encZ (-1))))
    exact BitPoly.dPolyScaleBits k 5 (BitPoly.const (encZ 2))
      (BitPoly.dPolyMulBits k 3 2 (BitPoly.dPolyMulBits k 2 1 (BitPoly.dPolyMulBits k 1 1 hN hN1) hN2) hQ)
  | 5 =>
    have hQ := BitPoly.dPolyAddBits k 2
      (BitPoly.dPolyAddBits k 2 (BitPoly.dPolyScaleBits k 2 (BitPoly.const (encZ 2)) hNSq)
        (BitPoly.dPolyLiftBits k 1 2 (BitPoly.dPolyScaleBits k 1 (BitPoly.const (encZ (-2))) hN)))
      (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k 2 (encZ (-1))))
    exact BitPoly.dPolyScaleBits k 6 (BitPoly.const (encZ 5))
      (BitPoly.dPolyMulBits k 4 2 (BitPoly.dPolyMulBits k 2 2 hNSq hN1Sq) hQ)
  | r' + 6 => exact BitPoly.const (BitPolyFearnleySum.dPolyConstBits k (r' + 7) (encZ 0))

theorem dPolyFaulhaber60Bits_eq (k r : ℕ) (n : DPoly k) :
    dPolyFaulhaber60Bits k r (encodeDPoly k 1 n) = encodeDPoly k (r + 1) (DPoly.faulhaber60 k r n) := by
  unfold dPolyFaulhaber60Bits DPoly.faulhaber60
  match r with
  | 0 => simp [dPolyScaleBits_eq]
  | 1 => simp [dPolyConstBits_eq, dPolyAddBits_eq, dPolyMulBits_eq, dPolyScaleBits_eq]
  | 2 => simp [dPolyConstBits_eq, dPolyAddBits_eq, dPolyMulBits_eq, dPolyScaleBits_eq]
  | 3 => simp [dPolyConstBits_eq, dPolyAddBits_eq, dPolyMulBits_eq, dPolyScaleBits_eq]
  | 4 => simp [dPolyConstBits_eq, dPolyAddBits_eq, dPolyMulBits_eq, dPolyScaleBits_eq, dPolyLiftBits_eq]
  | 5 => simp [dPolyConstBits_eq, dPolyAddBits_eq, dPolyMulBits_eq, dPolyScaleBits_eq, dPolyLiftBits_eq]
  | r' + 6 => simp [dPolyConstBits_eq]

/-- `60`-scaled `sumPowIcc` on degree-`≤ 1` `L, U : DPoly k`, returning a degree-`≤ dLast + 1` `DPoly k`. -/
def DPoly.sumPowIcc60 (k dLast : ℕ) (L U : DPoly k) : DPoly k :=
  let n := DPoly.add (DPoly.add U (DPoly.scale (-1) L)) (DPoly.const 1)
  (List.range (dLast + 1)).foldl (fun acc r =>
    let term := DPoly.scale (Nat.choose dLast r : ℤ)
      (DPoly.mul k (dLast - r) (r + 1) (DPoly.pow k 1 L (dLast - r)) (DPoly.faulhaber60 k r n))
    DPoly.add acc (DPoly.lift k ((dLast - r) + (r + 1)) term)) (DPoly.const 0)

theorem DPoly.eval_sumPowIcc60_cast (k dLast : ℕ) (L U : DPoly k) (z : Fin k → ℤ) :
    (DPoly.eval k (dLast + 1) (DPoly.sumPowIcc60 k dLast L U) z : ℚ) =
      60 * Fearnley.sumPowIcc dLast (DPoly.eval k 1 L z : ℚ) (DPoly.eval k 1 U z : ℚ) := by
  unfold DPoly.sumPowIcc60 Fearnley.sumPowIcc
  dsimp only
  set n := DPoly.add (DPoly.add U (DPoly.scale (-1) L)) (DPoly.const 1)
  have hfold : ∀ (l : List ℕ) (_ : ∀ r ∈ l, r ≤ dLast) (acc : DPoly k),
      (DPoly.eval k (dLast + 1) (l.foldl (fun a r =>
        DPoly.add a (DPoly.lift k ((dLast - r) + (r + 1))
          (DPoly.scale (Nat.choose dLast r : ℤ)
            (DPoly.mul k (dLast - r) (r + 1) (DPoly.pow k 1 L (dLast - r)) (DPoly.faulhaber60 k r n))))) acc) z : ℚ) =
      (DPoly.eval k (dLast + 1) acc z : ℚ) +
        60 * (l.map fun r => (Nat.choose dLast r : ℚ) * (DPoly.eval k 1 L z : ℚ) ^ (dLast - r) *
          faulhaberPoly r ((DPoly.eval k 1 U z : ℚ) - (DPoly.eval k 1 L z : ℚ) + 1)).sum := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons r rs ih =>
      intro hl acc
      have hr : r ≤ dLast := hl r (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem r hx))]
      rw [DPoly.eval_add, DPoly.eval_lift (by omega : (dLast - r) + (r + 1) ≤ dLast + 1),
          DPoly.eval_scale, DPoly.eval_mul]
      have hpow : DPoly.eval k (dLast - r) (DPoly.pow k 1 L (dLast - r)) z = (DPoly.eval k 1 L z) ^ (dLast - r) := by
        simpa using DPoly.eval_pow k 1 (dLast - r) L z
      rw [hpow, DPoly.eval_faulhaber60]
      push_cast
      rw [faulhaber60_cast]
      have hn_eval : (DPoly.eval k 1 n z : ℚ) = (DPoly.eval k 1 U z : ℚ) - (DPoly.eval k 1 L z : ℚ) + 1 := by
        simp only [n, DPoly.eval_add, DPoly.eval_scale, DPoly.eval_const]
        push_cast; ring
      rw [hn_eval]; ring
  rw [hfold (List.range (dLast + 1)) (fun r hr => by rw [List.mem_range] at hr; omega) (DPoly.const 0)]
  simp only [DPoly.eval_const, Int.cast_zero, zero_add]
  congr 1

def dPolySumPowIcc60Bits (k dLast : ℕ) (encL encU : List Bool) : List Bool :=
  let encN := dPolyAddBits k 1
    (dPolyAddBits k 1 encU (dPolyScaleBits k 1 (encZ (-1)) encL))
    (dPolyConstBits k 1 (encZ 1))
  (List.range (dLast + 1)).foldl (fun acc r =>
    let term := dPolyScaleBits k ((dLast - r) + (r + 1)) (encZ (Nat.choose dLast r : ℤ))
      (dPolyMulBits k (dLast - r) (r + 1)
        (dPolyPowBits k 1 (dLast - r) encL)
        (dPolyFaulhaber60Bits k r encN))
    dPolyAddBits k (dLast + 1) acc (dPolyLiftBits k ((dLast - r) + (r + 1)) (dLast + 1) term))
    (dPolyConstBits k (dLast + 1) (encZ 0))

theorem BitPoly.dPolySumPowIcc60Bits {m : ℕ} (k dLast : ℕ)
    {encL encU : (Fin m → List Bool) → List Bool} (hL : BitPoly encL) (hU : BitPoly encU) :
    BitPoly (fun x => BitPolyFearnleySum.dPolySumPowIcc60Bits k dLast (encL x) (encU x)) := by
  unfold BitPolyFearnleySum.dPolySumPowIcc60Bits
  have hN := BitPoly.dPolyAddBits k 1
    (BitPoly.dPolyAddBits k 1 hU (BitPoly.dPolyScaleBits k 1 (BitPoly.const (encZ (-1))) hL))
    (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k 1 (encZ 1)))
  have hf : ∀ (l : List ℕ) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun x => l.foldl (fun acc r =>
        BitPolyFearnleySum.dPolyAddBits k (dLast + 1) acc
          (BitPolyFearnleySum.dPolyLiftBits k ((dLast - r) + (r + 1)) (dLast + 1)
            (BitPolyFearnleySum.dPolyScaleBits k ((dLast - r) + (r + 1)) (encZ (Nat.choose dLast r : ℤ))
              (BitPolyFearnleySum.dPolyMulBits k (dLast - r) (r + 1)
                (BitPolyFearnleySum.dPolyPowBits k 1 (dLast - r) (encL x))
                (BitPolyFearnleySum.dPolyFaulhaber60Bits k r
                  (BitPolyFearnleySum.dPolyAddBits k 1
                    (BitPolyFearnleySum.dPolyAddBits k 1 (encU x)
                      (BitPolyFearnleySum.dPolyScaleBits k 1 (encZ (-1)) (encL x)))
                    (BitPolyFearnleySum.dPolyConstBits k 1 (encZ 1)))))))) (init x)) := by
    intro l; induction l with
    | nil => intro init h; exact h
    | cons r rs ih =>
      intro init h
      apply ih
      exact BitPoly.dPolyAddBits k (dLast + 1) h
        (BitPoly.dPolyLiftBits k ((dLast - r) + (r + 1)) (dLast + 1)
          (BitPoly.dPolyScaleBits k ((dLast - r) + (r + 1)) (BitPoly.const (encZ (Nat.choose dLast r : ℤ)))
            (BitPoly.dPolyMulBits k (dLast - r) (r + 1)
              (BitPoly.dPolyPowBits k 1 (dLast - r) hL)
              (BitPoly.dPolyFaulhaber60Bits k r hN))))
  exact hf (List.range (dLast + 1)) _ (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k (dLast + 1) (encZ 0)))

theorem dPolySumPowIcc60Bits_eq (k dLast : ℕ) (L U : DPoly k) :
    dPolySumPowIcc60Bits k dLast (encodeDPoly k 1 L) (encodeDPoly k 1 U) =
      encodeDPoly k (dLast + 1) (DPoly.sumPowIcc60 k dLast L U) := by
  unfold dPolySumPowIcc60Bits DPoly.sumPowIcc60
  dsimp only
  set n := DPoly.add (DPoly.add U (DPoly.scale (-1) L)) (DPoly.const 1)
  have hN_eq : dPolyAddBits k 1
      (dPolyAddBits k 1 (encodeDPoly k 1 U) (dPolyScaleBits k 1 (encZ (-1)) (encodeDPoly k 1 L)))
      (dPolyConstBits k 1 (encZ 1)) = encodeDPoly k 1 n := by
    simp [n, dPolyScaleBits_eq, dPolyAddBits_eq, dPolyConstBits_eq]
  rw [hN_eq, dPolyConstBits_eq]
  have hfold : ∀ (l : List ℕ) (acc : DPoly k),
      l.foldl (fun a r =>
        dPolyAddBits k (dLast + 1) a
          (dPolyLiftBits k ((dLast - r) + (r + 1)) (dLast + 1)
            (dPolyScaleBits k ((dLast - r) + (r + 1)) (encZ (Nat.choose dLast r : ℤ))
              (dPolyMulBits k (dLast - r) (r + 1)
                (dPolyPowBits k 1 (dLast - r) (encodeDPoly k 1 L))
                (dPolyFaulhaber60Bits k r (encodeDPoly k 1 n))))))
        (encodeDPoly k (dLast + 1) acc) =
      encodeDPoly k (dLast + 1) (l.foldl (fun a r =>
        DPoly.add a (DPoly.lift k ((dLast - r) + (r + 1))
          (DPoly.scale (Nat.choose dLast r : ℤ)
            (DPoly.mul k (dLast - r) (r + 1) (DPoly.pow k 1 L (dLast - r)) (DPoly.faulhaber60 k r n))))) acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons]
      have hpow : dPolyPowBits k 1 (dLast - r) (encodeDPoly k 1 L) =
          encodeDPoly k (dLast - r) (DPoly.pow k 1 L (dLast - r)) := by
        simpa using dPolyPowBits_eq k 1 (dLast - r) L
      rw [hpow, dPolyFaulhaber60Bits_eq, dPolyMulBits_eq, dPolyScaleBits_eq,
          dPolyLiftBits_eq, dPolyAddBits_eq, ih]
  exact hfold (List.range (dLast + 1)) (DPoly.const 0)

/-- Dense affine bound `DPoly.bound c a : DPoly k'` of degree `≤ 1`. -/
def DPoly.bound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) : DPoly k' :=
  Fin.lastCases (DPoly.const (c (Fin.last k')))
    (fun r => DPoly.add (DPoly.var r) (DPoly.const (c r.castSucc))) a

theorem DPoly.eval_bound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) (z' : Fin k' → ℤ) :
    DPoly.eval k' 1 (DPoly.bound c a) z' = evalBound c a z' := by
  refine Fin.lastCases ?_ ?_ a
  · simp [DPoly.bound, evalBound, DPoly.eval_const]
  · intro r
    simp [DPoly.bound, evalBound, DPoly.eval_add, DPoly.eval_var (le_refl 1), DPoly.eval_const]

def dPolyBoundBits (k' : ℕ) (encCa : List Bool) (a : Fin (k' + 1)) : List Bool :=
  Fin.lastCases (dPolyConstBits k' 1 encCa)
    (fun r => dPolyAddBits k' 1 (dPolyVarBits k' 1 r) (dPolyConstBits k' 1 encCa)) a

theorem BitPoly.dPolyBoundBits {m : ℕ} (k' : ℕ) (a : Fin (k' + 1))
    {encCa : (Fin m → List Bool) → List Bool} (hC : BitPoly encCa) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyBoundBits k' (encCa x) a) := by
  refine Fin.lastCases ?_ ?_ a
  · simpa [BitPolyFearnleySum.dPolyBoundBits] using BitPoly.dPolyConstBits k' 1 hC
  · intro r
    simpa [BitPolyFearnleySum.dPolyBoundBits] using
      BitPoly.dPolyAddBits k' 1 (BitPoly.const _) (BitPoly.dPolyConstBits k' 1 hC)

theorem dPolyBoundBits_eq {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) :
    dPolyBoundBits k' (encZ (c a)) a = encodeDPoly k' 1 (DPoly.bound c a) := by
  refine Fin.lastCases ?_ ?_ a
  · simp [dPolyBoundBits, DPoly.bound, dPolyConstBits_eq]
  · intro r; simp [dPolyBoundBits, DPoly.bound, dPolyVarBits, dPolyConstBits_eq, dPolyAddBits_eq]

/-- Dense `60`-scaled elimination of `Fin.last k'` on `DPoly (k' + 1)` of degree `≤ d`,
returning a `DPoly k'` of degree `≤ d + 1`. -/
def DPoly.elimLast60 (k' d : ℕ) (P : DPoly (k' + 1)) (L U : DPoly k') : DPoly k' :=
  (List.range (d + 1)).foldl (fun acc r =>
    let slice : DPoly k' := fun e' => P (Fin.snoc e' r)
    let prod := DPoly.mul k' (d - r) (r + 1) slice (DPoly.sumPowIcc60 k' r L U)
    DPoly.add acc (DPoly.lift k' ((d - r) + (r + 1)) prod)) (DPoly.const 0)

private theorem list_sum_flatMap {α : Type*} (l : List α) (f : α → List ℤ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]

theorem DPoly.eval_elimLast60_cast {k' d : ℕ} (hd : d ≤ 5) (P : DPoly (k' + 1))
    (L U : DPoly k') (z' : Fin k' → ℤ) (Li Ui : ℤ)
    (hL : DPoly.eval k' 1 L z' = Li) (hU : DPoly.eval k' 1 U z' = Ui) (hLU : Li ≤ Ui) :
    (DPoly.eval k' (d + 1) (DPoly.elimLast60 k' d P L U) z' : ℚ) =
      60 * ∑ x ∈ Finset.Icc Li Ui, (DPoly.eval (k' + 1) d P (Fin.snoc z' x) : ℚ) := by
  unfold DPoly.elimLast60
  have hfold : ∀ (l : List ℕ) (_ : ∀ r ∈ l, r ≤ d) (acc : DPoly k'),
      (DPoly.eval k' (d + 1) (l.foldl (fun a r =>
        DPoly.add a (DPoly.lift k' ((d - r) + (r + 1))
          (DPoly.mul k' (d - r) (r + 1) (fun e' => P (Fin.snoc e' r))
            (DPoly.sumPowIcc60 k' r L U)))) acc) z' : ℚ) =
      (DPoly.eval k' (d + 1) acc z' : ℚ) +
        60 * (l.map fun r =>
          (DPoly.eval k' (d - r) (fun e' => P (Fin.snoc e' r)) z' : ℚ) *
            ∑ x ∈ Finset.Icc Li Ui, (x : ℚ) ^ r).sum := by
    intro l
    induction l with
    | nil => intro _ acc; simp
    | cons r rs ih =>
      intro hl acc
      have hr : r ≤ d := hl r (List.mem_cons_self ..)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (fun x hx => hl x (List.mem_cons_of_mem r hx))]
      rw [DPoly.eval_add, DPoly.eval_lift (by omega : (d - r) + (r + 1) ≤ d + 1),
          DPoly.eval_mul, Int.cast_add, Int.cast_mul,
          DPoly.eval_sumPowIcc60_cast, hL, hU,
          sumPowIcc_eq_finset_sum r (by omega) Li Ui hLU]
      ring
  rw [hfold (List.range (d + 1)) (fun r hr => by rw [List.mem_range] at hr; omega) (DPoly.const 0)]
  simp only [DPoly.eval_const, Int.cast_zero, zero_add]
  congr 1
  have hRHS : ∀ x : ℤ, (DPoly.eval (k' + 1) d P (Fin.snoc z' x) : ℚ) =
      ((List.range (d + 1)).map fun r =>
        (DPoly.eval k' (d - r) (fun e' => P (Fin.snoc e' r)) z' : ℚ) * (x : ℚ) ^ r).sum := by
    intro x
    rw [DPoly.eval_eq_list_sum]
    unfold monoList
    rw [List.map_flatMap, list_sum_flatMap]
    have hsum_cast : ∀ (l : List ℤ), ((l.sum : ℤ) : ℚ) = (l.map (Int.cast : ℤ → ℚ)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [ih]
    rw [hsum_cast, List.map_map]
    congr 1; apply List.map_congr_left; intro r _
    dsimp only [Function.comp_apply]
    rw [List.map_map, hsum_cast, List.map_map, DPoly.eval_eq_list_sum, hsum_cast, List.map_map]
    have hmul_sum : ∀ (l : List ℚ) (c : ℚ), l.sum * c = (l.map (· * c)).sum := by
      intro l c; induction l with
      | nil => simp
      | cons a as ih => simp [add_mul, ih]
    rw [hmul_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro e' _
    dsimp only [Function.comp_apply]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    push_cast; ring
  simp_rw [hRHS]
  have hcomm : ∀ (l : List ℕ),
      (∑ x ∈ Finset.Icc Li Ui, (l.map fun r =>
        (DPoly.eval k' (d - r) (fun e' => P (Fin.snoc e' r)) z' : ℚ) * (x : ℚ) ^ r).sum) =
      (l.map fun r =>
        (DPoly.eval k' (d - r) (fun e' => P (Fin.snoc e' r)) z' : ℚ) *
          ∑ x ∈ Finset.Icc Li Ui, (x : ℚ) ^ r).sum := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
  exact (hcomm (List.range (d + 1))).symm

def dPolySliceBits (k' d r : ℕ) (encP : List Bool) : List Bool :=
  encodeFramedList ((monoList k' (d - r)).map fun e' =>
    dPolyCoeffBits (k' + 1) d (Fin.snoc e' r) encP)

theorem BitPoly.dPolySliceBits {m : ℕ} (k' d r : ℕ)
    {encP : (Fin m → List Bool) → List Bool} (hP : BitPoly encP) :
    BitPoly (fun x => BitPolyFearnleySum.dPolySliceBits k' d r (encP x)) :=
  BitPoly.encodeFramedList_map (monoList k' (d - r)) _ fun e' _ =>
    BitPoly.dPolyCoeffBits (k' + 1) d (Fin.snoc e' r) hP

theorem dPolySliceBits_eq (k' d r : ℕ) (hr : r ≤ d) (P : DPoly (k' + 1)) :
    dPolySliceBits k' d r (encodeDPoly (k' + 1) d P) =
      encodeDPoly k' (d - r) (fun e' => P (Fin.snoc e' r)) := by
  unfold dPolySliceBits
  rw [show encodeDPoly k' (d - r) (fun e' => P (Fin.snoc e' r)) =
      encodeFramedList ((monoList k' (d - r)).map fun e' => encZ (P (Fin.snoc e' r))) from rfl]
  congr 1; apply List.map_congr_left; intro e' he'
  have hdeg' : (∑ i : Fin k', e' i) ≤ d - r := (monoList_mem_iff k' (d - r) e').mp he'
  have hdeg : (∑ i : Fin (k' + 1), Fin.snoc e' r i) ≤ d := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
  simp only [dPolyCoeffBits_eq, hdeg, ↓reduceIte]

def dPolyElimLast60Bits (k' d : ℕ) (encP encL encU : List Bool) : List Bool :=
  (List.range (d + 1)).foldl (fun acc r =>
    let slice := dPolySliceBits k' d r encP
    let prod := dPolyMulBits k' (d - r) (r + 1) slice (dPolySumPowIcc60Bits k' r encL encU)
    dPolyAddBits k' (d + 1) acc (dPolyLiftBits k' ((d - r) + (r + 1)) (d + 1) prod))
    (dPolyConstBits k' (d + 1) (encZ 0))

theorem BitPoly.dPolyElimLast60Bits {m : ℕ} (k' d : ℕ)
    {encP encL encU : (Fin m → List Bool) → List Bool}
    (hP : BitPoly encP) (hL : BitPoly encL) (hU : BitPoly encU) :
    BitPoly (fun x => BitPolyFearnleySum.dPolyElimLast60Bits k' d (encP x) (encL x) (encU x)) := by
  unfold BitPolyFearnleySum.dPolyElimLast60Bits
  have hf : ∀ (l : List ℕ) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun x => l.foldl (fun acc r =>
        BitPolyFearnleySum.dPolyAddBits k' (d + 1) acc
          (BitPolyFearnleySum.dPolyLiftBits k' ((d - r) + (r + 1)) (d + 1)
            (BitPolyFearnleySum.dPolyMulBits k' (d - r) (r + 1)
              (BitPolyFearnleySum.dPolySliceBits k' d r (encP x))
              (BitPolyFearnleySum.dPolySumPowIcc60Bits k' r (encL x) (encU x))))) (init x)) := by
    intro l; induction l with
    | nil => intro init h; exact h
    | cons r rs ih =>
      intro init h
      apply ih
      exact BitPoly.dPolyAddBits k' (d + 1) h
        (BitPoly.dPolyLiftBits k' ((d - r) + (r + 1)) (d + 1)
          (BitPoly.dPolyMulBits k' (d - r) (r + 1)
            (BitPoly.dPolySliceBits k' d r hP)
            (BitPoly.dPolySumPowIcc60Bits k' r hL hU)))
  exact hf (List.range (d + 1)) _ (BitPoly.const (BitPolyFearnleySum.dPolyConstBits k' (d + 1) (encZ 0)))

theorem dPolyElimLast60Bits_eq (k' d : ℕ) (P : DPoly (k' + 1)) (L U : DPoly k') :
    dPolyElimLast60Bits k' d (encodeDPoly (k' + 1) d P) (encodeDPoly k' 1 L) (encodeDPoly k' 1 U) =
      encodeDPoly k' (d + 1) (DPoly.elimLast60 k' d P L U) := by
  unfold dPolyElimLast60Bits DPoly.elimLast60
  rw [dPolyConstBits_eq]
  have hfold : ∀ (l : List ℕ) (_ : ∀ r ∈ l, r ≤ d) (acc : DPoly k'),
      l.foldl (fun a r =>
        dPolyAddBits k' (d + 1) a
          (dPolyLiftBits k' ((d - r) + (r + 1)) (d + 1)
            (dPolyMulBits k' (d - r) (r + 1)
              (dPolySliceBits k' d r (encodeDPoly (k' + 1) d P))
              (dPolySumPowIcc60Bits k' r (encodeDPoly k' 1 L) (encodeDPoly k' 1 U)))))
        (encodeDPoly k' (d + 1) acc) =
      encodeDPoly k' (d + 1) (l.foldl (fun a r =>
        DPoly.add a (DPoly.lift k' ((d - r) + (r + 1))
          (DPoly.mul k' (d - r) (r + 1) (fun e' => P (Fin.snoc e' r))
            (DPoly.sumPowIcc60 k' r L U)))) acc) := by
    intro l; induction l with
    | nil => intro _ acc; rfl
    | cons r rs ih =>
      intro hl acc
      simp only [List.foldl_cons]
      have hr : r ≤ d := hl r (List.mem_cons_self ..)
      rw [dPolySliceBits_eq k' d r hr, dPolySumPowIcc60Bits_eq, dPolyMulBits_eq,
          dPolyLiftBits_eq, dPolyAddBits_eq, ih (fun x hx => hl x (List.mem_cons_of_mem r hx))]
  exact hfold (List.range (d + 1)) (fun r hr => by rw [List.mem_range] at hr; omega) (DPoly.const 0)

/-! ## 6. `dSumDBM60`, `dSumDBM60Bits`, `dbmCardBits`, and `dbmSumCoordBits` -/

/-- Exact `60^k`-scaled dense polynomial summation over `DBM k`. -/
def dSumDBM60 : (k d : ℕ) → DBM k → DPoly k → ℤ
  | 0, _, _, P => P Fin.elim0
  | k' + 1, d, M, P =>
    if M.lastDiagOk then
      ∑ a : Fin (k' + 1), ∑ b : Fin (k' + 1),
        match M.branchDBM a b with
        | none => 0
        | some M' =>
          dSumDBM60 k' (d + 1) M'
            (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b))
    else 0

theorem dSumDBM60_eq_int_sum :
    ∀ (k d : ℕ) (M : DBM k) (P : DPoly k),
      k + d ≤ 6 →
      dSumDBM60 k d M P = (60 : ℤ) ^ k * ∑ z ∈ M.toFinset, DPoly.eval k d P z
  | 0, d, M, P, _ => by
    unfold dSumDBM60
    have hfin : M.toFinset = {Fin.elim0} := by
      ext z; simp only [DBM.mem_toFinset, Finset.mem_singleton, DBM.Mem]
      constructor
      · intro _; exact Subsingleton.elim z Fin.elim0
      · intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [pow_zero, one_mul, hfin, Finset.sum_singleton, DPoly.eval_eq_list_sum]
    simp [monoList]
  | k' + 1, d, M, P, hkd => by
    have hq : (dSumDBM60 (k' + 1) d M P : ℚ) =
        ((60 : ℤ) ^ (k' + 1) * ∑ z ∈ M.toFinset, DPoly.eval (k' + 1) d P z : ℤ) := by
      have hZ := sumDBM60_eq_finset_sum (k' + 1) M (DPoly.toZPoly (k' + 1) d P) d
        (DPoly.degLe_toZPoly (k' + 1) d P) hkd
      have hcast_rhs : ((60 : ℤ) ^ (k' + 1) * ∑ z ∈ M.toFinset, DPoly.eval (k' + 1) d P z : ℤ) =
          (sumDBM60 (k' + 1) M (DPoly.toZPoly (k' + 1) d P) : ℚ) := by
        rw [hZ]; push_cast; congr 1; apply Finset.sum_congr rfl; intro z _
        exact ZPoly.eval_cast (DPoly.toZPoly (k' + 1) d P) z
      rw [hcast_rhs]
      unfold dSumDBM60 sumDBM60
      by_cases hdiag : M.lastDiagOk = true
      · simp only [hdiag, ↓reduceIte]
        push_cast
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        cases hbr : M.branchDBM a b with
        | none => simp
        | some M' =>
          dsimp only
          rw [dSumDBM60_eq_int_sum k' (d + 1) M' _ (by omega)]
          rw [sumDBM60_eq_finset_sum k' M' _ (d + 1)
                (ZPoly.degLe_elimLast60 (DPoly.degLe_toZPoly (k' + 1) d P) M.loOffsets M.hiOffsets a b)
                (by omega)]
          push_cast
          congr 1
          apply Finset.sum_congr rfl; intro z' hz'
          have hmem' : M'.Mem z' := (DBM.mem_toFinset M' z').mp hz'
          have hLU : evalBound M.loOffsets a z' ≤ evalBound M.hiOffsets b z' := by
            have hbm := DBM.mem_branchDBM M a b z'
            rw [hbr] at hbm
            exact (hbm.mp hmem').2.1
          rw [← ZPoly.eval_cast]
          rw [ZPoly.eval_elimLast60_cast (DPoly.toZPoly (k' + 1) d P)
                (fun m hm => by
                  have := DPoly.degLe_toZPoly (k' + 1) d P m hm
                  have hlast : m.2 (Fin.last k') ≤ ∑ i : Fin (k' + 1), m.2 i :=
                    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
                  omega)
                _ _ z' (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z')
                (eval_zPolyBound M.loOffsets a z') (eval_zPolyBound M.hiOffsets b z') hLU]
          rw [DPoly.eval_elimLast60_cast (by omega) P _ _ z'
                (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z')
                (DPoly.eval_bound M.loOffsets a z') (DPoly.eval_bound M.hiOffsets b z') hLU]
          congr 1; apply Finset.sum_congr rfl; intro x _
          exact ZPoly.eval_cast (DPoly.toZPoly (k' + 1) d P) (Fin.snoc z' x)
      · simp [hdiag]
    exact_mod_cast hq

/-- `BitPoly` compiler for `dSumDBM60 k d M P`. -/
def dSumDBM60Bits : (k d : ℕ) → List Bool → List Bool → List Bool
  | 0, _, _, encP => framedNth encP (unaryConst 0)
  | k' + 1, d, encM, encP =>
    bitIf (dbmLastDiagOkBits k' encM)
      ((List.finRange (k' + 1)).foldl (fun accA a =>
        (List.finRange (k' + 1)).foldl (fun accB b =>
          let optM' := dbmBranchBits k' encM a b
          let term := match optM' with
            | [] => encZ 0
            | _ :: encM' =>
              let encL := dPolyBoundBits k' (dbmLoOffsetBits k' encM a) a
              let encU := dPolyBoundBits k' (dbmHiOffsetBits k' encM b) b
              dSumDBM60Bits k' (d + 1) encM' (dPolyElimLast60Bits k' d encP encL encU)
          intAddBits accB term) accA) (encZ 0))
      (encZ 0)

theorem BitPoly.dSumDBM60Bits {m : ℕ} :
    ∀ (k d : ℕ) {encM encP : (Fin m → List Bool) → List Bool},
      BitPoly encM → BitPoly encP →
      BitPoly (fun x => BitPolyFearnleySum.dSumDBM60Bits k d (encM x) (encP x))
  | 0, _, _, _, _, hP => BitPoly.framedNth hP (BitPoly.unaryConst 0)
  | k' + 1, d, encM, encP, hM, hP => by
    unfold BitPolyFearnleySum.dSumDBM60Bits
    apply BitPoly.bitIf (BitPoly.dbmLastDiagOkBits k' hM) _ (BitPoly.const (encZ 0))
    have hinner : ∀ (a : Fin (k' + 1)) (lb : List (Fin (k' + 1)))
        (init : (Fin m → List Bool) → List Bool), BitPoly init →
        BitPoly (fun x => lb.foldl (fun accB b =>
          intAddBits accB (match dbmBranchBits k' (encM x) a b with
            | [] => encZ 0
            | _ :: encM' =>
              BitPolyFearnleySum.dSumDBM60Bits k' (d + 1) encM'
                (BitPolyFearnleySum.dPolyElimLast60Bits k' d (encP x)
                  (BitPolyFearnleySum.dPolyBoundBits k' (dbmLoOffsetBits k' (encM x) a) a)
                  (BitPolyFearnleySum.dPolyBoundBits k' (dbmHiOffsetBits k' (encM x) b) b)))) (init x)) := by
      intro a lb
      induction lb with
      | nil => intro init h; exact h
      | cons b bs ih =>
        intro init h
        apply ih
        apply BitPoly.intAddBits h
        have hbr := BitPoly.dbmBranchBits k' a b hM
        have hbody : BitPoly (fun x =>
            BitPolyFearnleySum.dSumDBM60Bits k' (d + 1) (dbmBranchBits k' (encM x) a b).tail
              (BitPolyFearnleySum.dPolyElimLast60Bits k' d (encP x)
                (BitPolyFearnleySum.dPolyBoundBits k' (dbmLoOffsetBits k' (encM x) a) a)
                (BitPolyFearnleySum.dPolyBoundBits k' (dbmHiOffsetBits k' (encM x) b) b))) :=
          BitPoly.dSumDBM60Bits k' (d + 1) (BitPoly.tail hbr)
            (BitPoly.dPolyElimLast60Bits k' d hP
              (BitPoly.dPolyBoundBits k' a (BitPoly.dbmLoOffsetBits k' a hM))
              (BitPoly.dPolyBoundBits k' b (BitPoly.dbmHiOffsetBits k' b hM)))
        exact (BitPoly.cond hbr (BitPoly.const (encZ 0)) hbody hbody).of_eq fun x => by
          cases dbmBranchBits k' (encM x) a b with
          | nil => rfl
          | cons hd tl => cases hd <;> rfl
    have houter : ∀ (la : List (Fin (k' + 1)))
        (init : (Fin m → List Bool) → List Bool), BitPoly init →
        BitPoly (fun x => la.foldl (fun accA a =>
          (List.finRange (k' + 1)).foldl (fun accB b =>
            intAddBits accB (match dbmBranchBits k' (encM x) a b with
              | [] => encZ 0
              | _ :: encM' =>
                BitPolyFearnleySum.dSumDBM60Bits k' (d + 1) encM'
                  (BitPolyFearnleySum.dPolyElimLast60Bits k' d (encP x)
                    (BitPolyFearnleySum.dPolyBoundBits k' (dbmLoOffsetBits k' (encM x) a) a)
                    (BitPolyFearnleySum.dPolyBoundBits k' (dbmHiOffsetBits k' (encM x) b) b)))) accA) (init x)) := by
      intro la
      induction la with
      | nil => intro init h; exact h
      | cons a as ih =>
        intro init h
        exact ih _ (hinner a (List.finRange (k' + 1)) init h)
    exact houter (List.finRange (k' + 1)) _ (BitPoly.const (encZ 0))

theorem dSumDBM60Bits_eq :
    ∀ (k d : ℕ) (M : DBM k) (P : DPoly k),
      dSumDBM60Bits k d (encodeDBM M) (encodeDPoly k d P) = encZ (dSumDBM60 k d M P)
  | 0, d, M, P => by
    unfold dSumDBM60Bits dSumDBM60 encodeDPoly monoList
    simp only [List.map_cons, List.map_nil]
    exact framedNth_encodeFramedList [encZ (P Fin.elim0)] (unaryConst 0) (by simp [unaryConst])
  | k' + 1, d, M, P => by
    unfold dSumDBM60Bits dSumDBM60
    rw [dbmLastDiagOkBits_eq]
    by_cases hdiag : M.lastDiagOk = true
    · simp only [hdiag, ↓reduceIte, bitIf]
      have hterm : ∀ (a b : Fin (k' + 1)),
          (match dbmBranchBits k' (encodeDBM M) a b with
            | [] => encZ 0
            | _ :: encM' =>
              dSumDBM60Bits k' (d + 1) encM'
                (dPolyElimLast60Bits k' d (encodeDPoly (k' + 1) d P)
                  (dPolyBoundBits k' (dbmLoOffsetBits k' (encodeDBM M) a) a)
                  (dPolyBoundBits k' (dbmHiOffsetBits k' (encodeDBM M) b) b))) =
          encZ (match M.branchDBM a b with
            | none => 0
            | some M' =>
              dSumDBM60 k' (d + 1) M'
                (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b))) := by
        intro a b
        rw [dbmBranchBits_eq]
        cases hbr : M.branchDBM a b with
        | none => rfl
        | some M' =>
          simp only [encodeOptDBM]
          rw [dbmLoOffsetBits_eq, dbmHiOffsetBits_eq, dPolyBoundBits_eq, dPolyBoundBits_eq,
              dPolyElimLast60Bits_eq, dSumDBM60Bits_eq]
      have hinner : ∀ (a : Fin (k' + 1)) (lb : List (Fin (k' + 1))) (acc : ℤ),
          lb.foldl (fun accB b =>
            intAddBits accB (match dbmBranchBits k' (encodeDBM M) a b with
              | [] => encZ 0
              | _ :: encM' =>
                dSumDBM60Bits k' (d + 1) encM'
                  (dPolyElimLast60Bits k' d (encodeDPoly (k' + 1) d P)
                    (dPolyBoundBits k' (dbmLoOffsetBits k' (encodeDBM M) a) a)
                    (dPolyBoundBits k' (dbmHiOffsetBits k' (encodeDBM M) b) b)))) (encZ acc) =
          encZ (acc + (lb.map fun b =>
            match M.branchDBM a b with
            | none => 0
            | some M' =>
              dSumDBM60 k' (d + 1) M'
                (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b))).sum) := by
        intro a lb; induction lb with
        | nil => intro acc; simp
        | cons b bs ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, hterm a b, intAddBits_eq, ih, add_assoc]
      have houter : ∀ (la : List (Fin (k' + 1))) (acc : ℤ),
          la.foldl (fun accA a =>
            (List.finRange (k' + 1)).foldl (fun accB b =>
              intAddBits accB (match dbmBranchBits k' (encodeDBM M) a b with
                | [] => encZ 0
                | _ :: encM' =>
                  dSumDBM60Bits k' (d + 1) encM'
                    (dPolyElimLast60Bits k' d (encodeDPoly (k' + 1) d P)
                      (dPolyBoundBits k' (dbmLoOffsetBits k' (encodeDBM M) a) a)
                      (dPolyBoundBits k' (dbmHiOffsetBits k' (encodeDBM M) b) b)))) accA) (encZ acc) =
          encZ (acc + (la.map fun a =>
            ∑ b : Fin (k' + 1),
              match M.branchDBM a b with
              | none => 0
              | some M' =>
                dSumDBM60 k' (d + 1) M'
                  (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b))).sum) := by
        intro la; induction la with
        | nil => intro acc; simp
        | cons a as ih =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          rw [hinner a (List.finRange (k' + 1)) acc, ih, add_assoc]
          have hfin : (List.map (fun b => match M.branchDBM a b with
            | none => 0
            | some M' => dSumDBM60 k' (d + 1) M'
                (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b)))
            (List.finRange (k' + 1))).sum =
            ∑ b, match M.branchDBM a b with
            | none => 0
            | some M' => dSumDBM60 k' (d + 1) M'
                (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b)) := by
            rw [Fin.sum_univ_def]
          rw [hfin]
      rw [houter (List.finRange (k' + 1)) 0, zero_add]
      have hfin2 : (List.map (fun a => ∑ b, match M.branchDBM a b with
        | none => 0
        | some M' => dSumDBM60 k' (d + 1) M'
            (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b)))
        (List.finRange (k' + 1))).sum =
        ∑ a, ∑ b, match M.branchDBM a b with
        | none => 0
        | some M' => dSumDBM60 k' (d + 1) M'
            (DPoly.elimLast60 k' d P (DPoly.bound M.loOffsets a) (DPoly.bound M.hiOffsets b)) := by
        rw [Fin.sum_univ_def]
      rw [hfin2]
    · have hfalse : M.lastDiagOk = false := by cases h : M.lastDiagOk <;> simp_all
      simp [hfalse, bitIf]

/-- `BitPoly` exact integer cardinality `|M.toFinset|` for `k ≤ 6`. -/
def dbmCardBits (k : ℕ) (encM : List Bool) : List Bool :=
  intFloorDivPosBits (dSumDBM60Bits k 0 encM (dPolyConstBits k 0 (encZ 1))) (natToBin (60 ^ k))

theorem BitPoly.dbmCardBits {m : ℕ} (k : ℕ) {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleySum.dbmCardBits k (encM x)) :=
  BitPoly.intFloorDivPosBits (BitPoly.dSumDBM60Bits k 0 hM (BitPoly.const _)) (BitPoly.const _)

theorem dbmCardBits_eq {k : ℕ} (hk : k ≤ 6) (M : DBM k) :
    dbmCardBits k (encodeDBM M) = encZ (M.toFinset.card : ℤ) := by
  unfold dbmCardBits
  rw [dPolyConstBits_eq, dSumDBM60Bits_eq, dSumDBM60_eq_int_sum k 0 M (DPoly.const 1) (by omega)]
  have hsum : (∑ z ∈ M.toFinset, DPoly.eval k 0 (DPoly.const 1) z) = (M.toFinset.card : ℤ) := by
    simp [DPoly.eval_const]
  rw [hsum, intFloorDivPosBits_eq _ _ (by positivity)]
  congr 1
  have hpos : ((60 ^ k : ℕ) : ℤ) ≠ 0 := by positivity
  rw [show (60 : ℤ) ^ k = ((60 ^ k : ℕ) : ℤ) by push_cast; rfl]
  exact Int.mul_ediv_cancel_left _ hpos

/-- `BitPoly` exact integer coordinate sum `∑ z ∈ M.toFinset, z i` for `k ≤ 5`. -/
def dbmSumCoordBits (k : ℕ) (i : Fin k) (encM : List Bool) : List Bool :=
  intFloorDivPosBits (dSumDBM60Bits k 1 encM (dPolyVarBits k 1 i)) (natToBin (60 ^ k))

theorem BitPoly.dbmSumCoordBits {m : ℕ} (k : ℕ) (i : Fin k)
    {encM : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleySum.dbmSumCoordBits k i (encM x)) :=
  BitPoly.intFloorDivPosBits (BitPoly.dSumDBM60Bits k 1 hM (BitPoly.const _)) (BitPoly.const _)

theorem dbmSumCoordBits_eq {k : ℕ} (hk : k ≤ 5) (i : Fin k) (M : DBM k) :
    dbmSumCoordBits k i (encodeDBM M) = encZ (∑ z ∈ M.toFinset, z i) := by
  unfold dbmSumCoordBits dPolyVarBits
  rw [dSumDBM60Bits_eq, dSumDBM60_eq_int_sum k 1 M (DPoly.var i) (by omega)]
  have hsum : (∑ z ∈ M.toFinset, DPoly.eval k 1 (DPoly.var i) z) = ∑ z ∈ M.toFinset, z i := by
    apply Finset.sum_congr rfl; intro z _; exact DPoly.eval_var (le_refl 1) i z
  rw [hsum, intFloorDivPosBits_eq _ _ (by positivity)]
  congr 1
  have hpos : ((60 ^ k : ℕ) : ℤ) ≠ 0 := by positivity
  rw [show (60 : ℤ) ^ k = ((60 ^ k : ℕ) : ℤ) by push_cast; rfl]
  exact Int.mul_ediv_cancel_left _ hpos

end BitPolyFearnleySum
end EntropyGames.TM2
