import EntropyGames.TM2.BitPolyDyadicBits
import EntropyGames.MachineRealization

/-!
# Stage E4a: Prefix-Free Input Parsing & Parameter Extraction in `BitPoly`

This module implements `BitPoly` parsers for the explicit binary encoding
`encodeBundledOracleInput inp` defined in `EntropyGames.MachineRealization`:
- `binToUnaryCapped`: converts a binary natural number `b` to unary of length `min (binVal b) bound.length`.
- Stream skippers and indexers for `encodeNat`, `encodeRat`, `encodeList encodeNat`,
  `encodeList (encodeList encodeNat)`, and `encodeList encodeRat`.
- Exact unary parameter extractors for `n`, `m`, `r`, `L = explicitIntGameSize G`,
  `b = canonicalBitWidth G`, `k = canonicalDyadicK G`, `fpH`, `fpShift`, `fpExpPairs`,
  `fpLogTerms`, `fpPrec`, fixed-point working width `w_u`, and Faddeev width `wFad_u`.
-/

namespace EntropyGames
namespace TM2
namespace BitPolyInputParse

set_option autoImplicit false

open EntropyGames.TM2.BitPolyAlgebra
open EntropyGames.TM2.BitPolyArith
open EntropyGames.BitPolyFaddeev
open EntropyGames.TM2.BitPolyDyadic
open EntropyGames.TM2.BitPolyDyadicBits

private lemma tupleLen_le_fin {m : ℕ} (v : Fin m → List Bool) (i : Fin m) :
    (v i).length ≤ tupleLen v := by
  unfold tupleLen
  exact Finset.single_le_sum (f := fun j => (v j).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-! ## 1. Capped Binary-to-Unary Conversion -/

/-- Convert a little-endian binary number `b` to unary of length `min (binVal b) bound.length`. -/
def binToUnaryCapped (bound b : List Bool) : List Bool :=
  let w := bound ++ b ++ [true]
  fixedLoop (fun _ acc =>
    let cur := unaryToBinLoop acc
    bitIf (ltBits w cur b) (true :: acc) acc) [] bound

theorem binToUnaryCapped_length_le (bound b : List Bool) :
    (binToUnaryCapped bound b).length ≤ bound.length := by
  unfold binToUnaryCapped
  dsimp only
  generalize hw : bound ++ b ++ [true] = w
  clear hw
  induction bound with
  | nil => simp [fixedLoop]
  | cons _ bs ih =>
    simp only [fixedLoop, List.length_cons]
    rw [ltBits_eq]
    split_ifs <;> simp only [bitIf_true, bitIf_false, List.length_cons] <;> omega

theorem binToUnaryCapped_length (bound b : List Bool) :
    (binToUnaryCapped bound b).length = min (binVal b) bound.length := by
  unfold binToUnaryCapped
  dsimp only
  have hgen : ∀ (c : List Bool), c.length ≤ bound.length →
      (fixedLoop (fun _ acc =>
        bitIf (ltBits (bound ++ b ++ [true]) (unaryToBinLoop acc) b) (true :: acc) acc) [] c).length =
      min (binVal b) c.length := by
    intro c
    induction c with
    | nil => intro _; simp [fixedLoop]
    | cons _ cs ih =>
      intro hcs
      have hcs' : cs.length ≤ bound.length := by simp only [List.length_cons] at hcs; omega
      have hih := ih hcs'
      set acc := fixedLoop (fun _ acc =>
        bitIf (ltBits (bound ++ b ++ [true]) (unaryToBinLoop acc) b) (true :: acc) acc) [] cs
      have hacc_len : acc.length = min (binVal b) cs.length := hih
      have hw_len : (bound ++ b ++ [true]).length = bound.length + b.length + 1 := by simp [Nat.add_assoc]
      have hcur_len : (unaryToBinLoop acc).length ≤ (bound ++ b ++ [true]).length := by
        have h1 := unaryToBinLoop_length acc
        have h2 : acc.length ≤ cs.length := by rw [hacc_len]; exact Nat.min_le_right _ _
        omega
      have hb_len : b.length ≤ (bound ++ b ++ [true]).length := by omega
      simp only [fixedLoop, List.length_cons]
      change (bitIf (ltBits (bound ++ b ++ [true]) (unaryToBinLoop acc) b) (true :: acc) acc).length = _
      rw [ltBits_eq, List.take_of_length_le hcur_len, List.take_of_length_le hb_len, unaryToBinLoop_val]
      split_ifs with hlt
      · rw [bitIf_true, List.length_cons, hacc_len]
        have : acc.length < binVal b := hlt
        omega
      · rw [bitIf_false, hacc_len]
        have : binVal b ≤ acc.length := Nat.le_of_not_lt hlt
        omega
  exact hgen bound le_rfl

theorem binToUnaryCapped_eq_val {bound b : List Bool} (h : binVal b ≤ bound.length) :
    (binToUnaryCapped bound b).length = binVal b := by
  rw [binToUnaryCapped_length, Nat.min_eq_left h]

theorem binToUnaryCapped_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => binToUnaryCapped (v 0) (v 1)) := by
  unfold binToUnaryCapped
  dsimp only
  have hstep : BitPoly (fun s : Fin 4 → List Bool =>
      bitIf (ltBits (s 2 ++ s 3 ++ [true]) (unaryToBinLoop (s 1)) (s 3)) (true :: s 1) (s 1)) :=
    BitPoly.bitIf
      (BitPoly.ltBits
        (BitPoly.append (BitPoly.append (BitPoly.proj 2) (BitPoly.proj 3)) (BitPoly.const [true]))
        (BitPoly.unaryToBin (BitPoly.proj 1))
        (BitPoly.proj 3))
      (BitPoly.cons true (BitPoly.proj 1))
      (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.const []) hstep (fun c v => by
    change (fixedLoop (fun _ acc =>
      bitIf (ltBits (v 0 ++ v 1 ++ [true]) (unaryToBinLoop acc) (v 1)) (true :: acc) acc) [] c).length ≤ _
    have hle : ∀ (d : List Bool), (fixedLoop (fun _ acc =>
      bitIf (ltBits (v 0 ++ v 1 ++ [true]) (unaryToBinLoop acc) (v 1)) (true :: acc) acc) [] d).length ≤ d.length := by
      intro d
      induction d with
      | nil => simp [fixedLoop]
      | cons _ ds ih =>
        simp only [fixedLoop, List.length_cons]
        rw [ltBits_eq]
        split_ifs <;> simp only [bitIf_true, bitIf_false, List.length_cons] <;> omega
    have h1 := hle c
    simp only [one_mul, pow_one]
    omega)

theorem binToUnaryCapped_bitPoly {m : ℕ} {bound b : (Fin m → List Bool) → List Bool}
    (hbound : BitPoly bound) (hb : BitPoly b) :
    BitPoly (fun v => binToUnaryCapped (bound v) (b v)) :=
  BitPoly.comp2 binToUnaryCapped_bitPoly2 hbound hb

/-! ## 2. Prefix-Free Stream Skippers & Indexers -/

/-- Skip `k_u.length` prefix-free encoded naturals from stream `xs`. -/
def skipNats (k_u xs : List Bool) : List Bool :=
  fixedLoop (fun _ acc => decodePrefixNatRest acc) xs k_u

theorem skipNats_length_le (k_u xs : List Bool) : (skipNats k_u xs).length ≤ xs.length := by
  unfold skipNats
  induction k_u with
  | nil => simp [fixedLoop]
  | cons _ ks ih =>
    simp only [fixedLoop]
    exact le_trans (decodePrefixNatRest_length_le _) ih

theorem skipNats_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => skipNats (v 0) (v 1)) := by
  unfold skipNats
  have hstep : BitPoly (fun s : Fin 4 → List Bool => decodePrefixNatRest (s 1)) :=
    BitPoly.decodePrefixNatRest (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.proj 1) hstep (fun c v => by
    change (skipNats c (v 1)).length ≤ _
    have h1 := skipNats_length_le c (v 1)
    have h2 : (v 1).length ≤ tupleLen v := tupleLen_le_fin v 1
    simp only [one_mul, pow_one]; omega)

theorem skipNats_bitPoly {m : ℕ} {k_u xs : (Fin m → List Bool) → List Bool}
    (hk : BitPoly k_u) (hxs : BitPoly xs) :
    BitPoly (fun v => skipNats (k_u v) (xs v)) :=
  BitPoly.comp2 skipNats_bitPoly2 hk hxs

theorem skipNats_flatMap_encodeNat (l : List ℕ) (rest : List Bool) (k_u : List Bool)
    (hk : k_u.length ≤ l.length) :
    skipNats k_u (l.flatMap EntropyGames.encodeNat ++ rest) =
      (l.drop k_u.length).flatMap EntropyGames.encodeNat ++ rest := by
  induction k_u generalizing l with
  | nil => simp [skipNats, fixedLoop]
  | cons b ks ih =>
    simp only [List.length_cons] at hk ⊢
    have hstep : skipNats (b :: ks) (l.flatMap EntropyGames.encodeNat ++ rest) =
        decodePrefixNatRest (skipNats ks (l.flatMap EntropyGames.encodeNat ++ rest)) := rfl
    rw [hstep, ih l (by omega)]
    have hne : l.drop ks.length ≠ [] := by
      intro hempty
      have hlen := congrArg List.length hempty
      rw [List.length_drop, List.length_nil] at hlen; omega
    obtain ⟨a, tl, hdrop⟩ : ∃ a tl, l.drop ks.length = a :: tl := List.exists_cons_of_ne_nil hne
    have hdrop1 : l.drop (ks.length + 1) = tl := by
      rw [← List.tail_drop, hdrop]; rfl
    rw [hdrop, hdrop1, List.flatMap_cons, List.append_assoc, decodePrefixNatRest_encodeNat_append]

/-- Decode the length of a leading `encodeList` in unary (capped by `xs.length`). -/
def decodeListLenUnary (xs : List Bool) : List Bool :=
  binToUnaryCapped xs (decodePrefixNatVal xs)

theorem decodeListLenUnary_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => decodeListLenUnary (xs v)) :=
  binToUnaryCapped_bitPoly hxs (BitPoly.decodePrefixNatVal hxs)

private lemma encodeList_len_le_bitlen {α : Type*} {enc : α → List Bool}
    (hge : ∀ x, 1 ≤ (enc x).length) (l : List α) (rest : List Bool) :
    l.length ≤ (EntropyGames.encodeList enc l ++ rest).length := by
  rw [List.length_append, encodeList_length]
  have hsum : l.length ≤ (l.map (fun x => (enc x).length)).sum := by
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := hge a; omega
  omega

theorem decodeListLenUnary_encodeList {α : Type*} {enc : α → List Bool}
    (hge : ∀ x, 1 ≤ (enc x).length) (l : List α) (rest : List Bool) :
    (decodeListLenUnary (EntropyGames.encodeList enc l ++ rest)).length = l.length := by
  unfold decodeListLenUnary EntropyGames.encodeList
  rw [List.append_assoc, decodePrefixNatVal_encodeNat_append]
  rw [binToUnaryCapped_eq_val]
  · exact binVal_natToBin l.length
  · rw [binVal_natToBin]
    have h := encodeList_len_le_bitlen hge l rest
    simpa only [EntropyGames.encodeList, List.append_assoc] using h

/-- Skip one prefix-free `encodeList encodeNat` from stream `xs`. -/
def skipNatList (xs : List Bool) : List Bool :=
  skipNats (decodeListLenUnary xs) (decodePrefixNatRest xs)

theorem skipNatList_length_le (xs : List Bool) : (skipNatList xs).length ≤ xs.length :=
  le_trans (skipNats_length_le _ _) (decodePrefixNatRest_length_le _)

theorem skipNatList_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => skipNatList (xs v)) :=
  skipNats_bitPoly (decodeListLenUnary_bitPoly hxs) (BitPoly.decodePrefixNatRest hxs)

theorem skipNatList_encodeList (l : List ℕ) (rest : List Bool) :
    skipNatList (EntropyGames.encodeList EntropyGames.encodeNat l ++ rest) = rest := by
  unfold skipNatList
  have hlen : (decodeListLenUnary (EntropyGames.encodeList EntropyGames.encodeNat l ++ rest)).length = l.length :=
    decodeListLenUnary_encodeList (fun x => le_trans (by norm_num) (encodeNat_length_ge_two x)) l rest
  have hrest : decodePrefixNatRest (EntropyGames.encodeList EntropyGames.encodeNat l ++ rest) =
      l.flatMap EntropyGames.encodeNat ++ rest := by
    unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]
  rw [hrest, skipNats_flatMap_encodeNat l rest _ (le_of_eq hlen), hlen, List.drop_length, List.flatMap_nil, List.nil_append]

/-- Skip `k_u.length` prefix-free `encodeList encodeNat` lists from stream `xs`. -/
def skipNatLists (k_u xs : List Bool) : List Bool :=
  fixedLoop (fun _ acc => skipNatList acc) xs k_u

theorem skipNatLists_length_le (k_u xs : List Bool) : (skipNatLists k_u xs).length ≤ xs.length := by
  unfold skipNatLists
  induction k_u with
  | nil => simp [fixedLoop]
  | cons _ ks ih =>
    simp only [fixedLoop]
    exact le_trans (skipNatList_length_le _) ih

theorem skipNatLists_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => skipNatLists (v 0) (v 1)) := by
  unfold skipNatLists
  have hstep : BitPoly (fun s : Fin 4 → List Bool => skipNatList (s 1)) :=
    skipNatList_bitPoly (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.proj 1) hstep (fun c v => by
    change (skipNatLists c (v 1)).length ≤ _
    have h1 := skipNatLists_length_le c (v 1)
    have h2 : (v 1).length ≤ tupleLen v := tupleLen_le_fin v 1
    simp only [one_mul, pow_one]; omega)

theorem skipNatLists_bitPoly {m : ℕ} {k_u xs : (Fin m → List Bool) → List Bool}
    (hk : BitPoly k_u) (hxs : BitPoly xs) :
    BitPoly (fun v => skipNatLists (k_u v) (xs v)) :=
  BitPoly.comp2 skipNatLists_bitPoly2 hk hxs

theorem skipNatLists_flatMap_encodeList (ls : List (List ℕ)) (rest : List Bool) (k_u : List Bool)
    (hk : k_u.length ≤ ls.length) :
    skipNatLists k_u (ls.flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest) =
      (ls.drop k_u.length).flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest := by
  induction k_u generalizing ls with
  | nil => simp [skipNatLists, fixedLoop]
  | cons b ks ih =>
    simp only [List.length_cons] at hk ⊢
    have hstep : skipNatLists (b :: ks) (ls.flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest) =
        skipNatList (skipNatLists ks (ls.flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest)) := rfl
    rw [hstep, ih ls (by omega)]
    have hne : ls.drop ks.length ≠ [] := by
      intro hempty
      have hlen := congrArg List.length hempty
      rw [List.length_drop, List.length_nil] at hlen; omega
    obtain ⟨a, tl, hdrop⟩ : ∃ a tl, ls.drop ks.length = a :: tl := List.exists_cons_of_ne_nil hne
    have hdrop1 : ls.drop (ks.length + 1) = tl := by
      rw [← List.tail_drop, hdrop]; rfl
    rw [hdrop, hdrop1, List.flatMap_cons, List.append_assoc, skipNatList_encodeList]

/-- Skip one prefix-free `encodeList (encodeList encodeNat)` from stream `xs`. -/
def skipNatListList (xs : List Bool) : List Bool :=
  skipNatLists (decodeListLenUnary xs) (decodePrefixNatRest xs)

theorem skipNatListList_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => skipNatListList (xs v)) :=
  skipNatLists_bitPoly (decodeListLenUnary_bitPoly hxs) (BitPoly.decodePrefixNatRest hxs)

theorem skipNatListList_encodeList (ls : List (List ℕ)) (rest : List Bool) :
    skipNatListList (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest) = rest := by
  unfold skipNatListList
  have hge : ∀ l : List ℕ, 1 ≤ (EntropyGames.encodeList EntropyGames.encodeNat l).length := fun l => by
    rw [encodeList_length]; have := encodeNat_length_ge_two l.length; omega
  have hlen : (decodeListLenUnary (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest)).length = ls.length :=
    decodeListLenUnary_encodeList hge ls rest
  have hrest : decodePrefixNatRest (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest) =
      ls.flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest := by
    unfold EntropyGames.encodeList
    rw [List.append_assoc, decodePrefixNatRest_encodeNat_append]
  rw [hrest, skipNatLists_flatMap_encodeList ls rest _ (le_of_eq hlen), hlen, List.drop_length, List.flatMap_nil, List.nil_append]

/-- Read the `i_u.length`-th natural number (in little-endian binary) from an encoded `List ℕ`. -/
def nthNatInList (xs i_u : List Bool) : List Bool :=
  decodePrefixNatVal (skipNats i_u (decodePrefixNatRest xs))

theorem nthNatInList_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => nthNatInList (xs v) (i_u v)) :=
  BitPoly.decodePrefixNatVal (skipNats_bitPoly hi (BitPoly.decodePrefixNatRest hxs))

theorem nthNatInList_encodeList (l : List ℕ) (rest : List Bool) (i_u : List Bool)
    (hi : i_u.length < l.length) :
    nthNatInList (EntropyGames.encodeList EntropyGames.encodeNat l ++ rest) i_u =
      natToBin (l[i_u.length]'hi) := by
  unfold nthNatInList EntropyGames.encodeList
  rw [List.append_assoc, decodePrefixNatRest_encodeNat_append,
    skipNats_flatMap_encodeNat l rest i_u (Nat.le_of_lt hi)]
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc, decodePrefixNatVal_encodeNat_append]

/-- Return the stream starting at the `i_u.length`-th inner list of an encoded `List (List ℕ)`. -/
def nthNatListStream (xs i_u : List Bool) : List Bool :=
  skipNatLists i_u (decodePrefixNatRest xs)

theorem nthNatListStream_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => nthNatListStream (xs v) (i_u v)) :=
  skipNatLists_bitPoly hi (BitPoly.decodePrefixNatRest hxs)

theorem nthNatListStream_encodeList (ls : List (List ℕ)) (rest : List Bool) (i_u : List Bool)
    (hi : i_u.length < ls.length) :
    ∃ rest', nthNatListStream (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest) i_u =
      EntropyGames.encodeList EntropyGames.encodeNat (ls[i_u.length]'hi) ++ rest' := by
  unfold nthNatListStream
  have hhead : EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest =
      EntropyGames.encodeNat ls.length ++ (ls.flatMap (EntropyGames.encodeList EntropyGames.encodeNat) ++ rest) := by
    simp only [EntropyGames.encodeList, List.append_assoc]
  rw [hhead, decodePrefixNatRest_encodeNat_append,
    skipNatLists_flatMap_encodeList ls rest i_u (Nat.le_of_lt hi),
    List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]
  exact ⟨_, rfl⟩

/-- Read entry `(p_u.length, j_u.length)` (in little-endian binary) from an encoded `List (List ℕ)`. -/
def nthEntryInMatrix (xs p_u j_u : List Bool) : List Bool :=
  nthNatInList (nthNatListStream xs p_u) j_u

theorem nthEntryInMatrix_bitPoly {m : ℕ} {xs p_u j_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hp : BitPoly p_u) (hj : BitPoly j_u) :
    BitPoly (fun v => nthEntryInMatrix (xs v) (p_u v) (j_u v)) :=
  nthNatInList_bitPoly (nthNatListStream_bitPoly hxs hp) hj

theorem nthEntryInMatrix_encodeList (ls : List (List ℕ)) (rest : List Bool) (p_u j_u : List Bool)
    (hp : p_u.length < ls.length) (hj : j_u.length < (ls[p_u.length]'hp).length) :
    nthEntryInMatrix (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) ls ++ rest) p_u j_u =
      natToBin ((ls[p_u.length]'hp)[j_u.length]'hj) := by
  unfold nthEntryInMatrix
  obtain ⟨rest', hst⟩ := nthNatListStream_encodeList ls rest p_u hp
  rw [hst]
  exact nthNatInList_encodeList _ rest' j_u hj

/-! ### Rational List Parsing -/

/-- Skip one prefix-free `encodeRat` from stream `xs`. -/
def skipRat (xs : List Bool) : List Bool :=
  decodePrefixNatRest (decodePrefixNatRest xs.tail)

theorem skipRat_length_le (xs : List Bool) : (skipRat xs).length ≤ xs.length := by
  unfold skipRat
  have h1 := decodePrefixNatRest_length_le (decodePrefixNatRest xs.tail)
  have h2 := decodePrefixNatRest_length_le xs.tail
  have h3 : xs.tail.length ≤ xs.length := by rw [List.length_tail]; exact Nat.sub_le _ _
  omega

theorem skipRat_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => skipRat (xs v)) :=
  BitPoly.decodePrefixNatRest (BitPoly.decodePrefixNatRest (BitPoly.tail hxs))

theorem skipRat_encodeRat (q : ℚ) (rest : List Bool) :
    skipRat (EntropyGames.encodeRat q ++ rest) = rest := by
  unfold skipRat EntropyGames.encodeRat EntropyGames.encodeInt
  simp only [List.cons_append, List.append_assoc, List.tail_cons, decodePrefixNatRest_encodeNat_append]

/-- Skip `k_u.length` prefix-free `encodeRat` items from stream `xs`. -/
def skipRats (k_u xs : List Bool) : List Bool :=
  fixedLoop (fun _ acc => skipRat acc) xs k_u

theorem skipRats_length_le (k_u xs : List Bool) : (skipRats k_u xs).length ≤ xs.length := by
  unfold skipRats
  induction k_u with
  | nil => simp [fixedLoop]
  | cons _ ks ih =>
    simp only [fixedLoop]
    exact le_trans (skipRat_length_le _) ih

theorem skipRats_bitPoly2 :
    BitPoly (fun v : Fin 2 → List Bool => skipRats (v 0) (v 1)) := by
  unfold skipRats
  have hstep : BitPoly (fun s : Fin 4 → List Bool => skipRat (s 1)) :=
    skipRat_bitPoly (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.proj 1) hstep (fun c v => by
    change (skipRats c (v 1)).length ≤ _
    have h1 := skipRats_length_le c (v 1)
    have h2 : (v 1).length ≤ tupleLen v := tupleLen_le_fin v 1
    simp only [one_mul, pow_one]; omega)

theorem skipRats_bitPoly {m : ℕ} {k_u xs : (Fin m → List Bool) → List Bool}
    (hk : BitPoly k_u) (hxs : BitPoly xs) :
    BitPoly (fun v => skipRats (k_u v) (xs v)) :=
  BitPoly.comp2 skipRats_bitPoly2 hk hxs

theorem skipRats_flatMap_encodeRat (qs : List ℚ) (rest : List Bool) (k_u : List Bool)
    (hk : k_u.length ≤ qs.length) :
    skipRats k_u (qs.flatMap EntropyGames.encodeRat ++ rest) =
      (qs.drop k_u.length).flatMap EntropyGames.encodeRat ++ rest := by
  induction k_u generalizing qs with
  | nil => simp [skipRats, fixedLoop]
  | cons b ks ih =>
    simp only [List.length_cons] at hk ⊢
    have hstep : skipRats (b :: ks) (qs.flatMap EntropyGames.encodeRat ++ rest) =
        skipRat (skipRats ks (qs.flatMap EntropyGames.encodeRat ++ rest)) := rfl
    rw [hstep, ih qs (by omega)]
    have hne : qs.drop ks.length ≠ [] := by
      intro hempty
      have hlen := congrArg List.length hempty
      rw [List.length_drop, List.length_nil] at hlen; omega
    obtain ⟨q, tl, hdrop⟩ : ∃ q tl, qs.drop ks.length = q :: tl := List.exists_cons_of_ne_nil hne
    have hdrop1 : qs.drop (ks.length + 1) = tl := by
      rw [← List.tail_drop, hdrop]; rfl
    rw [hdrop, hdrop1, List.flatMap_cons, List.append_assoc, skipRat_encodeRat]

/-- Read the numerator magnitude (little-endian binary) of the `i_u.length`-th rational in an encoded `List ℚ`. -/
def nthRatNumInList (xs i_u : List Bool) : List Bool :=
  decodePrefixNatVal (skipRats i_u (decodePrefixNatRest xs)).tail

/-- Read the denominator (little-endian binary) of the `i_u.length`-th rational in an encoded `List ℚ`. -/
def nthRatDenInList (xs i_u : List Bool) : List Bool :=
  decodePrefixNatVal (decodePrefixNatRest (skipRats i_u (decodePrefixNatRest xs)).tail)

theorem nthRatNumInList_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => nthRatNumInList (xs v) (i_u v)) :=
  BitPoly.decodePrefixNatVal (BitPoly.tail (skipRats_bitPoly hi (BitPoly.decodePrefixNatRest hxs)))

theorem nthRatDenInList_bitPoly {m : ℕ} {xs i_u : (Fin m → List Bool) → List Bool}
    (hxs : BitPoly xs) (hi : BitPoly i_u) :
    BitPoly (fun v => nthRatDenInList (xs v) (i_u v)) :=
  BitPoly.decodePrefixNatVal (BitPoly.decodePrefixNatRest
    (BitPoly.tail (skipRats_bitPoly hi (BitPoly.decodePrefixNatRest hxs))))

theorem nthRatNumInList_encodeList (qs : List ℚ) (rest : List Bool) (i_u : List Bool)
    (hi : i_u.length < qs.length) :
    nthRatNumInList (EntropyGames.encodeList EntropyGames.encodeRat qs ++ rest) i_u =
      natToBin (qs[i_u.length]'hi).num.natAbs := by
  unfold nthRatNumInList EntropyGames.encodeList
  rw [List.append_assoc, decodePrefixNatRest_encodeNat_append,
    skipRats_flatMap_encodeRat qs rest i_u (Nat.le_of_lt hi)]
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]
  unfold EntropyGames.encodeRat EntropyGames.encodeInt
  simp only [List.cons_append, List.append_assoc, List.tail_cons, decodePrefixNatVal_encodeNat_append]

theorem nthRatDenInList_encodeList (qs : List ℚ) (rest : List Bool) (i_u : List Bool)
    (hi : i_u.length < qs.length) :
    nthRatDenInList (EntropyGames.encodeList EntropyGames.encodeRat qs ++ rest) i_u =
      natToBin (qs[i_u.length]'hi).den := by
  unfold nthRatDenInList EntropyGames.encodeList
  rw [List.append_assoc, decodePrefixNatRest_encodeNat_append,
    skipRats_flatMap_encodeRat qs rest i_u (Nat.le_of_lt hi)]
  rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]
  unfold EntropyGames.encodeRat EntropyGames.encodeInt
  simp only [List.cons_append, List.append_assoc, List.tail_cons, decodePrefixNatRest_encodeNat_append,
    decodePrefixNatVal_encodeNat_append]

/-! ## 3. Top-Level Game Stream & Parameter Extractors -/

def parseN_u (xs : List Bool) : List Bool := binToUnaryCapped xs (decodePrefixNatVal xs)
def parseR1 (xs : List Bool) : List Bool := decodePrefixNatRest xs
def parseM_u (xs : List Bool) : List Bool := binToUnaryCapped xs (decodePrefixNatVal (parseR1 xs))
def parseR2 (xs : List Bool) : List Bool := decodePrefixNatRest (parseR1 xs)
def parseR_u (xs : List Bool) : List Bool := binToUnaryCapped xs (decodePrefixNatVal (parseR2 xs))

def parseNextTStream (xs : List Bool) : List Bool := decodePrefixNatRest (parseR2 xs)
def parseNextPStream (xs : List Bool) : List Bool := skipNatListList (parseNextTStream xs)
def parseWeightStream (xs : List Bool) : List Bool := skipNatListList (parseNextPStream xs)
def parseOracleStream (xs : List Bool) : List Bool := skipNatListList (parseWeightStream xs)

/-- Exact unary length `L = explicitIntGameSize G`. -/
def parseL_u (xs : List Bool) : List Bool := dropUnary (parseOracleStream xs) xs

/-- Exact unary `b = canonicalBitWidth G = 2 * L + 1`. -/
def parseB_u (xs : List Bool) : List Bool := parseL_u xs ++ parseL_u xs ++ [true]

/-- Exact unary `k = canonicalDyadicK G = 4 * n^2 * (b + 1) + 2 * b + 2 * n + 10`. -/
def parseK_u (xs : List Bool) : List Bool :=
  let n_u := parseN_u xs
  let b_u := parseB_u xs
  let n2 := unaryMul n_u n_u
  let t1 := unaryMul (List.replicate 4 true) (unaryMul n2 (true :: b_u))
  t1 ++ b_u ++ b_u ++ n_u ++ n_u ++ List.replicate 10 true

/-- Exact unary `fpH k b = k + b + 6`. -/
def parseH_u (xs : List Bool) : List Bool :=
  parseK_u xs ++ parseB_u xs ++ List.replicate 6 true

/-- Exact unary `fpShift k b = Nat.log 2 (2 * fpH k b) + 1`. -/
def parseMShift_u (xs : List Bool) : List Bool :=
  let h_u := parseH_u xs
  stripTrailingFalse (unaryToBinLoop (h_u ++ h_u))

/-- Exact unary `fpExpPairs k b = k + b + 16`. -/
def parseNExp_u (xs : List Bool) : List Bool :=
  parseK_u xs ++ parseB_u xs ++ List.replicate 16 true

/-- Exact unary `fpLogTerms k b = k + b + 10`. -/
def parseMLog_u (xs : List Bool) : List Bool :=
  parseK_u xs ++ parseB_u xs ++ List.replicate 10 true

/-- Exact unary `fpPrec k b = 3 * (k + b) + 30`. -/
def parseP_u (xs : List Bool) : List Bool :=
  let k_u := parseK_u xs
  let b_u := parseB_u xs
  k_u ++ k_u ++ k_u ++ b_u ++ b_u ++ b_u ++ List.replicate 30 true

/-- Fixed-point working bit-width `w_u` dominating `xs.length` and `2*(P+k+b)+64`. -/
def parseW_u (xs : List Bool) : List Bool :=
  let p_u := parseP_u xs
  let k_u := parseK_u xs
  let b_u := parseB_u xs
  xs ++ p_u ++ p_u ++ k_u ++ k_u ++ b_u ++ b_u ++ List.replicate 64 true

/-- Faddeev-LeVerrier signed bit-width `n * (2 * L + b + 1) + 2`. -/
def parseWFad_u (xs : List Bool) : List Bool :=
  let n_u := parseN_u xs
  let L_u := parseL_u xs
  let b_u := parseB_u xs
  unaryMul n_u (L_u ++ L_u ++ b_u ++ [true]) ++ [true, true]

/-! ### `BitPoly` Membership of All Parameter Extractors -/

theorem parseN_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseN_u (xs v)) :=
  binToUnaryCapped_bitPoly hxs (BitPoly.decodePrefixNatVal hxs)

theorem parseR1_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseR1 (xs v)) :=
  BitPoly.decodePrefixNatRest hxs

theorem parseM_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseM_u (xs v)) :=
  binToUnaryCapped_bitPoly hxs (BitPoly.decodePrefixNatVal (parseR1_bitPoly hxs))

theorem parseR2_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseR2 (xs v)) :=
  BitPoly.decodePrefixNatRest (parseR1_bitPoly hxs)

theorem parseR_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseR_u (xs v)) :=
  binToUnaryCapped_bitPoly hxs (BitPoly.decodePrefixNatVal (parseR2_bitPoly hxs))

theorem parseNextTStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseNextTStream (xs v)) :=
  BitPoly.decodePrefixNatRest (parseR2_bitPoly hxs)

theorem parseNextPStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseNextPStream (xs v)) :=
  skipNatListList_bitPoly (parseNextTStream_bitPoly hxs)

theorem parseWeightStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseWeightStream (xs v)) :=
  skipNatListList_bitPoly (parseNextPStream_bitPoly hxs)

theorem parseOracleStream_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseOracleStream (xs v)) :=
  skipNatListList_bitPoly (parseWeightStream_bitPoly hxs)

theorem parseL_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseL_u (xs v)) :=
  dropUnary_bitPoly (parseOracleStream_bitPoly hxs) hxs

theorem parseB_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseB_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseL_u_bitPoly hxs) (parseL_u_bitPoly hxs)) (BitPoly.const [true])

theorem parseK_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseK_u (xs v)) := by
  unfold parseK_u; dsimp only
  have hn := parseN_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  have hn2 := BitPolyFaddeev.BitPoly.unaryMul hn hn
  have ht1 := BitPolyFaddeev.BitPoly.unaryMul (BitPoly.const (List.replicate 4 true))
    (BitPolyFaddeev.BitPoly.unaryMul hn2 (BitPoly.cons true hb))
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append ht1 hb) hb) hn) hn)
    (BitPoly.const (List.replicate 10 true))

theorem parseH_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseH_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseK_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 6 true))

theorem parseMShift_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseMShift_u (xs v)) :=
  BitPoly.stripTrailingFalse (BitPoly.unaryToBin
    (BitPoly.append (parseH_u_bitPoly hxs) (parseH_u_bitPoly hxs)))

theorem parseNExp_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseNExp_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseK_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 16 true))

theorem parseMLog_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseMLog_u (xs v)) :=
  BitPoly.append (BitPoly.append (parseK_u_bitPoly hxs) (parseB_u_bitPoly hxs))
    (BitPoly.const (List.replicate 10 true))

theorem parseP_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseP_u (xs v)) := by
  unfold parseP_u; dsimp only
  have hk := parseK_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hk hk) hk) hb) hb) hb)
    (BitPoly.const (List.replicate 30 true))

theorem parseW_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseW_u (xs v)) := by
  unfold parseW_u; dsimp only
  have hp := parseP_u_bitPoly hxs
  have hk := parseK_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append (BitPoly.append hxs hp) hp) hk) hk) hb) hb)
    (BitPoly.const (List.replicate 64 true))

theorem parseWFad_u_bitPoly {m : ℕ} {xs : (Fin m → List Bool) → List Bool} (hxs : BitPoly xs) :
    BitPoly (fun v => parseWFad_u (xs v)) := by
  unfold parseWFad_u; dsimp only
  have hn := parseN_u_bitPoly hxs
  have hL := parseL_u_bitPoly hxs
  have hb := parseB_u_bitPoly hxs
  exact BitPoly.append
    (BitPolyFaddeev.BitPoly.unaryMul hn (BitPoly.append (BitPoly.append (BitPoly.append hL hL) hb) (BitPoly.const [true])))
    (BitPoly.const [true, true])

/-! ### Exact Correctness of All Parameter Extractors on `encodeBundledOracleInput` -/

private lemma natToBin_length_eq (m : ℕ) (hm : 1 ≤ m) :
    (natToBin m).length = Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => omega
    | succ k =>
      by_cases hge2 : 2 ≤ k + 1
      · have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by norm_num)
        have hpos : 1 ≤ (k + 1) / 2 := by omega
        rw [natToBin]
        simp only [List.length_cons]
        rw [ih ((k + 1) / 2) hlt hpos]
        have hge1 : 1 ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hdiv := Nat.log_div_base 2 (k + 1)
        omega
      · have h1 : k + 1 = 1 := by omega
        rw [h1]; simp [natToBin]

theorem parseBundled_streams (inp : BundledOracleInput) :
    let xs := encodeBundledOracleInput inp
    let nextTLists := (List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val
    let nextPLists := (List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val
    let weightRows := (List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j
    let oracleList := (List.finRange inp.n).map inp.oracleVec
    (parseN_u xs).length = inp.n ∧
    (parseM_u xs).length = inp.m ∧
    (parseR_u xs).length = inp.r ∧
    parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextTLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextPLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat oracleList ∧
    parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) nextPLists ++
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat oracleList ∧
    parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat) weightRows ++
      EntropyGames.encodeList EntropyGames.encodeRat oracleList ∧
    parseOracleStream xs = EntropyGames.encodeList EntropyGames.encodeRat oracleList := by
  dsimp only
  set xs := encodeBundledOracleInput inp
  have hdom := explicitIntGameSize_dominates inp.game
  have hxs_ge : explicitIntGameSize inp.game ≤ xs.length := by
    simp only [xs, encodeBundledOracleInput, explicitIntGameSize, List.length_append]
    exact Nat.le_add_right _ _
  have hxs_eq : xs = EntropyGames.encodeNat inp.n ++ (EntropyGames.encodeNat inp.m ++
      (EntropyGames.encodeNat inp.r ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
        EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec)))))) := by
    simp only [xs, encodeBundledOracleInput, encodeIntGame, List.append_assoc]
  have hr1 : parseR1 xs = EntropyGames.encodeNat inp.m ++
      (EntropyGames.encodeNat inp.r ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
        (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
          ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
        EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec))))) := by
    unfold parseR1; rw [hxs_eq, decodePrefixNatRest_encodeNat_append]
  have hr2 : parseR2 xs = EntropyGames.encodeNat inp.r ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec)))) := by
    unfold parseR2; rw [hr1, decodePrefixNatRest_encodeNat_append]
  have hT : parseNextTStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.n).map fun i => ((inp.game.nextT i).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec))) := by
    unfold parseNextTStream; rw [hr2, decodePrefixNatRest_encodeNat_append]
  have hP : parseNextPStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.m).map fun a => ((inp.game.nextP a).sort (· ≤ ·)).map Fin.val) ++
      (EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec)) := by
    unfold parseNextPStream; rw [hT, skipNatListList_encodeList]
  have hW : parseWeightStream xs =
      EntropyGames.encodeList (EntropyGames.encodeList EntropyGames.encodeNat)
        ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j) ++
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec) := by
    unfold parseWeightStream; rw [hP, skipNatListList_encodeList]
  have hO : parseOracleStream xs =
      EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec) := by
    unfold parseOracleStream; rw [hW]
    simpa only [List.append_nil] using skipNatListList_encodeList
      ((List.finRange inp.r).map fun p => (List.finRange inp.n).map fun j => inp.game.weight p j)
      (EntropyGames.encodeList EntropyGames.encodeRat ((List.finRange inp.n).map inp.oracleVec))
  refine ⟨?_, ?_, ?_, ?_, ?_, hW, hO⟩
  · unfold parseN_u
    have hval : decodePrefixNatVal xs = natToBin inp.n := by
      rw [hxs_eq, decodePrefixNatVal_encodeNat_append]
    rw [hval, binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · unfold parseM_u
    rw [hr1, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · unfold parseR_u
    rw [hr2, decodePrefixNatVal_encodeNat_append,
      binToUnaryCapped_eq_val (by rw [binVal_natToBin]; omega), binVal_natToBin]
  · simpa only [List.append_assoc] using hT
  · simpa only [List.append_assoc] using hP

theorem parseBundled_params (inp : BundledOracleInput) :
    let xs := encodeBundledOracleInput inp
    let b := canonicalBitWidth inp.game
    let k := canonicalDyadicK inp.game
    (parseL_u xs).length = explicitIntGameSize inp.game ∧
    (parseB_u xs).length = b ∧
    (parseK_u xs).length = k ∧
    (parseH_u xs).length = fpH k b ∧
    (parseMShift_u xs).length = fpShift k b ∧
    (parseNExp_u xs).length = fpExpPairs k b ∧
    (parseMLog_u xs).length = fpLogTerms k b ∧
    (parseP_u xs).length = fpPrec k b := by
  dsimp only
  set xs := encodeBundledOracleInput inp
  obtain ⟨hn, _, _, _, _, _, hO⟩ := parseBundled_streams inp
  have hL : (parseL_u xs).length = explicitIntGameSize inp.game := by
    unfold parseL_u
    rw [dropUnary_eq, List.length_drop, hO]
    simp only [xs, encodeBundledOracleInput, explicitIntGameSize, List.length_append]
    omega
  have hb : (parseB_u xs).length = canonicalBitWidth inp.game := by
    unfold parseB_u canonicalBitWidth
    simp only [List.length_append, List.length_cons, List.length_nil, hL]; omega
  have hn' : (parseN_u xs).length = inp.n := hn
  have hk : (parseK_u xs).length = canonicalDyadicK inp.game := by
    unfold parseK_u canonicalDyadicK polyDyadicK
    simp only [List.length_append, List.length_cons, List.length_replicate, unaryMul_length, hn', hb]
    ring
  have hH : (parseH_u xs).length = fpH (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) := by
    unfold parseH_u fpH
    simp only [List.length_append, List.length_replicate, hk, hb]
  have hM : (parseMShift_u xs).length = fpShift (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) := by
    unfold parseMShift_u fpShift
    rw [stripTrailingFalse_eq_natToBin, unaryToBinLoop_val, List.length_append, hH]
    rw [show fpH (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) +
            fpH (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) =
            2 * fpH (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) by omega]
    exact natToBin_length_eq _ (by unfold fpH; omega)
  have hNExp : (parseNExp_u xs).length = fpExpPairs (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) := by
    unfold parseNExp_u fpExpPairs
    simp only [List.length_append, List.length_replicate, hk, hb]
  have hMLog : (parseMLog_u xs).length = fpLogTerms (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) := by
    unfold parseMLog_u fpLogTerms
    simp only [List.length_append, List.length_replicate, hk, hb]
  have hP : (parseP_u xs).length = fpPrec (canonicalDyadicK inp.game) (canonicalBitWidth inp.game) := by
    unfold parseP_u fpPrec
    simp only [List.length_append, List.length_replicate, hk, hb]; omega
  exact ⟨hL, hb, hk, hH, hM, hNExp, hMLog, hP⟩

end BitPolyInputParse
end TM2
end EntropyGames
