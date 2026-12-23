import EntropyGames.Growth.Padding

/-! Bit implementation of precision padding. The two copies of the number of
    People vertices in the encoding (dimension and row count) both change. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse
open TM2.BitPolyDyadicBits BitPolyFaddeev
set_option autoImplicit false

def padCount (x : Word) :=
  unaryMul (unaryMul (List.replicate 150 true) (parseN_u x)) (true :: true :: (x ++ x))

def beforeSuffix (x tail : Word) := x.take (dropUnary tail x).length

def onesRow (c : Word) :=
  codeSize c ++ buildRow (fun _ => encodeNat 1) c

def padBits (x : Word) :=
  let k := padCount x
  let rows := codeSize (parseR_u x ++ k)
  let w := parseWeightStream x
  beforeSuffix x (parseR2 x) ++ rows ++ beforeSuffix (parseNextTStream x) w ++
    rows ++ decodePrefixNatRest w ++ buildRow (fun _ => onesRow (parseN_u x)) k

theorem padCount_poly {m : ℕ} {x : Env m → Word} (h : BitPoly x) :
    BitPoly (fun v => padCount (x v)) :=
  BitPolyFaddeev.BitPoly.unaryMul
    (BitPolyFaddeev.BitPoly.unaryMul (BitPoly.const _) (parseN_u_bitPoly h))
    (BitPoly.cons true (BitPoly.cons true (BitPoly.append h h)))

theorem before_poly {m : ℕ} {x y : Env m → Word} (hx : BitPoly x) (hy : BitPoly y) :
    BitPoly (fun v => beforeSuffix (x v) (y v)) :=
  BitPoly.take (dropUnary_bitPoly hy hx) hx

theorem ones_poly {m : ℕ} {c : Env m → Word} (h : BitPoly c) :
    BitPoly (fun v => onesRow (c v)) :=
  BitPoly.append (codeSize_poly h) (row_poly h (BitPoly.const _))

private theorem copies_poly {m : ℕ} {c v : Env m → Word} (hc : BitPoly c) (hv : BitPoly v) :
    BitPoly (fun y => buildRow (fun _ => v y) (c y)) :=
  row_poly hc (BitPoly.lift1 hv)

theorem padBits_poly : BitPoly (fun v : Env 1 => padBits (v 0)) := by
  have x := BitPoly.proj (m := 1) 0
  have k := padCount_poly x
  have rows := codeSize_poly (BitPoly.append (parseR_u_bitPoly x) k)
  have w := parseWeightStream_bitPoly x
  have hdr := BitPoly.append (before_poly x (parseR2_bitPoly x)) rows
  have mid := before_poly (parseNextTStream_bitPoly x) w
  have bot := BitPoly.append (BitPoly.append (BitPoly.append hdr mid) rows)
    (BitPoly.decodePrefixNatRest w)
  exact BitPoly.append bot (copies_poly k (ones_poly (parseN_u_bitPoly x)))

private theorem constant_rows {α : Type} (enc : α → Word) (a : α) (c : Word) :
    buildRow (fun _ => enc a) c = (List.replicate c.length a).flatMap enc := by
  induction c with
  | nil => rfl
  | cons b t ih =>
    rw [buildRow,ih,List.length_cons,List.replicate_succ',List.flatMap_append,List.flatMap_singleton]

private theorem ones_spec (c : Word) :
    onesRow c = encodeList encodeNat (List.replicate c.length 1) := by
  rw [onesRow,codeSize_spec,constant_rows,encodeList,List.length_replicate]

private theorem before_spec (x y : Word) : beforeSuffix (x ++ y) y = x := by
  simp [beforeSuffix,dropUnary_eq]

variable {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))

def menusT := (List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val
def menusP := (List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val

def listsCode := encodeList (encodeList encodeNat)

theorem split_code :
    encodeIntGame G = encodeNat n ++ (encodeNat m ++ (encodeNat r ++
      (listsCode (menusT G) ++ (listsCode (menusP G) ++ listsCode (weights G))))) := by
  simp only [encodeIntGame,menusT,menusP,listsCode,weights,List.append_assoc]

theorem padBits_spec (hn : 0 < n) :
    padBits (encodeIntGame G) = encodeIntGame (padGame hn G (extra G)) := by
  let x := encodeIntGame G
  let z := listsCode (weights G)
  let t := listsCode (menusT G)
  let p := listsCode (menusP G)
  let k := extra G
  have e : x = encodeNat n ++ (encodeNat m ++ (encodeNat r ++ (t ++ (p ++ z)))) :=
    split_code G
  have h₁ : decodePrefixNatVal x = natToBin n := by
    rw [e,decodePrefixNatVal_encodeNat_append]
  have h₂ : parseR2 x = encodeNat r ++ (t ++ (p ++ z)) := by
    rw [parseR2,parseR1,e,decodePrefixNatRest_encodeNat_append,decodePrefixNatRest_encodeNat_append]
  have hn' : (parseN_u x).length = n := by
    rw [parseN_u,h₁,binToUnaryCapped_eq_val,binVal_natToBin]
    rw [binVal_natToBin]; exact (explicitIntGameSize_dominates G).1
  have hr : (parseR_u x).length = r := by
    rw [parseR_u,h₂,decodePrefixNatVal_encodeNat_append,binToUnaryCapped_eq_val,binVal_natToBin]
    rw [binVal_natToBin]; exact (explicitIntGameSize_dominates G).2.2.1
  have hk : (padCount x).length = k := by
    simp only [padCount,unaryMul_length,List.length_replicate,hn',List.length_cons,List.length_append]
    unfold k extra canonicalBitWidth explicitIntGameSize x; ring
  have ht : parseNextTStream x = t ++ (p ++ z) := by
    rw [parseNextTStream,h₂,decodePrefixNatRest_encodeNat_append]
  have hw : parseWeightStream x = z := by
    rw [parseWeightStream,parseNextPStream,ht]
    unfold t p listsCode
    rw [skipNatListList_encodeList,skipNatListList_encodeList]
  have hpre : beforeSuffix x (parseR2 x) = encodeNat n ++ encodeNat m := by
    rw [h₂,e,← List.append_assoc,before_spec]
  have hmid : beforeSuffix (parseNextTStream x) (parseWeightStream x) = t ++ p := by
    rw [ht,hw,← List.append_assoc,before_spec]
  have hz : decodePrefixNatRest z = (weights G).flatMap (encodeList encodeNat) := by
    unfold z listsCode encodeList
    rw [decodePrefixNatRest_encodeNat_append]
  have he : menusP (padGame hn G k) = menusP G := by
    unfold menusP
    apply List.map_congr_left
    exact fun a _ => sorted_padding hn G k a
  change padBits x = encodeIntGame (padGame hn G k)
  unfold padBits
  dsimp only
  rw [hpre,hmid,hw,hz,codeSize_spec,List.length_append,hr,hk,ones_spec,hn',
    constant_rows, hk, split_code,he,weights_pad]
  have hlen : (weights G).length = r := by simp [weights]
  have hte : menusT (padGame hn G k) = menusT G := rfl
  rw [hte]
  simp only [t,p,listsCode,encodeList,List.length_append,hlen,List.length_replicate,
    List.flatMap_append,List.append_assoc]

end EntropyGames.Growth
