import EntropyGames.Growth.ChainBits

/-! Compress arbitrary principal sets without changing the order of their vertices. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyDyadicBits
open TM2.BitPolySolver TM2.BitPolyGreedyBits TM2.BitPolyInputParse EntropyGames.BitPolyFaddeev
set_option autoImplicit false

theorem row_poly {m : ℕ} {f : Env (m+1) → Word} {c : Env m → Word}
    (hc : BitPoly c) (hf : BitPoly f) :
    BitPoly (fun v => buildRow (fun u => f (Fin.cons u v)) (c v)) := by
  obtain ⟨C,D,h⟩ := hf.length_poly
  exact BitPoly.buildRow C D hc hf (fun u v => by
    simpa only [tupleLen_cons, Nat.add_comm u.length] using h (Fin.cons u v))

theorem select_poly :
    BitPoly (fun v : Env 3 => selectVertex (v 0) (v 1) (v 2)) := by
  have u := BitPoly.proj (m := 5) 0
  have acc := BitPoly.proj (m := 5) 1
  have bits := BitPoly.proj (m := 5) 3
  have hs : BitPoly (fun v : Env 5 =>
      bitIf (dropUnary (v 0) (v 3))
        (bitIf (uEq (prefixTrueCount (v 3) (v 0)) (v 4)) (v 0) (v 1)) (v 1)) :=
    BitPoly.bitIf (dropUnary_bitPoly u bits)
      (BitPoly.bitIf (BitPoly.uEq (prefixTrueCount_bitPoly bits u) (BitPoly.proj 4)) u acc) acc
  refine BitPoly.fixedLoop 1 1 (BitPoly.proj 0) (BitPoly.const []) hs ?_
  intro c v
  have hl : ∀ t, (selectVertex t (v 1) (v 2)).length ≤ t.length := by
    intro t
    induction t with
    | nil => exact le_rfl
    | cons b t ih =>
      unfold selectVertex at *
      rw [fixedLoop,List.length_cons]
      unfold bitIf at ih ⊢
      split
      · split <;> omega
      · omega
  rw [pow_one,one_mul]
  exact (hl c).trans (by omega)

theorem select_congr (t bits a b : Word) (h : a.length = b.length) :
    selectVertex t bits a = selectVertex t bits b := by
  unfold selectVertex
  congr 1
  funext u z
  rw [uEq_spec,uEq_spec,h]

def orderBits (x bits : Word) := prefixTrueCount bits (parseN_u x)
def selected (x bits i : Word) := selectVertex (parseN_u x) bits i
def cell (x bits w i j : Word) : Word :=
  false :: padFalse w (roundMatrixEntryBits x (selected x bits i) (selected x bits j))
def packed (x bits w : Word) := buildMat (orderBits x bits) (cell x bits w)

theorem order_poly {m : ℕ} {x bits : Env m → Word} (hx : BitPoly x) (hb : BitPoly bits) :
    BitPoly (fun v => orderBits (x v) (bits v)) :=
  prefixTrueCount_bitPoly hb (parseN_u_bitPoly hx)

theorem packed_poly :
    BitPoly (fun v : Env 3 => packed (v 0) (v 1) (v 2)) := by
  have hx := BitPoly.proj (m := 5) 2
  have hb := BitPoly.proj (m := 5) 3
  have hc : BitPoly (fun v : Env 5 => cell (v 2) (v 3) (v 4) (v 1) (v 0)) :=
    BitPoly.cons false (BitPoly.padFalse (BitPoly.proj 4)
      (roundMatrixEntryBits_bitPoly hx
        (BitPoly.comp3 select_poly (parseN_u_bitPoly hx) hb (BitPoly.proj 1))
        (BitPoly.comp3 select_poly (parseN_u_bitPoly hx) hb (BitPoly.proj 0))))
  have hrow : BitPoly (fun v : Env 4 =>
      buildRow (cell (v 1) (v 2) (v 3) (v 0)) (orderBits (v 1) (v 2))) :=
    row_poly (order_poly (BitPoly.proj 1) (BitPoly.proj 2)) hc
  exact row_poly (order_poly (BitPoly.proj 0) (BitPoly.proj 1)) hrow

variable {n : ℕ}

theorem models_elements {bits : Word} {S : Finset (Fin n)}
    (h : Models bits (fun j => j ∈ S)) (j : Fin n) (hj : j.val < bits.length) :
    bits[j.val]'hj = decide (j ∈ S) := by
  have he := h.2 (List.replicate j.val true) (by simp)
  simp only [nthBit_eq,List.length_replicate,List.getElem?_eq_getElem hj,Option.getD_some,
    Fin.eta,flag] at he
  by_cases hmem : j ∈ S <;> cases hv : bits[j.val] <;> simp_all

def subZ (A : Fin n → Fin n → ℕ) (i : Fin n) :=
  let v := reachableListComp A i
  Matrix.of fun j k : Fin v.length => (A (v.get j) (v.get k) : ℤ)

theorem packed_spec (inp : BundledOracleInput) (hv : ValidContractionAnswer inp.game inp.oracleVec)
    (A : Fin inp.n → Fin inp.n → ℕ) (i : Fin inp.n) (bits w : Word)
    (hm : Models bits (fun j => j ∈ reachableFinsetComp A i))
    (he : ∀ j k, k ∈ reachableFinsetComp A i → chosenMatrix inp j k = A j k)
    (hw : ∀ j k, A j k < 2 ^ w.length) :
    let x := encodeBundledOracleInput inp
    MatEncodes (orderBits x bits) w (packed x bits w) (subZ A i) := by
  intro x
  let S := reachableFinsetComp A i
  let vs := reachableListComp A i
  have hn := (parseBundled_streams inp).1
  have hk : (orderBits x bits).length = vs.length :=
    countMask_length S _ _ hn hm.1 (models_elements hm)
  have pick (j : Fin vs.length) (u : Word) (hu : u.length = j.val) :
      (selected x bits u).length = (vs.get j).val := by
    have h := selectVertex_length S bits (parseN_u x) u hn hm.1 (models_elements hm)
      (show u.length < vs.length by omega)
    rw [show selected x bits u = selectVertex (parseN_u x) bits u by rfl,h]
    simp only [show S.sort (· ≤ ·) = vs from rfl,hu,List.get_eq_getElem]
  apply buildMat_encodes _ w hk (cell x bits w)
  · intro u v
    simp [cell,padFalse_length]
  · intro j k u v hu hv'
    have hu' := pick j u hu
    have hv'' := pick k v hv'
    have haj : (selected x bits u).length < inp.n := hu' ▸ (vs.get j).isLt
    have hak : (selected x bits v).length < inp.n := hv'' ▸ (vs.get k).isLt
    have hentry : roundMatrixEntryBits x (selected x bits u) (selected x bits v) =
        natToBin (chosenMatrix inp ⟨_,haj⟩ ⟨_,hak⟩) :=
      roundMatrixEntryBits_eq inp hv _ _ haj hak
    have hj : (⟨_,haj⟩ : Fin inp.n) = vs.get j := Fin.ext hu'
    have hk' : (⟨_,hak⟩ : Fin inp.n) = vs.get k := Fin.ext hv''
    have hmem : vs.get k ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem vs k)
    rw [hj,hk',he _ _ hmem] at hentry
    unfold cell
    rw [hentry,sVal,padFalse_val_of_lt (by rw [binVal_natToBin]; exact hw _ _),binVal_natToBin]
    rfl
  · intro a b c d hab hcd
    unfold cell selected
    rw [select_congr _ _ _ _ hab,select_congr _ _ _ _ hcd]

end EntropyGames.Growth
