import EntropyGames.Growth.Chains
import EntropyGames.Growth.Masks

/-! The matrix is recovered from the bundled game. The caller supplies the
    critical-state mask for the requested rate. No ordering of SCCs is needed. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse TM2.BitPolySolver
open TM2.BitPolyFearnleyPrim TM2.BitPolyDyadic
open scoped Classical
set_option autoImplicit false

def pathBit (x i j : Word) := nthBit (reachMaskBits x i) j

def nextBit (x a i j : Word) :=
  boolAnd (boolAnd (pathBit x i j) (boolNot (pathBit x j i))) (nthBit a j)

def roundBits (x marked a : Word) :=
  table (fun i => boolAnd (nthBit marked i)
    (anyBit (nextBit x a i) (parseN_u x))) (parseN_u x)

def levelBits (x marked k : Word) :=
  clampedLoop (parseN_u x) (fun _ a => roundBits x marked a) marked k

def hasBits (x marked i k : Word) :=
  anyBit (fun j => boolAnd (pathBit x i j) (nthBit (levelBits x marked k) j)) (parseN_u x)

def degreeBits (x marked i : Word) :=
  fixedLoop (fun k a => bitIf (hasBits x marked i (true :: k)) (true :: a) a)
    [] (parseN_u x)

variable {m : ℕ} {x i j a : Env m → Word}

theorem pathBit_poly (hx : BitPoly x) (hi : BitPoly i) (hj : BitPoly j) :
    BitPoly (fun v => pathBit (x v) (i v) (j v)) :=
  BitPoly.nthBit (reachMaskBits_bitPoly hx hi) hj

theorem nextBit_poly (hx : BitPoly x) (ha : BitPoly a) (hi : BitPoly i) (hj : BitPoly j) :
    BitPoly (fun v => nextBit (x v) (a v) (i v) (j v)) :=
  BitPoly.boolAnd (BitPoly.boolAnd (pathBit_poly hx hi hj)
    (BitPoly.boolNot (pathBit_poly hx hj hi))) (BitPoly.nthBit ha hj)

theorem roundBits_poly :
    BitPoly (fun v : Env 3 => roundBits (v 0) (v 1) (v 2)) := by
  have h : BitPoly (fun v : Env 4 =>
      anyBit (nextBit (v 1) (v 3) (v 0)) (parseN_u (v 1))) :=
    anyBit_poly (parseN_u_bitPoly (BitPoly.proj 1))
      (nextBit_poly (BitPoly.proj (m := 5) 2) (BitPoly.proj 4) (BitPoly.proj 1) (BitPoly.proj 0))
  exact table_poly (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.boolAnd (BitPoly.nthBit (BitPoly.proj 2) (BitPoly.proj 0)) h)

theorem levelBits_poly :
    BitPoly (fun v : Env 3 => levelBits (v 0) (v 1) (v 2)) := by
  have hs : BitPoly (fun v : Env 5 => roundBits (v 2) (v 3) (v 1)) :=
    BitPoly.comp3 roundBits_poly (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 1)
  exact BitPoly.clampedLoop (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.proj 2) (BitPoly.proj 1) hs

theorem hasBits_poly :
    BitPoly (fun v : Env 4 => hasBits (v 0) (v 1) (v 2) (v 3)) := by
  have hl : BitPoly (fun v : Env 5 => levelBits (v 1) (v 2) (v 4)) :=
    BitPoly.comp3 levelBits_poly (BitPoly.proj 1) (BitPoly.proj 2) (BitPoly.proj 4)
  exact anyBit_poly (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.boolAnd (pathBit_poly (BitPoly.proj 1) (BitPoly.proj 3) (BitPoly.proj 0))
      (BitPoly.nthBit hl (BitPoly.proj 0)))

private theorem count_len (f : Word → Word) (c : Word) :
    (fixedLoop (fun k a => bitIf (f k) (true :: a) a) [] c).length ≤ c.length := by
  induction c with
  | nil => exact le_rfl
  | cons b c ih =>
    rw [fixedLoop,List.length_cons]
    unfold bitIf; split
    · exact Nat.succ_le_succ ih
    · exact Nat.le.step ih

theorem degreeBits_poly :
    BitPoly (fun v : Env 3 => degreeBits (v 0) (v 1) (v 2)) := by
  have hh : BitPoly (fun v : Env 5 => hasBits (v 2) (v 3) (v 4) (true :: v 0)) :=
    BitPoly.comp4 hasBits_poly (BitPoly.proj 2) (BitPoly.proj 3) (BitPoly.proj 4)
      (BitPoly.cons true (BitPoly.proj 0))
  exact BitPoly.fixedLoop 1 1 (parseN_u_bitPoly (BitPoly.proj 0)) (BitPoly.const [])
    (BitPoly.bitIf hh (BitPoly.cons true (BitPoly.proj 1)) (BitPoly.proj 1))
    (fun c v => by
      rw [pow_one,one_mul]
      exact (count_len (fun k => hasBits (v 0) (v 1) (v 2) (true::k)) c).trans (by omega))

/-- Semantic interface of the compiled reachability routine. -/
structure GraphInput {n : ℕ} (x : Word) (R : Fin n → Fin n → Prop) : Prop where
  width : (parseN_u x).length = n
  path : ∀ i j : Word, ∀ hi : i.length < n, ∀ hj : j.length < n,
    pathBit x i j = flag (Reachable R ⟨i.length,hi⟩ ⟨j.length,hj⟩)

def chosenMatrix (inp : BundledOracleInput) :=
  let sol := solveIntGameFast inp.game inp.oracleVec
  inp.game.roundMatrix sol.despotPolicy sol.tribunePolicy

theorem bundled_graph (inp : BundledOracleInput)
    (ha : ValidContractionAnswer inp.game inp.oracleVec) :
    GraphInput (encodeBundledOracleInput inp) (arc (chosenMatrix inp)) := by
  refine ⟨(parseBundled_streams inp).1,?_⟩
  intro i j hi hj
  obtain ⟨hl,hs⟩ := reachMaskBits_spec inp ha i hi
  let v : Fin inp.n := ⟨j.length,hj⟩
  have h := hs v (by dsimp [v]; omega)
  have hm : v ∈ reachableFinsetComp (chosenMatrix inp) ⟨i.length,hi⟩ ↔
      Reachable (arc (chosenMatrix inp)) ⟨i.length,hi⟩ v := by
    rw [reachableFinsetComp_eq_reachSet,mem_reachSet]; rfl
  unfold pathBit
  rw [nthBit_eq,List.getElem?_eq_getElem (by omega : j.length < (reachMaskBits (encodeBundledOracleInput inp) i).length)]
  by_cases hmem : v ∈ reachableFinsetComp (chosenMatrix inp) ⟨i.length,hi⟩
  · have hbit := h.trans (decide_eq_true hmem)
    simp [hbit, flag,hm.mp hmem,v] at *
  · have hbit := h.trans (decide_eq_false hmem)
    have hnot := mt hm.mpr hmem
    simp [hbit,flag,hnot,v] at *

variable {n : ℕ} {X marks : Word} {R : Fin n → Fin n → Prop} {P : Fin n → Prop}

theorem level_spec (gx : GraphInput X R) (gm : Models marks P) (k : Word) :
    Models (levelBits X marks k) (Chain R P k.length) := by
  unfold levelBits
  rw [clampedLoop_eq_fixedLoop (bound := parseN_u X) (clock := k)
    (step := fun _ a => roundBits X marks a) (init := marks) (by rw [gm.1,gx.width])
    (fun _ _ _ => (table_len _ _).le)]
  induction k with
  | nil => exact gm
  | cons b k ih =>
    rw [fixedLoop,List.length_cons]
    refine table_spec _ gx.width _ _ ?_
    intro i hi
    let u : Fin n := ⟨i.length,hi⟩
    have ht := anyBit_spec (parseN_u X) gx.width
      (nextBit X (fixedLoop (fun _ a => roundBits X marks a) marks k) i)
      (fun v => Strict R u v ∧ Chain R P k.length v) (by
        intro j hj
        unfold nextBit
        rw [gx.path i j hi hj,gx.path j i hj hi,ih.2 j hj,flag_not,flag_and,flag_and]
        rfl)
    rw [gm.2 i hi,ht,flag_and]
    rfl

theorem has_spec (gx : GraphInput X R) (gm : Models marks P) (u k : Word)
    (hu : u.length < n) :
    hasBits X marks u k = flag (HasChain R P ⟨u.length,hu⟩ k.length) := by
  refine anyBit_spec _ gx.width _ (fun v =>
      Reachable R ⟨u.length,hu⟩ v ∧ Chain R P k.length v) ?_
  intro j hj
  rw [gx.path u j hu hj,(level_spec gx gm k).2 j hj,flag_and]

theorem degreeBits_spec (gx : GraphInput X R) (gm : Models marks P) (u : Word)
    (hu : u.length < n) :
    degreeBits X marks u = List.replicate (degree R P ⟨u.length,hu⟩) true := by
  let v : Fin n := ⟨u.length,hu⟩
  let d := degree R P v
  have haux : ∀ c : Word,
      fixedLoop (fun k a => bitIf (hasBits X marks u (true::k)) (true::a) a) [] c =
        List.replicate (min c.length d) true := by
    intro c
    induction c with
    | nil => simp [fixedLoop]
    | cons b c ih =>
      rw [fixedLoop,ih,has_spec gx gm u _ hu,List.length_cons,List.length_cons,
        ← positive_le_degree _ _ _ (Nat.succ_pos _)]
      change bitIf (flag (c.length + 1 ≤ d)) _ _ = _
      by_cases h : c.length + 1 ≤ d
      · rw [min_eq_left h,min_eq_left (by omega : c.length ≤ d),List.replicate_succ]
        simp [flag,h,bitIf]
      · rw [min_eq_right (by omega : d ≤ c.length + 1),min_eq_right (by omega : d ≤ c.length)]
        simp [flag,h,bitIf]
  unfold degreeBits
  rw [haux,gx.width,min_eq_right (degree_lt R P v).le]

end EntropyGames.Growth
