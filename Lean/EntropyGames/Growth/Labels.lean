import EntropyGames.Growth.Bins

/-! Compute criticality from the input bits. A state j is marked precisely
    when its own block radius equals the accessible radius from i. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse TM2.BitPolySolver
open scoped Classical
set_option autoImplicit false

def blockMask (x j : Word) :=
  table (fun k => boolAnd (pathBit x j k) (pathBit x k j)) (parseN_u x)

def equalNumbers (w a b : Word) := boolAnd (leBits w a b) (leBits w b a)

def labels (x i : Word) :=
  let q := binBits x (reachMaskBits x i)
  table (fun j => equalNumbers (digitsBits x) q (binBits x (blockMask x j))) (parseN_u x)

theorem blockMask_poly : BitPoly (fun v : Env 2 => blockMask (v 0) (v 1)) := by
  have x := BitPoly.proj (m := 3) 1
  have j := BitPoly.proj (m := 3) 2
  have k := BitPoly.proj (m := 3) 0
  exact table_poly (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.boolAnd (pathBit_poly x j k) (pathBit_poly x k j))

theorem labels_poly : BitPoly (fun v : Env 2 => labels (v 0) (v 1)) := by
  have x := BitPoly.proj (m := 3) 1
  have i := BitPoly.proj (m := 3) 2
  have j := BitPoly.proj (m := 3) 0
  have a := BitPoly.comp2 binBits_poly x (reachMaskBits_bitPoly x i)
  have b := BitPoly.comp2 binBits_poly x (BitPoly.comp2 blockMask_poly x j)
  have w := digits_poly x
  exact table_poly (parseN_u_bitPoly (BitPoly.proj 0))
    (BitPoly.boolAnd (BitPoly.leBits w a b) (BitPoly.leBits w b a))

theorem equalNumbers_spec (w a b : Word) (ha : a.length = w.length) (hb : b.length = w.length) :
    equalNumbers w a b = flag (binVal a = binVal b) := by
  unfold equalNumbers
  rw [leBits_eq,leBits_eq,List.take_of_length_le ha.le,List.take_of_length_le hb.le]
  have he : (binVal a = binVal b) = (binVal a ≤ binVal b ∧ binVal b ≤ binVal a) :=
    propext le_antisymm_iff
  rw [he,← flag_and]
  unfold flag
  congr

variable (inp : BundledOracleInput) (hv : ValidContractionAnswer inp.game inp.oracleVec)
include hv

theorem initial_bits (i : Word) (hi : i.length < inp.n) :
    let x := encodeBundledOracleInput inp
    let B := (2 : ℝ)^precision inp.n (canonicalBitWidth inp.game)
    InBin (B * stateRadius (chosenMatrix inp) ⟨i.length,hi⟩)
      (binBits x (reachMaskBits x i)) := by
  intro x B
  have gx := bundled_graph inp hv
  apply binBits_spec inp hv _ _ _ _ (fun _ _ _ => rfl) (chosen_bound inp)
  refine ⟨(reachMaskBits_spec inp hv i hi).1,?_⟩
  intro j hj
  exact (gx.path i j hi hj).trans (congrArg flag
    (propext (mem_reachableFinsetComp_iff _ _ _).symm))

theorem block_bits (j : Word) (hj : j.length < inp.n) :
    let x := encodeBundledOracleInput inp
    let B := (2 : ℝ)^precision inp.n (canonicalBitWidth inp.game)
    InBin (B * stateRadius (restrictBlock (chosenMatrix inp) ⟨j.length,hj⟩) ⟨j.length,hj⟩)
      (binBits x (blockMask x j)) := by
  intro x B
  let A := chosenMatrix inp
  let u : Fin inp.n := ⟨j.length,hj⟩
  have gx := bundled_graph inp hv
  refine binBits_spec inp hv _ _ _ ?_ ?_ (restrict_bound A (chosen_bound inp) u)
  · refine table_spec _ gx.width _ _ ?_
    intro k hk
    rw [gx.path j k hj hk,gx.path k j hk hj,flag_and]
    apply congrArg flag
    exact propext ((mem_component A u _).symm.trans
      ((block_path A u _).symm.trans (mem_reachableFinsetComp_iff _ _ _).symm))
  · intro l k hk
    have hret := ((mem_component A u k).mp ((block_path A u k).mp
      ((mem_reachableFinsetComp_iff _ _ _).mp hk))).2
    exact (ite_eq_left_iff.mpr (fun h => (h hret).elim)).symm

theorem labels_spec (i : Word) (hi : i.length < inp.n) :
    Models (labels (encodeBundledOracleInput inp) i)
      (criticalAt (chosenMatrix inp) ⟨i.length,hi⟩) := by
  let x := encodeBundledOracleInput inp
  let A := chosenMatrix inp
  let B := (2 : ℝ)^precision inp.n (canonicalBitWidth inp.game)
  have hB : B ≠ 0 := by unfold B; positivity
  have gx := bundled_graph inp hv
  refine table_spec _ gx.width _ _ ?_
  intro j hj
  let u : Fin inp.n := ⟨i.length,hi⟩
  let v : Fin inp.n := ⟨j.length,hj⟩
  have he := bins_eq_iff (initial_bits inp hv i hi) (block_bits inp hv j hj)
    (fun hn => distinct_bins A (chosen_bound inp) u _ (restrict_bound A (chosen_bound inp) v) v
      (fun eq => hn (congrArg (B * ·) eq)))
  rw [equalNumbers_spec _ _ _ (binBits_len _ _) (binBits_len _ _)]
  apply congrArg flag
  apply propext
  refine he.trans ?_
  change B * stateRadius A u = B * stateRadius (restrictBlock A v) v ↔
    blockRadius A v = stateRadius A u
  rw [mul_right_inj' hB,block_rate,eq_comm]

end EntropyGames.Growth
