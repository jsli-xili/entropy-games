import EntropyGames.Growth.DegreeMachine
import EntropyGames.Growth.Labels

/-!
# Component-chain degrees for the returned policy matrix, from the game alone

The machine computes the labels by two exact dyadic-bin comparisons. No
critical set or approximate fixed point belongs to the input. The matrix
whose degrees it reports is the one produced by the rate solver.
-/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse TM2.BitPolySolver
open TM2.BitPolyRatSolver TM2.BitPolyDyadic TM2.BitPolyDyadicBits
open BitPolyFaddeev Fearnley
set_option autoImplicit false

def codeSize (u : Word) := encodeNatFromBin (unaryToBinLoop u)

theorem codeSize_spec (u : Word) : codeSize u = encodeNat u.length := by
  rw [codeSize,encodeNatFromBin_eq,unaryToBinLoop_val]

theorem codeSize_poly {m : ℕ} {u : Env m → Word} (h : BitPoly u) :
    BitPoly (fun v => codeSize (u v)) :=
  BitPoly.encodeNatFromBin (BitPoly.comp1 unaryToBinLoop_bitPoly1 h)

theorem collect {n : ℕ} (f : Word → Word) (g : Fin n → Word)
    (h : ∀ u : Word, ∀ hu : u.length < n, f u = g ⟨u.length,hu⟩)
    (c : Word) (hc : c.length = n) :
    buildRow f c = (List.finRange n).flatMap g := by
  have loop : ∀ u : Word, u.length ≤ n →
      buildRow f u = ((List.finRange n).take u.length).flatMap g := by
    intro u hu
    induction u with
    | nil => simp [buildRow]
    | cons b t ih =>
      have ht : t.length < n := hu
      rw [buildRow,ih ht.le,h t ht,List.length_cons,
        List.take_succ_eq_append_getElem (by simp [ht]),List.flatMap_append,List.flatMap_singleton]
      simp
  rw [loop c hc.le,hc,List.take_of_length_le (by simp)]

def codes (x : Word) :=
  codeSize (parseN_u x) ++ buildRow
    (fun i => codeSize (degreeBits x (labels x i) i)) (parseN_u x)

theorem codes_poly : BitPoly (fun v : Env 1 => codes (v 0)) := by
  have hx := BitPoly.proj (m := 2) 1
  have hi := BitPoly.proj (m := 2) 0
  have hn := parseN_u_bitPoly (BitPoly.proj (m := 1) 0)
  exact BitPoly.append (codeSize_poly hn)
    (row_poly hn (codeSize_poly (BitPoly.comp3 degreeBits_poly hx
      (BitPoly.comp2 labels_poly hx hi) hi)))

def encodeDegrees {n : ℕ} (d : Fin n → ℕ) := encodeList encodeNat ((List.finRange n).map d)

theorem codes_spec (inp : BundledOracleInput)
    (hv : ValidContractionAnswer inp.game inp.oracleVec) :
    codes (encodeBundledOracleInput inp) = encodeDegrees (matrixDegree (chosenMatrix inp)) := by
  let x := encodeBundledOracleInput inp
  have gx := bundled_graph inp hv
  have hcell (u : Word) (hu : u.length < inp.n) :
      codeSize (degreeBits x (labels x u) u) =
      encodeNat (matrixDegree (chosenMatrix inp) ⟨u.length,hu⟩) := by
    rw [codeSize_spec,degreeBits_spec gx (labels_spec inp hv u hu) _ hu,List.length_replicate]
    rfl
  unfold codes encodeDegrees encodeList
  rw [collect _ (fun i => encodeNat (matrixDegree (chosenMatrix inp) i)) hcell _ gx.width,
    codeSize_spec,gx.width,List.length_map,List.length_finRange,List.flatMap_map]

/-- Scale the raw rational game with a zero-vector placeholder. The placeholder
    is discarded before the internal approximation is computed. -/
def scaledGame (x : Word) :=
  let c := parseN_u x
  let zeros := codeSize c ++ buildRow (fun _ => encodeRat 0) c
  let tape := scaleRatToIntBundledBits ((x ++ zeros) ++ encodeRat 0)
  tape.take (parseL_u tape).length

theorem scaledGame_poly : BitPoly (fun v : Env 1 => scaledGame (v 0)) := by
  have x := BitPoly.proj (m := 1) 0
  have c := parseN_u_bitPoly x
  have zeros := BitPoly.append (codeSize_poly c)
    (row_poly c (BitPoly.const (encodeRat 0)))
  have tape := scaleRatToIntBundledBits_bitPoly
    (BitPoly.append (BitPoly.append x zeros) (BitPoly.const (encodeRat 0)))
  exact BitPoly.take (parseL_u_bitPoly tape) tape

variable {n m r : ℕ}

private theorem rows_size (l : List (List ℕ)) :
    l.length ≤ (encodeList (encodeList encodeNat) l).length := by
  have h : l.length ≤ (l.flatMap (encodeList encodeNat)).length := by
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      have hh : 2 ≤ (encodeList encodeNat a).length := by
        unfold encodeList; rw [List.length_append]
        exact (encodeNat_length_ge_two _).trans (Nat.le_add_right _ _)
      omega
  unfold encodeList
  rw [List.length_append]
  exact h.trans (Nat.le_add_left _ _)

theorem parsed_dimension (R : RatGame (Fin n) (Fin m) (Fin r)) :
    (parseN_u (encodeRatGame R)).length = n := by
  have h := rows_size ((List.finRange n).map fun i => ((R.nextT i).sort (· ≤ ·)).map Fin.val)
  simp only [List.length_map,List.length_finRange] at h
  unfold parseN_u encodeRatGame
  simp only [List.append_assoc,decodePrefixNatVal_encodeNat_append]
  rw [binToUnaryCapped_eq_val,binVal_natToBin]
  rw [binVal_natToBin]
  simp only [List.length_append]
  omega

theorem scaledGame_spec (R : RatGame (Fin n) (Fin m) (Fin r)) :
    scaledGame (encodeRatGame R) = encodeIntGame R.toIntGame := by
  let dummy : BundledRatOracleInput := ⟨n,m,r,R,fun _ => 0,0⟩
  have hn := parsed_dimension R
  have zeros : codeSize (parseN_u (encodeRatGame R)) ++
      buildRow (fun _ => encodeRat 0) (parseN_u (encodeRatGame R)) =
      encodeList encodeRat ((List.finRange n).map fun _ => (0:ℚ)) := by
    rw [codeSize_spec,hn,collect _ (fun _ : Fin n => encodeRat 0) (fun _ _ => rfl) _ hn]
    simp only [encodeList,List.length_map,List.length_finRange,List.flatMap_map]
  unfold scaledGame
  dsimp only
  rw [zeros]
  change (scaleRatToIntBundledBits (encodeBundledRatOracleInput dummy)).take
    (parseL_u (scaleRatToIntBundledBits (encodeBundledRatOracleInput dummy))).length = _
  rw [scaleRatToIntBundledBits_eq,(parseBundled_params dummy.toIntInput).1]
  exact List.take_left

def joint (z : Word) := packPair (entropyGameSolverBits z) (codes z)

theorem joint_poly : BitPoly (fun v : Env 1 => joint (v 0)) :=
  BitPoly.packPair entropyGameSolverBits_bitPoly codes_poly

def solveWithDegrees (x : Word) := joint (recover (scaledGame x))

theorem unary_comp (f g : Word → Word)
    (hf : BitPoly (fun v : Env 1 => f (v 0))) (hg : BitPoly (fun v : Env 1 => g (v 0))) :
    BitPoly (fun v : Env 1 => f (g (v 0))) :=
  BitPoly.comp1 hf hg

theorem solveWithDegrees_poly : BitPoly (fun v : Env 1 => solveWithDegrees (v 0)) := by
  unfold solveWithDegrees
  exact unary_comp joint (fun x => recover (scaledGame x)) joint_poly (recover_poly scaledGame_poly)

theorem solveWithDegrees_spec (hn : 0 < n) (hm : 0 < m) (hr : 0 < r)
    (R : RatGame (Fin n) (Fin m) (Fin r)) :
    let G := R.toIntGame
    let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
    let A := G.roundMatrix s.despotPolicy s.tribunePolicy
    solveWithDegrees (encodeRatGame R) =
      packPair (encodeExactSolution s) (encodeDegrees (matrixDegree A)) := by
  intro G s A
  have hv : ValidContractionAnswer (internalInput G).game (internalInput G).oracleVec :=
    fearnleyContractionAnswerPoly_valid hn G
  unfold solveWithDegrees
  rw [scaledGame_spec,recover_eq hn hm hr G,joint,entropyGameSolverBits_correct _ hv,codes_spec _ hv]
  rfl

theorem all_states_machine :
    ∃ (M : FiniteAlphabetMachine) (c d : ℕ),
      ∀ {n m r : ℕ}, 0 < n → 0 < m → 0 < r →
      ∀ R : RatGame (Fin n) (Fin m) (Fin r),
      let G := R.toIntGame
      let s := solveIntGameFast G (fearnleyContractionAnswerPoly G)
      let A := G.roundMatrix s.despotPolicy s.tribunePolicy
      (∀ i, matrixDegree A i < n) ∧
        Realizes M c d (encodeRatGame R)
          (packPair (encodeExactSolution s) (encodeDegrees (matrixDegree A))) := by
  obtain ⟨M,c,d,h⟩ := machine_of_unary (f := solveWithDegrees) solveWithDegrees_poly
  refine ⟨M,c,d,?_⟩
  intro n m r hn hm hr R G s A
  have hh := h (encodeRatGame R)
  rw [solveWithDegrees_spec hn hm hr R] at hh
  exact ⟨matrixDegree_lt A,hh⟩

end EntropyGames.Growth
