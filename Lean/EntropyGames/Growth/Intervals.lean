import EntropyGames.Growth.AllStates
import EntropyGames.Isolation
import EntropyGames.PaperContract

/-! Rational root intervals on the output tape. We encode one common factor K,
    one precision p and the integer centres a_i. The endpoints are exactly
    (a_i - 1)/(K*2^p) and (a_i + 1)/(K*2^p). -/
namespace EntropyGames.Growth
open Polynomial Isolation BitPolyFaddeev TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse
open TM2.BitPolySolver TM2.BitPolyRatSolver TM2.BitPolyDyadic Fearnley
open scoped Classical
set_option autoImplicit false

def box (p a : ℕ) : ℚ × ℚ :=
  (((a:ℚ)-1)/2^p, ((a:ℚ)+1)/2^p)

theorem isolate_bin {n b a : ℕ} {x : ℝ} (f : ℤ[X]) (hm : f.Monic) (hd : f.natDegree ≤ n)
    (hr : (f.map (Int.castRingHom ℂ)).IsRoot (x : ℂ))
    (hb : ∀ z : ℂ, (f.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ (2:ℝ)^b)
    (ha : (a:ℝ) ≤ 2^precision n b * x) (ha' : (2:ℝ)^precision n b * x < a + 1) :
    Isolates f x (box (precision n b) a) := by
  let t := (2:ℝ)^precision n b
  have ht : 0 < t := by unfold t; positivity
  unfold Isolates box
  dsimp only
  push_cast
  refine ⟨hr,(div_lt_iff₀ ht).mpr ?_,(lt_div_iff₀ ht).mpr ?_,?_⟩
  · rw [mul_comm]; exact (sub_lt_self _ zero_lt_one).trans_le ha
  · rw [mul_comm]; exact ha'
  intro y hy hy' hyr
  have h1 := (div_le_iff₀ ht).mp hy
  have h2 := (le_div_iff₀ ht).mp hy'
  by_contra hn
  have sep := int_poly_root_separation hm hm hd hd (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    hr hyr hb hb (fun h => hn (Complex.ofReal_injective h.symm))
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at sep
  have hgap : 4 ≤ |t * (x-y)| := by
    rw [abs_mul,abs_of_pos ht]
    unfold t
    rw [power_precision]
    have hh := (div_le_iff₀ (by positivity)).mp sep
    linarith
  change (a:ℝ) ≤ t * x at ha
  change t * x < (a:ℝ) + 1 at ha'
  exact (not_lt_of_ge hgap) (abs_lt.mpr ⟨by linarith,by linarith⟩)

variable (inp : BundledOracleInput)

def center (i : Fin inp.n) :=
  let x := encodeBundledOracleInput inp
  binVal (binBits x (reachMaskBits x (List.replicate i.val true)))

theorem center_spec (hv : ValidContractionAnswer inp.game inp.oracleVec) (i : Fin inp.n) :
    let f := polyListToPoly (stateValuePolyFaddeev (chosenMatrix inp) i)
    Isolates f (stateRadius (chosenMatrix inp) i)
      (box (precision inp.n (canonicalBitWidth inp.game)) (center inp i)) := by
  intro f
  let A := chosenMatrix inp
  let b := canonicalBitWidth inp.game
  have hbin := initial_bits inp hv (List.replicate i.val true) (by simp)
  simp only [List.length_replicate,Fin.eta] at hbin
  have hp := stateRadius_is_max_real_root_comp A i
  dsimp only [f]
  rw [polyListToPoly_stateValuePolyFaddeev (chosenMatrix inp) i]
  refine isolate_bin _ hp.1 hp.2.1 hp.2.2.1 ?_ hbin.1 hbin.2
  rw [reachableCharpolyCoeffs_eq_charpoly]
  let S := reachSet (arc A) i
  apply charpoly_root_norm_le A S _ (by positivity)
  intro j _
  have hh : (∑ k, (A j k : ℝ)) ≤ (2:ℝ)^b := by exact_mod_cast chosen_bound inp j
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (fun _ _ _ => Nat.cast_nonneg _)).trans hh

def centersTape (x : Word) :=
  codeSize (scaleBits x) ++ codeSize (parseN_u x) ++
    buildRow (fun i => encodeNatFromBin (binBits x (reachMaskBits x i))) (parseN_u x)

theorem centers_poly : BitPoly (fun v : Env 1 => centersTape (v 0)) := by
  have a := BitPoly.proj (m := 1) 0
  have b := BitPoly.proj (m := 2) 1
  exact BitPoly.append (BitPoly.append (codeSize_poly (scale_poly a))
    (codeSize_poly (parseN_u_bitPoly a))) (row_poly (parseN_u_bitPoly a)
      (BitPoly.encodeNatFromBin (BitPoly.comp2 binBits_poly b
        (reachMaskBits_bitPoly b (BitPoly.proj 0)))))

theorem centers_spec (hv : ValidContractionAnswer inp.game inp.oracleVec) :
    centersTape (encodeBundledOracleInput inp) =
      encodeNat (precision inp.n (canonicalBitWidth inp.game)) ++
        encodeDegrees (center inp) := by
  let x := encodeBundledOracleInput inp
  have hn := (parseBundled_streams inp).1
  have hb := (parseBundled_params inp).2.1
  have hs : (scaleBits x).length = precision inp.n (canonicalBitWidth inp.game) := by
    simp [x,scaleBits,BitPolyFaddeev.unaryMul_length,hn,hb,precision,pow_two]
  have he (u : Word) (hu : u.length < inp.n) :
      encodeNatFromBin (binBits x (reachMaskBits x u)) = encodeNat (center inp ⟨_,hu⟩) := by
    rw [encodeNatFromBin_eq]
    apply congrArg encodeNat
    have h := initial_bits inp hv (List.replicate u.length true) (by simp [hu])
    simp only [List.length_replicate] at h
    exact (bins_eq_iff (initial_bits inp hv u hu) h (fun hn => (hn rfl).elim)).mpr rfl
  unfold centersTape encodeDegrees encodeList
  rw [collect _ (fun i => encodeNat (center inp i)) he _ hn,codeSize_spec,codeSize_spec]
  simp only [show (scaleBits (encodeBundledOracleInput inp)).length = _ from hs,hn,
    List.length_map,List.length_finRange,List.flatMap_map,List.append_assoc]

def denominatorTape (x : Word) :=
  let c := parseN_u x
  let zeros := codeSize c ++ buildRow (fun _ => encodeRat 0) c
  encodeNatFromBin (ratCommonDenomBits ((x ++ zeros) ++ encodeRat 0))

theorem denominator_poly : BitPoly (fun v : Env 1 => denominatorTape (v 0)) := by
  have x := BitPoly.proj (m := 1) 0
  have c := parseN_u_bitPoly x
  have zeros := BitPoly.append (codeSize_poly c)
    (row_poly c (BitPoly.const (encodeRat 0)))
  exact BitPoly.encodeNatFromBin (ratCommonDenomBits_bitPoly
    (BitPoly.append (BitPoly.append x zeros) (BitPoly.const (encodeRat 0))))

variable {n m r : ℕ}

theorem denominator_spec (R : RatGame (Fin n) (Fin m) (Fin r)) :
    denominatorTape (encodeRatGame R) = encodeNat R.commonDenom := by
  let dummy : BundledRatOracleInput := ⟨n,m,r,R,fun _ => 0,0⟩
  have hn := parsed_dimension R
  have zeros : codeSize (parseN_u (encodeRatGame R)) ++
      buildRow (fun _ => encodeRat 0) (parseN_u (encodeRatGame R)) =
      encodeList encodeRat ((List.finRange n).map fun _ => (0:ℚ)) := by
    rw [codeSize_spec,hn,collect _ (fun _ : Fin n => encodeRat 0) (fun _ _ => rfl) _ hn]
    simp only [encodeList,List.length_map,List.length_finRange,List.flatMap_map]
  unfold denominatorTape
  dsimp only
  rw [zeros,encodeNatFromBin_eq]
  exact congrArg encodeNat (ratCommonDenomBits_val dummy)

end EntropyGames.Growth
