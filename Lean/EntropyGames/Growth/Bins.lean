import EntropyGames.Growth.SpectralBits

/-! Exact bins from the chosen round matrix and a mask specifying a principal set. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse
open TM2.BitPolyDyadic TM2.BitPolyThreshold EntropyGames.BitPolyFaddeev
set_option autoImplicit false
open scoped Classical

def scaleBits (x : Word) : Word :=
  unaryMul (true :: parseB_u x) (unaryMul [true,true] (unaryMul (parseN_u x) (parseN_u x))) ++ [true,true]

def digitsBits (x : Word) := true :: (scaleBits x ++ parseB_u x)

def workBits (x : Word) :=
  let n1 := true :: parseN_u x
  true :: unaryMul ((n1 ++ n1) ++ (true :: true :: digitsBits x)) n1

def denominator (x : Word) := replicateFalse (scaleBits x) ++ [true]

def binBits (x bits : Word) :=
  search (digitsBits x) (fun a => test (orderBits x bits) (workBits x)
    (packed x bits (workBits x)) a (denominator x))

variable {m : ℕ} {x : Env m → Word}

theorem scale_poly (hx : BitPoly x) : BitPoly (fun v => scaleBits (x v)) := by
  have hn := parseN_u_bitPoly hx
  refine BitPoly.append ?_ (BitPoly.const [true,true])
  exact BitPolyFaddeev.BitPoly.unaryMul (BitPoly.cons true (parseB_u_bitPoly hx))
    (BitPolyFaddeev.BitPoly.unaryMul (BitPoly.const [true,true])
      (BitPolyFaddeev.BitPoly.unaryMul hn hn))

theorem digits_poly (hx : BitPoly x) : BitPoly (fun v => digitsBits (x v)) :=
  BitPoly.cons true (BitPoly.append (scale_poly hx) (parseB_u_bitPoly hx))

theorem work_poly (hx : BitPoly x) : BitPoly (fun v => workBits (x v)) := by
  have hn := BitPoly.cons true (parseN_u_bitPoly hx)
  exact BitPoly.cons true (BitPolyFaddeev.BitPoly.unaryMul
    (BitPoly.append (BitPoly.append hn hn) (BitPoly.cons true (BitPoly.cons true (digits_poly hx)))) hn)

theorem binBits_poly : BitPoly (fun v : Env 2 => binBits (v 0) (v 1)) := by
  have hx := BitPoly.proj (m := 3) 1
  have hb := BitPoly.proj (m := 3) 2
  have hw := work_poly hx
  have hd : BitPoly (fun v : Env 3 => denominator (v 1)) :=
    BitPoly.append (BitPoly.replicateFalse (scale_poly hx)) (BitPoly.const [true])
  exact search_poly (digits_poly (BitPoly.proj 0))
    (test_poly (order_poly hx hb) hw (BitPoly.comp3 packed_poly hx hb hw) (BitPoly.proj 0) hd)

theorem binBits_len (x bits : Word) : (binBits x bits).length = (digitsBits x).length :=
  by unfold binBits search; rw [descend_len]

variable (inp : BundledOracleInput)

theorem param_spec :
    let x := encodeBundledOracleInput inp
    let b := canonicalBitWidth inp.game
    (digitsBits x).length = digits inp.n b ∧ (workBits x).length = wide inp.n b ∧
    binVal (denominator x) = 2^precision inp.n b := by
  intro x b
  have hn : (parseN_u x).length = inp.n := (parseBundled_streams inp).1
  have hb : (parseB_u x).length = b := (parseBundled_params inp).2.1
  have hs : (scaleBits x).length = precision inp.n b := by
    simp [scaleBits,unaryMul_length,hn,hb,precision,pow_two]
  have hd : (digitsBits x).length = digits inp.n b := by
    simp [digitsBits,hs,hb,digits]
  refine ⟨hd,?_,?_⟩
  · simp only [workBits,List.length_cons,List.length_append,unaryMul_length,hn,hd,wide]
    ring
  · simp [denominator,replicateFalse,binVal_append,binVal_replicate_false,hs,binVal]

theorem chosen_bound :
    RowBound (chosenMatrix inp) (2^canonicalBitWidth inp.game) := by
  intro i
  let s := solveIntGameFast inp.game inp.oracleVec
  exact rowSum_le_two_pow_explicitSize inp.game (s.tribunePolicy.val (s.despotPolicy.val i))

theorem binBits_spec (hv : ValidContractionAnswer inp.game inp.oracleVec)
    (A : Fin inp.n → Fin inp.n → ℕ) (i : Fin inp.n) (bits : Word)
    (hm : Models bits (fun j => j ∈ reachableFinsetComp A i))
    (he : ∀ j k, k ∈ reachableFinsetComp A i → chosenMatrix inp j k = A j k)
    (hA : RowBound A (2^canonicalBitWidth inp.game)) :
    InBin ((2 : ℝ)^precision inp.n (canonicalBitWidth inp.game) * stateRadius A i)
      (binBits (encodeBundledOracleInput inp) bits) := by
  let x := encodeBundledOracleInput inp
  let b := canonicalBitWidth inp.game
  obtain ⟨hlen,hw,hden⟩ := param_spec inp
  obtain ⟨h0,hb,_⟩ := radius_data A hA i
  push_cast at hb
  have hlt : ∀ j k, A j k < 2 ^ (workBits x).length := by
    intro j k
    refine lt_of_le_of_lt (cell_bound hA j k) (Nat.pow_lt_pow_right (by decide) ?_)
    rw [show (workBits x).length = wide inp.n b from hw]
    have hroom := room inp.n b
    unfold digits at hroom
    change b < _
    omega
  have hm' := packed_spec inp hv A i bits (workBits x) hm he hlt
  unfold binBits
  apply search_spec
  · positivity
  · rw [hlen,digits,pow_succ,pow_add]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity)) (by
      have h : (0:ℝ) < 2^precision inp.n b * 2^b := by positivity
      change (2:ℝ)^precision inp.n b * 2^b < 2^precision inp.n b * 2^b * 2
      linarith)
  · intro a ha hb'
    rw [hlen] at hb'
    exact test_spec A i hA _ _ _ _ _ hw hm' hden ha hb'

end EntropyGames.Growth
