import EntropyGames.Growth.Blocks
import EntropyGames.Growth.Extract
import EntropyGames.Growth.Search
import EntropyGames.TM2.BitPolyThreshold

/-! Strict comparisons suffice to compare the dyadic bins of two Perron roots.
    We test positivity of the shifted inverse, so this applies to a zero block too. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyInputParse
open TM2.BitPolyThreshold EntropyGames.BitPolyFaddeev
open scoped Classical
set_option autoImplicit false

def digits (n b : ℕ) := precision n b + b + 1
def wide (n b : ℕ) := (2 * (n+1) + (digits n b + 2)) * (n+1) + 1

theorem enough {n b k : ℕ} (hk : k ≤ n) :
    ((k+1)^2 * (2^(digits n b + 1) + 1))^k < 2^wide n b := by
  let L := digits n b
  have h₁ : k+1 ≤ 2^(n+1) := (Nat.succ_le_succ hk).trans Nat.lt_two_pow_self.le
  have h₂ : 2^(L+1) + 1 ≤ 2^(L+2) := by
    rw [pow_succ 2 (L+1)]
    have : 0 < 2^(L+1) := by positivity
    omega
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 2) h₂
  rw [← pow_mul,← pow_add,mul_comm (n+1) 2] at h₃
  refine lt_of_le_of_lt (Nat.pow_le_pow_left h₃ k) ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hk)))

theorem room (n b : ℕ) : digits n b + 1 < wide n b := by
  unfold wide
  exact Nat.lt_succ_of_le (le_trans (by omega : digits n b + 1 ≤ 2 * (n+1) + (digits n b + 2))
    (Nat.le_mul_of_pos_right _ (by omega : 0 < n+1)))

def test (k w mat a den : Word) :=
  isMMatrixIntBits k w (shiftedIntMatBits k w mat a den)

theorem test_poly {m : ℕ} {k w mat a den : Env m → Word}
    (hk : BitPoly k) (hw : BitPoly w) (hm : BitPoly mat)
    (ha : BitPoly a) (hd : BitPoly den) :
    BitPoly (fun v => test (k v) (w v) (mat v) (a v) (den v)) :=
  BitPoly.isMMatrixIntBits hk hw (BitPoly.shiftedIntMatBits hk hw hm ha hd)

variable {n b : ℕ}

theorem cell_bound {A : Fin n → Fin n → ℕ} (h : RowBound A (2^b)) (i j : Fin n) :
    A i j ≤ 2^b :=
  (Finset.single_le_sum (f := A i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (h i)

theorem test_spec (A : Fin n → Fin n → ℕ) (i : Fin n) (h : RowBound A (2^b))
    (k w mat a den : Word) (hw : w.length = wide n b)
    (hm : MatEncodes k w mat (subZ A i))
    (hd : binVal den = 2^precision n b)
    (ha : 0 < binVal a) (ha' : binVal a < 2^digits n b) :
    test k w mat a den = flag ((2:ℝ)^precision n b * stateRadius A i < binVal a) := by
  let size := (reachableListComp A i).length
  let Z := subZ A i
  let D := 2^precision n b
  let u := binVal a
  let L := digits n b
  let T := 2^(L+1)
  let Q : Matrix (Fin size) (Fin size) ℤ := (u : ℤ) • 1 - (D : ℤ) • Z
  have hs : size ≤ n := by
    simpa [size,reachableListComp] using Finset.card_le_univ (reachableFinsetComp A i)
  have ht : T < 2^w.length := by rw [hw]; exact Nat.pow_lt_pow_right (by decide) (room n b)
  have hd0 : 0 < D := by unfold D; positivity
  have hdle : D ≤ 2^L :=
    Nat.pow_le_pow_right (by decide) (by unfold L digits; omega)
  have ht2 : T = 2^L * 2 := pow_succ _ _
  have hu : u < 2^L := ha'
  have hp : ∀ j l : Fin size, D * (Z j l).natAbs ≤ 2^L := by
    intro j l
    have hz : (Z j l).natAbs ≤ 2^b := by
      change (Int.ofNat (A _ _)).natAbs ≤ _
      exact cell_bound h _ _
    refine (Nat.mul_le_mul_left D hz).trans ?_
    unfold D L digits
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hQ : ∀ j l, (Q j l).natAbs ≤ T := by
    intro j l
    have hj := hp j l
    by_cases e : j = l
    · subst l
      simp only [Q,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,↓reduceIte,mul_one]
      have hh := Int.natAbs_sub_le (u : ℤ) ((D : ℤ) * Z j j)
      simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
      omega
    · simp only [Q,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,e,
        ↓reduceIte,mul_zero,zero_sub,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
      omega
  have enc : MatEncodes k w (shiftedIntMatBits k w mat a den) Q := by
    apply shiftedIntMatBits_encodes k w mat a den Z u D hm rfl hd
    · omega
    · omega
    · intro j l
      rw [Int.natAbs_natCast]
      have := hp j l
      omega
    · intro j
      have hj := hQ j j
      simp only [Q,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
        ↓reduceIte,mul_one] at hj
      exact lt_of_le_of_lt hj ht
  have hsize : ((size+1)^2*(T+1))^size < 2^w.length := by
    rw [hw]; exact enough hs
  have hw1 : 1 ≤ w.length := by rw [hw]; unfold wide; omega
  have eq := (shiftedRatMatrix_reindex_eq A i u D hd0).2
  have hq : 0 < (u : ℚ) / D := div_pos (by exact_mod_cast ha) (by exact_mod_cast hd0)
  have iff : ((2:ℝ)^precision n b * stateRadius A i < binVal a) ↔
      Q.det ≠ 0 ∧ ∀ j l, 0 ≤ Q.det * Q.adjugate j l := by
    refine Iff.trans ?_ ((stateRadius_lt_rat_iff A i _ hq).trans eq)
    dsimp only [u,D]
    push_cast
    rw [lt_div_iff₀ (by positivity),mul_comm]
  unfold test flag
  rw [isMMatrixIntBits_eq _ _ _ Q enc hQ hsize hw1]
  exact if_congr iff.symm rfl rfl

end EntropyGames.Growth
