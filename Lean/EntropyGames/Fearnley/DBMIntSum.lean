import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact Polynomial Summation Over Difference-Bound Polytopes (`DBMIntSum`)

This module implements an exact, computable, polynomial-bit-time algorithm `sumDBM` that
computes
$$\sum_{z \in M \cap \mathbb{Z}^k} P(z)$$
for any $k$-variable integer difference-bound matrix (DBM)
$$M = \{ z \in \mathbb{Z}^k \mid \forall i,\; \mathrm{lo}_i \le z_i \le \mathrm{hi}_i \;\wedge\; \forall i, j,\; z_i - z_j \le \mathrm{diffHi}_{i,j} \}$$
and any multivariate polynomial $P \in \mathbb{Q}[z_0, \dots, z_{k-1}]$ of degree $\le 5 - k$.

This is the exact counting and linear-moment engine needed for Fearnley Section 3.5 (Lemma 3.7):
evaluating $\Phi(u)$ and its subgradient $g(u)$ over each 15-partition equivalence class
($k \in \{4, 5\}$ variables) in time polynomial in $\log N$ rather than $N^5$.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

/-! ## 1. Exact Faulhaber Polynomials for $d = 0, \dots, 5$ -/

/-- Closed-form Faulhaber polynomial $S_d(n) = \sum_{j=0}^{n-1} j^d$ over $\mathbb{Q}$,
defined for $d \le 5$ (and returning $0$ for $d > 5$). -/
def faulhaberPoly (d : ℕ) (n : ℚ) : ℚ :=
  match d with
  | 0 => n
  | 1 => n * (n - 1) / 2
  | 2 => n * (n - 1) * (2 * n - 1) / 6
  | 3 => n ^ 2 * (n - 1) ^ 2 / 4
  | 4 => n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30
  | 5 => n ^ 2 * (n - 1) ^ 2 * (2 * n ^ 2 - 2 * n - 1) / 12
  | _ => 0

theorem faulhaberPoly_eq_sum (d : ℕ) (hd : d ≤ 5) (n : ℕ) :
    faulhaberPoly d (n : ℚ) = ∑ j ∈ Finset.range n, (j : ℚ) ^ d := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    interval_cases d <;> simp [faulhaberPoly]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ]
    interval_cases d <;> simp only [faulhaberPoly] <;> ring

/-- Exact closed-form sum $\sum_{x = L}^{U} x^d$ for $L \le U$ and $d \le 5$,
using $\sum_{j=0}^{U-L} (L + j)^d = \sum_{r=0}^{d} \binom{d}{r} L^{d-r} S_r(U - L + 1)$. -/
def sumPowIcc (d : ℕ) (L U : ℚ) : ℚ :=
  let n := U - L + 1
  ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℚ) * L ^ (d - r) * faulhaberPoly r n

theorem sumPowIcc_eq_finset_sum (d : ℕ) (hd : d ≤ 5) (L U : ℤ) (hLU : L ≤ U) :
    sumPowIcc d (L : ℚ) (U : ℚ) = ∑ x ∈ Finset.Icc L U, (x : ℚ) ^ d := by
  set m : ℕ := (U - L + 1).toNat
  have hm_cast : (m : ℤ) = U - L + 1 := Int.toNat_of_nonneg (by omega)
  have hmQ : (m : ℚ) = (U : ℚ) - (L : ℚ) + 1 := by exact_mod_cast hm_cast
  have hbij : ∑ x ∈ Finset.Icc L U, (x : ℚ) ^ d =
      ∑ j ∈ Finset.range m, ((L : ℚ) + (j : ℚ)) ^ d := by
    symm
    refine Finset.sum_bij (fun j _ => L + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j1 _ j2 _ heq
      omega
    · intro x hx
      rw [Finset.mem_Icc] at hx
      refine ⟨(x - L).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega
      · omega
    · intro j _
      push_cast; rfl
  rw [hbij]
  have hbinom : ∀ j : ℕ, ((L : ℚ) + (j : ℚ)) ^ d =
      ∑ r ∈ Finset.range (d + 1), (Nat.choose d r : ℚ) * (L : ℚ) ^ (d - r) * (j : ℚ) ^ r := by
    intro j
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro r _; ring
  simp_rw [hbinom]
  rw [Finset.sum_comm]
  unfold sumPowIcc
  dsimp only
  apply Finset.sum_congr rfl
  intro r hr
  rw [Finset.mem_range] at hr
  rw [← Finset.mul_sum, ← hmQ, faulhaberPoly_eq_sum r (by omega) m]

/-! ## 2. Computable Multivariate Polynomials `Poly k` (List of Monomials) -/

/-- A multivariate polynomial in $k$ variables represented as a finite list of
`(coeff, exponent-vector)` pairs. -/
abbrev Poly (k : ℕ) := List (ℚ × (Fin k → ℕ))

/-- Evaluate a polynomial `P : Poly k` at `z : Fin k → ℤ` in `ℚ`. -/
def Poly.eval {k : ℕ} (P : Poly k) (z : Fin k → ℤ) : ℚ :=
  (P.map (fun m => m.1 * ∏ i : Fin k, (z i : ℚ) ^ (m.2 i))).sum

theorem Poly.eval_nil {k : ℕ} (z : Fin k → ℤ) : Poly.eval ([] : Poly k) z = 0 := rfl

theorem Poly.eval_cons {k : ℕ} (m : ℚ × (Fin k → ℕ)) (P : Poly k) (z : Fin k → ℤ) :
    Poly.eval (m :: P) z = (m.1 * ∏ i : Fin k, (z i : ℚ) ^ (m.2 i)) + Poly.eval P z := rfl

theorem Poly.eval_append {k : ℕ} (P Q : Poly k) (z : Fin k → ℤ) :
    Poly.eval (P ++ Q) z = Poly.eval P z + Poly.eval Q z := by
  simp [Poly.eval, List.map_append, List.sum_append]

def Poly.const {k : ℕ} (c : ℚ) : Poly k := [(c, fun _ => 0)]

theorem Poly.eval_const {k : ℕ} (c : ℚ) (z : Fin k → ℤ) :
    Poly.eval (Poly.const c) z = c := by
  simp [Poly.const, Poly.eval]

def Poly.var {k : ℕ} (i : Fin k) : Poly k := [(1, fun j => if j = i then 1 else 0)]

theorem Poly.eval_var {k : ℕ} (i : Fin k) (z : Fin k → ℤ) :
    Poly.eval (Poly.var i) z = (z i : ℚ) := by
  unfold Poly.var Poly.eval
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  have hprod : (∏ j : Fin k, (z j : ℚ) ^ (if j = i then 1 else 0)) =
      ∏ j : Fin k, (if j = i then (z j : ℚ) else 1) := by
    apply Finset.prod_congr rfl; intro j _
    split_ifs <;> simp
  rw [hprod, Finset.prod_ite_eq']
  simp

def Poly.scale {k : ℕ} (c : ℚ) (P : Poly k) : Poly k :=
  P.map (fun m => (c * m.1, m.2))

theorem Poly.eval_scale {k : ℕ} (c : ℚ) (P : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.scale c P) z = c * Poly.eval P z := by
  induction P with
  | nil => simp [Poly.scale, Poly.eval]
  | cons m P ih =>
    simp only [Poly.scale, List.map_cons, Poly.eval_cons] at ih ⊢
    rw [ih]; ring

def Poly.add {k : ℕ} (P Q : Poly k) : Poly k := P ++ Q

theorem Poly.eval_add {k : ℕ} (P Q : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.add P Q) z = Poly.eval P z + Poly.eval Q z :=
  Poly.eval_append P Q z

def Poly.mulMon {k : ℕ} (m : ℚ × (Fin k → ℕ)) (P : Poly k) : Poly k :=
  P.map (fun m' => (m.1 * m'.1, fun i => m.2 i + m'.2 i))

theorem Poly.eval_mulMon {k : ℕ} (m : ℚ × (Fin k → ℕ)) (P : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.mulMon m P) z =
      (m.1 * ∏ i : Fin k, (z i : ℚ) ^ (m.2 i)) * Poly.eval P z := by
  induction P with
  | nil => simp [Poly.mulMon, Poly.eval]
  | cons m' P ih =>
    simp only [Poly.mulMon, List.map_cons, Poly.eval_cons] at ih ⊢
    rw [ih]
    have hpow : (∏ i : Fin k, (z i : ℚ) ^ (m.2 i + m'.2 i)) =
        (∏ i : Fin k, (z i : ℚ) ^ (m.2 i)) * (∏ i : Fin k, (z i : ℚ) ^ (m'.2 i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; rw [pow_add]
    rw [hpow]; ring

def Poly.mul {k : ℕ} (P Q : Poly k) : Poly k :=
  P.foldl (fun acc m => Poly.add acc (Poly.mulMon m Q)) []

theorem Poly.eval_mul {k : ℕ} (P Q : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.mul P Q) z = Poly.eval P z * Poly.eval Q z := by
  have hfold : ∀ (acc : Poly k),
      Poly.eval (P.foldl (fun a m => Poly.add a (Poly.mulMon m Q)) acc) z =
        Poly.eval acc z + Poly.eval P z * Poly.eval Q z := by
    induction P with
    | nil => intro acc; simp [Poly.eval]
    | cons m P ih =>
      intro acc
      simp only [List.foldl_cons, Poly.eval_cons]
      rw [ih, Poly.eval_add, Poly.eval_mulMon]
      ring
  have := hfold []
  simpa [Poly.mul, Poly.eval] using this

def Poly.pow {k : ℕ} (P : Poly k) : ℕ → Poly k
  | 0 => Poly.const 1
  | n + 1 => Poly.mul P (Poly.pow P n)

theorem Poly.eval_pow {k : ℕ} (P : Poly k) (n : ℕ) (z : Fin k → ℤ) :
    Poly.eval (Poly.pow P n) z = (Poly.eval P z) ^ n := by
  induction n with
  | zero => simp [Poly.pow, Poly.eval_const]
  | succ m ih => simp [Poly.pow, Poly.eval_mul, ih, pow_succ']

/-- Faulhaber polynomial $S_d(P)$ lifted to `Poly k`. -/
def Poly.faulhaber {k : ℕ} (d : ℕ) (n : Poly k) : Poly k :=
  let n1 := Poly.add n (Poly.const (-1))
  let n2 := Poly.add (Poly.scale 2 n) (Poly.const (-1))
  let nSq := Poly.pow n 2
  let n1Sq := Poly.pow n1 2
  match d with
  | 0 => n
  | 1 => Poly.scale (1 / 2) (Poly.mul n n1)
  | 2 => Poly.scale (1 / 6) (Poly.mul (Poly.mul n n1) n2)
  | 3 => Poly.scale (1 / 4) (Poly.mul nSq n1Sq)
  | 4 =>
    let q := Poly.add (Poly.add (Poly.scale 3 nSq) (Poly.scale (-3) n)) (Poly.const (-1))
    Poly.scale (1 / 30) (Poly.mul (Poly.mul (Poly.mul n n1) n2) q)
  | 5 =>
    let q := Poly.add (Poly.add (Poly.scale 2 nSq) (Poly.scale (-2) n)) (Poly.const (-1))
    Poly.scale (1 / 12) (Poly.mul (Poly.mul nSq n1Sq) q)
  | _ => []

theorem Poly.eval_faulhaber {k : ℕ} (d : ℕ) (n : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.faulhaber d n) z = faulhaberPoly d (Poly.eval n z) := by
  unfold Poly.faulhaber faulhaberPoly
  match d with
  | 0 => rfl
  | 1 => simp [Poly.eval_scale, Poly.eval_mul, Poly.eval_add, Poly.eval_const]; ring
  | 2 => simp [Poly.eval_scale, Poly.eval_mul, Poly.eval_add, Poly.eval_const]; ring
  | 3 => simp [Poly.eval_scale, Poly.eval_mul, Poly.eval_add, Poly.eval_const, Poly.eval_pow]; ring
  | 4 => simp [Poly.eval_scale, Poly.eval_mul, Poly.eval_add, Poly.eval_const, Poly.eval_pow]; ring
  | 5 => simp [Poly.eval_scale, Poly.eval_mul, Poly.eval_add, Poly.eval_const, Poly.eval_pow]; ring
  | d + 6 => rfl

/-- Lift `sumPowIcc d L U` to `Poly k`. -/
def Poly.sumPowIcc {k : ℕ} (d : ℕ) (L U : Poly k) : Poly k :=
  let n := Poly.add (Poly.add U (Poly.scale (-1) L)) (Poly.const 1)
  (List.range (d + 1)).foldl (fun acc r =>
    Poly.add acc (Poly.scale (Nat.choose d r : ℚ)
      (Poly.mul (Poly.pow L (d - r)) (Poly.faulhaber r n)))) []

theorem Poly.eval_sumPowIcc {k : ℕ} (d : ℕ) (L U : Poly k) (z : Fin k → ℤ) :
    Poly.eval (Poly.sumPowIcc d L U) z = Fearnley.sumPowIcc d (Poly.eval L z) (Poly.eval U z) := by
  unfold Poly.sumPowIcc Fearnley.sumPowIcc
  dsimp only
  have hfold : ∀ (l : List ℕ) (acc : Poly k),
      Poly.eval (l.foldl (fun a r =>
        Poly.add a (Poly.scale (Nat.choose d r : ℚ)
          (Poly.mul (Poly.pow L (d - r))
            (Poly.faulhaber r (Poly.add (Poly.add U (Poly.scale (-1) L)) (Poly.const 1)))))) acc) z =
      Poly.eval acc z +
        (l.map (fun r => (Nat.choose d r : ℚ) * (Poly.eval L z) ^ (d - r) *
          faulhaberPoly r (Poly.eval U z - Poly.eval L z + 1))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, Poly.eval_add, Poly.eval_scale, Poly.eval_mul, Poly.eval_pow, Poly.eval_faulhaber,
          Poly.eval_add, Poly.eval_add, Poly.eval_scale, Poly.eval_const]
      ring
  rw [hfold (List.range (d + 1)) []]
  simp only [Poly.eval_nil, zero_add]
  change (List.map _ (List.range (d + 1))).sum = _
  rw [Finset.sum, Finset.range]; rfl

/-- Eliminate the last variable `Fin.last k'` from a polynomial `P : Poly (k' + 1)` by summing
over `z (Fin.last k') ∈ [L, U] ∩ ℤ`. Requires every monomial's degree in `Fin.last k'` to be `≤ 5`. -/
def Poly.elimLast {k' : ℕ} (P : Poly (k' + 1)) (L U : Poly k') : Poly k' :=
  P.foldl (fun acc m =>
    let dLast := m.2 (Fin.last k')
    let mBase : ℚ × (Fin k' → ℕ) := (m.1, fun i => m.2 i.castSucc)
    Poly.add acc (Poly.mulMon mBase (Poly.sumPowIcc dLast L U))) []

theorem Poly.eval_elimLast {k' : ℕ} (P : Poly (k' + 1))
    (hdeg : ∀ m ∈ P, m.2 (Fin.last k') ≤ 5)
    (L U : Poly k') (z' : Fin k' → ℤ) (Li Ui : ℤ)
    (hL : Poly.eval L z' = (Li : ℚ)) (hU : Poly.eval U z' = (Ui : ℚ)) (hLU : Li ≤ Ui) :
    Poly.eval (Poly.elimLast P L U) z' =
      ∑ x ∈ Finset.Icc Li Ui, Poly.eval P (Fin.snoc z' x) := by
  have hfold : ∀ (Q : Poly (k' + 1)) (_ : ∀ m ∈ Q, m.2 (Fin.last k') ≤ 5) (acc : Poly k'),
      Poly.eval (Q.foldl (fun a m =>
        let dLast := m.2 (Fin.last k')
        let mBase : ℚ × (Fin k' → ℕ) := (m.1, fun i => m.2 i.castSucc)
        Poly.add a (Poly.mulMon mBase (Poly.sumPowIcc dLast L U))) acc) z' =
      Poly.eval acc z' + ∑ x ∈ Finset.Icc Li Ui, Poly.eval Q (Fin.snoc z' x) := by
    intro Q
    induction Q with
    | nil =>
      intro _ acc; simp [Poly.eval]
    | cons m Q ih =>
      intro hQ acc
      simp only [List.foldl_cons]
      rw [ih (fun m' hm' => hQ m' (List.mem_cons_of_mem m hm')),
          Poly.eval_add, Poly.eval_mulMon, Poly.eval_sumPowIcc, hL, hU,
          sumPowIcc_eq_finset_sum (m.2 (Fin.last k')) (hQ m (List.mem_cons_self ..)) Li Ui hLU]
      have hterm : ∑ x ∈ Finset.Icc Li Ui, Poly.eval (m :: Q) (Fin.snoc z' x) =
          (m.1 * ∏ i : Fin k', (z' i : ℚ) ^ (m.2 i.castSucc)) *
            (∑ x ∈ Finset.Icc Li Ui, (x : ℚ) ^ (m.2 (Fin.last k'))) +
          ∑ x ∈ Finset.Icc Li Ui, Poly.eval Q (Fin.snoc z' x) := by
        simp_rw [Poly.eval_cons]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro x _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        ring
      rw [hterm]; ring
  have := hfold P hdeg []
  simpa [Poly.elimLast, Poly.eval] using this

/-! ## 3. Difference-Bound Matrices (`DBM k`) and Exact Elimination (`sumDBM`) -/

/-- A $k$-variable integer Difference-Bound Matrix (DBM):
`lo i ≤ z i ≤ hi i` for all `i`, and `z i - z j ≤ diffHi i j` for all `i, j`. -/
structure DBM (k : ℕ) where
  lo : Fin k → ℤ
  hi : Fin k → ℤ
  diffHi : Fin k → Fin k → ℤ

/-- Membership predicate for `z : Fin k → ℤ` in a `DBM k`. -/
def DBM.Mem {k : ℕ} (M : DBM k) (z : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, M.lo i ≤ z i ∧ z i ≤ M.hi i) ∧
  (∀ i j : Fin k, z i - z j ≤ M.diffHi i j)

instance {k : ℕ} (M : DBM k) (z : Fin k → ℤ) : Decidable (M.Mem z) := by
  unfold DBM.Mem; infer_instance

/-- Finite set of all integer points in `M : DBM k`. -/
def DBM.toFinset {k : ℕ} (M : DBM k) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset (fun i : Fin k => Finset.Icc (M.lo i) (M.hi i))).filter (fun z => M.Mem z)

theorem DBM.mem_toFinset {k : ℕ} (M : DBM k) (z : Fin k → ℤ) :
    z ∈ M.toFinset ↔ M.Mem z := by
  unfold DBM.toFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => Finset.mem_Icc.mpr (h.1 i), h⟩

/-- Tighten a single lower bound `lo i := max (lo i) c`. -/
def DBM.addLo {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) : DBM k :=
  { M with lo := fun r => if r = i then max (M.lo r) c else M.lo r }

/-- Tighten a single upper bound `hi i := min (hi i) c`. -/
def DBM.addHi {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) : DBM k :=
  { M with hi := fun r => if r = i then min (M.hi r) c else M.hi r }

/-- Tighten a single difference bound `z i - z j ≤ c`. -/
def DBM.addDiff {k : ℕ} (M : DBM k) (i j : Fin k) (c : ℤ) : DBM k :=
  { M with diffHi := fun r s => if r = i ∧ s = j then min (M.diffHi r s) c else M.diffHi r s }

/-- An affine bound on `z (Fin.last k')` indexed by `Fin (k' + 1)`:
- for `a = Fin.castSucc r`, represents `z' r + c`,
- for `a = Fin.last k'`, represents constant `c`. -/
def evalBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) (z' : Fin k' → ℤ) : ℤ :=
  Fin.lastCases (c (Fin.last k')) (fun r => z' r + c r.castSucc) a

def polyBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) : Poly k' :=
  Fin.lastCases (Poly.const (c (Fin.last k') : ℚ))
    (fun r => Poly.add (Poly.var r) (Poly.const (c r.castSucc : ℚ))) a

theorem eval_polyBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) (z' : Fin k' → ℤ) :
    Poly.eval (polyBound c a) z' = (evalBound c a z' : ℚ) := by
  refine Fin.lastCases ?_ ?_ a
  · simp [polyBound, evalBound, Poly.eval_const]
  · intro r
    simp [polyBound, evalBound, Poly.eval_add, Poly.eval_var, Poly.eval_const]

/-- Impose the linear inequality `evalBound c1 a z' ≤ evalBound c2 b z' + offset` onto `M : DBM k'`.
Returns `none` if the inequality is a pure constant contradiction (`c1 > c2 + offset`),
otherwise returns `some M'` with exact membership equivalence! -/
def DBM.addBoundLe {k' : ℕ} (M : DBM k')
    (c1 : Fin (k' + 1) → ℤ) (a : Fin (k' + 1))
    (c2 : Fin (k' + 1) → ℤ) (b : Fin (k' + 1)) (offset : ℤ) : Option (DBM k') :=
  Fin.lastCases
    (Fin.lastCases
      (if c1 (Fin.last k') ≤ c2 (Fin.last k') + offset then some M else none)
      (fun s => some (M.addLo s (c1 (Fin.last k') - c2 s.castSucc - offset)))
      b)
    (fun r =>
      Fin.lastCases
        (some (M.addHi r (c2 (Fin.last k') + offset - c1 r.castSucc)))
        (fun s => some (M.addDiff r s (c2 s.castSucc + offset - c1 r.castSucc)))
        b)
    a

theorem DBM.mem_addBoundLe {k' : ℕ} (M : DBM k')
    (c1 : Fin (k' + 1) → ℤ) (a : Fin (k' + 1))
    (c2 : Fin (k' + 1) → ℤ) (b : Fin (k' + 1)) (offset : ℤ) (z' : Fin k' → ℤ) :
    (match M.addBoundLe c1 a c2 b offset with
      | none => False
      | some M' => M'.Mem z') ↔
    (M.Mem z' ∧ evalBound c1 a z' ≤ evalBound c2 b z' + offset) := by
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · -- both constant
    simp only [DBM.addBoundLe, evalBound, Fin.lastCases_last]
    split_ifs with h
    · simp [h]
    · simp [h]
  · -- a constant, b = s
    intro s
    unfold DBM.addBoundLe evalBound DBM.Mem DBM.addLo
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨fun i => ?_, h2⟩, ?_⟩
      · have hi := h1 i
        by_cases his : i = s
        · subst his; rw [if_pos rfl] at hi; exact ⟨(max_le_iff.mp hi.1).1, hi.2⟩
        · rw [if_neg his] at hi; exact hi
      · have hs := h1 s; rw [if_pos rfl] at hs; have := (max_le_iff.mp hs.1).2; omega
    · intro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨fun i => ?_, h2⟩
      by_cases his : i = s
      · subst his; rw [if_pos rfl]; exact ⟨max_le (h1 i).1 (by omega), (h1 i).2⟩
      · rw [if_neg his]; exact h1 i
  · -- a = r, b constant
    intro r
    unfold DBM.addBoundLe evalBound DBM.Mem DBM.addHi
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨fun i => ?_, h2⟩, ?_⟩
      · have hi := h1 i
        by_cases hir : i = r
        · subst hir; rw [if_pos rfl] at hi; exact ⟨hi.1, (le_min_iff.mp hi.2).1⟩
        · rw [if_neg hir] at hi; exact hi
      · have hr := h1 r; rw [if_pos rfl] at hr; have := (le_min_iff.mp hr.2).2; omega
    · intro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨fun i => ?_, h2⟩
      by_cases hir : i = r
      · subst hir; rw [if_pos rfl]; exact ⟨(h1 i).1, le_min (h1 i).2 (by omega)⟩
      · rw [if_neg hir]; exact h1 i
  · -- a = r, b = s
    intro s r
    unfold DBM.addBoundLe evalBound DBM.Mem DBM.addDiff
    simp only [Fin.lastCases_castSucc]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨h1, fun i j => ?_⟩, ?_⟩
      · have hij := h2 i j
        by_cases h : i = r ∧ j = s
        · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩] at hij; exact (le_min_iff.mp hij).1
        · rw [if_neg h] at hij; exact hij
      · have hrs := h2 r s; rw [if_pos ⟨rfl, rfl⟩] at hrs; have := (le_min_iff.mp hrs).2; omega
    · intro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨h1, fun i j => ?_⟩
      by_cases h : i = r ∧ j = s
      · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩]; exact le_min (h2 i j) (by omega)
      · rw [if_neg h]; exact h2 i j

/-- Restrict a `DBM (k' + 1)` to its first `k'` coordinates (ignoring constraints on `Fin.last k'`). -/
def DBM.restrict {k' : ℕ} (M : DBM (k' + 1)) : DBM k' where
  lo i := M.lo i.castSucc
  hi i := M.hi i.castSucc
  diffHi i j := M.diffHi i.castSucc j.castSucc

/-- Lower-bound offsets for `z (Fin.last k')` in `M : DBM (k' + 1)`:
`evalBound M.loOffsets a z' ≤ z (Fin.last k')`. -/
def DBM.loOffsets {k' : ℕ} (M : DBM (k' + 1)) : Fin (k' + 1) → ℤ :=
  Fin.lastCases (M.lo (Fin.last k')) (fun r => - M.diffHi r.castSucc (Fin.last k'))

/-- Upper-bound offsets for `z (Fin.last k')` in `M : DBM (k' + 1)`:
`z (Fin.last k') ≤ evalBound M.hiOffsets b z'`. -/
def DBM.hiOffsets {k' : ℕ} (M : DBM (k' + 1)) : Fin (k' + 1) → ℤ :=
  Fin.lastCases (M.hi (Fin.last k')) (fun r => M.diffHi (Fin.last k') r.castSucc)

/-- Check if `M.diffHi (Fin.last k') (Fin.last k') ≥ 0` (the diagonal self-difference constraint). -/
def DBM.lastDiagOk {k' : ℕ} (M : DBM (k' + 1)) : Bool :=
  decide (0 ≤ M.diffHi (Fin.last k') (Fin.last k'))

theorem DBM.mem_snoc_iff {k' : ℕ} (M : DBM (k' + 1)) (z' : Fin k' → ℤ) (x : ℤ) :
    M.Mem (Fin.snoc z' x) ↔
      M.restrict.Mem z' ∧
      0 ≤ M.diffHi (Fin.last k') (Fin.last k') ∧
      (∀ a : Fin (k' + 1), evalBound M.loOffsets a z' ≤ x) ∧
      (∀ b : Fin (k' + 1), x ≤ evalBound M.hiOffsets b z') := by
  unfold DBM.Mem DBM.restrict
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨fun i => by simpa [Fin.snoc_castSucc] using h1 i.castSucc,
             fun i j => by simpa [Fin.snoc_castSucc] using h2 i.castSucc j.castSucc⟩,
            ?_, ?_, ?_⟩
    · have := h2 (Fin.last k') (Fin.last k'); simp only [Fin.snoc_last, sub_self] at this; exact this
    · intro a; refine Fin.lastCases ?_ ?_ a
      · simp only [evalBound, DBM.loOffsets, Fin.lastCases_last]
        simpa [Fin.snoc_last] using (h1 (Fin.last k')).1
      · intro r
        simp only [evalBound, DBM.loOffsets, Fin.lastCases_castSucc]
        have := h2 r.castSucc (Fin.last k')
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at this; omega
    · intro b; refine Fin.lastCases ?_ ?_ b
      · simp only [evalBound, DBM.hiOffsets, Fin.lastCases_last]
        simpa [Fin.snoc_last] using (h1 (Fin.last k')).2
      · intro r
        simp only [evalBound, DBM.hiOffsets, Fin.lastCases_castSucc]
        have := h2 (Fin.last k') r.castSucc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at this; omega
  · intro ⟨⟨h1, h2⟩, hdiag, hlo, hhi⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        have hL := hlo (Fin.last k'); simp only [evalBound, DBM.loOffsets, Fin.lastCases_last] at hL
        have hU := hhi (Fin.last k'); simp only [evalBound, DBM.hiOffsets, Fin.lastCases_last] at hU
        exact ⟨hL, hU⟩
      · intro r; simp only [Fin.snoc_castSucc]; exact h1 r
    · refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · simp only [Fin.snoc_last, sub_self]; exact hdiag
      · intro s
        have hU := hhi s.castSucc; simp only [evalBound, DBM.hiOffsets, Fin.lastCases_castSucc] at hU
        simp only [Fin.snoc_last, Fin.snoc_castSucc]; omega
      · intro r
        have hL := hlo r.castSucc; simp only [evalBound, DBM.loOffsets, Fin.lastCases_castSucc] at hL
        simp only [Fin.snoc_last, Fin.snoc_castSucc]; omega
      · intro r s; simp only [Fin.snoc_castSucc]; exact h2 s r

/-- Build the branch `DBM k'` where `a` is the first-maximum lower bound,
`b` is the first-minimum upper bound, and `L a ≤ U b`. -/
def DBM.branchDBM {k' : ℕ} (M : DBM (k' + 1)) (a b : Fin (k' + 1)) : Option (DBM k') :=
  let cL := M.loOffsets
  let cU := M.hiOffsets
  let init : Option (DBM k') := M.restrict.addBoundLe cL a cU b 0
  let step1 := (List.finRange (k' + 1)).foldl (fun acc i =>
    acc.bind fun cur =>
      if i.val < a.val then cur.addBoundLe cL i cL a (-1)
      else if a.val < i.val then cur.addBoundLe cL i cL a 0
      else some cur) init
  (List.finRange (k' + 1)).foldl (fun acc j =>
    acc.bind fun cur =>
      if j.val < b.val then cur.addBoundLe cU b cU j (-1)
      else if b.val < j.val then cur.addBoundLe cU b cU j 0
      else some cur) step1

/-- Predicate characterizing when `(a, b)` is the unique tie-broken `(argmax L, argmin U)`
with non-empty interval `L a ≤ U b`. -/
def IsActiveBranch {k' : ℕ} (M : DBM (k' + 1)) (z' : Fin k' → ℤ) (a b : Fin (k' + 1)) : Prop :=
  M.restrict.Mem z' ∧
  evalBound M.loOffsets a z' ≤ evalBound M.hiOffsets b z' ∧
  (∀ i : Fin (k' + 1), i.val < a.val → evalBound M.loOffsets i z' < evalBound M.loOffsets a z') ∧
  (∀ i : Fin (k' + 1), a.val < i.val → evalBound M.loOffsets i z' ≤ evalBound M.loOffsets a z') ∧
  (∀ j : Fin (k' + 1), j.val < b.val → evalBound M.hiOffsets b z' < evalBound M.hiOffsets j z') ∧
  (∀ j : Fin (k' + 1), b.val < j.val → evalBound M.hiOffsets b z' ≤ evalBound M.hiOffsets j z')

instance {k' : ℕ} (M : DBM (k' + 1)) (z' : Fin k' → ℤ) (a b : Fin (k' + 1)) :
    Decidable (IsActiveBranch M z' a b) := by
  unfold IsActiveBranch; infer_instance

theorem DBM.mem_branchDBM {k' : ℕ} (M : DBM (k' + 1)) (a b : Fin (k' + 1)) (z' : Fin k' → ℤ) :
    (match M.branchDBM a b with
      | none => False
      | some M' => M'.Mem z') ↔ IsActiveBranch M z' a b := by
  unfold DBM.branchDBM IsActiveBranch
  dsimp only
  -- Helper lemma for folding a list of option-tightening steps
  have hfoldL : ∀ (l : List (Fin (k' + 1))) (acc : Option (DBM k')),
      (match l.foldl (fun cur i =>
        cur.bind fun m =>
          if i.val < a.val then m.addBoundLe M.loOffsets i M.loOffsets a (-1)
          else if a.val < i.val then m.addBoundLe M.loOffsets i M.loOffsets a 0
          else some m) acc with
        | none => False | some M' => M'.Mem z') ↔
      ((match acc with | none => False | some m => m.Mem z') ∧
       (∀ i ∈ l, i.val < a.val → evalBound M.loOffsets i z' < evalBound M.loOffsets a z') ∧
       (∀ i ∈ l, a.val < i.val → evalBound M.loOffsets i z' ≤ evalBound M.loOffsets a z')) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : (match acc.bind fun m =>
          if i.val < a.val then m.addBoundLe M.loOffsets i M.loOffsets a (-1)
          else if a.val < i.val then m.addBoundLe M.loOffsets i M.loOffsets a 0
          else some m with | none => False | some m => m.Mem z') ↔
          ((match acc with | none => False | some m => m.Mem z') ∧
           (i.val < a.val → evalBound M.loOffsets i z' < evalBound M.loOffsets a z') ∧
           (a.val < i.val → evalBound M.loOffsets i z' ≤ evalBound M.loOffsets a z')) := by
        cases acc with
        | none => simp
        | some m =>
          simp only [Option.bind_some]
          split_ifs with h1 h2
          · rw [DBM.mem_addBoundLe]; constructor
            · intro ⟨hm, hle⟩; exact ⟨hm, fun _ => by omega, fun h => by omega⟩
            · intro ⟨hm, hlt, _⟩; exact ⟨hm, by have := hlt h1; omega⟩
          · rw [DBM.mem_addBoundLe]; constructor
            · intro ⟨hm, hle⟩; exact ⟨hm, fun h => by omega, fun _ => by omega⟩
            · intro ⟨hm, _, hle⟩; exact ⟨hm, by have := hle h2; omega⟩
          · constructor
            · intro hm; exact ⟨hm, fun h => by omega, fun h => by omega⟩
            · intro ⟨hm, _, _⟩; exact hm
      rw [hstep]
      exact ⟨fun ⟨⟨ha, h1, h2⟩, h3, h4⟩ => ⟨ha, fun x hx => hx.elim (fun h => h ▸ h1) (h3 x), fun x hx => hx.elim (fun h => h ▸ h2) (h4 x)⟩, fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1 _ (Or.inl rfl), h2 _ (Or.inl rfl)⟩, fun x hx => h1 x (Or.inr hx), fun x hx => h2 x (Or.inr hx)⟩⟩
  have hfoldU : ∀ (l : List (Fin (k' + 1))) (acc : Option (DBM k')),
      (match l.foldl (fun cur j =>
        cur.bind fun m =>
          if j.val < b.val then m.addBoundLe M.hiOffsets b M.hiOffsets j (-1)
          else if b.val < j.val then m.addBoundLe M.hiOffsets b M.hiOffsets j 0
          else some m) acc with
        | none => False | some M' => M'.Mem z') ↔
      ((match acc with | none => False | some m => m.Mem z') ∧
       (∀ j ∈ l, j.val < b.val → evalBound M.hiOffsets b z' < evalBound M.hiOffsets j z') ∧
       (∀ j ∈ l, b.val < j.val → evalBound M.hiOffsets b z' ≤ evalBound M.hiOffsets j z')) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : (match acc.bind fun m =>
          if j.val < b.val then m.addBoundLe M.hiOffsets b M.hiOffsets j (-1)
          else if b.val < j.val then m.addBoundLe M.hiOffsets b M.hiOffsets j 0
          else some m with | none => False | some m => m.Mem z') ↔
          ((match acc with | none => False | some m => m.Mem z') ∧
           (j.val < b.val → evalBound M.hiOffsets b z' < evalBound M.hiOffsets j z') ∧
           (b.val < j.val → evalBound M.hiOffsets b z' ≤ evalBound M.hiOffsets j z')) := by
        cases acc with
        | none => simp
        | some m =>
          simp only [Option.bind_some]
          split_ifs with h1 h2
          · rw [DBM.mem_addBoundLe]; constructor
            · intro ⟨hm, hle⟩; exact ⟨hm, fun _ => by omega, fun h => by omega⟩
            · intro ⟨hm, hlt, _⟩; exact ⟨hm, by have := hlt h1; omega⟩
          · rw [DBM.mem_addBoundLe]; constructor
            · intro ⟨hm, hle⟩; exact ⟨hm, fun h => by omega, fun _ => by omega⟩
            · intro ⟨hm, _, hle⟩; exact ⟨hm, by have := hle h2; omega⟩
          · constructor
            · intro hm; exact ⟨hm, fun h => by omega, fun h => by omega⟩
            · intro ⟨hm, _, _⟩; exact hm
      rw [hstep]
      exact ⟨fun ⟨⟨ha, h1, h2⟩, h3, h4⟩ => ⟨ha, fun x hx => hx.elim (fun h => h ▸ h1) (h3 x), fun x hx => hx.elim (fun h => h ▸ h2) (h4 x)⟩, fun ⟨ha, h1, h2⟩ => ⟨⟨ha, h1 _ (Or.inl rfl), h2 _ (Or.inl rfl)⟩, fun x hx => h1 x (Or.inr hx), fun x hx => h2 x (Or.inr hx)⟩⟩
  rw [hfoldU, hfoldL, DBM.mem_addBoundLe]
  simp only [List.mem_finRange, true_implies, add_zero]
  tauto

/-- **Exact Computable Polynomial Summation Over `DBM k`**:
Computes $\sum_{z \in M \cap \mathbb{Z}^k} P(z)$ in exact $\mathbb{Q}$ arithmetic,
independent of coordinate range $N$ (time $O((k!)^2 \cdot \text{poly}(\log N))$). -/
def sumDBM : (k : ℕ) → DBM k → Poly k → ℚ
  | 0, _, P => Poly.eval P Fin.elim0
  | k' + 1, M, P =>
    if M.lastDiagOk then
      ∑ a : Fin (k' + 1), ∑ b : Fin (k' + 1),
        match M.branchDBM a b with
        | none => 0
        | some M' =>
          sumDBM k' M' (Poly.elimLast P (polyBound M.loOffsets a) (polyBound M.hiOffsets b))
    else 0

/-- Helper: total degree bound on `Poly k` (every variable has degree `≤ d`). -/
def Poly.DegLe {k : ℕ} (P : Poly k) (d : ℕ) : Prop :=
  ∀ m ∈ P, (∑ i : Fin k, m.2 i) ≤ d

theorem Poly.degLe_add {k : ℕ} {P Q : Poly k} {d : ℕ} (hP : P.DegLe d) (hQ : Q.DegLe d) :
    (Poly.add P Q).DegLe d := by
  intro m hm
  unfold Poly.add at hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact hP m h1
  · exact hQ m h2

theorem Poly.degLe_scale {k : ℕ} {P : Poly k} {d : ℕ} (c : ℚ) (hP : P.DegLe d) :
    (Poly.scale c P).DegLe d := by
  intro m hm
  unfold Poly.scale at hm
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  exact hP m' hm'

theorem Poly.degLe_const {k : ℕ} (c : ℚ) (d : ℕ) : (Poly.const (k := k) c).DegLe d := by
  intro m hm
  simp only [Poly.const, List.mem_singleton] at hm
  subst hm; simp

theorem Poly.degLe_var {k : ℕ} (i : Fin k) {d : ℕ} (hd : 1 ≤ d) : (Poly.var i).DegLe d := by
  intro m hm
  simp only [Poly.var, List.mem_singleton] at hm
  subst hm
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hd

theorem Poly.degLe_mulMon {k : ℕ} {m0 : ℚ × (Fin k → ℕ)} {P : Poly k} {d1 d2 : ℕ}
    (hm0 : (∑ i : Fin k, m0.2 i) ≤ d1) (hP : P.DegLe d2) :
    (Poly.mulMon m0 P).DegLe (d1 + d2) := by
  intro m hm
  unfold Poly.mulMon at hm
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  dsimp only
  rw [Finset.sum_add_distrib]
  have := hP m' hm'
  omega

theorem Poly.degLe_mul {k : ℕ} {P Q : Poly k} {d1 d2 : ℕ} (hP : P.DegLe d1) (hQ : Q.DegLe d2) :
    (Poly.mul P Q).DegLe (d1 + d2) := by
  have hfold : ∀ (l : Poly k) (acc : Poly k), l.DegLe d1 → acc.DegLe (d1 + d2) →
      (l.foldl (fun a m => Poly.add a (Poly.mulMon m Q)) acc).DegLe (d1 + d2) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons m l ih =>
      intro acc hl hacc
      apply ih
      · intro m' hm'; exact hl m' (List.mem_cons_of_mem m hm')
      · exact Poly.degLe_add hacc (Poly.degLe_mulMon (hl m (List.mem_cons_self ..)) hQ)
  exact hfold P [] hP (fun _ h => by cases h)

theorem Poly.degLe_pow {k : ℕ} {P : Poly k} {d n : ℕ} (hP : P.DegLe d) :
    (Poly.pow P n).DegLe (n * d) := by
  induction n with
  | zero => simp [Poly.pow]; exact Poly.degLe_const 1 0
  | succ m ih =>
    rw [Poly.pow, Nat.succ_mul, add_comm]
    exact Poly.degLe_mul hP ih

theorem Poly.degLe_mono {k : ℕ} {P : Poly k} {d1 d2 : ℕ} (h : P.DegLe d1) (hle : d1 ≤ d2) :
    P.DegLe d2 := fun m hm => le_trans (h m hm) hle

theorem Poly.degLe_polyBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) :
    (polyBound c a).DegLe 1 := by
  refine Fin.lastCases ?_ ?_ a
  · simp only [polyBound, Fin.lastCases_last]; exact Poly.degLe_const _ 1
  · intro r; simp only [polyBound, Fin.lastCases_castSucc]
    exact Poly.degLe_add (Poly.degLe_var r (le_refl 1)) (Poly.degLe_const _ 1)

theorem Poly.degLe_faulhaber {k : ℕ} (d : ℕ) {n : Poly k} (hn : n.DegLe 1) :
    (Poly.faulhaber d n).DegLe (d + 1) := by
  unfold Poly.faulhaber
  have hn1 : (Poly.add n (Poly.const (-1))).DegLe 1 := Poly.degLe_add hn (Poly.degLe_const _ 1)
  have hn2 : (Poly.add (Poly.scale 2 n) (Poly.const (-1))).DegLe 1 :=
    Poly.degLe_add (Poly.degLe_scale 2 hn) (Poly.degLe_const _ 1)
  have hnSq : (Poly.pow n 2).DegLe 2 := by simpa using Poly.degLe_pow (n := 2) hn
  have hn1Sq : (Poly.pow (Poly.add n (Poly.const (-1))) 2).DegLe 2 := by
    simpa using Poly.degLe_pow (n := 2) hn1
  match d with
  | 0 => exact hn
  | 1 => exact Poly.degLe_scale _ (Poly.degLe_mul hn hn1)
  | 2 => exact Poly.degLe_scale _ (Poly.degLe_mul (Poly.degLe_mul hn hn1) hn2)
  | 3 => exact Poly.degLe_mono (Poly.degLe_scale _ (Poly.degLe_mul hnSq hn1Sq)) (by omega)
  | 4 =>
    have hq : (Poly.add (Poly.add (Poly.scale 3 (Poly.pow n 2)) (Poly.scale (-3) n)) (Poly.const (-1))).DegLe 2 :=
      Poly.degLe_add (Poly.degLe_add (Poly.degLe_scale _ hnSq) (Poly.degLe_mono (Poly.degLe_scale _ hn) (by omega)))
        (Poly.degLe_const _ 2)
    exact Poly.degLe_mono (Poly.degLe_scale _ (Poly.degLe_mul (Poly.degLe_mul (Poly.degLe_mul hn hn1) hn2) hq)) (by omega)
  | 5 =>
    have hq : (Poly.add (Poly.add (Poly.scale 2 (Poly.pow n 2)) (Poly.scale (-2) n)) (Poly.const (-1))).DegLe 2 :=
      Poly.degLe_add (Poly.degLe_add (Poly.degLe_scale _ hnSq) (Poly.degLe_mono (Poly.degLe_scale _ hn) (by omega)))
        (Poly.degLe_const _ 2)
    exact Poly.degLe_mono (Poly.degLe_scale _ (Poly.degLe_mul (Poly.degLe_mul hnSq hn1Sq) hq)) (by omega)
  | d + 6 => intro _ h; cases h

theorem Poly.degLe_sumPowIcc {k : ℕ} (d : ℕ) {L U : Poly k} (hL : L.DegLe 1) (hU : U.DegLe 1) :
    (Poly.sumPowIcc d L U).DegLe (d + 1) := by
  unfold Poly.sumPowIcc
  dsimp only
  have hn : (Poly.add (Poly.add U (Poly.scale (-1) L)) (Poly.const 1)).DegLe 1 :=
    Poly.degLe_add (Poly.degLe_add hU (Poly.degLe_scale _ hL)) (Poly.degLe_const _ 1)
  have hfold : ∀ (l : List ℕ) (acc : Poly k), (∀ r ∈ l, r ≤ d) → acc.DegLe (d + 1) →
      (l.foldl (fun a r =>
        Poly.add a (Poly.scale (Nat.choose d r : ℚ)
          (Poly.mul (Poly.pow L (d - r))
            (Poly.faulhaber r (Poly.add (Poly.add U (Poly.scale (-1) L)) (Poly.const 1)))))) acc).DegLe (d + 1) := by
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons r rs ih =>
      intro acc hl hacc
      apply ih
      · intro r' hr'; exact hl r' (List.mem_cons_of_mem r hr')
      · apply Poly.degLe_add hacc
        apply Poly.degLe_scale
        have hr : r ≤ d := hl r (List.mem_cons_self ..)
        have h1 : (Poly.pow L (d - r)).DegLe (d - r) := by simpa using Poly.degLe_pow (n := d - r) hL
        have h2 := Poly.degLe_faulhaber r hn
        exact Poly.degLe_mono (Poly.degLe_mul h1 h2) (by omega)
  exact hfold (List.range (d + 1)) [] (fun r hr => by rw [List.mem_range] at hr; omega) (fun _ h => by cases h)

theorem Poly.degLe_elimLast {k' : ℕ} {P : Poly (k' + 1)} {d : ℕ} (hP : P.DegLe d)
    {L U : Poly k'} (hL : L.DegLe 1) (hU : U.DegLe 1) :
    (Poly.elimLast P L U).DegLe (d + 1) := by
  unfold Poly.elimLast
  have hfold : ∀ (Q : Poly (k' + 1)) (acc : Poly k'), Q.DegLe d → acc.DegLe (d + 1) →
      (Q.foldl (fun a m =>
        let dLast := m.2 (Fin.last k')
        let mBase : ℚ × (Fin k' → ℕ) := (m.1, fun i => m.2 i.castSucc)
        Poly.add a (Poly.mulMon mBase (Poly.sumPowIcc dLast L U))) acc).DegLe (d + 1) := by
    intro Q
    induction Q with
    | nil => intro acc _ hacc; exact hacc
    | cons m Q ih =>
      intro acc hQ hacc
      apply ih
      · intro m' hm'; exact hQ m' (List.mem_cons_of_mem m hm')
      · apply Poly.degLe_add hacc
        have hm := hQ m (List.mem_cons_self ..)
        rw [Fin.sum_univ_castSucc] at hm
        have h1 := Poly.degLe_mulMon (m0 := (m.1, fun i : Fin k' => m.2 i.castSucc))
          (le_refl (∑ i : Fin k', m.2 i.castSucc)) (Poly.degLe_sumPowIcc (m.2 (Fin.last k')) hL hU)
        exact Poly.degLe_mono h1 (by omega)
  exact hfold P [] hP (fun _ h => by cases h)

/-- Helper: every finite non-empty function `Fin (k' + 1) → ℤ` has a unique first maximum. -/
private theorem exists_unique_first_max {k' : ℕ} (f : Fin (k' + 1) → ℤ) :
    ∃! a : Fin (k' + 1),
      (∀ i : Fin (k' + 1), i.val < a.val → f i < f a) ∧
      (∀ i : Fin (k' + 1), a.val < i.val → f i ≤ f a) := by
  have hne : (Finset.univ : Finset (Fin (k' + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
  set M := (Finset.univ : Finset (Fin (k' + 1))).sup' hne f
  have hS_ne : ((Finset.univ : Finset (Fin (k' + 1))).filter (fun i => f i = M)).Nonempty := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne f
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0.symm⟩⟩
  set a := ((Finset.univ : Finset (Fin (k' + 1))).filter (fun i => f i = M)).min' hS_ne
  have ha_mem : f a = M := (Finset.mem_filter.mp (Finset.min'_mem _ hS_ne)).2
  have ha_le : ∀ i : Fin (k' + 1), f i ≤ f a := fun i => by
    rw [ha_mem]; exact Finset.le_sup' f (Finset.mem_univ i)
  refine ⟨a, ⟨fun i hi => ?_, fun i _ => ha_le i⟩, fun a' ⟨h1, h2⟩ => ?_⟩
  · have hle := ha_le i
    by_contra hnot
    have heq : f i = M := by omega
    have hmin : a ≤ i := Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    exact not_le.mpr hi hmin
  · by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · have hle1 := ha_le a'
      have hle2 := h2 a hlt
      have heq : f a' = M := by omega
      have hmin : a ≤ a' := Finset.min'_le _ a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      exact not_le.mpr hlt hmin
    · have := h1 a hgt
      have := ha_le a'
      omega

/-- Helper: every finite non-empty function `Fin (k' + 1) → ℤ` has a unique first minimum. -/
private theorem exists_unique_first_min {k' : ℕ} (f : Fin (k' + 1) → ℤ) :
    ∃! b : Fin (k' + 1),
      (∀ j : Fin (k' + 1), j.val < b.val → f b < f j) ∧
      (∀ j : Fin (k' + 1), b.val < j.val → f b ≤ f j) := by
  obtain ⟨b, ⟨h1, h2⟩, huniq⟩ := exists_unique_first_max (fun j => - f j)
  refine ⟨b, ⟨fun j hj => by have := h1 j hj; omega, fun j hj => by have := h2 j hj; omega⟩, ?_⟩
  intro b' ⟨h1', h2'⟩
  exact huniq b' ⟨fun j hj => by have := h1' j hj; omega, fun j hj => by have := h2' j hj; omega⟩

/-- **Main Correctness Theorem for `sumDBM`**:
Whenever `P.DegLe d` and `k + d ≤ 6`, `sumDBM k M P` equals the exact sum of `P.eval z`
over all integer points `z ∈ M.toFinset`. -/
theorem sumDBM_eq_finset_sum : ∀ (k : ℕ) (M : DBM k) (P : Poly k) (d : ℕ),
    P.DegLe d → k + d ≤ 6 →
    sumDBM k M P = ∑ z ∈ M.toFinset, Poly.eval P z
  | 0, M, P, _, _, _ => by
    unfold sumDBM
    have huniv : M.toFinset = {Fin.elim0} := by
      ext z; rw [DBM.mem_toFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro h; subst h; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [huniv, Finset.sum_singleton]
  | k' + 1, M, P, d, hPdeg, hkd => by
    unfold sumDBM
    by_cases hdiag : 0 ≤ M.diffHi (Fin.last k') (Fin.last k')
    · have hok : M.lastDiagOk = true := decide_eq_true hdiag
      simp only [hok, ↓reduceIte]
      -- Apply induction hypothesis to each branch `(a, b)`
      have hbranch_eq : ∀ a b : Fin (k' + 1),
          (match M.branchDBM a b with
            | none => 0
            | some M' => sumDBM k' M' (Poly.elimLast P (polyBound M.loOffsets a) (polyBound M.hiOffsets b))) =
          ∑ z' ∈ M.restrict.toFinset,
            if IsActiveBranch M z' a b then
              ∑ x ∈ Finset.Icc (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z'),
                Poly.eval P (Fin.snoc z' x)
            else 0 := by
        intro a b
        have hP5 : ∀ m ∈ P, m.2 (Fin.last k') ≤ 5 := fun m hm => by
          have := hPdeg m hm
          have hle : m.2 (Fin.last k') ≤ ∑ i : Fin (k' + 1), m.2 i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        cases hbr : M.branchDBM a b with
        | none =>
          symm
          apply Finset.sum_eq_zero
          intro z' _
          have hnot : ¬ IsActiveBranch M z' a b := by
            rw [← DBM.mem_branchDBM, hbr]; exact id
          rw [if_neg hnot]
        | some M' =>
          have hdeg' : (Poly.elimLast P (polyBound M.loOffsets a) (polyBound M.hiOffsets b)).DegLe (d + 1) :=
            Poly.degLe_elimLast hPdeg (Poly.degLe_polyBound _ _) (Poly.degLe_polyBound _ _)
          dsimp only
          rw [sumDBM_eq_finset_sum k' M' _ (d + 1) hdeg' (by omega)]
          rw [← Finset.sum_filter]
          have hsub : M'.toFinset = M.restrict.toFinset.filter (fun z' => IsActiveBranch M z' a b) := by
            ext z'
            rw [DBM.mem_toFinset, Finset.mem_filter, DBM.mem_toFinset]
            have hmem := DBM.mem_branchDBM M a b z'
            rw [hbr] at hmem
            exact ⟨fun h => ⟨(hmem.mp h).1, hmem.mp h⟩, fun ⟨_, h⟩ => hmem.mpr h⟩
          rw [hsub]
          apply Finset.sum_congr rfl
          intro z' hz'
          have hact : IsActiveBranch M z' a b := (Finset.mem_filter.mp hz').2
          exact Poly.eval_elimLast P hP5 _ _ z' _ _
            (eval_polyBound M.loOffsets a z') (eval_polyBound M.hiOffsets b z') hact.2.1
      simp_rw [hbranch_eq]
      -- Swap sums over (a, b) and z' ∈ M.restrict.toFinset
      have hswap1 : (∑ a : Fin (k' + 1), ∑ b : Fin (k' + 1), ∑ z' ∈ M.restrict.toFinset,
            if IsActiveBranch M z' a b then
              ∑ x ∈ Finset.Icc (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z'),
                Poly.eval P (Fin.snoc z' x)
            else 0) =
          ∑ a : Fin (k' + 1), ∑ z' ∈ M.restrict.toFinset, ∑ b : Fin (k' + 1),
            if IsActiveBranch M z' a b then
              ∑ x ∈ Finset.Icc (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z'),
                Poly.eval P (Fin.snoc z' x)
            else 0 :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap1, Finset.sum_comm]
      -- Simplify inner double sum over (a, b) for each z' ∈ M.restrict.toFinset
      have hinner : ∀ z' ∈ M.restrict.toFinset,
          (∑ a : Fin (k' + 1), ∑ b : Fin (k' + 1),
            if IsActiveBranch M z' a b then
              ∑ x ∈ Finset.Icc (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z'),
                Poly.eval P (Fin.snoc z' x)
            else 0) =
          ∑ x ∈ (Finset.Icc (M.lo (Fin.last k')) (M.hi (Fin.last k'))).filter
              (fun x => M.Mem (Fin.snoc z' x)),
            Poly.eval P (Fin.snoc z' x) := by
        intro z' hz'
        have hz'_mem : M.restrict.Mem z' := (DBM.mem_toFinset _ _).mp hz'
        obtain ⟨a0, ⟨ha1, ha2⟩, ha_uniq⟩ := exists_unique_first_max (fun i => evalBound M.loOffsets i z')
        obtain ⟨b0, ⟨hb1, hb2⟩, hb_uniq⟩ := exists_unique_first_min (fun j => evalBound M.hiOffsets j z')
        -- Collapse the double sum to (a0, b0)
        have ha_all : ∀ i : Fin (k' + 1), evalBound M.loOffsets i z' ≤ evalBound M.loOffsets a0 z' := by
          intro i
          rcases lt_trichotomy i.val a0.val with h | h | h
          · exact le_of_lt (ha1 i h)
          · have : i = a0 := Fin.ext h; subst this; exact le_refl _
          · exact ha2 i h
        have hb_all : ∀ j : Fin (k' + 1), evalBound M.hiOffsets b0 z' ≤ evalBound M.hiOffsets j z' := by
          intro j
          rcases lt_trichotomy j.val b0.val with h | h | h
          · exact le_of_lt (hb1 j h)
          · have : j = b0 := Fin.ext h; subst this; exact le_refl _
          · exact hb2 j h
        have honly : ∀ a b : Fin (k' + 1), IsActiveBranch M z' a b → a = a0 ∧ b = b0 := by
          intro a b ⟨_, _, h1, h2, h3, h4⟩
          exact ⟨ha_uniq a ⟨h1, h2⟩, hb_uniq b ⟨h3, h4⟩⟩
        rw [Finset.sum_eq_single a0, Finset.sum_eq_single b0]
        · by_cases hLU : evalBound M.loOffsets a0 z' ≤ evalBound M.hiOffsets b0 z'
          · have hact : IsActiveBranch M z' a0 b0 := ⟨hz'_mem, hLU, ha1, ha2, hb1, hb2⟩
            rw [if_pos hact]
            congr 1
            ext x
            rw [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Icc, DBM.mem_snoc_iff]
            constructor
            · intro ⟨hxL, hxU⟩
              have hLlast : M.lo (Fin.last k') ≤ x := by
                have h1 := le_trans (ha_all (Fin.last k')) hxL
                simpa [evalBound, DBM.loOffsets] using h1
              have hUlast : x ≤ M.hi (Fin.last k') := by
                have h1 := le_trans hxU (hb_all (Fin.last k'))
                simpa [evalBound, DBM.hiOffsets] using h1
              exact ⟨⟨hLlast, hUlast⟩, hz'_mem, hdiag,
                fun i => le_trans (ha_all i) hxL,
                fun j => le_trans hxU (hb_all j)⟩
            · intro ⟨_, _, _, hlo, hhi⟩
              exact ⟨hlo a0, hhi b0⟩
          · have hnot : ¬ IsActiveBranch M z' a0 b0 := fun h => hLU h.2.1
            rw [if_neg hnot]
            symm
            apply Finset.sum_eq_zero
            intro x hx
            rw [Finset.mem_filter, DBM.mem_snoc_iff] at hx
            have := hx.2.2.2.1 a0
            have := hx.2.2.2.2 b0
            omega
        · intro b _ hbne; rw [if_neg (fun h => hbne (honly a0 b h).2)]
        · intro h; exact absurd (Finset.mem_univ b0) h
        · intro a _ hane
          apply Finset.sum_eq_zero; intro b _
          rw [if_neg (fun h => hane (honly a b h).1)]
        · intro h; exact absurd (Finset.mem_univ a0) h
      rw [Finset.sum_congr rfl hinner]
      -- Finally, identify ∑_{z' ∈ M.restrict} ∑_{x : M.Mem (snoc z' x)} with ∑_{z ∈ M.toFinset}
      rw [← Finset.sum_sigma M.restrict.toFinset (fun z' => (Finset.Icc (M.lo (Fin.last k')) (M.hi (Fin.last k'))).filter (fun x => M.Mem (Fin.snoc z' x))) (fun p => Poly.eval P (Fin.snoc p.1 p.2))]
      apply Finset.sum_bij (fun p _ => Fin.snoc p.1 p.2)
      · intro p hp
        rw [Finset.mem_sigma, Finset.mem_filter] at hp
        exact (DBM.mem_toFinset M _).mpr hp.2.2
      · intro p1 _ p2 _ heq
        have h1 : p1.1 = p2.1 := by
          funext i
          have := congrFun heq i.castSucc
          simpa [Fin.snoc_castSucc] using this
        have h2 : p1.2 = p2.2 := by
          have := congrFun heq (Fin.last k')
          simpa [Fin.snoc_last] using this
        exact Sigma.ext h1 (heq_of_eq h2)
      · intro z hz
        have hzm : M.Mem z := (DBM.mem_toFinset M z).mp hz
        refine ⟨⟨fun i => z i.castSucc, z (Fin.last k')⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, DBM.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
          have hsnoc : Fin.snoc (fun i : Fin k' => z i.castSucc) (z (Fin.last k')) = z := by
            funext i; refine Fin.lastCases ?_ ?_ i <;> simp
          rw [hsnoc]
          exact ⟨⟨fun i => hzm.1 i.castSucc, fun i j => hzm.2 i.castSucc j.castSucc⟩,
            hzm.1 (Fin.last k'), hzm⟩
        · funext i; refine Fin.lastCases ?_ ?_ i <;> simp
      · intro _ _; rfl
    · have hnok : M.lastDiagOk = false := decide_eq_false hdiag
      simp only [hnok, Bool.false_eq_true, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro z hz
      have hzm := (DBM.mem_toFinset M z).mp hz
      have := hzm.2 (Fin.last k') (Fin.last k')
      simp only [sub_self] at this
      exact absurd this hdiag

end Fearnley
end EntropyGames
