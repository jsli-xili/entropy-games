import EntropyGames.TM2.BitPolyFearnleyDBM
import EntropyGames.Fearnley.DBMIntSum
import EntropyGames.Fearnley.ImplicitBettors
import EntropyGames.Fearnley.PolyCellPruning

/-!
# BitPoly Exact `60^k`-Scaled Integer `sumDBM` & DBM Branching (`BitPolyFearnleyCells`)

Eliminates rational denominators from `Fearnley.sumDBM` by scaling each elimination step
by `lcm(1, 2, 6, 4, 30, 12) = 60`:
- `faulhaber60 d n : ℤ` satisfies `(faulhaber60 d n : ℚ) = 60 * faulhaberPoly d n`.
- `ZPoly k` and `sumDBM60 k M P : ℤ` satisfy
  `(sumDBM60 k M P : ℚ) = (60 : ℚ) ^ k * sumDBM k M P.toRatPoly`.
- For `P = ZPoly.const 1` and `P = ZPoly.var i`, `sumDBM k M P.toRatPoly` is an exact integer,
  so `sumDBM60 k M P / 60 ^ k` equals the exact integer sum with zero GCDs.
- Also provides `BitPoly` compilers for `DBM.restrict`, `DBM.loOffsets`, `DBM.hiOffsets`,
  `DBM.lastDiagOk`, `DBM.addBoundLe`, and `DBM.branchDBM`.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyCells

open BitPolyAlgebra BitPolyArith BitPolyFearnleyPrim BitPolyFearnleyDBM
open EntropyGames.Fearnley
open scoped BigOperators

set_option autoImplicit false

/-! ## 1. Pure-`ℤ` `60`-Scaled Faulhaber Polynomials & `ZPoly` -/

/-- Exact `60`-scaled Faulhaber polynomial `60 * S_d(n)` over `ℤ`. -/
def faulhaber60 (d : ℕ) (n : ℤ) : ℤ :=
  match d with
  | 0 => 60 * n
  | 1 => 30 * n * (n - 1)
  | 2 => 10 * n * (n - 1) * (2 * n - 1)
  | 3 => 15 * n ^ 2 * (n - 1) ^ 2
  | 4 => 2 * n * (n - 1) * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1)
  | 5 => 5 * n ^ 2 * (n - 1) ^ 2 * (2 * n ^ 2 - 2 * n - 1)
  | _ => 0

theorem faulhaber60_cast (d : ℕ) (n : ℤ) :
    (faulhaber60 d n : ℚ) = 60 * faulhaberPoly d (n : ℚ) := by
  unfold faulhaber60 faulhaberPoly
  match d with
  | 0 => push_cast; ring
  | 1 => push_cast; ring
  | 2 => push_cast; ring
  | 3 => push_cast; ring
  | 4 => push_cast; ring
  | 5 => push_cast; ring
  | d + 6 => simp

/-- Integer multivariate polynomial in `k` variables. -/
abbrev ZPoly (k : ℕ) := List (ℤ × (Fin k → ℕ))

/-- Cast `ZPoly k` to `Fearnley.Poly k`. -/
def ZPoly.toRat {k : ℕ} (P : ZPoly k) : Poly k :=
  P.map fun m => ((m.1 : ℚ), m.2)

/-- Evaluate `ZPoly k` at `z : Fin k → ℤ` in `ℤ`. -/
def ZPoly.eval {k : ℕ} (P : ZPoly k) (z : Fin k → ℤ) : ℤ :=
  (P.map fun m => m.1 * ∏ i : Fin k, (z i) ^ (m.2 i)).sum

theorem ZPoly.eval_cast {k : ℕ} (P : ZPoly k) (z : Fin k → ℤ) :
    (ZPoly.eval P z : ℚ) = Poly.eval P.toRat z := by
  induction P with
  | nil => simp [ZPoly.eval, ZPoly.toRat, Poly.eval]
  | cons m P ih =>
    simp only [ZPoly.eval, ZPoly.toRat, Poly.eval, List.map_cons, List.sum_cons] at ih ⊢
    push_cast [ih]; rfl

def ZPoly.const {k : ℕ} (c : ℤ) : ZPoly k := [(c, fun _ => 0)]
def ZPoly.var {k : ℕ} (i : Fin k) : ZPoly k := [(1, fun j => if j = i then 1 else 0)]
def ZPoly.scale {k : ℕ} (c : ℤ) (P : ZPoly k) : ZPoly k := P.map fun m => (c * m.1, m.2)
def ZPoly.add {k : ℕ} (P Q : ZPoly k) : ZPoly k := P ++ Q

def ZPoly.mulMon {k : ℕ} (m : ℤ × (Fin k → ℕ)) (P : ZPoly k) : ZPoly k :=
  P.map fun m' => (m.1 * m'.1, fun i => m.2 i + m'.2 i)

def ZPoly.mul {k : ℕ} (P Q : ZPoly k) : ZPoly k :=
  P.foldl (fun acc m => ZPoly.add acc (ZPoly.mulMon m Q)) []

def ZPoly.pow {k : ℕ} (P : ZPoly k) : ℕ → ZPoly k
  | 0 => ZPoly.const 1
  | n + 1 => ZPoly.mul P (ZPoly.pow P n)

theorem ZPoly.eval_const {k : ℕ} (c : ℤ) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.const c) z = c := by simp [ZPoly.const, ZPoly.eval]

theorem ZPoly.eval_var {k : ℕ} (i : Fin k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.var i) z = z i := by
  have h := ZPoly.eval_cast (ZPoly.var i) z
  have hr : (ZPoly.var i).toRat = Poly.var i := by simp [ZPoly.var, ZPoly.toRat, Poly.var]
  rw [hr, Poly.eval_var] at h
  exact_mod_cast h

theorem ZPoly.eval_add {k : ℕ} (P Q : ZPoly k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.add P Q) z = ZPoly.eval P z + ZPoly.eval Q z := by
  simp [ZPoly.add, ZPoly.eval, List.map_append, List.sum_append]

theorem ZPoly.eval_scale {k : ℕ} (c : ℤ) (P : ZPoly k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.scale c P) z = c * ZPoly.eval P z := by
  induction P with
  | nil => simp [ZPoly.scale, ZPoly.eval]
  | cons m P ih =>
    simp only [ZPoly.scale, ZPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem ZPoly.eval_mulMon {k : ℕ} (m : ℤ × (Fin k → ℕ)) (P : ZPoly k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.mulMon m P) z =
      (m.1 * ∏ i : Fin k, (z i) ^ (m.2 i)) * ZPoly.eval P z := by
  induction P with
  | nil => simp [ZPoly.mulMon, ZPoly.eval]
  | cons m' P ih =>
    simp only [ZPoly.mulMon, ZPoly.eval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    have hpow : (∏ i : Fin k, (z i) ^ (m.2 i + m'.2 i)) =
        (∏ i : Fin k, (z i) ^ (m.2 i)) * (∏ i : Fin k, (z i) ^ (m'.2 i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro i _; rw [pow_add]
    rw [hpow]; ring

theorem ZPoly.eval_mul {k : ℕ} (P Q : ZPoly k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.mul P Q) z = ZPoly.eval P z * ZPoly.eval Q z := by
  have hfold : ∀ (l acc : ZPoly k),
      ZPoly.eval (l.foldl (fun a m => ZPoly.add a (ZPoly.mulMon m Q)) acc) z =
        ZPoly.eval acc z + ZPoly.eval l z * ZPoly.eval Q z := by
    intro l
    induction l with
    | nil => intro acc; simp [ZPoly.eval]
    | cons m l ih =>
      intro acc
      simp only [List.foldl_cons, ih, ZPoly.eval_add, ZPoly.eval_mulMon]
      simp only [ZPoly.eval, List.map_cons, List.sum_cons]; ring
  simpa [ZPoly.mul, ZPoly.eval] using hfold P []

theorem ZPoly.eval_pow {k : ℕ} (P : ZPoly k) (n : ℕ) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.pow P n) z = (ZPoly.eval P z) ^ n := by
  induction n with
  | zero => simp [ZPoly.pow, ZPoly.eval_const]
  | succ m ih => simp [ZPoly.pow, ZPoly.eval_mul, ih, pow_succ']

/-- `60`-scaled Faulhaber polynomial lifted to `ZPoly k`. -/
def ZPoly.faulhaber60 {k : ℕ} (d : ℕ) (n : ZPoly k) : ZPoly k :=
  let n1 := ZPoly.add n (ZPoly.const (-1))
  let n2 := ZPoly.add (ZPoly.scale 2 n) (ZPoly.const (-1))
  let nSq := ZPoly.pow n 2
  let n1Sq := ZPoly.pow n1 2
  match d with
  | 0 => ZPoly.scale 60 n
  | 1 => ZPoly.scale 30 (ZPoly.mul n n1)
  | 2 => ZPoly.scale 10 (ZPoly.mul (ZPoly.mul n n1) n2)
  | 3 => ZPoly.scale 15 (ZPoly.mul nSq n1Sq)
  | 4 =>
    let q := ZPoly.add (ZPoly.add (ZPoly.scale 3 nSq) (ZPoly.scale (-3) n)) (ZPoly.const (-1))
    ZPoly.scale 2 (ZPoly.mul (ZPoly.mul (ZPoly.mul n n1) n2) q)
  | 5 =>
    let q := ZPoly.add (ZPoly.add (ZPoly.scale 2 nSq) (ZPoly.scale (-2) n)) (ZPoly.const (-1))
    ZPoly.scale 5 (ZPoly.mul (ZPoly.mul nSq n1Sq) q)
  | _ => []

theorem ZPoly.eval_faulhaber60 {k : ℕ} (d : ℕ) (n : ZPoly k) (z : Fin k → ℤ) :
    ZPoly.eval (ZPoly.faulhaber60 d n) z = BitPolyFearnleyCells.faulhaber60 d (ZPoly.eval n z) := by
  unfold ZPoly.faulhaber60 BitPolyFearnleyCells.faulhaber60
  match d with
  | 0 => simp [ZPoly.eval_scale]
  | 1 => simp [ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_add, ZPoly.eval_const]; ring
  | 2 => simp [ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_add, ZPoly.eval_const]; ring
  | 3 => simp [ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_add, ZPoly.eval_const, ZPoly.eval_pow]; ring
  | 4 => simp [ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_add, ZPoly.eval_const, ZPoly.eval_pow]; ring
  | 5 => simp [ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_add, ZPoly.eval_const, ZPoly.eval_pow]; ring
  | d + 6 => rfl

/-- `60`-scaled `sumPowIcc` over `ZPoly k`. -/
def ZPoly.sumPowIcc60 {k : ℕ} (d : ℕ) (L U : ZPoly k) : ZPoly k :=
  let n := ZPoly.add (ZPoly.add U (ZPoly.scale (-1) L)) (ZPoly.const 1)
  (List.range (d + 1)).foldl (fun acc r =>
    ZPoly.add acc (ZPoly.scale (Nat.choose d r : ℤ)
      (ZPoly.mul (ZPoly.pow L (d - r)) (ZPoly.faulhaber60 r n)))) []

theorem ZPoly.eval_sumPowIcc60_cast {k : ℕ} (d : ℕ) (L U : ZPoly k) (z : Fin k → ℤ) :
    (ZPoly.eval (ZPoly.sumPowIcc60 d L U) z : ℚ) =
      60 * Fearnley.sumPowIcc d (ZPoly.eval L z : ℚ) (ZPoly.eval U z : ℚ) := by
  unfold ZPoly.sumPowIcc60 Fearnley.sumPowIcc
  dsimp only
  have hfold : ∀ (l : List ℕ) (acc : ZPoly k),
      (ZPoly.eval (l.foldl (fun a r =>
        ZPoly.add a (ZPoly.scale (Nat.choose d r : ℤ)
          (ZPoly.mul (ZPoly.pow L (d - r))
            (ZPoly.faulhaber60 r (ZPoly.add (ZPoly.add U (ZPoly.scale (-1) L)) (ZPoly.const 1)))))) acc) z : ℚ) =
      (ZPoly.eval acc z : ℚ) +
        60 * (l.map fun r => (Nat.choose d r : ℚ) * (ZPoly.eval L z : ℚ) ^ (d - r) *
          faulhaberPoly r ((ZPoly.eval U z : ℚ) - (ZPoly.eval L z : ℚ) + 1)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      simp only [ZPoly.eval_add, ZPoly.eval_scale, ZPoly.eval_mul, ZPoly.eval_pow,
        ZPoly.eval_faulhaber60, ZPoly.eval_const]
      push_cast
      rw [faulhaber60_cast]
      push_cast
      have harg : ((ZPoly.eval U z : ℚ) + -1 * (ZPoly.eval L z : ℚ) + 1) =
          (ZPoly.eval U z : ℚ) - (ZPoly.eval L z : ℚ) + 1 := by ring
      rw [harg]; ring
  rw [hfold (List.range (d + 1)) []]
  simp only [ZPoly.eval, List.map_nil, List.sum_nil, Int.cast_zero, zero_add]
  congr 1

/-- `ZPoly` affine bound matching `Fearnley.polyBound`. -/
def zPolyBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) : ZPoly k' :=
  Fin.lastCases (ZPoly.const (c (Fin.last k')))
    (fun r => ZPoly.add (ZPoly.var r) (ZPoly.const (c r.castSucc))) a

theorem eval_zPolyBound {k' : ℕ} (c : Fin (k' + 1) → ℤ) (a : Fin (k' + 1)) (z' : Fin k' → ℤ) :
    ZPoly.eval (zPolyBound c a) z' = evalBound c a z' := by
  refine Fin.lastCases ?_ ?_ a
  · simp [zPolyBound, evalBound, ZPoly.eval_const]
  · intro r; simp [zPolyBound, evalBound, ZPoly.eval_add, ZPoly.eval_var, ZPoly.eval_const]

/-- `60`-scaled elimination of `Fin.last k'` on `ZPoly (k' + 1)`. -/
def ZPoly.elimLast60 {k' : ℕ} (P : ZPoly (k' + 1)) (L U : ZPoly k') : ZPoly k' :=
  P.foldl (fun acc m =>
    let dLast := m.2 (Fin.last k')
    let mBase : ℤ × (Fin k' → ℕ) := (m.1, fun i => m.2 i.castSucc)
    ZPoly.add acc (ZPoly.mulMon mBase (ZPoly.sumPowIcc60 dLast L U))) []

theorem ZPoly.eval_elimLast60_cast {k' : ℕ} (P : ZPoly (k' + 1))
    (hdeg : ∀ m ∈ P, m.2 (Fin.last k') ≤ 5)
    (L U : ZPoly k') (z' : Fin k' → ℤ) (Li Ui : ℤ)
    (hL : ZPoly.eval L z' = Li) (hU : ZPoly.eval U z' = Ui) (hLU : Li ≤ Ui) :
    (ZPoly.eval (ZPoly.elimLast60 P L U) z' : ℚ) =
      60 * ∑ x ∈ Finset.Icc Li Ui, Poly.eval P.toRat (Fin.snoc z' x) := by
  have hfold : ∀ (Q : ZPoly (k' + 1)) (_ : ∀ m ∈ Q, m.2 (Fin.last k') ≤ 5) (acc : ZPoly k'),
      (ZPoly.eval (Q.foldl (fun a m =>
        let dLast := m.2 (Fin.last k')
        let mBase : ℤ × (Fin k' → ℕ) := (m.1, fun i => m.2 i.castSucc)
        ZPoly.add a (ZPoly.mulMon mBase (ZPoly.sumPowIcc60 dLast L U))) acc) z' : ℚ) =
      (ZPoly.eval acc z' : ℚ) + 60 * ∑ x ∈ Finset.Icc Li Ui, Poly.eval (ZPoly.toRat Q) (Fin.snoc z' x) := by
    intro Q
    induction Q with
    | nil => intro _ acc; simp [ZPoly.toRat, Poly.eval]
    | cons m Q ih =>
      intro hQ acc
      simp only [List.foldl_cons]
      rw [ih (fun m' hm' => hQ m' (List.mem_cons_of_mem m hm'))]
      simp only [ZPoly.eval_add, ZPoly.eval_mulMon, Int.cast_add, Int.cast_mul]
      rw [ZPoly.eval_sumPowIcc60_cast, hL, hU,
          sumPowIcc_eq_finset_sum (m.2 (Fin.last k')) (hQ m (List.mem_cons_self ..)) Li Ui hLU]
      have hterm : ∑ x ∈ Finset.Icc Li Ui, Poly.eval (ZPoly.toRat (m :: Q)) (Fin.snoc z' x) =
          ((m.1 : ℚ) * ∏ i : Fin k', (z' i : ℚ) ^ (m.2 i.castSucc)) *
            (∑ x ∈ Finset.Icc Li Ui, (x : ℚ) ^ (m.2 (Fin.last k'))) +
          ∑ x ∈ Finset.Icc Li Ui, Poly.eval (ZPoly.toRat Q) (Fin.snoc z' x) := by
        simp only [ZPoly.toRat, List.map_cons, Poly.eval_cons]
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro x _
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring
      rw [hterm]
      push_cast; ring
  have := hfold P hdeg []
  simpa [ZPoly.elimLast60, ZPoly.eval] using this

/-- **Pure-`ℤ` `60^k`-Scaled Exact Polynomial Summation Over `DBM k`**. -/
def sumDBM60 : (k : ℕ) → DBM k → ZPoly k → ℤ
  | 0, _, P => ZPoly.eval P Fin.elim0
  | k' + 1, M, P =>
    if M.lastDiagOk then
      ∑ a : Fin (k' + 1), ∑ b : Fin (k' + 1),
        match M.branchDBM a b with
        | none => 0
        | some M' =>
          sumDBM60 k' M' (ZPoly.elimLast60 P (zPolyBound M.loOffsets a) (zPolyBound M.hiOffsets b))
    else 0

/-- Helper: total degree bound on `ZPoly k`. -/
def ZPoly.DegLe {k : ℕ} (P : ZPoly k) (d : ℕ) : Prop :=
  ∀ m ∈ P, (∑ i : Fin k, m.2 i) ≤ d

theorem ZPoly.degLe_toRat {k : ℕ} {P : ZPoly k} {d : ℕ} (h : P.DegLe d) :
    P.toRat.DegLe d := by
  intro m hm
  rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
  exact h m' hm'

theorem ZPoly.degLe_elimLast60 {k' : ℕ} {P : ZPoly (k' + 1)} {d : ℕ} (hP : P.DegLe d)
    (cL cU : Fin (k' + 1) → ℤ) (a b : Fin (k' + 1)) :
    (ZPoly.elimLast60 P (zPolyBound cL a) (zPolyBound cU b)).DegLe (d + 1) := by
  have hadd : ∀ {A B : ZPoly k'} {deg : ℕ}, A.DegLe deg → B.DegLe deg → (ZPoly.add A B).DegLe deg := by
    intro A B deg hA hB m hm; rcases List.mem_append.mp hm with h | h; exact hA m h; exact hB m h
  have hsc : ∀ {A : ZPoly k'} {deg : ℕ} (c : ℤ), A.DegLe deg → (ZPoly.scale c A).DegLe deg := by
    intro A deg c hA m hm; rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩; exact hA m' hm'
  have hconst : ∀ (c : ℤ) (deg : ℕ), (ZPoly.const (k := k') c).DegLe deg := by
    intro c deg m hm; simp only [ZPoly.const, List.mem_singleton] at hm; subst hm; simp
  have hvar : ∀ (i : Fin k') {deg : ℕ}, 1 ≤ deg → (ZPoly.var i).DegLe deg := by
    intro i deg hd m hm; simp only [ZPoly.var, List.mem_singleton] at hm; subst hm
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; exact hd
  have hmono : ∀ {A : ZPoly k'} {d1 d2 : ℕ}, A.DegLe d1 → d1 ≤ d2 → A.DegLe d2 :=
    fun h hle m hm => le_trans (h m hm) hle
  have hmulMon : ∀ {m0 : ℤ × (Fin k' → ℕ)} {A : ZPoly k'} {d1 d2 : ℕ},
      (∑ i : Fin k', m0.2 i) ≤ d1 → A.DegLe d2 → (ZPoly.mulMon m0 A).DegLe (d1 + d2) := by
    intro m0 A d1 d2 hm0 hA m hm
    rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩
    dsimp only; rw [Finset.sum_add_distrib]; have := hA m' hm'; omega
  have hmul : ∀ {A B : ZPoly k'} {d1 d2 : ℕ}, A.DegLe d1 → B.DegLe d2 → (ZPoly.mul A B).DegLe (d1 + d2) := by
    intro A B d1 d2 hA hB
    have hf : ∀ (l acc : ZPoly k'), l.DegLe d1 → acc.DegLe (d1 + d2) →
        (l.foldl (fun a m => ZPoly.add a (ZPoly.mulMon m B)) acc).DegLe (d1 + d2) := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons m l ih =>
        intro acc hl hacc
        exact ih _ (fun m' hm' => hl m' (List.mem_cons_of_mem m hm'))
          (hadd hacc (hmulMon (hl m (List.mem_cons_self ..)) hB))
    exact hf A [] hA (fun _ h => by cases h)
  have hpow : ∀ {A : ZPoly k'} {deg n : ℕ}, A.DegLe deg → (ZPoly.pow A n).DegLe (n * deg) := by
    intro A deg n hA; induction n with
    | zero => simpa [ZPoly.pow] using hconst 1 0
    | succ m ih => rw [ZPoly.pow, Nat.succ_mul, add_comm]; exact hmul hA ih
  have hbound : ∀ (c : Fin (k' + 1) → ℤ) (idx : Fin (k' + 1)), (zPolyBound c idx).DegLe 1 := by
    intro c idx; refine Fin.lastCases ?_ ?_ idx
    · simp only [zPolyBound, Fin.lastCases_last]; exact hconst _ 1
    · intro r; simp only [zPolyBound, Fin.lastCases_castSucc]; exact hadd (hvar r (le_refl 1)) (hconst _ 1)
  have hL := hbound cL a
  have hU := hbound cU b
  have hn : (ZPoly.add (ZPoly.add (zPolyBound cU b) (ZPoly.scale (-1) (zPolyBound cL a))) (ZPoly.const 1)).DegLe 1 :=
    hadd (hadd hU (hsc _ hL)) (hconst _ 1)
  have hfaul : ∀ r : ℕ, (ZPoly.faulhaber60 r
      (ZPoly.add (ZPoly.add (zPolyBound cU b) (ZPoly.scale (-1) (zPolyBound cL a))) (ZPoly.const 1))).DegLe (r + 1) := by
    intro r; unfold ZPoly.faulhaber60
    have hn1 := hadd hn (hconst (-1) 1)
    have hn2 := hadd (hsc 2 hn) (hconst (-1) 1)
    have hnSq := hpow (n := 2) hn
    have hn1Sq := hpow (n := 2) hn1
    match r with
    | 0 => exact hsc 60 hn
    | 1 => exact hsc 30 (hmul hn hn1)
    | 2 => exact hsc 10 (hmul (hmul hn hn1) hn2)
    | 3 => exact hmono (hsc 15 (hmul hnSq hn1Sq)) (by omega)
    | 4 =>
      have hq := hadd (hadd (hsc 3 hnSq) (hmono (hsc (-3) hn) (by omega))) (hconst (-1) 2)
      exact hmono (hsc 2 (hmul (hmul (hmul hn hn1) hn2) hq)) (by omega)
    | 5 =>
      have hq := hadd (hadd (hsc 2 hnSq) (hmono (hsc (-2) hn) (by omega))) (hconst (-1) 2)
      exact hmono (hsc 5 (hmul (hmul hnSq hn1Sq) hq)) (by omega)
    | r + 6 => intro _ h; cases h
  have hsumPow : ∀ dLast : ℕ, (ZPoly.sumPowIcc60 dLast (zPolyBound cL a) (zPolyBound cU b)).DegLe (dLast + 1) := by
    intro dLast; unfold ZPoly.sumPowIcc60; dsimp only
    have hf : ∀ (l : List ℕ) (acc : ZPoly k'), (∀ r ∈ l, r ≤ dLast) → acc.DegLe (dLast + 1) →
        (l.foldl (fun acc r => ZPoly.add acc (ZPoly.scale (Nat.choose dLast r : ℤ)
          (ZPoly.mul (ZPoly.pow (zPolyBound cL a) (dLast - r))
            (ZPoly.faulhaber60 r (ZPoly.add (ZPoly.add (zPolyBound cU b) (ZPoly.scale (-1) (zPolyBound cL a))) (ZPoly.const 1)))))) acc).DegLe (dLast + 1) := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons r rs ih =>
        intro acc hl hacc
        apply ih _ (fun r' hr' => hl r' (List.mem_cons_of_mem r hr'))
        apply hadd hacc; apply hsc
        have hr : r ≤ dLast := hl r (List.mem_cons_self ..)
        have h1 : (ZPoly.pow (zPolyBound cL a) (dLast - r)).DegLe (dLast - r) := by simpa using hpow (n := dLast - r) hL
        exact hmono (hmul h1 (hfaul r)) (by omega)
    exact hf (List.range (dLast + 1)) [] (fun r hr => by rw [List.mem_range] at hr; omega) (fun _ h => by cases h)
  unfold ZPoly.elimLast60
  have hf : ∀ (Q : ZPoly (k' + 1)) (acc : ZPoly k'), Q.DegLe d → acc.DegLe (d + 1) →
      (Q.foldl (fun acc m => ZPoly.add acc (ZPoly.mulMon (m.1, fun i => m.2 i.castSucc)
        (ZPoly.sumPowIcc60 (m.2 (Fin.last k')) (zPolyBound cL a) (zPolyBound cU b)))) acc).DegLe (d + 1) := by
    intro Q; induction Q with
    | nil => intro acc _ hacc; exact hacc
    | cons m Q ih =>
      intro acc hQ hacc
      apply ih _ (fun m' hm' => hQ m' (List.mem_cons_of_mem m hm'))
      apply hadd hacc
      have hm := hQ m (List.mem_cons_self ..)
      rw [Fin.sum_univ_castSucc] at hm
      have h1 := hmulMon (m0 := (m.1, fun i : Fin k' => m.2 i.castSucc))
        (le_refl (∑ i : Fin k', m.2 i.castSucc)) (hsumPow (m.2 (Fin.last k')))
      exact hmono h1 (by omega)
  exact hf P [] hP (fun _ h => by cases h)

/-- **Exact `60^k`-Scaled Summation Theorem**:
Whenever `P.DegLe d` and `k + d ≤ 6`, `(sumDBM60 k M P : ℚ) = 60^k * ∑ z ∈ M.toFinset, P.eval z`! -/
theorem sumDBM60_eq_finset_sum :
    ∀ (k : ℕ) (M : DBM k) (P : ZPoly k) (d : ℕ),
      P.DegLe d → k + d ≤ 6 →
      (sumDBM60 k M P : ℚ) = (60 : ℚ) ^ k * ∑ z ∈ M.toFinset, Poly.eval P.toRat z
  | 0, M, P, _, _, _ => by
    unfold sumDBM60
    rw [pow_zero, one_mul, ZPoly.eval_cast]
    have hfin : M.toFinset = {Fin.elim0} := by
      ext z; simp only [DBM.mem_toFinset, Finset.mem_singleton, DBM.Mem]
      constructor
      · intro _; exact Subsingleton.elim z Fin.elim0
      · intro _; exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [hfin, Finset.sum_singleton]
  | k' + 1, M, P, d, hP, hkd => by
    have hmain := sumDBM_eq_finset_sum (k' + 1) M P.toRat d (ZPoly.degLe_toRat hP) hkd
    rw [← hmain]
    unfold sumDBM60 sumDBM
    by_cases hdiag : M.lastDiagOk = true
    · simp only [hdiag, ↓reduceIte]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      cases hbr : M.branchDBM a b with
      | none => simp
      | some M' =>
        dsimp only
        rw [sumDBM60_eq_finset_sum k' M' _ (d + 1)
              (ZPoly.degLe_elimLast60 hP M.loOffsets M.hiOffsets a b) (by omega)]
        rw [sumDBM_eq_finset_sum k' M' _ (d + 1)
              (Poly.degLe_elimLast (ZPoly.degLe_toRat hP)
                (Poly.degLe_polyBound M.loOffsets a) (Poly.degLe_polyBound M.hiOffsets b))
              (by omega)]
        rw [pow_succ', mul_comm (60 : ℚ) ((60 : ℚ) ^ k'), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z' hz'
        have hmem := (DBM.mem_toFinset M' z').mp hz'
        have hact : IsActiveBranch M z' a b := by
          have := (DBM.mem_branchDBM M a b z').mp
          rw [hbr] at this; exact this hmem
        have hdegLast : ∀ m ∈ P, m.2 (Fin.last k') ≤ 5 := fun m hm => by
          have h1 := hP m hm
          have h2 : m.2 (Fin.last k') ≤ ∑ i : Fin (k' + 1), m.2 i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          omega
        have hdegLastR : ∀ m ∈ P.toRat, m.2 (Fin.last k') ≤ 5 := fun m hm => by
          rcases List.mem_map.mp hm with ⟨m', hm', rfl⟩; exact hdegLast m' hm'
        rw [← ZPoly.eval_cast,
            ZPoly.eval_elimLast60_cast P hdegLast _ _ z'
              (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z')
              (eval_zPolyBound M.loOffsets a z') (eval_zPolyBound M.hiOffsets b z') hact.2.1,
            Poly.eval_elimLast P.toRat hdegLastR _ _ z'
              (evalBound M.loOffsets a z') (evalBound M.hiOffsets b z')
              (eval_polyBound M.loOffsets a z') (eval_polyBound M.hiOffsets b z') hact.2.1]
    · simp [hdiag]

/-- Exact integer identity: `sumDBM60 k M P = 60^k * ∑ z ∈ M.toFinset, ZPoly.eval P z`. -/
theorem sumDBM60_eq_int_sum (k : ℕ) (M : DBM k) (P : ZPoly k) (d : ℕ)
    (hP : P.DegLe d) (hkd : k + d ≤ 6) :
    sumDBM60 k M P = (60 : ℤ) ^ k * ∑ z ∈ M.toFinset, ZPoly.eval P z := by
  have hq := sumDBM60_eq_finset_sum k M P d hP hkd
  have hrhs : (∑ z ∈ M.toFinset, Poly.eval P.toRat z) = ((∑ z ∈ M.toFinset, ZPoly.eval P z : ℤ) : ℚ) := by
    push_cast; apply Finset.sum_congr rfl; intro z _; exact (ZPoly.eval_cast P z).symm
  rw [hrhs] at hq
  exact_mod_cast hq

/-! ## 2. `BitPoly` Compilation of DBM Elimination Helpers (`branchDBM`) -/

/-- Canonical encoding of `Option (DBM k)`: `none ↦ []`, `some M ↦ true :: encodeDBM M`. -/
def encodeOptDBM {k : ℕ} : Option (DBM k) → List Bool
  | none => []
  | some M => true :: encodeDBM M

/-- `BitPoly` `DBM.restrict` on `encodeDBM M` (`k' + 1 → k'`). -/
def dbmRestrictBits (k' : ℕ) (encM : List Bool) : List Bool :=
  let lo' := encodeFramedList ((List.finRange k').map fun i => dbmLoBits encM i.val)
  let hi' := encodeFramedList ((List.finRange k').map fun i => dbmHiBits encM i.val)
  let diff' := encodeFramedList ((List.finRange k').map fun i =>
    encodeFramedList ((List.finRange k').map fun j => dbmDiffBits encM i.val j.val))
  pack3 lo' hi' diff'

theorem BitPoly.dbmRestrictBits {m : ℕ} (k' : ℕ) {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmRestrictBits k' (encM x)) := by
  unfold BitPolyFearnleyCells.dbmRestrictBits
  refine BitPoly.pack3 ?_ ?_ ?_
  · exact BitPoly.encodeFramedList_fin (fun _ _ => _) fun i => BitPoly.dbmLoBits hM i.val
  · exact BitPoly.encodeFramedList_fin (fun _ _ => _) fun i => BitPoly.dbmHiBits hM i.val
  · exact BitPoly.encodeFramedList_fin (fun _ _ => _) fun i =>
      BitPoly.encodeFramedList_fin (fun _ _ => _) fun j => BitPoly.dbmDiffBits hM i.val j.val

theorem dbmRestrictBits_eq {k' : ℕ} (M : DBM (k' + 1)) :
    dbmRestrictBits k' (encodeDBM M) = encodeDBM M.restrict := by
  unfold dbmRestrictBits
  dsimp only
  change pack3 _ _ _ = pack3 _ _ _
  congr 1
  · apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    exact dbmLoBits_eq M i.castSucc
  · apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    exact dbmHiBits_eq M i.castSucc
  · apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    apply congrArg encodeFramedList; apply List.map_congr_left; intro j _
    exact dbmDiffBits_eq M i.castSucc j.castSucc

/-- `BitPoly` `M.loOffsets a` for fixed `a : Fin (k' + 1)`. -/
def dbmLoOffsetBits (k' : ℕ) (encM : List Bool) (a : Fin (k' + 1)) : List Bool :=
  Fin.lastCases (dbmLoBits encM k')
    (fun r => intNegBits (dbmDiffBits encM r.val k')) a

theorem BitPoly.dbmLoOffsetBits {m : ℕ} (k' : ℕ) (a : Fin (k' + 1))
    {encM : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) a) := by
  refine Fin.lastCases ?_ ?_ a
  · simpa [BitPolyFearnleyCells.dbmLoOffsetBits] using BitPoly.dbmLoBits hM k'
  · intro r
    simpa [BitPolyFearnleyCells.dbmLoOffsetBits] using
      BitPoly.intNegBits (BitPoly.dbmDiffBits hM r.val k')

theorem dbmLoOffsetBits_eq {k' : ℕ} (M : DBM (k' + 1)) (a : Fin (k' + 1)) :
    dbmLoOffsetBits k' (encodeDBM M) a = encZ (M.loOffsets a) := by
  refine Fin.lastCases ?_ ?_ a
  · simp only [dbmLoOffsetBits, DBM.loOffsets, Fin.lastCases_last]
    simpa [Fin.val_last] using dbmLoBits_eq M (Fin.last k')
  · intro r
    simp only [dbmLoOffsetBits, DBM.loOffsets, Fin.lastCases_castSucc]
    have h := dbmDiffBits_eq M r.castSucc (Fin.last k')
    simp only [Fin.val_castSucc, Fin.val_last] at h
    rw [h, intNegBits_eq]

/-- `BitPoly` `M.hiOffsets b` for fixed `b : Fin (k' + 1)`. -/
def dbmHiOffsetBits (k' : ℕ) (encM : List Bool) (b : Fin (k' + 1)) : List Bool :=
  Fin.lastCases (dbmHiBits encM k')
    (fun r => dbmDiffBits encM k' r.val) b

theorem BitPoly.dbmHiOffsetBits {m : ℕ} (k' : ℕ) (b : Fin (k' + 1))
    {encM : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) b) := by
  refine Fin.lastCases ?_ ?_ b
  · simpa [BitPolyFearnleyCells.dbmHiOffsetBits] using BitPoly.dbmHiBits hM k'
  · intro r
    simpa [BitPolyFearnleyCells.dbmHiOffsetBits] using BitPoly.dbmDiffBits hM k' r.val

theorem dbmHiOffsetBits_eq {k' : ℕ} (M : DBM (k' + 1)) (b : Fin (k' + 1)) :
    dbmHiOffsetBits k' (encodeDBM M) b = encZ (M.hiOffsets b) := by
  refine Fin.lastCases ?_ ?_ b
  · simp only [dbmHiOffsetBits, DBM.hiOffsets, Fin.lastCases_last]
    simpa [Fin.val_last] using dbmHiBits_eq M (Fin.last k')
  · intro r
    simp only [dbmHiOffsetBits, DBM.hiOffsets, Fin.lastCases_castSucc]
    simpa [Fin.val_last, Fin.val_castSucc] using dbmDiffBits_eq M (Fin.last k') r.castSucc

/-- `BitPoly` `M.lastDiagOk`: `[true]` iff `0 ≤ M.diffHi (Fin.last k') (Fin.last k')`. -/
def dbmLastDiagOkBits (k' : ℕ) (encM : List Bool) : List Bool :=
  intLeBits (encZ 0) (dbmDiffBits encM k' k')

theorem BitPoly.dbmLastDiagOkBits {m : ℕ} (k' : ℕ) {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmLastDiagOkBits k' (encM x)) :=
  BitPoly.intLeBits (BitPoly.const (encZ 0)) (BitPoly.dbmDiffBits hM k' k')

theorem dbmLastDiagOkBits_eq {k' : ℕ} (M : DBM (k' + 1)) :
    dbmLastDiagOkBits k' (encodeDBM M) = if M.lastDiagOk then [true] else [] := by
  unfold dbmLastDiagOkBits DBM.lastDiagOk
  have h := dbmDiffBits_eq M (Fin.last k') (Fin.last k')
  simp only [Fin.val_last] at h
  rw [h, intLeBits_eq]
  by_cases h0 : (0 : ℤ) ≤ M.diffHi (Fin.last k') (Fin.last k') <;> simp [h0]

/-- `BitPoly` `DBM.addBoundLe` returning `encodeOptDBM`. -/
def dbmAddBoundLeBits (k' : ℕ) (encM : List Bool)
    (c1a : List Bool) (a : Fin (k' + 1))
    (c2b : List Bool) (b : Fin (k' + 1)) (offset : ℤ) : List Bool :=
  Fin.lastCases
    (Fin.lastCases
      (bitIf (intLeBits c1a (intAddBits c2b (encZ offset))) (true :: encM) [])
      (fun s => true :: dbmAddLoBits k' s encM (intSubBits (intSubBits c1a c2b) (encZ offset)))
      b)
    (fun r =>
      Fin.lastCases
        (true :: dbmAddHiBits k' r encM (intSubBits (intAddBits c2b (encZ offset)) c1a))
        (fun s => true :: dbmAddDiffBits k' r s encM (intSubBits (intAddBits c2b (encZ offset)) c1a))
        b)
    a

theorem BitPoly.dbmAddBoundLeBits {m : ℕ} (k' : ℕ) (a b : Fin (k' + 1)) (offset : ℤ)
    {encM c1a c2b : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) (h1 : BitPoly c1a) (h2 : BitPoly c2b) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmAddBoundLeBits k' (encM x) (c1a x) a (c2b x) b offset) := by
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · simpa [BitPolyFearnleyCells.dbmAddBoundLeBits] using
      BitPoly.bitIf (BitPoly.intLeBits h1 (BitPoly.intAddBits h2 (BitPoly.const (encZ offset))))
        (BitPoly.cons true hM) (BitPoly.nil (m := m))
  · intro s
    simpa [BitPolyFearnleyCells.dbmAddBoundLeBits] using
      BitPoly.cons true (BitPoly.dbmAddLoBits k' s hM
        (BitPoly.intSubBits (BitPoly.intSubBits h1 h2) (BitPoly.const (encZ offset))))
  · intro r
    simpa [BitPolyFearnleyCells.dbmAddBoundLeBits] using
      BitPoly.cons true (BitPoly.dbmAddHiBits k' r hM
        (BitPoly.intSubBits (BitPoly.intAddBits h2 (BitPoly.const (encZ offset))) h1))
  · intro s r
    simpa [BitPolyFearnleyCells.dbmAddBoundLeBits] using
      BitPoly.cons true (BitPoly.dbmAddDiffBits k' r s hM
        (BitPoly.intSubBits (BitPoly.intAddBits h2 (BitPoly.const (encZ offset))) h1))

theorem dbmAddBoundLeBits_eq {k' : ℕ} (M : DBM k')
    (c1 : Fin (k' + 1) → ℤ) (a : Fin (k' + 1))
    (c2 : Fin (k' + 1) → ℤ) (b : Fin (k' + 1)) (offset : ℤ) :
    dbmAddBoundLeBits k' (encodeDBM M) (encZ (c1 a)) a (encZ (c2 b)) b offset =
      encodeOptDBM (M.addBoundLe c1 a c2 b offset) := by
  refine Fin.lastCases ?_ ?_ a <;> refine Fin.lastCases ?_ ?_ b
  · simp only [dbmAddBoundLeBits, DBM.addBoundLe, Fin.lastCases_last]
    rw [intAddBits_eq, intLeBits_eq]
    split_ifs <;> simp [bitIf, encodeOptDBM]
  · intro s
    simp only [dbmAddBoundLeBits, DBM.addBoundLe, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [intSubBits_eq, intSubBits_eq, dbmAddLoBits_eq]; rfl
  · intro r
    simp only [dbmAddBoundLeBits, DBM.addBoundLe, Fin.lastCases_last, Fin.lastCases_castSucc]
    rw [intAddBits_eq, intSubBits_eq, dbmAddHiBits_eq]; rfl
  · intro s r
    simp only [dbmAddBoundLeBits, DBM.addBoundLe, Fin.lastCases_castSucc]
    rw [intAddBits_eq, intSubBits_eq, dbmAddDiffBits_eq]; rfl

/-- Option bind helper on `encodeOptDBM`: if `opt = []` returns `[]`, else applies `f opt.tail`. -/
def optDBMBindBits (opt : List Bool) (f : List Bool → List Bool) : List Bool :=
  match opt with
  | [] => []
  | _ :: rest => f rest

theorem BitPoly.optDBMBindBits {m : ℕ} {opt : (Fin m → List Bool) → List Bool}
    {f : (Fin m → List Bool) → List Bool → List Bool}
    (hopt : BitPoly opt)
    (hf : BitPoly (fun x => f x (opt x).tail)) :
    BitPoly (fun x => BitPolyFearnleyCells.optDBMBindBits (opt x) (f x)) :=
  (BitPoly.cond hopt (BitPoly.nil (m := m)) hf hf).of_eq fun x => by
    unfold BitPolyFearnleyCells.optDBMBindBits
    cases opt x with
    | nil => rfl
    | cons b rest => cases b <;> rfl

/-- `BitPoly` `DBM.branchDBM M a b` returning `encodeOptDBM (M.branchDBM a b)`. -/
def dbmBranchBits (k' : ℕ) (encM : List Bool) (a b : Fin (k' + 1)) : List Bool :=
  let init := dbmAddBoundLeBits k' (dbmRestrictBits k' encM)
    (dbmLoOffsetBits k' encM a) a (dbmHiOffsetBits k' encM b) b 0
  let step1 := (List.finRange (k' + 1)).foldl (fun acc i =>
    optDBMBindBits acc fun cur =>
      if i.val < a.val then
        dbmAddBoundLeBits k' cur (dbmLoOffsetBits k' encM i) i (dbmLoOffsetBits k' encM a) a (-1)
      else if a.val < i.val then
        dbmAddBoundLeBits k' cur (dbmLoOffsetBits k' encM i) i (dbmLoOffsetBits k' encM a) a 0
      else true :: cur) init
  (List.finRange (k' + 1)).foldl (fun acc j =>
    optDBMBindBits acc fun cur =>
      if j.val < b.val then
        dbmAddBoundLeBits k' cur (dbmHiOffsetBits k' encM b) b (dbmHiOffsetBits k' encM j) j (-1)
      else if b.val < j.val then
        dbmAddBoundLeBits k' cur (dbmHiOffsetBits k' encM b) b (dbmHiOffsetBits k' encM j) j 0
      else true :: cur) step1

theorem BitPoly.dbmBranchBits {m : ℕ} (k' : ℕ) (a b : Fin (k' + 1))
    {encM : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyCells.dbmBranchBits k' (encM x) a b) := by
  unfold BitPolyFearnleyCells.dbmBranchBits
  have hinit : BitPoly (fun x => BitPolyFearnleyCells.dbmAddBoundLeBits k'
      (BitPolyFearnleyCells.dbmRestrictBits k' (encM x))
      (BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) a) a
      (BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) b) b 0) :=
    BitPoly.dbmAddBoundLeBits k' a b 0 (BitPoly.dbmRestrictBits k' hM)
      (BitPoly.dbmLoOffsetBits k' a hM) (BitPoly.dbmHiOffsetBits k' b hM)
  have hf1 : ∀ (l : List (Fin (k' + 1))) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun x => l.foldl (fun acc i =>
        BitPolyFearnleyCells.optDBMBindBits acc fun cur =>
          if i.val < a.val then
            BitPolyFearnleyCells.dbmAddBoundLeBits k' cur
              (BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) i) i
              (BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) a) a (-1)
          else if a.val < i.val then
            BitPolyFearnleyCells.dbmAddBoundLeBits k' cur
              (BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) i) i
              (BitPolyFearnleyCells.dbmLoOffsetBits k' (encM x) a) a 0
          else true :: cur) (init x)) := by
    intro l; induction l with
    | nil => intro init h; exact h
    | cons i is ih =>
      intro init h
      apply ih
      apply BitPoly.optDBMBindBits h
      split_ifs
      · exact BitPoly.dbmAddBoundLeBits k' i a (-1) (BitPoly.tail h)
          (BitPoly.dbmLoOffsetBits k' i hM) (BitPoly.dbmLoOffsetBits k' a hM)
      · exact BitPoly.dbmAddBoundLeBits k' i a 0 (BitPoly.tail h)
          (BitPoly.dbmLoOffsetBits k' i hM) (BitPoly.dbmLoOffsetBits k' a hM)
      · exact BitPoly.cons true (BitPoly.tail h)
  have hf2 : ∀ (l : List (Fin (k' + 1))) (init : (Fin m → List Bool) → List Bool), BitPoly init →
      BitPoly (fun x => l.foldl (fun acc j =>
        BitPolyFearnleyCells.optDBMBindBits acc fun cur =>
          if j.val < b.val then
            BitPolyFearnleyCells.dbmAddBoundLeBits k' cur
              (BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) b) b
              (BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) j) j (-1)
          else if b.val < j.val then
            BitPolyFearnleyCells.dbmAddBoundLeBits k' cur
              (BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) b) b
              (BitPolyFearnleyCells.dbmHiOffsetBits k' (encM x) j) j 0
          else true :: cur) (init x)) := by
    intro l; induction l with
    | nil => intro init h; exact h
    | cons j js ih =>
      intro init h
      apply ih
      apply BitPoly.optDBMBindBits h
      split_ifs
      · exact BitPoly.dbmAddBoundLeBits k' b j (-1) (BitPoly.tail h)
          (BitPoly.dbmHiOffsetBits k' b hM) (BitPoly.dbmHiOffsetBits k' j hM)
      · exact BitPoly.dbmAddBoundLeBits k' b j 0 (BitPoly.tail h)
          (BitPolyFearnleyCells.BitPoly.dbmHiOffsetBits k' b hM) (BitPoly.dbmHiOffsetBits k' j hM)
      · exact BitPoly.cons true (BitPoly.tail h)
  exact hf2 (List.finRange (k' + 1)) _ (hf1 (List.finRange (k' + 1)) _ hinit)

theorem dbmBranchBits_eq {k' : ℕ} (M : DBM (k' + 1)) (a b : Fin (k' + 1)) :
    dbmBranchBits k' (encodeDBM M) a b = encodeOptDBM (M.branchDBM a b) := by
  unfold dbmBranchBits DBM.branchDBM
  dsimp only
  have hinit : dbmAddBoundLeBits k' (dbmRestrictBits k' (encodeDBM M))
      (dbmLoOffsetBits k' (encodeDBM M) a) a (dbmHiOffsetBits k' (encodeDBM M) b) b 0 =
      encodeOptDBM (M.restrict.addBoundLe M.loOffsets a M.hiOffsets b 0) := by
    rw [dbmRestrictBits_eq, dbmLoOffsetBits_eq, dbmHiOffsetBits_eq, dbmAddBoundLeBits_eq]
  rw [hinit]
  have hf1 : ∀ (l : List (Fin (k' + 1))) (acc : Option (DBM k')),
      l.foldl (fun cur i =>
        optDBMBindBits cur fun m =>
          if i.val < a.val then
            dbmAddBoundLeBits k' m (dbmLoOffsetBits k' (encodeDBM M) i) i
              (dbmLoOffsetBits k' (encodeDBM M) a) a (-1)
          else if a.val < i.val then
            dbmAddBoundLeBits k' m (dbmLoOffsetBits k' (encodeDBM M) i) i
              (dbmLoOffsetBits k' (encodeDBM M) a) a 0
          else true :: m) (encodeOptDBM acc) =
      encodeOptDBM (l.foldl (fun cur i =>
        cur.bind fun m =>
          if i.val < a.val then m.addBoundLe M.loOffsets i M.loOffsets a (-1)
          else if a.val < i.val then m.addBoundLe M.loOffsets i M.loOffsets a 0
          else some m) acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons i is ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep : optDBMBindBits (encodeOptDBM acc) (fun m =>
          if i.val < a.val then
            dbmAddBoundLeBits k' m (dbmLoOffsetBits k' (encodeDBM M) i) i
              (dbmLoOffsetBits k' (encodeDBM M) a) a (-1)
          else if a.val < i.val then
            dbmAddBoundLeBits k' m (dbmLoOffsetBits k' (encodeDBM M) i) i
              (dbmLoOffsetBits k' (encodeDBM M) a) a 0
          else true :: m) =
          encodeOptDBM (acc.bind fun m =>
            if i.val < a.val then m.addBoundLe M.loOffsets i M.loOffsets a (-1)
            else if a.val < i.val then m.addBoundLe M.loOffsets i M.loOffsets a 0
            else some m) := by
        cases acc with
        | none => rfl
        | some m =>
          simp only [encodeOptDBM, optDBMBindBits, Option.bind_some]
          rw [dbmLoOffsetBits_eq, dbmLoOffsetBits_eq]
          split_ifs
          · exact dbmAddBoundLeBits_eq m M.loOffsets i M.loOffsets a (-1)
          · exact dbmAddBoundLeBits_eq m M.loOffsets i M.loOffsets a 0
          · rfl
      rw [hstep, ih]
  have hf2 : ∀ (l : List (Fin (k' + 1))) (acc : Option (DBM k')),
      l.foldl (fun cur j =>
        optDBMBindBits cur fun m =>
          if j.val < b.val then
            dbmAddBoundLeBits k' m (dbmHiOffsetBits k' (encodeDBM M) b) b
              (dbmHiOffsetBits k' (encodeDBM M) j) j (-1)
          else if b.val < j.val then
            dbmAddBoundLeBits k' m (dbmHiOffsetBits k' (encodeDBM M) b) b
              (dbmHiOffsetBits k' (encodeDBM M) j) j 0
          else true :: m) (encodeOptDBM acc) =
      encodeOptDBM (l.foldl (fun cur j =>
        cur.bind fun m =>
          if j.val < b.val then m.addBoundLe M.hiOffsets b M.hiOffsets j (-1)
          else if b.val < j.val then m.addBoundLe M.hiOffsets b M.hiOffsets j 0
          else some m) acc) := by
    intro l; induction l with
    | nil => intro acc; rfl
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep : optDBMBindBits (encodeOptDBM acc) (fun m =>
          if j.val < b.val then
            dbmAddBoundLeBits k' m (dbmHiOffsetBits k' (encodeDBM M) b) b
              (dbmHiOffsetBits k' (encodeDBM M) j) j (-1)
          else if b.val < j.val then
            dbmAddBoundLeBits k' m (dbmHiOffsetBits k' (encodeDBM M) b) b
              (dbmHiOffsetBits k' (encodeDBM M) j) j 0
          else true :: m) =
          encodeOptDBM (acc.bind fun m =>
            if j.val < b.val then m.addBoundLe M.hiOffsets b M.hiOffsets j (-1)
            else if b.val < j.val then m.addBoundLe M.hiOffsets b M.hiOffsets j 0
            else some m) := by
        cases acc with
        | none => rfl
        | some m =>
          simp only [encodeOptDBM, optDBMBindBits, Option.bind_some]
          rw [dbmHiOffsetBits_eq, dbmHiOffsetBits_eq]
          split_ifs
          · exact dbmAddBoundLeBits_eq m M.hiOffsets b M.hiOffsets j (-1)
          · exact dbmAddBoundLeBits_eq m M.hiOffsets b M.hiOffsets j 0
          · rfl
      rw [hstep, ih]
  rw [hf1, hf2]

end BitPolyFearnleyCells
end EntropyGames.TM2
