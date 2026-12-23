import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Primitive recursion on dense, common-denominator input tables. Numbers
    indexing actions are taken modulo the actual alphabet size. -/
namespace EntropyGames.Blind
set_option autoImplicit false

abbrev Tables := List (List (List ℕ))
/-- State count, action count, common denominator, start state, numerator tables. -/
abbrev Code := ℕ × ℕ × ℕ × ℕ × Tables
abbrev Test := ℕ × List ℕ × List ℕ

def dot (n : ℕ) (r v : List ℕ) :=
  ((List.range n).map fun k => r.getD k 0 * v.getD k 0).sum

def update (g : Code) (a : ℕ) (v : List ℕ) : List ℕ :=
  let rows := g.2.2.2.2.getD (a % g.2.1) []
  (List.range g.1).map fun i => dot g.1 (rows.getD i []) v

def basis (g : Code) (j : ℕ) : List ℕ :=
  (List.range g.1).map fun k => if j = g.1 ∨ k = j then 1 else 0

def columnAt (g : Code) (w : List ℕ) (j : ℕ) := w.foldr (update g) (basis g j)

def countAt (g : Code) (w : List ℕ) (i j : ℕ) := (columnAt g w j).getD i 0

def diagonalTest (g : Code) (t : Test) :=
  let j := t.1 % g.1
  0 < countAt g t.2.1 g.2.2.2.1 j ∧ 0 < t.2.2.length ∧
    (2*g.2.2.1)^t.2.2.length < countAt g t.2.2 j j

def growthTest (g : Code) (c : ℕ) (w : List ℕ) :=
  countAt g w g.2.2.2.1 g.1 ≤ c*(2*g.2.2.1)^w.length

open Primrec

theorem sum_pr : Primrec (fun l : List ℕ => l.sum) := by
  have h := list_foldr (h := fun (_ : List ℕ) (v : ℕ × ℕ) => v.1+v.2)
    .id (const 0) (to₂ (nat_add.comp (fst.comp snd) (snd.comp snd)))
  refine h.of_eq ?_
  intro a
  dsimp
  induction a <;> simp [*]

theorem pow_pr : Primrec₂ (fun x y : ℕ => x^y) := by
  change Primrec (fun a : ℕ × ℕ => a.1^a.2)
  have h := nat_rec' (h := fun p : ℕ × ℕ => fun q : ℕ × ℕ => q.2 * p.1)
    snd (const 1) (to₂ (nat_mul.comp (snd.comp snd) (fst.comp fst)))
  refine h.of_eq ?_
  rintro ⟨x,y⟩
  dsimp
  induction y <;> simp [pow_succ, *]

variable {X : Type} [Primcodable X]
theorem dot_pr {n : X → ℕ} {r v : X → List ℕ} (hn : Primrec n) (hr : Primrec r)
    (hv : Primrec v) : Primrec fun x => dot (n x) (r x) (v x) := by
  exact sum_pr.comp (list_map (list_range.comp hn)
    (g := fun x i => (r x).getD i 0 * (v x).getD i 0)
    (to₂ (nat_mul.comp ((list_getD 0).comp (hr.comp fst) snd)
      ((list_getD 0).comp (hv.comp fst) snd))))

theorem update_pr {g : X → Code} {a : X → ℕ} {v : X → List ℕ}
    (hg : Primrec g) (ha : Primrec a) (hv : Primrec v) :
    Primrec fun x => update (g x) (a x) (v x) := by
  have ht := snd.comp (snd.comp (snd.comp (snd.comp hg)))
  have hw := (list_getD []).comp ht (nat_mod.comp ha (fst.comp (snd.comp hg)))
  exact list_map (list_range.comp (fst.comp hg))
    (g := fun x i => dot (g x).1 (((g x).2.2.2.2.getD (a x % (g x).2.1) []).getD i []) (v x))
    (to₂ (dot_pr ((fst.comp hg).comp fst) ((list_getD []).comp (hw.comp fst) snd) (hv.comp fst)))

theorem basis_pr {g : X → Code} {j : X → ℕ} (hg : Primrec g) (hj : Primrec j) :
    Primrec fun x => basis (g x) (j x) := by
  exact list_map (list_range.comp (fst.comp hg))
    (g := fun x k => if j x = (g x).1 ∨ k = j x then 1 else 0)
    (to₂ (Primrec.ite (((Primrec.eq.comp (hj.comp fst) ((fst.comp hg).comp fst))).or
      (Primrec.eq.comp snd (hj.comp fst))) (const 1) (const 0)))

theorem count_pr {g : X → Code} {w : X → List ℕ} {i j : X → ℕ}
    (hg : Primrec g) (hw : Primrec w) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => countAt (g x) (w x) (i x) (j x) := by
  have h := list_foldr (h := fun x p => update (g x) p.1 p.2) hw (basis_pr hg hj)
    (to₂ (update_pr (hg.comp fst) (fst.comp snd) (snd.comp snd)))
  exact (list_getD 0).comp h hi

theorem diagonal_pr : PrimrecRel diagonalTest := by
  let X := Code × Test
  have hg : Primrec (fun x : X => x.1) := fst
  have hz : Primrec (fun x : X => x.2) := snd
  have hj := nat_mod.comp (fst.comp hz) (fst.comp hg)
  have hp := fst.comp (snd.comp hz)
  have hw := snd.comp (snd.comp hz)
  have he := fst.comp (snd.comp (snd.comp hg))
  have hi := fst.comp (snd.comp (snd.comp (snd.comp hg)))
  exact (nat_lt.comp (const 0) (count_pr hg hp hi hj)).and
    ((nat_lt.comp (const 0) (list_length.comp hw)).and
    (nat_lt.comp (pow_pr.comp (nat_mul.comp (const 2) he) (list_length.comp hw))
      (count_pr hg hw hj hj)))

theorem growth_pr : PrimrecRel (fun x : Code × ℕ => growthTest x.1 x.2) := by
  let X := (Code × ℕ) × List ℕ
  have hg : Primrec (fun x : X => x.1.1) := fst.comp fst
  have hw : Primrec (fun x : X => x.2) := snd
  have he := fst.comp (snd.comp (snd.comp hg))
  have hi := fst.comp (snd.comp (snd.comp (snd.comp hg)))
  exact nat_le.comp (count_pr hg hw hi (fst.comp hg))
    (nat_mul.comp (snd.comp fst) (pow_pr.comp (nat_mul.comp (const 2) he) (list_length.comp hw)))

end EntropyGames.Blind
