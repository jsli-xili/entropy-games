import Brackets.Closed
import Brackets.Fractions

/-! Upper certificates compare every length-k word on a closed set
    with a rational geometric bound. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec

def Check (g : Code) (q : Frac) (j k : ℕ) (w : List ℕ) :=
  countAt g w j g.1 * q.2^k < (q.1*g.2.2.1)^k

def Upper (g : Code) (q : Frac) (u : List ℕ × ℕ) :=
  g.2.2.2.1 ∈ u.1 ∧ 0 < u.2 ∧ ClosedSet g u.1 ∧
  ∀ j < g.1, j ∈ u.1 → ∀ w ∈ words g.2.1 u.2, Check g q j u.2 w

variable {X : Type} [Primcodable X] {g : X → Code} {q : X → Frac}

theorem check_pr {j k : X → ℕ} {w : X → List ℕ}
    (hg : Primrec g) (hq : Primrec q) (hj : Primrec j) (hk : Primrec k) (hw : Primrec w) :
    PrimrecPred (fun x => Check (g x) (q x) (j x) (k x) (w x)) :=
  nat_lt.comp (nat_mul.comp (count_pr hg hw hj (fst.comp hg)) (pow_pr.comp (snd.comp hq) hk))
    (pow_pr.comp (nat_mul.comp (fst.comp hq) (fst.comp (snd.comp (snd.comp hg)))) hk)

theorem upper_pr {u : X → List ℕ × ℕ} (hg : Primrec g) (hq : Primrec q) (hu : Primrec u) :
    PrimrecPred (fun x => Upper (g x) (q x) (u x)) := by
  have hl := fst.comp hu
  have hk := snd.comp hu
  have hw := words_pr.comp (fst.comp (snd.comp hg)) hk
  have hi := fst.comp (snd.comp (snd.comp (snd.comp hg)))
  unfold Upper
  refine (mem_pr hi hl).and ((nat_lt.comp (const 0) hk).and ((closed_pr hg hl).and ?_))
  refine below_pr (fst.comp hg) ?_
  refine implies_pr (mem_pr snd (hl.comp fst)) ?_
  refine all_pr (hw.comp fst) ?_
  exact check_pr (hg.comp (fst.comp fst)) (hq.comp (fst.comp fst))
    (snd.comp fst) (hk.comp (fst.comp fst)) snd

variable {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (s : Fin n)
  {r : Frac} (hr : Good r)
include hr

theorem check_spec (i : Fin n) (w : List ℕ) :
    Check (data G s) r i.val w.length w ↔
      total G i (w.map (index (NeZero.pos _))) < val r ^ w.length := by
  have hd : (0:ℚ) < (denominator G:ℚ)^w.length :=
    pow_pos (Nat.cast_pos.mpr (den_pos G)) _
  have hq : (0:ℚ) < (r.2:ℚ)^w.length := pow_pos (Nat.cast_pos.mpr hr.2) _
  change countAt (data G s) w i.val n * r.2^w.length < (r.1*denominator G)^w.length ↔ _
  rw [← Nat.cast_lt (α:=ℚ),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,
    row_eq G s (NeZero.pos m),val,div_pow,lt_div_iff₀ hq,mul_pow,mul_comm ((r.1:ℚ)^w.length),
    mul_assoc,mul_lt_mul_iff_right₀ hd]

theorem best_spec (i : Fin n) (k : ℕ) :
    (∀ w ∈ words m k, Check (data G s) r i.val k w) ↔ best G i k < val r ^ k := by
  rw [words_iff (NeZero.pos m) k _ (fun v => total G i v < val r ^ k)
    (fun w hw => by rw [← hw]; exact check_spec G s hr i w)]
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := H_word G i k
    have he' : total G i w = best G i k := by
      unfold mass H at he
      exact_mod_cast he
    rw [← he']
    exact h w hw
  · intro h w hw
    have hl := le_H G i w
    rw [hw] at hl
    unfold mass H at hl
    exact lt_of_le_of_lt (by exact_mod_cast hl) h

theorem upper_spec (L : List ℕ) (T : List (Fin n))
    (ht : ∀ i : Fin n, i.val ∈ L ↔ i ∈ T) (k : ℕ) :
    Upper (data G s) r (L,k) ↔ highOK G s (val r) (T,k) := by
  simp only [Upper,highOK,closed_spec G s (NeZero.pos m),show (data G s).1 = n from rfl,
    show (data G s).2.1 = m from rfl,show (data G s).2.2.2.1 = s.val from rfl,
    below_iff,ht,best_spec G s hr]

theorem upper_iff :
    (∃ u, Upper (data G s) r u) ↔ rate G s < (val r:ℝ) := by
  rw [← high_exact G s _ (positive hr)]
  constructor
  · rintro ⟨⟨L,k⟩,h⟩
    let T := (Finset.univ.filter fun i : Fin n => i.val ∈ L).toList
    have ht (i : Fin n) : i.val ∈ L ↔ i ∈ T := by simp [T]
    exact ⟨(T,k),(upper_spec G s hr L T ht k).mp h⟩
  · rintro ⟨⟨T,k⟩,h⟩
    have ht (i : Fin n) : i.val ∈ T.map Fin.val ↔ i ∈ T := by simp [Fin.val_inj]
    exact ⟨_,(upper_spec G s hr _ T ht k).mpr h⟩

end Brackets
