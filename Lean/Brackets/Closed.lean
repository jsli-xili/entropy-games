import Brackets.Words

/-! Closed sets are stored as lists of natural state numbers. Only
    numbers below the actual dimension are used to test closure. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec
variable {X : Type} [Primcodable X]

def ClosedSet (g : Code) (L : List ℕ) :=
  ∀ j < g.1, j ∈ L → ∀ a < g.2.1, ∀ k < g.1, 0 < countAt g [a] j k → k ∈ L

theorem mem_pr {i : X → ℕ} {L : X → List ℕ} (hi : Primrec i) (hl : Primrec L) :
    PrimrecPred (fun x => i x ∈ L x) := by
  have he : PrimrecRel (fun (j k : ℕ) => j = k) := Primrec.eq
  exact (he.exists_mem_list.comp hl hi).of_eq fun _ => by simp

theorem implies_pr {p q : X → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred (fun x => p x → q x) :=
  (hp.not.or hq).of_eq fun _ => by tauto

theorem closed_pr {g : X → Code} {L : X → List ℕ} (hg : Primrec g) (hl : Primrec L) :
    PrimrecPred (fun x => ClosedSet (g x) (L x)) := by
  unfold ClosedSet
  refine below_pr (fst.comp hg) ?_
  refine implies_pr (mem_pr snd (hl.comp fst)) ?_
  refine below_pr ((fst.comp (snd.comp hg)).comp fst) ?_
  refine below_pr ((fst.comp hg).comp (fst.comp fst)) ?_
  exact implies_pr (nat_lt.comp (const 0)
    (count_pr (hg.comp (fst.comp (fst.comp fst))) (list_cons.comp (snd.comp fst) (const []))
      (snd.comp (fst.comp fst)) snd))
    (mem_pr snd (hl.comp (fst.comp (fst.comp fst))))

variable {n m : ℕ} (G : Arena (Fin n) (Fin m)) (s : Fin n) (hm : 0 < m)
include hm

theorem link (i : Fin n) (a : Fin m) (j : Fin n) :
    0 < countAt (data G s) [a.val] i.val j.val ↔ 0 < G.mat a i j := by
  rw [← Nat.cast_pos (α:=ℚ),column_eq G s hm]
  simpa [product] using mul_pos_iff_of_pos_left
    (b:=G.mat a i j) (Nat.cast_pos.mpr (den_pos G) : (0:ℚ) < _)

theorem closed_spec (L : List ℕ) :
    ClosedSet (data G s) L ↔
      ∀ i : Fin n, i.val ∈ L → ∀ a j, 0 < G.mat a i j → j.val ∈ L := by
  change (∀ i < n, i ∈ L → ∀ a < m, ∀ j < n, 0 < countAt (data G s) [a] i j → j ∈ L) ↔ _
  simp only [below_iff,link G s hm]

end Brackets
