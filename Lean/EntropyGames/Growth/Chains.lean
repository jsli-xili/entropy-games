import EntropyGames.SpectralComparison
import Mathlib.Data.Nat.Find

/-!
# Counting critical components

A strict step between two representatives means reachability without mutual
reachability. A step may pass through arbitrarily many subcritical components.
Length counts *changes* of critical component, so a singleton has degree zero.
-/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}

theorem trans {R : Fin n → Fin n → Prop} {i j k : Fin n}
    (p : Reachable R i j) (q : Reachable R j k) : Reachable R i k := by
  let _ : Quiver (Fin n) := relationQuiver R
  obtain ⟨p⟩ := p
  obtain ⟨q⟩ := q
  exact ⟨p.comp q⟩

def Strict (R : Fin n → Fin n → Prop) (i j : Fin n) : Prop :=
  Reachable R i j ∧ ¬ Reachable R j i

theorem rank_drop {R : Fin n → Fin n → Prop} {i j : Fin n}
    (h : Strict R i j) : (reachSet R j).card < (reachSet R i).card := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    exact (mem_reachSet R i k).mpr (trans h.1 ((mem_reachSet R j k).mp hk))
  · intro rev
    exact h.2 ((mem_reachSet R j i).mp (rev ((mem_reachSet R i i).mpr (reachable_refl R i))))

variable (R : Fin n → Fin n → Prop) (mark : Fin n → Prop)

/-- A chain of k+1 distinct marked components with first representative i. -/
def Chain : ℕ → Fin n → Prop
  | 0, i => mark i
  | k+1, i => mark i ∧ ∃ j, Strict R i j ∧ Chain k j

theorem chain_shorter (k : ℕ) (i : Fin n) :
    Chain R mark (k+1) i → Chain R mark k i := by
  induction k generalizing i with
  | zero => exact fun h => h.1
  | succ k ih =>
    rintro ⟨hi,j,hj,h⟩
    exact ⟨hi,j,hj,ih j h⟩

theorem chain_lt_rank (k : ℕ) (i : Fin n) (h : Chain R mark k i) :
    k < (reachSet R i).card := by
  induction k generalizing i with
  | zero => exact Finset.card_pos.mpr (reachSet_nonempty R i)
  | succ k ih =>
    obtain ⟨_,j,hj,hh⟩ := h
    exact lt_of_le_of_lt (ih j hh) (rank_drop hj)

def HasChain (i : Fin n) (k : ℕ) : Prop :=
  ∃ j, Reachable R i j ∧ Chain R mark k j

theorem hasChain_lt (i : Fin n) (k : ℕ) (h : HasChain R mark i k) : k < n := by
  obtain ⟨j,_,hc⟩ := h
  exact (chain_lt_rank R mark k j hc).trans_le (by
    simpa using Finset.card_le_univ (reachSet R j))

theorem hasChain_mono (i : Fin n) {a b : ℕ} (hle : a ≤ b) :
    HasChain R mark i b → HasChain R mark i a := by
  induction hle with
  | refl => exact id
  | step h ih =>
    rintro ⟨j,hj,hc⟩
    exact ih ⟨j,hj,chain_shorter R mark _ _ hc⟩

/-- Zero also serves as the output on an empty marked set. -/
noncomputable def degree (i : Fin n) : ℕ :=
  Nat.findGreatest (HasChain R mark i) n

theorem degree_lt (i : Fin n) : degree R mark i < n := by
  by_cases h : degree R mark i = 0
  · rw [h]; exact Nat.zero_lt_of_lt i.isLt
  exact hasChain_lt R mark i _ (Nat.findGreatest_of_ne_zero rfl h)

theorem positive_le_degree (i : Fin n) {k : ℕ} (hk : 0 < k) :
    k ≤ degree R mark i ↔ HasChain R mark i k := by
  constructor
  · intro h
    exact hasChain_mono R mark i h
      (Nat.findGreatest_of_ne_zero rfl (Nat.ne_of_gt (hk.trans_le h)))
  · intro h
    exact Nat.le_findGreatest (hasChain_lt R mark i k h).le h

theorem longest (i : Fin n) (h : HasChain R mark i 0) :
    HasChain R mark i (degree R mark i) ∧
      ∀ k, HasChain R mark i k → k ≤ degree R mark i := by
  refine ⟨?_,fun k hk => Nat.le_findGreatest (hasChain_lt R mark i k hk).le hk⟩
  by_cases hz : degree R mark i = 0
  · rwa [hz]
  exact Nat.findGreatest_of_ne_zero rfl hz

variable (M : Fin n → Fin n → ℕ)
def arc (i j : Fin n) := 0 < M i j

noncomputable def component (j : Fin n) : Finset (Fin n) :=
  (reachSet (arc M) j).filter (fun k => Reachable (arc M) k j)

theorem mem_component (j k : Fin n) :
    k ∈ component M j ↔ Reachable (arc M) j k ∧ Reachable (arc M) k j := by
  simp [component,mem_reachSet]

noncomputable def blockRadius (j : Fin n) :=
  principalRadius (fun a b => (M a b : ℝ)) (component M j)

def criticalAt (i j : Fin n) := blockRadius M j = stateRadius M i

noncomputable def matrixDegree (i : Fin n) :=
  degree (arc M) (criticalAt M i) i

theorem matrixDegree_lt (i : Fin n) : matrixDegree M i < n :=
  degree_lt _ _ i

theorem matrixDegree_iff (i : Fin n) {k : ℕ} (hk : 0 < k) :
    k ≤ matrixDegree M i ↔ HasChain (arc M) (criticalAt M i) i k :=
  positive_le_degree _ _ i hk

end EntropyGames.Growth
