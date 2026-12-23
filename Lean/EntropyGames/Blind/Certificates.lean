import Mathlib.Logic.Equiv.List
import Mathlib.Data.Nat.Find
import EntropyGames.Blind.Limit

/-! Finite certificates checked with rational arithmetic. Upper certificates include a closed set. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
variable (G : Arena Q A)

abbrev LowCert (Q A : Type) := Q × List A × List A
abbrev HighCert (Q : Type) := List Q × ℕ

def lowOK (i : Q) (r : ℚ) (e : LowCert Q A) : Prop :=
  0 < product G e.2.1 i e.1 ∧ 0 < e.2.2.length ∧ r^e.2.2.length < product G e.2.2 e.1 e.1

instance (i : Q) (r : ℚ) (e : LowCert Q A) : Decidable (lowOK G i r e) := by
  unfold lowOK
  infer_instance

def highOK (i : Q) (r : ℚ) (e : HighCert Q) : Prop :=
  i ∈ e.1 ∧ 0 < e.2 ∧
  (∀ j : Q, j ∈ e.1 → ∀ a : A, ∀ k : Q, 0 < G.mat a j k → k ∈ e.1) ∧
  ∀ j : Q, j ∈ e.1 → best G j e.2 < r^e.2

instance (i : Q) (r : ℚ) (e : HighCert Q) : Decidable (highOK G i r e) := by
  unfold highOK
  infer_instance

omit [Nonempty A] in
theorem low_exact (i : Q) (r : ℚ) (hr : 0 < r) :
    (∃ e, lowOK G i r e) ↔ (r:ℝ) < rate G i := by
  rw [← witness_iff G (by exact_mod_cast hr : (0:ℝ) < r)]
  constructor
  · rintro ⟨⟨j,u,w⟩,hp,hw,hh⟩
    change 0 < product G u i j at hp
    change r^w.length < product G w j j at hh
    refine ⟨j,⟨u,?_⟩,w,hw,?_⟩
    · unfold entry;exact_mod_cast hp
    unfold entry;exact_mod_cast hh
  rintro ⟨j,⟨u,hu⟩,w,hw,h⟩
  unfold entry at hu h
  refine ⟨(j,u,w),?_,hw,?_⟩
  · change 0 < product G u i j
    exact_mod_cast hu
  change r^w.length < product G w j j
  exact_mod_cast h

omit [Fintype A] [Nonempty A] in
theorem closed_via {S : List Q}
    (hS : ∀ j : Q, j ∈ S → ∀ a : A, ∀ k : Q, 0 < G.mat a j k → k ∈ S)
    {i j : Q} (hi : i ∈ S) (h : Via G i j) : j ∈ S := by
  obtain ⟨w,hw⟩ := h
  induction w generalizing i with
  | nil =>
    by_cases he : i = j
    · exact he ▸ hi
    simp [he] at hw
  | cons a w ih =>
    rw [show a::w = [a]++w from rfl,entry_append] at hw
    by_contra hn
    apply (not_lt_of_ge (Finset.sum_nonpos (s := Finset.univ) ?_)) hw
    intro k _
    by_cases hp : 0 < G.mat a i k
    · exact mul_nonpos_of_nonneg_of_nonpos (entry_nn G _ _ _)
        (not_lt.mp fun hh => hn (ih (hS i hi a k hp) hh))
    exact mul_nonpos_of_nonpos_of_nonneg
      (by rw [entry_singleton]; exact_mod_cast not_lt.mp hp) (entry_nn _ _ _ _)

theorem high_exact (i : Q) (r : ℚ) (hr : 0 < r) :
    (∃ e, highOK G i r e) ↔ rate G i < (r:ℝ) := by
  rw [← upper_iff G (by exact_mod_cast hr : (0:ℝ) < r)]
  constructor
  · rintro ⟨⟨S,k⟩,hi,hk,hS,h⟩
    refine ⟨k,hk,?_⟩
    intro j hj w hw
    have hc : best G j k < r^k := h j (closed_via G hS hi hj)
    have hu := le_H G j w
    rw [hw] at hu
    apply hu.trans_lt
    unfold H
    exact_mod_cast hc
  rintro ⟨k,hk,h⟩
  let S := (domain G i).toList
  have hs (j : Q) : j ∈ S ↔ Via G i j := by
    classical
    simp [S,domain]
  refine ⟨(S,k),(hs i).mpr (via_self _ _),hk,?_,?_⟩
  · intro j hj a l hl
    exact (hs l).mpr (via_trans G ((hs j).mp hj) ⟨[a],by rw [entry_singleton];exact_mod_cast hl⟩)
  intro j hj
  obtain ⟨w,hw,he⟩ := H_word G j k
  have hu := h j ((hs j).mp hj) w hw
  rw [he] at hu
  unfold H at hu
  change best G j k < r^k
  exact_mod_cast hu

end EntropyGames.Blind
