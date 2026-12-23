import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Blind play uses a single word for the entire tree. Products are computed
    over the rationals. Real-valued notation is reserved for growth estimates. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q]

structure Arena (Q A : Type) where
  mat : A → Matrix Q Q ℚ
  nonneg : ∀ a i j, 0 ≤ mat a i j
  live : ∀ a i, ∃ j, 0 < mat a i j

variable (G : Arena Q A)

def product (w : List A) : Matrix Q Q ℚ := (w.map G.mat).prod

def total (i : Q) (w : List A) : ℚ := ∑ j, product G w i j

noncomputable def entry (w : List A) (i j : Q) : ℝ := product G w i j

noncomputable def mass (i : Q) (w : List A) : ℝ := total G i w

theorem entry_append (u v : List A) (i j : Q) :
    entry G (u ++ v) i j = ∑ k, entry G u i k * entry G v k j := by
  simp only [entry,product,List.map_append,List.prod_append,Matrix.mul_apply]
  push_cast
  rfl

@[simp] theorem entry_nil (i j : Q) : entry G [] i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [entry,product,h]

@[simp] theorem entry_singleton (a : A) (i j : Q) :
    entry G [a] i j = (G.mat a i j : ℝ) := by simp [entry,product]

theorem mass_sum (i : Q) (w : List A) : mass G i w = ∑ j, entry G w i j := by
  simp [mass,total,entry]

@[simp] theorem mass_nil (i : Q) : mass G i [] = 1 := by simp [mass_sum]

theorem mass_append (i : Q) (u v : List A) :
    mass G i (u ++ v) = ∑ j, entry G u i j * mass G j v := by
  simp only [mass_sum,entry_append,Finset.mul_sum]
  exact Finset.sum_comm

theorem mass_cons (i : Q) (a : A) (w : List A) :
    mass G i (a::w) = ∑ j, entry G [a] i j * mass G j w :=
  mass_append G i [a] w

theorem entry_nn (w : List A) (i j : Q) : 0 ≤ entry G w i j := by
  induction w generalizing i with
  | nil => by_cases hij : i = j <;> simp [hij]
  | cons a w ih =>
    rw [show a::w = [a] ++ w from rfl, entry_append]
    exact Finset.sum_nonneg fun k _ => mul_nonneg
      (by rw [entry_singleton]; exact_mod_cast G.nonneg a i k) (ih k)

theorem mass_pos (i : Q) (w : List A) : 0 < mass G i w := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [mass_cons]
    obtain ⟨j,hj⟩ := G.live a i
    exact Finset.sum_pos' (fun k _ => mul_nonneg (entry_nn G _ _ _) (ih k).le)
      ⟨j,Finset.mem_univ _,mul_pos (by rw [entry_singleton];exact_mod_cast hj) (ih j)⟩

theorem entry_step (u v : List A) (i j k : Q) :
    entry G u i j * entry G v j k ≤ entry G (u++v) i k := by
  rw [entry_append]
  exact Finset.single_le_sum (f := fun j => entry G u i j * entry G v j k)
    (fun _ _ => mul_nonneg (entry_nn _ _ _ _) (entry_nn _ _ _ _)) (Finset.mem_univ j)

theorem mass_step (u v : List A) (i j : Q) :
    entry G u i j * mass G j v ≤ mass G i (u++v) := by
  rw [mass_append]
  exact Finset.single_le_sum (f := fun j => entry G u i j * mass G j v)
    (fun _ _ => mul_nonneg (entry_nn _ _ _ _) (mass_pos _ _ _).le) (Finset.mem_univ j)

def Via (i j : Q) := ∃ u, 0 < entry G u i j

theorem via_self (i : Q) : Via G i i := ⟨[],by simp⟩

theorem via_trans {i j k : Q} (ij : Via G i j) (jk : Via G j k) : Via G i k := by
  obtain ⟨u,hu⟩ := ij
  obtain ⟨v,hv⟩ := jk
  exact ⟨u++v,(mul_pos hu hv).trans_le (entry_step G u v i j k)⟩

theorem zero_of_not_via {i j : Q} (h : ¬Via G i j) (u : List A) :
    entry G u i j = 0 :=
  le_antisymm (not_lt.mp fun hp => h ⟨u,hp⟩) (entry_nn G _ _ _)

def Witness (i : Q) (b : ℝ) := ∃ j, Via G i j ∧
  ∃ w : List A, 0 < w.length ∧ b^w.length < entry G w j j

def Upper (i : Q) (r : ℝ) := ∃ n : ℕ, 0 < n ∧
  ∀ j, Via G i j → ∀ w : List A, w.length = n → mass G j w < r^n

theorem uniform_constant {ι : Type} [Finite ι] {p : ι → ℝ → Prop}
    (ex : ∀ i, ∃ c : ℝ, p i c) (mono : ∀ i c d, c ≤ d → p i c → p i d) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ i, p i d := by
  choose f hf using ex
  obtain ⟨d,hd⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 d,le_max_left _ _,fun i => mono i (f i) _
    ((hd (Set.mem_range_self i)).trans (le_max_right _ _)) (hf i)⟩

end EntropyGames.Blind
