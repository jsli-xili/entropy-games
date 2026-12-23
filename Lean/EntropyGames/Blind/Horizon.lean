import EntropyGames.Blind.Words

/-! Exact finite-horizon maxima. Equality of lengths is checked before using a word. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
variable (G : Arena Q A)

def best (i : Q) (k : ℕ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty fun f : Fin k → A => total G i (List.ofFn f)

noncomputable def H (i : Q) (k : ℕ) : ℝ := best G i k

theorem le_H (i : Q) (w : List A) : mass G i w ≤ H G i w.length := by
  have h : total G i (List.ofFn w.get) ≤ best G i w.length :=
    Finset.le_sup' (f := fun f : Fin w.length → A => total G i (List.ofFn f))
      (Finset.mem_univ w.get)
  rw [List.ofFn_get] at h
  exact (show (total G i w : ℝ) ≤ best G i w.length by exact_mod_cast h)

theorem H_word (i : Q) (k : ℕ) :
    ∃ w : List A, w.length = k ∧ mass G i w = H G i k := by
  obtain ⟨f,_,hf⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun f : Fin k → A => total G i (List.ofFn f))
  exact ⟨_,List.length_ofFn,congrArg (fun q : ℚ => (q:ℝ)) hf.symm⟩

theorem H_pos (i : Q) (k : ℕ) : 0 < H G i k := by
  obtain ⟨w,_,hw⟩ := H_word G i k
  exact hw ▸ mass_pos G i w

noncomputable def root (i : Q) (k : ℕ) := H G i k ^ ((k:ℝ)⁻¹)

theorem root_pos (i : Q) (k : ℕ) : 0 < root G i k := Real.rpow_pos_of_pos (H_pos G i k) _

theorem root_pow (i : Q) {k : ℕ} (hk : 0 < k) : (root G i k)^k = H G i k :=
  Real.rpow_inv_natCast_pow (H_pos G i k).le hk.ne'

omit [Nonempty A] in
theorem one_step_bound : ∃ M : ℝ, 1 ≤ M ∧ ∀ a : A, ∀ j : Q, mass G j [a] ≤ M := by
  obtain ⟨m,hm⟩ := (Set.finite_range (fun p : A × Q => mass G p.2 [p.1])).bddAbove
  exact ⟨max 1 m,le_max_left _ _,fun a j => (hm (Set.mem_range_self (a,j))).trans
    (le_max_right _ _)⟩

omit [Nonempty A] in
theorem elementary_bounds :
    ∃ l u : ℝ, 0 < l ∧ 1 ≤ u ∧ ∀ w : List A, ∀ i, l^w.length ≤ mass G i w ∧
      mass G i w ≤ u^w.length := by
  obtain ⟨u,hu,hh⟩ := one_step_bound G
  obtain ⟨m,hm,f⟩ := uniform_constant
    (p := fun p : A × Q => fun x => 1 / mass G p.2 [p.1] ≤ x)
    (fun _ => ⟨_,le_rfl⟩) (fun _ _ _ h h' => h'.trans h)
  have hp : 0 < m := by linarith
  refine ⟨1/m,u,by positivity,hu,?_⟩
  intro w
  induction w with
  | nil => simp
  | cons a w ih =>
    intro i
    have h₁ : 1/m ≤ mass G i [a] := by
      rw [div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ (mass_pos G i [a])).mp (f (a,i))
    rw [mass_cons,List.length_cons,pow_succ',pow_succ' u]
    constructor
    · refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (1/m)^w.length)).trans ?_
      rw [mass_sum,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).1 (entry_nn G _ _ _)
    · have up : 0 < u := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hh a i) (pow_pos up w.length).le)
      rw [mass_sum,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (entry_nn G _ _ _)

end EntropyGames.Blind
