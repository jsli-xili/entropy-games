import EntropyGames.Growth.Chains
import EntropyGames.ExactAlgorithm

/-! Removing all edges whose target cannot return to the source isolates
    one SCC. We compare dyadic bins, allowing reducible matrices and zero blocks. -/
namespace EntropyGames.Growth
open scoped Classical
open Polynomial
set_option autoImplicit false
variable {n : ℕ} (A : Fin n → Fin n → ℕ)

noncomputable def restrictBlock (i a b : Fin n) : ℕ :=
  if Reachable (arc A) b i then A a b else 0

theorem restrict_le (i a b : Fin n) : restrictBlock A i a b ≤ A a b := by
  unfold restrictBlock; split <;> simp

theorem block_path (i j : Fin n) :
    Reachable (arc (restrictBlock A i)) i j ↔ j ∈ component A i := by
  rw [mem_component]
  have hsub : ∀ u v, arc (restrictBlock A i) u v → arc A u v :=
    fun u v h => lt_of_lt_of_le h (restrict_le A i u v)
  constructor
  · intro h
    refine ⟨reachable_mono hsub h,?_⟩
    let _ : Quiver (Fin n) := relationQuiver (arc (restrictBlock A i))
    obtain ⟨p⟩ := h
    cases p with
    | nil => exact reachable_refl _ _
    | @cons b c p e =>
      have hh := e.down
      change 0 < restrictBlock A i b j at hh
      unfold restrictBlock at hh
      split at hh
      · assumption
      · exact (lt_irrefl _ hh).elim
  · rintro ⟨hp,hq⟩
    let _ : Quiver (Fin n) := relationQuiver (arc A)
    obtain ⟨p⟩ := hp
    induction p with
    | nil => exact reachable_refl _ _
    | @cons b c p e ih =>
      have hb := trans (reachable_step (reachable_refl _ _) e.down) hq
      apply reachable_step (ih hb)
      change 0 < restrictBlock A i b c
      simp only [restrictBlock,hq,↓reduceIte]
      exact e.down

theorem block_rate (i : Fin n) : stateRadius (restrictBlock A i) i = blockRadius A i := by
  have hs : reachSet (arc (restrictBlock A i)) i = component A i := by
    ext j; rw [mem_reachSet,block_path]
  unfold stateRadius blockRadius
  change principalRadius _ (reachSet (arc (restrictBlock A i)) i) = _
  rw [hs,principalRadius_eq_submatrixC,principalRadius_eq_submatrixC]
  have he : submatrixC (fun a b => (restrictBlock A i a b : ℝ)) (component A i) =
      submatrixC (fun a b => (A a b : ℝ)) (component A i) := by
    ext a b
    simp [submatrixC,restrictBlock,((mem_component A i b).mp b.property).2]
  rw [he]

def RowBound (W : ℕ) := ∀ i, ∑ j, A i j ≤ W

theorem restrict_bound {W : ℕ} (h : RowBound A W) (i : Fin n) :
    RowBound (restrictBlock A i) W := fun a =>
  (Finset.sum_le_sum (fun b _ => restrict_le A i a b)).trans (h a)

theorem radius_data {W : ℕ} (h : RowBound A W) (i : Fin n) :
    0 ≤ stateRadius A i ∧ stateRadius A i ≤ (W : ℝ) ∧
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius A i : ℂ) ∧
      ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ (W : ℝ) := by
  let _ := Classical.decEq (Fin n)
  let U := reachSet (arc A) i
  let p := (submatrixZ A U).charpoly
  have hr : (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius A i : ℂ) := by
    have hp : p.map (Int.castRingHom ℂ) =
        (submatrixC (fun a b => (A a b : ℝ)) U).charpoly := by
      rw [← Matrix.charpoly_map]; congr 1
    rw [hp]; exact stateRadius_isRoot_charpoly A i
  have hb := charpoly_root_norm_le A U W (by positivity) (fun a _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (by exact_mod_cast h a))
  have hn : 0 ≤ stateRadius A i := ENNReal.toReal_nonneg
  have hu : stateRadius A i ≤ (W : ℝ) := by
    simpa [Real.norm_eq_abs,abs_of_nonneg hn] using hb _ hr
  refine ⟨hn,hu,p,Matrix.charpoly_monic _,?_,hr,hb⟩
  rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_coe]
  simpa using Finset.card_le_univ U

def precision (n b : ℕ) := (b+1) * (2 * n^2) + 2

theorem power_precision (n b : ℕ) :
    (2:ℝ)^precision n b = (2 * 2^b : ℝ)^(2*n^2) * 4 := by
  rw [precision,pow_add,pow_mul,pow_succ']
  norm_num

theorem distinct_bins {b : ℕ} (hA : RowBound A (2^b)) (i : Fin n)
    (B : Fin n → Fin n → ℕ) (hB : RowBound B (2^b)) (j : Fin n)
    (hne : stateRadius A i ≠ stateRadius B j) :
    1 ≤ |(2:ℝ)^precision n b * stateRadius A i - 2^precision n b * stateRadius B j| := by
  obtain ⟨_,_,p,mp,dp,ra,bp⟩ := radius_data A hA i
  obtain ⟨_,_,q,mq,dq,rb,bq⟩ := radius_data B hB j
  push_cast at bp bq
  have h := int_poly_root_separation mp mq dp dq (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) ra rb
    bp bq (fun e => hne (Complex.ofReal_injective e))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^precision n b),
    power_precision]
  have hle := (div_le_iff₀ (by positivity)).mp h
  linarith

end EntropyGames.Growth
