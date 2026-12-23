import EntropyGames.Growth.Blocks
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Every accessible radius is attained in a reachable strong component

Take an eigenvector on the reachable submatrix. A vertex with smallest
reachable set among its nonzero coordinates gives a component on which the
restriction is still an eigenvector. This also handles the zero matrix.
-/
namespace EntropyGames.Growth
open Matrix Polynomial
open scoped Classical Matrix.Norms.Operator
set_option autoImplicit false

private theorem root_vector {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (z : ℂ) :
    A.charpoly.IsRoot z ↔ ∃ v : I → ℂ, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have sc : Matrix.scalar I z = z • (1 : Matrix I I ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar,h]
  rw [Polynomial.IsRoot,Matrix.eval_charpoly,← Matrix.exists_mulVec_eq_zero_iff,sc]
  simp only [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero,eq_comm]

variable {n : ℕ} (A : Fin n → Fin n → ℕ)

theorem critical_reachable (i : Fin n) : HasChain (arc A) (criticalAt A i) i 0 := by
  let _ := Classical.decEq (Fin n)
  let U := reachSet (arc A) i
  let T := fun a b => (A a b : ℝ)
  let z : ℂ := stateRadius A i
  have hr : (submatrixC T U).charpoly.IsRoot z := stateRadius_isRoot_charpoly A i
  obtain ⟨v,hv,he⟩ := (root_vector _ _).mp hr
  let u (k : Fin n) : ℂ := if h : k ∈ U then v ⟨k,h⟩ else 0
  have uv (k : ↥U) : u k.val = v k := by simp [u,k.property]
  let S := U.filter (fun k => u k ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hv
    funext k
    change v k = 0
    rw [← uv]
    exact by_contradiction fun hn => h ⟨k.val, Finset.mem_filter.mpr ⟨k.property,hn⟩⟩
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun j => (reachSet (arc A) j).card) hS
  obtain ⟨hjU,hju⟩ := Finset.mem_filter.mp hj
  have hij := (mem_reachSet _ _ _).mp hjU
  let V := component A j
  have hVU : V ⊆ U := by
    intro k hk
    exact (mem_reachSet _ _ _).mpr (trans hij ((mem_component _ _ _).mp hk).1)
  have hV : j ∈ V := (mem_component _ _ _).mpr ⟨reachable_refl _ _,reachable_refl _ _⟩
  let w : ↥V → ℂ := fun a => u a.val
  have hw : w ≠ 0 := fun h => hju (congrFun h ⟨j,hV⟩)
  have hwE : submatrixC T V *ᵥ w = z • w := by
    funext a
    let f := fun b : Fin n => (T a.val b : ℂ) * u b
    have hs : ∑ b ∈ V, f b = ∑ b ∈ U, f b := by
      refine Finset.sum_subset hVU ?_
      intro b hb hbV
      by_cases hz : u b = 0
      · simp [f,hz]
      have hz' : A a.val b = 0 := by
        by_contra hn
        have hjb : Reachable (arc A) j b :=
          reachable_step ((mem_component _ _ _).mp a.property).1 (Nat.pos_of_ne_zero hn)
        have hbj : ¬ Reachable (arc A) b j := fun h => hbV ((mem_component _ _ _).mpr ⟨hjb,h⟩)
        exact Nat.not_lt_of_le (hmin b (Finset.mem_filter.mpr ⟨hb,hz⟩))
          (rank_drop (R := arc A) (i := j) (j := b) ⟨hjb,hbj⟩)
      simp [f,T,hz']
    let a' : ↥U := ⟨a.val,hVU a.property⟩
    calc
      _ = ∑ b ∈ V, f b := Finset.sum_attach V f
      _ = ∑ b ∈ U, f b := hs
      _ = (submatrixC T U *ᵥ v) a' := by
        rw [← Finset.sum_attach U f]
        exact Finset.sum_congr rfl fun b _ => congrArg ((T a.val b.val : ℂ) * ·) (uv b)
      _ = (z • w) a := by rw [he]; exact congrArg (z * ·) (uv a').symm
  have hz : z ∈ spectrum ℂ (submatrixC T V) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr ((root_vector _ _).mpr ⟨w,hw,hwE⟩)
  have hle : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (submatrixC T V) :=
    le_iSup₂_of_le z (spectrum_subset_quasispectrum ℂ _ hz) le_rfl
  have hreal := ENNReal.toReal_mono (spectralRadius_ne_top_matrix _) hle
  refine ⟨j,hij,?_⟩
  change principalRadius T V = stateRadius A i
  apply le_antisymm (principalRadius_mono T V U (fun _ _ => Nat.cast_nonneg _) hVU)
  change stateRadius A i ≤ principalRadius T V
  rw [principalRadius_eq_submatrixC T V]
  have hpos : 0 ≤ stateRadius A i := ENNReal.toReal_nonneg
  simpa [z,Real.norm_eq_abs,abs_of_nonneg hpos] using hreal

theorem matrixDegree_maximal (i : Fin n) :
    HasChain (arc A) (criticalAt A i) i (matrixDegree A i) ∧
    ∀ k, HasChain (arc A) (criticalAt A i) i k → k ≤ matrixDegree A i :=
  longest _ _ _ (critical_reachable A i)

end EntropyGames.Growth
