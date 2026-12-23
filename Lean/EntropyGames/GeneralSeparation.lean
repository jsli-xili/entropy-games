import EntropyGames.EigenvalueSeparation

/- Lemma 3 for matrices of independently bounded orders.
   The index sets are independent. Rows of sum zero and non-Perron eigenvalues
   are allowed. We use the complex spectrum of the entrywise cast matrix. -/
namespace EntropyGames
open Polynomial
open scoped Classical
set_option autoImplicit false
variable {I J : Type*} [Fintype I] [Fintype J]

private theorem rootData (M : Matrix I I ℕ) {n : ℕ} {W x : ℝ}
    (hn : Fintype.card I ≤ n) (hw : 1 ≤ W)
    (hrow : ∀ i, (∑ j, (M i j : ℝ)) ≤ W)
    (hmem : (x : ℂ) ∈ spectrum ℂ (M.map (fun a => (a : ℂ)))) :
    ∃ p : ℤ[X], p.Monic ∧ p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (x : ℂ) ∧
      ∀ z : ℂ, (p.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ W := by
  let A := M.map (fun a => (a : ℤ))
  refine ⟨A.charpoly, Matrix.charpoly_monic _, ?_, ?_, ?_⟩
  · rw [Matrix.charpoly_natDegree_eq_dim]; exact hn
  · have hc : A.map (Int.castRingHom ℂ) = M.map (fun a => (a : ℂ)) := by
      ext i j
      simp [A]
    rw [← Matrix.charpoly_map, hc]
    exact Matrix.mem_spectrum_iff_isRoot_charpoly.mp hmem
  · let e : I ≃ {a // a ∈ (Finset.univ : Finset I)} :=
      ⟨fun a => ⟨a, Finset.mem_univ a⟩, fun b => b.val, fun _ => rfl, fun _ => rfl⟩
    have hp : (submatrixZ M Finset.univ).charpoly = A.charpoly := by
      simpa only [show submatrixZ M Finset.univ = Matrix.reindex e e A from rfl] using
        Matrix.charpoly_reindex e A
    rw [← hp]
    exact charpoly_root_norm_le M Finset.univ W (zero_le_one.trans hw) (fun i _ => hrow i)

theorem paper_lemma3_general (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    {n : ℕ} {W a b : ℝ} (hnA : Fintype.card I ≤ n) (hnB : Fintype.card J ≤ n)
    (hw : 1 ≤ W) (hA : ∀ i, (∑ j, (A i j : ℝ)) ≤ W)
    (hB : ∀ i, (∑ j, (B i j : ℝ)) ≤ W)
    (ha : a ∈ Set.Icc (1 : ℝ) W) (hb : b ∈ Set.Icc (1 : ℝ) W)
    (ea : (a : ℂ) ∈ spectrum ℂ (A.map (fun u => (u : ℂ))))
    (eb : (b : ℂ) ∈ spectrum ℂ (B.map (fun u => (u : ℂ))))
    (hab : a ≠ b) :
    (1 / (2 * W) ^ (2 * n ^ 2)) / W ≤ |Real.log a - Real.log b| := by
  obtain ⟨p,mp,dp,ra,bp⟩ := rootData A hnA hw hA ea
  obtain ⟨q,mq,dq,rb,bq⟩ := rootData B hnB hw hB eb
  have hs := int_poly_root_separation mp mq dp dq hw ra rb bp bq
    (fun e => hab (Complex.ofReal_injective e))
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hs
  exact (div_le_div_of_nonneg_right hs (zero_le_one.trans hw)).trans
    (abs_sub_div_le_abs_log_sub ha.1 ha.2 hb.1 hb.2)

end EntropyGames
