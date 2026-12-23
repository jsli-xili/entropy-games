import EntropyGames.Growth.Binomial

/-! A finite set of coefficient inequalities suffices for the full-history theorem. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical
variable {D T P : Type} [Fintype D] [Fintype T] [Fintype P]
variable {R : RatGame D T P} {r : D → ℝ} {d : D → ℕ} {U : ℕ → D → ℝ} {C : ℝ}

noncomputable def gap (R : RatGame D T P) (r : D → ℝ) (u : D → ℕ → ℝ)
    (i : D) (p : P) (q : ℕ) :=
  r i * (u i q + u i (q+1)) - row R p (sameRate r i (fun j => u j q))

/-- Column q represents the coefficient of s^(-q-1). The sentinel column N is zero.
    Each row condition compares finitely many coefficients in descending order. -/
structure Coefficients (R : RatGame D T P) (s : R.toIntGame.DespotPolicy)
    (t : R.toIntGame.TribunePolicy) (r : D → ℝ) (d : D → ℕ) (N : ℕ) where
  u : D → ℕ → ℝ
  v : D → ℕ → ℝ
  u_top : ∀ i, Leading N (u i) (d i)
  v_top : ∀ i, Leading N (v i) (d i)
  u_end : ∀ i, u i N = 0
  v_end : ∀ i, v i N = 0
  above : ∀ i, ∀ p ∈ R.nextP (s.val i), LexNonneg N (gap R r u i p)
  below : ∀ i, ∀ a ∈ R.nextT i, retained R r i (t.val a) →
    LexNonneg N (fun q => -gap R r v i (t.val a) q)

omit [Fintype T] in
theorem bin_residual (N : ℕ) (u : D → ℕ → ℝ) (i : D) (p : P)
    (he : u i N = 0) (k : ℕ) :
    binVector N r u (k+1) i - row R p (sameRate r i (binVector N r u k)) =
      binEval N (gap R r u i p) k * r i^k := by
  have hrow : row R p (sameRate r i (binVector N r u k)) =
      (∑ q ∈ Finset.range N, row R p (sameRate r i (fun j => u j q)) *
        (k.choose q:ℝ)) * r i^k := by
    unfold row
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.range N)]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r j = r i
    · simp only [sameRate,h,↓reduceIte,binVector,binEval,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    simp [sameRate,h]
  rw [hrow]
  unfold binVector
  rw [bin_shift N (u i) he,pow_succ]
  simp only [binEval,gap,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  ring

variable {s : R.toIntGame.DespotPolicy} {t : R.toIntGame.TribunePolicy} {N : ℕ}

omit [Fintype T] in
theorem levels_of_coefficients (hr : ∀ i, 0 < r i) (w : Coefficients R s t r d N) :
    Nonempty (LevelComparison R s t r d) := by
  obtain ⟨A,hu⟩ := bin_fits hr w.u_top
  obtain ⟨B,hv⟩ := bin_fits hr w.v_top
  let F := max 1 (max A B)
  have hf : 0 < F := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨⟨binVector N r w.u,binVector N r w.v,F,hf,
    hu F ((le_max_left _ _).trans (le_max_right _ _)) hf,
    hv F ((le_max_right _ _).trans (le_max_right _ _)) hf,?_,?_⟩⟩
  · rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro p hp
    filter_upwards [eventual_bin_sign (w.above i p hp)] with k hk
    rw [← sub_nonneg,bin_residual _ _ _ _ (w.u_end i)]
    exact mul_nonneg hk (pow_pos (hr i) k).le
  · rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro a ha
    by_cases ht : retained R r i (t.val a)
    · filter_upwards [eventual_bin_sign (w.below i a ha ht)] with k hk _
      rw [← sub_nonpos,bin_residual _ _ _ _ (w.v_end i)]
      have hh : binEval N (gap R r w.v i (t.val a)) k ≤ 0 := by
        simpa [binEval,neg_mul,Finset.sum_neg_distrib] using hk
      exact mul_nonpos_of_nonpos_of_nonneg hh (pow_pos (hr i) k).le
    exact Eventually.of_forall (fun _ h => (ht h).elim)

theorem uniform_of_coefficients {n m l : ℕ} (hn : 0 < n) (G : RatGame (Fin n) (Fin m) (Fin l)) :
    let S := fineSolution hn G.toIntGame
    let d := matrixDegree (fineMatrix hn G.toIntGame)
    Coefficients G S.despotPolicy S.tribunePolicy (levelRate hn G) d n →
      UniformOrder G S.despotPolicy S.tribunePolicy (levelRate hn G) d := by
  intro S d w
  obtain ⟨hw⟩ := levels_of_coefficients (fun i => (fine_roots hn G i).1) w
  exact uniform_of_levels hn G hw

end EntropyGames.Growth
