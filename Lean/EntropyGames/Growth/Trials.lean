import EntropyGames.Growth.Projection

/-! Functions of the discount parameter yield simultaneous finite coefficient
    inequalities. No limit of a normalized vector has to be nonzero in every coordinate. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open Filter
open scoped Classical
variable {D T P : Type} [Fintype D] [Fintype T] [Fintype P]
variable {R : RatGame D T P} {r : D → ℝ} {d : D → ℕ} {U : ℕ → D → ℝ} {C : ℝ}

variable {s : R.toIntGame.DespotPolicy} {t : R.toIntGame.TribunePolicy} {N : ℕ}

def ScaleProfile (N : ℕ) (d : D → ℕ) (w : ℝ → D → ℕ → ℝ) :=
  (∀ i, Tendsto (fun x => w x i (d i)) atTop atTop) ∧
  ∀ i q, d i < q → q ≤ N → ∃ C, ∀ᶠ x in atTop, |w x i q| ≤ C

structure Trials (R : RatGame D T P) (s : R.toIntGame.DespotPolicy)
    (t : R.toIntGame.TribunePolicy) (r : D → ℝ) (d : D → ℕ) (N : ℕ) where
  u : ℝ → D → ℕ → ℝ
  v : ℝ → D → ℕ → ℝ
  degree : ∀ i, d i < N
  up : ScaleProfile N d u
  lo : ScaleProfile N d v
  above : ∀ i, ∀ p ∈ R.nextP (s.val i), ∀ q < N,
    ∃ C, ∀ᶠ x in atTop, C ≤ gap R r (u x) i p q
  below : ∀ i, ∀ a ∈ R.nextT i, retained R r i (t.val a) → ∀ q < N,
    ∃ C, ∀ᶠ x in atTop, C ≤ -gap R r (v x) i (t.val a) q

theorem lex_nonneg_of_all {u : ℕ → ℝ} (h : ∀ q < N, 0 ≤ u q) : LexNonneg N u := by
  by_cases hz : ∀ q < N, u q = 0
  · exact Or.inl hz
  push Not at hz
  obtain ⟨q,hq,hh⟩ := hz
  let S := (Finset.range N).filter (fun j => u j ≠ 0)
  have hs : S.Nonempty := ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq,hh⟩⟩
  let a := S.max' hs
  obtain ⟨ha,hne⟩ := Finset.mem_filter.mp (show a ∈ S from Finset.max'_mem _ _)
  have hb := Finset.mem_range.mp ha
  refine Or.inr ⟨a,hb,(h _ hb).lt_of_ne hne.symm,?_⟩
  intro k hk hak
  by_contra hx
  exact hak.not_ge (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hx⟩))

def projected (P : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (w : ℝ → D → ℕ → ℝ)
    (x : ℝ) (i : D) (q : ℕ) := P (fun y => w y i q) x

omit [Fintype T] in
theorem project_gap (P' : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (w : ℝ → D → ℕ → ℝ)
    (x : ℝ) (i : D) (p : P) (q : ℕ) :
    P' (fun y => gap R r (w y) i p q) x = gap R r (projected P' w x) i p q := by
  let f j : ℝ → ℝ := if r j = r i then (fun y => w y j q) else 0
  have he : (fun y => gap R r (w y) i p q) =
      r i • ((fun y => w y i q) + (fun y => w y i (q+1))) -
      ∑ j, (R.weight p j:ℝ) • f j := by
    funext y
    simp only [gap,row,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r j = r i <;> simp [sameRate,f,h]
  rw [he,map_sub,map_smul,map_add,map_sum]
  simp only [gap,row,projected,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,
    map_smul,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r j = r i <;> simp [sameRate,f,h]

omit [Fintype T] in
theorem coefficients_of_trials (w : Trials R s t r d N) :
    Nonempty (Coefficients R s t r d N) := by
  obtain ⟨P',kill,nn,pos⟩ := erase_bounded
  have lead (f : ℝ → D → ℕ → ℝ) (hf : ScaleProfile N d f) :
      ∀ᶠ x in largeFilter, ∀ i, Leading N (projected P' f x i) (d i) := by
    rw [eventually_all]
    intro i
    filter_upwards [pos _ (hf.1 i)] with x hx
    refine ⟨w.degree i,hx,?_⟩
    intro q hq h
    exact congrFun (kill _ (hf.2 i q h hq.le)) x
  have upper : ∀ᶠ x in largeFilter, ∀ i, ∀ p ∈ R.nextP (s.val i),
      LexNonneg N (gap R r (projected P' w.u x) i p) := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro p hp
    have hx : ∀ᶠ x in largeFilter, ∀ q ∈ Finset.range N,
        0 ≤ gap R r (projected P' w.u x) i p q := by
      rw [eventually_all_finset]
      intro q hq
      filter_upwards [nn _ (w.above i p hp q (Finset.mem_range.mp hq))] with x hh
      rwa [← project_gap]
    exact hx.mono fun x h => lex_nonneg_of_all fun _ hq => h _ (Finset.mem_range.mpr hq)
  have lower : ∀ᶠ x in largeFilter, ∀ i, ∀ a ∈ R.nextT i, retained R r i (t.val a) →
      LexNonneg N (fun q => -gap R r (projected P' w.v x) i (t.val a) q) := by
    rw [eventually_all]
    intro i
    rw [eventually_all_finset]
    intro a ha
    by_cases ht : retained R r i (t.val a)
    · have hx : ∀ᶠ x in largeFilter, ∀ q ∈ Finset.range N,
          0 ≤ -gap R r (projected P' w.v x) i (t.val a) q := by
        rw [eventually_all_finset]
        intro q hq
        filter_upwards [nn (-(fun y => gap R r (w.v y) i (t.val a) q))
          (w.below i a ha ht q (Finset.mem_range.mp hq))] with x hh
        rwa [map_neg,Pi.neg_apply,project_gap] at hh
      exact hx.mono fun x h _ => lex_nonneg_of_all fun _ hq => h _ (Finset.mem_range.mpr hq)
    exact Eventually.of_forall fun _ h => (ht h).elim
  obtain ⟨x,h₁,h₂,h₃,h₄⟩ := ((lead w.u w.up).and
    ((lead w.v w.lo).and (upper.and lower))).exists
  exact ⟨⟨projected P' w.u x,projected P' w.v x,h₁,h₂,
    fun i => congrFun (kill _ (w.up.2 i N (w.degree i) le_rfl)) x,
    fun i => congrFun (kill _ (w.lo.2 i N (w.degree i) le_rfl)) x,h₃,h₄⟩⟩

end EntropyGames.Growth
