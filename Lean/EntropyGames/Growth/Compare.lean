import EntropyGames.Growth.Histories

/-! Shift the comparison sequences to remove their finite exceptional prefixes.
    Both constants are uniform in the state, horizon and opponent. -/
namespace EntropyGames.Growth
open FullHistory
set_option autoImplicit false
variable {D T P : Type} [Fintype D] [Fintype P]
variable {R : RatGame D T P}

private theorem bounded (f : D → ℝ) : ∃ A : ℝ, 0 < A ∧ ∀ i, f i ≤ A := by
  obtain ⟨a,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 a, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun i => (h (Set.mem_range_self i)).trans (le_max_right _ _)⟩

private theorem norm_start (g : D → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ A : ℝ, 0 < A ∧ ∀ i, 1 ≤ A * g i := by
  obtain ⟨A,hA,h⟩ := bounded (fun i => 1 / g i)
  exact ⟨A,hA,fun i => (div_le_iff₀ (hg i)).mp (h i)⟩

private theorem profile_shift (r : D → ℝ) (d : D → ℕ) (hr : ∀ i, 0 < r i) (N : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k ≥ 1, ∀ i,
      a * profile r d k i ≤ profile r d (N+k) i ∧
      profile r d (N+k) i ≤ b * profile r d k i := by
  obtain ⟨A,hA,ha⟩ := norm_start (fun i => r i ^ N) (fun i => pow_pos (hr i) _)
  obtain ⟨B,hB,hb⟩ := bounded (fun i => ((N : ℝ) + 1)^d i * r i^N)
  refine ⟨1/A,B,by positivity,hB,?_⟩
  intro k hk i
  have hn : 0 ≤ (N : ℝ) := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hri := hr i
  have ha' : 1/A ≤ r i^N := (div_le_iff₀ hA).mpr (by rw [mul_comm]; exact ha i)
  unfold profile
  push_cast
  rw [pow_add (r i)]
  constructor
  · calc
      _ ≤ (r i)^N * ((k : ℝ)^d i * r i^k) :=
        mul_le_mul_of_nonneg_right ha' (by positivity)
      _ = (k : ℝ)^d i * (r i^N * r i^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
  · have hs : (N : ℝ) + k ≤ (N + 1 : ℝ) * k := by nlinarith
    calc
      _ ≤ (((N : ℝ) + 1) * k)^d i * (r i ^ N * r i ^ k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
      _ = ((N + 1 : ℝ)^d i * r i^N) * ((k : ℝ)^d i * r i^k) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hb i) (by positivity)

/-- A certificate consists of two positive comparison sequences on a tail.
    Its inequalities are local in the chosen row and independent of the history. -/
structure TailComparison (R : RatGame D T P)
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy)
    (r : D → ℝ) (d : D → ℕ) where
  start : ℕ
  upper : ℕ → D → ℝ
  lower : ℕ → D → ℝ
  H : ℝ
  η : ℝ
  B : ℝ
  hH : 0 ≤ H
  hη : 0 ≤ η
  he : η < 1
  hB : 0 < B
  upper_step : Above R s upper start H η
  lower_step : Below R t lower start
  upper_size : ∀ k ≥ start, ∀ i, 0 < upper k i ∧ upper k i ≤ B * profile r d k i
  lower_size : ∀ k ≥ start, ∀ i, profile r d k i ≤ B * lower k i

theorem uniform_of_tail {s : R.toIntGame.DespotPolicy} {t : R.toIntGame.TribunePolicy}
    {r : D → ℝ} {d : D → ℕ} (hr : ∀ i, 0 < r i) (w : TailComparison R s t r d) :
    UniformOrder R s t r d := by
  let N := w.start
  let U := fun k => w.upper (N + k)
  let L := fun k => w.lower (N + k)
  let H := w.H * w.η^N
  have hH : 0 ≤ H := mul_nonneg w.hH (pow_nonneg w.hη _)
  have hu : Above R s U 0 H w.η := by
    intro k _ i p hp
    have h := w.upper_step (N+k) (Nat.le_add_right N k) i p hp
    rw [pow_add,← mul_assoc, Nat.add_assoc] at h
    exact h
  have hl : Below R t L 0 := by
    intro k _ i j hj
    exact w.lower_step (N+k) (Nat.le_add_right N k) i j hj
  have pos : ∀ k i, 0 < U k i := fun k i =>
    (w.upper_size (N+k) (Nat.le_add_right N k) i).1
  obtain ⟨A,hA,hAu⟩ := norm_start (U 0) (pos 0)
  obtain ⟨F,hF,hFl⟩ := bounded (L 0)
  obtain ⟨a,b,ha,hb,hshift⟩ := profile_shift r d hr N
  have hbase : ∀ τ past i, weight R (minPos R s) τ 0 past i ≤ (A * budget H w.η 0) * U 0 i := by
    intro τ past i
    simpa [weight,budget] using hAu i
  have lbase : ∀ σ past i, (1/F) * L 0 i ≤ weight R σ (maxPos R t) 0 past i := by
    intro σ past i
    rw [weight,div_mul_eq_mul_div,one_mul,div_le_iff₀ hF,one_mul]
    exact hFl i
  let E := Real.exp (H * (1-w.η)⁻¹)
  let c := a / (w.B * F)
  let C := A * E * w.B * b
  have hB := w.hB
  refine ⟨c,max c C,div_pos ha (mul_pos hB hF),le_max_left _ _,?_⟩
  intro i k hk
  have hp : 0 ≤ profile r d k i := mul_nonneg (by positivity) (pow_nonneg (hr i).le _)
  obtain ⟨hlo,hup⟩ := hshift k hk i
  constructor
  · intro τ
    have hU : U k i ≤ w.B * (b * profile r d k i) :=
      (w.upper_size (N+k) (Nat.le_add_right N k) i).2.trans (mul_le_mul_of_nonneg_left hup hB.le)
    refine (upper_tree hu hA.le (fun j _ l => (pos j l).le) hbase k (Nat.zero_le _) τ [] i).trans ?_
    have hE : 0 ≤ E := (Real.exp_pos _).le
    calc
      _ ≤ (A * E) * U k i := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (budget_le hH w.hη w.he _) hA.le) (pos k i).le
      _ ≤ (A * E) * (w.B * (b * profile r d k i)) :=
        mul_le_mul_of_nonneg_left hU (mul_nonneg hA.le hE)
      _ = C * profile r d k i := by unfold C; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp
  · intro σ
    refine le_trans ?_ (lower_tree hl (by positivity) lbase k (Nat.zero_le _) σ [] i)
    have hL : a * profile r d k i ≤ w.B * L k i :=
      hlo.trans (w.lower_size (N+k) (Nat.le_add_right N k) i)
    unfold c
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) hF]
    calc
      _ ≤ w.B * L k i * F := mul_le_mul_of_nonneg_right hL hF.le
      _ = _ := by ring

end EntropyGames.Growth
