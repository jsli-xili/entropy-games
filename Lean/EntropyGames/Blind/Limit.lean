import EntropyGames.Blind.Bounds

/-! The actual limit exists. A single ultimately periodic stream suffices for every strict test. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
variable (G : Arena Q A)

noncomputable def streamRoot (i : Q) (f : ℕ → A) (k : ℕ) :=
  mass G i (prefixWord f k) ^ ((k:ℝ)⁻¹)

omit [Fintype A] [Nonempty A] in
theorem stream_pos (i : Q) (f : ℕ → A) (k : ℕ) : 0 < streamRoot G i f k :=
  Real.rpow_pos_of_pos (mass_pos G _ _) _

theorem stream_le (i : Q) (f : ℕ → A) (k : ℕ) : streamRoot G i f k ≤ root G i k := by
  have h := le_H G i (prefixWord f k)
  rw [prefix_length] at h
  exact Real.rpow_le_rpow (mass_pos _ _ _).le h (by positivity)

omit [Nonempty A] in
theorem stream_lower (i : Q) {a : ℝ} (ha : 0 < a) (hr : a < rate G i) :
    ∃ f : ℕ → A, EventuallyPeriodic f ∧ ∀ᶠ k in atTop, a < streamRoot G i f k := by
  obtain ⟨b,hab,hb⟩ := exists_between hr
  have hb' := ha.trans hab
  obtain ⟨f,hp,c,hc,h⟩ := witness_stream G hb' ((witness_iff G hb').mpr hb)
  refine ⟨f,hp,?_⟩
  filter_upwards [h,eventual_compare (C:=1) ha.le hab hc,eventually_gt_atTop 0] with k h₁ h₂ hk
  rw [one_mul] at h₂
  by_contra! he
  have hi := pow_le_pow_left₀ (stream_pos G _ _ _).le he k
  unfold streamRoot at hi
  rw [Real.rpow_inv_natCast_pow (mass_pos _ _ _).le hk.ne'] at hi
  exact h₂.not_ge (h₁.trans hi)

theorem rate_limit (i : Q) : Tendsto (root G i) atTop (𝓝 (rate G i)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hp : 0 < a
    · obtain ⟨f,_,h⟩ := stream_lower G i hp ha
      exact h.mono fun k hk => hk.trans_le (stream_le G i f k)
    exact Eventually.of_forall fun k => (not_lt.mp hp).trans_lt (root_pos G i k)
  · intro b hb
    obtain ⟨a,⟨ha,hu⟩,hab⟩ := exists_cut G hb
    obtain ⟨C,_,hC⟩ := block_bound G ha hu
    filter_upwards [eventual_compare (C:=C) ha.le hab zero_lt_one,
      eventually_gt_atTop 0] with k hk hp
    rw [one_mul] at hk
    obtain ⟨w,he,hw⟩ := H_word G i k
    have hh := hC w
    rw [hw,he] at hh
    by_contra! hle
    have h₁ := pow_le_pow_left₀ (ha.trans hab).le hle k
    rw [root_pow G i hp] at h₁
    exact hk.not_ge (h₁.trans hh)

theorem stream_limsup_le (i : Q) (f : ℕ → A) : limsup (streamRoot G i f) atTop ≤ rate G i := by
  have h := rate_limit G i
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (fun k => (stream_pos G i f k).le))
  filter_upwards [h.eventually (gt_mem_nhds hb)] with k hk
  exact (stream_le G i f k).trans (le_of_lt hk)

theorem rate_stream_iff (i : Q) {b : ℝ} (hb : 0 < b) : b < rate G i ↔
    ∃ f : ℕ → A, EventuallyPeriodic f ∧ b < limsup (streamRoot G i f) atTop := by
  constructor
  · intro h
    obtain ⟨a,hba,ha⟩ := exists_between h
    obtain ⟨f,hf,h⟩ := stream_lower G i (hb.trans hba) ha
    have bu : IsBoundedUnder (· ≤ ·) atTop (streamRoot G i f) := by
      apply isBoundedUnder_of_eventually_le (a:=rate G i+1)
      filter_upwards [(rate_limit G i).eventually
        (gt_mem_nhds (show rate G i < rate G i + 1 by linarith))] with k hk
      exact (stream_le G i f k).trans (le_of_lt hk)
    refine ⟨f,hf,hba.trans_le (le_limsup_of_le bu ?_)⟩
    intro r hr
    obtain ⟨k,hk,hk'⟩ := (h.and hr).exists
    exact hk.le.trans hk'
  · rintro ⟨f,_,h⟩
    exact h.trans_le (stream_limsup_le G i f)

theorem any_stream_iff (i : Q) {b : ℝ} (hb : 0 < b) :
    (∃ f : ℕ → A, b < limsup (streamRoot G i f) atTop) ↔ b < rate G i := by
  constructor
  · rintro ⟨f,hf⟩
    exact hf.trans_le (stream_limsup_le G i f)
  intro h
  obtain ⟨f,_,hf⟩ := (rate_stream_iff G i hb).mp h
  exact ⟨f,hf⟩

end EntropyGames.Blind
