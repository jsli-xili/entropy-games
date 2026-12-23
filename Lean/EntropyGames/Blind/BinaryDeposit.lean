import EntropyGames.Blind.BinaryRate

/-! Boundedness is equivalent to a uniform gap below value one. Every
    individual bit stream has rate two in the deposit construction. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)
variable {d : ℕ} (X : Source P d) (m : Mode)

theorem bit_linear (w : List Bool) :
    sim P X .deposit w P.start ≤ 1+(w.length:ℚ)/4 := by
  obtain ⟨v,hv,hh⟩ := all_bits P X .deposit w
  have h : (v.length:ℚ) ≤ w.length := by exact_mod_cast hv
  exact (hh.trans (deposit_linear P v)).trans (by linarith)

theorem binary_stream (f : ℕ → Bool) :
    Tendsto (streamRoot (binary (compiler P X) .deposit) (gate P X P.start 0) f) atTop (𝓝 2) := by
  have hh (k : ℕ) : 2^k ≤ mass (binary (compiler P X) .deposit) (gate P X P.start 0) (prefixWord f k) ∧
      mass (binary (compiler P X) .deposit) (gate P X P.start 0) (prefixWord f k) ≤
        (1+(k:ℝ))*2^k := by
    have hl : 1 ≤ sim P X .deposit (prefixWord f k) P.start := play_ge _ _ _
    have hu := bit_linear P X (prefixWord f k)
    rw [prefix_length] at hu
    have h := hu.trans (show 1+(k:ℚ)/4 ≤ 1+(k:ℚ) by linarith [Nat.cast_nonneg (α:=ℚ) k])
    rw [sim_norm,prefix_length,le_div_iff₀ (by positivity),one_mul] at hl
    rw [sim_norm,prefix_length,div_le_iff₀ (by positivity)] at h
    unfold mass
    exact ⟨by exact_mod_cast hl,by exact_mod_cast h⟩
  have hp (k : ℕ) (hk : 0 < k) :
      streamRoot (binary (compiler P X) .deposit) (gate P X P.start 0) f k ^ k =
      mass (binary (compiler P X) .deposit) (gate P X P.start 0) (prefixWord f k) :=
    Real.rpow_inv_natCast_pow (mass_pos _ _ _).le hk.ne'
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with k hk
    by_contra! hle
    have hx := pow_lt_pow_left₀ (hle.trans_lt ha)
      (stream_pos (binary (compiler P X) .deposit) (gate P X P.start 0) f k).le hk.ne'
    rw [hp k hk] at hx
    exact hx.not_ge (hh k).1
  intro a ha
  filter_upwards [eventually_gt_atTop 0,root_linear ha] with k hk h
  by_contra! hle
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ a) hle k
  rw [hp k hk] at hx
  exact h.not_ge (hx.trans (hh k).2)


variable [Fintype A]

theorem binary_bounded :
    Bounded (binary (compiler P X) .deposit) (gate P X P.start 0) ↔ ¬ ValueOne P := by
  rw [← bounded_reduction,bounded_words,bounded_words]
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    intro v
    obtain ⟨w,_,h⟩ := write_word P X .deposit v
    have he : sim P X .deposit w P.start = normCount P .deposit v := h P.start
    have hv : normCount P .deposit v ≤ c := by
      rw [← he,sim_norm,div_le_iff₀ (by positivity)]
      exact hc w
    rw [norm_eq,div_le_iff₀ (by positivity)] at hv
    exact hv
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  intro w
  obtain ⟨v,_,hh⟩ := all_bits P X .deposit w
  have hv : normCount P .deposit v ≤ c := by
    rw [norm_eq,div_le_iff₀ (by positivity)]
    exact hc v
  have hw := hh.trans hv
  rw [sim_norm,div_le_iff₀ (by positivity)] at hw
  exact hw

theorem binary_periodic (h : ∀ w, accept P w < 1) (f : ℕ → Bool)
    (hf : EventuallyPeriodic f) :
    ∃ C : ℚ, ∀ k, total (binary (compiler P X) .deposit) (gate P X P.start 0)
      (prefixWord f k) ≤ C*2^k := by
  obtain ⟨C,hC⟩ := deposit_periodic P h _ (chunks_periodic P X f hf)
  refine ⟨C,?_⟩
  intro k
  have hh := (all_prefixes P X .deposit f k).trans (hC _)
  rwa [sim_norm,prefix_length,div_le_iff₀ (by positivity)] at hh

end EntropyGames.Blind
