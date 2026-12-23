import EntropyGames.Blind.Blocks

/-! The strict reduction and the growth rate of every stream in deposit mode. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

theorem strict_cycle (w : List A) :
    product (resetGame P .amplify) (w.map some ++ [none]) (some P.start) (some P.start) /
      2^(w.map some ++ [none]).length = 5/4 * accept P w := by
  let g : Option Q → ℚ := fun i => if i = some P.start then 1 else 0
  have h := segment P .amplify g P.start w []
  rw [V_nil] at h
  simp only [show g none = 0 by simp [g],show g (some P.start) = 1 by simp [g],
    gain,surplus] at h
  simp [V,g,accept,mul_ite] at h ⊢
  linarith

theorem root_linear {a : ℝ} (ha : 2 < a) :
    ∀ᶠ k : ℕ in atTop, (1+(k:ℝ))*2^k < a^k := by
  have hp : 0 < a := by linarith
  have h₁ : 0 ≤ 2/a := by positivity
  have h₂ : 2/a < 1 := (div_lt_one hp).mpr ha
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one h₁ h₂).add
    (tendsto_pow_const_mul_const_pow_of_lt_one 1 h₁ h₂)
  rw [add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with k hk
  change (2/a)^k + (k:ℝ)^1 * (2/a)^k < 1 at hk
  rw [pow_one,div_pow] at hk
  have h : (1+(k:ℝ))*(2^k/a^k) < 1 := by linarith
  rwa [← mul_div_assoc,div_lt_one (pow_pos hp k)] at h

theorem normalized_stream {m : Mode}
    (hu : ∀ w : List (Option A), normCount P m w ≤ 1 + (w.length:ℚ)) (f : ℕ → Option A) :
    Tendsto (streamRoot (resetGame P m) (some P.start) f) atTop (𝓝 2) := by
  have hh (k : ℕ) : 2^k ≤ mass (resetGame P m) (some P.start) (prefixWord f k) ∧
      mass (resetGame P m) (some P.start) (prefixWord f k) ≤ (1+(k:ℝ))*2^k := by
    have hl := norm_lower P m (prefixWord f k)
    have h := hu (prefixWord f k)
    rw [norm_eq,prefix_length,le_div_iff₀ (by positivity),one_mul] at hl
    rw [norm_eq,prefix_length,div_le_iff₀ (by positivity)] at h
    unfold mass
    exact ⟨by exact_mod_cast hl,by exact_mod_cast h⟩
  have hp (k : ℕ) (hk : 0 < k) :
      streamRoot (resetGame P m) (some P.start) f k ^ k =
      mass (resetGame P m) (some P.start) (prefixWord f k) :=
    Real.rpow_inv_natCast_pow (mass_pos _ _ _).le hk.ne'
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop 0] with k hk
    by_contra! hle
    have hx := pow_lt_pow_left₀ (hle.trans_lt ha)
      (stream_pos (resetGame P m) (some P.start) f k).le hk.ne'
    rw [hp k hk] at hx
    exact hx.not_ge (hh k).1
  intro a ha
  filter_upwards [eventually_gt_atTop 0,root_linear ha] with k hk h
  by_contra! hle
  have hx := pow_le_pow_left₀ (by linarith : 0 ≤ a) hle k
  rw [hp k hk] at hx
  exact h.not_ge (hx.trans (hh k).2)

theorem deposit_rate (f : ℕ → Option A) :
    Tendsto (streamRoot (resetGame P .deposit) (some P.start) f) atTop (𝓝 2) :=
  normalized_stream P (fun w => (deposit_linear P w).trans
    (by linarith [Nat.cast_nonneg (α:=ℚ) w.length])) f

variable [Fintype A]

theorem strict_reduction :
    Strict (resetGame P .amplify) (some P.start) ↔ ∃ w, 4/5 < accept P w := by
  constructor
  · intro h
    by_contra! hq
    obtain ⟨f,hf⟩ :=
      (any_stream_iff (resetGame P .amplify) (some P.start) (by norm_num : (0:ℝ) < 2)).mpr h
    rw [(normalized_stream P (amplify_linear P hq) f).limsup_eq] at hf
    exact (lt_irrefl _ hf)
  rintro ⟨w,hw⟩
  rw [strict_words]
  let u := w.map some ++ [none]
  have h : (1:ℚ) < 5/4 * accept P w := by linarith
  rw [← strict_cycle P w,lt_div_iff₀ (by positivity),one_mul] at h
  refine ⟨(some P.start,[],u),?_,?_,h⟩
  · simp [product]
  · simp [u]

end EntropyGames.Blind
