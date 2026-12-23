import EntropyGames.Blind.Approximation

/-! Fixed-state decision problems in the exact conventions of the manuscript. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
variable (G : Arena Q A)

def Bounded (i : Q) := ∃ c : ℝ, ∀ k : ℕ, 1 ≤ k → H G i k / 2^k ≤ c

def Strict (i : Q) := 2 < rate G i

def wordOK (i : Q) (c : ℕ) (w : List A) : Prop := total G i w ≤ (c:ℚ)*2^w.length

instance (i : Q) (c : ℕ) (w : List A) : Decidable (wordOK G i c w) := by
  unfold wordOK
  infer_instance

theorem bounded_words (i : Q) : Bounded G i ↔ ∃ c : ℕ, ∀ w, wordOK G i c w := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨c,hc⟩ := exists_nat_gt (max 1 C)
    refine ⟨c,?_⟩
    intro w
    have hh : mass G i w ≤ (c:ℝ)*2^w.length := by
      cases w with
      | nil => simpa using (max_lt_iff.mp hc).1.le
      | cons a w =>
        have he := (hC (a::w).length (by simp)).trans (max_lt_iff.mp hc).2.le
        exact (le_H G i _).trans ((div_le_iff₀ (by positivity)).mp he)
    unfold mass at hh
    unfold wordOK
    exact_mod_cast hh
  rintro ⟨c,hc⟩
  refine ⟨c,?_⟩
  intro k _
  obtain ⟨w,hw,he⟩ := H_word G i k
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← he,← hw]
  unfold mass
  have hh := hc w
  unfold wordOK at hh
  exact_mod_cast hh

omit [Nonempty A] in
theorem strict_words (i : Q) : Strict G i ↔ ∃ e, lowOK G i 2 e := by
  simpa [Strict] using (low_exact G i 2 (by norm_num)).symm

theorem analytic_conclusions (i : Q) :
    Tendsto (fun k : ℕ => (best G i k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 (rate G i)) ∧
    (Strict G i ↔ ∃ f : ℕ → A, EventuallyPeriodic f ∧
      2 < limsup (streamRoot G i f) atTop) ∧
    (Strict G i ↔ ∃ f : ℕ → A, 2 < limsup (streamRoot G i f) atTop) ∧
    (Strict G i ↔ ∃ j : Q, ∃ p u : List A,
      0 < product G p i j ∧ 0 < u.length ∧ (2:ℚ)^u.length < product G u j j) ∧
    (Bounded G i ↔ ∃ c : ℕ, ∀ w : List A, total G i w ≤ (c:ℚ)*2^w.length) := by
  refine ⟨rate_limit G i, rate_stream_iff G i (by norm_num),
    (any_stream_iff G i (by norm_num)).symm,?_,bounded_words G i⟩
  rw [strict_words]
  constructor
  · rintro ⟨⟨j,p,u⟩,h⟩
    exact ⟨j,p,u,h⟩
  rintro ⟨j,p,u,h⟩
  exact ⟨(j,p,u),h⟩

end EntropyGames.Blind
