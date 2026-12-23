import EntropyGames.Blind.Exit
import EntropyGames.Blind.Horizon

/-! When no loop beats b, every larger base gives an exponential envelope. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]
variable (G : Arena Q A)

open scoped Classical
variable {b r : ℝ}

noncomputable def domain (i : Q) := Finset.univ.filter (Via G i)

omit [Fintype A] in
theorem smaller {i j : Q} (ij : Via G i j) (ji : ¬Via G j i) :
    (domain G j).card < (domain G i).card := by
  apply Finset.card_lt_card
  unfold domain
  constructor
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      via_trans G ij (Finset.mem_filter.mp hk).2⟩
  intro h
  exact ji (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
    ⟨Finset.mem_univ i,via_self G i⟩))).2

omit [Fintype A] in
theorem no_witness_descend {i j : Q} (hw : ¬Witness G i b) (ij : Via G i j) :
    ¬Witness G j b := by
  rintro ⟨k,jk,hk⟩
  exact hw ⟨k,via_trans G ij jk,hk⟩

def Envelope (i : Q) (r : ℝ) : Prop := ∃ C : ℝ, 1 ≤ C ∧
  ∀ w, mass G i w ≤ C*r^w.length

theorem extend_envelope (i : Q) (hb : 0 < b) (hr : b < r) (hw : ¬Witness G i b)
    (prev : ∀ j, Via G i j → ¬Via G j i → Envelope G j r) : Envelope G i r := by
  have rp := hb.trans hr
  obtain ⟨M,hM,hm⟩ := one_step_bound G
  obtain ⟨K,hK,hk⟩ := inside_bound G i hb hw
  have ex (j : Q) : ∃ c : ℝ, Via G i j → ¬Via G j i → ∀ w,
      mass G j w ≤ c*r^w.length := by
    by_cases h : Via G i j ∧ ¬Via G j i
    · obtain ⟨c,_,hc⟩ := prev j h.1 h.2
      exact ⟨c,fun _ _ => hc⟩
    exact ⟨1,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  obtain ⟨C,hC,hc⟩ := uniform_constant ex (by
    intro j c d hcd hh hi hj w
    exact (hh hi hj w).trans (mul_le_mul_of_nonneg_right hcd (pow_pos rp _).le))
  let D := max (max 1 K) (K*M*C/(r-b))
  have hD : 1 ≤ D := (le_max_left _ _).trans (le_max_left _ _)
  have hDK : K ≤ D := (le_max_right _ _).trans (le_max_left _ _)
  have hgap : K*M*C ≤ D*(r-b) := (div_le_iff₀ (sub_pos.mpr hr)).mp (le_max_right _ _)
  have bd (w p : List A) : inside G i p w ≤ D*b^p.length*r^w.length := by
    induction w generalizing p with
    | nil =>
      simp only [List.length_nil,pow_zero,mul_one]
      exact (hk p).trans (mul_le_mul_of_nonneg_right hDK (pow_pos hb _).le)
    | cons a w ih =>
      have Cp : 0 ≤ C := by linarith
      have Mp : 0 ≤ M := by linarith
      have hx := inside_step G i p w a (mul_nonneg Cp (pow_pos rp _).le)
        (hm a) (fun j hi hj => hc j hi hj w)
      refine hx.trans ((add_le_add (ih (p++[a]))
        (mul_le_mul_of_nonneg_right (hk p) (by positivity))).trans ?_)
      simp only [List.length_cons,List.length_append,List.length_nil,Nat.zero_add,pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hgap
        (mul_pos (pow_pos hb p.length) (pow_pos rp w.length)).le]
  exact ⟨D,hD,fun w => by simpa using bd w []⟩

theorem envelope (i : Q) (hb : 0 < b) (hr : b < r) (hw : ¬Witness G i b) : Envelope G i r := by
  suffices aux : ∀ n : ℕ, ∀ j, (domain G j).card ≤ n → ¬Witness G j b → Envelope G j r from
    aux _ i le_rfl hw
  intro n
  induction n with
  | zero =>
    intro j hj _
    have hmem : j ∈ domain G j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, via_self G _⟩
    have h := Finset.card_pos.mpr ⟨_,hmem⟩
    omega
  | succ n ih =>
    intro j hj hn
    refine extend_envelope G j hb hr hn ?_
    intro k hjk hkj
    have hlt := smaller G hjk hkj
    exact ih k (by omega) (no_witness_descend G hn hjk)

omit [Fintype A] in
theorem eventual_compare {s u C D : ℝ} (hs : 0 ≤ s) (hu : s < u) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, C*s^k < D*u^k := by
  have hp := hs.trans_lt hu
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hp.le)
    ((div_lt_one hp).mpr hu)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hD)] with k hk
  change C*(s/u)^k < D at hk
  rwa [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hp k)] at hk

theorem upper_of_gap (i : Q) (hb : 0 < b) (hr : b < r) (hw : ¬Witness G i b) :
    Upper G i r := by
  obtain ⟨s,hbs,hsr⟩ := exists_between hr
  have hh : ∀ᶠ k : ℕ in atTop, ∀ j, Via G i j → ∀ w : List A, w.length = k →
      mass G j w < r^k := by
    rw [eventually_all]
    intro j
    by_cases hij : Via G i j
    · obtain ⟨C,_,hC⟩ := envelope G j hb hbs (no_witness_descend G hw hij)
      filter_upwards [eventual_compare (C:=C) (hb.trans hbs).le hsr zero_lt_one]
        with k hk _ w he
      rw [one_mul] at hk
      exact (hC w).trans_lt (by rw [he];exact hk)
    exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨k,hk,hh'⟩ := ((eventually_gt_atTop 0).and hh).exists
  exact ⟨k,hk,hh'⟩

end EntropyGames.Blind
