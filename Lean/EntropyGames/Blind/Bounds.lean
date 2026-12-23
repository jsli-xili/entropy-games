import EntropyGames.Blind.Envelope
import EntropyGames.Blind.Streams

/-! The two strict cuts of the growth rate have finite witnesses. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A]
variable (G : Arena Q A)

variable {i : Q} {b r : ℝ}

theorem block_bound (hb : 0 < b) (hu : Upper G i b) : Envelope G i b := by
  obtain ⟨k,hk,h⟩ := hu
  obtain ⟨_,u,_,up,hh⟩ := elementary_bounds G
  have up' : 0 < u := by linarith
  let C := (max 1 (u/b))^k
  have hc : 1 ≤ C := one_le_pow₀ (le_max_left _ _)
  have cp : 0 < C := by linarith
  suffices ∀ n : ℕ, ∀ j, Via G i j → ∀ w : List A, w.length = n → mass G j w ≤ C*b^n from
    ⟨C,hc,fun w => this _ i (via_self G i) w rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro j hj w hn
    by_cases hnk : n < k
    · refine (hh w j).2.trans ?_
      rw [hn,← div_le_iff₀ (pow_pos hb _),← div_pow]
      exact (pow_le_pow_left₀ (by positivity) (le_max_right 1 (u/b)) n).trans
        (pow_le_pow_right₀ (le_max_left _ _) hnk.le)
    let p := w.take k
    let v := w.drop k
    have hp : p.length = k := by simp [p,hn,Nat.min_eq_left (by omega : k ≤ n)]
    have hv : v.length = n-k := by simp [v,hn]
    have he : w = p++v := (List.take_append_drop _ _).symm
    rw [he,mass_append]
    calc
      _ ≤ ∑ l, entry G p j l * (C*b^(n-k)) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : Via G j l
        · exact mul_le_mul_of_nonneg_left
            (ih (n-k) (by omega) l (via_trans G hj hl) v hv) (entry_nn G _ _ _)
        simp [zero_of_not_via G hl]
      _ = mass G j p * (C*b^(n-k)) := by rw [mass_sum,Finset.sum_mul]
      _ ≤ b^k * (C*b^(n-k)) := mul_le_mul_of_nonneg_right (h j hj p hp).le (by positivity)
      _ = C*b^n := by rw [mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega : k ≤ n)]

def cuts (i : Q) := {b : ℝ | 0 < b ∧ Upper G i b}
noncomputable def rate (i : Q) := sInf (cuts G i)

theorem cuts_nonempty (i : Q) : (cuts G i).Nonempty := by
  obtain ⟨M,hM,hm⟩ := one_step_bound G
  refine ⟨M+1,by linarith,1,by decide,?_⟩
  intro j _ w hw
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hw
  rw [pow_one]
  linarith [hm a j]

omit [Fintype A] in
theorem rate_le_upper (hb : 0 < b) (hu : Upper G i b) : rate G i ≤ b :=
  csInf_le ⟨0,fun _ h => h.1.le⟩ (show b ∈ cuts G i from ⟨hb,hu⟩)

theorem exists_cut (h : rate G i < b) : ∃ r, (0 < r ∧ Upper G i r) ∧ r < b :=
  exists_lt_of_csInf_lt (cuts_nonempty G i) h

variable [Nonempty A]

theorem rate_pos (i : Q) : 0 < rate G i := by
  obtain ⟨a,_,ha,_,hh⟩ := elementary_bounds G
  refine ha.trans_le (le_csInf (cuts_nonempty G i) ?_)
  rintro x ⟨hx,k,hk,h⟩
  let w := List.replicate k (Classical.arbitrary A)
  have hw : w.length = k := by simp [w]
  have hs := (hh w i).1
  rw [hw] at hs
  by_contra! hlt
  exact (h i (via_self G i) w hw).not_ge ((pow_le_pow_left₀ hx.le hlt.le k).trans hs)

theorem upper_iff (hb : 0 < b) : Upper G i b ↔ rate G i < b := by
  classical
  constructor
  · rintro ⟨k,hk,h⟩
    obtain ⟨j,hj,hmax⟩ := (domain G i).exists_max_image (fun j => H G j k)
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,via_self G i⟩⟩
    obtain ⟨w,hw,hj'⟩ := H_word G j k
    have hlt := h j (Finset.mem_filter.mp hj).2 w hw
    rw [hj',← root_pow G j hk] at hlt
    have hr : root G j k < b := by
      by_contra! he
      exact hlt.not_ge (pow_le_pow_left₀ hb.le he k)
    obtain ⟨s,hs,hb'⟩ := exists_between hr
    refine lt_of_le_of_lt (rate_le_upper G ((root_pos G j k).trans hs) ⟨k,hk,?_⟩) hb'
    intro l hl v hv
    have he := le_H G l v
    rw [hv] at he
    refine (he.trans (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hl⟩))).trans_lt ?_
    rw [← root_pow G j hk]
    exact pow_lt_pow_left₀ hs (root_pos G j k).le hk.ne'
  · intro h
    obtain ⟨r,⟨hr,k,hk,hh⟩,hlt⟩ := exists_cut G h
    exact ⟨k,hk,fun j hj w hw => (hh j hj w hw).trans_le (pow_le_pow_left₀ hr.le hlt.le k)⟩

omit [Nonempty A] in
theorem witness_le (hb : 0 < b) (hw : Witness G i b) : b ≤ rate G i := by
  by_contra! hl
  obtain ⟨r,⟨hr,hu⟩,hlt⟩ := exists_cut G hl
  obtain ⟨C,_,hC⟩ := block_bound G hr hu
  obtain ⟨f,_,c,hc,hf⟩ := witness_stream G hb hw
  obtain ⟨k,h₁,h₂⟩ := (hf.and (eventual_compare (C := C) hr.le hlt hc)).exists
  have h₃ := hC (prefixWord f k)
  rw [prefix_length] at h₃
  exact h₂.not_ge (h₁.trans h₃)

omit [Nonempty A] in
theorem witness_iff (hb : 0 < b) : Witness G i b ↔ b < rate G i := by
  constructor
  · rintro ⟨j,hj,w,hw,h⟩
    let u := (entry G w j j)^((w.length:ℝ)⁻¹)
    have he : u^w.length = entry G w j j :=
      Real.rpow_inv_natCast_pow (entry_nn G _ _ _) hw.ne'
    have hlt : b < u := by
      by_contra! hh
      have hp : 0 ≤ u := Real.rpow_nonneg (entry_nn G _ _ _) _
      exact h.not_ge (he ▸ pow_le_pow_left₀ hp hh w.length)
    obtain ⟨s,hs,hu⟩ := exists_between hlt
    exact hs.trans_le (witness_le G (hb.trans hs)
      ⟨j,hj,w,hw,(pow_lt_pow_left₀ hu (hb.trans hs).le hw.ne').trans_eq he⟩)
  · intro hh
    by_contra hw
    obtain ⟨s,hs,hr⟩ := exists_between hh
    exact hr.not_ge (rate_le_upper G (hb.trans hs) (upper_of_gap G i hb hs hw))

end EntropyGames.Blind
