import EntropyGames.Blind.Reset

/-! Numerical part of the automata appendix. Inputs here are lists of
    already parsed pairs of unary field lengths, including offsets.
    The predicate allowed represents syntactically valid records. -/
namespace AppendixTrials
set_option autoImplicit false
open Filter
open scoped Topology

abbrev Record := ℕ × List (ℕ × ℕ)

noncomputable def charge (n : ℕ) : ℝ := 1 / 2^n
noncomputable def factor (u v : ℕ) :=
  (charge u ^ 2 + charge v ^ 2) / (2 * charge u * charge v)
def exactFields (l : List (ℕ × ℕ)) := ∀ p ∈ l, p.1 = p.2
noncomputable def penalty (l : List (ℕ × ℕ)) := (l.map fun p => factor p.1 p.2).prod

theorem positive (n : ℕ) : 0 < charge n := by unfold charge;positivity

theorem decay {u v : ℕ} (h : u < v) : 2 * charge v ≤ charge u := by
  have hpow : (2:ℝ)^(u+1) ≤ 2^v := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at hpow
  unfold charge
  field_simp
  linarith

theorem off_diagonal {u v : ℕ} (h : u < v) : 5/4 ≤ factor u v := by
  have h₁ := decay h
  have h₂ := positive v
  unfold factor
  rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) (positive u)) (positive v))]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
    (show 0 ≤ 2*charge u-charge v by linarith)]

theorem local_gap (u v : ℕ) : (u = v ∧ factor u v = 1) ∨ 5/4 ≤ factor u v := by
  rcases lt_trichotomy u v with h|rfl|h
  · exact .inr (off_diagonal h)
  · refine .inl ⟨rfl,?_⟩
    unfold factor
    have he := positive u
    field_simp
    ring
  · right
    rw [show factor u v = factor v u by unfold factor; rw [add_comm]; ring]
    exact off_diagonal h

theorem record_gap (l : List (ℕ × ℕ)) :
    (exactFields l ∧ penalty l = 1) ∨ (¬ exactFields l ∧ 5/4 ≤ penalty l) := by
  induction l with
  | nil => exact .inl ⟨by simp [exactFields],by simp [penalty]⟩
  | cons p l ih =>
    rw [show exactFields (p::l) ↔ p.1 = p.2 ∧ exactFields l by simp [exactFields],
        show penalty (p::l) = factor p.1 p.2 * penalty l by simp [penalty]]
    by_cases hp : p.1 = p.2
    · have h₁ : factor p.1 p.2 = 1 := by
        rw [hp]
        have h := positive p.2
        unfold factor
        field_simp
        ring
      rw [h₁]; simpa [hp] using ih
    · have h₁ := (local_gap p.1 p.2).resolve_left (fun hh => hp hh.1)
      have h₂ : 1 ≤ penalty l := by rcases ih with ih|ih <;> linarith [ih.2]
      exact .inr ⟨fun he => hp he.1,h₁.trans (le_mul_of_one_le_right (by linarith) h₂)⟩

theorem strict_trial (l : List (ℕ × ℕ)) :
    4/5 < 9 / (9 + 2 * penalty l) ↔ exactFields l := by
  rcases record_gap l with h|h
  · rw [h.2];norm_num [h.1]
  · rw [lt_div_iff₀ (by linarith [h.2])]
    exact iff_of_false (by linarith [h.2]) h.1

noncomputable def cost (t : List Record) := (t.map fun r => charge r.1).sum
noncomputable def errors (t : List Record) := (t.map fun r => penalty r.2).prod
noncomputable def probability (t : List Record) := (t.length:ℝ) / (t.length + cost t + errors t)

theorem errors_ge (t : List Record) : 1 ≤ errors t := by
  induction t with
  | nil => simp [errors]
  | cons r t ih =>
    rw [show errors (r::t) = penalty r.2 * errors t by simp [errors]]
    refine one_le_mul_of_one_le_of_one_le ?_ ih
    rcases record_gap r.2 with h|h <;> linarith [h.2]

variable (allowed : Record → Prop)

theorem bounded_cost (N : ℕ)
    (hb : ∀ r, allowed r → exactFields r.2 → r.1 ≤ N)
    (t : List Record) (ht : ∀ r ∈ t, allowed r) :
    t.length * min (charge N) (1/4) + 1 ≤ cost t + errors t := by
  induction t with
  | nil => simp [cost,errors]
  | cons r t ih =>
    specialize ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons,show cost (r::t) = charge r.1 + cost t by simp [cost],
        show errors (r::t) = penalty r.2 * errors t by simp [errors]]
    push_cast
    rcases record_gap r.2 with h|h
    · have hn := hb r (ht r (by simp)) h.1
      have hle : charge N ≤ charge r.1 := by
        exact one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^r.1)
          (pow_le_pow_right₀ (by norm_num) hn)
      rw [h.2]
      linarith [min_le_left (charge N) (1/4)]
    · have hm := mul_le_mul_of_nonneg_right h.2 (show 0 ≤ errors t by linarith [errors_ge t])
      linarith [positive r.1,errors_ge t,min_le_right (charge N) (1/4)]

theorem repeat_trial (r : Record) (hr : exactFields r.2) (k : ℕ) :
    probability (List.replicate k r) = (k:ℝ)/(k+k*charge r.1+1) := by
  have h := ((record_gap r.2).resolve_right (fun hh => hh.1 hr)).2
  simp [probability,cost,errors,h,nsmul_eq_mul]

theorem value_one_trials :
    (∀ ε : ℝ, 0 < ε → ∃ t : List Record, t ≠ [] ∧ (∀ r ∈ t, allowed r) ∧
      1-ε < probability t) ↔
    ∀ N : ℕ, ∃ r, allowed r ∧ exactFields r.2 ∧ N < r.1 := by
  constructor
  · intro h N
    by_contra! hb
    let δ := min (charge N) (1/4)
    have hd : 0 < δ := lt_min (positive _) (by norm_num)
    obtain ⟨t,_,ht,hp⟩ := h (1-1/(1+δ)) (by
      rw [sub_pos,div_lt_iff₀ (by linarith)]
      linarith)
    have hm : (t.length:ℝ)*δ+1 ≤ cost t + errors t := bounded_cost allowed N hb t ht
    have hn : 0 ≤ (t.length:ℝ)*δ := by positivity
    rw [sub_sub_cancel,probability,div_lt_div_iff₀ (by linarith) (by linarith)] at hp
    linarith
  · intro h ε he
    obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
    have hk' : (2:ℝ) < k*ε := (div_lt_iff₀ he).mp hk
    have hk0 : (0:ℝ)<k := lt_trans (by positivity) hk
    obtain ⟨r,ha,hr,hn⟩ := h k
    have hpow : (k:ℝ) < 2^r.1 := by exact_mod_cast hn.trans (Nat.lt_two_pow_self (n:=r.1))
    have hsmall : (k:ℝ)*charge r.1 < 1 := by
      unfold charge
      rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
      simpa using hpow
    have hp := positive r.1
    refine ⟨List.replicate k r,?_,fun x hx => ?_,?_⟩
    · have hpos : 0 < k := by exact_mod_cast hk0
      simp [hpos.ne']
    · exact (List.mem_replicate.mp hx).2.symm ▸ ha
    rw [repeat_trial r hr,lt_div_iff₀ (by positivity)]
    nlinarith [mul_pos he (mul_pos hk0 hp)]

noncomputable def weights (l : List (ℕ × ℕ)) :=
  ((l.map fun p => charge p.1 * charge p.2).prod,
   (l.map fun p => (charge p.1^2 + charge p.2^2)/2).prod)

theorem weight_ratio (l : List (ℕ × ℕ)) :
    0 < (weights l).1 ∧ (weights l).2 = penalty l * (weights l).1 := by
  induction l with
  | nil => simp [weights,penalty]
  | cons p l ih =>
    have hu := positive p.1
    have hv := positive p.2
    have he : factor p.1 p.2 * (charge p.1 * charge p.2) =
        (charge p.1^2 + charge p.2^2)/2 := by
      unfold factor
      field_simp
    simp only [weights,penalty,List.map_cons,List.prod_cons] at ih ⊢
    exact ⟨mul_pos (mul_pos hu hv) ih.1, by rw [ih.2,← he];ring⟩

theorem strict_weights (l : List (ℕ × ℕ)) :
    4/5 < 9*(weights l).1 / (9*(weights l).1 + 2*(weights l).2) ↔ exactFields l := by
  obtain ⟨hs,ht⟩ := weight_ratio l
  rw [ht,← strict_trial,show 9*(weights l).1 + 2*(penalty l*(weights l).1) =
    (9+2*penalty l)*(weights l).1 by ring,mul_div_mul_right _ _ hs.ne']

/-- One completed trial with conditional acceptance probability p and
    positive total decision probability q. -/
structure Trial where
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  lt : p < 1
  hq : 0 < q
  le : q ≤ 1

noncomputable def accepted : List Trial → ℝ
  | [] => 0
  | t::l => t.q*t.p + (1-t.q)*accepted l

theorem finite_lt (l : List Trial) : accepted l < 1 := by
  induction l with
  | nil => norm_num [accepted]
  | cons t l ih =>
    rw [accepted]
    nlinarith [mul_lt_mul_of_pos_left t.lt t.hq,
      mul_le_mul_of_nonneg_left ih.le (sub_nonneg.mpr t.le)]

theorem repeated (t : Trial) (k : ℕ) :
    accepted (List.replicate k t) = t.p*(1-(1-t.q)^k) := by
  induction k with
  | zero => simp [accepted]
  | succ k ih =>
    rw [List.replicate_succ,accepted,ih,pow_succ]
    ring

theorem repeated_limit (t : Trial) :
    Tendsto (fun k => accepted (List.replicate k t)) atTop (𝓝 t.p) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr t.le)
    (sub_lt_self (1:ℝ) t.hq)
  simp only [repeated]
  simpa using (tendsto_const_nhds (x:=t.p) (f:=atTop (α:=ℕ))).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub h)

theorem completed_cut (valid : Trial → Prop) (c : ℝ) (hc : 0 ≤ c) :
    (∃ l, (∀ t ∈ l, valid t) ∧ c < accepted l) ↔ ∃ t, valid t ∧ c < t.p := by
  constructor
  · rintro ⟨l,hl,ha⟩
    by_contra! hn
    apply ha.not_ge
    clear ha
    induction l with
    | nil => exact hc
    | cons t l ih =>
      specialize ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rw [accepted]
      nlinarith [mul_le_mul_of_nonneg_left (hn t (hl t (by simp))) t.hq.le,
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr t.le)]
  · rintro ⟨t,ht,hp⟩
    obtain ⟨k,hk⟩ := ((repeated_limit t).eventually (lt_mem_nhds hp)).exists
    exact ⟨List.replicate k t,fun x hx => (List.mem_replicate.mp hx).2.symm ▸ ht,hk⟩

theorem probability_lt (l : List Record) : 0 ≤ probability l ∧ probability l < 1 := by
  have h : 0 ≤ cost l := List.sum_nonneg (fun x hx => by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
    exact (positive _).le)
  have hp := errors_ge l
  have hd : 0 < (l.length:ℝ) + cost l + errors l := by linarith [Nat.cast_nonneg (α:=ℝ) l.length]
  exact ⟨div_nonneg (by positivity) hd.le,(div_lt_one hd).mpr (by linarith)⟩

/-- A model of all valid completed trials. Malformed trials that leave
    all mass undecided can be omitted. -/
def Represents {X : Type} (domain : X → Prop) (p : X → ℝ) (valid : Trial → Prop) :=
  (∀ x, domain x → ∃ t, valid t ∧ t.p = p x) ∧
  (∀ t, valid t → ∃ x, domain x ∧ t.p = p x)

theorem represented_cut {X : Type} {domain : X → Prop} {p : X → ℝ}
    {valid : Trial → Prop} (hm : Represents domain p valid) (c : ℝ) (hc : 0 ≤ c) :
    (∃ l, (∀ t ∈ l, valid t) ∧ c < accepted l) ↔ ∃ x, domain x ∧ c < p x := by
  rw [completed_cut valid c hc]
  constructor
  · rintro ⟨t,ht,ha⟩
    obtain ⟨x,hx,he⟩ := hm.2 t ht
    exact ⟨x,hx,he ▸ ha⟩
  · rintro ⟨x,hx,ha⟩
    obtain ⟨t,ht,he⟩ := hm.1 x hx
    exact ⟨t,ht,by rw [he];exact ha⟩

theorem completed_strict {valid : Trial → Prop}
    (hm : Represents allowed (fun r =>
      9*(weights r.2).1 / (9*(weights r.2).1 + 2*(weights r.2).2)) valid) :
    (∃ l, (∀ t ∈ l, valid t) ∧ 4/5 < accepted l) ↔
      ∃ r, allowed r ∧ exactFields r.2 := by
  rw [represented_cut hm _ (by norm_num)]
  simp only [strict_weights]

theorem completed_value {valid : Trial → Prop}
    (hm : Represents (fun l : List Record => l ≠ [] ∧ ∀ r ∈ l, allowed r) probability valid) :
    (∀ ε : ℝ, 0 < ε → ∃ l, (∀ t ∈ l, valid t) ∧ 1-ε < accepted l) ↔
      ∀ N : ℕ, ∃ r, allowed r ∧ exactFields r.2 ∧ N < r.1 := by
  rw [← value_one_trials]
  constructor
  · intro h ε he
    let δ := min ε (1:ℝ)
    have hd : 0 < δ := lt_min he zero_lt_one
    have hn : 0 ≤ 1-δ := sub_nonneg.mpr (min_le_right _ _)
    obtain ⟨l,⟨hl,ha⟩,hp⟩ := (represented_cut hm _ hn).mp (h δ hd)
    exact ⟨l,hl,ha,(sub_le_sub_left (show δ ≤ ε from min_le_left _ _) 1).trans_lt hp⟩
  · intro h ε he
    let δ := min ε (1:ℝ)
    have hd : 0 < δ := lt_min he zero_lt_one
    have hn : 0 ≤ 1-δ := sub_nonneg.mpr (min_le_right _ _)
    obtain ⟨l,hl,ha,hp⟩ := h δ hd
    obtain ⟨w,hw,hw'⟩ := (represented_cut hm _ hn).mpr ⟨l,⟨hl,ha⟩,hp⟩
    exact ⟨w,hw,(sub_le_sub_left (show δ ≤ ε from min_le_left _ _) 1).trans_lt hw'⟩

noncomputable def sProd (t : List Record) := (t.map fun r => (weights r.2).1).prod
noncomputable def tProd (t : List Record) := (t.map fun r => (weights r.2).2).prod

theorem product_ratio (t : List Record) :
    0 < sProd t ∧ tProd t = errors t * sProd t := by
  induction t with
  | nil => simp [sProd,tProd,errors]
  | cons r t ih =>
    have he := weight_ratio r.2
    simp only [sProd,tProd,errors,List.map_cons,List.prod_cons] at ih ⊢
    exact ⟨mul_pos he.1 ih.1,by rw [he.2,ih.2];ring⟩

theorem value_trial_weights (t : List Record) :
    t.length * sProd t / (t.length * sProd t + (cost t * sProd t + tProd t)) =
      probability t := by
  obtain ⟨hs,ht⟩ := product_ratio t
  rw [ht,← add_mul,← add_mul,mul_div_mul_right _ _ hs.ne']
  simp [probability,add_assoc]

theorem scaled_trial {A R D : ℝ} (ha : 0 ≤ A) (hr : 0 < R)
    (hd : A+R ≤ D) :
    ∃ t : Trial, t.q*t.p = A/D ∧ t.q*(1-t.p) = R/D ∧ t.p = A/(A+R) := by
  have hp : 0 < A+R := by linarith
  have hD : 0 < D := by linarith
  let t : Trial := ⟨A/(A+R),(A+R)/D,div_nonneg ha hp.le,
    (div_lt_one hp).mpr (by linarith),div_pos hp hD,(div_le_one hD).mpr hd⟩
  refine ⟨t,?_,?_,rfl⟩
  · dsimp [t];field_simp
  · dsimp [t];field_simp
    ring

end AppendixTrials
