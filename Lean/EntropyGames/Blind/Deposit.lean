import EntropyGames.Blind.Accumulation

/-! Uniform boundedness and boundedness separately for each ultimately
    periodic stream have different quantifier orders. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

def Guard (ε : ℚ) (u : List (Option A)) :=
  ∀ (x : List (Option A)) (w : List A) (t : List (Option A)),
    u = x ++ (w.map some ++ none::t) → accept P w ≤ 1-ε

theorem deposit_guard {ε : ℚ} (he : 0 < ε) (u : List (Option A)) :
    Guard P ε u → normCount P .deposit u ≤ 1 + 1/ε := by
  induction u using reset_induction with
  | h₀ w =>
    intro _
    change V P .deposit _ _ _ ≤ _
    rw [no_reset]
    exact le_add_of_nonneg_right (by positivity)
  | step w t ih =>
    intro hg
    have h₁ := hg [] w t rfl
    have h₂ : Guard P ε t := by
      intro x v y hy
      refine hg (w.map some ++ none::x) v y ?_
      simp [hy]
    have h₃ := ih h₂
    have h₄ : 0 ≤ accept P w := (prob_unit P _ _).1
    rw [deposit_reset]
    have h₅ : accept P w * (normCount P .deposit t - 1 + 1/4) ≤ (1-ε)*(1/ε+1/4) :=
      mul_le_mul (by exact h₁) (by linarith) (by linarith [norm_lower P .deposit t]) (by linarith)
    linarith [mul_div_cancel₀ (1:ℚ) he.ne']

variable [Fintype A]

theorem bounded_reduction :
    Bounded (resetGame P .deposit) (some P.start) ↔ ¬ValueOne P := by
  rw [bounded_words]
  constructor
  · rintro ⟨c,hc⟩ h
    obtain ⟨f,hf⟩ := one_stream P h
    obtain ⟨k,hk⟩ := hf c
    rw [norm_eq,lt_div_iff₀ (by positivity)] at hk
    exact hk.not_ge (hc _)
  intro h
  unfold ValueOne at h
  push Not at h
  obtain ⟨ε,he,h⟩ := h
  obtain ⟨c,hc⟩ := exists_nat_gt (1+1/ε)
  refine ⟨c,?_⟩
  intro u
  have hv := (deposit_guard P he u (fun _ w _ _ => h w)).trans hc.le
  rw [norm_eq,div_le_iff₀ (by positivity)] at hv
  exact hv

omit [DecidableEq Q] in
theorem finite_gap (h : ∀ w, accept P w < 1) (N : ℕ) (hn : 0 < N) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w, List.length w < N → accept P w ≤ 1-ε := by
  classical
  let I := (k : Fin N) × (Fin k.val → A)
  let f (i : I) := accept P (List.ofFn i.2)
  let z : I := ⟨⟨0,hn⟩,fun i => Fin.elim0 i⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image f ⟨z,Finset.mem_univ _⟩
  refine ⟨1-f i,sub_pos.mpr (h _),?_⟩
  intro w hw
  have h₁ := hi ⟨⟨w.length,hw⟩,w.get⟩ (Finset.mem_univ _)
  change accept P (List.ofFn w.get) ≤ f i at h₁
  rw [List.ofFn_get] at h₁
  linarith

omit [Fintype A] in
theorem periodic_gaps {f : ℕ → Option A} {n p : ℕ} (hp : 0 < p)
    (period : ∀ j ≥ n, f (j+p) = f j) (k : ℕ)
    (x : List (Option A)) (w : List A) (t : List (Option A))
    (he : prefixWord f k = x ++ (w.map some ++ none::t)) : w.length < n+p := by
  by_contra! hw
  have hk : k = x.length + (w.length + (t.length+1)) := by
    simpa using congrArg List.length he
  let j := w.length-p
  have hj : j < w.length := by unfold j; omega
  have hje : j+p = w.length := by unfold j; omega
  have ht : n ≤ x.length+j := by unfold j; omega
  have h₁ : f (x.length+j) = some w[j] := by
    have h := congrArg (fun l => l[x.length+j]?) he
    simp only [prefixWord,List.getElem?_ofFn,List.getElem?_append_right
      (show x.length ≤ x.length+j by omega),Nat.add_sub_cancel_left] at h
    rw [List.getElem?_append_left (by simpa using hj : j < (w.map some).length)] at h
    simpa [show x.length+j < k by omega,hj] using h
  have h₂ : f (x.length+w.length) = none := by
    have h := congrArg (fun l => l[x.length+w.length]?) he
    simp only [prefixWord,List.getElem?_ofFn,List.getElem?_append_right
      (show x.length ≤ x.length+w.length by omega),Nat.add_sub_cancel_left] at h
    rw [List.getElem?_append_right (by simp : (w.map some).length ≤ w.length)] at h
    simpa [show x.length+w.length < k by omega] using h
  have eq := period _ ht
  rw [Nat.add_assoc,hje,h₂,h₁] at eq
  contradiction

theorem deposit_periodic (h : ∀ w, accept P w < 1) (f : ℕ → Option A)
    (hf : EventuallyPeriodic f) :
    ∃ C : ℚ, ∀ k, normCount P .deposit (prefixWord f k) ≤ C := by
  obtain ⟨n,p,hp,ht⟩ := hf
  obtain ⟨ε,he,hh⟩ := finite_gap P h (n+p) (by omega)
  refine ⟨1+1/ε,fun k => deposit_guard P he _ ?_⟩
  exact fun x w t eq => hh w (periodic_gaps hp ht k x w t eq)

end EntropyGames.Blind
