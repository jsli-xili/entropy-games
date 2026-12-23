import EntropyGames.Blind.Reset

/-! Block identities for both reset routings, including arbitrary suffixes. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

variable (m : Mode)

theorem inactive (g : Option Q → ℚ) (w : List (Option A)) : V P m g none w = g none := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [V_step,Fintype.sum_option]
    cases a <;> simp [transition,ih]

theorem ordinary (g : Option Q → ℚ) (a : A) (i : Q) (w : List (Option A)) :
    V P m g (some i) (some a::w) = ∑ j, P.mat a i j * V P m g (some j) w := by
  rw [V_step,Fintype.sum_option]
  simp only [transition,zero_mul,zero_add,mul_assoc,← Finset.mul_sum]
  ring

theorem after_reset (g : Option Q → ℚ) (i : Q) (t : List (Option A)) :
    V P m g (some i) (none::t) =
      if P.final i then gain m * V P m g (some P.start) t + surplus m * g none else g none := by
  rw [V_step,Fintype.sum_option,inactive]
  cases hf : P.final i <;> simp [transition,hf,ite_mul]; ring

theorem segment (g : Option Q → ℚ) (i : Q) (w : List A) (t : List (Option A)) :
    V P m g (some i) (w.map some ++ none::t) =
      g none + prob P i w * (gain m * V P m g (some P.start) t + surplus m * g none - g none) := by
  induction w generalizing i with
  | nil =>
    rw [List.map_nil,List.nil_append,after_reset,prob]
    cases P.final i <;> norm_num
  | cons a w ih =>
    rw [List.map_cons,List.cons_append,ordinary,prob]
    simp only [ih,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul,P.stochastic]
    ring

def normCount (w : List (Option A)) := V P m (fun _ => 1) (some P.start) w

theorem norm_eq (w : List (Option A)) :
    normCount P m w = total (resetGame P m) (some P.start) w / 2^w.length := by
  simp [normCount,V,total]

theorem no_reset (w : List A) (i : Q) : V P m (fun _ => 1) (some i) (w.map some) = 1 := by
  induction w generalizing i with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,ordinary]
    simp [ih,P.stochastic]

theorem amplify_reset (w : List A) (t : List (Option A)) :
    normCount P .amplify (w.map some ++ none::t) =
      1 - accept P w + 5/4 * accept P w * normCount P .amplify t := by
  unfold normCount accept
  rw [segment,gain,surplus]
  ring

theorem deposit_reset (w : List A) (t : List (Option A)) :
    normCount P .deposit (w.map some ++ none::t) =
      1 + accept P w * (normCount P .deposit t - 1 + 1/4) := by
  unfold normCount accept
  rw [segment,gain,surplus]
  ring

theorem first_reset (v : List (Option A)) :
    (∃ w : List A, v = w.map some) ∨ ∃ (w : List A) (t : List (Option A)), v = w.map some ++ none::t := by
  induction v with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons a v ih =>
    cases a with
    | none => exact Or.inr ⟨[],v,rfl⟩
    | some a =>
      rcases ih with ⟨w,rfl⟩ | ⟨w,t,rfl⟩
      · exact Or.inl ⟨a::w,rfl⟩
      exact Or.inr ⟨a::w,t,rfl⟩

theorem reset_induction {p : List (Option A) → Prop} (h₀ : ∀ w : List A, p (w.map some))
    (step : ∀ w : List A, ∀ t, p t → p (w.map some ++ none::t)) (v : List (Option A)) : p v := by
  suffices aux : ∀ n : ℕ, ∀ u, List.length u ≤ n → p u from aux _ v le_rfl
  intro n
  induction n with
  | zero =>
    intro u hu
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    subst u
    exact h₀ []
  | succ n ih =>
    intro u hu
    rcases first_reset u with ⟨w,rfl⟩ | ⟨w,t,rfl⟩
    · exact h₀ w
    simp only [List.length_append,List.length_cons] at hu
    exact step w t (ih _ (by omega))

theorem norm_lower (w : List (Option A)) : 1 ≤ normCount P m w := by
  induction w using reset_induction with
  | h₀ u => exact (no_reset P m u P.start).ge
  | step u t ih =>
    have h : 0 ≤ accept P u := (prob_unit P P.start u).1
    cases m with
    | amplify =>
      rw [amplify_reset]
      nlinarith
    | deposit =>
      rw [deposit_reset]
      exact le_add_of_nonneg_right (mul_nonneg h (by linarith))

theorem deposit_linear (w : List (Option A)) :
    normCount P .deposit w ≤ 1 + (w.length:ℚ)/4 := by
  induction w using reset_induction with
  | h₀ u =>
    change V P .deposit _ _ _ ≤ _
    rw [no_reset]
    exact le_add_of_nonneg_right (by positivity)
  | step u t ih =>
    rw [deposit_reset,List.length_append,List.length_cons]
    push_cast
    have h : accept P u ≤ 1 := (prob_unit P P.start u).2
    have hp := norm_lower P .deposit t
    have hu := mul_le_mul_of_nonneg_right h (show 0 ≤ normCount P .deposit t - 1 + 1/4 by linarith)
    linarith [Nat.cast_nonneg (α := ℚ) (u.map some).length]

theorem amplify_linear (hb : ∀ w, accept P w ≤ 4/5) (w : List (Option A)) :
    normCount P .amplify w ≤ 1 + (w.length:ℚ) := by
  induction w using reset_induction with
  | h₀ u =>
    change V P .amplify _ _ _ ≤ _
    rw [no_reset]
    exact le_add_of_nonneg_right (by positivity)
  | step u t ih =>
    rw [amplify_reset,List.length_append,List.length_cons]
    push_cast
    have hp : 0 ≤ accept P u := (prob_unit P P.start u).1
    have h := mul_le_mul_of_nonneg_right (hb u)
      (show 0 ≤ normCount P .amplify t by linarith [norm_lower P .amplify t])
    linarith [Nat.cast_nonneg (α := ℚ) (u.map some).length]

end EntropyGames.Blind
