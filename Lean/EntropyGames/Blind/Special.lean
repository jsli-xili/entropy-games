import EntropyGames.Blind.FullLower
import EntropyGames.Blind.Accumulation

/-! Restart and fair choice forget every preceding symbol. Ordinary
    symbols leave the two fresh states fixed. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

open Sum

def augmentedEntry : A ⊕ Bool → Q ⊕ Bool → Q ⊕ Bool → ℚ
  | inl a, inl i, inl j => P.mat a i j
  | inl _, inr b, inr c => if c = b then 1 else 0
  | inr false, _, inl j => if j = P.start then 1 else 0
  | inr true, _, inr _ => 1/2
  | _, _, _ => 0

def augment : PFA (Q ⊕ Bool) (A ⊕ Bool) where
  mat a := Matrix.of (augmentedEntry P a)
  start := inl P.start
  final := Sum.elim P.final id
  nonneg := by
    intro a i j
    change 0 ≤ augmentedEntry P a i j
    cases a with
    | inl a => cases i <;> cases j <;> simp [augmentedEntry,P.nonneg]; split <;> norm_num
    | inr b => cases b <;> cases i <;> cases j <;> simp [augmentedEntry] <;> split <;> norm_num
  stochastic := by
    intro a i
    simp only [Matrix.of_apply,Fintype.sum_sum_type]
    cases a with
    | inl a => cases i <;> simp [augmentedEntry,P.stochastic]
    | inr b => cases b <;> cases i <;> norm_num [augmentedEntry,Fintype.sum_bool]

theorem restart (i : Q ⊕ Bool) (g : Q ⊕ Bool → ℚ) :
    (∑ j, (augment P).mat (inr false) i j * g j) = g (inl P.start) := by
  cases i <;> simp [augment,Fintype.sum_sum_type,augmentedEntry,ite_mul]

theorem fair (i : Q ⊕ Bool) (g : Q ⊕ Bool → ℚ) :
    (∑ j, (augment P).mat (inr true) i j * g j) = (g (inr true)+g (inr false))/2 := by
  cases i <;> simp [augment,Fintype.sum_sum_type,augmentedEntry] <;> ring

theorem augmented_commands : Commands (augment P) := by
  refine ⟨⟨inr false,restart P⟩,inr true,?_⟩
  rw [accept,prob,fair]
  norm_num [prob,augment]

theorem ordinary_prob (v : List A) (i : Q) :
    prob (augment P) (inl i) (v.map inl) = prob P i v := by
  induction v generalizing i with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,prob,prob,Fintype.sum_sum_type]
    simp only [ih]
    simp [augment,augmentedEntry]

theorem augmented_cases (w : List (A ⊕ Bool)) :
    (∃ v : List A, (∀ i, prob (augment P) (inl i) w = prob P i v) ∧
      (∀ b : Bool, prob (augment P) (inr b) w = if b then 1 else 0)) ∨
    (∃ c : ℚ, (c = 1/2 ∨ ∃ v, c = accept P v) ∧ ∀ i, prob (augment P) i w = c) := by
  induction w with
  | nil => exact .inl ⟨[],fun _ => rfl,fun _ => rfl⟩
  | cons a w ih =>
    rcases ih with ⟨v,hv,hb⟩ | ⟨c,hc,h⟩
    · cases a with
      | inl a =>
        refine .inl ⟨a::v,?_,?_⟩
        · intro i
          rw [prob,prob,Fintype.sum_sum_type]
          simp only [hv]
          simp [augment,augmentedEntry]
        · intro b
          rw [prob,Fintype.sum_sum_type]
          simp only [hb]
          simp [augment,augmentedEntry]
      | inr b =>
        cases b
        · refine .inr ⟨accept P v,.inr ⟨v,rfl⟩,fun i => ?_⟩
          rw [prob,restart,hv]; rfl
        · refine .inr ⟨1/2,.inl rfl,fun i => ?_⟩
          rw [prob,fair,hb,hb]; norm_num
    · refine .inr ⟨c,hc,fun i => ?_⟩
      simp only [prob,h,← Finset.sum_mul,(augment P).stochastic,one_mul]

theorem augmented_range (w : List (A ⊕ Bool)) :
    accept (augment P) w = 1/2 ∨ ∃ v, accept (augment P) w = accept P v := by
  rcases augmented_cases P w with ⟨v,hv,_⟩ | ⟨c,hc,h⟩
  · exact .inr ⟨v,hv _⟩
  · unfold accept
    rw [h]
    exact hc

theorem augmented_cut :
    (∃ w, 4/5 < accept (augment P) w) ↔ ∃ w, 4/5 < accept P w := by
  constructor
  · rintro ⟨w,hw⟩
    rcases augmented_range P w with h|⟨v,h⟩
    · linarith
    · exact ⟨v,h ▸ hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w.map inl,by rw [accept,show (augment P).start = inl P.start from rfl,ordinary_prob];exact hw⟩

theorem augmented_value : ValueOne (augment P) ↔ ValueOne P := by
  constructor
  · intro h ε he
    obtain ⟨w,hw⟩ := h (min ε (1/2)) (lt_min he (by norm_num))
    rcases augmented_range P w with heq|⟨v,heq⟩
    · linarith [min_le_right ε (1/2)]
    · exact ⟨v,by linarith [min_le_left ε (1/2)]⟩
  · intro h ε he
    obtain ⟨w,hw⟩ := h ε he
    exact ⟨w.map inl,by rw [accept,show (augment P).start = inl P.start from rfl,ordinary_prob];exact hw⟩

theorem augmented_lt (h : ∀ w, accept P w < 1) (w : List (A ⊕ Bool)) :
    accept (augment P) w < 1 := by
  rcases augmented_range P w with heq|⟨v,heq⟩
  · linarith
  · rw [heq];exact h _

end EntropyGames.Blind
