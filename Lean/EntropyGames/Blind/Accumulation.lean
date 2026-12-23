import EntropyGames.Blind.RationalRate

/-! A single infinite word accumulates unbounded normalized mass when
    finite-word acceptance probabilities approach one. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

def ValueOne := ∀ ε : ℚ, 0 < ε → ∃ w, 1-ε < accept P w

def trials (W : ℕ → List A) (i : ℕ) : ℕ → List (Option A)
  | 0 => []
  | k+1 => (W i).map some ++ none::trials W (i+1) k

theorem trials_more (W : ℕ → List A) (i k : ℕ) :
    trials W i (k+1) = trials W i k ++ ((W (i+k)).map some ++ [none]) := by
  induction k generalizing i with
  | zero => simp [trials]
  | succ k ih =>
    rw [trials,ih,trials]
    simp [List.append_assoc,show i+1+k = i+(k+1) by omega]

theorem trials_prefix (W : ℕ → List A) (i : ℕ) {k m : ℕ} (h : k ≤ m) :
    ∃ t, trials W i m = trials W i k ++ t := by
  induction h with
  | refl => exact ⟨[],by simp⟩
  | step h ih =>
    obtain ⟨t,ht⟩ := ih
    rw [trials_more,ht,List.append_assoc]
    exact ⟨_,rfl⟩

theorem trials_long (W : ℕ → List A) (i k : ℕ) : k ≤ (trials W i k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [trials_more]
    simp only [List.length_append,List.length_singleton]
    omega

def concatenate (W : ℕ → List A) (j : ℕ) : Option A :=
  (trials W 0 (j+1))[j]'(trials_long W 0 (j+1))

theorem concatenate_prefix (W : ℕ → List A) (k : ℕ) :
    prefixWord (concatenate W) (trials W 0 k).length = trials W 0 k := by
  let l := (trials W 0 k).length
  have hk : k ≤ l := trials_long W 0 k
  have h (j : Fin l) : concatenate W j.val = (trials W 0 k).get j := by
    obtain ⟨u,hu⟩ := trials_prefix W 0 hk
    obtain ⟨v,hv⟩ := trials_prefix W 0 (show j.val+1 ≤ l from j.isLt)
    have he : (trials W 0 k ++ u)[j.val]? = (trials W 0 (j.val+1) ++ v)[j.val]? := by
      rw [← hu,← hv]
    rw [List.getElem?_append_left j.isLt,List.getElem?_append_left (trials_long W 0 (j.val+1)),
      List.getElem?_eq_getElem j.isLt,List.getElem?_eq_getElem (trials_long W 0 (j.val+1))] at he
    exact (Option.some.inj he).symm
  unfold prefixWord
  exact (congrArg List.ofFn (funext h)).trans (List.ofFn_get _)

def loss (i : ℕ) : ℚ := (1/2)^(i+1)

theorem loss_bounds (i : ℕ) : 0 < loss i ∧ loss i ≤ 1/2 := by
  unfold loss
  exact ⟨by positivity,by
    rw [pow_succ]
    linarith [pow_le_one₀ (n:=i) (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num)]⟩

theorem trial_growth (W : ℕ → List A) (h : ∀ i, 1 - loss (i+1) < accept P (W i))
    (i k : ℕ) :
    1 + k/4 * (1 - loss i) ≤ normCount P .deposit (trials W i k) := by
  induction k generalizing i with
  | zero => simp [trials,normCount]
  | succ k ih =>
    rw [trials,deposit_reset]
    push_cast
    have hq : 0 ≤ accept P (W i) := (prob_unit P _ _).1
    have hh : loss i = 2 * loss (i+1) := by unfold loss;rw [pow_succ _ (i+1)];ring
    have h₁ := h i
    obtain ⟨h₂,h₃⟩ := loss_bounds (i+1)
    have h₄ : 1-loss i ≤ accept P (W i)*(1-loss (i+1)) := by
      nlinarith [sq_nonneg (loss (i+1))]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α := ℚ) k)
    have h₆ := mul_le_mul_of_nonneg_left (ih (i+1)) hq
    linarith

theorem one_stream (h : ValueOne P) :
    ∃ f : ℕ → Option A, ∀ c : ℕ, ∃ k, (c:ℚ) < normCount P .deposit (prefixWord f k) := by
  choose W hw using fun i => h _ (loss_bounds (i+1)).1
  refine ⟨concatenate W,fun c => ⟨(trials W 0 (8*c)).length,?_⟩⟩
  rw [concatenate_prefix]
  have hh := trial_growth P W hw 0 (8*c)
  norm_num [loss] at hh
  linarith

end EntropyGames.Blind
