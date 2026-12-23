import EntropyGames.Blind.Reset

/-! A binary unweighted arena is given by two distinct mandatory successors
    per row and one optional edge at exactly one distinguished state and bit. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {S : Type}

structure Wiring (S : Type) where
  pair : S → Bool → S × S
  z : S
  extra : S
  separate : ∀ i a, (pair i a).1 ≠ (pair i a).2
  fresh₁ : (pair z true).1 ≠ extra
  fresh₂ : (pair z true).2 ≠ extra

variable [DecidableEq S] (W : Wiring S)

def wireWeight (a : Bool) (i j : S) : ℚ :=
  (if j = (W.pair i a).1 then 1 else 0) + (if j = (W.pair i a).2 then 1 else 0)
    + (if i = W.z ∧ a = true ∧ j = W.extra then 1 else 0)

def wireGame : Arena S Bool where
  mat a := Matrix.of (wireWeight W a)
  nonneg := by
    intro a i j
    simp only [Matrix.of_apply,wireWeight]
    split_ifs <;> norm_num
  live := by
    intro a i
    refine ⟨(W.pair i a).1,?_⟩
    simp only [Matrix.of_apply,wireWeight]
    split_ifs <;> norm_num

theorem unit_weight (i j : S) (a : Bool) :
    (wireGame W).mat a i j = 0 ∨ (wireGame W).mat a i j = 1 := by
  change wireWeight W a i j = 0 ∨ wireWeight W a i j = 1
  have hd := W.separate i a
  by_cases he : i = W.z ∧ a = true
  · obtain ⟨rfl,rfl⟩ := he
    have h₁ := W.fresh₁
    have h₂ := W.fresh₂
    unfold wireWeight
    split_ifs <;> norm_num <;> grind
  have hz : ¬(i = W.z ∧ a = true ∧ j = W.extra) := fun h => he ⟨h.1,h.2.1⟩
  unfold wireWeight
  simp only [hz,↓reduceIte,add_zero]
  split_ifs <;> norm_num
  grind

def step (a : Bool) (f : S → ℚ) (i : S) : ℚ :=
  (f (W.pair i a).1 + f (W.pair i a).2 +
    (if i = W.z ∧ a = true then f W.extra else 0)) / 2

def play : List Bool → S → ℚ
  | [] => fun _ => 1
  | a::w => step W a (play w)

def observed : ℕ → S → ℚ
  | 0 => fun _ => 1
  | k+1 => fun i => max (step W false (observed k) i) (step W true (observed k) i)

theorem step_mono (a : Bool) {f g : S → ℚ} (h : ∀ j, f j ≤ g j) (i : S) :
    step W a f i ≤ step W a g i := by
  unfold step
  exact div_le_div_of_nonneg_right
    (add_le_add (add_le_add (h _) (h _)) (by split <;> [exact h _;exact le_rfl])) (by norm_num)

theorem play_ge (w : List Bool) (i : S) : 1 ≤ play W w i := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [play]
    exact le_trans (by unfold step;split <;> norm_num)
      (step_mono W a (f := fun _ => 1) ih i)

theorem play_observed (w : List Bool) (i : S) : play W w i ≤ observed W w.length i := by
  induction w generalizing i with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [play,List.length_cons,observed]
    exact (step_mono W a ih i).trans (by cases a <;> simp)

variable [Fintype S]

theorem wire_sum (a : Bool) (i : S) (f : S → ℚ) :
    ∑ j, (wireGame W).mat a i j * f j = 2 * step W a f i := by
  change (∑ j, wireWeight W a i j * f j) = _
  by_cases he : i = W.z ∧ a = true
  · obtain ⟨rfl,rfl⟩ := he
    simp [wireWeight,step,add_mul,ite_mul,Finset.sum_add_distrib]
    ring
  have hh (j : S) : ¬(i = W.z ∧ a = true ∧ j = W.extra) := fun h => he ⟨h.1,h.2.1⟩
  simp [wireWeight,step,add_mul,ite_mul,Finset.sum_add_distrib,he,hh]
  ring

theorem wire_degree (a : Bool) (i : S) :
    ∑ j, (wireGame W).mat a i j = if i = W.z ∧ a = true then 3 else 2 := by
  have h := wire_sum W a i (fun _ => 1)
  simp only [mul_one,step] at h
  split_ifs at * <;> linarith

theorem play_total (w : List Bool) (i : S) :
    total (wireGame W) i w = (2:ℚ)^w.length * play W w i := by
  induction w generalizing i with
  | nil => simp [total,product,Matrix.one_apply,play]
  | cons a w ih =>
    have he : total (wireGame W) i (a::w) =
        ∑ j, (wireGame W).mat a i j * total (wireGame W) j w := by
      simp only [total,product,List.map_cons,List.prod_cons,Matrix.mul_apply,
        Finset.mul_sum]
      exact Finset.sum_comm
    rw [he,play,List.length_cons,pow_succ,mul_assoc,← wire_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih];ring

end EntropyGames.Blind
