import EntropyGames.Blind.Price

/-! Full observation uses per-state actions. The Bellman recursion attains
    the maximum over all pure policies observing every earlier state and bit. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {S : Type} [DecidableEq S] (W : Wiring S)

abbrev Policy (S : Type) := List (S × Bool) → S → Bool

theorem observed_mono (k : ℕ) (i : S) : observed W k i ≤ observed W (k+1) i := by
  induction k generalizing i with
  | zero =>
    rw [observed,observed]
    exact le_max_of_le_left (by norm_num [step,observed])
  | succ k ih =>
    exact max_le_max (step_mono W false ih i) (step_mono W true ih i)

theorem observed_le {k l : ℕ} (h : k ≤ l) (i : S) :
    observed W k i ≤ observed W l i := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact ih.trans (observed_mono W _ i)

variable [Fintype S]

def adaptive (σ : Policy S) : ℕ → List (S × Bool) → S → ℚ
  | 0, _, _ => 1
  | k+1, past, i =>
    let a := σ past i
    ∑ j, (wireGame W).mat a i j * adaptive σ k (past ++ [(i,a)]) j

theorem adaptive_upper (σ : Policy S) (k : ℕ) (past : List (S × Bool)) (i : S) :
    adaptive W σ k past i ≤ (2:ℚ)^k * observed W k i := by
  induction k generalizing past i with
  | zero => simp [adaptive,observed]
  | succ k ih =>
    let a := σ past i
    rw [adaptive,pow_succ,mul_assoc,observed]
    refine le_trans (b := (2:ℚ)^k * (2*step W a (observed W k) i)) ?_ ?_
    · rw [← wire_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm ((2:ℚ)^k)]
      exact mul_le_mul_of_nonneg_left (ih _ _) ((wireGame W).nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by cases a <;> simp) (by norm_num)) (by positivity)

def select (k : ℕ) (i : S) :=
  decide (step W false (observed W k) i ≤ step W true (observed W k) i)

omit [Fintype S] in
theorem choose_step (k : ℕ) (i : S) :
    step W (select W k i) (observed W k) i = observed W (k+1) i := by
  rw [select,observed]
  by_cases h : step W false (observed W k) i ≤ step W true (observed W k) i
  · simp [h]
  simp [h,le_of_not_ge h]

def horizonPolicy (N : ℕ) : Policy S :=
  fun past i => select W (N - past.length - 1) i

theorem adaptive_optimal (N k : ℕ) (past : List (S × Bool)) (i : S) (h : past.length + k = N) :
    adaptive W (horizonPolicy W N) k past i = (2:ℚ)^k * observed W k i := by
  induction k generalizing i past with
  | zero => simp [adaptive,observed]
  | succ k ih =>
    have he : horizonPolicy W N past i = select W k i := by
      unfold horizonPolicy
      rw [show N-past.length-1 = k by omega]
    rw [adaptive,he,pow_succ,mul_assoc,← choose_step,← wire_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih _ _ (by simp;omega)]
    ring

theorem observed_max (k : ℕ) (i : S) :
    IsGreatest (Set.range (fun σ : Policy S => adaptive W σ k [] i))
      ((2:ℚ)^k * observed W k i) := by
  refine ⟨⟨horizonPolicy W k,adaptive_optimal W k k [] i (by simp)⟩,?_⟩
  rintro _ ⟨σ,rfl⟩
  exact adaptive_upper W σ k [] i

end EntropyGames.Blind
