import EntropyGames.Blind.Words

/-! Reachable positive products give ultimately periodic lower witnesses at every large horizon. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q]
variable (G : Arena Q A)

def prefixWord (f : ℕ → A) (n : ℕ) : List A := List.ofFn fun j : Fin n => f j

@[simp] theorem prefix_length (f : ℕ → A) (n : ℕ) : (prefixWord f n).length = n := by
  simp [prefixWord]

def EventuallyPeriodic (f : ℕ → A) := ∃ m p : ℕ, 0 < p ∧ ∀ n ≥ m, f (n+p) = f n

theorem prefix_add (f : ℕ → A) (m n : ℕ) :
    prefixWord f (m+n) = prefixWord f m ++ prefixWord (fun j => f (m+j)) n := by
  unfold prefixWord
  rw [List.ofFn_add]
  rfl

def cycle (u : List A) (hu : 0 < u.length) (k : ℕ) :=
  u.get ⟨k % u.length,Nat.mod_lt _ hu⟩

@[simp] theorem cycle_shift (u : List A) (hu : 0 < u.length) (n : ℕ) :
    cycle u hu (u.length+n) = cycle u hu n := by
  simp [cycle]

theorem cycle_prefix (u : List A) (hu : 0 < u.length) (n : ℕ) :
    prefixWord (cycle u hu) (u.length+n) = u ++ prefixWord (cycle u hu) n := by
  have h : prefixWord (cycle u hu) u.length = u := by
    unfold prefixWord
    have hf : (fun i : Fin u.length => cycle u hu i.val) = u.get := by
      funext i
      unfold cycle
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hf,List.ofFn_get]
  rw [prefix_add,h]
  simp

def prepend (p : List A) (f : ℕ → A) (n : ℕ) :=
  if h : n < p.length then p.get ⟨n,h⟩ else f (n-p.length)

theorem prepend_prefix (p : List A) (f : ℕ → A) (n : ℕ) :
    prefixWord (prepend p f) (p.length+n) = p ++ prefixWord f n := by
  have he : (fun j => prepend p f (p.length+j)) = f := by
    funext j
    simp [prepend]
  have hf : (fun i : Fin p.length => prepend p f i.val) = p.get := by
    funext i
    simp [prepend,i.isLt]
  rw [prefix_add,he]
  unfold prefixWord
  rw [hf,List.ofFn_get]

theorem lasso_periodic (p u : List A) (hu : 0 < u.length) :
    EventuallyPeriodic (prepend p (cycle u hu)) := by
  refine ⟨p.length,u.length,hu,?_⟩
  intro n hn
  have h : ¬ n+u.length < p.length := by omega
  simp only [prepend,h,not_lt.mpr hn,↓reduceDIte]
  rw [show n+u.length-p.length = u.length+(n-p.length) by omega,cycle_shift]

theorem cycle_lower (j : Q) (u : List A) (hu : 0 < u.length) {b : ℝ}
    (hb : 0 < b) (h : b^u.length ≤ entry G u j j) :
    ∃ c : ℝ, 0 < c ∧ ∀ k, c * b^k ≤ mass G j (prefixWord (cycle u hu) k) := by
  let f (k : ℕ) := mass G j (prefixWord (cycle u hu) k) / b^k
  obtain ⟨m,_,hm⟩ := (Finset.range u.length).exists_min_image f
    ⟨0,Finset.mem_range.mpr hu⟩
  refine ⟨f m,div_pos (mass_pos _ _ _) (pow_pos hb _),?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < u.length
    · exact (le_div_iff₀ (pow_pos hb k)).mp (hm k (Finset.mem_range.mpr hk))
    let n := k - u.length
    have he : k = u.length+n := by dsimp [n]; omega
    have hl := ih n (by dsimp [n];omega)
    rw [he,cycle_prefix,pow_add]
    calc
      _ = b^u.length * (f m*b^n) := by ring
      _ ≤ b^u.length * mass G j (prefixWord (cycle u hu) n) :=
        mul_le_mul_of_nonneg_left hl (pow_pos hb _).le
      _ ≤ _ := (mul_le_mul_of_nonneg_right h (mass_pos G j _).le).trans (mass_step G _ _ j j)

theorem witness_stream {i : Q} {b : ℝ} (hb : 0 < b) (h : Witness G i b) :
    ∃ f : ℕ → A, EventuallyPeriodic f ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, c*b^k ≤ mass G i (prefixWord f k) := by
  obtain ⟨j,⟨p,hp⟩,u,hu,hw⟩ := h
  obtain ⟨c,hc,hl⟩ := cycle_lower G j u hu hb hw.le
  refine ⟨prepend p (cycle u hu),lasso_periodic p u hu,entry G p i j*c / b^p.length,
    by positivity,?_⟩
  filter_upwards [eventually_ge_atTop p.length] with k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [prepend_prefix,pow_add,← mul_assoc,div_mul_cancel₀ _ (pow_pos hb _).ne',mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hl n) hp.le).trans (mass_step G _ _ i j)

end EntropyGames.Blind
