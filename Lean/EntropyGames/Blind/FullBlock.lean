import EntropyGames.Blind.Observed

/-! An observed player may change bits at every internal node. Between gates
    one full block creates at most one quarter of additional normalized mass. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {Q : Type} [DecidableEq Q] {d : ℕ} (D : Plant Q d)

def boundaryValue (n : ℕ) (q : Q) :=
  observed (wiring D .deposit) n (rootNode D q 0)

theorem observed_dead (n : ℕ) (b : Bool) :
    observed (wiring D .deposit) n (dead b) = 1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    rw [observed]
    dsimp only
    rw [dead_step D _ ih,dead_step D _ ih,max_self]

theorem observed_tag (n : ℕ) (q : Q) (r : Fin 3) :
    observed (wiring D .deposit) n (rootNode D q r) = boundaryValue D n q := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold boundaryValue
    rw [observed]
    simp [step,wiring,rootNode,stage,wiringPair,shared]

theorem boundary_observed (n : ℕ) :
    Boundary D (observed (wiring D .deposit) n) (boundaryValue D n) :=
  ⟨observed_dead D n,observed_tag D n⟩

theorem observed_carry (n : ℕ) (q : Q) (b : Bool) :
    observed (wiring D .deposit) (n+1) (carry q b) = boundaryValue D n q := by
  rw [observed]
  dsimp only
  rw [carry_step D _ (boundary_observed D n),carry_step D _ (boundary_observed D n),max_self]

theorem observed_shared (n : ℕ) :
    observed (wiring D .deposit) (n+1) shared = boundaryValue D n D.start + 1/2 := by
  rw [observed]
  dsimp only
  rw [special_step D _ (boundary_observed D n),special_step D _ (boundary_observed D n)]
  simp only [third,observed_dead,↓reduceIte,Bool.false_eq_true]
  rw [max_eq_right (by linarith)]
  ring

theorem observed_leaf (n : ℕ) (T : Tree Q 0) (r : Fin 3) :
    observed (wiring D .deposit) (n+2) (stage (Nat.zero_le d) T r) =
      price D .deposit (boundaryValue D n) true (T emptyBits emptyBits) := by
  have he (a : Bool) : step (wiring D .deposit) a (observed (wiring D .deposit) (n+1))
      (stage (Nat.zero_le d) T r) = price D .deposit (boundaryValue D n) true (T emptyBits emptyBits) := by
    rw [step]
    have hn : stage (Nat.zero_le d) T r ≠ (wiring D .deposit).z := by simp [wiring,stage,shared]
    have hpair : (wiring D .deposit).pair (stage (Nat.zero_le d) T r) a =
        leafPair D (T emptyBits emptyBits) := rfl
    simp only [hn,false_and,↓reduceIte,add_zero,hpair]
    cases h : T emptyBits emptyBits with
    | none => simp [leafPair,observed_carry,observed_shared,price,gain,surplus]; ring
    | some v => cases v <;> simp [leafPair,observed_dead,observed_carry,price]
  rw [observed]
  dsimp only
  rw [he,he,max_self]

theorem observed_stage_le (n : ℕ) {M : ℚ} (hm : 1 ≤ M)
    (hM : ∀ q, boundaryValue D n q ≤ M)
    {k : ℕ} (h : k ≤ d) (T : Tree Q k) (r : Fin 3) :
    observed (wiring D .deposit) (n+(k+2)) (stage h T r) ≤ M+1/4 := by
  induction k generalizing r with
  | zero =>
    rw [observed_leaf]
    cases he : T emptyBits emptyBits with
    | none => simp [price,gain,surplus,hM]
    | some v =>
      cases v with
      | none => simp [price]; linarith
      | some q => simp [price];linarith [hM q]
  | succ k ih =>
    rw [show n+(k+1+2) = n+(k+2)+1 by omega,observed]
    apply max_le
    all_goals
      rw [stage_step]
      apply (div_le_iff₀ (by norm_num : (0:ℚ)<2)).mpr
      rw [mul_two]
      exact add_le_add (ih _ _ _) (ih _ _ _)

theorem block_upper (j : ℕ) (i : Q) : boundaryValue D (j*(d+2)) i ≤ 1 + (j:ℚ)/4 := by
  induction j generalizing i with
  | zero => simp [boundaryValue,observed]
  | succ j ih =>
    rw [Nat.succ_mul]
    push_cast
    have hh := observed_stage_le D (j*(d+2)) (M:=1+(j:ℚ)/4)
      (le_add_of_nonneg_right (by positivity)) ih le_rfl (D.tree i) 0
    change boundaryValue D (j*(d+2)+(d+2)) i ≤ _ at hh
    linarith

theorem observed_upper (n : ℕ) (i : Q) : boundaryValue D n i ≤ 1+(n:ℚ)/4 := by
  exact (observed_le _ (show n ≤ n*(d+2) by nlinarith) _).trans (block_upper D n i)

end EntropyGames.Blind
