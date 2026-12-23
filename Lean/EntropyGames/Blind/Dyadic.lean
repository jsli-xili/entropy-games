import EntropyGames.Blind.Special

/-! Exact sampling from dyadic rows. A bit string indexes the disjoint
    union of the tickets allocated to all possible destinations. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)


def Dyadic := ∃ k : ℕ, ∀ a i j, ∃ t : ℕ, P.mat a i j = (t:ℚ)/2^k

theorem widen {q : ℚ} {k d : ℕ} (h : ∃ t : ℕ, q = (t:ℚ)/2^k) (hk : k ≤ d) :
    ∃ t : ℕ, q = (t:ℚ)/2^d := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨t*2^n,?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem dyadic_augment (h : Dyadic P) : Dyadic (augment P) := by
  obtain ⟨k,hk⟩ := h
  have h₀ : ∃ t : ℕ, (0:ℚ) = (t:ℚ)/2^(k+1) := ⟨0,by simp⟩
  have h₁ : ∃ t : ℕ, (1:ℚ) = (t:ℚ)/2^(k+1) := ⟨2^(k+1),by push_cast;field_simp⟩
  have h₂ : ∃ t : ℕ, (1:ℚ)/2 = (t:ℚ)/2^(k+1) := ⟨2^k,by push_cast;rw [pow_succ];field_simp⟩
  refine ⟨k+1,fun a i j => ?_⟩
  change ∃ t : ℕ, augmentedEntry P a i j = (t:ℚ)/2^(k+1)
  cases a with
  | inl a =>
    cases i <;> cases j <;> simp only [augmentedEntry]
    · exact widen (hk _ _ _) (Nat.le_succ k)
    · exact h₀
    · exact h₀
    · split <;> assumption
  | inr b =>
    cases b <;> cases i <;> cases j <;> simp only [augmentedEntry] <;>
      first | assumption | split <;> assumption

theorem average_sum {k : ℕ} (f : Bits k → ℚ) :
    average f = (∑ b, f b) / 2^k := by
  induction k with
  | zero =>
    rw [average,Fintype.sum_unique,pow_zero,div_one]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    let e : Bool × Bits k ≃ Bits (k+1) := Fin.consEquiv (fun _ => Bool)
    rw [average,ih,ih,← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
    change _ = ((∑ b : Bits k, f (headBit true b)) + ∑ b : Bits k, f (headBit false b)) / _
    ring

omit [DecidableEq Q] in
theorem sample_exists {k : ℕ} (a : A) (i : Q)
    (h : ∀ j, ∃ t : ℕ, P.mat a i j = (t:ℚ)/2^k) :
    ∃ s : Bits k → Q, ∀ g : Q → ℚ, average (fun b => g (s b)) = ∑ j, P.mat a i j * g j := by
  choose t ht using h
  have hs : (∑ j, t j) = 2^k := by
    have hp := P.stochastic a i
    simp only [ht,div_eq_mul_inv,← Finset.sum_mul] at hp
    rw [← div_eq_mul_inv,div_eq_iff (by positivity),one_mul] at hp
    exact_mod_cast hp
  let e : Bits k ≃ Σ j, Fin (t j) := Fintype.equivOfCardEq (by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_sigma,hs])
  refine ⟨fun b => (e b).1,fun g => ?_⟩
  rw [average_sum,e.sum_comp (fun x => g x.1),Fintype.sum_sigma,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ht]
  ring

omit [DecidableEq Q] in
theorem source_exists [Fintype A] (h : Dyadic P) : ∃ d, Nonempty (Source P d) := by
  obtain ⟨k,hk⟩ := h
  let d := k + Fintype.card (Option A)
  have hc : Fintype.card (Option A) ≤ Fintype.card (Bits d) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact (Nat.le_add_left _ _).trans (Nat.lt_two_pow_self (n:=d)).le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hh (a : A) (i : Q) := sample_exists P (k:=d) a i
    (fun j => widen (hk a i j) (Nat.le_add_right _ _))
  choose s hs using hh
  exact ⟨d,⟨⟨Function.invFun e,fun a => ⟨e a,Function.leftInverse_invFun e.injective a⟩,s,hs⟩⟩⟩

end EntropyGames.Blind
