import EntropyGames.Blind.Reduction

/-! Arithmetic for signed dyadic rationals. Nonnegativity is proved
    separately, in particular for the unused mass in a stochastic row. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

def Grid (x : ℚ) := ∃ k : ℕ, ∃ n : ℤ, x = (n:ℚ) / 2^k

theorem Grid.zero : Grid 0 := ⟨0,0,by norm_num⟩
theorem Grid.one : Grid 1 := ⟨0,1,by norm_num⟩

theorem Grid.add {x y : ℚ} (hx : Grid x) (hy : Grid y) : Grid (x+y) := by
  obtain ⟨a,i,rfl⟩ := hx
  obtain ⟨b,j,rfl⟩ := hy
  refine ⟨a+b,i*2^b+j*2^a,?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem Grid.mul {x y : ℚ} (hx : Grid x) (hy : Grid y) : Grid (x*y) := by
  obtain ⟨a,i,rfl⟩ := hx
  obtain ⟨b,j,rfl⟩ := hy
  refine ⟨a+b,i*j,?_⟩
  push_cast
  rw [pow_add,div_mul_div_comm]

theorem Grid.sub {x y : ℚ} (hx : Grid x) (hy : Grid y) : Grid (x-y) := by
  obtain ⟨b,j,rfl⟩ := hy
  rw [sub_eq_add_neg]
  exact hx.add ⟨b,-j,by simp [neg_div]⟩

theorem Grid.sum (f : Q → ℚ) (h : ∀ i, Grid (f i)) : Grid (∑ i, f i) := by
  classical
  suffices aux : ∀ s : Finset Q, Grid (∑ i ∈ s, f i) from aux _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Grid.zero
  | @insert a s hn ih => rw [Finset.sum_insert hn];exact (h a).add ih

theorem Grid.div_pow {x : ℚ} (hx : Grid x) (k : ℕ) : Grid (x/2^k) := by
  obtain ⟨a,i,rfl⟩ := hx
  exact ⟨a+k,i,by rw [pow_add];field_simp⟩

theorem Grid.nat {x : ℚ} (hx : Grid x) (hn : 0 ≤ x) :
    ∃ k : ℕ, ∃ n : ℕ, x = (n:ℚ)/2^k := by
  obtain ⟨k,i,rfl⟩ := hx
  have hi : 0 ≤ i := by
    rw [le_div_iff₀ (by positivity),zero_mul] at hn
    exact_mod_cast hn
  refine ⟨k,i.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hi]

theorem grid_pfa [Fintype A] (P : PFA Q A)
    (h : ∀ a i j, Grid (P.mat a i j)) : Dyadic P := by
  choose k hk using fun t : A × Q × Q =>
    (h t.1 t.2.1 t.2.2).nat (P.nonneg _ _ _)
  refine ⟨Finset.univ.sup k,fun a i j => ?_⟩
  exact widen (hk (a,i,j)) (Finset.le_sup (f:=k) (Finset.mem_univ _))


end TrialMachine
