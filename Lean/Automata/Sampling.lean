import Automata.Enumerate

/-! Search for one bit depth and use the sorted enumeration of tickets.
    All data in the source, including the decoder and sample map, are
    defined functions of the stochastic matrices and finite encodings. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable [Fintype A] (P : PFA Q A)

def tickets (d : ℕ) (a : A) (i j : Q) := ⌊P.mat a i j * 2^d⌋₊

def ready (d : ℕ) :=
  Fintype.card (Option A) ≤ 2^d ∧
    ∀ a i j, P.mat a i j = (tickets P d a i j : ℚ)/2^d

def checkAll {T : Type} [Fintype T] {p : T → Prop} (f : ∀ i, Decidable (p i)) :
    Decidable (∀ i, p i) :=
  letI : DecidablePred p := f
  inferInstance

instance (d : ℕ) : Decidable (ready P d) := by
  unfold ready
  exact @instDecidableAnd _ _ inferInstance
    (checkAll fun a => checkAll fun i => checkAll fun j => decEq _ _)

theorem eventually_ready (hp : Dyadic P) : ∃ d, ready P d := by
  obtain ⟨k,hk⟩ := hp
  let d := k + Fintype.card (Option A)
  refine ⟨d,(Nat.le_add_left _ _).trans (Nat.lt_two_pow_self (n:=d)).le,?_⟩
  intro a i j
  obtain ⟨t,ht⟩ := widen (hk a i j) (show k ≤ d from Nat.le_add_right _ _)
  rw [tickets,ht,div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]

def depth (hp : Dyadic P) : ℕ := Nat.find (eventually_ready P hp)

theorem ticket_sum {d : ℕ} (hd : ready P d) (a : A) (i : Q) :
    ∑ j, tickets P d a i j = 2^d := by
  have hs := P.stochastic a i
  simp only [hd.2,div_eq_mul_inv,← Finset.sum_mul] at hs
  rw [← div_eq_mul_inv,div_eq_iff (by positivity),one_mul] at hs
  exact_mod_cast hs

variable [Encodable Q] [Encodable A]

def alloc {d : ℕ} (hd : ready P d) (a : A) (i : Q) :
    Bits d ≃ Σ j, Fin (tickets P d a i j) :=
  matchCard (by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Fintype.card_sigma,
      ticket_sum P hd])

def sourceAt {d : ℕ} (hd : ready P d) : Source P d where
  read := coverMap (by simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hd.1)
  onto := cover_onto _
  draw a i b := (alloc P hd a i b).1
  law a i g := by
    rw [average_sum,(alloc P hd a i).sum_comp (fun x => g x.1),Fintype.sum_sigma,
      div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hd.2]
    ring

def sampled (hp : Dyadic P) : Source P (depth P hp) :=
  sourceAt P (Nat.find_spec (eventually_ready P hp))

end TrialMachine
