import Automata.Weights

/-! The working states are on the left, together with a waiting state.
    The two states on the right encode irrevocable decisions. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

open Sum

abbrev State (Q : Type) := Option Q ⊕ Bool

def fill (v : Q → ℚ) : Option Q → ℚ
  | none => 1 - ∑ i, v i
  | some i => v i

theorem fill_ok {v : Q → ℚ} (h : ∀ i, Coeff (v i)) (hs : (∑ i, v i) ≤ 1) (q : Option Q) :
    Coeff (fill v q) := by
  cases q with
  | none => exact (Coeff.sum v h).complement hs
  | some i => exact h i

theorem fill_sum (v : Q → ℚ) : ∑ q, fill v q = 1 := by
  rw [Fintype.sum_option]
  simp [fill]

variable (W : Weights Q A)

def next : Option A → State Q → State Q → ℚ
  | _, inr b, inr c => if c = b then 1 else 0
  | _, inr _, inl _ => 0
  | some _, inl none, inl none => 1
  | some _, inl none, _ => 0
  | some a, inl (some i), inl q => fill (W.step a i) q
  | some _, inl (some _), inr _ => 0
  | none, inl none, inl q => fill W.initial q
  | none, inl none, inr _ => 0
  | none, inl (some i), inl q =>
      (1 - (W.out true i + W.out false i)) * fill W.initial q
  | none, inl (some i), inr b => W.out b i

theorem next_ok (h : Small W) (a : Option A) (x y : State Q) :
    Coeff (next W a x y) := by
  cases x with
  | inr b =>
    cases y with
    | inl _ => exact Coeff.zero
    | inr c => simp only [next];split <;> first | exact Coeff.one | exact Coeff.zero
  | inl x =>
    have hπ := fill_ok W.iniOK h.initial
    cases a with
    | none =>
      cases x with
      | none =>
        cases y with
        | inl q => exact hπ q
        | inr _ => exact Coeff.zero
      | some i =>
        cases y with
        | inl q =>
          exact (((W.outOK true i).add (W.outOK false i)).complement (h.out i)).mul (hπ q)
        | inr b => exact W.outOK b i
    | some a =>
      cases x with
      | none =>
        cases y with
        | inl q => cases q;exact Coeff.one;exact Coeff.zero
        | inr _ => exact Coeff.zero
      | some i =>
        cases y with
        | inl q => exact fill_ok (W.stepOK a i) (h.step a i) q
        | inr _ => exact Coeff.zero

theorem next_sum (a : Option A) (x : State Q) : ∑ y, next W a x y = 1 := by
  rw [Fintype.sum_sum_type]
  cases x with
  | inr b => simp [next]
  | inl x =>
    cases a with
    | none =>
      cases x with
      | none => simp [next,fill]
      | some i =>
        simp only [next,← Finset.mul_sum,fill_sum,Fintype.sum_bool]
        ring
    | some a =>
      cases x with
      | none => simp [next,Fintype.sum_option]
      | some i => simp [next,fill]

def core (h : Small W) : PFA (State Q) (Option A) where
  mat a := Matrix.of (next W a)
  start := inl none
  final := Sum.elim (fun _ => false) id
  nonneg a x y := (next_ok W h a x y).1
  stochastic := next_sum W

theorem core_step (h : Small W) (a : Option A) (x : State Q) (w : List (Option A)) :
    prob (core W h) x (a::w) = ∑ y, next W a x y * prob (core W h) y w := by
  rw [prob]
  rfl

end TrialMachine
