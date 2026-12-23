import Automata.Events

/-! The finite states store only two modes for deterministic charging
    and one bit per slot for the squared weights. -/
namespace TrialMachine
open AppendixTrials
open Sum
set_option autoImplicit false
variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Phase (K : Type) := Bool ⊕ (K → Bool)
abbrev Port := Option Bool

def port : Phase K → Port
  | inl false => some true
  | inl true => none
  | inr _ => some false

def spot {X : Type} [DecidableEq X] (i j : X) : ℚ := if j = i then 1 else 0

theorem spot_sum {X : Type} [Fintype X] [DecidableEq X] (i : X) (f : X → ℚ) :
    ∑ j, spot i j * f j = f i := by simp [spot,ite_mul]

theorem spot_ok {X : Type} [DecidableEq X] (i j : X) : Coeff (spot i j) := by
  unfold spot;split;exact Coeff.one;exact Coeff.zero

def move : Event K → Phase K → Phase K → ℚ
  | .input, inl true, j => (1/2) * spot (inl true) j
  | .input, i, j => spot i j
  | .tick _ _, inl b, j => (1/2) * spot (inl b) j
  | .tick k b, inr f, j => (if f k = b then 1/4 else 1) * spot (inr f) j
  | .openSlot _, inl b, j => spot (inl b) j
  | .openSlot k, inr f, j =>
    (1/2) * (spot (inr (Function.update f k true)) j + spot (inr (Function.update f k false)) j)

theorem move_ok (a : Event K) (i j : Phase K) : Coeff (move a i j) := by
  have half : Coeff (1/2) := ⟨by norm_num,1,1,by norm_num⟩
  have quarter : Coeff (1/4) := ⟨by norm_num,2,1,by norm_num⟩
  unfold move
  split
  · exact half.mul (spot_ok _ _)
  · exact spot_ok _ _
  · exact half.mul (spot_ok _ _)
  · apply Coeff.mul _ (spot_ok _ _);split;exact quarter;exact Coeff.one
  · exact spot_ok _ _
  · exact half.mul ((spot_ok _ _).add (spot_ok _ _))

def finish (o : Port) (i : Phase K) : ℚ := if port i = o then 1 else 0

noncomputable def amount (z : Tape K) : Phase K → ℝ
  | inl false => leftScore z
  | inl true => charge z.n * leftScore z
  | inr f => rightScore z f

omit [DecidableEq K] in
theorem amount_start (i : Phase K) : amount initialTape i = 1 := by
  have h (b : Bool) : select b (0,0) = 0 := by cases b <;> rfl
  rcases i with (_|_)|f <;>
    simp [amount,initialTape,leftScore,rightScore,both,chosen,h,weights,charge]

noncomputable def score (z : Tape K) (o : Port) (i : Phase K) :=
  if port i = o then amount z i else 0

theorem move_score (a : Event K) (i : Phase K) (g : Phase K → ℚ)
    (z : Tape K) (o : Port) (hg : ∀ j, (g j : ℝ) = score z o j) :
    ((∑ j, move a i j * g j : ℚ) : ℝ) = score (applyEvent a z) o i := by
  have h₁ : leftScore (applyEvent .input z) = leftScore z := rfl
  have h₂ (f : K → Bool) : rightScore (applyEvent .input z) f = rightScore z f := rfl
  have h₃ : (applyEvent .input z).n = z.n + 1 := rfl
  have h₄ (k : K) (b : Bool) : (applyEvent (.tick k b) z).n = z.n := rfl
  have h₅ (k : K) : (applyEvent (.openSlot k) z).n = z.n := rfl
  rcases i with (_|_)|f <;> cases a <;>
    simp only [move,mul_assoc,add_mul,Finset.sum_add_distrib,← Finset.mul_sum,spot_sum] <;>
    push_cast <;>
    simp only [hg,score,port,amount,h₁,h₂,h₃,h₄,h₅,charge_succ,left_tick,right_tick,
      left_open,right_open] <;>
    split_ifs <;> simp_all only [↓reduceIte] <;> ring

end TrialMachine
