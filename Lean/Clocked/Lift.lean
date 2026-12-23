import Clocked.Product

/-! A single sampler works for every reload value. The sampler only
    sees whether the clock is positive. Its target carries one bit
    indicating whether to reload the clock. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
variable {Q A B : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q (Option A)) (D : Driver A B)

abbrev Base (Q : Type) := Q ⊕ Bool
abbrev Act (B : Type) := Option B ⊕ Bool
abbrev Aug (Q : Type) (x : ℕ) := (Q × Time x) ⊕ Bool

def fixedAction (h : Bool) : Act B → Act A
  | inl a => inl (sendAt D h a)
  | inr b => inr b

def restartAt (h : Bool) : Act B → Bool
  | inl a => reload D h a
  | inr _ => true

def fixedPFA : PFA (Base Q) (Bool × Act B) where
  start := (augment P).start
  final := (augment P).final
  mat a := (augment P).mat (fixedAction D a.1 a.2)
  stochastic _ := (augment P).stochastic _
  nonneg _ := (augment P).nonneg _

theorem fixed_dyadic (hp : Dyadic P) : Dyadic (fixedPFA P D) := by
  obtain ⟨k,hk⟩ := dyadic_augment P hp
  exact ⟨k,fun a i j => hk (fixedAction D a.1 a.2) i j⟩

variable (x : ℕ)

def put (t : Time x) : Base Q → Aug Q x
  | inl q => inl (q,t)
  | inr b => inr b

def strip : Aug Q x → Base Q
  | inl q => inl q.1
  | inr b => inr b

def timeOf : Aug Q x → Time x
  | inl q => q.2
  | inr _ => 0

def active (q : Base Q) (h : Bool) := q.elim (fun _ => h) (fun _ => false)

theorem lifted_sum (a : Act B) (q : Base Q) (t : Time x) (g : Aug Q x → ℚ) :
    let h := active q (decide (0 < t.val))
    (∑ j, (augment (timed P D x)).mat a (put x t q) j * g j) =
      ∑ j, (fixedPFA P D).mat (h,a) q j *
         g (put x (stepTime x (restartAt D h a) t) j) := by
  intro h
  cases a with
  | inl a =>
    cases q with
    | inl q =>
      have hh : h = decide (0 < t.val) := rfl
      rw [hh]
      simp only [Fintype.sum_sum_type,fixedPFA,augment,put,Matrix.of_apply,fixedAction,
        augmentedEntry,zero_mul,Finset.sum_const_zero,add_zero]
      exact timed_sum P D x a q t (fun j => g (inl j))
    | inr b =>
      simp [Fintype.sum_sum_type,fixedPFA,augment,put,fixedAction,augmentedEntry]
  | inr b =>
    cases b
    · change _ = ∑ j, (augment P).mat (inr false) q j * _
      rw [restart,restart]
      rfl
    · change _ = ∑ j, (augment P).mat (inr true) q j * _
      rw [fair,fair]
      rfl

variable {d : ℕ} (Y : Source (fixedPFA P D) d)

def pick (a : Act B) (q : Aug Q x) (b : Bits d) : Aug Q x :=
  let h := decide (0 < (timeOf x q).val)
  put x (stepTime x (restartAt D h a) (timeOf x q)) (Y.draw (h,a) (strip x q) b)

def lifted : Source (augment (timed P D x)) d where
  read u := (Y.read u).map Prod.snd
  onto := by
    intro a
    obtain ⟨u,hu⟩ := Y.onto (a.map fun a => (false,a))
    exact ⟨u,by dsimp only;rw [hu];cases a <;> rfl⟩
  draw := pick P D x Y
  law a i g := by
    have h := lifted_sum P D x a (strip x i) (timeOf x i) g
    have he : put x (timeOf x i) (strip x i) = i := by cases i <;> rfl
    have hf : active (strip x i) (decide (0 < (timeOf x i).val)) =
        decide (0 < (timeOf x i).val) := by cases i <;> rfl
    dsimp only at h
    rw [he,hf] at h
    rw [h]
    exact Y.law _ _ (fun j => g (put x (stepTime x
      (restartAt D (decide (0 < (timeOf x i).val)) a) (timeOf x i)) j))

theorem fake_draw (a : Option B) (b : Bool) (v : Bits d) :
    Y.draw (false,inl a) (inr b) v = inr b := by
  let g : Base Q → ℚ := fun y => if y = inr b then 0 else 1
  have hh := Y.law (false,inl a) (inr b) g
  have hr : (∑ j, (fixedPFA P D).mat (false,inl a) (inr b) j * g j) = 0 := by
    cases b <;> simp [g,fixedPFA,augment,fixedAction,augmentedEntry,Fintype.sum_sum_type]
  rw [average_sum,hr] at hh
  have he := (div_eq_zero_iff.mp hh).resolve_right (by positivity)
  have hnn (u : Bits d) (_ : u ∈ Finset.univ) :
      0 ≤ g (Y.draw (false,inl a) (inr b) u) := by
    dsimp [g];split <;> norm_num
  have hv := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp he v (Finset.mem_univ v)
  by_contra hn
  simp [g,hn] at hv

theorem pick_at (a : Act B) (t : Time x) (q : Base Q) (v : Bits d) :
    let h := active q (decide (0 < t.val))
    pick P D x Y a (put x t q) v =
      put x (stepTime x (restartAt D h a) t) (Y.draw (h,a) q v) := by
  cases q with
  | inl q => rfl
  | inr b =>
    cases a with
    | inr _ => rfl
    | inl a =>
      change put x _ (Y.draw (false,inl a) (inr b) v) =
        put x _ (Y.draw (false,inl a) (inr b) v)
      rw [fake_draw]
      rfl

end Clocked
