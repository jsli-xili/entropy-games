import Clocked.Lift

/-! A branching block is described by a fixed tree. Its leaves carry
    a state and a clock instruction. Only the root reads the zero test. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
variable {F R : Type} {d k : ℕ}

structure Template (F : Type) (d : ℕ) where
  start : F
  tree : Bool → F → Tree (F × Bool) d

variable (x : ℕ) (φ : F → Time x → R)

def projectTree (t : Time x) (T : Tree (F × Bool) k) : Tree R k :=
  fun u v => (T u v).map (Option.map fun p => φ p.1 (stepTime x p.2 t))

structure Covers (C : Template F d) (L : Plant R d) : Prop where
  init : φ C.start (full x) = L.start
  tree : ∀ q t, projectTree x φ t (C.tree (decide (0 < t.val)) q) = L.tree (φ q t)

variable {Q A B : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q (Option A)) (D : Driver A B)
  (Y : Source (fixedPFA P D) d)

def scheme : Template (Base Q) d where
  start := inl P.start
  tree h q u v :=
    match (Y.read u).map Prod.snd with
    | none => if (augment P).final q then none else some none
    | some a => some (some (Y.draw (active q h,a) q v,restartAt D (active q h) a))

theorem covers :
    Covers x (fun q t => put x t q) (scheme P D Y)
      (compiler _ (lifted P D x Y)) := by
  refine ⟨rfl,?_⟩
  intro q t
  funext u v
  have hf : (augment (timed P D x)).final (put x t q) = (augment P).final q := by
    cases q <;> rfl
  simp only [projectTree,scheme,compiler,lifted,hf]
  cases he : (Y.read u).map Prod.snd with
  | none => cases (augment P).final q <;> rfl
  | some a =>
    simp only [Option.map_some]
    exact congrArg (fun y => some (some y)) (pick_at P D x Y a t q v).symm

end Clocked
