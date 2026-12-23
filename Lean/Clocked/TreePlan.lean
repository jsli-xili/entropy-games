import Clocked.Template
import Clocked.Plan

/-! Compilation of the template. The projection forgets timer values
    at the two absorbing states of the augmented automaton. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
abbrev Tag (F : Type) (d : ℕ) :=
  ((Σ i : Fin (d+1), Tree (F × Bool) i.val) × Fin 3) ⊕ F × Bool

variable {F R : Type} {d k : ℕ} (C : Template F d)

def branch (h : k ≤ d) (T : Tree (F × Bool) k) (r : Fin 3) : Tag F d :=
  inl (⟨⟨k,Nat.lt_succ_of_le h⟩,T⟩,r)

def ends : Leaf (F × Bool) → Target (Tag F d) × Target (Tag F d)
  | none => (inr (inr (C.start,false),some true),inl none)
  | some none => (inl (some false),inl (some true))
  | some (some (q,b)) => (inr (inr (q,false),some b),inr (inr (q,true),some b))

def splitTree : {k : ℕ} → k ≤ d → Tree (F × Bool) k → Bool →
    Target (Tag F d) × Target (Tag F d)
  | 0,_,T,_ => ends C (T emptyBits emptyBits)
  | k+1,h,T,a =>
    (inr (branch (by omega : k ≤ d) (child T a false) 0,none),
     inr (branch (by omega : k ≤ d) (child T a true) 1,none))

def plan : Plan (Tag F d) where
  root h r := branch le_rfl (C.tree h C.start) r
  pair
    | inl (⟨i,T⟩,_),_,a => splitTree C (Nat.le_of_lt_succ i.isLt) T a
    | inr (q,_),h,_ =>
      (inr (branch le_rfl (C.tree h q) 0,none),inr (branch le_rfl (C.tree h q) 1,none))

variable (x : ℕ) (φ : F → Time x → R) (L : Plant R d)

def projectNode : Vertex (Tag F d) x → Node R d
  | inl b => inr (inr b)
  | inr (inl (⟨i,T⟩,r),t) =>
      stage (Nat.le_of_lt_succ i.isLt) (projectTree x φ t T) r
  | inr (inr (q,b),t) => carry (φ q t) b

variable (hc : Covers x φ C L)
include hc

theorem home_map (r : Fin 3) :
    projectNode x φ (home (plan C) x r) = rootNode L L.start r := by
  change stage le_rfl (projectTree x φ (full x)
    (C.tree (decide (0 < (full x).val)) C.start)) r = _
  rw [hc.tree,hc.init];rfl

theorem split_map (t : Time x) (h : k ≤ d) (T : Tree (F × Bool) k) (a : Bool) :
    Prod.map (projectNode x φ) (projectNode x φ)
      (Prod.map (sendTo x t) (sendTo x t) (splitTree C h T a)) =
    stagePair L h (projectTree x φ t T) a := by
  cases k with
  | zero =>
    rw [splitTree,stagePair,projectTree]
    cases he : T emptyBits emptyBits with
    | none => exact congrArg (fun q => (carry (d:=d) q false,shared)) hc.init
    | some l =>
      rcases l with _ | ⟨q,b⟩ <;> rfl
  | succ k => rfl

theorem pair_map (i : Vertex (Tag F d) x) (a : Bool) :
    Prod.map (projectNode x φ) (projectNode x φ) (routes (plan C) x i a) =
      wiringPair L (projectNode x φ i) a := by
  rcases i with (_ | b) | ⟨(⟨⟨i,T⟩,r⟩ | ⟨q,b⟩),t⟩
  · exact congrArg₂ Prod.mk (home_map C x φ L hc 0) (home_map C x φ L hc 1)
  · rfl
  · exact split_map C x φ L hc t (Nat.le_of_lt_succ i.isLt) T a
  · change (stage le_rfl (projectTree x φ t (C.tree (decide (0 < t.val)) q)) 0,
      stage le_rfl (projectTree x φ t (C.tree (decide (0 < t.val)) q)) 1) = _
    rw [hc.tree];rfl

theorem extra_map (m : Mode) :
    projectNode x φ (extra (plan C) x m) = third L m := by
  cases m
  · exact home_map C x φ L hc 2
  · rfl

theorem sound (m : Mode) : Sound (plan C) x m := by
  let f := projectNode (d:=d) x φ
  have row (i : Vertex (Tag F d) x) (a : Bool) :=
    pair_map C x φ L hc i a
  constructor
  · intro i a e
    apply (wiring L m).separate (f i) a
    change (wiringPair L (projectNode x φ i) a).1 = (wiringPair L (projectNode x φ i) a).2
    rw [← row]
    exact congrArg f e
  · intro e
    apply (wiring L m).fresh₁
    exact (home_map C x φ L hc 0).symm.trans ((congrArg f e).trans (extra_map C x φ L hc m))
  · intro e
    apply (wiring L m).fresh₂
    exact (home_map C x φ L hc 1).symm.trans ((congrArg f e).trans (extra_map C x φ L hc m))

theorem projects (m : Mode) :
    Hom (wires (plan C) x (sound C x φ L hc m)) (wiring L m) (projectNode x φ) := by
  refine ⟨?_,extra_map C x φ L hc m,pair_map C x φ L hc⟩
  rintro (b | ⟨(⟨⟨i,T⟩,r⟩ | ⟨q,b⟩),t⟩) <;>
    simp [projectNode,wires,wiring,stage,carry,shared]

end Clocked
