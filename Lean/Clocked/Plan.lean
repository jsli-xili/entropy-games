import Clocked.Schedule

/-! Three distinguished vertices and a finite set of labels, each
    repeated at every timer value. An instruction keeps the timer,
    decrements it, or reloads it. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
abbrev Vertex (S : Type) (x : ℕ) := Option Bool ⊕ S × Time x
abbrev Target (S : Type) := Option Bool ⊕ S × Option Bool

structure Plan (S : Type) where
  root : Bool → Fin 3 → S
  pair : S → Bool → Bool → Target S × Target S

variable {S : Type} (C : Plan S) (x : ℕ)

def sendTo (t : Time x) : Target S → Vertex S x
  | inl b => inl b
  | inr (q,b) => inr (q,b.elim t (fun b => stepTime x b t))

def home (r : Fin 3) : Vertex S x := inr (C.root (decide (0 < x)) r,full x)

def routes : Vertex S x → Bool → Vertex S x × Vertex S x
  | inl none,_ => (home C x 0,home C x 1)
  | inl (some _),_ => (inl (some false),inl (some true))
  | inr (q,t),a =>
      Prod.map (sendTo x t) (sendTo x t) (C.pair q (decide (0 < t.val)) a)

def extra : Mode → Vertex S x
  | .amplify => home C x 2
  | .deposit => inl (some false)

structure Sound (m : Mode) : Prop where
  sep : ∀ i a, (routes C x i a).1 ≠ (routes C x i a).2
  one : home C x 0 ≠ extra C x m
  two : home C x 1 ≠ extra C x m

variable {m : Mode} (h : Sound C x m)

def wires : Wiring (Vertex S x) where
  pair := routes C x
  z := inl none
  extra := extra C x m
  separate := h.sep
  fresh₁ := h.one
  fresh₂ := h.two

structure Hom {U V : Type} (W : Wiring U) (Z : Wiring V) (π : U → V) : Prop where
  special : ∀ i, π i = Z.z ↔ i = W.z
  add : π W.extra = Z.extra
  pair : ∀ i a, Prod.map π π (W.pair i a) = Z.pair (π i) a

end Clocked
