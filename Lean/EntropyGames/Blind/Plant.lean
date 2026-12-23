import EntropyGames.Blind.Wiring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-! During a block, the same bit is supplied at every active node. The second
    argument of a tree records the branch choices, each of normalized mass 1/2.
    The tag distinguishes children even when the residual trees agree. -/
namespace EntropyGames.Blind
set_option autoImplicit false

abbrev Bits (k : ℕ) := Fin k → Bool
abbrev Leaf (Q : Type) := Option (Option Q)
abbrev Tree (Q : Type) (k : ℕ) := Bits k → Bits k → Leaf Q
abbrev Node (Q : Type) (d : ℕ) :=
  ((Σ i : Fin (d+1), Tree Q i.val) × Fin 3) ⊕ (Q × Bool) ⊕ Option Bool

structure Plant (Q : Type) (d : ℕ) where
  start : Q
  tree : Q → Tree Q d

variable {Q : Type} {d k : ℕ}

def stage (h : k ≤ d) (T : Tree Q k) (r : Fin 3) : Node Q d :=
  Sum.inl (⟨⟨k,Nat.lt_succ_of_le h⟩,T⟩,r)

def carry (q : Q) (b : Bool) : Node Q d := Sum.inr (.inl (q,b))
def dead (b : Bool) : Node Q d := Sum.inr (.inr (some b))
def shared : Node Q d := Sum.inr (.inr none)

def headBit (b : Bool) (u : Bits k) : Bits (k+1) := Fin.cons b u
def emptyBits : Bits 0 := Fin.elim0

def child (T : Tree Q (k+1)) (a b : Bool) : Tree Q k :=
  fun u v => T (headBit a u) (headBit b v)

variable (D : Plant Q d)

def rootNode (i : Q) (r : Fin 3) : Node Q d := stage le_rfl (D.tree i) r

def leafPair : Leaf Q → Node Q d × Node Q d
  | none => (carry D.start false,shared)
  | some none => (dead false,dead true)
  | some (some i) => (carry i false,carry i true)

def stagePair : {k : ℕ} → k ≤ d → Tree Q k → Bool → Node Q d × Node Q d
  | 0, _, T, _ => leafPair D (T emptyBits emptyBits)
  | k+1, h, T, a => (stage (by omega : k ≤ d) (child T a false) 0,
      stage (by omega : k ≤ d) (child T a true) 1)

def wiringPair : Node Q d → Bool → Node Q d × Node Q d
  | .inl (⟨i,T⟩,_),a => stagePair D (k:=i.val) (Nat.le_of_lt_succ i.isLt) T a
  | .inr (.inl (q,_)),_ => (rootNode D q 0,rootNode D q 1)
  | .inr (.inr none),_ => (rootNode D D.start 0,rootNode D D.start 1)
  | .inr (.inr (some _)),_ => (dead false,dead true)

def third : Mode → Node Q d
  | .amplify => rootNode D D.start 2
  | .deposit => dead false

theorem stage_sep (h : k ≤ d) (T : Tree Q k) (a : Bool) :
    (stagePair D h T a).1 ≠ (stagePair D h T a).2 := by
  cases k with
  | zero =>
    rw [stagePair]
    cases he : T emptyBits emptyBits with
    | none => simp [leafPair,carry,shared]
    | some v => cases v <;> simp [leafPair,dead,carry]
  | succ k =>
    rw [stagePair]
    intro he
    exact (by decide : (0:Fin 3) ≠ 1) (congrArg Prod.snd (Sum.inl.inj he))

def wiring (m : Mode) : Wiring (Node Q d) where
  pair := wiringPair D
  z := shared
  extra := third D m
  separate := by
    rintro (⟨⟨i,T⟩,r⟩ | (⟨q,b⟩ | (_ | b))) a
    · exact stage_sep D (Nat.le_of_lt_succ i.isLt) T a
    · simp [wiringPair,rootNode,stage]
    · simp [wiringPair,rootNode,stage]
    · simp [wiringPair,dead]
  fresh₁ := by cases m <;> simp [shared,wiringPair,third,rootNode,stage,dead]
  fresh₂ := by cases m <;> simp [shared,wiringPair,third,rootNode,stage,dead]


instance nodeEq [DecidableEq Q] : DecidableEq (Node Q d) := by
  letI : DecidableEq (Σ i : Fin (d+1), Tree Q i.val) := inferInstance
  unfold Node
  infer_instance

variable [Fintype Q] [DecidableEq Q]

def binary (m : Mode) : Arena (Node Q d) Bool := wireGame (wiring D m)

theorem binary_rows (m : Mode) :
    (∀ a i j, (binary D m).mat a i j = 0 ∨ (binary D m).mat a i j = 1) ∧
    (∀ a i, ∑ j, (binary D m).mat a i j =
      if i = shared ∧ a = true then 3 else 2) :=
  ⟨fun a i j => unit_weight (wiring D m) i j a,fun a i => wire_degree (wiring D m) a i⟩

end EntropyGames.Blind
