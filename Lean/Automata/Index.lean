import Automata.Certificate

/-! A concrete program index. Counter and control cardinalities are
    stored minus one. Each state has a list of commands, each containing
    a tag, a register and a successor. Out-of-range registers and states
    are reduced modulo the indicated positive sizes. Missing transitions
    are disabled. Counter zero is the unary input register. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false

abbrev Item := ℕ × ℕ × ℕ
abbrev Program := ℕ × ℕ × ℕ × ℕ × List Bool × List (List Item)

def finite (k v : ℕ) : Fin (k+1) := ⟨v%(k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def command (k : ℕ) (v : Item) : Cmd (Fin (k+1)) :=
  match v.1 with
  | 1 => .plus (finite k v.2.1) false
  | 2 => .minus (finite k v.2.1)
  | 3 => .test (finite k v.2.1)
  | 4 => .plus (finite k v.2.1) true
  | _ => .block

def instruction (p : Program) (x a : ℕ) : Item :=
  ((p.2.2.2.2.2).getD x []).getD a (0,0,0)

def program (p : Program) :
    Machine (Fin (p.1+1)) (Fin (p.2.1+1)) (Fin p.2.2.1) where
  counters := List.finRange _
  covers := by simp
  start := finite _ p.2.2.2.1
  cmd x a := command _ (instruction p x.val a.val)
  target x a := finite _ (instruction p x.val a.val).2.2
  halt x := p.2.2.2.2.1.getD x.val false

def item {k n : ℕ} (cmd : Cmd (Fin (k+1))) (x : Fin (n+1)) : Item :=
  match cmd with
  | .block => (0,0,x.val)
  | .plus i false => (1,i.val,x.val)
  | .minus i => (2,i.val,x.val)
  | .test i => (3,i.val,x.val)
  | .plus i true => (4,i.val,x.val)

variable {k n m : ℕ} (M : Machine (Fin (k+1)) (Fin (n+1)) (Fin m))

def pack : Program :=
  (k,n,m,M.start.val,List.ofFn M.halt,
    List.ofFn fun x => List.ofFn fun a => item (M.cmd x a) (M.target x a))

theorem at_ofFn {B : Type} {m : ℕ} (f : Fin m → B) (x : Fin m) (d : B) :
    (List.ofFn f).getD x.val d = f x := by simp [List.getD]

theorem row_roundtrip (x : Fin (n+1)) (a : Fin m) :
    instruction (pack M) x.val a.val = item (M.cmd x a) (M.target x a) := by
  simp only [instruction,pack,at_ofFn]

theorem finite_val (v : Fin (k+1)) : finite k v.val = v := by
  ext
  simp [finite,Nat.mod_eq_of_lt v.isLt]

theorem program_roundtrip (hc : M.counters = List.finRange (k+1)) :
    program (pack M) = M := by
  have hs : (program (pack M)).start = M.start := finite_val _
  have hu : (program (pack M)).cmd = M.cmd := by
    funext (x : Fin (n+1)) (a : Fin m)
    change command k (instruction (pack M) x.val a.val) = _
    rw [row_roundtrip]
    cases M.cmd x a with
    | plus j b => cases b <;> simp [item,command,finite_val]
    | _ => simp [item,command,finite_val]
  have ht : (program (pack M)).target = M.target := by
    funext (x : Fin (n+1)) (a : Fin m)
    change finite n (instruction (pack M) x.val a.val).2.2 = _
    rw [row_roundtrip]
    cases M.cmd x a with
    | plus j b => cases b <;> simp [item,finite_val]
    | _ => simp [item,finite_val]
  have hh : (program (pack M)).halt = M.halt := by
    funext (x : Fin (n+1))
    change (List.ofFn M.halt).getD x.val false = _
    exact at_ofFn _ _ _
  have hm {B C : Machine (Fin (k+1)) (Fin (n+1)) (Fin m)}
      (h₁ : B.counters = C.counters) (h₂ : B.start = C.start)
      (h₃ : B.cmd = C.cmd) (h₄ : B.target = C.target) (h₅ : B.halt = C.halt) : B = C := by
    cases B;cases C
    simp only at *
    subst_vars
    rfl
  exact hm hc.symm hs hu ht hh

end TrialMachine
