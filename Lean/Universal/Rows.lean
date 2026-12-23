import Universal.Core
import Automata.Index
import Automata.Unary

/-! Row zero is the only halting state. Positive row numbers use their
    two entries verbatim, through the public program decoder. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

abbrev Row := List Item
abbrev Rows := List Row

def bundle (r : ℕ) (L : Rows) (pc : ℕ) : Program :=
  (r,L.length,2,pc,[true],[]::L)

def bank (r : ℕ) (L : Rows) (e : ℕ) :
    Machine (Fin (r+1)) (Fin (L.length+1)) (Fin 2) :=
  program (bundle r L e)

def cut (r : ℕ) (s : Store) : Fin (r+1) → ℕ := fun i => s i.val

def H (r : ℕ) (L : Rows) (e pc : ℕ) (s : Store) :=
  halts (bank r L e) (finite L.length pc) (cut r s)

theorem cut_up (r : ℕ) (s : Store) {i : ℕ} (hi : i ≤ r) :
    up (cut r s) (finite r i) = cut r (up s i) := by
  funext j
  have he : j = finite r i ↔ j.val = i := by
    rw [Fin.ext_iff];simp [finite,Nat.mod_eq_of_lt (show i < r+1 by omega)]
  simp only [up,Function.update_apply,he,cut]
  simp [finite,Nat.mod_eq_of_lt (show i < r+1 by omega)]

theorem cut_down (r : ℕ) (s : Store) {i : ℕ} (hi : i ≤ r) :
    down (cut r s) (finite r i) = cut r (down s i) := by
  funext j
  have he : j = finite r i ↔ j.val = i := by
    rw [Fin.ext_iff];simp [finite,Nat.mod_eq_of_lt (show i < r+1 by omega)]
  simp only [down,Function.update_apply,he,cut]
  simp [finite,Nat.mod_eq_of_lt (show i < r+1 by omega)]

theorem cut_val (r : ℕ) (s : Store) {i : ℕ} (hi : i ≤ r) :
    cut r s (finite r i) = s i := by
  simp [cut,finite,Nat.mod_eq_of_lt (show i < r+1 by omega)]

def At (L : Rows) (pc : ℕ) (row : Row) := ∃ j, pc = j+1 ∧ L[j]? = some row

variable {r pc : ℕ} {L : Rows} {row : Row}

theorem at_spec (h : At L pc row) (r e : ℕ) :
    (bank r L e).halt (finite L.length pc) = false ∧
    ∀ a : Fin 2, (bank r L e).cmd (finite L.length pc) a =
      command r (row.getD a.val (0,0,0)) ∧
      (bank r L e).target (finite L.length pc) a =
        finite L.length (row.getD a.val (0,0,0)).2.2 := by
  obtain ⟨j,rfl,hj⟩ := h
  have hl : j < L.length := by
    by_contra! hn
    rw [List.getElem?_eq_none hn] at hj
    contradiction
  have he : (finite L.length (j+1)).val = j+1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · change [true].getD (finite L.length (j+1)).val false = false
    rw [he];simp [List.getD]
  intro a
  have hh : instruction (bundle r L e) (finite L.length (j+1)).val a.val =
      row.getD a.val (0,0,0) := by
    rw [he];simp [bundle,instruction,List.getD,hj]
  rw [← hh]
  exact ⟨rfl,rfl⟩

def goOn {I X A : Type} [DecidableEq I] (M : Machine I X A)
    (c : I → ℕ) (y : X) : Cmd I → Prop
  | .plus i _ => halts M y (up c i)
  | .minus i => 0 < c i ∧ halts M y (down c i)
  | .test i => c i = 0 ∧ halts M y c
  | .block => False

theorem unfold_halts {I X A : Type} [DecidableEq I] (M : Machine I X A)
    (x : X) (c : I → ℕ) :
    halts M x c ↔ (M.halt x = true ∧ c = 0) ∨ ∃ a, goOn M c (M.target x a) (M.cmd x a) := by
  constructor
  · rintro ⟨n,h⟩
    cases h with
    | stop hh => exact .inl ⟨hh,rfl⟩
    | @plus _ _ _ a _ _ ha ht => exact .inr ⟨a,by rw [ha];exact ⟨_,ht⟩⟩
    | @minus _ _ _ a _ ha hc ht => exact .inr ⟨a,by rw [ha];exact ⟨hc,_,ht⟩⟩
    | @test _ _ _ a _ ha hc ht => exact .inr ⟨a,by rw [ha];exact ⟨hc,_,ht⟩⟩
  · rintro (⟨hh,rfl⟩|⟨a,ha⟩)
    · exact ⟨_,.stop hh⟩
    cases he : M.cmd x a with
    | block => rw [he,goOn] at ha;exact ha.elim
    | plus i b =>
      rw [he,goOn] at ha
      obtain ⟨n,hn⟩ := ha
      exact ⟨_,.plus he hn⟩
    | minus i =>
      rw [he,goOn] at ha
      obtain ⟨hc,n,hn⟩ := ha
      exact ⟨_,.minus he hc hn⟩
    | test i =>
      rw [he,goOn] at ha
      obtain ⟨hc,n,hn⟩ := ha
      exact ⟨_,.test he hc hn⟩

end CounterCompiler
