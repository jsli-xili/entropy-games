import Universal.Hierarchy

/-! A fixed finite alphabet with one loading letter. The counter is reloaded
    after every internal separator and every end-of-trial delimiter. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {A B : Type}

structure Driver (A B : Type) where
  pad : A
  send : B → A
  sep : B → Bool

variable (D : Driver A B) (x : ℕ)

abbrev Time (x : ℕ) := Fin (x+1)
def full : Time x := ⟨x,by omega⟩
def lower (t : Time x) : Time x := ⟨t.val-1,by omega⟩
def stepTime (b : Bool) (t : Time x) : Time x := if b then full x else lower x t

def sendAt (active : Bool) (a : Option B) : Option A :=
  if active then some D.pad else a.map D.send

def reload (active : Bool) (a : Option B) : Bool :=
  if active then false else a.elim true D.sep

def out (t : Time x) : List (Option B) → List (Option A)
  | [] => []
  | a::w =>
    sendAt D (decide (0 < t.val)) a ::
      out (stepTime x (reload D (decide (0 < t.val)) a) t) w

def inner : List B → List A
  | [] => []
  | b::v => D.send b :: ((if D.sep b then List.replicate x D.pad else []) ++ inner v)

def recordWord (v : List B) := List.replicate x D.pad ++ inner D x v

theorem schedule (t : Time x) (w : List (Option B)) :
    (∃ v : List A, out D x t w = v.map some) ∨
    ∃ (v : List B) (u : List (Option B)),
      u.length < w.length ∧ out D x t w =
        (List.replicate t.val D.pad ++ inner D x v).map some ++ none :: out D x (full x) u := by
  induction w generalizing t with
  | nil => exact .inl ⟨[],rfl⟩
  | cons a w ih =>
    by_cases ht : 0 < t.val
    · have h : out D x t (a::w) = some D.pad :: out D x (lower x t) w := by
        simp [out,sendAt,reload,ht,stepTime]
      rw [h]
      rcases ih (lower x t) with ⟨v,he⟩|⟨v,u,hu,he⟩
      · exact .inl ⟨D.pad::v,by rw [he];rfl⟩
      refine .inr ⟨v,u,by simp;omega,?_⟩
      have hs : List.replicate t.val D.pad =
          D.pad :: List.replicate (lower x t).val D.pad := by
        conv => lhs; rw [show t.val = (lower x t).val+1 by simp [lower];omega]
        rw [List.replicate_succ]
      rw [he,hs];rfl
    · have hz : t.val = 0 := by omega
      cases a with
      | none =>
        right
        refine ⟨[],w,by simp,?_⟩
        simp [out,sendAt,reload,hz,stepTime,inner]
      | some a =>
        let s := stepTime x (D.sep a) t
        have h : out D x t (some a::w) = some (D.send a) :: out D x s w := by
          simp [out,sendAt,reload,hz,s]
        rw [h]
        rcases ih s with ⟨v,he⟩|⟨v,u,hu,he⟩
        · exact .inl ⟨D.send a::v,by rw [he];rfl⟩
        refine .inr ⟨a::v,u,by simp;omega,?_⟩
        have hs : List.replicate s.val D.pad =
            if D.sep a then List.replicate x D.pad else [] := by
          cases ha : D.sep a <;> simp [s,stepTime,ha,full,lower,hz]
        rw [he,hs,hz,List.replicate_zero,List.nil_append,inner];rfl

theorem force (t : Time x) (w : List (Option B)) :
    out D x t (List.replicate t.val none ++ w) =
      List.replicate t.val (some D.pad) ++ out D x 0 w := by
  induction hn : t.val generalizing t with
  | zero =>
    have h : t = 0 := Fin.ext hn
    subst t;rfl
  | succ n ih =>
    have hl : (lower x t).val = n := by simp [lower,hn]
    rw [List.replicate_succ,List.cons_append,out,List.replicate_succ,List.cons_append]
    simpa only [hn,Nat.succ_pos,decide_true,Bool.false_eq_true,sendAt,reload,stepTime,↓reduceIte,List.cons.injEq,
      true_and] using congrArg (List.cons (some D.pad)) (ih (lower x t) hl)

theorem transcribe (v : List B) (w : List (Option B)) (t : Time x) :
    ∃ u, out D x t u =
      (List.replicate t.val D.pad ++ inner D x v).map some ++ none :: out D x (full x) w := by
  induction v generalizing t with
  | nil =>
    refine ⟨List.replicate t.val none ++ none::w,?_⟩
    rw [force]
    simp [inner,out,sendAt,reload,stepTime]
  | cons a v ih =>
    let s := stepTime x (D.sep a) 0
    obtain ⟨u,hu⟩ := ih s
    have hs : List.replicate s.val D.pad =
        if D.sep a then List.replicate x D.pad else [] := by
      cases ha : D.sep a <;> simp [s,stepTime,ha,full,lower]
    rw [hs] at hu
    refine ⟨List.replicate t.val none ++ some a :: u,?_⟩
    rw [force]
    have he : out D x 0 (some a :: u) = some (D.send a) :: out D x s u := by
      simp [out,sendAt,reload,s]
    rw [he,hu];simp [inner,List.append_assoc]

end Clocked
