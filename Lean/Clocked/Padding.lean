import Clocked.Schedule

/-! The same initial segment is supplied before each record of a list. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {A K X : Type} (C : Control K X (Option A)) (x : ℕ)

def singleDriver : Driver (Option A) A := ⟨none,some,fun _ => false⟩
def listDriver : Driver (Option (Option A)) (Option A) where
  pad := some none
  send b := b.map some
  sep b := b.isNone

def pad (x : ℕ) (v : List A) := List.replicate x none ++ v.map some
def batch (x : ℕ) (v : List (Option A)) := recordWord listDriver x v

theorem pad_eq (v : List A) : recordWord singleDriver x v = pad x v := by
  have he : inner singleDriver x v = v.map some := by
    induction v with
    | nil => rfl
    | cons a v ih => rw [inner,ih];rfl
  exact congrArg (List.append (List.replicate x none)) he

theorem inner_last (v : List A) :
    inner listDriver x (v.map some) = (v.map some).map some := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [List.map_cons,inner,ih]
    rfl

theorem batch_last (v : List A) : batch x (v.map some) = (pad x v).map some := by
  rw [batch,recordWord,inner_last,pad,List.map_append,List.map_replicate]
  rfl

theorem batch_step (v : List A) (t : List (Option A)) :
    batch x (v.map some ++ none::t) = (pad x v).map some ++ none :: batch x t := by
  have he : inner listDriver x (v.map some ++ none::t) =
      (v.map some).map some ++ none :: batch x t := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [List.map_cons,List.cons_append,inner,ih]
      rfl
  rw [batch,recordWord,he,pad,List.map_append,List.map_replicate,List.append_assoc]
  rfl

variable [DecidableEq K]
def allowed (r : Record) := ∃ v, syntaxOK C (pad x v) ∧ record C (pad x v) = r

variable [Fintype K] [DecidableEq X] [Fintype X]

theorem read_padded (v : List A) :
    Blank (system C) (pad x v) ∨ ∃ r, allowed C x r ∧ Matches (system C) (pad x v) r := by
  by_cases hv : syntaxOK C (pad x v)
  · exact .inr ⟨_,⟨v,hv,rfl⟩,valid_outputs C hv⟩
  · exact .inl (invalid_outputs C hv)

theorem padded_list (w : List (Option A)) :
    Void (system C) (batch x w) ∨
      ∃ l, admissible (allowed C x) l ∧ Payload (system C) (batch x w) l := by
  induction w using reset_induction with
  | h₀ v =>
    rw [batch_last]
    rcases read_padded C x v with hb|⟨r,hr,he⟩
    · exact .inl (void_last _ hb)
    exact .inr ⟨[r],by simp [admissible,hr],payload_last _ he⟩
  | step v w ih =>
    rw [batch_step]
    rcases read_padded C x v with hb|⟨r,hr,he⟩
    · exact .inl (void_left _ hb _)
    rcases ih with hw|⟨l,hl,hp⟩
    · exact .inl (void_right _ _ hw)
    refine .inr ⟨r::l,⟨by simp,?_⟩,payload_cons _ he hp⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hr
    · exact hl.2 _ hy

theorem padded_write (l : List Record) (hl : admissible (allowed C x) l) :
    ∃ w, Payload (system C) (batch x w) l := by
  induction l with
  | nil => exact (hl.1 rfl).elim
  | cons r l ih =>
    obtain ⟨v,hv,rfl⟩ := hl.2 r (by simp)
    by_cases he : l = []
    · subst l
      exact ⟨v.map some,by rw [batch_last];exact payload_last _ (valid_outputs C hv)⟩
    obtain ⟨w,hw⟩ := ih ⟨he,fun y hy => hl.2 _ (List.mem_cons_of_mem _ hy)⟩
    exact ⟨v.map some ++ none::w,by rw [batch_step];exact payload_cons _ (valid_outputs C hv) hw⟩

end Clocked
