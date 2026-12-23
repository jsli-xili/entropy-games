import Automata.Segments

/-! Exact contributions of a list of records. A single bad record
    annihilates every track, wherever it occurs in the list. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]
open AppendixTrials
variable (D : System Q A)

structure Payload (w : List (Option A)) (l : List Record) : Prop where
  yes : (slice D before true w : ℝ) = l.length * sProd l
  no : (slice D before false w : ℝ) = cost l * sProd l
  alt : ∀ b : Bool, (slice D other b w : ℝ) = if b then 0 else tProd l
  done : ∀ c b : Bool, (slice D (used c) b w : ℝ) = if c = b then sProd l else 0

def Void (w : List (Option A)) := ∀ x b, slice D x b w = 0

theorem void_last {v : List A} (h : Blank D v) : Void D (v.map some) := by
  intro x b
  rcases x with _|(_|c)
  · rw [finish_before];simp [h.1,h.2.2]
  · rw [finish_other];simp [h.2.1]
  · rw [finish_used];simp [h.1]

theorem void_left {v : List A} (h : Blank D v) (w : List (Option A)) :
    Void D (v.map some ++ none::w) := by
  intro x b
  rcases x with _|(_|c)
  · rw [split_before]; simp [h.1,h.2.2]
  · rw [split_other,h.2.1,zero_mul]
  · rw [split_used,h.1,zero_mul]

theorem void_right (v : List A) {w : List (Option A)} (h : Void D w) :
    Void D (v.map some ++ none::w) := by
  intro x b
  rcases x with _|(_|c)
  · rw [split_before];simp [h _ _]
  · rw [split_other,h,mul_zero]
  · rw [split_used,h,mul_zero]

theorem payload_last {v : List A} {r : Record} (h : Matches D v r) :
    Payload D (v.map some) [r] := by
  constructor
  · simp [finish_before,h.1,sProd]
  · simp [finish_before,h.2.2,cost,sProd]
  · intro b
    cases b <;> simp [finish_other,h.2.1,tProd]
  · intro c b
    rw [finish_used];split <;> simp [h.1,sProd]

theorem payload_cons {v : List A} {r : Record} (h : Matches D v r)
    {w : List (Option A)} {l : List Record} (hw : Payload D w l) :
    Payload D (v.map some ++ none::w) (r::l) := by
  constructor
  · rw [split_before]
    push_cast
    rw [hw.yes,hw.done,hw.done,h.1]
    simp [sProd]
    ring
  · rw [split_before]
    push_cast
    rw [hw.no,hw.done,hw.done,h.1,h.2.2]
    simp [sProd,cost]
    ring
  · intro b
    rw [split_other,Rat.cast_mul,hw.alt,h.2.1]
    cases b <;> simp [tProd]
  · intro c b
    rw [split_used,Rat.cast_mul,hw.done,h.1]
    split <;> simp [sProd]

end TrialMachine
