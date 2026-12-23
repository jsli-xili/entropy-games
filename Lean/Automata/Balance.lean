import Automata.Control

/-! Each slot is a signed counter between successive zero tests.
    Validity is interpreted backwards from the all-zero final vector. -/
namespace TrialMachine
open AppendixTrials
open Sum
set_option autoImplicit false
variable {K : Type} [Fintype K] [DecidableEq K]

def fitsTape (z : Tape K) (c : K → ℤ) :=
  exactFields z.done ∧ ∀ i, c i + (z.pending i).1 = (z.pending i).2

def legal (w : List (Event K)) (c : K → ℤ) := fitsTape (interp w) c

def marks (w : List (Event K)) := (interp w).n

def bump (c : K → ℤ) (i : K) (a : ℤ) : K → ℤ :=
  fun j => c j + if j = i then a else 0

omit [Fintype K] in
theorem legal_nil (c : K → ℤ) : legal [] c ↔ c = 0 := by
  simp [legal,fitsTape,interp,initialTape,exactFields,funext_iff]

omit [Fintype K] in
theorem legal_input (w : List (Event K)) (c : K → ℤ) :
    legal (.input::w) c ↔ legal w c := Iff.rfl

omit [Fintype K] in
theorem legal_tick (i : K) (b : Bool) (w : List (Event K)) (c : K → ℤ) :
    legal (.tick i b::w) c ↔ legal w (bump c i (if b then 1 else -1)) := by
  change fitsTape (applyEvent (.tick i b) (interp w)) c ↔ _
  unfold legal fitsTape
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  by_cases he : j = i
  · subst j
    cases b <;> simp [bump,applyEvent,inc] <;> omega
  · simp [applyEvent,bump,he]

omit [Fintype K] in
theorem legal_open (i : K) (w : List (Event K)) (c : K → ℤ) :
    legal (.openSlot i::w) c ↔ c i = 0 ∧ legal w c := by
  let z := interp w
  change fitsTape (applyEvent (.openSlot i) z) c ↔ c i = 0 ∧ fitsTape z c
  have ha : exactFields (z.pending i :: z.done) ↔
      (z.pending i).1 = (z.pending i).2 ∧ exactFields z.done := by simp [exactFields]
  simp only [fitsTape,applyEvent,ha]
  constructor
  · rintro ⟨⟨hp,hd⟩,hv⟩
    have hc : c i = 0 := by simpa using hv i
    refine ⟨hc,hd,fun j => ?_⟩
    by_cases he : j = i
    · subst j; simp [hc,hp]
    · simpa [he] using hv j
  · rintro ⟨hc,hd,hv⟩
    refine ⟨⟨by simpa [hc] using hv i,hd⟩,fun j => ?_⟩
    by_cases he : j = i
    · subst j; simp [hc]
    · simpa [he] using hv j

omit [Fintype K] in
theorem legal_prelude (slots : List K) (w : List (Event K)) :
    legal (slots.map Event.openSlot ++ w) 0 ↔ legal w 0 := by
  induction slots with
  | nil => simp
  | cons i slots ih => rw [List.map_cons,List.cons_append,legal_open,ih];simp

omit [Fintype K] in
theorem marks_prelude (slots : List K) (w : List (Event K)) :
    marks (slots.map Event.openSlot ++ w) = marks w := by
  induction slots with
  | nil => rfl
  | cons i slots ih => exact ih

variable {X A : Type} (C : Control K X A)

omit [Fintype K] in
theorem record_exact (w : List A) :
    exactFields (record C w).2 ↔ legal (labels C C.start w) 0 := by
  rw [← legal_prelude C.slots]
  have hz : ∀ i, (interp (prelude C ++ labels C C.start w)).pending i = (0,0) :=
    fun i => (opens _ _ _).trans (ite_eq_left (C.cover i))
  change exactFields (interp (prelude C ++ labels C C.start w)).done ↔
    fitsTape (interp (prelude C ++ labels C C.start w)) 0
  simp [fitsTape,hz]

omit [Fintype K] in
theorem record_size (w : List A) : (record C w).1 = marks (labels C C.start w) :=
  marks_prelude C.slots _

end TrialMachine
