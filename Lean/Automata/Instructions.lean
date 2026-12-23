import Automata.Subtract

/-! Read one program instruction at a normal control state. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

omit [DecidableEq I] in
theorem embed_zero (c : I → ℕ) : embed c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (some i)
    simpa [embed] using hi
  · rintro rfl;funext i;cases i <;> simp [embed]

theorem embed_up (c : I → ℕ) (i : I) :
    bump (embed c) (some i) 1 = embed (up c i) := by
  funext j
  cases j with
  | none => simp [bump,embed]
  | some j =>
    by_cases he : j = i
    · subst j; simp [bump,embed,up]
    · simp [bump,embed,up,he]

theorem check_stop (x : X) (c : I → ℕ) (n : ℕ) :
    checks M (normal x) (embed c) n [] ↔ M.halt x = true ∧ c = 0 ∧ 0 = n := by
  rw [empty,embed_zero];rfl

theorem marks_tick (i : Option I) (b : Bool) (u : List (Event (Option I))) :
    marks (.tick i b::u) = marks u := rfl

theorem marks_input (u : List (Event (Option I))) :
    marks (.input::u) = marks u + 1 := rfl

theorem marks_open (i : Option I) (u : List (Event (Option I))) :
    marks (.openSlot i::u) = marks u := rfl

theorem check_test (x : X) (c : I → ℕ) (n : ℕ) (a : A) (i : I) (w : List (A ⊕ Bool))
    (ha : M.cmd x a = .test i) :
    checks M (normal x) (embed c) n (.inl a::w) ↔
      c i = 0 ∧ checks M (normal (M.target x a)) (embed c) n w := by
  rw [check_cons]
  simp only [normal,operations,go,ha,List.cons_append,List.nil_append,legal_open,marks_open]
  rw [and_assoc,and_left_comm,show embed c (some i) = 0 ↔ c i = 0 by simp [embed]]
  rfl

theorem check_minus (x : X) (c : I → ℕ) (n : ℕ) (a : A) (i : I) (w : List (A ⊕ Bool))
    (ha : M.cmd x a = .minus i) :
    checks M (normal x) (embed c) n (.inl a::w) ↔
      checks M (phase (M.target x a) i false) (reduced c i) n w := by
  rw [check_cons]
  simp only [operations,go,ha,List.cons_append,List.nil_append,legal_tick,marks_tick]
  rfl

theorem check_plus (x : X) (c : I → ℕ) (n : ℕ) (a : A) (i : I) (b : Bool)
    (w : List (A ⊕ Bool)) (ha : M.cmd x a = .plus i b) :
    checks M (normal x) (embed c) n (.inl a::w) ↔
      ∃ k : ℕ, (if b then k+1 else k) = n ∧
        checks M (normal (M.target x a)) (embed (up c i)) k w := by
  have step : checks M (normal x) (embed c) n (.inl a::w) ↔
      let v := labels (controller M) (normal (M.target x a)) w
      terminal M (endAt (controller M) (normal (M.target x a)) w) = true ∧
        legal v (embed (up c i)) ∧ (if b then marks v+1 else marks v) = n := by
    rw [check_cons]
    cases b <;> simp only [normal,operations,go,ha,Bool.false_eq_true,↓reduceIte,List.cons_append,
      List.nil_append,legal_input,legal_tick,marks_tick,marks_input,embed_up]
  rw [step]
  constructor
  · rintro ⟨ht,hl,hm⟩
    exact ⟨_,hm,ht,hl,rfl⟩
  · rintro ⟨k,hk,ht,hl,hm⟩
    exact ⟨ht,hl,by rw [hm];exact hk⟩

end TrialMachine
