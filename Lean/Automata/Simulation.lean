import Automata.Instructions

/-! A genuine finite run gives a word of the finite controller. Conversely,
    an exact word gives a run, preserving the number of input marks. -/
namespace TrialMachine
open EntropyGames.Blind AppendixTrials
set_option autoImplicit false
variable {I X A : Type} [DecidableEq I]

variable (M : Machine I X A)

theorem compile_run {x : X} {c : I → ℕ} {n : ℕ} (h : Runs M x c n) :
    ∃ w, checks M (normal x) (embed c) n w := by
  induction h with
  | stop hh => exact ⟨[],(check_stop M _ _ _).mpr ⟨hh,rfl,rfl⟩⟩
  | @plus x c n a i b ha _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨.inl a::w,(check_plus M x c _ a i b w ha).mpr ⟨n,rfl,hw⟩⟩
  | @minus x c n a i ha hc _ ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨v,hv⟩ := minus_in M _ c i n w hc hw
    exact ⟨.inl a::v,(check_minus M x c n a i v ha).mpr hv⟩
  | @test x c n a i ha hc _ ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨.inl a::w,(check_test M x c n a i w ha).mpr ⟨hc,hw⟩⟩

theorem recover_run (x : X) (c : I → ℕ) (n : ℕ) (w : List (A ⊕ Bool))
    (h : checks M (normal x) (embed c) n w) : Runs M x c n := by
  suffices aux : ∀ k, ∀ (y : X) (d : I → ℕ) (m : ℕ) (v : List (A ⊕ Bool)),
      v.length ≤ k → checks M (normal y) (embed d) m v → Runs M y d m from
    aux w.length x c n w le_rfl h
  intro k
  induction k with
  | zero =>
    intro y d m v hl hv
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst v
    obtain ⟨ht,rfl,hm⟩ := (check_stop M _ _ _).mp hv
    subst m
    exact .stop ht
  | succ k ih =>
    intro y d m v hl hv
    cases v with
    | nil =>
      obtain ⟨ht,rfl,hm⟩ := (check_stop M _ _ _).mp hv
      subst m
      exact .stop ht
    | cons a v =>
      have hs : v.length ≤ k := Nat.le_of_succ_le_succ hl
      cases a with
      | inr b => exact (bad_step M _ m v (p:=normal y) (a:=.inr b) rfl hv).elim
      | inl a =>
        cases he : M.cmd y a with
        | block =>
          have hb : go M (normal y) (.inl a) = none := by simp [go,he]
          exact (bad_step M _ m v hb hv).elim
        | plus i b =>
          obtain ⟨t,ht,hv'⟩ := (check_plus M y d m a i b v he).mp hv
          subst m
          exact .plus he (ih _ _ _ _ hs hv')
        | minus i =>
          obtain ⟨hc,r,hr,hv'⟩ := minus_out M _ d i m v ((check_minus M y d m a i v he).mp hv)
          exact .minus he hc (ih _ _ _ _ (hr.le.trans hs) hv')
        | test i =>
          obtain ⟨hc,hv'⟩ := (check_test M y d m a i v he).mp hv
          exact .test he hc (ih _ _ _ _ hs hv')

theorem records_iff (n : ℕ) :
    (∃ r, records (controller M) r ∧ exactFields r.2 ∧ r.1 = n) ↔ accepts M n := by
  have hz : embed (0 : I → ℕ) = 0 := (embed_zero _).mpr rfl
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,he,hn⟩
    apply recover_run M M.start 0 n w
    rw [record_exact] at he
    rw [record_size] at hn
    rw [hz]
    exact ⟨hw,he,hn⟩
  · intro h
    obtain ⟨w,hw⟩ := compile_run M h
    rw [hz] at hw
    exact ⟨_,⟨w,hw.1,rfl⟩,(record_exact _ _).mpr hw.2.1,
      (record_size _ _).trans hw.2.2⟩

end TrialMachine
