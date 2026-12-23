import Universal.Normal

/-! A bounded search for counterexamples in every column below n. The
    time bound is existential and may depend on the length n. -/
namespace CounterCompiler
set_option autoImplicit false
open Primrec

theorem some_below {T : Type} [Primcodable T] {R : ℕ → T → Prop}
    (h : PrimrecRel R) {b : T → ℕ} (hb : Primrec b) :
    PrimrecPred fun v => ∃ j < b v, R j v := by
  exact (h.exists_mem_list.comp (list_range.comp hb) .id).of_eq fun v => by simp

theorem all_below {T : Type} [Primcodable T] {R : ℕ → T → Prop}
    (h : PrimrecRel R) {b : T → ℕ} (hb : Primrec b) :
    PrimrecPred fun v => ∀ j < b v, R j v := by
  have hn : PrimrecRel (fun j v => ¬R j v) := PrimrecPred.not h
  exact (some_below hn hb).not.of_eq (fun v => by simp)

abbrev Triple := ℕ × ℕ × ℕ

def window (B : Triple → Prop) (v : Triple) :=
  ∀ j < v.2.1, ∃ w < v.2.2, B (v.1,j,w)

theorem window_pr {B : Triple → Prop} (h : PrimrecPred B) :
    PrimrecPred (window B) := by
  have hi : PrimrecRel (fun w (z : ℕ × Triple) => B (z.2.1,z.1,w)) :=
    h.comp ((fst.comp (snd.comp snd)).pair ((fst.comp snd).pair fst))
  have hj : PrimrecRel (fun j (v : Triple) => ∃ w < v.2.2, B (v.1,j,w)) :=
    some_below hi (snd.comp (snd.comp snd))
  exact all_below hj (fst.comp snd)

theorem window_spec (B : Triple → Prop) (x n : ℕ) :
    (∃ k, window B (x,n,k)) ↔ ∀ j < n, ∃ w, B (x,j,w) := by
  constructor
  · rintro ⟨k,h⟩ j hj
    obtain ⟨w,_,hw⟩ := h j hj
    exact ⟨w,hw⟩
  · induction n with
    | zero => exact fun _ => ⟨0,by simp [window]⟩
    | succ n ih =>
      intro h
      obtain ⟨k,hk⟩ := ih (fun j hj => h j (by omega))
      obtain ⟨w,hw⟩ := h n (by omega)
      refine ⟨k+w+1,fun j hj => ?_⟩
      change j < n+1 at hj
      by_cases he : j = n
      · subst j;exact ⟨w,by dsimp;omega,hw⟩
      obtain ⟨v,hv,hb⟩ := hk j (by dsimp;omega)
      change v < k at hv
      exact ⟨v,by dsimp;omega,hb⟩

theorem bad_witness {R : Triple → Prop} (h : ComputablePred R) :
    ∃ B : Triple → Prop, PrimrecPred B ∧
      ∀ x j, (∃ w, B (x,j,w)) ↔ ∃ t, ¬R (x,j,t) := by
  obtain ⟨Q,hQ,hq⟩ := decidable_normal h.not
  let B (v : Triple) := Q ((v.1,v.2.1,(Nat.unpair v.2.2).1),(Nat.unpair v.2.2).2)
  have hu : Primrec (fun v : Triple => Nat.unpair v.2.2) := unpair.comp (snd.comp snd)
  have hb : PrimrecPred B := hQ.comp
    ((fst.pair ((fst.comp snd).pair (fst.comp hu))).pair (snd.comp hu))
  refine ⟨B,hb,fun x j => ?_⟩
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨(Nat.unpair w).1,(hq _).mpr ⟨(Nat.unpair w).2,hw⟩⟩
  · rintro ⟨t,ht⟩
    obtain ⟨s,hs⟩ := (hq _).mp ht
    exact ⟨Nat.pair t s,by simpa [B] using hs⟩

end CounterCompiler
