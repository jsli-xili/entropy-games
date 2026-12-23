import Clocked.Results

/-! The universal check in an upper certificate ranges over a
    primitive recursive finite list of all words of the given length. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec

def extend (m : ℕ) (L : List (List ℕ)) :=
  (List.range m).flatMap fun a => L.map fun w => a :: w

def words (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => extend m (words m k)

theorem extend_pr : Primrec₂ extend :=
  to₂ (list_flatMap (g:=fun (p : ℕ × List (List ℕ)) a => p.2.map fun w => a :: w) (list_range.comp fst)
    (to₂ (list_map (g:=fun (p : (ℕ × List (List ℕ)) × ℕ) w => p.2 :: w) (snd.comp fst)
      (to₂ (list_cons.comp (snd.comp fst) snd)))))

theorem words_pr : Primrec₂ words := by
  change Primrec (fun p : ℕ × ℕ => words p.1 p.2)
  have h := nat_rec' (h:=fun p : ℕ × ℕ => fun q : ℕ × List (List ℕ) => extend p.1 q.2)
    snd (const [[]]) (to₂ (extend_pr.comp (fst.comp fst) (snd.comp snd)))
  refine h.of_eq ?_
  rintro ⟨m,k⟩
  dsimp
  induction k <;> simp [words, *]

theorem mem_words {m k : ℕ} {w : List ℕ} :
    w ∈ words m k ↔ w.length = k ∧ ∀ a ∈ w, a < m := by
  induction k generalizing w with
  | zero => cases w <;> simp [words]
  | succ k ih =>
    cases w with
    | nil => simp [words,extend]
    | cons a v =>
      simp [words,extend,ih,and_assoc,and_comm,and_left_comm]

theorem words_iff {m : ℕ} (hm : 0 < m) (k : ℕ) (P : List ℕ → Prop)
    (Q : List (Fin m) → Prop) (he : ∀ w, w.length = k → (P w ↔ Q (w.map (index hm)))) :
    (∀ w ∈ words m k, P w) ↔ ∀ v, v.length = k → Q v := by
  constructor
  · intro h v hv
    have hw : v.map Fin.val ∈ words m k := by
      rw [mem_words,List.length_map]
      refine ⟨hv,?_⟩
      intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact i.isLt
    have hh := (he _ (mem_words.mp hw).1).mp (h _ hw)
    rw [map_index] at hh
    exact hh
  · intro h w hw
    exact (he w (mem_words.mp hw).1).mpr (h _ (by rw [List.length_map,(mem_words.mp hw).1]))

variable {X T : Type} [Primcodable X] [Primcodable T]

theorem all_pr {L : X → List T} {R : X → T → Prop}
    (hL : Primrec L) (h : PrimrecRel R) :
    PrimrecPred (fun x => ∀ t ∈ L x, R x t) := by
  have hn : PrimrecRel (fun t x => ¬ R x t) :=
    PrimrecPred.not (h.comp snd fst)
  exact (hn.exists_mem_list.comp hL .id).not.of_eq fun _ => by simp

theorem below_pr {b : X → ℕ} {R : X → ℕ → Prop} (hb : Primrec b) (h : PrimrecRel R) :
    PrimrecPred (fun x => ∀ i < b x, R x i) :=
  (all_pr (list_range.comp hb) h).of_eq fun _ => by simp

theorem below_iff {n : ℕ} {P : ℕ → Prop} :
    (∀ i < n, P i) ↔ ∀ i : Fin n, P i.val :=
  ⟨fun h i => h i i.isLt,fun h i hi => h ⟨i,hi⟩⟩

end Brackets
