import Clocked.Rows

/-! Primitive recursiveness of the actual successor lists. Finite
    lookup is derived by tabulation over a fixed finite set. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Primrec Sum
variable {S U X : Type} [Fintype S] [Primcodable X] (C : Plan S) (m : Mode)

theorem tab_pr {n : ℕ} {f : X → Fin n → U} [Primcodable U] (h : ∀ i, Primrec (fun x => f x i)) :
    Primrec (fun x => List.ofFn (f x)) := by
  induction n with
  | zero => simpa only [List.ofFn_zero] using (Primrec.const (α:=X) ([] : List U))
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact list_cons.comp (h 0) (ih (f:=fun x i => f x i.succ) (fun i => h _))

theorem select_pr [Fintype U] {f : X → U → List ℕ} (h : ∀ i, Primrec (fun x => f x i))
    {j : X → ℕ} (hj : Primrec j) : Primrec (fun x => pickRow (f x) (j x)) :=
  (list_getD []).comp
    (tab_pr (f:=fun x i => f x ((Fintype.equivFin U).symm i)) (fun _ => h _)) hj

theorem place_pr (s : S) {f g : X → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => place (f x) s (g x)) :=
  nat_add.comp (const _) (nat_add.comp hg (nat_mul.comp (nat_add.comp hf (const 1)) (const _)))

theorem home_pr (r : Fin 3) : Primrec (fun x => homeId C x r) :=
  Primrec.ite (nat_lt.comp (const 0) .id)
    (place_pr _ .id .id) (place_pr _ .id .id)

theorem additional_pr : Primrec (fun x => additional C x m) := by
  cases m
  · exact home_pr _ _
  · exact const _

theorem top_pr (a : Bool) (b : Option Bool) : Primrec (fun x => topRow C m x a b) := by
  cases b with
  | some b => exact const _
  | none =>
    cases a
    · exact list_cons.comp (home_pr C 0) (list_cons.comp (home_pr C 1) (const []))
    · exact list_cons.comp (home_pr C 0) (list_cons.comp (home_pr C 1)
        (list_cons.comp (additional_pr C m) (const [])))

theorem target_pr (p : Target S) : Primrec₂ (fun x t => targetId x t p) := by
  rcases p with b | ⟨s,_ | (_ | _)⟩
  · exact to₂ (const _)
  · exact to₂ (place_pr s fst snd)
  · exact to₂ (place_pr s fst (nat_sub.comp snd (const 1)))
  · exact to₂ (place_pr s fst fst)

theorem body_pr (p : Target S × Target S) : Primrec₂ (fun x t => body x t p) :=
  to₂ (list_cons.comp ((target_pr p.1).comp fst snd)
    (list_cons.comp ((target_pr p.2).comp fst snd) (const [])))

theorem reg_pr (a : Bool) (s : S) : Primrec₂ (fun x t => regRow C x a t s) :=
  to₂ (Primrec.ite (nat_lt.comp (const 0) snd)
    ((body_pr (C.pair s true a)).comp fst snd) ((body_pr (C.pair s false a)).comp fst snd))

theorem row_pr (a : Bool) : Primrec₂ (fun x j => row C m x a j) := by
  have hn : Primrec (fun p : ℕ × ℕ => p.1 + 1) := nat_add.comp fst (const 1)
  have hd : Primrec (fun p : ℕ × ℕ => p.2 - small) := nat_sub.comp snd (const small)
  have ht : Primrec (fun p : ℕ × ℕ => pickRow (topRow C m p.1 a) p.2) :=
    select_pr (f:=fun p : ℕ × ℕ => topRow C m p.1 a) (fun i => (top_pr C m a i).comp fst) snd
  have hr : Primrec (fun p : ℕ × ℕ => pickRow (regRow C p.1 a ((p.2-small) % (p.1+1)))
      ((p.2-small) / (p.1+1))) :=
    select_pr (f:=fun p : ℕ × ℕ => regRow C p.1 a ((p.2-small) % (p.1+1)))
      (fun i => (reg_pr C a i).comp fst (nat_mod.comp hd hn)) (nat_div.comp hd hn)
  unfold row
  exact to₂ (Primrec.ite (nat_lt.comp snd (const small)) ht hr)

theorem size_pr (S : Type) [Fintype S] : Primrec (size S) :=
  nat_add.comp (const _) (nat_mul.comp (const _) (nat_add.comp .id (const 1)))

end Clocked
