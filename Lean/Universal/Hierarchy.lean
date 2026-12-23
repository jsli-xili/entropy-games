import Universal.Fixed

/-! Match the existential and existential-universal quantifiers of the
    manuscript, with decidable matrices in Mathlib's sense. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

theorem exists_re {R : ℕ × ℕ → Prop} (h : ComputablePred R) :
    REPred (fun x : ℕ => ∃ m, R (x,m)) := by
  classical
  have hc : Computable (fun p : ℕ × ℕ => decide (R p)) := h.decide
  have hp : Partrec (fun x : ℕ => Nat.rfind fun m => Part.some (decide (R (x,m)))) :=
    Partrec.rfind hc.partrec
  apply hp.dom_re.of_eq
  intro x
  refine (@Nat.rfind_dom (fun m => Part.some (decide (R (x,m))))).trans ?_
  simp

theorem exists_hard {R : ℕ × ℕ → Prop} (h : ComputablePred R) :
    ManyOneReducible (fun x : ℕ => ∃ m, R (x,m)) nonemptyInputs :=
  sigma_one_hard (exists_re h)

theorem hierarchy_source :
    (∀ R : ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, (∃ m, R (x,m)) ↔ ∃ n, indexed (f x) n) ∧
    (∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x, (∃ m, ∀ n, R (x,m,n)) ↔
        ∃ N, ∀ n, indexed (f x) n → n ≤ N) :=
  ⟨fun _ h => first_index (exists_re h),fun _ h => second_index h⟩

end CounterCompiler
