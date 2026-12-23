import Universal.Hardness

/-! Bridge to the actual tables, recording separately the logical
    equivalences and which maps have a computability proof. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

def RateYes (y : ℕ) := ∃ u, rateTest y u
def BoundYes (y : ℕ) := ∃ c, ∀ u, boundTest (y,c) u

theorem first_tables {P : ℕ → Prop} (hp : REPred P) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      (P x ↔ RateYes (strictMap (f x))) ∧
      RateCertificate (readTable (strictMap (f x))) (P x) := by
  obtain ⟨f,hf,he⟩ := first_index hp
  refine ⟨f,hf,fun x => ⟨(he x).trans (natural_spec _).1.symm,?_⟩⟩
  rw [he x]
  exact (natural_certificates _).1

theorem second_tables {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      ((∃ j, ∀ t, R (x,j,t)) ↔ BoundYes (boundMap (f x))) ∧
      BoundCertificate (readTable (boundMap (f x))) (∃ j, ∀ t, R (x,j,t)) := by
  obtain ⟨f,hf,he⟩ := second_index hr
  refine ⟨f,hf,fun x => ⟨(he x).trans (natural_spec _).2.symm,?_⟩⟩
  rw [he x]
  exact (natural_certificates _).2

end CounterCompiler
