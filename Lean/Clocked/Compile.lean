import Clocked.TreePlan
import Clocked.Semantics
import Clocked.Output

/-! The fixed sampler is constructed by integer ticket counts. The two
    conclusions quantify over the input only after fixing the sampler,
    the template, and the primitive recursive output function. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
variable {Q A B : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q (Option A)) (D : Driver A B)

variable [Fintype B] (hp : Dyadic P) (p : ℕ → Prop)

theorem sampler (h : Dyadic P) :
    ∃ d, Nonempty (Source (fixedPFA P D) d) := by
  let _ : Encodable Q := Encodable.ofEquiv _ (Fintype.equivFin Q)
  let _ : Encodable B := Encodable.ofEquiv _ (Fintype.equivFin B)
  exact ⟨_,⟨sampled _ (fixed_dyadic P D h)⟩⟩

instance tagEq {F : Type} [Fintype F] [DecidableEq F] {d : ℕ} :
    DecidableEq (Tag F d) := by
  letI : DecidableEq (Σ i : Fin (d+1), Tree (F × Bool) i.val) := inferInstance
  unfold Tag
  infer_instance

include hp

theorem rate_compile (he : ∀ x, (∃ w, 4/5 < accept (timed P D x) w) ↔ p x) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      (p x ↔ RateYes (f x)) ∧ RateCertificate (readTable (f x)) (p x) := by
  obtain ⟨d,⟨Y⟩⟩ := sampler P D hp
  let C := scheme P D Y
  refine ⟨output (plan C) .amplify,output_pr _ _,fun x => ?_⟩
  have hc := covers x P D Y
  exact rate_case _ (lifted P D x Y) (projects C x _ _ hc .amplify)
    (home_map C x _ _ hc 0) (output_eq (plan C) _ x (sound C x _ _ hc .amplify)) (he x)

theorem bound_compile (hn : ∀ x w, accept (timed P D x) w < 1)
    (he : ∀ x, ¬ValueOne (timed P D x) ↔ p x) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      (p x ↔ BoundYes (f x)) ∧ BoundCertificate (readTable (f x)) (p x) := by
  obtain ⟨d,⟨Y⟩⟩ := sampler P D hp
  let C := scheme P D Y
  refine ⟨output (plan C) .deposit,output_pr _ _,fun x => ?_⟩
  have hc := covers x P D Y
  exact bound_case _ (lifted P D x Y) (projects C x _ _ hc .deposit)
    (home_map C x _ _ hc 0) (output_eq (plan C) _ x (sound C x _ _ hc .deposit)) (hn x) (he x)

end Clocked
