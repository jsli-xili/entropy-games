import Mathlib.Computability.RE
import Mathlib.Computability.Reduce
import Mathlib.Computability.Primrec.List

/-! Finite simulation yields a primitive recursive witness relation.
    The machine code depends on the predicate, never on its input. -/
namespace CounterCompiler
open Nat.Partrec Encodable
set_option autoImplicit false

theorem re_normal {T : Type} [Primcodable T] {p : T → Prop} (hp : REPred p) :
    ∃ B : T × ℕ → Prop, PrimrecPred B ∧ ∀ x, p x ↔ ∃ t, B (x,t) := by
  unfold REPred Partrec at hp
  obtain ⟨c,hc⟩ := Code.exists_code.mp hp
  let f (w : T × ℕ) := Code.evaln w.2 c (encode w.1)
  have hf : Primrec f :=
    Code.primrec_evaln.comp ((Primrec.snd.pair (.const c)).pair (Primrec.encode.comp .fst))
  refine ⟨fun w => f w = some (encode ()),Primrec.eq.comp hf (.const _),?_⟩
  intro x
  have he : encode () ∈ c.eval (encode x) ↔ p x := by
    rw [hc]
    simp [Encodable.encodek,Part.mem_assert_iff]
    exact fun _ => ⟨(),rfl⟩
  rw [← he,Code.evaln_complete]
  rfl

theorem decidable_normal {T : Type} [Primcodable T] {p : T → Prop}
    (hp : ComputablePred p) :
    ∃ B : T × ℕ → Prop, PrimrecPred B ∧ ∀ x, p x ↔ ∃ t, B (x,t) :=
  re_normal hp.to_re

end CounterCompiler
