import Automata.Grid

/-! Deterministic finite enumeration by a supplied encoding. A function
    on a finite domain is recorded by its table in this enumeration. -/
namespace TrialMachine
set_option autoImplicit false

def enumeration (Q : Type) [Fintype Q] [Encodable Q] :
    Fin (Fintype.card Q) ≃ Q :=
  letI : LinearOrder Q := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  (Fintype.orderIsoFinOfCardEq Q rfl).toEquiv

scoped instance finiteFunCode {Q B : Type} [Fintype Q] [Encodable Q]
    [Encodable B] [Inhabited B] : Encodable (Q → B) :=
  Encodable.ofLeftInverse
    (fun f => List.ofFn (fun j => f (enumeration Q j)))
    (fun l i => l.getD ((enumeration Q).symm i).val default) (by
      intro f
      funext i
      simp [List.getD])

def matchCard {Q B : Type} [Fintype Q] [Encodable Q] [Fintype B] [Encodable B]
    (h : Fintype.card Q = Fintype.card B) : Q ≃ B :=
  (enumeration Q).symm.trans ((finCongr h).trans (enumeration B))

def coverMap {Q B : Type} [Fintype Q] [Encodable Q] [Fintype B] [Encodable B] [Inhabited B]
    (_h : Fintype.card B ≤ Fintype.card Q) (i : Q) : B :=
  let n := ((enumeration Q).symm i).val
  if h : n < Fintype.card B then enumeration B ⟨n,h⟩ else default

theorem cover_onto {Q B : Type} [Fintype Q] [Encodable Q] [Fintype B] [Encodable B] [Inhabited B]
    (h : Fintype.card B ≤ Fintype.card Q) : Function.Surjective (coverMap h) := by
  intro b
  let j := (enumeration B).symm b
  refine ⟨enumeration Q ⟨j.val,j.isLt.trans_le h⟩,?_⟩
  simp [coverMap,j]


end TrialMachine
