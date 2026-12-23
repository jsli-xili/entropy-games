import Clocked.Plan

/-! Number the three exceptional vertices first. For all remaining
    vertices the time coordinate varies fastest. The enumeration
    used by the dense table agrees with this numbering. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Sum
variable {S : Type} [Fintype S]

theorem rank_eq {n : ℕ} (e : S ≃ Fin n) (i : S) :
    letI : Encodable S := Encodable.ofEquiv _ e
    rank i = (e i).val := by
  let _ : Encodable S := Encodable.ofEquiv _ e
  let _ : LinearOrder S := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let g : S ≃o Fin (Fintype.card S) :=
    ⟨e.trans (finCongr (Fintype.card_congr e |>.trans (Fintype.card_fin n)).symm),by
      intro a b
      change (e a).val ≤ (e b).val ↔ (e a).val ≤ (e b).val
      rfl⟩
  let f := (Fintype.orderIsoFinOfCardEq S rfl).symm
  have h : f = g := Subsingleton.elim _ _
  change (f i).val = _
  rw [h];rfl

abbrev small := Fintype.card (Option Bool)
def size (S : Type) [Fintype S] (x : ℕ) := small + Fintype.card S * (x+1)

variable (x : ℕ)
noncomputable def numbering : Vertex S x ≃ Fin (size S x) :=
  ((Fintype.equivFin (Option Bool)).sumCongr
    (((Fintype.equivFin S).prodCongr (Equiv.refl (Time x))).trans finProdFinEquiv)).trans
      finSumFinEquiv

noncomputable scoped instance vertexCode : Encodable (Vertex S x) :=
  Encodable.ofEquiv _ (numbering x)

noncomputable def smallId (b : Option Bool) := (Fintype.equivFin _ b).val
noncomputable def tagId (s : S) := (Fintype.equivFin _ s).val
noncomputable def place (s : S) (t : ℕ) := small + (t + (x+1) * tagId s)

theorem rank_small (b : Option Bool) : rank (inl b : Vertex S x) = smallId b := by
  rw [rank_eq (numbering x)]
  rfl

theorem rank_tag (s : S) (t : Time x) : rank (inr (s,t) : Vertex S x) = place x s t.val := by
  rw [rank_eq (numbering x)]
  rfl

theorem size_eq : Fintype.card (Vertex S x) = size S x :=
  (Fintype.card_congr (numbering (S:=S) x)).trans (Fintype.card_fin _)

end Clocked
