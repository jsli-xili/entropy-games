import Products.Membership
import Products.Half

/-! Uniform boundedness of finite products of nonnegative rational
    matrices. The hardness reduction outputs two distinct matrices
    and the promise holds for every input. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

theorem stores_half {n m : ℕ} (G : Arena (Fin n) (Fin m)) (i : Fin n) {y : ℕ}
    (hy : readTable y = data G i) : Stores (half G) y := by
  refine ⟨denominator G,i.val,numerator G,hy,den_pos G,?_⟩
  intro a j k
  rw [numerator_eq,half,Matrix.smul_apply,smul_eq_mul]
  ring

theorem pair_distinct {S : Type} [DecidableEq S] [Fintype S] (W : Wiring S)
    {n : ℕ} (e : Fin n ≃ S) :
    Function.Injective (half (renamed (wireGame W) e twoBits)) := by
  intro a b h
  have he (j : S) : (wireGame W).mat (twoBits a) W.z j =
      (wireGame W).mat (twoBits b) W.z j := by
    have hx := congrArg (fun T : Mat (Fin n) => T (e.symm W.z) (e.symm j)) h
    simpa [half,renamed] using hx
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => he j)
  rw [wire_degree,wire_degree] at hs
  apply twoBits.injective
  cases ha : twoBits a <;> cases hb : twoBits b <;> simp [ha,hb] at hs ⊢

def Image (y : ℕ) (p : Prop) :=
  ∃ n : ℕ, 0 < n ∧ ∃ M : Fin 2 → Mat (Fin n),
    Stores M y ∧ Function.Injective M ∧ Restricted M ∧ (Uniform M ↔ p)

theorem restricted_image {y : ℕ} {p : Prop} (h : BoundCertificate (readTable y) p) :
    Image y p := by
  obtain ⟨S,_,_,_,W,i,hy,hs,hb,_,hp,_⟩ := h
  let e := enumeration S
  let G := renamed (wireGame W) e twoBits
  exact ⟨Fintype.card S,Fintype.card_pos_iff.mpr ⟨i⟩,half G,
    stores_half G (e.symm i) hy,pair_distinct W e,promise W e twoBits i hs hp,
    (all_iff W e twoBits).trans ((starts W i hs).symm.trans hb)⟩

theorem hard {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
      ((∃ j, ∀ k, R (x,j,k)) ↔ Yes (f x)) ∧ Image (f x) (∃ j, ∀ k, R (x,j,k)) := by
  obtain ⟨f,hf,h⟩ := Clocked.second hr
  refine ⟨f,hf,fun x => ?_⟩
  have hi := restricted_image (y:=f x) (h x).2
  refine ⟨?_,hi⟩
  obtain ⟨_,_,M,hg,_,_,hu⟩ := hi
  exact hu.symm.trans (membership M hg).symm

theorem matrix_products :
    PrimrecRel test ∧
    (∀ y, Yes y ↔ ∃ c, ∀ u, test (y,c) u) ∧
    (∀ {n m : ℕ} (M : Fin m → Mat (Fin n)), Nonneg M →
      (∃ y, Stores M y) ∧ ∀ y, Stores M y → (Yes y ↔ Uniform M)) ∧
    (∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ j, ∀ k, R (x,j,k)) Yes) ∧
    ∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
        ((∃ j, ∀ k, R (x,j,k)) ↔ Yes (f x)) ∧ Image (f x) (∃ j, ∀ k, R (x,j,k)) := by
  refine ⟨test_pr,fun _ => Iff.rfl,fun M h => ⟨encodable M h,fun _ => membership M⟩,
    ?_,fun _ h => hard h⟩
  intro R hr
  obtain ⟨f,hf,he⟩ := hard hr
  exact ⟨f,hf.to_comp,fun x => (he x).1⟩

end Products
