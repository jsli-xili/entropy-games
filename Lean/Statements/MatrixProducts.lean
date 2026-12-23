import EntropyGames.Growth.FullObservation
import Brackets.Search
import Products.Complete

namespace Zenodo
set_option autoImplicit false
open Products

theorem matrix_products :
    PrimrecRel test ∧
    (∀ y, Yes y ↔ ∃ c, ∀ u, test (y,c) u) ∧
    (∀ {n m : ℕ} (M : Fin m → Mat (Fin n)), Nonneg M →
      (∃ y, Stores M y) ∧ ∀ y, Stores M y → (Yes y ↔ Uniform M)) ∧
    (∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ManyOneReducible (fun x : ℕ => ∃ j, ∀ k, R (x,j,k)) Yes) ∧
    ∀ R : ℕ × ℕ × ℕ → Prop, ComputablePred R →
      ∃ f : ℕ → ℕ, Primrec f ∧ ∀ x,
        ((∃ j, ∀ k, R (x,j,k)) ↔ Yes (f x)) ∧ Image (f x) (∃ j, ∀ k, R (x,j,k)) :=
  Products.matrix_products

end Zenodo
