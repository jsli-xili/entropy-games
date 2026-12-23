import Automata.Rename
import Automata.Sampling

/-! Explicit output codes for the two arenas. No arbitrary choice of
    witnesses for the semantic reduction occurs in these definitions. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable [DecidableEq Q] [Encodable Q]

def twoBits : Fin 2 ≃ Bool := matchCard (by simp)

def dense (G : Arena Q Bool) (i : Q) : Code :=
  data (renamed G (enumeration Q) twoBits) ((enumeration Q).symm i)

theorem dense_strict (G : Arena Q Bool) (i : Q) :
    (∃ u, exceeds (dense G i) u) ↔ Strict G i := by
  unfold dense
  rw [← strict_iff_exists _ _ (by decide),Strict,Strict,rate_renamed,Equiv.apply_symm_apply]

theorem dense_bounded (G : Arena Q Bool) (i : Q) :
    (∃ c, ∀ u, boundedBy (dense G i,c) u) ↔ Bounded G i := by
  unfold dense
  rw [← bounded_iff_exists_forall _ _ (by decide),bounded_renamed,Equiv.apply_symm_apply]

variable [Fintype A] [Encodable A] (P : PFA Q A) (h : Dyadic P)

def demoSource := sampled (augment P) (dyadic_augment P h)

def toTable (m : Mode) : Code :=
  dense (binary (compiler (augment P) (demoSource P h)) m)
    (gate (augment P) (demoSource P h) (augment P).start 0)

theorem table_strict :
    (∃ u, exceeds (toTable P h .amplify) u) ↔ ∃ w, 4/5 < accept P w := by
  unfold toTable
  rw [dense_strict,binary_strict,augmented_cut]

theorem table_bounded :
    (∃ c, ∀ u, boundedBy (toTable P h .deposit,c) u) ↔ ¬ValueOne P := by
  unfold toTable
  rw [dense_bounded,binary_bounded,augmented_value]

theorem table_rows (m : Mode) :
    let D := compiler (augment P) (demoSource P h)
    let i := gate (augment P) (demoSource P h) (augment P).start 0
    Sparse (wiring D m) i :=
  ⟨exceptional_reachable _ _ _ (augmented_commands P),binary_rows _ _⟩

end TrialMachine
