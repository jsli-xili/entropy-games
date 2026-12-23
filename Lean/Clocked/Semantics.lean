import Clocked.Transport

/-! Transfer all restrictions, including the periodic and unrestricted
    stream conclusions, to the very same encoded output table. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Filter
open scoped Topology
variable {S Q A : Type} [Fintype S] [DecidableEq S] [Encodable S]
  [Fintype A] [Fintype Q] [DecidableEq Q] (P : PFA Q A)
  {d : ℕ} (Y : Source (augment P) d)
  {W : Wiring S} {π : S → Node (Q ⊕ Bool) d} {i : S} {y : ℕ} {p : Prop}

theorem rate_case (hh : Hom W (machine _ Y .amplify) π)
    (hi : π i = gate _ Y (augment P).start 0)
    (hy : readTable y = dense (wireGame W) i)
    (he : (∃ w, 4/5 < accept P w) ↔ p) :
    (p ↔ RateYes y) ∧ RateCertificate (readTable y) p := by
  have hs : Strict (wireGame W) i ↔ p := by
    rw [strict_map hh,hi]
    exact (binary_strict _ Y).trans ((augmented_cut P).trans he)
  refine ⟨?_,S,inferInstance,inferInstance,inferInstance,W,i,hy,
    sparse_map _ Y _ hh i hi (augmented_commands P),hs⟩
  unfold RateYes rateTest
  rw [hy,dense_strict,hs]

theorem bound_case (hh : Hom W (machine _ Y .deposit) π)
    (hi : π i = gate _ Y (augment P).start 0)
    (hy : readTable y = dense (wireGame W) i)
    (hn : ∀ w, accept P w < 1) (he : ¬ValueOne P ↔ p) :
    (p ↔ BoundYes y) ∧ BoundCertificate (readTable y) p := by
  have hv := (not_congr (augmented_value P)).trans he
  have hs : Bounded (wireGame W) i ↔ p := by
    rw [bound_map hh,hi]
    exact (binary_bounded _ Y).trans hv
  have ht (w : List Bool) : total (wireGame W) i w =
      total (wireGame (machine _ Y .deposit)) (gate _ Y (augment P).start 0) w := by
    rw [total_map hh,hi]
  have hp : PeriodicBound (wireGame W) i := by
    unfold PeriodicBound
    simp only [ht]
    exact binary_periodic _ Y (augmented_lt P hn)
  refine ⟨?_,S,inferInstance,inferInstance,inferInstance,W,i,hy,
    sparse_map _ Y _ hh i hi (augmented_commands P),hs,?_,hp,?_,?_⟩
  · unfold BoundYes boundTest
    simp only [hy,dense_bounded,hs]
  · intro f
    rw [stream_map hh,hi]
    exact binary_stream _ Y f
  · apply linear_map hh
    rw [hi]
    exact ⟨1/(16*((d:ℚ)+2)),by positivity,full_order _ Y (augmented_commands P)⟩
  · intro hnp
    have hv' : ValueOne (augment P) := by
      by_contra hno
      exact hnp (hv.mp hno)
    obtain ⟨f,hf⟩ := unbounded_stream _ Y hv'
    have he' : Escapes (wireGame W) i f := by
      unfold Escapes
      simp only [ht]
      exact hf
    exact ⟨f,escapes_not_periodic hp he',he'⟩

end Clocked
