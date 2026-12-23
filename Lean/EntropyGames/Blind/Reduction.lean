import EntropyGames.Blind.Infinite
import EntropyGames.Blind.Reach

/-! Semantic reduction from dyadic probabilistic finite automata.
    The existence proof uses finite equivalences. It does not assert a
    recursion-theoretic complexity bound on the encoding function. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

variable {S : Type} [Fintype S] [DecidableEq S]

def Sparse (W : Wiring S) (i : S) :=
  Via (wireGame W) i W.z ∧
  (∀ a j k, (wireGame W).mat a j k = 0 ∨ (wireGame W).mat a j k = 1) ∧
  (∀ a j, ∑ k, (wireGame W).mat a j k = if j = W.z ∧ a = true then 3 else 2)

def LinearFull (W : Wiring S) (i : S) :=
  ∃ c : ℚ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ σ : Policy S, adaptive W σ n [] i ≤ 2 * ((n:ℚ)*2^n)) ∧
    ∃ σ : Policy S, c * ((n:ℚ)*2^n) ≤ adaptive W σ n [] i

def Escapes (G : Arena S Bool) (i : S) (f : ℕ → Bool) :=
  ∀ c : ℕ, ∃ k : ℕ, (c:ℚ)*2^k < total G i (prefixWord f k)

def PeriodicBound (G : Arena S Bool) (i : S) :=
  ∀ f : ℕ → Bool, EventuallyPeriodic f →
    ∃ C : ℚ, ∀ k, total G i (prefixWord f k) ≤ C*2^k

theorem escapes_not_periodic {G : Arena S Bool} {i : S} {f : ℕ → Bool}
    (h : PeriodicBound G i) (he : Escapes G i f) : ¬ EventuallyPeriodic f := by
  intro hf
  obtain ⟨C,hC⟩ := h f hf
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨k,hk⟩ := he c
  exact hk.not_ge ((hC k).trans (mul_le_mul_of_nonneg_right hc.le (by positivity)))

theorem dyadic_reduction [Fintype A] (h : Dyadic P) :
    ∃ (d : ℕ) (W : Mode → Wiring (Node (Q ⊕ Bool) d)) (i : Node (Q ⊕ Bool) d),
      (∀ m, Sparse (W m) i) ∧
      (Strict (wireGame (W .amplify)) i ↔ ∃ w, 4/5 < accept P w) ∧
      (Bounded (wireGame (W .deposit)) i ↔ ¬ ValueOne P) ∧
      (∀ f, Tendsto (streamRoot (wireGame (W .deposit)) i f) atTop (𝓝 2)) ∧
      ((∀ w, accept P w < 1) → PeriodicBound (wireGame (W .deposit)) i) ∧
      (ValueOne P → ∃ f, Escapes (wireGame (W .deposit)) i f) ∧
      LinearFull (W .deposit) i := by
  obtain ⟨d,⟨X⟩⟩ := source_exists (augment P) (dyadic_augment P h)
  refine ⟨d,machine (augment P) X,gate (augment P) X (augment P).start 0,
    fun m => ⟨exceptional_reachable _ X m (augmented_commands P),binary_rows _ m⟩,
    (binary_strict _ X).trans (augmented_cut P),
    (binary_bounded _ X).trans (not_congr (augmented_value P)),
    binary_stream _ X,fun hn => binary_periodic _ X (augmented_lt P hn),
    fun hv => unbounded_stream _ X ((augmented_value P).mpr hv),
    1/(16*(d+2:ℚ)),by positivity,full_order _ X (augmented_commands P)⟩

end EntropyGames.Blind
