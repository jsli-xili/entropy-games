import MainResults
/-! Consequences of the four public declarations, stated using the
    output tape, the encoded arenas and the matrix products. -/
set_option autoImplicit false
open EntropyGames EntropyGames.Growth EntropyGames.Isolation
open Polynomial EntropyGames.TM2 EntropyGames.TM2.BitPolyAlgebra EntropyGames.Fearnley

-- The reported centre bounds the exponent of the dyadic denominator.
example :
    ∃ (M : FiniteAlphabetMachine) (b e : ℕ),
    ∀ {n m l : ℕ}, 0 < n → 0 < m → 0 < l →
    ∀ R : RatGame (Fin n) (Fin m) (Fin l),
    ∃ (s : ExactGameSolution R.toIntGame) (d : Fin n → ℕ) (p : ℕ) (a : Fin n → ℕ),
      Realizes M b e (encodeRatGame R) (reportCode R s d p a) ∧
      ∀ i, 2^p ≤ a i := by
  obtain ⟨M,b,e,h⟩ := Zenodo.exact_growth
  refine ⟨M,b,e,?_⟩
  intro n m l hn hm hl R
  obtain ⟨s,d,p,a,v,c,C₀,hi,_,_,hmach⟩ := h hn hm hl R
  refine ⟨s,d,p,a,hmach,fun i => ?_⟩
  let A := R.toIntGame.roundMatrix s.despotPolicy s.tribunePolicy
  have hp : ∀ j, ∃ k, 0 < A j k := by
    intro j
    by_contra! he
    have hz : ∀ k, A j k = 0 := fun k => Nat.eq_zero_of_le_zero (he k)
    have hsum : 0 < ∑ k, A j k := R.toIntGame.weight_pos (s.tribunePolicy.val (s.despotPolicy.val j))
    simp [hz] at hsum
  have hρ := stateRadius_ge_one (radiusLaws_inst (Fin n)) A hp i
  have hk : (0:ℝ) < R.commonDenom := by exact_mod_cast R.commonDenom_pos
  have hu := (hi i).2.2.2.2.2.2.1
  rw [(hi i).1] at hu
  simp only [box,unscale,Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat] at hu
  have he : (1:ℝ) < ((a i:ℝ) + 1) / 2^p :=
    hρ.trans_lt ((div_lt_div_iff_of_pos_right hk).mp hu)
  have hl' : (2:ℝ)^p < (a i:ℝ) + 1 := by
    simpa only [one_mul] using (lt_div_iff₀ (by positivity : (0:ℝ) < 2^p)).mp he
  exact Nat.le_of_lt_succ (by exact_mod_cast hl')

open TrialMachine EntropyGames.Blind Filter
open scoped Topology

-- Strict comparison with one exceptional row.
example (R : ℕ × ℕ → Prop) (h : ComputablePred R) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x,
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Encodable S)
      (W : Wiring S) (i : S), readTable (f x) = dense (wireGame W) i ∧
      Via (wireGame W) i W.z ∧
      (∀ a j k, (wireGame W).mat a j k = 0 ∨ (wireGame W).mat a j k = 1) ∧
      (∀ a j, ∑ z, (wireGame W).mat a j z = if j = W.z ∧ a = true then 3 else 2) ∧
      (2 < rate (wireGame W) i ↔ ∃ j, R (x,j)) := by
  obtain ⟨f,hf,hh⟩ := Zenodo.strict_rate.2.2.2.2 R h
  refine ⟨f,hf.to_comp,fun x => ?_⟩
  obtain ⟨S,_,_,_,W,i,hy,⟨hv,hw,hd⟩,he⟩ := (hh x).2
  exact ⟨S,inferInstance,inferInstance,inferInstance,W,i,hy,hv,hw,hd,he⟩

-- One bound per periodic stream, on the same arena.
example (R : ℕ × ℕ × ℕ → Prop) (h : ComputablePred R) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x,
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (_ : Encodable S)
      (W : Wiring S) (i : S), readTable (f x) = dense (wireGame W) i ∧
      Sparse W i ∧
      ((∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (best (wireGame W) i k : ℝ) / 2^k ≤ C) ↔
        ∃ j, ∀ t, R (x,j,t)) ∧
      (∀ u, Tendsto (streamRoot (wireGame W) i u) atTop (𝓝 2)) ∧
      (∀ u, EventuallyPeriodic u → ∃ C : ℚ, ∀ k, total (wireGame W) i (prefixWord u k) ≤ C*2^k) ∧
      LinearFull W i := by
  obtain ⟨f,hf,hh⟩ := Zenodo.critical_boundedness.2.2.2 R h
  refine ⟨f,hf.to_comp,fun x => ?_⟩
  obtain ⟨S,_,_,_,W,i,hy,hs,hb,ht,hp,hl,_⟩ := (hh x).2
  exact ⟨S,inferInstance,inferInstance,inferInstance,W,i,hy,hs,hb,ht,hp,hl⟩

open Products
open scoped Matrix.Norms.Operator

example (R : ℕ × ℕ × ℕ → Prop) (h : ComputablePred R) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, ∃ n : ℕ, 0 < n ∧
      ∃ M : Fin 2 → Matrix (Fin n) (Fin n) ℚ, Stores M (f x) ∧ Function.Injective M ∧
      (∀ a i j, M a i j = 0 ∨ M a i j = 1/2) ∧
      (∀ u : List (Fin 2), 0 < u.length →
        (∃ C : ℝ, ∀ t : ℕ, ‖cx (u.map M).prod ^ t‖ ≤ C) ∧
        spectralRadius ℂ (cx (u.map M).prod) = 1) ∧
      ((∃ C : ℝ, ∀ u : List (Fin 2), ‖cx (u.map M).prod‖ ≤ C) ↔ ∃ j, ∀ t, R (x,j,t)) := by
  obtain ⟨f,hf,hh⟩ := Zenodo.matrix_products.2.2.2.2 R h
  refine ⟨f,hf.to_comp,fun x => ?_⟩
  obtain ⟨n,hn,M,hm,hinj,⟨hu,hb⟩,he⟩ := (hh x).2
  exact ⟨n,hn,M,hm,hinj,hu,hb,he⟩

-- The rate is the unique limit for a finite, nonempty action set.
example {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
    (G : Arena Q A) (i : Q) :
    ∃! r : ℝ, Tendsto (fun k : ℕ => (best G i k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 r) :=
  ⟨rate G i,rate_limit G i,fun _ h => tendsto_nhds_unique h (rate_limit G i)⟩

example {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
    (G : Arena Q A) (i : Q) (r : ℝ) :
    (r = rate G i) ↔ Tendsto (fun k : ℕ => (best G i k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 r) := by
  constructor
  · rintro rfl
    exact rate_limit G i
  · exact fun h => tendsto_nhds_unique h (rate_limit G i)

example {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n) :
    ∃! r : ℝ, Tendsto (fun k : ℕ => (best G i k : ℝ)^((k:ℝ)⁻¹)) atTop (𝓝 r) := by
  have ht := (Zenodo.strict_rate.2.1 G i).1
  exact ⟨rate G i,ht,fun _ h => tendsto_nhds_unique h ht⟩

example {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n) :
    readTable (Encodable.encode (data G i)) = data G i ∧
    ((∃ u, rateTest (Encodable.encode (data G i)) u) ↔ 2 < rate G i) ∧
    ((∃ c, ∀ u, boundTest (Encodable.encode (data G i),c) u) ↔
      ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → (best G i k : ℝ) / 2^k ≤ C) := by
  refine ⟨?_,(Zenodo.strict_rate.2.1 G i).2.2.2.symm,(Zenodo.critical_boundedness.1 G i).symm⟩
  rw [readTable,Encodable.encodek];rfl

-- A single program returns both endpoints for all positive accuracies.
open Encodable

example :
    ∃ c : Nat.Partrec.Code,
      ∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (i : Fin n)
        (a b : ℕ), 0 < a → 0 < b →
        ∃ l d u t k : ℕ,
          c.eval (encode (encode (data G i),a,b)) = Part.some (encode ((l,d),(u,t))) ∧
          c.evaln k (encode (encode (data G i),a,b)) = some (encode ((l,d),(u,t))) ∧
          (0 < l ∧ 0 < d) ∧ (0 < u ∧ 0 < t) ∧
          ((l / (d:ℚ) : ℚ) : ℝ) < rate G i ∧ rate G i < ((u / (t:ℚ) : ℚ) : ℝ) ∧
          (u / (t:ℚ) : ℚ) - l / (d:ℚ) < a / (b:ℚ) :=
  Zenodo.strict_rate.1
