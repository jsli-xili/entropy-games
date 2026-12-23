import EntropyGames.TM2.BitPolyFearnleyEllipsoid

/-!
# Integer-State Recursive Fearnley Solver, Explicit Call Stack & Polynomial Size Bounds

Bridges `recSolveCompressedPoly` (`RoundedEllipsoid.lean`) to a bounded-size iterative
explicit-call-stack transition system over `ZCompressedState` ready for `clampedLoop`
compilation in `BitPolyFearnleySolver.lean`:

1. **`recSolveCompressedPolyZ`**: pure integer-weight (`ZCompressedState`) counterpart of
   `recSolveCompressedPoly`, with exact simulation theorem `recSolveCompressedPolyZ_eq`.
2. **Global Cut-Alignment & Bit-Length Invariant (`ZStateInv`)**: tracks exact 2-power
   divisibility, weight bit-length (`≤ Q_exp + 2 * steps`), DBM entry magnitude (`≤ 2 * N + 2`),
   and monotonically growing `DBMCuts` (`CardLe (2 + 7 * steps)`), yielding an explicit
   polynomial upper bound on `(encodeZState zst).length` at every point in the recursion tree.
3. **Explicit-Call-Stack Machine (`SolverState`, `solverStep`)**: simulates
   `recSolveCompressedPolyZ` in exactly `stackSteps N d D D ≤ 10 * totalRecSteps N d D D + 1`
   steps with stack depth `≤ D` and explicit polynomial state-encoding length bound at every step.
-/

namespace EntropyGames.TM2.BitPolyFearnleyState

set_option autoImplicit false

/-- Exact divisibility of all cell integer weights by `2 ^ e`. -/
def ZCompressedState.DivisibleByPow2 {N d D : ℕ} (zst : ZCompressedState N d D) (e : ℕ) : Prop :=
  zst.DivisibleBy ((2 ^ e : ℕ) : ℤ)

theorem ZCompressedState.DivisibleByPow2.monoLe {N d D : ℕ} {zst : ZCompressedState N d D}
    {e1 e2 : ℕ} (h : zst.DivisibleByPow2 e1) (hle : e2 ≤ e1) : zst.DivisibleByPow2 e2 := by
  have hdvd : ((2 ^ e2 : ℕ) : ℤ) ∣ ((2 ^ e1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hle
  exact ⟨fun dirs c hc => dvd_trans hdvd (h.1 dirs c hc),
    fun dep dirs dir5 c hc => dvd_trans hdvd (h.2 dep dirs dir5 c hc)⟩


end EntropyGames.TM2.BitPolyFearnleyState

namespace EntropyGames.Fearnley

set_option autoImplicit false

/-- Pointwise inclusion on `DBMCuts k`. -/
def DBMCuts.Le {k : ℕ} (S1 S2 : DBMCuts k) : Prop :=
  (∀ i, S1.coordCuts i ⊆ S2.coordCuts i) ∧ (∀ i j, S1.diffCuts i j ⊆ S2.diffCuts i j)

theorem DBMCuts.Le.refl {k : ℕ} (S : DBMCuts k) : S.Le S :=
  ⟨fun _ => Finset.Subset.refl _, fun _ _ => Finset.Subset.refl _⟩

theorem DBMCuts.Le.trans {k : ℕ} {S1 S2 S3 : DBMCuts k} (h1 : S1.Le S2) (h2 : S2.Le S3) : S1.Le S3 :=
  ⟨fun i => Finset.Subset.trans (h1.1 i) (h2.1 i), fun i j => Finset.Subset.trans (h1.2 i j) (h2.2 i j)⟩

theorem DBM.Aligned.monoLe {k : ℕ} {M : DBM k} {S1 S2 : DBMCuts k}
    (h : M.Aligned S1) (hle : S1.Le S2) : M.Aligned S2 :=
  h.mono hle.1 hle.2

/-- Uniform cardinality bound on a `DBMCuts k`. -/
def DBMCuts.CardLe {k : ℕ} (S : DBMCuts k) (C : ℕ) : Prop :=
  (∀ i, (S.coordCuts i).card ≤ C) ∧ (∀ i j, (S.diffCuts i j).card ≤ C)


/-- Every entry of a `DBM k` has absolute value `≤ B`. -/
def DBM.EntriesBounded {k : ℕ} (M : DBM k) (B : ℕ) : Prop :=
  (∀ i, |M.lo i| ≤ (B : ℤ) ∧ |M.hi i| ≤ (B : ℤ)) ∧
  (∀ i j, |M.diffHi i j| ≤ (B : ℤ))

theorem DBM.EntriesBounded.addLo {k : ℕ} {M : DBM k} {B : ℕ}
    (h : M.EntriesBounded B) (i : Fin k) (c : ℤ) (hc : |c| ≤ (B : ℤ)) :
    (M.addLo i c).EntriesBounded B := by
  refine ⟨fun r => ?_, h.2⟩
  unfold DBM.addLo; dsimp only
  split_ifs with hri
  · refine ⟨?_, (h.1 r).2⟩
    rcases le_total (M.lo r) c with hle | hle
    · rw [max_eq_right hle]; exact hc
    · rw [max_eq_left hle]; exact (h.1 r).1
  · exact h.1 r

theorem DBM.EntriesBounded.addHi {k : ℕ} {M : DBM k} {B : ℕ}
    (h : M.EntriesBounded B) (i : Fin k) (c : ℤ) (hc : |c| ≤ (B : ℤ)) :
    (M.addHi i c).EntriesBounded B := by
  refine ⟨fun r => ?_, h.2⟩
  unfold DBM.addHi; dsimp only
  split_ifs with hri
  · refine ⟨(h.1 r).1, ?_⟩
    rcases le_total (M.hi r) c with hle | hle
    · rw [min_eq_left hle]; exact (h.1 r).2
    · rw [min_eq_right hle]; exact hc
  · exact h.1 r

theorem DBM.EntriesBounded.addDiff {k : ℕ} {M : DBM k} {B : ℕ}
    (h : M.EntriesBounded B) (i j : Fin k) (c : ℤ) (hc : |c| ≤ (B : ℤ)) :
    (M.addDiff i j c).EntriesBounded B := by
  refine ⟨h.1, fun a b => ?_⟩
  unfold DBM.addDiff; dsimp only
  split_ifs
  · rcases le_total (M.diffHi a b) c with hle | hle
    · rw [min_eq_left hle]; exact h.2 a b
    · rw [min_eq_right hle]; exact hc
  · exact h.2 a b

theorem DBM.EntriesBounded.inter {k : ℕ} {M1 M2 : DBM k} {B : ℕ}
    (h1 : M1.EntriesBounded B) (h2 : M2.EntriesBounded B) :
    (dbmInter M1 M2).EntriesBounded B := by
  refine ⟨fun r => ⟨?_, ?_⟩, fun a b => ?_⟩
  · unfold dbmInter; dsimp only
    rcases le_total (M1.lo r) (M2.lo r) with hle | hle
    · rw [max_eq_right hle]; exact (h2.1 r).1
    · rw [max_eq_left hle]; exact (h1.1 r).1
  · unfold dbmInter; dsimp only
    rcases le_total (M1.hi r) (M2.hi r) with hle | hle
    · rw [min_eq_left hle]; exact (h1.1 r).2
    · rw [min_eq_right hle]; exact (h2.1 r).2
  · unfold dbmInter; dsimp only
    rcases le_total (M1.diffHi a b) (M2.diffHi a b) with hle | hle
    · rw [min_eq_left hle]; exact h1.2 a b
    · rw [min_eq_right hle]; exact h2.2 a b


end EntropyGames.Fearnley

namespace EntropyGames.TM2
namespace BitPolyFearnleyRec

open EntropyGames.Fearnley
open EntropyGames.TM2.BitPolyArith
open EntropyGames.TM2.BitPolyFearnleyPrim
open EntropyGames.TM2.BitPolyFearnleyDBM
open EntropyGames.TM2.BitPolyFearnleyState
open EntropyGames.TM2.BitPolyFearnleyEllipsoid

set_option autoImplicit false

/-! ## 1. Integer-State Recursive Solver (`recSolveCompressedPolyZ`) -/

/-- Pure integer-state recursive Fearnley solver mirroring `recSolveCompressedPoly`. -/
def recSolveCompressedPolyZ {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) :
    (rem : ℕ) → List (Fin d → ℕ) → ZCompressedState N d (recDepth d) →
    (Fin d → ℕ) × ZCompressedState N d (recDepth d) × Option (Fin d → ℕ)
  | 0, anc, zst => (coordMedian anc, zst, none)
  | rem + 1, anc, zst =>
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      loop rem anc j K zst [] none
where
  loop (rem : ℕ) (anc : List (Fin d → ℕ)) (j : ℕ) :
      ℕ → ZCompressedState N d (recDepth d) → List (Fin d → ℕ) → Option (Fin d → ℕ) →
      (Fin d → ℕ) × ZCompressedState N d (recDepth d) × Option (Fin d → ℕ)
    | 0, zstCur, ysRev, found => (coordMedian ysRev.reverse, zstCur, found)
    | k + 1, zstCur, ysRev, found =>
        let x : Fin d → ℕ := fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat
        let zstChild := updateZThresholdsPruned j x (scaleZState14 zstCur)
        let rC := recSolveCompressedPolyZ f V W_nat Q_denom rem (anc ++ [x]) zstChild
        let found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
        let v' := modFeedback x rC.1 (f rC.1)
        let zstNext := roundZUpdatePruned x v' zstCur rC.2.1
        loop rem anc j k zstNext (rC.1 :: ysRev) found1

theorem divByPow2_initZState (N d D Q_exp : ℕ) :
    (initZState N d D ((2 ^ Q_exp : ℕ) : ℤ)).DivisibleByPow2 Q_exp :=
  ⟨fun _ c hc => by simp [initZState] at hc; subst hc; exact dvd_refl _,
   fun _ _ _ c hc => by simp [initZState] at hc; subst hc; exact dvd_refl _⟩

theorem divByPow2_scaleZState14 {N d D e : ℕ} {zst : ZCompressedState N d D}
    (h : zst.DivisibleByPow2 e) (he : 14 ≤ e) :
    (scaleZState14 zst).DivisibleByPow2 (e - 14) := by
  have hpow : ((2 ^ e : ℕ) : ℤ) = 16384 * ((2 ^ (e - 14) : ℕ) : ℤ) := by
    have : 2 ^ e = 2 ^ 14 * 2 ^ (e - 14) := by rw [← pow_add, Nat.add_sub_of_le he]
    exact_mod_cast this
  have hdiv : ∀ w : ℤ, ((2 ^ e : ℕ) : ℤ) ∣ w → ((2 ^ (e - 14) : ℕ) : ℤ) ∣ (w / 16384) := by
    intro w ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, hpow, mul_assoc, Int.mul_ediv_cancel_left _ (by decide : (16384 : ℤ) ≠ 0)]
  refine ⟨fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
  · simp only [scaleZState14, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hdiv c0.wInt (h.1 dirs c0 hc0)
  · simp only [scaleZState14, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    exact hdiv c0.wInt (h.2 dep dirs dir5 c0 hc0)

theorem divByPow2_updateZThresholdsPruned {N d D e : ℕ} (j : ℕ) (x : Fin d → ℕ)
    {zst : ZCompressedState N d D} (h : zst.DivisibleByPow2 e) :
    (updateZThresholdsPruned j x zst).DivisibleByPow2 e := by
  refine ⟨fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
  · simp only [updateZThresholdsPruned, List.mem_filter] at hc
    exact h.1 dirs c hc.1
  · simp only [updateZThresholdsPruned, List.mem_filter] at hc
    have hc1 := hc.1
    split_ifs at hc1 with hdep
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc1
      obtain ⟨c0, hc0, rfl | rfl⟩ := hc1
      · exact h.2 dep dirs dir5 c0 hc0
      · exact h.2 dep dirs dir5 c0 hc0
    · exact h.2 dep dirs dir5 c hc1

private theorem dvd_scalePayoffZ {w pay : ℤ} {e : ℕ}
    (h : ((2 ^ e : ℕ) : ℤ) ∣ w) (he : 18 ≤ e) :
    ((2 ^ (e - 18) : ℕ) : ℤ) ∣ scalePayoffZ w pay := by
  obtain ⟨k, rfl⟩ := h
  have hpow : ((2 ^ e : ℕ) : ℤ) = 262144 * ((2 ^ (e - 18) : ℕ) : ℤ) := by
    have : 2 ^ e = 2 ^ 18 * 2 ^ (e - 18) := by rw [← pow_add, Nat.add_sub_of_le he]
    exact_mod_cast this
  unfold scalePayoffZ
  have hmul : 16383 * (((2 ^ e : ℕ) : ℤ) * k) * pay =
      262144 * (((2 ^ (e - 18) : ℕ) : ℤ) * (16383 * k * pay)) := by
    rw [hpow]; ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by decide : (262144 : ℤ) ≠ 0)]
  exact dvd_mul_right _ _

private lemma mem_split_triple {α : Type*} {c a b d : α} {p : Prop} [Decidable p]
    (h : c ∈ a :: ((if p then [b] else []) ++ [d])) :
    c = a ∨ (p ∧ c = b) ∨ c = d := by
  split_ifs at h with hp <;> simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hp, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · simp only [false_or] at h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

theorem divByPow2_roundZUpdatePruned {N d D e1 e2 : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    {zst zstRet : ZCompressedState N d D}
    (h1 : zst.DivisibleByPow2 e1) (he1 : 18 ≤ e1)
    (h2 : zstRet.DivisibleByPow2 e2) :
    (roundZUpdatePruned x v' zst zstRet).DivisibleByPow2 (min (e1 - 18) e2) := by
  have hdvd1 : ((2 ^ min (e1 - 18) e2 : ℕ) : ℤ) ∣ ((2 ^ (e1 - 18) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 (min_le_left _ _)
  have hdvd2 : ((2 ^ min (e1 - 18) e2 : ℕ) : ℤ) ∣ ((2 ^ e2 : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 (min_le_right _ _)
  have hsp_def : ∀ dirs c0, c0 ∈ zst.defaultCells dirs →
      ∀ c1 ∈ splitZDefaultByPayoff dirs x v' c0, ((2 ^ (e1 - 18) : ℕ) : ℤ) ∣ c1.wInt := by
    intro dirs c0 hc0 c1 hc1
    unfold splitZDefaultByPayoff at hc1
    simp only [List.mem_flatMap] at hc1
    obtain ⟨mask, _, hmem⟩ := hc1
    cases hres : restrictArgmaxMaskZ id (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c0.dbm mask with
    | none => rw [hres] at hmem; simp at hmem
    | some M =>
      rw [hres] at hmem; dsimp only at hmem
      rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl <;>
        exact dvd_scalePayoffZ (h1.1 dirs c0 hc0) he1
  have hsp_dyn : ∀ dep dirs dir5 c0, c0 ∈ zst.dynamicCells dep dirs dir5 →
      ∀ c1 ∈ splitZDynamicByPayoff dirs x v' c0, ((2 ^ (e1 - 18) : ℕ) : ℤ) ∣ c1.wInt := by
    intro dep dirs dir5 c0 hc0 c1 hc1
    unfold splitZDynamicByPayoff at hc1
    simp only [List.mem_flatMap] at hc1
    obtain ⟨mask, _, hmem⟩ := hc1
    cases hres : restrictArgmaxMaskZ Fin.castSucc (fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) c0.dbm mask with
    | none => rw [hres] at hmem; simp at hmem
    | some M =>
      rw [hres] at hmem; dsimp only at hmem
      cases hreg : c0.regime with
      | constTau τ0 =>
        rw [hreg] at hmem; dsimp only at hmem
        rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl <;>
          exact dvd_scalePayoffZ (h1.2 dep dirs dir5 c0 hc0) he1
      | dynTau zAnc =>
        rw [hreg] at hmem; dsimp only at hmem
        rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl <;>
          exact dvd_scalePayoffZ (h1.2 dep dirs dir5 c0 hc0) he1
  refine ⟨fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
  · simp only [roundZUpdatePruned, addZDefaultCellLists, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨c1, ⟨c0, hc0, hc1⟩, c2, hc2, rfl⟩, _⟩ := hc
    exact dvd_add (dvd_trans hdvd1 (hsp_def dirs c0 hc0 c1 hc1)) (dvd_trans hdvd2 (h2.1 dirs c2 hc2))
  · simp only [roundZUpdatePruned, addZDynamicCellLists, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨c1, ⟨c0, hc0, hc1⟩, c2, hc2, rfl⟩, _⟩ := hc
    exact dvd_add (dvd_trans hdvd1 (hsp_dyn dep dirs dir5 c0 hc0 c1 hc1))
      (dvd_trans hdvd2 (h2.2 dep dirs dir5 c2 hc2))

/-! ### Exact Simulation of `recSolveCompressedPoly` by `recSolveCompressedPolyZ` -/

theorem recSolveCompressedPolyZ_simulates {N d : ℕ} (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) (hQ : 0 < Q_denom) :
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (zst : ZCompressedState N d (recDepth d)) (e : ℕ),
      zst.DivisibleByPow2 e →
      qExpBound N d (recDepth d) rem ≤ e →
      let rZ := recSolveCompressedPolyZ f V W_nat Q_denom rem anc zst
      let rC := recSolveCompressedPoly f V W_nat Q_denom rem anc (zst.toCompressedState Q_denom)
      rZ.1 = rC.1 ∧
      rZ.2.2 = rC.2.2 ∧
      rZ.2.1.toCompressedState Q_denom = rC.2.1 ∧
      rZ.2.1.DivisibleByPow2 (e - qExpBound N d (recDepth d) rem) := by
  intro rem
  induction rem with
  | zero =>
    intro anc zst e hdiv _
    simp only [recSolveCompressedPolyZ, recSolveCompressedPoly, qExpBound, Nat.sub_zero]
    exact ⟨trivial, trivial, trivial, hdiv⟩
  | succ rem ih =>
    intro anc zst e hdiv he
    set j := recDepth d - (rem + 1)
    set K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
    set stepQ := max 18 (14 + qExpBound N d (recDepth d) rem)
    have hloop : ∀ (k : ℕ) (zstCur : ZCompressedState N d (recDepth d))
        (eK : ℕ) (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
        zstCur.DivisibleByPow2 eK →
        k * stepQ ≤ eK →
        let rZ := recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j k zstCur ysRev found
        let rC := recSolveCompressedPoly.loop f V W_nat Q_denom rem anc j k
          (zstCur.toCompressedState Q_denom) ysRev found
        rZ.1 = rC.1 ∧
        rZ.2.2 = rC.2.2 ∧
        rZ.2.1.toCompressedState Q_denom = rC.2.1 ∧
        rZ.2.1.DivisibleByPow2 (eK - k * stepQ) := by
      intro k
      induction k with
      | zero =>
        intro zstCur eK ysRev found hdivK _
        simp only [recSolveCompressedPolyZ.loop, recSolveCompressedPoly.loop, zero_mul, Nat.sub_zero]
        exact ⟨trivial, trivial, trivial, hdivK⟩
      | succ k' ihk =>
        intro zstCur eK ysRev found hdivK heK
        rw [recSolveCompressedPolyZ.loop, recSolveCompressedPoly.loop]
        dsimp only
        have hstep_le : stepQ ≤ eK := le_trans (Nat.le_mul_of_pos_left stepQ (Nat.succ_pos k')) heK
        have h18 : 18 ≤ eK := le_trans (le_max_left _ _) hstep_le
        have h14 : 14 ≤ eK := by omega
        have hx_eq : (fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat) =
            ellipsoidBalOracleRounded (zstCur.toCompressedState Q_denom) W_nat Q_denom := by
          funext i
          rw [← ellipsoidBalOracleRoundedZ_eq hN hQ zstCur W_nat i, Int.toNat_natCast]
        rw [hx_eq]
        set x := ellipsoidBalOracleRounded (zstCur.toCompressedState Q_denom) W_nat Q_denom
        have hdiv14 : zstCur.DivisibleBy 16384 := by
          have := hdivK.monoLe h14
          simpa [ZCompressedState.DivisibleByPow2] using this
        have hdiv18 : zstCur.DivisibleBy 262144 := by
          have := hdivK.monoLe h18
          simpa [ZCompressedState.DivisibleByPow2] using this
        have hchild_st : (updateZThresholdsPruned j x (scaleZState14 zstCur)).toCompressedState Q_denom =
            updateCompressedThresholdsPruned j x (scaleCompressedState cFrac (zstCur.toCompressedState Q_denom)) := by
          rw [toCompressedState_updateZThresholdsPruned, toCompressedState_scaleZState14 zstCur hdiv14]
        have hchild_div : (updateZThresholdsPruned j x (scaleZState14 zstCur)).DivisibleByPow2 (eK - 14) :=
          divByPow2_updateZThresholdsPruned j x (divByPow2_scaleZState14 hdivK h14)
        have hchild_e : qExpBound N d (recDepth d) rem ≤ eK - 14 := by
          have : 14 + qExpBound N d (recDepth d) rem ≤ stepQ := le_max_right _ _
          omega
        have hC := ih (anc ++ [x]) (updateZThresholdsPruned j x (scaleZState14 zstCur))
          (eK - 14) hchild_div hchild_e
        rw [hchild_st] at hC
        obtain ⟨hC1, hC22, hCst, hCdiv⟩ := hC
        set rCZ := recSolveCompressedPolyZ f V W_nat Q_denom rem (anc ++ [x])
          (updateZThresholdsPruned j x (scaleZState14 zstCur))
        set rCC := recSolveCompressedPoly f V W_nat Q_denom rem (anc ++ [x])
          (updateCompressedThresholdsPruned j x (scaleCompressedState cFrac (zstCur.toCompressedState Q_denom)))
        have hnext_st : (roundZUpdatePruned x (modFeedback x rCZ.1 (f rCZ.1)) zstCur rCZ.2.1).toCompressedState Q_denom =
            roundCompressedUpdatePruned x (modFeedback x rCC.1 (f rCC.1))
              (zstCur.toCompressedState Q_denom) rCC.2.1 := by
          rw [hC1, toCompressedState_roundZUpdatePruned _ _ zstCur rCZ.2.1 hdiv18, hCst]
        have hnext_div0 := divByPow2_roundZUpdatePruned x (modFeedback x rCZ.1 (f rCZ.1)) hdivK h18 hCdiv
        have hmin_eq : min (eK - 18) (eK - 14 - qExpBound N d (recDepth d) rem) = eK - stepQ := by
          dsimp only [stepQ]; omega
        rw [hmin_eq] at hnext_div0
        have heNext : k' * stepQ ≤ eK - stepQ := by
          have : (k' + 1) * stepQ = k' * stepQ + stepQ := by ring
          omega
        have hstep := ihk (roundZUpdatePruned x (modFeedback x rCZ.1 (f rCZ.1)) zstCur rCZ.2.1)
          (eK - stepQ) (rCZ.1 :: ysRev) (found.or (rCZ.2.2.or (if V rCZ.1 then some rCZ.1 else none)))
          hnext_div0 heNext
        rw [hnext_st] at hstep
        have heq_sub : eK - stepQ - k' * stepQ = eK - (k' + 1) * stepQ := by
          have : (k' + 1) * stepQ = stepQ + k' * stepQ := by ring
          omega
        rw [heq_sub] at hstep
        simpa [rCZ, rCC, hC1, hC22] using hstep
    rw [recSolveCompressedPolyZ, recSolveCompressedPoly]
    exact hloop K zst e [] none hdiv he

/-! ## 2. Polynomial Cell-Count, Cut-Alignment, Weight & Encoding-Size Bounds -/

/-- Family of DBM cut-sets indexed by every default and dynamic bucket. -/
structure ZStateCuts (d D : ℕ) where
  defCuts : (Fin 4 → SignedCoord d) → DBMCuts 4
  dynCuts : Fin D → (Fin 4 → SignedCoord d) → SignedCoord d → DBMCuts 5

/-- Pointwise inclusion on `ZStateCuts`. -/
def ZStateCuts.Le {d D : ℕ} (S1 S2 : ZStateCuts d D) : Prop :=
  (∀ dirs, (S1.defCuts dirs).Le (S2.defCuts dirs)) ∧
  (∀ dep dirs dir5, (S1.dynCuts dep dirs dir5).Le (S2.dynCuts dep dirs dir5))

theorem ZStateCuts.Le.refl {d D : ℕ} (S : ZStateCuts d D) : S.Le S :=
  ⟨fun _ => DBMCuts.Le.refl _, fun _ _ _ => DBMCuts.Le.refl _⟩

theorem ZStateCuts.Le.trans {d D : ℕ} {S1 S2 S3 : ZStateCuts d D} (h1 : S1.Le S2) (h2 : S2.Le S3) :
    S1.Le S3 :=
  ⟨fun dirs => (h1.1 dirs).trans (h2.1 dirs), fun dep dirs dir5 => (h1.2 dep dirs dir5).trans (h2.2 dep dirs dir5)⟩

/-- Uniform cardinality bound across all buckets of `ZStateCuts`. -/
def ZStateCuts.CardLe {d D : ℕ} (S : ZStateCuts d D) (C : ℕ) : Prop :=
  (∀ dirs, (S.defCuts dirs).CardLe C) ∧
  (∀ dep dirs dir5, (S.dynCuts dep dirs dir5).CardLe C)

/-- Structural size & cut-alignment invariant for `ZCompressedState`. -/
structure ZStateBounded {N d D : ℕ} (zst : ZCompressedState N d D)
    (ancS : Fin D → SignedCoord d → ℤ) (S : ZStateCuts d D) (C W_max : ℕ) : Prop where
  anc_bd : ∀ dep dir5, |ancS dep dir5| ≤ (N : ℤ)
  cuts_card : S.CardLe C
  def_inv : ∀ dirs, ∀ c ∈ zst.defaultCells dirs,
    c.dbm.isNonEmpty = true ∧
    0 ≤ c.wInt ∧ c.wInt ≤ (W_max : ℤ) ∧
    c.τ0 = 1 ∧
    c.dbm.EntriesBounded (2 * N + 2) ∧
    c.dbm.Aligned (S.defCuts dirs)
  dyn_inv : ∀ dep dirs dir5, ∀ c ∈ zst.dynamicCells dep dirs dir5,
    c.dbm.isNonEmpty = true ∧
    0 ≤ c.wInt ∧ c.wInt ≤ (W_max : ℤ) ∧
    (c.regime = .constTau N ∨ c.regime = .constTau 1 ∨ c.regime = .dynTau (ancS dep dir5)) ∧
    c.dbm.EntriesBounded (2 * N + 2) ∧
    c.dbm.Aligned (S.dynCuts dep dirs dir5)

/-- Bucket-length bound for any `ZCompressedState` satisfying `Represents` + `ZStateBounded`. -/
theorem zdefaultCells_length_le {N d D Q_denom C W_max : ℕ}
    {zst : ZCompressedState N d D} {w : Bettor N d D → ℚ} {τ : Bettor N d D → ℤ}
    {ancS : Fin D → SignedCoord d → ℤ} {S : ZStateCuts d D}
    (hrep : (zst.toCompressedState Q_denom).Represents w τ)
    (hbd : ZStateBounded zst ancS S C W_max) (dirs : Fin 4 → SignedCoord d) :
    (zst.defaultCells dirs).length ≤ (C + 1) ^ 20 := by
  have hdisj : ∀ (a b : Fin ((zst.defaultCells dirs).map ZDefaultCell.dbm).length), a ≠ b →
      ∀ z : Fin 4 → ℤ, ((zst.defaultCells dirs).map ZDefaultCell.dbm)[a].Mem z →
        ¬ ((zst.defaultCells dirs).map ZDefaultCell.dbm)[b].Mem z := by
    intro a b hab z hma hmb
    have hlen_eq : ((zst.toCompressedState Q_denom).defaultCells dirs).length = (zst.defaultCells dirs).length := by
      simp [ZCompressedState.toCompressedState]
    have ha_lt : a.val < (zst.defaultCells dirs).length := by simpa using a.isLt
    have hb_lt : b.val < (zst.defaultCells dirs).length := by simpa using b.isLt
    have hma' : (((zst.toCompressedState Q_denom).defaultCells dirs)[a.val]'(by omega)).dbm.Mem z := by
      simpa [ZCompressedState.toCompressedState, ZDefaultCell.toDefaultCell] using hma
    have hmb' : (((zst.toCompressedState Q_denom).defaultCells dirs)[b.val]'(by omega)).dbm.Mem z := by
      simpa [ZCompressedState.toCompressedState, ZDefaultCell.toDefaultCell] using hmb
    have hbox := (hrep.1 dirs).2.1 (((zst.toCompressedState Q_denom).defaultCells dirs)[a.val]'(by omega))
      (List.getElem_mem _) z hma'
    obtain ⟨idx, _, huniq⟩ := (hrep.1 dirs).2.2.1 z hbox
    have ha := huniq ⟨a.val, by omega⟩ hma'
    have hb := huniq ⟨b.val, by omega⟩ hmb'
    exact hab (Fin.ext (by simpa [← ha] using congrArg Fin.val hb.symm))
  have hlen := card_disjoint_nonempty_aligned_uniform ((zst.defaultCells dirs).map ZDefaultCell.dbm)
    (S.defCuts dirs) C
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (DBM.isNonEmpty_iff c.dbm).mp (hbd.def_inv dirs c hc).1)
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hbd.def_inv dirs c hc).2.2.2.2.2)
    hdisj (hbd.cuts_card.1 dirs).1 (hbd.cuts_card.1 dirs).2
  simpa using hlen

theorem zdynamicCells_length_le {N d D Q_denom C W_max : ℕ}
    {zst : ZCompressedState N d D} {w : Bettor N d D → ℚ} {τ : Bettor N d D → ℤ}
    {ancS : Fin D → SignedCoord d → ℤ} {S : ZStateCuts d D}
    (hrep : (zst.toCompressedState Q_denom).Represents w τ)
    (hbd : ZStateBounded zst ancS S C W_max)
    (dep : Fin D) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) :
    (zst.dynamicCells dep dirs dir5).length ≤ (C + 1) ^ 30 := by
  have hdisj : ∀ (a b : Fin ((zst.dynamicCells dep dirs dir5).map ZDynamicCell.dbm).length), a ≠ b →
      ∀ z : Fin 5 → ℤ, ((zst.dynamicCells dep dirs dir5).map ZDynamicCell.dbm)[a].Mem z →
        ¬ ((zst.dynamicCells dep dirs dir5).map ZDynamicCell.dbm)[b].Mem z := by
    intro a b hab z hma hmb
    have hlen_eq : ((zst.toCompressedState Q_denom).dynamicCells dep dirs dir5).length =
        (zst.dynamicCells dep dirs dir5).length := by
      simp [ZCompressedState.toCompressedState]
    have ha_lt : a.val < (zst.dynamicCells dep dirs dir5).length := by simpa using a.isLt
    have hb_lt : b.val < (zst.dynamicCells dep dirs dir5).length := by simpa using b.isLt
    have hma' : (((zst.toCompressedState Q_denom).dynamicCells dep dirs dir5)[a.val]'(by omega)).dbm.Mem z := by
      simpa [ZCompressedState.toCompressedState, ZDynamicCell.toDynamicCell] using hma
    have hmb' : (((zst.toCompressedState Q_denom).dynamicCells dep dirs dir5)[b.val]'(by omega)).dbm.Mem z := by
      simpa [ZCompressedState.toCompressedState, ZDynamicCell.toDynamicCell] using hmb
    have hbox := (hrep.2 dep dirs dir5).2.1
      (((zst.toCompressedState Q_denom).dynamicCells dep dirs dir5)[a.val]'(by omega))
      (List.getElem_mem _) z hma'
    obtain ⟨idx, _, huniq⟩ := (hrep.2 dep dirs dir5).2.2.1 z hbox
    have ha := huniq ⟨a.val, by omega⟩ hma'
    have hb := huniq ⟨b.val, by omega⟩ hmb'
    exact hab (Fin.ext (by simpa [← ha] using congrArg Fin.val hb.symm))
  have hlen := card_disjoint_nonempty_aligned_uniform
    ((zst.dynamicCells dep dirs dir5).map ZDynamicCell.dbm)
    (S.dynCuts dep dirs dir5) C
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (DBM.isNonEmpty_iff c.dbm).mp (hbd.dyn_inv dep dirs dir5 c hc).1)
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hbd.dyn_inv dep dirs dir5 c hc).2.2.2.2.2)
    hdisj (hbd.cuts_card.2 dep dirs dir5).1 (hbd.cuts_card.2 dep dirs dir5).2
  simpa using hlen

/-! ### Preservation of `ZStateBounded` Across All State Operations -/

private lemma dirLo_le_dirHi {N : ℕ} (hN : 2 ≤ N) (s : Sign) : dirLo N s ≤ dirHi N s := by
  unfold dirLo dirHi; cases s <;> simp <;> omega

private lemma dirLo_abs_le (N : ℕ) (s : Sign) : |dirLo N s| ≤ (N + 1 : ℤ) := by
  have hhalf : N / 2 ≤ N := Nat.div_le_self N 2
  unfold dirLo; cases s <;> simp [abs_le] <;> omega

private lemma dirHi_abs_le (N : ℕ) (s : Sign) : |dirHi N s| ≤ (N + 1 : ℤ) := by
  have hhalf : N / 2 ≤ N := Nat.div_le_self N 2
  unfold dirHi; cases s <;> simp [abs_le] <;> omega

private lemma boxDBM4_nonEmpty {N d : ℕ} (hN : 2 ≤ N) (dirs : Fin 4 → SignedCoord d) :
    (boxDBM4 N dirs).isNonEmpty = true := by
  rw [DBM.isNonEmpty_iff]
  refine ⟨fun r => dirLo N (dirs r).2, (mem_boxDBM4 N dirs _).mpr fun r => ⟨le_refl _, dirLo_le_dirHi hN _⟩⟩

private lemma boxDBM5_nonEmpty {N d : ℕ} (hN : 2 ≤ N) (dirs : Fin 4 → SignedCoord d)
    (dir5 : SignedCoord d) :
    (boxDBM5 N dirs dir5).isNonEmpty = true := by
  rw [DBM.isNonEmpty_iff]
  refine ⟨Fin.snoc (α := fun _ => ℤ) (fun m => dirLo N (dirs m).2) (dirLo N dir5.2),
    (mem_boxDBM5 N dirs dir5 _).mpr ⟨fun m => by simp [Fin.snoc_castSucc, dirLo_le_dirHi hN],
      by
        rw [Fin.snoc_last]
        exact ⟨le_refl _, dirLo_le_dirHi hN _⟩⟩⟩

private lemma boxDBM4_entriesBounded {N d : ℕ} (dirs : Fin 4 → SignedCoord d) :
    (boxDBM4 N dirs).EntriesBounded (2 * N + 2) := by
  refine ⟨fun r => ⟨?_, ?_⟩, fun i j => ?_⟩
  · have := dirLo_abs_le N (dirs r).2; unfold boxDBM4; dsimp only; rw [abs_le] at *; omega
  · have := dirHi_abs_le N (dirs r).2; unfold boxDBM4; dsimp only; rw [abs_le] at *; omega
  · have h1 := dirHi_abs_le N (dirs i).2; have h2 := dirLo_abs_le N (dirs j).2
    unfold boxDBM4; dsimp only; rw [abs_le] at *; omega

private lemma boxDBM5_entriesBounded {N d : ℕ} (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) :
    (boxDBM5 N dirs dir5).EntriesBounded (2 * N + 2) := by
  have hsnocLo : ∀ r : Fin 5, |(boxDBM5 N dirs dir5).lo r| ≤ (N + 1 : ℤ) := by
    intro r; unfold boxDBM5; dsimp only
    refine Fin.lastCases ?_ (fun m => ?_) r
    · rw [Fin.snoc_last]; exact dirLo_abs_le N dir5.2
    · rw [Fin.snoc_castSucc]; exact dirLo_abs_le N (dirs m).2
  have hsnocHi : ∀ r : Fin 5, |(boxDBM5 N dirs dir5).hi r| ≤ (N + 1 : ℤ) := by
    intro r; unfold boxDBM5; dsimp only
    refine Fin.lastCases ?_ (fun m => ?_) r
    · rw [Fin.snoc_last]; exact dirHi_abs_le N dir5.2
    · rw [Fin.snoc_castSucc]; exact dirHi_abs_le N (dirs m).2
  refine ⟨fun r => ⟨by have := hsnocLo r; rw [abs_le] at *; omega,
      by have := hsnocHi r; rw [abs_le] at *; omega⟩, fun i j => ?_⟩
  have h1 := hsnocHi i; have h2 := hsnocLo j
  change |(boxDBM5 N dirs dir5).hi i - (boxDBM5 N dirs dir5).lo j| ≤ (2 * N + 2 : ℕ)
  rw [abs_le] at *; omega

/-- Initial cut-set family for `initZState`. -/
def initZStateCuts (N d D : ℕ) : ZStateCuts d D where
  defCuts := fun dirs =>
    { coordCuts := fun r => { (boxDBM4 N dirs).lo r - 1, (boxDBM4 N dirs).hi r },
      diffCuts := fun i j => { (boxDBM4 N dirs).diffHi i j } }
  dynCuts := fun _ dirs dir5 =>
    { coordCuts := fun r => { (boxDBM5 N dirs dir5).lo r - 1, (boxDBM5 N dirs dir5).hi r },
      diffCuts := fun i j => { (boxDBM5 N dirs dir5).diffHi i j } }

theorem zStateBounded_initZState {N d D W_max : ℕ} (hN : 2 ≤ N) :
    ZStateBounded (initZState N d D (W_max : ℤ)) (fun _ _ => 0) (initZStateCuts N d D) 2 W_max := by
  refine ⟨fun _ _ => by simp, ⟨fun dirs => ⟨fun r => ?_, fun i j => ?_⟩,
    fun dep dirs dir5 => ⟨fun r => ?_, fun i j => ?_⟩⟩, ?_, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _) (by simp [initZStateCuts])
  · simp [initZStateCuts]
  · exact le_trans (Finset.card_insert_le _ _) (by simp [initZStateCuts])
  · simp [initZStateCuts]
  · intro dirs c hc
    simp only [initZState, List.mem_singleton] at hc; subst hc
    exact ⟨boxDBM4_nonEmpty hN dirs, Nat.cast_nonneg _, le_refl _, rfl,
      boxDBM4_entriesBounded dirs,
      ⟨fun r => ⟨by simp [initZStateCuts], by simp [initZStateCuts]⟩,
       fun i j _ => by simp [initZStateCuts]⟩⟩
  · intro dep dirs dir5 c hc
    simp only [initZState, List.mem_singleton] at hc; subst hc
    exact ⟨boxDBM5_nonEmpty hN dirs dir5, Nat.cast_nonneg _, le_refl _, Or.inl rfl,
      boxDBM5_entriesBounded dirs dir5,
      ⟨fun r => ⟨by simp [initZStateCuts], by simp [initZStateCuts]⟩,
       fun i j _ => by simp [initZStateCuts]⟩⟩

theorem zStateBounded_scaleZState14 {N d D C W_max : ℕ}
    {zst : ZCompressedState N d D} {ancS : Fin D → SignedCoord d → ℤ} {S : ZStateCuts d D}
    (h : ZStateBounded zst ancS S C W_max) :
    ZStateBounded (scaleZState14 zst) ancS S C W_max := by
  refine ⟨h.anc_bd, h.cuts_card, fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
  · simp only [scaleZState14, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    obtain ⟨hne, hw0, hwM, hτ, hdbm, hal⟩ := h.def_inv dirs c0 hc0
    exact ⟨hne, Int.ediv_nonneg hw0 (by norm_num),
      le_trans (Int.ediv_le_self (16384 : ℤ) hw0) hwM, hτ, hdbm, hal⟩
  · simp only [scaleZState14, List.mem_map] at hc
    obtain ⟨c0, hc0, rfl⟩ := hc
    obtain ⟨hne, hw0, hwM, hreg, hdbm, hal⟩ := h.dyn_inv dep dirs dir5 c0 hc0
    exact ⟨hne, Int.ediv_nonneg hw0 (by norm_num),
      le_trans (Int.ediv_le_self (16384 : ℤ) hw0) hwM, hreg, hdbm, hal⟩

/-- Cut-set update for `updateZThresholdsPruned j x`. -/
def cutsAfterThreshold {d D : ℕ} (S : ZStateCuts d D) (j : ℕ) (x : Fin d → ℕ) : ZStateCuts d D where
  defCuts := S.defCuts
  dynCuts := fun dep dirs dir5 =>
    if dep.val = j then
      let cut : ℤ := (1 + signValZ dir5.2 * (x dir5.1 : ℤ)) / 2
      { coordCuts := fun r =>
          if r = Fin.last 4 then insert cut ((S.dynCuts dep dirs dir5).coordCuts r)
          else (S.dynCuts dep dirs dir5).coordCuts r,
        diffCuts := (S.dynCuts dep dirs dir5).diffCuts }
    else S.dynCuts dep dirs dir5

theorem cutsAfterThreshold_le {d D : ℕ} (S : ZStateCuts d D) (j : ℕ) (x : Fin d → ℕ) :
    S.Le (cutsAfterThreshold S j x) := by
  refine ⟨fun dirs => DBMCuts.Le.refl _, fun dep dirs dir5 => ?_⟩
  unfold cutsAfterThreshold; dsimp only
  split_ifs
  · refine ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
    dsimp only; split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · exact DBMCuts.Le.refl _

theorem cutsAfterThreshold_cardLe {d D C : ℕ} {S : ZStateCuts d D}
    (h : S.CardLe C) (j : ℕ) (x : Fin d → ℕ) :
    (cutsAfterThreshold S j x).CardLe (C + 1) := by
  refine ⟨fun dirs => ⟨fun r => le_trans ((h.1 dirs).1 r) (Nat.le_succ _),
    fun a b => le_trans ((h.1 dirs).2 a b) (Nat.le_succ _)⟩, fun dep dirs dir5 => ?_⟩
  unfold cutsAfterThreshold; dsimp only
  split_ifs
  · refine ⟨fun r => ?_, fun a b => le_trans ((h.2 dep dirs dir5).2 a b) (Nat.le_succ _)⟩
    dsimp only; split_ifs
    · exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ((h.2 dep dirs dir5).1 r))
    · exact le_trans ((h.2 dep dirs dir5).1 r) (Nat.le_succ _)
  · exact ⟨fun r => le_trans ((h.2 dep dirs dir5).1 r) (Nat.le_succ _),
      fun a b => le_trans ((h.2 dep dirs dir5).2 a b) (Nat.le_succ _)⟩

theorem zStateBounded_updateZThresholdsPruned {N d D C W_max : ℕ}
    (j : ℕ) (x : Fin d → ℕ) (hx : InGrid N d x)
    {zst : ZCompressedState N d D} {ancS : Fin D → SignedCoord d → ℤ} {S : ZStateCuts d D}
    (h : ZStateBounded zst ancS S C W_max) :
    ZStateBounded (updateZThresholdsPruned j x zst)
      (fun dep dir5 => if dep.val = j then signValZ dir5.2 * (x dir5.1 : ℤ) else ancS dep dir5)
      (cutsAfterThreshold S j x) (C + 1) W_max := by
  have hzAnc_bd : ∀ dir5 : SignedCoord d, |signValZ dir5.2 * (x dir5.1 : ℤ)| ≤ (N : ℤ) := by
    intro dir5
    have hx_i := hx dir5.1
    unfold signValZ; cases dir5.2 <;> simp [abs_le] <;> omega
  refine ⟨fun dep dir5 => by split_ifs; exact hzAnc_bd dir5; exact h.anc_bd dep dir5,
    cutsAfterThreshold_cardLe h.cuts_card j x, fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
  · simp only [updateZThresholdsPruned, List.mem_filter] at hc
    obtain ⟨hne, hw0, hwM, hτ, hdbm, hal⟩ := h.def_inv dirs c hc.1
    exact ⟨hc.2, hw0, hwM, hτ, hdbm, hal⟩
  · simp only [updateZThresholdsPruned, List.mem_filter] at hc
    obtain ⟨hc1, hne⟩ := hc
    by_cases hdep : dep.val = j
    · simp only [hdep, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hc1
      obtain ⟨c0, hc0, rfl | rfl⟩ := hc1
      · obtain ⟨_, hw0, hwM, _, hdbm, hal⟩ := h.dyn_inv dep dirs dir5 c0 hc0
        set zAnc : ℤ := signValZ dir5.2 * (x dir5.1 : ℤ)
        set cut : ℤ := (1 + zAnc) / 2
        have hcut_bd : |cut| ≤ (2 * N + 2 : ℕ) := by
          have hz := hzAnc_bd dir5; rw [abs_le] at hz ⊢; omega
        refine ⟨hne, hw0, hwM, Or.inr (Or.inl rfl), hdbm.addHi _ _ hcut_bd, ?_⟩
        have hal' := hal.addHi (Fin.last 4) cut
        simpa [cutsAfterThreshold, hdep] using hal'
      · obtain ⟨_, hw0, hwM, _, hdbm, hal⟩ := h.dyn_inv dep dirs dir5 c0 hc0
        set zAnc : ℤ := signValZ dir5.2 * (x dir5.1 : ℤ)
        set cut : ℤ := (1 + zAnc) / 2
        have hcut1_bd : |cut + 1| ≤ (2 * N + 2 : ℕ) := by
          have hz := hzAnc_bd dir5; rw [abs_le] at hz ⊢; omega
        refine ⟨hne, hw0, hwM, Or.inr (Or.inr (by simp [hdep, zAnc])), hdbm.addLo _ _ hcut1_bd, ?_⟩
        have hal' := hal.addLo (Fin.last 4) (cut + 1)
        have hsub : cut + 1 - 1 = cut := by omega
        rw [hsub] at hal'
        simpa [cutsAfterThreshold, hdep] using hal'
    · simp only [hdep, ↓reduceIte] at hc1
      obtain ⟨_, hw0, hwM, hreg, hdbm, hal⟩ := h.dyn_inv dep dirs dir5 c hc1
      refine ⟨hne, hw0, hwM, ?_, hdbm, ?_⟩
      · simpa [hdep] using hreg
      · simpa [cutsAfterThreshold, hdep] using hal

/-! ### Cut-Set Growth for `roundZUpdatePruned` -/

private def restrictArgmaxMaskZ_cuts {k : ℕ} (emb : Fin 4 → Fin k) (offs : Fin 4 → ℤ)
    (S : DBMCuts k) : DBMCuts k where
  coordCuts := S.coordCuts
  diffCuts := fun a b =>
    (S.diffCuts a b) ∪
      (Finset.univ.image fun p : Fin 4 × Fin 4 =>
        if emb p.1 = a ∧ emb p.2 = b then (offs p.1 - offs p.2) / 2
        else if emb p.2 = a ∧ emb p.1 = b then -((offs p.1 - offs p.2) / 2)
        else (offs p.1 - offs p.2 - 1) / 2) ∪
      (Finset.univ.image fun p : Fin 4 × Fin 4 => (offs p.1 - offs p.2 - 1) / 2)

/-- Explicit finite set of additional cuts introduced by `splitZDefaultByPayoff`. -/
def cutsAfterSplitDef {d : ℕ} (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ)
    (S : DBMCuts 4) : DBMCuts 4 :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  { coordCuts := fun r =>
      insert ((offs r + 1) / 2)
        (insert ((offs r + 1) / 2 - 1)
          (insert ((offs r + 1 - 1) / 2) (S.coordCuts r))),
    diffCuts := fun a b =>
      insert ((offs a - offs b) / 2)
        (insert (-((offs b - offs a) / 2))
          (insert ((offs a - offs b - 1) / 2) (S.diffCuts a b))) }

/-- Explicit finite set of additional cuts introduced by `splitZDynamicByPayoff`. -/
def cutsAfterSplitDyn {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (x : Fin d → ℕ)
    (zAnc : ℤ) (S : DBMCuts 5) : DBMCuts 5 :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  { coordCuts := fun r =>
      if hr : r.val < 4 then
        let m : Fin 4 := ⟨r.val, hr⟩
        insert ((offs m + 1) / 2)
          (insert ((offs m + 1) / 2 - 1)
            (insert ((offs m + 1 - 1) / 2)
              (insert ((offs m + (N : ℤ)) / 2)
                (insert ((offs m + (N : ℤ)) / 2 - 1)
                  (insert ((offs m + (N : ℤ) - 1) / 2) (S.coordCuts r))))))
      else S.coordCuts r,
    diffCuts := fun a b =>
      if ha : a.val < 4 then
        if hb : b.val < 4 then
          let ma : Fin 4 := ⟨a.val, ha⟩
          let mb : Fin 4 := ⟨b.val, hb⟩
          insert ((offs ma - offs mb) / 2)
            (insert (-((offs mb - offs ma) / 2))
              (insert ((offs ma - offs mb - 1) / 2) (S.diffCuts a b)))
        else
          let ma : Fin 4 := ⟨a.val, ha⟩
          insert ((offs ma - zAnc) / 2)
            (insert ((offs ma - zAnc - 1) / 2) (S.diffCuts a b))
      else if hb : b.val < 4 then
        let mb : Fin 4 := ⟨b.val, hb⟩
        insert ((zAnc - offs mb - 1) / 2)
          (insert (-((offs mb - zAnc) / 2)) (S.diffCuts a b))
      else S.diffCuts a b }

private lemma restrictArgmaxMaskZ_aligned_and_bd {k : ℕ}
    (emb : Fin 4 → Fin k) (hemb : Function.Injective emb)
    (offs : Fin 4 → ℤ) (N : ℕ) (hoffs : ∀ m, |offs m| ≤ (N : ℤ))
    (S : DBMCuts k)
    (hS : ∀ m m0 : Fin 4,
      (offs m - offs m0) / 2 ∈ S.diffCuts (emb m) (emb m0) ∧
      -((offs m - offs m0) / 2) ∈ S.diffCuts (emb m0) (emb m) ∧
      (offs m - offs m0 - 1) / 2 ∈ S.diffCuts (emb m) (emb m0))
    (M : DBM k) (hbd : M.EntriesBounded (2 * N + 2)) (hal : M.Aligned S)
    (mask : ℕ) (M' : DBM k) (hres : restrictArgmaxMaskZ emb offs M mask = some M') :
    M'.EntriesBounded (2 * N + 2) ∧ M'.Aligned S := by
  unfold restrictArgmaxMaskZ at hres
  set m0 := minMask4Z mask
  have hfold : ∀ (L : List (Fin 4)) (acc : Option (DBM k)),
      (∀ cur, acc = some cur → cur.EntriesBounded (2 * N + 2) ∧ cur.Aligned S) →
      ∀ out, L.foldl (fun acc m =>
        acc.bind fun cur =>
          if m = m0 then some cur
          else if inMask4Z mask m then
            let diff := offs m - offs m0
            if diff % 2 = 0 then
              some ((cur.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
            else none
          else
            some (cur.addDiff (emb m) (emb m0) ((offs m - offs m0 - 1) / 2))) acc = some out →
        out.EntriesBounded (2 * N + 2) ∧ out.Aligned S := by
    intro L
    induction L with
    | nil => intro acc hacc out hout; exact hacc out hout
    | cons m ms ih =>
      intro acc hacc out hout
      simp only [List.foldl_cons] at hout
      apply ih _ _ out hout
      intro cur' hcur'
      cases acc with
      | none => simp at hcur'
      | some cur =>
        obtain ⟨hcur_bd, hcur_al⟩ := hacc cur rfl
        simp only [Option.bind_some] at hcur'
        split_ifs at hcur' with h1 h2 h3
        · injection hcur' with h; subst h; exact ⟨hcur_bd, hcur_al⟩
        · injection hcur' with h; subst h
          have hd1 : |(offs m - offs m0) / 2| ≤ (2 * N + 2 : ℕ) := by
            have := hoffs m; have := hoffs m0; rw [abs_le] at *; omega
          have hd2 : |-((offs m - offs m0) / 2)| ≤ (2 * N + 2 : ℕ) := by
            rw [abs_neg]; exact hd1
          refine ⟨(hcur_bd.addDiff _ _ _ hd1).addDiff _ _ _ hd2, ?_⟩
          have hal1 : (cur.addDiff (emb m) (emb m0) ((offs m - offs m0) / 2)).Aligned S :=
            (hcur_al.addDiff (emb m) (emb m0) ((offs m - offs m0) / 2)).monoLe
            ⟨fun _ => Finset.Subset.refl _, fun a b => by
              dsimp only; split_ifs with hab
              · rcases hab with ⟨rfl, rfl⟩
                exact Finset.insert_subset_iff.mpr ⟨(hS m m0).1, Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _⟩
          exact (hal1.addDiff (emb m0) (emb m) (-((offs m - offs m0) / 2))).monoLe
            ⟨fun _ => Finset.Subset.refl _, fun a b => by
              dsimp only; split_ifs with hab
              · rcases hab with ⟨rfl, rfl⟩
                exact Finset.insert_subset_iff.mpr ⟨(hS m m0).2.1, Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _⟩
        · injection hcur' with h; subst h
          have hd3 : |(offs m - offs m0 - 1) / 2| ≤ (2 * N + 2 : ℕ) := by
            have := hoffs m; have := hoffs m0; rw [abs_le] at *; omega
          refine ⟨hcur_bd.addDiff _ _ _ hd3, ?_⟩
          exact (hcur_al.addDiff (emb m) (emb m0) ((offs m - offs m0 - 1) / 2)).monoLe
            ⟨fun _ => Finset.Subset.refl _, fun a b => by
              dsimp only; split_ifs with hab
              · rcases hab with ⟨rfl, rfl⟩
                exact Finset.insert_subset_iff.mpr ⟨(hS m m0).2.2, Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _⟩
  exact hfold (List.finRange 4) (some M) (fun cur h => by injection h with h; subst h; exact ⟨hbd, hal⟩) M' hres

private lemma scalePayoffZ_range {w pay : ℤ} {W_max : ℕ}
    (hw0 : 0 ≤ w) (hwM : w ≤ (W_max : ℤ)) (hp0 : 0 ≤ pay) (hp17 : pay ≤ 17) :
    0 ≤ scalePayoffZ w pay ∧ scalePayoffZ w pay ≤ 2 * (W_max : ℤ) := by
  unfold scalePayoffZ
  constructor
  · exact Int.ediv_nonneg (mul_nonneg (mul_nonneg (by norm_num) hw0) hp0) (by norm_num)
  · have hmul : 16383 * w * pay ≤ 2 * (W_max : ℤ) * 262144 := by nlinarith
    have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 262144) hmul
    rwa [Int.mul_ediv_cancel _ (by decide : (262144 : ℤ) ≠ 0)] at this

/-- Cut-set family after `roundZUpdatePruned` starting from `S_ret` (which already dominates `S_cur`). -/
def cutsAfterRound {d D : ℕ} (N : ℕ) (x : Fin d → ℕ)
    (ancS : Fin D → SignedCoord d → ℤ) (S_ret : ZStateCuts d D) : ZStateCuts d D where
  defCuts := fun dirs => cutsAfterSplitDef dirs x (S_ret.defCuts dirs)
  dynCuts := fun dep dirs dir5 => cutsAfterSplitDyn N dirs x (ancS dep dir5) (S_ret.dynCuts dep dirs dir5)

theorem cutsAfterRound_le {d D : ℕ} (N : ℕ) (x : Fin d → ℕ)
    (ancS : Fin D → SignedCoord d → ℤ) (S_ret : ZStateCuts d D) :
    S_ret.Le (cutsAfterRound N x ancS S_ret) := by
  refine ⟨fun dirs => ⟨fun r => ?_, fun a b => ?_⟩, fun dep dirs dir5 => ⟨fun r => ?_, fun a b => ?_⟩⟩
  · unfold cutsAfterRound cutsAfterSplitDef; dsimp only
    exact Finset.Subset.trans (Finset.subset_insert _ _)
      (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
  · unfold cutsAfterRound cutsAfterSplitDef; dsimp only
    exact Finset.Subset.trans (Finset.subset_insert _ _)
      (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
  · unfold cutsAfterRound cutsAfterSplitDyn; dsimp only
    split_ifs
    · exact Finset.Subset.trans (Finset.subset_insert _ _)
        (Finset.Subset.trans (Finset.subset_insert _ _)
          (Finset.Subset.trans (Finset.subset_insert _ _)
            (Finset.Subset.trans (Finset.subset_insert _ _)
              (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))))
    · exact Finset.Subset.refl _
  · unfold cutsAfterRound cutsAfterSplitDyn; dsimp only
    split_ifs
    · exact Finset.Subset.trans (Finset.subset_insert _ _)
        (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _))
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    · exact Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)
    · exact Finset.Subset.refl _

theorem cutsAfterRound_cardLe {d D C : ℕ} (N : ℕ) (x : Fin d → ℕ)
    (ancS : Fin D → SignedCoord d → ℤ) {S_ret : ZStateCuts d D} (h : S_ret.CardLe C) :
    (cutsAfterRound N x ancS S_ret).CardLe (C + 6) := by
  have h3 : ∀ (a b c : ℤ) (s : Finset ℤ), s.card ≤ C → (insert a (insert b (insert c s))).card ≤ C + 6 := by
    intro a b c s hs
    have := Finset.card_insert_le a (insert b (insert c s))
    have := Finset.card_insert_le b (insert c s)
    have := Finset.card_insert_le c s
    omega
  have h2 : ∀ (a b : ℤ) (s : Finset ℤ), s.card ≤ C → (insert a (insert b s)).card ≤ C + 6 := by
    intro a b s hs
    have := Finset.card_insert_le a (insert b s)
    have := Finset.card_insert_le b s
    omega
  have h6 : ∀ (a b c e f g : ℤ) (s : Finset ℤ), s.card ≤ C →
      (insert a (insert b (insert c (insert e (insert f (insert g s)))))).card ≤ C + 6 := by
    intro a b c e f g s hs
    have := Finset.card_insert_le a (insert b (insert c (insert e (insert f (insert g s)))))
    have := Finset.card_insert_le b (insert c (insert e (insert f (insert g s))))
    have := Finset.card_insert_le c (insert e (insert f (insert g s)))
    have := Finset.card_insert_le e (insert f (insert g s))
    have := Finset.card_insert_le f (insert g s)
    have := Finset.card_insert_le g s
    omega
  refine ⟨fun dirs => ⟨fun r => h3 _ _ _ _ ((h.1 dirs).1 r), fun a b => h3 _ _ _ _ ((h.1 dirs).2 a b)⟩,
    fun dep dirs dir5 => ⟨fun r => ?_, fun a b => ?_⟩⟩
  · unfold cutsAfterRound cutsAfterSplitDyn; dsimp only
    split_ifs
    · exact h6 _ _ _ _ _ _ _ ((h.2 dep dirs dir5).1 r)
    · exact le_trans ((h.2 dep dirs dir5).1 r) (by omega)
  · unfold cutsAfterRound cutsAfterSplitDyn; dsimp only
    split_ifs
    · exact h3 _ _ _ _ ((h.2 dep dirs dir5).2 a b)
    · exact h2 _ _ _ ((h.2 dep dirs dir5).2 a b)
    · exact h2 _ _ _ ((h.2 dep dirs dir5).2 a b)
    · exact le_trans ((h.2 dep dirs dir5).2 a b) (by omega)

set_option maxHeartbeats 800000 in
theorem zStateBounded_roundZUpdatePruned {N d D C1 C2 W1 W2 : ℕ}
    (x : Fin d → ℕ) (hx : InGrid N d x) (v' : Fin d → Sign)
    {zst zstRet : ZCompressedState N d D}
    {ancS ancSRet : Fin D → SignedCoord d → ℤ}
    {S1 S2 : ZStateCuts d D}
    (h1 : ZStateBounded zst ancS S1 C1 W1)
    (h2 : ZStateBounded zstRet ancSRet S2 C2 W2)
    (hS : S1.Le S2) :
    ZStateBounded (roundZUpdatePruned x v' zst zstRet)
      ancS (cutsAfterRound N x ancS S2) (C2 + 6) (2 * W1 + W2) := by
  have hS_le : S2.Le (cutsAfterRound N x ancS S2) := cutsAfterRound_le N x ancS S2
  have hS1_le : S1.Le (cutsAfterRound N x ancS S2) := hS.trans hS_le
  have hoffs_bd : ∀ (dirs : Fin 4 → SignedCoord d) (m : Fin 4),
      |signValZ (dirs m).2 * (x (dirs m).1 : ℤ)| ≤ (N : ℤ) := by
    intro dirs m; have := hx (dirs m).1
    unfold signValZ; cases (dirs m).2 <;> simp [abs_le] <;> omega
  refine ⟨h1.anc_bd, cutsAfterRound_cardLe N x ancS h2.cuts_card, fun dirs c hc => ?_,
    fun dep dirs dir5 c hc => ?_⟩
  · simp only [roundZUpdatePruned, addZDefaultCellLists, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨c1, ⟨c0, hc0, hc1⟩, c2, hc2, rfl⟩, hne⟩ := hc
    obtain ⟨_, hw0, hwM, hτ0, hdbm0, hal0⟩ := h1.def_inv dirs c0 hc0
    obtain ⟨_, hw20, hw2M, _, hdbm2, hal2⟩ := h2.def_inv dirs c2 hc2
    set S_out := (cutsAfterRound N x ancS S2).defCuts dirs
    have hsplit : 0 ≤ c1.wInt ∧ c1.wInt ≤ 2 * (W1 : ℤ) ∧ c1.τ0 = 1 ∧
        c1.dbm.EntriesBounded (2 * N + 2) ∧ c1.dbm.Aligned S_out := by
      unfold splitZDefaultByPayoff at hc1
      simp only [List.mem_flatMap] at hc1
      obtain ⟨mask, _, hmem⟩ := hc1
      set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
      cases hres : restrictArgmaxMaskZ id offs c0.dbm mask with
      | none => rw [hres] at hmem; simp at hmem
      | some M =>
        rw [hres] at hmem; dsimp only at hmem
        have hM := restrictArgmaxMaskZ_aligned_and_bd id Function.injective_id offs N (hoffs_bd dirs) S_out
          (fun m m0 => ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs],
            by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs],
            by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs]⟩)
          c0.dbm hdbm0 (hal0.monoLe (hS1_le.1 dirs)) mask M hres
        set m0 := minMask4Z mask
        have hm0_bd : |offs m0| ≤ (N : ℤ) := hoffs_bd dirs m0
        rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl
        · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ∧
              (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
          obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
          have hc_bd : |(offs m0 + c0.τ0) / 2 + 1| ≤ (2 * N + 2 : ℕ) := by
            rw [hτ0]; rw [abs_le] at hm0_bd ⊢; push_cast; omega
          refine ⟨hp1, hp2, hτ0, hM.1.addLo m0 _ hc_bd, ?_⟩
          refine (hM.2.addLo m0 ((offs m0 + c0.τ0) / 2 + 1)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
          dsimp only; split_ifs with hrm
          · subst hrm; rw [hτ0, show (offs m0 + 1) / 2 + 1 - 1 = (offs m0 + 1) / 2 by omega]
            exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs], Finset.Subset.refl _⟩
          · exact Finset.Subset.refl _
        · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ∧
              (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
          obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
          have hc_bd : |(offs m0 + c0.τ0) / 2| ≤ (2 * N + 2 : ℕ) := by
            rw [hτ0]; rw [abs_le] at hm0_bd ⊢; push_cast; omega
          refine ⟨hp1, hp2, hτ0, (hM.1.addLo m0 _ hc_bd).addHi m0 _ hc_bd, ?_⟩
          have hal1 : (M.addLo m0 ((offs m0 + c0.τ0) / 2)).Aligned S_out := (hM.2.addLo m0 ((offs m0 + c0.τ0) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
          · exact (hal1.addHi m0 ((offs m0 + c0.τ0) / 2)).monoLe ⟨fun r => by
              dsimp only; split_ifs with hrm
              · subst hrm; rw [hτ0]
                exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs], Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _, fun _ _ => Finset.Subset.refl _⟩
          · dsimp only; split_ifs with hrm
            · subst hrm; rw [hτ0]
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
        · obtain ⟨hp1, hp2⟩ := scalePayoffZ_range (pay := 16) hw0 hwM (by norm_num) (by norm_num)
          have hc_bd : |(offs m0 + c0.τ0 - 1) / 2| ≤ (2 * N + 2 : ℕ) := by
            rw [hτ0]; rw [abs_le] at hm0_bd ⊢; push_cast; omega
          refine ⟨hp1, hp2, hτ0, hM.1.addHi m0 _ hc_bd, ?_⟩
          refine (hM.2.addHi m0 ((offs m0 + c0.τ0 - 1) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
          dsimp only; split_ifs with hrm
          · subst hrm; rw [hτ0]
            exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDef, offs], Finset.Subset.refl _⟩
          · exact Finset.Subset.refl _
    obtain ⟨hw10, hw1M, hτ1, hdbm1, hal1⟩ := hsplit
    refine ⟨hne, add_nonneg hw10 hw20, by push_cast; linarith, hτ1, hdbm1.inter hdbm2, ?_⟩
    have hal2' : c2.dbm.Aligned S_out := hal2.monoLe (hS_le.1 dirs)
    have hinter := hal1.inter hal2'
    exact hinter.monoLe ⟨fun r => by simp [DBMCuts.union], fun a b => by simp [DBMCuts.union]⟩
  · simp only [roundZUpdatePruned, addZDynamicCellLists, List.mem_filter, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨⟨c1, ⟨c0, hc0, hc1⟩, c2, hc2, rfl⟩, hne⟩ := hc
    obtain ⟨_, hw0, hwM, hreg0, hdbm0, hal0⟩ := h1.dyn_inv dep dirs dir5 c0 hc0
    obtain ⟨_, hw20, hw2M, _, hdbm2, hal2⟩ := h2.dyn_inv dep dirs dir5 c2 hc2
    set S_out := (cutsAfterRound N x ancS S2).dynCuts dep dirs dir5
    have hsplit : 0 ≤ c1.wInt ∧ c1.wInt ≤ 2 * (W1 : ℤ) ∧
        (c1.regime = .constTau N ∨ c1.regime = .constTau 1 ∨ c1.regime = .dynTau (ancS dep dir5)) ∧
        c1.dbm.EntriesBounded (2 * N + 2) ∧ c1.dbm.Aligned S_out := by
      unfold splitZDynamicByPayoff at hc1
      simp only [List.mem_flatMap] at hc1
      obtain ⟨mask, _, hmem⟩ := hc1
      set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
      cases hres : restrictArgmaxMaskZ Fin.castSucc offs c0.dbm mask with
      | none => rw [hres] at hmem; simp at hmem
      | some M =>
        rw [hres] at hmem; dsimp only at hmem
        have hM := restrictArgmaxMaskZ_aligned_and_bd Fin.castSucc (Fin.castSucc_injective 4) offs N (hoffs_bd dirs) S_out
          (fun m m0 => ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m.isLt, m0.isLt],
            by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m.isLt, m0.isLt],
            by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m.isLt, m0.isLt]⟩)
          c0.dbm hdbm0 (hal0.monoLe (hS1_le.2 dep dirs dir5)) mask M hres
        set m0 := minMask4Z mask
        have hm0_bd : |offs m0| ≤ (N : ℤ) := hoffs_bd dirs m0
        rcases hreg0 with hreg | hreg | hreg
        · -- regime = .constTau N
          rw [hreg] at hmem; dsimp only at hmem
          rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(offs m0 + (N : ℤ)) / 2 + 1| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inl rfl, hM.1.addLo _ _ hc_bd, ?_⟩
            refine (hM.2.addLo m0.castSucc ((offs m0 + (N : ℤ)) / 2 + 1)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            dsimp only; split_ifs with hrm
            · subst hrm; rw [show (offs m0 + (N : ℤ)) / 2 + 1 - 1 = (offs m0 + (N : ℤ)) / 2 by omega]
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(offs m0 + (N : ℤ)) / 2| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inl rfl, (hM.1.addLo _ _ hc_bd).addHi _ _ hc_bd, ?_⟩
            have hal1 : (M.addLo m0.castSucc ((offs m0 + (N : ℤ)) / 2)).Aligned S_out := (hM.2.addLo m0.castSucc ((offs m0 + (N : ℤ)) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            · exact (hal1.addHi m0.castSucc ((offs m0 + (N : ℤ)) / 2)).monoLe ⟨fun r => by
                dsimp only; split_ifs with hrm
                · subst hrm
                  exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
                · exact Finset.Subset.refl _, fun _ _ => Finset.Subset.refl _⟩
            · dsimp only; split_ifs with hrm
              · subst hrm
                exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _
          · obtain ⟨hp1, hp2⟩ := scalePayoffZ_range (pay := 16) hw0 hwM (by norm_num) (by norm_num)
            have hc_bd : |(offs m0 + (N : ℤ) - 1) / 2| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inl rfl, hM.1.addHi _ _ hc_bd, ?_⟩
            refine (hM.2.addHi m0.castSucc ((offs m0 + (N : ℤ) - 1) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            dsimp only; split_ifs with hrm
            · subst hrm
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
        · -- regime = .constTau 1
          rw [hreg] at hmem; dsimp only at hmem
          rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(offs m0 + 1) / 2 + 1| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inr (Or.inl rfl), hM.1.addLo _ _ hc_bd, ?_⟩
            refine (hM.2.addLo m0.castSucc ((offs m0 + 1) / 2 + 1)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            dsimp only; split_ifs with hrm
            · subst hrm; rw [show (offs m0 + 1) / 2 + 1 - 1 = (offs m0 + 1) / 2 by omega]
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(offs m0 + 1) / 2| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inr (Or.inl rfl), (hM.1.addLo _ _ hc_bd).addHi _ _ hc_bd, ?_⟩
            have hal1 : (M.addLo m0.castSucc ((offs m0 + 1) / 2)).Aligned S_out := (hM.2.addLo m0.castSucc ((offs m0 + 1) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            · exact (hal1.addHi m0.castSucc ((offs m0 + 1) / 2)).monoLe ⟨fun r => by
                dsimp only; split_ifs with hrm
                · subst hrm
                  exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
                · exact Finset.Subset.refl _, fun _ _ => Finset.Subset.refl _⟩
            · dsimp only; split_ifs with hrm
              · subst hrm
                exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
              · exact Finset.Subset.refl _
          · obtain ⟨hp1, hp2⟩ := scalePayoffZ_range (pay := 16) hw0 hwM (by norm_num) (by norm_num)
            have hc_bd : |(offs m0 + 1 - 1) / 2| ≤ (2 * N + 2 : ℕ) := by rw [abs_le] at hm0_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inr (Or.inl rfl), hM.1.addHi _ _ hc_bd, ?_⟩
            refine (hM.2.addHi m0.castSucc ((offs m0 + 1 - 1) / 2)).monoLe ⟨fun r => ?_, fun _ _ => Finset.Subset.refl _⟩
            dsimp only; split_ifs with hrm
            · subst hrm
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
        · -- regime = .dynTau (ancS dep dir5)
          rw [hreg] at hmem; dsimp only at hmem
          have hanc_bd := h1.anc_bd dep dir5
          rcases mem_split_triple hmem with rfl | ⟨_, rfl⟩ | rfl
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (17 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(ancS dep dir5 - offs m0 - 1) / 2| ≤ (2 * N + 2 : ℕ) := by
              rw [abs_le] at hm0_bd hanc_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inr (Or.inr rfl), hM.1.addDiff _ _ _ hc_bd, ?_⟩
            refine (hM.2.addDiff (Fin.last 4) m0.castSucc _).monoLe ⟨fun _ => Finset.Subset.refl _, fun a b => ?_⟩
            dsimp only; split_ifs with hab
            · rcases hab with ⟨rfl, rfl⟩
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
          · have hpay : 0 ≤ (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ∧
                (if maskAllAgreeZ dirs v' mask then (16 : ℤ) else 15) ≤ 17 := by split_ifs <;> omega
            obtain ⟨hp1, hp2⟩ := scalePayoffZ_range hw0 hwM hpay.1 hpay.2
            have hc_bd : |(offs m0 - ancS dep dir5) / 2| ≤ (2 * N + 2 : ℕ) := by
              rw [abs_le] at hm0_bd hanc_bd ⊢; push_cast; omega
            have hc_bd2 : |-((offs m0 - ancS dep dir5) / 2)| ≤ (2 * N + 2 : ℕ) := by
              rw [abs_neg]; exact hc_bd
            refine ⟨hp1, hp2, Or.inr (Or.inr rfl), (hM.1.addDiff _ _ _ hc_bd).addDiff _ _ _ hc_bd2, ?_⟩
            have hal1 : (M.addDiff m0.castSucc (Fin.last 4) ((offs m0 - ancS dep dir5) / 2)).Aligned S_out := (hM.2.addDiff m0.castSucc (Fin.last 4) ((offs m0 - ancS dep dir5) / 2)).monoLe
              ⟨fun _ => Finset.Subset.refl _, fun a b => by
                dsimp only; split_ifs with hab
                · rcases hab with ⟨rfl, rfl⟩
                  exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
                · exact Finset.Subset.refl _⟩
            exact (hal1.addDiff (Fin.last 4) m0.castSucc (-((offs m0 - ancS dep dir5) / 2))).monoLe
              ⟨fun _ => Finset.Subset.refl _, fun a b => by
                dsimp only; split_ifs with hab
                · rcases hab with ⟨rfl, rfl⟩
                  exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
                · exact Finset.Subset.refl _⟩
          · obtain ⟨hp1, hp2⟩ := scalePayoffZ_range (pay := 16) hw0 hwM (by norm_num) (by norm_num)
            have hc_bd : |(offs m0 - ancS dep dir5 - 1) / 2| ≤ (2 * N + 2 : ℕ) := by
              rw [abs_le] at hm0_bd hanc_bd ⊢; push_cast; omega
            refine ⟨hp1, hp2, Or.inr (Or.inr rfl), hM.1.addDiff _ _ _ hc_bd, ?_⟩
            refine (hM.2.addDiff m0.castSucc (Fin.last 4) _).monoLe ⟨fun _ => Finset.Subset.refl _, fun a b => ?_⟩
            dsimp only; split_ifs with hab
            · rcases hab with ⟨rfl, rfl⟩
              exact Finset.insert_subset_iff.mpr ⟨by simp [S_out, cutsAfterRound, cutsAfterSplitDyn, offs, m0.isLt], Finset.Subset.refl _⟩
            · exact Finset.Subset.refl _
    obtain ⟨hw10, hw1M, hreg1, hdbm1, hal1⟩ := hsplit
    refine ⟨hne, add_nonneg hw10 hw20, by push_cast; linarith, hreg1, hdbm1.inter hdbm2, ?_⟩
    have hal2' : c2.dbm.Aligned S_out := hal2.monoLe (hS_le.2 dep dirs dir5)
    have hinter := hal1.inter hal2'
    exact hinter.monoLe ⟨fun r => by simp [DBMCuts.union], fun a b => by simp [DBMCuts.union]⟩

/-! ## 3. Explicit Bit-Length Bound on `encodeZState` -/

private lemma natToBin_length_le_of_lt {n b : ℕ} (hn : n < 2 ^ b) :
    (natToBin n).length ≤ b := by
  by_cases h0 : n = 0
  · subst h0; simp [natToBin]
  · have hlen := BitPolyArith.natToBin_length_le n
    have hlog : Nat.log 2 n < b := (Nat.log_lt_iff_lt_pow (by norm_num) h0).mpr hn
    omega

private lemma encZ_length_le_of_abs_le {z : ℤ} {b : ℕ} (hz : |z| < (2 ^ b : ℕ)) :
    (encZ z).length ≤ b + 2 := by
  unfold encZ BitPolyFearnleyPrim.encodeInt
  have hnat : z.natAbs < 2 ^ b := by
    have : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
    omega
  have hlen := natToBin_length_le_of_lt hnat
  simp only [List.length_cons]
  omega

private lemma encodeFramedList_length_le {L : List (List Bool)} {B : ℕ}
    (hB : ∀ x ∈ L, x.length ≤ B) :
    (encodeFramedList L).length ≤ L.length * (3 * B + 4) := by
  induction L with
  | nil => simp [encodeFramedList]
  | cons x xs ih =>
    simp only [encodeFramedList_cons, List.length_append, List.length_cons]
    have hx := hB x (List.mem_cons_self)
    have hfr := frame_length_le x
    have hxs := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
    nlinarith

private lemma encodeDBM_length_le {k : ℕ} {M : DBM k} {B b : ℕ}
    (hbd : M.EntriesBounded B) (hB : B < 2 ^ b) :
    (encodeDBM M).length ≤ 200 * (k + 1) ^ 2 * (b + 10) := by
  have h1 : ∀ z : ℤ, |z| ≤ (B : ℤ) → (encZ z).length ≤ b + 2 := fun z hz =>
    encZ_length_le_of_abs_le (lt_of_le_of_lt hz (by exact_mod_cast hB))
  unfold encodeDBM
  have hlo : (encodeFramedList ((List.finRange k).map fun i => encZ (M.lo i))).length ≤ k * (3 * (b + 2) + 4) := by
    have := encodeFramedList_length_le (L := (List.finRange k).map fun i => encZ (M.lo i)) (B := b + 2)
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact h1 _ (hbd.1 i).1)
    simpa using this
  have hhi : (encodeFramedList ((List.finRange k).map fun i => encZ (M.hi i))).length ≤ k * (3 * (b + 2) + 4) := by
    have := encodeFramedList_length_le (L := (List.finRange k).map fun i => encZ (M.hi i)) (B := b + 2)
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact h1 _ (hbd.1 i).2)
    simpa using this
  have hrow : ∀ i : Fin k,
      (encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j))).length ≤ k * (3 * (b + 2) + 4) := by
    intro i
    have := encodeFramedList_length_le (L := (List.finRange k).map fun j => encZ (M.diffHi i j)) (B := b + 2)
      (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact h1 _ (hbd.2 i j))
    simpa using this
  have hdiff : (encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j)))).length ≤
      k * (3 * (k * (3 * (b + 2) + 4)) + 4) := by
    have := encodeFramedList_length_le
      (L := (List.finRange k).map fun i => encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j)))
      (B := k * (3 * (b + 2) + 4))
      (fun x hx => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact hrow i)
    simpa using this
  have hp3 := pack3_length_le
    (encodeFramedList ((List.finRange k).map fun i => encZ (M.lo i)))
    (encodeFramedList ((List.finRange k).map fun i => encZ (M.hi i)))
    (encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j))))
  nlinarith

private lemma allSignedCoords_length (d : ℕ) : (allSignedCoords d).length = 2 * d := by
  unfold allSignedCoords
  rw [List.length_flatMap]
  have : ∀ (L : List (Fin d)), (L.map fun i => ([(i, false), (i, true)] : List (SignedCoord d)).length).sum = 2 * L.length := by
    intro L; induction L with
    | nil => simp
    | cons _ xs ih => simp [ih]; omega
  rw [this, List.length_finRange]

private lemma allDirs4_length (d : ℕ) : (allDirs4 d).length = (2 * d) ^ 4 := by
  unfold allDirs4
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (k : ℕ),
      (∀ x ∈ L, (f x).length = k) → (L.flatMap f).length = L.length * k := by
    intro α β L f k hf
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
      ring
  rw [hflat _ _ ((2 * d) ^ 3) (fun _ _ => by
    rw [hflat _ _ ((2 * d) ^ 2) (fun _ _ => by
      rw [hflat _ _ (2 * d) (fun _ _ => by rw [List.length_map, allSignedCoords_length]),
        allSignedCoords_length]; ring),
      allSignedCoords_length]; ring),
    allSignedCoords_length]
  ring

private lemma allDynKeys_length (d D : ℕ) : (allDynKeys d D).length = D * (2 * d) ^ 5 := by
  unfold allDynKeys
  have hflat : ∀ {α β : Type} (L : List α) (f : α → List β) (k : ℕ),
      (∀ x ∈ L, (f x).length = k) → (L.flatMap f).length = L.length * k := by
    intro α β L f k hf
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem x hy))]
      ring
  rw [hflat _ _ ((2 * d) ^ 5) (fun _ _ => by
    rw [hflat _ _ (2 * d) (fun _ _ => by rw [List.length_map, allSignedCoords_length]),
      allDirs4_length]; ring),
    List.length_finRange]

private lemma encodeSignedCoord_length_le {d : ℕ} (sc : SignedCoord d) :
    (encodeSignedCoord sc).length ≤ 3 * d + 10 := by
  unfold encodeSignedCoord
  have hp := pack2_length_le (unaryConst sc.1.val) (if sc.2 then [true] else [])
  have h1 : (unaryConst sc.1.val).length = sc.1.val := unaryConst_length _
  have h2 : (if sc.2 then ([true] : List Bool) else []).length ≤ 1 := by split_ifs <;> simp
  have h3 := sc.1.isLt
  omega

private lemma encodeDirs4_length_le {d : ℕ} (dirs : Fin 4 → SignedCoord d) :
    (encodeDirs4 dirs).length ≤ 40 * d + 200 := by
  unfold encodeDirs4
  have hp := encodeFramedList_length_le (L := (List.finRange 4).map fun m => encodeSignedCoord (dirs m))
    (B := 3 * d + 10) (fun x hx => by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact encodeSignedCoord_length_le _)
  simp only [List.length_map, List.length_finRange] at hp
  omega

private lemma encodeDirs5_length_le {d : ℕ} (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) :
    (encodeDirs5 dirs dir5).length ≤ 150 * d + 700 := by
  unfold encodeDirs5
  have hp := pack2_length_le (encodeDirs4 dirs) (encodeSignedCoord dir5)
  have h1 := encodeDirs4_length_le dirs
  have h2 := encodeSignedCoord_length_le dir5
  omega

set_option maxHeartbeats 400000 in
/-- Explicit polynomial upper bound on `(encodeZState zst).length` in terms of
`d, D, C, bN, bW` where `2 * N + 2 < 2 ^ bN` and `W_max < 2 ^ bW`. -/
theorem encodeZState_length_le {N d D Q_denom C W_max bN bW : ℕ}
    {zst : ZCompressedState N d D} {w : Bettor N d D → ℚ} {τ : Bettor N d D → ℤ}
    {ancS : Fin D → SignedCoord d → ℤ} {S : ZStateCuts d D}
    (hrep : (zst.toCompressedState Q_denom).Represents w τ)
    (hbd : ZStateBounded zst ancS S C W_max)
    (hbN : 2 * N + 2 < 2 ^ bN) (hbW : W_max < 2 ^ bW) :
    (encodeZState zst).length ≤
      4000000 * (D + 1) * (2 * d + 1) ^ 5 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by
  have hcell_def : ∀ dirs, ∀ c ∈ zst.defaultCells dirs,
      (encodeZDefaultCell c).length ≤ 30000 * (bN + bW + 20) := by
    intro dirs c hc
    obtain ⟨_, hw0, hwM, hτ, hdbm, _⟩ := hbd.def_inv dirs c hc
    unfold encodeZDefaultCell
    have hp := pack3_length_le (encodeDBM c.dbm) (encZ c.wInt) (encZ c.τ0)
    have h1 := encodeDBM_length_le hdbm hbN
    have h2 : (encZ c.wInt).length ≤ bW + 2 :=
      encZ_length_le_of_abs_le (by rw [abs_of_nonneg hw0]; exact lt_of_le_of_lt hwM (by exact_mod_cast hbW))
    have h3 : (encZ c.τ0).length ≤ 4 := by rw [hτ]; exact le_trans (encZ_length_le_of_abs_le (z := 1) (b := 1) (by norm_num)) (by omega)
    nlinarith
  have hcell_dyn : ∀ dep dirs dir5, ∀ c ∈ zst.dynamicCells dep dirs dir5,
      (encodeZDynamicCell c).length ≤ 30000 * (bN + bW + 20) := by
    intro dep dirs dir5 c hc
    obtain ⟨_, hw0, hwM, hreg, hdbm, _⟩ := hbd.dyn_inv dep dirs dir5 c hc
    unfold encodeZDynamicCell
    have hp := pack3_length_le (encodeDBM c.dbm) (encZ c.wInt) (encodeRegime c.regime)
    have h1 := encodeDBM_length_le hdbm hbN
    have h2 : (encZ c.wInt).length ≤ bW + 2 :=
      encZ_length_le_of_abs_le (by rw [abs_of_nonneg hw0]; exact lt_of_le_of_lt hwM (by exact_mod_cast hbW))
    have h3 : (encodeRegime c.regime).length ≤ bN + 4 := by
      rcases hreg with hreg | hreg | hreg
      · rw [hreg]; unfold encodeRegime; simp only [List.length_cons]
        have := encZ_length_le_of_abs_le (z := (N : ℤ)) (b := bN) (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; omega)
        omega
      · rw [hreg]; unfold encodeRegime; simp only [List.length_cons]
        have hbN1 : 1 ≤ bN := by
          by_contra h0; push_neg at h0
          have : bN = 0 := by omega
          subst this; simp at hbN
        have : (encZ 1).length ≤ 3 := encZ_length_le_of_abs_le (z := 1) (b := 1) (by norm_num)
        omega
      · rw [hreg]; unfold encodeRegime; simp only [List.length_cons]
        have ha := hbd.anc_bd dep dir5
        have := encZ_length_le_of_abs_le (z := ancS dep dir5) (b := bN) (lt_of_le_of_lt ha (by omega))
        omega
    nlinarith
  have hdef_bkt : ∀ dirs : Fin 4 → SignedCoord d,
      (pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))).length ≤
        200000 * (C + 1) ^ 30 * (d + bN + bW + 20) := by
    intro dirs
    have hlen_c : (zst.defaultCells dirs).length ≤ (C + 1) ^ 30 :=
      le_trans (zdefaultCells_length_le hrep hbd dirs) (Nat.pow_le_pow_right (by omega) (by omega))
    have hfr := encodeFramedList_length_le (L := (zst.defaultCells dirs).map encodeZDefaultCell)
      (B := 30000 * (bN + bW + 20)) (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hcell_def dirs c hc)
    simp only [List.length_map] at hfr
    have hfr' : (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)).length ≤
        (C + 1) ^ 30 * (3 * (30000 * (bN + bW + 20)) + 4) :=
      le_trans hfr (Nat.mul_le_mul_right _ hlen_c)
    have hp := pack2_length_le (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))
    have hd4 := encodeDirs4_length_le dirs
    have hC1 : 1 ≤ (C + 1) ^ 30 := Nat.one_le_pow 30 _ (by omega)
    nlinarith
  have hdyn_bkt : ∀ k : Fin D × (Fin 4 → SignedCoord d) × SignedCoord d,
      (pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
        (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))).length ≤
        200000 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by
    intro k
    have hlen_c := zdynamicCells_length_le hrep hbd k.1 k.2.1 k.2.2
    have hfr := encodeFramedList_length_le (L := (zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)
      (B := 30000 * (bN + bW + 20)) (fun x hx => by obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact hcell_dyn k.1 k.2.1 k.2.2 c hc)
    simp only [List.length_map] at hfr
    have hfr' : (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)).length ≤
        (C + 1) ^ 30 * (3 * (30000 * (bN + bW + 20)) + 4) :=
      le_trans hfr (Nat.mul_le_mul_right _ hlen_c)
    have hp := pack3_length_le (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
      (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))
    have hu : (unaryConst k.1.val).length ≤ D := by rw [unaryConst_length]; exact le_of_lt k.1.isLt
    have hd5 := encodeDirs5_length_le k.2.1 k.2.2
    have hC1 : 1 ≤ (C + 1) ^ 30 := Nat.one_le_pow 30 _ (by omega)
    nlinarith
  unfold encodeZState
  set B_def := 200000 * (C + 1) ^ 30 * (d + bN + bW + 20)
  set B_dyn := 200000 * (C + 1) ^ 30 * (d + D + bN + bW + 20)
  have hLdef := encodeFramedList_length_le
    (L := (allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell)))
    (B := B_def) (fun x hx => by obtain ⟨dirs, _, rfl⟩ := List.mem_map.mp hx; exact hdef_bkt dirs)
  simp only [List.length_map, allDirs4_length] at hLdef
  have hLdyn := encodeFramedList_length_le
    (L := (allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
      (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell)))
    (B := B_dyn) (fun x hx => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hdyn_bkt k)
  simp only [List.length_map, allDynKeys_length] at hLdyn
  have hp2 := pack2_length_le
    (encodeFramedList ((allDirs4 d).map fun dirs => pack2 (encodeDirs4 dirs) (encodeFramedList ((zst.defaultCells dirs).map encodeZDefaultCell))))
    (encodeFramedList ((allDynKeys d D).map fun k => pack3 (unaryConst k.1.val) (encodeDirs5 k.2.1 k.2.2)
      (encodeFramedList ((zst.dynamicCells k.1 k.2.1 k.2.2).map encodeZDynamicCell))))
  have hd4_le : (2 * d) ^ 4 ≤ (2 * d + 1) ^ 5 := by
    calc (2 * d) ^ 4 ≤ (2 * d + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (2 * d + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hd5_le : (2 * d) ^ 5 ≤ (2 * d + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hD_le : D ≤ D + 1 := Nat.le_succ D
  have h1_le_D : 1 ≤ D + 1 := Nat.succ_pos D
  have h1_le_d5 : 1 ≤ (2 * d + 1) ^ 5 := Nat.one_le_pow 5 _ (by omega)
  have h1_le_C : 1 ≤ (C + 1) ^ 30 := Nat.one_le_pow 30 _ (by omega)
  have hB_le : B_def ≤ B_dyn := Nat.mul_le_mul_left _ (by omega)
  have hterm1 : (2 * d) ^ 4 * (3 * B_def + 4) ≤ (D + 1) * (2 * d + 1) ^ 5 * (3 * B_dyn + 4) := by
    calc (2 * d) ^ 4 * (3 * B_def + 4)
        ≤ (2 * d + 1) ^ 5 * (3 * B_dyn + 4) := Nat.mul_le_mul hd4_le (by omega)
      _ ≤ (D + 1) * (2 * d + 1) ^ 5 * (3 * B_dyn + 4) := by
        rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hterm2 : D * (2 * d) ^ 5 * (3 * B_dyn + 4) ≤ (D + 1) * (2 * d + 1) ^ 5 * (3 * B_dyn + 4) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hD_le hd5_le)
  have h2B4 : 3 * B_dyn + 4 ≤ 600004 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by
    dsimp only [B_dyn]; nlinarith
  have hprod : (D + 1) * (2 * d + 1) ^ 5 * (3 * B_dyn + 4) ≤
      600004 * (D + 1) * (2 * d + 1) ^ 5 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by
    calc (D + 1) * (2 * d + 1) ^ 5 * (3 * B_dyn + 4)
        ≤ (D + 1) * (2 * d + 1) ^ 5 * (600004 * (C + 1) ^ 30 * (d + D + bN + bW + 20)) :=
          Nat.mul_le_mul_left _ h2B4
      _ = 600004 * (D + 1) * (2 * d + 1) ^ 5 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by ring
  have hprod_ge : 1 ≤ (D + 1) * (2 * d + 1) ^ 5 * (C + 1) ^ 30 * (d + D + bN + bW + 20) := by
    have : 1 ≤ (D + 1) * (2 * d + 1) ^ 5 := Nat.mul_pos h1_le_D h1_le_d5
    have : 1 ≤ (D + 1) * (2 * d + 1) ^ 5 * (C + 1) ^ 30 := Nat.mul_pos this h1_le_C
    exact Nat.mul_pos this (by omega)
  linarith

/-! ## 4. Explicit-Call-Stack Iterative Machine (`SolverState`, `solverStep`) -/

/-- One saved call frame on the explicit recursion stack. -/
structure SolverFrame (N d D : ℕ) where
  rem : ℕ
  j : ℕ
  k : ℕ
  anc : List (Fin d → ℕ)
  x : Fin d → ℕ
  zstCur : ZCompressedState N d D
  ysRev : List (Fin d → ℕ)
  found : Option (Fin d → ℕ)

/-- Explicit-stack machine state for `recSolveCompressedPolyZ`. -/
inductive SolverState (N d D : ℕ) where
  | call (rem : ℕ) (anc : List (Fin d → ℕ)) (zst : ZCompressedState N d D)
      (stack : List (SolverFrame N d D))
  | loop (rem j k : ℕ) (anc : List (Fin d → ℕ)) (zstCur : ZCompressedState N d D)
      (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ))
      (stack : List (SolverFrame N d D))
  | ret (y : Fin d → ℕ) (zstRet : ZCompressedState N d D) (found : Option (Fin d → ℕ))
      (stack : List (SolverFrame N d D))
  | done (y : Fin d → ℕ) (zstOut : ZCompressedState N d D) (found : Option (Fin d → ℕ))

/-- Single deterministic transition step of the explicit-call-stack machine. -/
def solverStep {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) :
    SolverState N d (recDepth d) → SolverState N d (recDepth d)
  | .call 0 anc zst stack =>
      .ret (coordMedian anc) zst none stack
  | .call (rem + 1) anc zst stack =>
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      .loop rem j K anc zst [] none stack
  | .loop _ _ 0 _ zstCur ysRev found stack =>
      .ret (coordMedian ysRev.reverse) zstCur found stack
  | .loop rem j (k + 1) anc zstCur ysRev found stack =>
      let x : Fin d → ℕ := fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat
      let zstChild := updateZThresholdsPruned j x (scaleZState14 zstCur)
      let frame : SolverFrame N d (recDepth d) :=
        { rem := rem, j := j, k := k, anc := anc, x := x,
          zstCur := zstCur, ysRev := ysRev, found := found }
      .call rem (anc ++ [x]) zstChild (frame :: stack)
  | .ret y zstRet found [] =>
      .done y zstRet found
  | .ret y zstRet found (fr :: stack) =>
      let found1 := fr.found.or (found.or (if V y then some y else none))
      let v' := modFeedback fr.x y (f y)
      let zstNext := roundZUpdatePruned fr.x v' fr.zstCur zstRet
      .loop fr.rem fr.j fr.k fr.anc zstNext (y :: fr.ysRev) found1 stack
  | .done y zstOut found =>
      .done y zstOut found

/-- Exact number of `solverStep` transitions for a recursive call at depth `rem`. -/
def stackSteps (N d D : ℕ) : ℕ → ℕ
  | 0 => 1
  | rem + 1 =>
      let j := D - (rem + 1)
      let K := if j = 0 then outerRounds N d D else innerRounds
      2 + K * (2 + stackSteps N d D rem)

theorem stackSteps_le_totalRecSteps (N d D rem : ℕ) :
    stackSteps N d D rem ≤ 10 * totalRecSteps N d D rem + 1 := by
  induction rem with
  | zero => simp [stackSteps, totalRecSteps]
  | succ rem ih =>
    simp only [stackSteps, totalRecSteps]
    set j := D - (rem + 1)
    set K := if j = 0 then outerRounds N d D else innerRounds
    have hK : 1 ≤ K := by
      dsimp only [K]; split_ifs
      · unfold outerRounds innerRounds; omega
      · unfold innerRounds; omega
    nlinarith

private lemma iterate_add_apply {α : Type} (g : α → α) (m n : ℕ) (x : α) :
    g^[m + n] x = g^[n] (g^[m] x) := by
  rw [add_comm, Function.iterate_add_apply]

theorem solverStep_done_fixed {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) (y : Fin d → ℕ) (zstOut : ZCompressedState N d (recDepth d))
    (found : Option (Fin d → ℕ)) (t : ℕ) :
    (solverStep f V W_nat Q_denom)^[t] (.done y zstOut found) = .done y zstOut found := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Exact step-count simulation of `recSolveCompressedPolyZ` by `solverStep`. -/
theorem solverStep_simulates {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) :
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (zst : ZCompressedState N d (recDepth d))
      (stack : List (SolverFrame N d (recDepth d))),
      let r := recSolveCompressedPolyZ f V W_nat Q_denom rem anc zst
      (solverStep f V W_nat Q_denom)^[stackSteps N d (recDepth d) rem]
        (.call rem anc zst stack) = .ret r.1 r.2.1 r.2.2 stack := by
  intro rem
  induction rem with
  | zero =>
    intro anc zst stack
    simp [stackSteps, solverStep, recSolveCompressedPolyZ]
  | succ rem ih =>
    intro anc zst stack
    set j := recDepth d - (rem + 1)
    set K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
    have hloop : ∀ (k : ℕ) (zstCur : ZCompressedState N d (recDepth d))
        (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
        let r := recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j k zstCur ysRev found
        (solverStep f V W_nat Q_denom)^[k * (2 + stackSteps N d (recDepth d) rem) + 1]
          (.loop rem j k anc zstCur ysRev found stack) = .ret r.1 r.2.1 r.2.2 stack := by
      intro k
      induction k with
      | zero =>
        intro zstCur ysRev found
        simp [solverStep, recSolveCompressedPolyZ.loop]
      | succ k' ihk =>
        intro zstCur ysRev found
        set x : Fin d → ℕ := fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat
        set zstChild := updateZThresholdsPruned j x (scaleZState14 zstCur)
        set fr : SolverFrame N d (recDepth d) :=
          { rem := rem, j := j, k := k', anc := anc, x := x,
            zstCur := zstCur, ysRev := ysRev, found := found }
        have hdecomp : (k' + 1) * (2 + stackSteps N d (recDepth d) rem) + 1 =
            1 + (stackSteps N d (recDepth d) rem + (1 + (k' * (2 + stackSteps N d (recDepth d) rem) + 1))) := by ring
        rw [hdecomp, iterate_add_apply, iterate_add_apply, iterate_add_apply]
        have h1 : (solverStep f V W_nat Q_denom)^[1] (.loop rem j (k' + 1) anc zstCur ysRev found stack) =
            .call rem (anc ++ [x]) zstChild (fr :: stack) := rfl
        rw [h1]
        have h2 := ih (anc ++ [x]) zstChild (fr :: stack)
        dsimp only at h2
        rw [h2]
        set rC := recSolveCompressedPolyZ f V W_nat Q_denom rem (anc ++ [x]) zstChild
        have h3 : (solverStep f V W_nat Q_denom)^[1] (.ret rC.1 rC.2.1 rC.2.2 (fr :: stack)) =
            .loop rem j k' anc
              (roundZUpdatePruned x (modFeedback x rC.1 (f rC.1)) zstCur rC.2.1)
              (rC.1 :: ysRev) (found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))) stack := rfl
        rw [h3]
        have h4 := ihk (roundZUpdatePruned x (modFeedback x rC.1 (f rC.1)) zstCur rC.2.1)
          (rC.1 :: ysRev) (found.or (rC.2.2.or (if V rC.1 then some rC.1 else none)))
        simpa [recSolveCompressedPolyZ.loop, x, zstChild, rC] using h4
    have hdecomp : stackSteps N d (recDepth d) (rem + 1) =
        1 + (K * (2 + stackSteps N d (recDepth d) rem) + 1) := by
      simp only [stackSteps, j, K]; ring
    rw [hdecomp, iterate_add_apply]
    have h1 : (solverStep f V W_nat Q_denom)^[1] (.call (rem + 1) anc zst stack) =
        .loop rem j K anc zst [] none stack := rfl
    rw [h1]
    simpa [recSolveCompressedPolyZ, j, K] using hloop K zst [] none

/-! ## 5. Bitstring Encoding of `SolverState` & Trajectory Length Bound -/

/-- Bitstring encoding of `Option (Fin d → ℕ)`. -/
def encodeOptVecNat {d : ℕ} : Option (Fin d → ℕ) → List Bool
  | none => []
  | some x => true :: encodeVecNat x

/-- Bitstring encoding of a single `SolverFrame`. -/
def encodeSolverFrame {N d D : ℕ} (fr : SolverFrame N d D) : List Bool :=
  pack2
    (pack3 (unaryConst fr.rem) (unaryConst fr.j) (unaryConst fr.k))
    (pack2
      (pack3 (encodeFramedList (fr.anc.map encodeVecNat)) (encodeVecNat fr.x) (encodeZState fr.zstCur))
      (pack2 (encodeFramedList (fr.ysRev.map encodeVecNat)) (encodeOptVecNat fr.found)))

/-- Bitstring encoding of `SolverState` using 2-bit tags:
- `[false, false]` = `.call`
- `[false, true]`  = `.loop`
- `[true,  false]` = `.ret`
- `[true,  true]`  = `.done`. -/
def encodeSolverState {N d D : ℕ} : SolverState N d D → List Bool
  | .call rem anc zst stack =>
      false :: false ::
        pack2 (pack3 (unaryConst rem) (encodeFramedList (anc.map encodeVecNat)) (encodeZState zst))
              (encodeFramedList (stack.map encodeSolverFrame))
  | .loop rem j k anc zstCur ysRev found stack =>
      false :: true ::
        pack2
          (pack3 (unaryConst rem) (unaryConst j) (unaryConst k))
          (pack2
            (pack2 (encodeFramedList (anc.map encodeVecNat)) (encodeZState zstCur))
            (pack3 (encodeFramedList (ysRev.map encodeVecNat)) (encodeOptVecNat found)
              (encodeFramedList (stack.map encodeSolverFrame))))
  | .ret y zstRet found stack =>
      true :: false ::
        pack2 (pack3 (encodeVecNat y) (encodeZState zstRet) (encodeOptVecNat found))
              (encodeFramedList (stack.map encodeSolverFrame))
  | .done y zstOut found =>
      true :: true ::
        pack3 (encodeVecNat y) (encodeZState zstOut) (encodeOptVecNat found)

/-- Boundedness of a `SolverFrame` at bit-length scale `(Z_max, K_max, D, V_max)`. -/
def FrameBounded {N d D : ℕ} (Z_max K_max V_max : ℕ) (fr : SolverFrame N d D) : Prop :=
  fr.rem ≤ D ∧ fr.j ≤ D ∧ fr.k ≤ K_max ∧
  fr.anc.length ≤ D ∧ (∀ y ∈ fr.anc, (encodeVecNat y).length ≤ V_max) ∧
  (encodeVecNat fr.x).length ≤ V_max ∧
  (encodeZState fr.zstCur).length ≤ Z_max ∧
  fr.ysRev.length ≤ K_max ∧ (∀ y ∈ fr.ysRev, (encodeVecNat y).length ≤ V_max) ∧
  (encodeOptVecNat fr.found).length ≤ V_max + 1

private lemma encodeSolverFrame_length_le {N d D Z_max K_max V_max : ℕ}
    {fr : SolverFrame N d D} (h : FrameBounded Z_max K_max V_max fr) :
    (encodeSolverFrame fr).length ≤
      40 * (D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 50) := by
  obtain ⟨hrem, hj, hk, hancL, hancV, hxV, hz, hysL, hysV, hfd⟩ := h
  unfold encodeSolverFrame
  have hanc := encodeFramedList_length_le (L := fr.anc.map encodeVecNat) (B := V_max)
    (fun s hs => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hancV y hy)
  simp only [List.length_map] at hanc
  have hanc' : (encodeFramedList (fr.anc.map encodeVecNat)).length ≤ D * (3 * V_max + 4) :=
    le_trans hanc (Nat.mul_le_mul_right _ hancL)
  have hys := encodeFramedList_length_le (L := fr.ysRev.map encodeVecNat) (B := V_max)
    (fun s hs => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hysV y hy)
  simp only [List.length_map] at hys
  have hys' : (encodeFramedList (fr.ysRev.map encodeVecNat)).length ≤ K_max * (3 * V_max + 4) :=
    le_trans hys (Nat.mul_le_mul_right _ hysL)
  have hp1 := pack2_length_le
    (pack3 (unaryConst fr.rem) (unaryConst fr.j) (unaryConst fr.k))
    (pack2
      (pack3 (encodeFramedList (fr.anc.map encodeVecNat)) (encodeVecNat fr.x) (encodeZState fr.zstCur))
      (pack2 (encodeFramedList (fr.ysRev.map encodeVecNat)) (encodeOptVecNat fr.found)))
  have hp2 := pack3_length_le (unaryConst fr.rem) (unaryConst fr.j) (unaryConst fr.k)
  have hp3 := pack2_length_le
    (pack3 (encodeFramedList (fr.anc.map encodeVecNat)) (encodeVecNat fr.x) (encodeZState fr.zstCur))
    (pack2 (encodeFramedList (fr.ysRev.map encodeVecNat)) (encodeOptVecNat fr.found))
  have hp4 := pack3_length_le (encodeFramedList (fr.anc.map encodeVecNat)) (encodeVecNat fr.x) (encodeZState fr.zstCur)
  have hp5 := pack2_length_le (encodeFramedList (fr.ysRev.map encodeVecNat)) (encodeOptVecNat fr.found)
  simp only [unaryConst_length] at hp2
  nlinarith

/-- Uniform polynomial bound on every `SolverState` along the trajectory. -/
def StateBounded {N d D : ℕ} (Z_max K_max V_max : ℕ) : SolverState N d D → Prop
  | .call rem anc zst stack =>
      rem ≤ D ∧ anc.length ≤ D ∧ (∀ y ∈ anc, (encodeVecNat y).length ≤ V_max) ∧
      (encodeZState zst).length ≤ Z_max ∧
      stack.length ≤ D ∧ (∀ fr ∈ stack, FrameBounded Z_max K_max V_max fr)
  | .loop rem j k anc zstCur ysRev found stack =>
      rem ≤ D ∧ j ≤ D ∧ k ≤ K_max ∧
      anc.length ≤ D ∧ (∀ y ∈ anc, (encodeVecNat y).length ≤ V_max) ∧
      (encodeZState zstCur).length ≤ Z_max ∧
      ysRev.length ≤ K_max ∧ (∀ y ∈ ysRev, (encodeVecNat y).length ≤ V_max) ∧
      (encodeOptVecNat found).length ≤ V_max + 1 ∧
      stack.length ≤ D ∧ (∀ fr ∈ stack, FrameBounded Z_max K_max V_max fr)
  | .ret y zstRet found stack =>
      (encodeVecNat y).length ≤ V_max ∧
      (encodeZState zstRet).length ≤ Z_max ∧
      (encodeOptVecNat found).length ≤ V_max + 1 ∧
      stack.length ≤ D ∧ (∀ fr ∈ stack, FrameBounded Z_max K_max V_max fr)
  | .done y zstOut found =>
      (encodeVecNat y).length ≤ V_max ∧
      (encodeZState zstOut).length ≤ Z_max ∧
      (encodeOptVecNat found).length ≤ V_max + 1

theorem encodeSolverState_length_le {N d D Z_max K_max V_max : ℕ}
    {st : SolverState N d D} (h : StateBounded Z_max K_max V_max st) :
    (encodeSolverState st).length ≤
      400 * (D + 2) * (D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 100) := by
  set F_max := 40 * (D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 50)
  have hstk : ∀ stack : List (SolverFrame N d D),
      stack.length ≤ D → (∀ fr ∈ stack, FrameBounded Z_max K_max V_max fr) →
      (encodeFramedList (stack.map encodeSolverFrame)).length ≤ D * (3 * F_max + 4) := by
    intro stack hlen hfrs
    have h1 := encodeFramedList_length_le (L := stack.map encodeSolverFrame) (B := F_max)
      (fun s hs => by obtain ⟨fr, hfr, rfl⟩ := List.mem_map.mp hs; exact encodeSolverFrame_length_le (hfrs fr hfr))
    simp only [List.length_map] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hlen)
  cases st with
  | call rem anc zst stack =>
    obtain ⟨hrem, hancL, hancV, hz, hstkL, hstkB⟩ := h
    unfold encodeSolverState; simp only [List.length_cons]
    have hanc := encodeFramedList_length_le (L := anc.map encodeVecNat) (B := V_max)
      (fun s hs => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hancV y hy)
    simp only [List.length_map] at hanc
    have hanc' : (encodeFramedList (anc.map encodeVecNat)).length ≤ D * (3 * V_max + 4) :=
      le_trans hanc (Nat.mul_le_mul_right _ hancL)
    have hs := hstk stack hstkL hstkB
    have hp1 := pack2_length_le
      (pack3 (unaryConst rem) (encodeFramedList (anc.map encodeVecNat)) (encodeZState zst))
      (encodeFramedList (stack.map encodeSolverFrame))
    have hp2 := pack3_length_le (unaryConst rem) (encodeFramedList (anc.map encodeVecNat)) (encodeZState zst)
    simp only [unaryConst_length] at hp2
    dsimp only [F_max] at hs; nlinarith
  | loop rem j k anc zstCur ysRev found stack =>
    obtain ⟨hrem, hj, hk, hancL, hancV, hz, hysL, hysV, hfd, hstkL, hstkB⟩ := h
    unfold encodeSolverState; simp only [List.length_cons]
    have hanc := encodeFramedList_length_le (L := anc.map encodeVecNat) (B := V_max)
      (fun s hs => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hancV y hy)
    simp only [List.length_map] at hanc
    have hanc' : (encodeFramedList (anc.map encodeVecNat)).length ≤ D * (3 * V_max + 4) :=
      le_trans hanc (Nat.mul_le_mul_right _ hancL)
    have hys := encodeFramedList_length_le (L := ysRev.map encodeVecNat) (B := V_max)
      (fun s hs => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs; exact hysV y hy)
    simp only [List.length_map] at hys
    have hys' : (encodeFramedList (ysRev.map encodeVecNat)).length ≤ K_max * (3 * V_max + 4) :=
      le_trans hys (Nat.mul_le_mul_right _ hysL)
    have hs := hstk stack hstkL hstkB
    have hp1 := pack2_length_le
      (pack3 (unaryConst rem) (unaryConst j) (unaryConst k))
      (pack2
        (pack2 (encodeFramedList (anc.map encodeVecNat)) (encodeZState zstCur))
        (pack3 (encodeFramedList (ysRev.map encodeVecNat)) (encodeOptVecNat found)
          (encodeFramedList (stack.map encodeSolverFrame))))
    have hp2 := pack3_length_le (unaryConst rem) (unaryConst j) (unaryConst k)
    have hp3 := pack2_length_le
      (pack2 (encodeFramedList (anc.map encodeVecNat)) (encodeZState zstCur))
      (pack3 (encodeFramedList (ysRev.map encodeVecNat)) (encodeOptVecNat found)
        (encodeFramedList (stack.map encodeSolverFrame)))
    have hp4 := pack2_length_le (encodeFramedList (anc.map encodeVecNat)) (encodeZState zstCur)
    have hp5 := pack3_length_le (encodeFramedList (ysRev.map encodeVecNat)) (encodeOptVecNat found)
      (encodeFramedList (stack.map encodeSolverFrame))
    simp only [unaryConst_length] at hp2
    dsimp only [F_max] at hs; nlinarith
  | ret y zstRet found stack =>
    obtain ⟨hy, hz, hfd, hstkL, hstkB⟩ := h
    unfold encodeSolverState; simp only [List.length_cons]
    have hs := hstk stack hstkL hstkB
    have hp1 := pack2_length_le
      (pack3 (encodeVecNat y) (encodeZState zstRet) (encodeOptVecNat found))
      (encodeFramedList (stack.map encodeSolverFrame))
    have hp2 := pack3_length_le (encodeVecNat y) (encodeZState zstRet) (encodeOptVecNat found)
    dsimp only [F_max] at hs; nlinarith
  | done y zstOut found =>
    obtain ⟨hy, hz, hfd⟩ := h
    unfold encodeSolverState; simp only [List.length_cons]
    have hp1 := pack3_length_le (encodeVecNat y) (encodeZState zstOut) (encodeOptVecNat found)
    have hle1 : (pack3 (encodeVecNat y) (encodeZState zstOut) (encodeOptVecNat found)).length + 1 + 1 ≤
        10 * (D + K_max + Z_max + (D + K_max + 2) * (3 * V_max + 4) + 100) := by nlinarith
    exact le_trans hle1 (Nat.mul_le_mul_right _ (by omega : 10 ≤ 400 * (D + 2)))

/-! ### Complete Trajectory Boundedness Theorem -/

private lemma encodeVecNat_length_le_of_inGrid {N d bN : ℕ} {x : Fin d → ℕ}
    (hx : InGrid N d x) (hbN : 2 * N + 2 < 2 ^ bN) :
    (encodeVecNat x).length ≤ d * (3 * (bN + 2) + 4) := by
  unfold encodeVecNat
  have h := encodeFramedList_length_le (L := (List.finRange d).map fun i => encZ (x i : ℤ))
    (B := bN + 2) (fun s hs => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
      exact encZ_length_le_of_abs_le (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; have := (hx i).2; omega))
  simpa using h

private lemma coordMedian_inGrid {N d : ℕ} (hN : 1 ≤ N) {L : List (Fin d → ℕ)}
    (hL : ∀ z ∈ L, InGrid N d z) : InGrid N d (coordMedian L) := by
  by_cases hne : L = []
  · subst hne
    intro i; unfold coordMedian listMedian; simp [hN]
  · exact coordMedian_mem_inGrid hne hL

private lemma hasPow2Denom_mono_rec {N d D : ℕ} {w : Bettor N d D → ℚ} {q1 q2 : ℕ}
    (h : HasPow2Denom w q1) (hle : q1 ≤ q2) : HasPow2Denom w q2 := fun B => by
  obtain ⟨k, hk⟩ := h B
  refine ⟨k * 2 ^ (q2 - q1), ?_⟩
  rw [hk]; push_cast
  have hpow : (2 : ℚ) ^ q2 = (2 : ℚ) ^ q1 * (2 : ℚ) ^ (q2 - q1) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]; field_simp

private lemma hasPow2Denom_cFrac_rec {N d D : ℕ} {w : Bettor N d D → ℚ} {q : ℕ}
    (h : HasPow2Denom w q) : HasPow2Denom (fun B => cFrac * w B) (q + 14) := fun B => by
  obtain ⟨k, hk⟩ := h B
  refine ⟨k, ?_⟩
  dsimp only; rw [hk]; unfold cFrac; push_cast; rw [pow_add]; norm_num; ring

private lemma hasPow2Denom_roundWealthUpdate_rec {N d D : ℕ} {τ : Bettor N d D → ℤ}
    {x : Fin d → ℕ} {v' : Fin d → Sign} {w wRet : Bettor N d D → ℚ} {q1 q2 : ℕ}
    (h1 : HasPow2Denom w q1) (h2 : HasPow2Denom wRet q2) :
    HasPow2Denom (roundWealthUpdate τ x v' w wRet) (max (q1 + 18) q2) := by
  have hw1 : HasPow2Denom (fun B => (1 - cFrac) * w B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16)) (q1 + 18) := by
    intro B
    obtain ⟨k, hk⟩ := h1 B
    have hp := bettorPayoff_abs_le_one B (τ B) x v'
    have hnn : 0 ≤ 16 + bettorPayoff B (τ B) x v' := by omega
    refine ⟨k * 16383 * (16 + bettorPayoff B (τ B) x v').toNat, ?_⟩
    dsimp only; rw [hk]; unfold cFrac
    have hnat : ((16 + bettorPayoff B (τ B) x v').toNat : ℚ) = (16 + (bettorPayoff B (τ B) x v' : ℚ)) := by
      have : ((16 + bettorPayoff B (τ B) x v').toNat : ℤ) = 16 + bettorPayoff B (τ B) x v' := Int.toNat_of_nonneg hnn
      exact_mod_cast this
    push_cast; rw [hnat, pow_add]; norm_num; ring
  have hw1' := hasPow2Denom_mono_rec hw1 (le_max_left (q1 + 18) q2)
  have hwR' := hasPow2Denom_mono_rec h2 (le_max_right (q1 + 18) q2)
  intro B
  obtain ⟨k1, hk1⟩ := hw1' B
  obtain ⟨k2, hk2⟩ := hwR' B
  refine ⟨k1 + k2, ?_⟩
  unfold roundWealthUpdate; dsimp only at hk1
  rw [hk1, hk2]; push_cast; ring

set_option maxHeartbeats 800000 in
/-- Full trajectory invariant: every intermediate state `t ≤ stackSteps N d D D` satisfies
`StateBounded Z_max K_max V_max` with explicit polynomial parameters! -/
theorem solverStep_trajectory_bounded {N d : ℕ} (hd : 0 < d) (hN : 2 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (bN : ℕ) (hbN : 2 * N + 2 < 2 ^ bN) :
    let D := recDepth d
    let W_nat := bettorCardExact N d D
    let Q_exp := qExpBound N d D D
    let Q_denom := 2 ^ Q_exp
    let T_rec := totalRecSteps N d D D
    let C_max := 2 + 7 * T_rec
    let bW := Q_exp + 2 * T_rec + 1
    let Z_max := 4000000 * (D + 1) * (2 * d + 1) ^ 5 * (C_max + 1) ^ 30 * (d + D + bN + bW + 20)
    let K_max := outerRounds N d D
    let V_max := d * (3 * (bN + 2) + 4)
    ∀ t : ℕ,
      StateBounded Z_max K_max V_max
        ((solverStep f V W_nat Q_denom)^[t] (.call D [] (initZState N d D (Q_denom : ℤ)) [])) := by
  intro D W_nat Q_exp Q_denom T_rec C_max bW Z_max K_max V_max
  have hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
  have hN1 : 1 ≤ N := by omega
  have hW_init : (∑ _B : Bettor N d D, (1 : ℚ)) ≤ (W_nat : ℚ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [bettorCardExact_eq]
  -- Stronger recursive trajectory theorem returning both boundedness at all intermediate steps
  -- and the post-condition on the returned state.
  have hrec : ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (zst : ZCompressedState N d D)
      (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
      (ancS : Fin D → SignedCoord d → ℤ) (S : ZStateCuts d D) (C_in e_in q_in s_in : ℕ)
      (stack : List (SolverFrame N d D)),
      rem + stack.length ≤ D →
      anc.length + rem ≤ D →
      (∀ z ∈ anc, InGrid N d z) →
      (zst.toCompressedState Q_denom).Represents w τ →
      (∀ B, 0 < w B) →
      (∀ B, 1 ≤ τ B) →
      (∑ B, w B ≤ (W_nat : ℚ)) →
      HasPow2Denom w q_in →
      q_in + qExpBound N d D rem ≤ Q_exp →
      zst.DivisibleByPow2 e_in →
      qExpBound N d D rem ≤ e_in →
      ZStateBounded zst ancS S C_in (2 ^ (Q_exp + 2 * s_in)) →
      C_in + 7 * totalRecSteps N d D rem ≤ C_max →
      s_in + totalRecSteps N d D rem ≤ T_rec →
      (∀ fr ∈ stack, FrameBounded Z_max K_max V_max fr) →
      let r := recSolveCompressedPolyZ f V W_nat Q_denom rem anc zst
      (∀ t ≤ stackSteps N d D rem,
        StateBounded Z_max K_max V_max ((solverStep f V W_nat Q_denom)^[t] (.call rem anc zst stack))) ∧
      InGrid N d r.1 ∧
      (∀ z, r.2.2 = some z → InGrid N d z) ∧
      ∃ (wOut : Bettor N d D → ℚ) (S_out : ZStateCuts d D),
        (r.2.1.toCompressedState Q_denom).Represents wOut τ ∧
        (∀ B, 0 < wOut B) ∧
        (∑ B, wOut B ≤ ∑ B, w B) ∧
        HasPow2Denom wOut (q_in + qExpBound N d D rem) ∧
        r.2.1.DivisibleByPow2 (e_in - qExpBound N d D rem) ∧
        S.Le S_out ∧
        ZStateBounded r.2.1 ancS S_out
          (C_in + 7 * totalRecSteps N d D rem)
          (2 ^ (Q_exp + 2 * (s_in + totalRecSteps N d D rem))) := by
    intro rem
    induction rem with
    | zero =>
      intro anc zst w τ ancS S C_in e_in q_in s_in stack hrem_stk hanc_len hanc_g hrep hw hτ hW hq hq_le hdiv he hbd hC hs hstk
      have hZ : (encodeZState zst).length ≤ Z_max := by
        have h1 := encodeZState_length_le hrep hbd hbN
          (Nat.pow_lt_pow_right (by norm_num) (show Q_exp + 2 * s_in < bW by
            simp only [totalRecSteps, add_zero] at hs; dsimp only [bW]; omega))
        have hC_le : C_in ≤ C_max := by simp only [totalRecSteps, mul_zero, add_zero] at hC; exact hC
        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30)))
      have hy_g : InGrid N d (coordMedian anc) := coordMedian_inGrid hN1 hanc_g
      dsimp only; simp only [recSolveCompressedPolyZ, qExpBound, totalRecSteps, add_zero, mul_zero, Nat.sub_zero]
      refine ⟨fun t ht => ?_, hy_g, (fun _ h => by cases h),
        w, S, hrep, hw, le_refl _, hq, hdiv, ZStateCuts.Le.refl S, hbd⟩
      simp only [stackSteps] at ht
      have ht01 : t = 0 ∨ t = 1 := by omega
      rcases ht01 with rfl | rfl
      · exact ⟨by omega, by omega, fun y hy => encodeVecNat_length_le_of_inGrid (hanc_g y hy) hbN,
          hZ, by omega, hstk⟩
      · change StateBounded Z_max K_max V_max (.ret (coordMedian anc) zst none stack)
        exact ⟨encodeVecNat_length_le_of_inGrid hy_g hbN, hZ, by simp [encodeOptVecNat], by omega, hstk⟩
    | succ rem ih =>
      intro anc zst w τ ancS S C_in e_in q_in s_in stack hrem_stk hanc_len hanc_g hrep hw hτ hW hq hq_le hdiv he hbd hC hs hstk
      set j := D - (rem + 1)
      set K := if j = 0 then outerRounds N d D else innerRounds
      set stepQ := max 18 (14 + qExpBound N d D rem)
      set T_sub := totalRecSteps N d D rem
      have hK_le : K ≤ K_max := by
        dsimp only [K, K_max]; split_ifs
        · exact le_refl _
        · unfold outerRounds; exact le_max_left _ _
      have hj_le : j ≤ D := Nat.sub_le _ _
      have hZ_init : (encodeZState zst).length ≤ Z_max := by
        have hC_le : C_in ≤ C_max := by omega
        have hs_le : s_in ≤ T_rec := by omega
        have h1 := encodeZState_length_le hrep hbd hbN
          (Nat.pow_lt_pow_right (by norm_num) (show Q_exp + 2 * s_in < bW by dsimp only [bW]; omega))
        exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30)))
      -- Loop invariant over `k` remaining iterations
      have hloop : ∀ (k : ℕ) (zstCur : ZCompressedState N d D)
          (wCur : Bettor N d D → ℚ) (S_cur : ZStateCuts d D) (C_cur eK qK s_cur : ℕ)
          (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
          k ≤ K →
          ysRev.length + k ≤ K →
          (∀ y ∈ ysRev, InGrid N d y) →
          (∀ z, found = some z → InGrid N d z) →
          (zstCur.toCompressedState Q_denom).Represents wCur τ →
          (∀ B, 0 < wCur B) →
          (∑ B, wCur B ≤ (W_nat : ℚ)) →
          HasPow2Denom wCur qK →
          qK + k * stepQ ≤ Q_exp →
          zstCur.DivisibleByPow2 eK →
          k * stepQ ≤ eK →
          ZStateBounded zstCur ancS S_cur C_cur (2 ^ (Q_exp + 2 * s_cur)) →
          S.Le S_cur →
          C_cur + 7 * (k * (1 + T_sub)) ≤ C_max →
          s_cur + k * (1 + T_sub) ≤ T_rec →
          let r := recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j k zstCur ysRev found
          (∀ t ≤ k * (2 + stackSteps N d D rem) + 1,
            StateBounded Z_max K_max V_max
              ((solverStep f V W_nat Q_denom)^[t] (.loop rem j k anc zstCur ysRev found stack))) ∧
          InGrid N d r.1 ∧
          (∀ z, r.2.2 = some z → InGrid N d z) ∧
          ∃ (wOut : Bettor N d D → ℚ) (S_out : ZStateCuts d D),
            (r.2.1.toCompressedState Q_denom).Represents wOut τ ∧
            (∀ B, 0 < wOut B) ∧
            (∑ B, wOut B ≤ ∑ B, wCur B) ∧
            HasPow2Denom wOut (qK + k * stepQ) ∧
            r.2.1.DivisibleByPow2 (eK - k * stepQ) ∧
            S_cur.Le S_out ∧
            ZStateBounded r.2.1 ancS S_out
              (C_cur + 7 * (k * (1 + T_sub)))
              (2 ^ (Q_exp + 2 * (s_cur + k * (1 + T_sub)))) := by
        intro k
        induction k with
        | zero =>
          intro zstCur wCur S_cur C_cur eK qK s_cur ysRev found hkK hysL hysG hfdG hrepK hwK hWK hqK hqK_le hdivK heK hbdK hSK hCK hsK
          have hZ_cur : (encodeZState zstCur).length ≤ Z_max := by
            have h1 := encodeZState_length_le hrepK hbdK hbN
              (Nat.pow_lt_pow_right (by norm_num) (show Q_exp + 2 * s_cur < bW by
                simp only [zero_mul, add_zero] at hsK; dsimp only [bW]; omega))
            have hC_le : C_cur ≤ C_max := by simp only [zero_mul, mul_zero, add_zero] at hCK; exact hCK
            exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30)))
          have hy_g : InGrid N d (coordMedian ysRev.reverse) :=
            coordMedian_inGrid hN1 (fun z hz => hysG z (List.mem_reverse.mp hz))
          have hfd_len : (encodeOptVecNat found).length ≤ V_max + 1 := by
            cases found with
            | none => simp [encodeOptVecNat]
            | some z =>
              simp only [encodeOptVecNat, List.length_cons]
              have := encodeVecNat_length_le_of_inGrid (hfdG z rfl) hbN; omega
          dsimp only; simp only [recSolveCompressedPolyZ.loop, zero_mul, mul_zero, add_zero, Nat.sub_zero]
          refine ⟨fun t ht => ?_, hy_g, hfdG, wCur, S_cur, hrepK, hwK, le_refl _,
            hqK, hdivK, ZStateCuts.Le.refl S_cur, hbdK⟩
          simp only [zero_mul, zero_add] at ht
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl
          · exact ⟨by omega, hj_le, le_trans hkK hK_le, by omega,
              fun y hy => encodeVecNat_length_le_of_inGrid (hanc_g y hy) hbN,
              hZ_cur, by omega, fun y hy => encodeVecNat_length_le_of_inGrid (hysG y hy) hbN,
              hfd_len, by omega, hstk⟩
          · change StateBounded Z_max K_max V_max (.ret (coordMedian ysRev.reverse) zstCur found stack)
            exact ⟨encodeVecNat_length_le_of_inGrid hy_g hbN, hZ_cur, hfd_len, by omega, hstk⟩
        | succ k' ihk =>
          intro zstCur wCur S_cur C_cur eK qK s_cur ysRev found hkK hysL hysG hfdG hrepK hwK hWK hqK hqK_le hdivK heK hbdK hSK hCK hsK
          have hZ_cur : (encodeZState zstCur).length ≤ Z_max := by
            have h1 := encodeZState_length_le hrepK hbdK hbN
              (Nat.pow_lt_pow_right (by norm_num) (show Q_exp + 2 * s_cur < bW by dsimp only [bW]; omega))
            have hC_le : C_cur ≤ C_max := by omega
            exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 30)))
          have hfd_len : (encodeOptVecNat found).length ≤ V_max + 1 := by
            cases found with
            | none => simp [encodeOptVecNat]
            | some z =>
              simp only [encodeOptVecNat, List.length_cons]
              have := encodeVecNat_length_le_of_inGrid (hfdG z rfl) hbN; omega
          have hstep_le : stepQ ≤ eK := le_trans (Nat.le_mul_of_pos_left stepQ (Nat.succ_pos k')) heK
          have h18 : 18 ≤ eK := le_trans (le_max_left _ _) hstep_le
          have h14 : 14 ≤ eK := by omega
          -- Check that `x` is in grid and balanced
          set x : Fin d → ℕ := fun i => (ellipsoidBalOracleRoundedZ zstCur W_nat Q_denom i).toNat
          have hx_eq : x = ellipsoidBalOracleRounded (zstCur.toCompressedState Q_denom) W_nat Q_denom := by
            funext i
            dsimp only [x]
            rw [← ellipsoidBalOracleRoundedZ_eq hN1 hQpos zstCur W_nat i, Int.toNat_natCast]
          have hdenom_wCur : ∀ B, ∃ m : ℕ, wCur B = (m : ℚ) / (Q_denom : ℚ) := by
            have hq_glob : HasPow2Denom wCur Q_exp := hasPow2Denom_mono_rec hqK (by omega)
            have hQeq : (Q_denom : ℚ) = (2 : ℚ) ^ Q_exp := by
              change ((2 ^ Q_exp : ℕ) : ℚ) = (2 : ℚ) ^ Q_exp; push_cast; rfl
            intro B; obtain ⟨m, hm⟩ := hq_glob B; exact ⟨m, by rw [hm, hQeq]⟩
          have hx_spec := ellipsoidBalOracleRounded_spec hd hN1 (zstCur.toCompressedState Q_denom) wCur τ
            hrepK (fun B => le_of_lt (hwK B)) hτ W_nat Q_denom hQpos hWK hdenom_wCur
          rw [← hx_eq] at hx_spec
          have hx_g : InGrid N d x := hx_spec.1
          have hx_bal : IsBalanced wCur τ x := hx_spec.2
          set zstChild := updateZThresholdsPruned j x (scaleZState14 zstCur)
          set fr : SolverFrame N d D :=
            { rem := rem, j := j, k := k', anc := anc, x := x,
              zstCur := zstCur, ysRev := ysRev, found := found }
          have hfr_bd : FrameBounded Z_max K_max V_max fr := by
            dsimp only [FrameBounded, fr]
            exact ⟨by omega, hj_le, by omega, by omega,
              fun y hy => encodeVecNat_length_le_of_inGrid (hanc_g y hy) hbN,
              encodeVecNat_length_le_of_inGrid hx_g hbN, hZ_cur, by omega,
              fun y hy => encodeVecNat_length_le_of_inGrid (hysG y hy) hbN, hfd_len⟩
          have hdiv14 : zstCur.DivisibleBy 16384 := by
            simpa [ZCompressedState.DivisibleByPow2] using hdivK.monoLe h14
          have hdiv18 : zstCur.DivisibleBy 262144 := by
            simpa [ZCompressedState.DivisibleByPow2] using hdivK.monoLe h18
          set wChild : Bettor N d D → ℚ := fun B => cFrac * wCur B
          set τChild := updateThresholds j x τ
          have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
          have hrepChild : (zstChild.toCompressedState Q_denom).Represents wChild τChild := by
            rw [toCompressedState_updateZThresholdsPruned, toCompressedState_scaleZState14 zstCur hdiv14]
            exact updateCompressedThresholdsPruned_represents j x _ wChild τ
              (scaleCompressedState_represents cFrac (le_of_lt hcpos) _ wCur τ hrepK)
          have hwChildPos : ∀ B, 0 < wChild B := fun B => mul_pos hcpos (hwK B)
          have hτChild : ∀ B, 1 ≤ τChild B := fun B => updateThresholds_ge_one j x τ hτ B
          have hWChild : ∑ B, wChild B ≤ (W_nat : ℚ) := by
            have hc1 : cFrac ≤ 1 := by unfold cFrac; norm_num
            have hsum : ∑ B, wChild B = cFrac * ∑ B, wCur B := by dsimp only [wChild]; rw [← Finset.mul_sum]
            rw [hsum]; have hnn : 0 ≤ ∑ B, wCur B := Finset.sum_nonneg (fun B _ => le_of_lt (hwK B))
            exact le_trans (mul_le_of_le_one_left hnn hc1) hWK
          have hchild_div : zstChild.DivisibleByPow2 (eK - 14) :=
            divByPow2_updateZThresholdsPruned j x (divByPow2_scaleZState14 hdivK h14)
          have hchild_e : qExpBound N d D rem ≤ eK - 14 := by
            have : 14 + qExpBound N d D rem ≤ stepQ := le_max_right _ _
            omega
          have hchild_bd := zStateBounded_updateZThresholdsPruned j x hx_g (zStateBounded_scaleZState14 hbdK)
          have hanc'_g : ∀ z ∈ anc ++ [x], InGrid N d z := by
            intro z hz; rw [List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl; exact hanc_g z hz; exact hx_g
          have hC_child : (C_cur + 1) + 7 * T_sub ≤ C_max := by
            have : (k' + 1) * (1 + T_sub) = (1 + T_sub) + k' * (1 + T_sub) := by ring
            omega
          have hs_child : s_cur + T_sub ≤ T_rec := by
            have : (k' + 1) * (1 + T_sub) = (1 + T_sub) + k' * (1 + T_sub) := by ring
            omega
          have hqChild : HasPow2Denom wChild (qK + 14) := hasPow2Denom_cFrac_rec hqK
          have hqChild_le : (qK + 14) + qExpBound N d D rem ≤ Q_exp := by
            have h1 : 14 + qExpBound N d D rem ≤ stepQ := le_max_right _ _
            have h2 : stepQ ≤ (k' + 1) * stepQ := Nat.le_mul_of_pos_left stepQ (Nat.succ_pos k')
            omega
          have hC_res := ih (anc ++ [x]) zstChild wChild τChild
            (fun dep dir5 => if dep.val = j then signValZ dir5.2 * (x dir5.1 : ℤ) else ancS dep dir5)
            (cutsAfterThreshold S_cur j x) (C_cur + 1) (eK - 14) (qK + 14) s_cur (fr :: stack)
            (by simp; omega) (by simp; omega) hanc'_g hrepChild hwChildPos hτChild hWChild
            hqChild hqChild_le hchild_div hchild_e hchild_bd hC_child hs_child
            (fun f0 hf0 => by rcases List.mem_cons.mp hf0 with rfl | hf0; exact hfr_bd; exact hstk f0 hf0)
          obtain ⟨hC_traj, hC_yG, hC_fdG, wRet, S_ret, hrepRet, hwRetPos, hWRet, hqRet, hdivRet, hS_ret, hbdRet⟩ := hC_res
          set rC := recSolveCompressedPolyZ f V W_nat Q_denom rem (anc ++ [x]) zstChild
          set v' := modFeedback x rC.1 (f rC.1)
          set zstNext := roundZUpdatePruned x v' zstCur rC.2.1
          set wNext := roundWealthUpdate τ x v' wCur wRet
          have hrepNext : (zstNext.toCompressedState Q_denom).Represents wNext τ := by
            rw [toCompressedState_roundZUpdatePruned x v' zstCur rC.2.1 hdiv18]
            exact roundCompressedUpdatePruned_represents x v' _ _ wCur wRet τ τChild hrepK hrepRet
          have hwNextPos : ∀ B, 0 < wNext B := by
            intro B; unfold wNext roundWealthUpdate
            have hp := (bettorPayoff_abs_le_one B (τ B) x v').1
            have hpQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hp
            have h1c : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
            have h2p : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
            linarith [mul_pos (mul_pos h1c (hwK B)) h2p, hwRetPos B]
          have hWNext_sum : ∑ B, wNext B ≤ ∑ B, wCur B := by
            have hpay_le : ∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ) ≤ 0 := hx_bal v'
            have hsum_next : ∑ B, wNext B =
                (1 - cFrac) * ∑ B, wCur B +
                (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) +
                ∑ B, wRet B := by
              unfold wNext roundWealthUpdate
              rw [Finset.sum_add_distrib]; congr 1
              have hterm : ∀ B, (1 - cFrac) * wCur B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) =
                  (1 - cFrac) * wCur B + (1 - cFrac) / 16 * (wCur B * (bettorPayoff B (τ B) x v' : ℚ)) := fun B => by ring
              simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1c_nn : (0 : ℚ) ≤ (1 - cFrac) / 16 := by unfold cFrac; norm_num
            have hmul_le : (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos h1c_nn hpay_le
            have hsum_child : ∑ B, wChild B = cFrac * ∑ B, wCur B := by dsimp only [wChild]; rw [← Finset.mul_sum]
            linarith
          have hWNext : ∑ B, wNext B ≤ (W_nat : ℚ) := le_trans hWNext_sum hWK
          have hnext_div0 := divByPow2_roundZUpdatePruned x v' hdivK h18 hdivRet
          have hmin_eq : min (eK - 18) (eK - 14 - qExpBound N d D rem) = eK - stepQ := by
            dsimp only [stepQ]; omega
          rw [hmin_eq] at hnext_div0
          have hS_cur_ret : S_cur.Le S_ret := (cutsAfterThreshold_le S_cur j x).trans hS_ret
          have hbdNext0 := zStateBounded_roundZUpdatePruned x hx_g v' hbdK hbdRet hS_cur_ret
          have hW_pow : 2 * 2 ^ (Q_exp + 2 * s_cur) + 2 ^ (Q_exp + 2 * (s_cur + T_sub)) ≤
              2 ^ (Q_exp + 2 * (s_cur + (1 + T_sub))) := by
            have hle1 : 2 ^ (Q_exp + 2 * s_cur) ≤ 2 ^ (Q_exp + 2 * (s_cur + T_sub)) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h4 : 2 ^ (Q_exp + 2 * (s_cur + (1 + T_sub))) = 4 * 2 ^ (Q_exp + 2 * (s_cur + T_sub)) := by
              rw [show Q_exp + 2 * (s_cur + (1 + T_sub)) = (Q_exp + 2 * (s_cur + T_sub)) + 2 by omega, pow_add]
              ring
            omega
          have hbdNext : ZStateBounded zstNext ancS (cutsAfterRound N x ancS S_ret)
              (C_cur + 7 * (1 + T_sub)) (2 ^ (Q_exp + 2 * (s_cur + (1 + T_sub)))) := by
            refine ⟨hbdNext0.anc_bd, ?_, fun dirs c hc => ?_, fun dep dirs dir5 c hc => ?_⟩
            · have hC_eq : C_cur + 1 + 7 * T_sub + 6 = C_cur + 7 * (1 + T_sub) := by ring
              rw [← hC_eq]; exact hbdNext0.cuts_card
            · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hbdNext0.def_inv dirs c hc
              exact ⟨a1, a2, le_trans a3 (by exact_mod_cast hW_pow), a4, a5, a6⟩
            · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hbdNext0.dyn_inv dep dirs dir5 c hc
              exact ⟨a1, a2, le_trans a3 (by exact_mod_cast hW_pow), a4, a5, a6⟩
          set found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
          have hfd1G : ∀ z, found1 = some z → InGrid N d z := by
            intro z hz
            dsimp only [found1] at hz
            cases hf1 : found with
            | some z0 => rw [hf1] at hz; simp at hz; subst hz; exact hfdG z0 hf1
            | none =>
              rw [hf1] at hz; simp only [Option.none_or] at hz
              cases hf2 : rC.2.2 with
              | some z0 => rw [hf2] at hz; simp at hz; subst hz; exact hC_fdG z0 hf2
              | none =>
                rw [hf2] at hz; simp only [Option.none_or] at hz
                split_ifs at hz
                injection hz with hz; subst hz; exact hC_yG
          have hqNext : HasPow2Denom wNext (qK + stepQ) :=
            hasPow2Denom_mono_rec (hasPow2Denom_roundWealthUpdate_rec hqK hqRet) (by dsimp only [stepQ]; omega)
          have hqNext_le : (qK + stepQ) + k' * stepQ ≤ Q_exp := by
            have hmul : (k' + 1) * stepQ = stepQ + k' * stepQ := by ring
            omega
          have hnext_res := ihk zstNext wNext (cutsAfterRound N x ancS S_ret)
            (C_cur + 7 * (1 + T_sub)) (eK - stepQ) (qK + stepQ) (s_cur + (1 + T_sub))
            (rC.1 :: ysRev) found1
            (by omega) (by simp; omega)
            (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exact hC_yG; exact hysG y hy)
            hfd1G hrepNext hwNextPos hWNext hqNext hqNext_le hnext_div0
            (by have hmul : (k' + 1) * stepQ = k' * stepQ + stepQ := by ring
                omega)
            hbdNext (hSK.trans (hS_cur_ret.trans (cutsAfterRound_le N x ancS S_ret)))
            (by have hmul : (k' + 1) * (1 + T_sub) = (1 + T_sub) + k' * (1 + T_sub) := by ring
                omega)
            (by have hmul : (k' + 1) * (1 + T_sub) = (1 + T_sub) + k' * (1 + T_sub) := by ring
                omega)
          obtain ⟨hN_traj, hN_yG, hN_fdG, wOut, S_out, hrepOut, hwOut, hWOut, hqOut, hdivOut, hS_out, hbdOut⟩ := hnext_res
          have hloop_eq : recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j (k' + 1) zstCur ysRev found =
              recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j k' zstNext (rC.1 :: ysRev) found1 := by
            rw [recSolveCompressedPolyZ.loop]
          dsimp only; rw [hloop_eq]
          refine ⟨fun t ht => ?_, hN_yG, hN_fdG, wOut, S_out, hrepOut, hwOut,
            le_trans hWOut hWNext_sum, ?_, ?_, (hS_cur_ret.trans (cutsAfterRound_le N x ancS S_ret)).trans hS_out, ?_⟩
          · -- Split `t` across: t = 0, 1 ≤ t ≤ 1 + stackSteps rem, t ≥ 2 + stackSteps rem
            by_cases ht0 : t = 0
            · subst ht0
              exact ⟨by omega, hj_le, le_trans hkK hK_le, by omega,
                fun y hy => encodeVecNat_length_le_of_inGrid (hanc_g y hy) hbN,
                hZ_cur, by omega, fun y hy => encodeVecNat_length_le_of_inGrid (hysG y hy) hbN,
                hfd_len, by omega, hstk⟩
            · by_cases ht1 : t ≤ 1 + stackSteps N d D rem
              · have hde : t = 1 + (t - 1) := by omega
                rw [hde, iterate_add_apply]
                exact hC_traj (t - 1) (by omega)
              · have hde : t = 1 + (stackSteps N d D rem + (1 + (t - (2 + stackSteps N d D rem)))) := by omega
                rw [hde, iterate_add_apply, iterate_add_apply, iterate_add_apply]
                have h1 : (solverStep f V W_nat Q_denom)^[1] (.loop rem j (k' + 1) anc zstCur ysRev found stack) =
                    .call rem (anc ++ [x]) zstChild (fr :: stack) := rfl
                rw [h1]
                have h2 := solverStep_simulates f V W_nat Q_denom rem (anc ++ [x]) zstChild (fr :: stack)
                dsimp only at h2; rw [h2]
                have h3 : (solverStep f V W_nat Q_denom)^[1] (.ret rC.1 rC.2.1 rC.2.2 (fr :: stack)) =
                    .loop rem j k' anc zstNext (rC.1 :: ysRev) found1 stack := rfl
                rw [h3]
                have ht_rem : t - (2 + stackSteps N d D rem) ≤ k' * (2 + stackSteps N d D rem) + 1 := by
                  have : (k' + 1) * (2 + stackSteps N d D rem) + 1 =
                      (2 + stackSteps N d D rem) + (k' * (2 + stackSteps N d D rem) + 1) := by ring
                  omega
                exact hN_traj (t - (2 + stackSteps N d D rem)) ht_rem
          · have heq : qK + stepQ + k' * stepQ = qK + (k' + 1) * stepQ := by ring
            rwa [← heq]
          · have heq : eK - stepQ - k' * stepQ = eK - (k' + 1) * stepQ := by
              have hmul : (k' + 1) * stepQ = stepQ + k' * stepQ := by ring
              omega
            rwa [← heq]
          · have hC_eq : C_cur + 7 * (1 + T_sub) + 7 * (k' * (1 + T_sub)) = C_cur + 7 * ((k' + 1) * (1 + T_sub)) := by ring
            have hs_eq : s_cur + (1 + T_sub) + k' * (1 + T_sub) = s_cur + (k' + 1) * (1 + T_sub) := by ring
            rwa [← hC_eq, ← hs_eq]
      have hL := hloop K zst w S C_in e_in q_in s_in [] none (le_refl K) (by simp)
        (fun _ h => by cases h) (fun _ h => by cases h) hrep hw hW hq hq_le hdiv he hbd
        (ZStateCuts.Le.refl S) hC hs
      obtain ⟨hL_traj, hL_yG, hL_fdG, wOut, S_out, hrepOut, hwOut, hWOut, hqOut, hdivOut, hS_out, hbdOut⟩ := hL
      have hrec_eq : recSolveCompressedPolyZ f V W_nat Q_denom (rem + 1) anc zst =
          recSolveCompressedPolyZ.loop f V W_nat Q_denom rem anc j K zst [] none := by
        rw [recSolveCompressedPolyZ]
      have hq_eq : qExpBound N d D (rem + 1) = K * stepQ := rfl
      have ht_eq : totalRecSteps N d D (rem + 1) = K * (1 + T_sub) := rfl
      dsimp only; rw [hrec_eq, hq_eq, ht_eq]
      refine ⟨fun t ht => ?_, hL_yG, hL_fdG, wOut, S_out, hrepOut, hwOut, hWOut, hqOut, hdivOut, hS_out, hbdOut⟩
      by_cases ht0 : t = 0
      · subst ht0
        exact ⟨by omega, by omega, fun y hy => encodeVecNat_length_le_of_inGrid (hanc_g y hy) hbN,
          hZ_init, by omega, hstk⟩
      · have hde : t = 1 + (t - 1) := by omega
        rw [hde, iterate_add_apply]
        have h1 : (solverStep f V W_nat Q_denom)^[1] (.call (rem + 1) anc zst stack) =
            .loop rem j K anc zst [] none stack := rfl
        rw [h1]
        have hst_eq : stackSteps N d D (rem + 1) = 1 + (K * (2 + stackSteps N d D rem) + 1) := by
          simp only [stackSteps, j, K]; ring
        have ht' : t - 1 ≤ K * (2 + stackSteps N d D rem) + 1 := by omega
        exact hL_traj (t - 1) ht'
  -- Apply `hrec` to the top-level call
  have htop := hrec D [] (initZState N d D (Q_denom : ℤ))
    (fun _ => 1) (initThresholds N d D) (fun _ _ => 0) (initZStateCuts N d D) 2 Q_exp 0 0 []
    (by simp) (by simp) (fun _ h => by cases h)
    (by rw [toCompressedState_initZState hQpos]; exact initCompressedState_represents N d D)
    (fun _ => by norm_num) (initThresholds_ge_one hN1) hW_init
    (fun _ => ⟨1, by norm_num⟩) (by omega)
    (divByPow2_initZState N d D Q_exp) (le_refl _)
    (by
      have hinit := zStateBounded_initZState (d := d) (D := D) (W_max := Q_denom) hN
      have hpow_eq : 2 ^ (Q_exp + 2 * 0) = Q_denom := by rw [mul_zero, add_zero]
      rw [hpow_eq]
      exact hinit)
    (by omega) (by omega) (fun _ h => by cases h)
  obtain ⟨htraj, hyG, hfdG, wOut, S_out, hrepOut, _, _, _, _, _, hbdOut⟩ := htop
  intro t
  by_cases ht : t ≤ stackSteps N d D D
  · exact htraj t ht
  · have hde : t = (stackSteps N d D D + 1) + (t - (stackSteps N d D D + 1)) := by omega
    rw [hde, iterate_add_apply, iterate_add_apply]
    have hsim := solverStep_simulates f V W_nat Q_denom D [] (initZState N d D (Q_denom : ℤ)) []
    dsimp only at hsim; rw [hsim]
    set r := recSolveCompressedPolyZ f V W_nat Q_denom D [] (initZState N d D (Q_denom : ℤ))
    have hstep1 : (solverStep f V W_nat Q_denom)^[1] (.ret r.1 r.2.1 r.2.2 []) =
        .done r.1 r.2.1 r.2.2 := rfl
    rw [hstep1, solverStep_done_fixed]
    have hZ_out : (encodeZState r.2.1).length ≤ Z_max := by
      have h1 := encodeZState_length_le hrepOut hbdOut hbN
        (Nat.pow_lt_pow_right (by norm_num) (show Q_exp + 2 * (0 + T_rec) < bW by dsimp only [bW]; omega))
      exact h1
    have hfd_len : (encodeOptVecNat r.2.2).length ≤ V_max + 1 := by
      cases hf : r.2.2 with
      | none => simp [encodeOptVecNat]
      | some z =>
        simp only [encodeOptVecNat, List.length_cons]
        have := encodeVecNat_length_le_of_inGrid (hfdG z hf) hbN; omega
    exact ⟨encodeVecNat_length_le_of_inGrid hyG hbN, hZ_out, hfd_len⟩

/-! ## 6. Polynomial Upper Bounds on `totalRecSteps` and `qExpBound` -/

private lemma innerRounds_le_two_pow_20 : innerRounds ≤ 2 ^ 20 := by
  unfold innerRounds; norm_num

private lemma two_pow_log2_succ_le (n : ℕ) (hn : 1 ≤ n) : 2 ^ (Nat.log2 n + 1) ≤ 2 * n := by
  rw [pow_succ]
  have := Nat.log2_self_le (by omega : n ≠ 0)
  omega

/-- Closed-form polynomial upper bound on `innerRounds ^ (recDepth d - 1)`:
`innerRounds ^ (recDepth d - 1) ≤ (4 * d) ^ 80` for all `1 ≤ d`. -/
theorem innerRounds_pow_recDepth_le (d : ℕ) (hd : 1 ≤ d) :
    innerRounds ^ (recDepth d - 1) ≤ (4 * d) ^ 80 := by
  have hsub : recDepth d - 1 = 4 * (Nat.log2 (2 * d) + 1) := by
    unfold recDepth; omega
  rw [hsub]
  calc innerRounds ^ (4 * (Nat.log2 (2 * d) + 1))
      ≤ (2 ^ 20) ^ (4 * (Nat.log2 (2 * d) + 1)) := Nat.pow_le_pow_left innerRounds_le_two_pow_20 _
    _ = (2 ^ (Nat.log2 (2 * d) + 1)) ^ 80 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (2 * (2 * d)) ^ 80 := Nat.pow_le_pow_left (two_pow_log2_succ_le (2 * d) (by omega)) 80
    _ = (4 * d) ^ 80 := by ring_nf

/-- Explicit polynomial upper bound on `totalRecSteps N d (recDepth d) (recDepth d)`. -/
theorem totalRecSteps_poly_bound (N d : ℕ) (hd : 1 ≤ d) :
    totalRecSteps N d (recDepth d) (recDepth d) ≤
      2 * outerRounds N d (recDepth d) * (4 * d) ^ 80 := by
  set D := recDepth d
  have hD : 1 ≤ D := recDepth_pos d
  have hsub' : ∀ rem ≤ D - 1, totalRecSteps N d D rem + 2 ≤ 2 * innerRounds ^ rem := by
    intro rem
    induction rem with
    | zero => intro _; simp [totalRecSteps]
    | succ rem ih =>
      intro hlt
      unfold totalRecSteps; dsimp only
      have hj : D - (rem + 1) ≠ 0 := by omega
      simp only [hj, ↓reduceIte]
      have h1 := ih (by omega)
      have hIR2 : 2 ≤ innerRounds := by unfold innerRounds; omega
      have hpow : 1 ≤ innerRounds ^ rem := Nat.one_le_pow rem _ (by omega)
      rw [pow_succ]; nlinarith
  have htop_eq : totalRecSteps N d D D = outerRounds N d D * (1 + totalRecSteps N d D (D - 1)) := by
    obtain ⟨k, hk⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
    have hsub1 : D - 1 = k := by omega
    rw [hsub1]
    conv_lhs => arg 4; rw [hk]
    have hstep : totalRecSteps N d D (k + 1) =
        (if D - (k + 1) = 0 then outerRounds N d D else innerRounds) * (1 + totalRecSteps N d D k) := rfl
    rw [hstep]
    have hj0 : D - (k + 1) = 0 := by omega
    simp only [hj0, ↓reduceIte]
  rw [htop_eq]
  have h2 := innerRounds_pow_recDepth_le d hd
  have h3 := hsub' (D - 1) (le_refl _)
  have hmul := Nat.mul_le_mul_left (outerRounds N d D) (le_trans (by omega : 1 + totalRecSteps N d D (D - 1) ≤ 2 * innerRounds ^ (D - 1)) (Nat.mul_le_mul_left 2 h2))
  linarith

/-- `qExpBound` is linearly bounded by `totalRecSteps`. -/
theorem qExpBound_le_totalRecSteps (N d D rem : ℕ) :
    qExpBound N d D rem ≤ 32 * totalRecSteps N d D rem := by
  induction rem with
  | zero => simp [qExpBound, totalRecSteps]
  | succ rem ih =>
    simp only [qExpBound, totalRecSteps]
    set j := D - (rem + 1)
    set K := if j = 0 then outerRounds N d D else innerRounds
    have hmax : max 18 (14 + qExpBound N d D rem) ≤ 32 * (1 + totalRecSteps N d D rem) := by
      apply max_le <;> omega
    have hmul := Nat.mul_le_mul_left K hmax
    linarith

/-- Explicit polynomial upper bound on `qExpBound N d (recDepth d) (recDepth d)`. -/
theorem qExpBound_poly_bound (N d : ℕ) (hd : 1 ≤ d) :
    qExpBound N d (recDepth d) (recDepth d) ≤
      64 * outerRounds N d (recDepth d) * (4 * d) ^ 80 := by
  have h1 := qExpBound_le_totalRecSteps N d (recDepth d) (recDepth d)
  have h2 := totalRecSteps_poly_bound N d hd
  linarith

end BitPolyFearnleyRec
end EntropyGames.TM2
