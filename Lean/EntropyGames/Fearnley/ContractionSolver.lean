import EntropyGames.Fearnley.ContractionReduction
import EntropyGames.Fearnley.RecursiveProof
import EntropyGames.Fearnley.EllipsoidPhi
import EntropyGames.TM2.BitPolyDyadicMath

/-!
# End-to-End Computable Zero-Oracle Fearnley $L_\infty$-Contraction Solver (`ContractionSolver`)

Closes the entire Fearnley Section 3–4 pipeline without any external oracle:
1. **DBM Box & Intersection Helpers**: `boxDBM4`, `boxDBM5`, `dbmInter`.
2. **Canonical Subgradient Independence**: `evalPhiAndSubgrad st u` depends ONLY on `(w, τ, u)`
   whenever `st.Represents w τ`, making `ellipsoidBalOracle st W_nat Q_denom` a canonical
   function of `(w, τ)` independent of the cell partition `st`.
3. **Compressed State Transitions**: `initCompressedState`, `scaleCompressedState`,
   `updateCompressedThresholds`, `roundCompressedUpdate`, each proved to preserve
   `CompressedState.Represents`.
4. **Computable Zero-Oracle Multi-Solution HV Solver (`fearnleySolveMultiSolHV_zeroOracle`)**:
   runs `recSolveCompressed` with `ellipsoidBalOracle` and a global power-of-2 denominator
   bound `2 ^ qExpBound N d D D`, proved equivalent to `fearnleySolveMultiSolHV` with a
   valid balanced-point oracle.
5. **Unconditional Zero-Oracle Entropy-Game Contraction Answer (`fearnleyContractionAnswer`)**:
   for every integer entropy game `G : Game (Fin n) (Fin m) (Fin r)` (`0 < n`), computes
   `x : Fin n → ℚ` satisfying `ValidContractionAnswer G x` with zero black-box oracles.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators
open EntropyGames.TM2.BitPolyOracleEval

set_option autoImplicit false

/-! ## 1. DBM Box Constructors & Intersection -/

/-- Exact 4D integer box DBM for direction bucket `dirs : Fin 4 → SignedCoord d`. -/
def boxDBM4 {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) : DBM 4 where
  lo := fun m => dirLo N (dirs m).2
  hi := fun m => dirHi N (dirs m).2
  diffHi := fun a b => dirHi N (dirs a).2 - dirLo N (dirs b).2

theorem mem_boxDBM4 {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (z : Fin 4 → ℤ) :
    (boxDBM4 N dirs).Mem z ↔ ∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2 := by
  unfold DBM.Mem boxDBM4
  dsimp only
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun a b => ?_⟩
    have ha := (h a).2
    have hb := (h b).1
    omega

/-- Exact 5D integer box DBM for dynamic direction bucket `(dirs, dir5)`. -/
def boxDBM5 {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d) : DBM 5 where
  lo := Fin.snoc (α := fun _ => ℤ) (fun m => dirLo N (dirs m).2) (dirLo N dir5.2)
  hi := Fin.snoc (α := fun _ => ℤ) (fun m => dirHi N (dirs m).2) (dirHi N dir5.2)
  diffHi := fun a b =>
    (Fin.snoc (α := fun _ => ℤ) (fun m => dirHi N (dirs m).2) (dirHi N dir5.2) a) -
    (Fin.snoc (α := fun _ => ℤ) (fun m => dirLo N (dirs m).2) (dirLo N dir5.2) b)

theorem mem_boxDBM5 {d : ℕ} (N : ℕ) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d)
    (z : Fin 5 → ℤ) :
    (boxDBM5 N dirs dir5).Mem z ↔
      (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
      (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2) := by
  unfold DBM.Mem boxDBM5
  dsimp only
  constructor
  · intro ⟨h1, _⟩
    refine ⟨fun m => ?_, ?_⟩
    · simpa [Fin.snoc_castSucc] using h1 m.castSucc
    · have hl := h1 (Fin.last 4)
      rw [Fin.snoc_last, Fin.snoc_last] at hl
      exact hl
  · intro ⟨h4, h5⟩
    have h1 : ∀ i : Fin 5,
        Fin.snoc (α := fun _ => ℤ) (fun m => dirLo N (dirs m).2) (dirLo N dir5.2) i ≤ z i ∧
        z i ≤ Fin.snoc (α := fun _ => ℤ) (fun m => dirHi N (dirs m).2) (dirHi N dir5.2) i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, Fin.snoc_last]; exact h5
      · intro m; simpa [Fin.snoc_castSucc] using h4 m
    exact ⟨h1, fun a b => by have ha := (h1 a).2; have hb := (h1 b).1; omega⟩

private theorem dbm_mem_addLo {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) (z : Fin k → ℤ) :
    (M.addLo i c).Mem z ↔ M.Mem z ∧ c ≤ z i := by
  unfold DBM.Mem DBM.addLo; dsimp only
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨fun r => ?_, h2⟩, ?_⟩
    · have hr := h1 r; split_ifs at hr with h
      · exact ⟨le_trans (le_max_left _ _) hr.1, hr.2⟩
      · exact hr
    · have hi := h1 i; simp only [↓reduceIte, max_le_iff] at hi; exact hi.1.2
  · intro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨fun r => ?_, h2⟩
    split_ifs with h
    · subst h; exact ⟨max_le (h1 r).1 hle, (h1 r).2⟩
    · exact h1 r

private theorem dbm_mem_addHi {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) (z : Fin k → ℤ) :
    (M.addHi i c).Mem z ↔ M.Mem z ∧ z i ≤ c := by
  unfold DBM.Mem DBM.addHi; dsimp only
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨fun r => ?_, h2⟩, ?_⟩
    · have hr := h1 r; split_ifs at hr with h
      · exact ⟨hr.1, le_trans hr.2 (min_le_left _ _)⟩
      · exact hr
    · have hi := h1 i; simp only [↓reduceIte, le_min_iff] at hi; exact hi.2.2
  · intro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨fun r => ?_, h2⟩
    split_ifs with h
    · subst h; exact ⟨(h1 r).1, le_min (h1 r).2 hle⟩
    · exact h1 r

private theorem dbm_mem_addDiff {k : ℕ} (M : DBM k) (i j : Fin k) (c : ℤ) (z : Fin k → ℤ) :
    (M.addDiff i j c).Mem z ↔ M.Mem z ∧ z i - z j ≤ c := by
  unfold DBM.Mem DBM.addDiff; dsimp only
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨h1, fun r s => ?_⟩, ?_⟩
    · have hrs := h2 r s; split_ifs at hrs with h
      · exact le_trans hrs (min_le_left _ _)
      · exact hrs
    · have hij := h2 i j; simp only [and_self, ↓reduceIte, le_min_iff] at hij; exact hij.2
  · intro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨h1, fun r s => ?_⟩
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; exact le_min (h2 r s) hle
    · exact h2 r s

/-- Exact intersection of two `k`-dimensional DBMs. -/
def dbmInter {k : ℕ} (M1 M2 : DBM k) : DBM k where
  lo := fun i => max (M1.lo i) (M2.lo i)
  hi := fun i => min (M1.hi i) (M2.hi i)
  diffHi := fun i j => min (M1.diffHi i j) (M2.diffHi i j)

theorem mem_dbmInter {k : ℕ} (M1 M2 : DBM k) (z : Fin k → ℤ) :
    (dbmInter M1 M2).Mem z ↔ M1.Mem z ∧ M2.Mem z := by
  unfold DBM.Mem dbmInter
  simp only [max_le_iff, le_min_iff]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨⟨fun i => ⟨(h1 i).1.1, (h1 i).2.1⟩, fun i j => (h2 i j).1⟩,
           ⟨fun i => ⟨(h1 i).1.2, (h1 i).2.2⟩, fun i j => (h2 i j).2⟩⟩
  · intro ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩
    exact ⟨fun i => ⟨⟨(h1a i).1, (h1b i).1⟩, ⟨(h1a i).2, (h1b i).2⟩⟩,
           fun i j => ⟨h2a i j, h2b i j⟩⟩

/-! ## 2. Canonical Subgradient Independence of `evalPhiAndSubgrad` -/

/-- Canonical active first-argmax predicate for a single bettor `B` with threshold `τ` at `u`. -/
def IsCanonicalActiveArgmax {N d D : ℕ} (B : Bettor N d D) (τ : ℤ) (u : Fin d → ℚ) (m : Fin 4) :
    Prop :=
  (τ : ℚ) < betScoreQ (B.bets m) u ∧
  (∀ r : Fin 4, r.val < m.val → betScoreQ (B.bets r) u < betScoreQ (B.bets m) u) ∧
  (∀ r : Fin 4, m.val < r.val → betScoreQ (B.bets r) u ≤ betScoreQ (B.bets m) u)

/-- Canonical subgradient of `PhiQ w τ` at `u` (depends ONLY on `w, τ, u`, independent of cell
partition). -/
noncomputable def canonicalPhiSubgrad {N d D : ℕ}
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) (u : Fin d → ℚ) : Fin d → ℚ := by
  classical
  exact fun i =>
    ∑ B : Bettor N d D, w B *
      ∑ m : Fin 4,
        if i = (B.bets m).coord ∧ IsCanonicalActiveArgmax B (τ B) u m then
          -signVal (B.bets m).sign
        else 0

private theorem list_map_sum_eq_fin_sum' {α : Type*} (l : List α) (f : α → ℚ) :
    (l.map f).sum = ∑ idx : Fin l.length, f l[idx] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    rfl

open Classical in
private theorem evalCellConst4_grad_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (wC : ℚ)
    (M : DBM 4) (u : Fin d → ℚ) (i : Fin d) :
    (evalCellConst4 dirs τ0 wC M u).2 i =
      ∑ z ∈ M.toFinset, wC *
        ∑ m : Fin 4,
          if i = (dirs m).1 ∧ IsActiveArgmaxConst dirs τ0 u z m then
            -signVal (dirs m).2
          else 0 := by
  classical
  unfold evalCellConst4; dsimp only
  have hMm_eq : ∀ m : Fin 4,
      (restrictCellConst4 dirs τ0 u M m).toFinset =
        M.toFinset.filter (fun z => IsActiveArgmaxConst dirs τ0 u z m) := by
    intro m; ext z
    simp only [Finset.mem_filter, DBM.mem_toFinset, mem_restrictCellConst4]
  have h1 : ∀ m : Fin 4,
      (if i = (dirs m).1 then wC * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1) * (-signVal (dirs m).2) else 0) =
      ∑ z ∈ M.toFinset,
        if i = (dirs m).1 ∧ IsActiveArgmaxConst dirs τ0 u z m then
          wC * (-signVal (dirs m).2)
        else 0 := by
    intro m
    by_cases hi : i = (dirs m).1
    · rw [if_pos hi]
      rw [sumDBM_eq_finset_sum 4 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
      simp_rw [Poly.eval_const]
      rw [hMm_eq m, ← Finset.sum_filter]
      simp only [hi, true_and, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _; ring
    · rw [if_neg hi]
      symm; apply Finset.sum_eq_zero; intro z _
      simp [hi]
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  split_ifs <;> ring

open Classical in
private theorem evalCell5_grad_eq {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wC : ℚ)
    (M : DBM 5) (u : Fin d → ℚ) (i : Fin d) :
    (evalCell5 dirs reg wC M u).2 i =
      ∑ z ∈ M.toFinset, wC *
        ∑ m : Fin 4,
          if i = (dirs m).1 ∧ IsActiveArgmax5 dirs reg u z m then
            -signVal (dirs m).2
          else 0 := by
  cases reg with
  | constTau τ0 =>
    unfold evalCell5 evalCellConst5; dsimp only
    have hMm_eq : ∀ m : Fin 4,
        (restrictCellConst5 dirs τ0 u M m).toFinset =
          M.toFinset.filter (fun z => IsActiveArgmax5 dirs (.constTau τ0) u z m) := by
      intro m; ext z
      simp only [Finset.mem_filter, DBM.mem_toFinset, mem_restrictCellConst5]
    have h1 : ∀ m : Fin 4,
        (if i = (dirs m).1 then wC * sumDBM 5 (restrictCellConst5 dirs τ0 u M m) (Poly.const 1) * (-signVal (dirs m).2) else 0) =
        ∑ z ∈ M.toFinset,
          if i = (dirs m).1 ∧ IsActiveArgmax5 dirs (.constTau τ0) u z m then
            wC * (-signVal (dirs m).2)
          else 0 := by
      intro m
      by_cases hi : i = (dirs m).1
      · rw [if_pos hi]
        rw [sumDBM_eq_finset_sum 5 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
        simp_rw [Poly.eval_const]
        rw [hMm_eq m, ← Finset.sum_filter]
        simp only [hi, true_and, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z _; ring
      · rw [if_neg hi]; symm; apply Finset.sum_eq_zero; intro z _; simp [hi]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
  | dynTau zAnc =>
    unfold evalCell5 evalCellDyn5; dsimp only
    have hMm_eq : ∀ m : Fin 4,
        (restrictCellDyn5 dirs zAnc u M m).toFinset =
          M.toFinset.filter (fun z => IsActiveArgmax5 dirs (.dynTau zAnc) u z m) := by
      intro m; ext z
      simp only [Finset.mem_filter, DBM.mem_toFinset, mem_restrictCellDyn5]
    have h1 : ∀ m : Fin 4,
        (if i = (dirs m).1 then wC * sumDBM 5 (restrictCellDyn5 dirs zAnc u M m) (Poly.const 1) * (-signVal (dirs m).2) else 0) =
        ∑ z ∈ M.toFinset,
          if i = (dirs m).1 ∧ IsActiveArgmax5 dirs (.dynTau zAnc) u z m then
            wC * (-signVal (dirs m).2)
          else 0 := by
      intro m
      by_cases hi : i = (dirs m).1
      · rw [if_pos hi]
        rw [sumDBM_eq_finset_sum 5 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
        simp_rw [Poly.eval_const]
        rw [hMm_eq m, ← Finset.sum_filter]
        simp only [hi, true_and, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro z _; ring
      · rw [if_neg hi]; symm; apply Finset.sum_eq_zero; intro z _; simp [hi]
    simp_rw [h1]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring

/-- **Partition-Independence Theorem**: Whenever `st.Represents w τ`, BOTH the value and the
subgradient returned by `evalPhiAndSubgrad st u` equal the canonical `(PhiQ w τ u, canonicalPhiSubgrad w τ u)`! -/
theorem evalPhiAndSubgrad_eq_canonical {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (u : Fin d → ℚ) :
    evalPhiAndSubgrad st u = (PhiQ w τ u, canonicalPhiSubgrad w τ u) := by
  classical
  ext
  · exact (evalPhiAndSubgrad_spec st w τ hrep u).1
  · rename_i i
    -- Prove (evalPhiAndSubgrad st u).2 i = canonicalPhiSubgrad w τ u i
    unfold evalPhiAndSubgrad canonicalPhiSubgrad
    dsimp only
    -- Split canonicalPhiSubgrad into default + dynamic buckets (same bijection as evalPhiAndSubgrad_spec)
    set gB : Bettor N d D → ℚ := fun B =>
      w B * ∑ m : Fin 4,
        if i = (B.bets m).coord ∧ IsCanonicalActiveArgmax B (τ B) u m then
          -signVal (B.bets m).sign
        else 0
    have hsplitB : (∑ B : Bettor N d D, gB B) =
        (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.default), gB B) +
        (∑ dep : Fin D, ∑ b5 : Bet N d,
          ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5), gB B) := by
      have hdyn_part : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule ≠ ThresholdRule.default), gB B) =
          ∑ dep : Fin D, ∑ b5 : Bet N d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5), gB B := by
        rw [← Finset.sum_product', ← Finset.sum_biUnion]
        · congr 1; ext B
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Prod.exists]
          cases B.rule <;> simp
        · intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
          intro B _ h1 h2; have := h1.symm.trans h2; injection this with hd hb; exact hne (Prod.ext hd hb)
      rw [← hdyn_part, Finset.sum_filter_add_sum_filter_not]
    rw [hsplitB]
    congr 1
    · -- Default buckets
      have hdef_grp : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.default), gB B) =
          ∑ dirs : Fin 4 → SignedCoord d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => B.rule = ThresholdRule.default ∧ ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m),
              gB B := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext B
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun h => ⟨fun m => ((B.bets m).coord, (B.bets m).sign), h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
        · intro d1 _ d2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_filter]
          intro B _ ⟨_, h1⟩ ⟨_, h2⟩; exact hne (funext fun m => (h1 m).symm.trans (h2 m))
      rw [hdef_grp]
      apply Finset.sum_congr rfl; intro dirs _
      obtain ⟨_, hbox, huniq, hmatch⟩ := hrep.1 dirs
      rw [list_map_sum_eq_fin_sum']
      simp_rw [evalCellConst4_grad_eq]
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (st.defaultCells dirs).length))
        (fun idx => ((st.defaultCells dirs)[idx]).dbm.toFinset)
        (fun p => ((st.defaultCells dirs)[p.1]).weight *
          ∑ m : Fin 4, if i = (dirs m).1 ∧ IsActiveArgmaxConst dirs ((st.defaultCells dirs)[p.1]).τ0 u p.2 m then
            -signVal (dirs m).2 else 0)]
      apply Finset.sum_bij
        (fun p hp =>
          let hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m) (hz m), rule := ThresholdRule.default })
      · intro p _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl, fun _ => rfl⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.2 = p2.2 := by
          funext m
          have hm := congrFun (congrArg Bettor.bets heq) m
          have := congrArg betSignedHalf hm
          simpa [betSignedHalf_betOfSignedHalf] using this
        have h2 : p1.1 = p2.1 := by
          have hz1 := hbox _ (List.getElem_mem p1.1.isLt) p1.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          obtain ⟨_, _, hu⟩ := huniq p1.2 hz1
          exact (hu p1.1 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)).trans
            (hu p2.1 (h1 ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp2).2)).symm
        exact Sigma.ext h2 (heq_of_eq h1)
      · intro B hB
        rw [Finset.mem_filter] at hB; obtain ⟨_, hBr, hBdirs⟩ := hB
        let z : Fin 4 → ℤ := fun m => betSignedHalf (B.bets m)
        have hz : ∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2 := fun m => by
          have := betSignedHalf_mem_Icc (B.bets m)
          have hsig : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
          simpa [z, hsig] using this
        obtain ⟨idx, hidx_mem, _⟩ := huniq z hz
        refine ⟨⟨idx, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (DBM.mem_toFinset _ _).mpr hidx_mem⟩, ?_⟩
        cases B with | mk bets rule =>
        simp only at hBr hBdirs z ⊢
        congr 1
        · funext m; exact betOfSignedHalf_eq_of_dir (dirs m) (bets m) (hBdirs m) (hz m)
        · exact hBr.symm
      · intro p hp
        set hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
        set B : Bettor N d D :=
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m) (hz m), rule := ThresholdRule.default }
        have hBs : (fun m => betSignedHalf (B.bets m)) = p.2 :=
          funext fun m => betSignedHalf_betOfSignedHalf (dirs m) (p.2 m) (hz m)
        have ⟨hwB, hτB⟩ := hmatch _ (List.getElem_mem p.1.isLt) B rfl (fun _ => rfl)
          (hBs.symm ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
        dsimp only [gB]; rw [hwB, hτB]
        congr 1; apply Finset.sum_congr rfl; intro m _
        have hsc : ∀ r : Fin 4, betScoreQ (B.bets r) u = 2 * (p.2 r : ℚ) - signVal (dirs r).2 * u (dirs r).1 := by
          intro r; rw [betScoreQ_eq_signedHalf, betSignedHalf_betOfSignedHalf]; rfl
        have hiff : IsActiveArgmaxConst dirs ((st.defaultCells dirs)[p.1]).τ0 u p.2 m ↔
            IsCanonicalActiveArgmax B ((st.defaultCells dirs)[p.1]).τ0 u m := by
          unfold IsActiveArgmaxConst IsCanonicalActiveArgmax
          simp_rw [hsc]
        simp only [Fin.getElem_fin] at hiff ⊢
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨h1.1, hiff.mp h1.2⟩ h2
        · exact absurd ⟨h3.1, hiff.mpr h3.2⟩ h1
        · rfl
    · -- Dynamic buckets
      apply Finset.sum_congr rfl; intro dep _
      have hdyn_grp : (∑ b5 : Bet N d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5), gB B) =
          ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = dir5) ∧
                          ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m),
              gB B := by
        have hL : (∑ b5 : Bet N d,
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5), gB B) =
            ∑ B ∈ (Finset.univ : Finset (Bet N d)).biUnion (fun b5 => (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5)), gB B := by
          symm; apply Finset.sum_biUnion
          intro b1 _ b2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro B h1 h2
          rw [Finset.mem_filter] at h1 h2; have heq := h1.2.symm.trans h2.2; injection heq with _ hb; exact hne hb
        have hR : (∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                  (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = dir5) ∧
                            ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m), gB B) =
            ∑ B ∈ (Finset.univ : Finset ((Fin 4 → SignedCoord d) × SignedCoord d)).biUnion
                (fun p => (Finset.univ : Finset (Bettor N d D)).filter
                  (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = p.2) ∧
                            ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = p.1 m)), gB B := by
          rw [← Finset.sum_product']; symm
          trans (∑ p ∈ (Finset.univ : Finset ((Fin 4 → SignedCoord d) × SignedCoord d)),
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = p.2) ∧
                          ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = p.1 m), gB B)
          · apply Finset.sum_biUnion
            intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro B h1 h2
            rw [Finset.mem_filter] at h1 h2
            rcases h1.2 with ⟨⟨b1, hb1, hd1⟩, hm1⟩; rcases h2.2 with ⟨⟨b2, hb2, hd2⟩, hm2⟩
            have heq := hb1.symm.trans hb2; injection heq with _ hb; subst hb
            exact hne (Prod.ext (funext fun m => (hm1 m).symm.trans (hm2 m)) (hd1.symm.trans hd2))
          · rfl
        rw [hL, hR]; congr 1; ext B
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun ⟨b5, hB⟩ => ⟨(fun m => ((B.bets m).coord, (B.bets m).sign), (b5.coord, b5.sign)), ⟨b5, hB, rfl⟩, fun _ => rfl⟩,
               fun ⟨_, ⟨b5, hB, _⟩, _⟩ => ⟨b5, hB⟩⟩
      rw [hdyn_grp]
      apply Finset.sum_congr rfl; intro dirs _
      apply Finset.sum_congr rfl; intro dir5 _
      obtain ⟨_, hbox, huniq, hmatch⟩ := hrep.2 dep dirs dir5
      rw [list_map_sum_eq_fin_sum']
      simp_rw [evalCell5_grad_eq]
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (st.dynamicCells dep dirs dir5).length))
        (fun idx => ((st.dynamicCells dep dirs dir5)[idx]).dbm.toFinset)
        (fun p => ((st.dynamicCells dep dirs dir5)[p.1]).weight *
          ∑ m : Fin 4, if i = (dirs m).1 ∧ IsActiveArgmax5 dirs ((st.dynamicCells dep dirs dir5)[p.1]).regime u p.2 m then
            -signVal (dirs m).2 else 0)]
      apply Finset.sum_bij
        (fun p hp =>
          let hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m.castSucc) (hz.1 m),
            rule := ThresholdRule.dynamic dep (betOfSignedHalf dir5 (p.2 (Fin.last 4)) hz.2) })
      · intro p _; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ⟨_, rfl, rfl⟩, fun _ => rfl⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.2 = p2.2 := by
          funext idx; refine Fin.lastCases ?_ ?_ idx
          · have hr := congrArg Bettor.rule heq; injection hr with _ hb5
            have := congrArg betSignedHalf hb5; simpa [betSignedHalf_betOfSignedHalf] using this
          · intro m; have hm := congrFun (congrArg Bettor.bets heq) m
            have := congrArg betSignedHalf hm; simpa [betSignedHalf_betOfSignedHalf] using this
        have h2 : p1.1 = p2.1 := by
          have hz1 := hbox _ (List.getElem_mem p1.1.isLt) p1.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          obtain ⟨_, _, hu⟩ := huniq p1.2 hz1
          exact (hu p1.1 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)).trans
            (hu p2.1 (h1 ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp2).2)).symm
        exact Sigma.ext h2 (heq_of_eq h1)
      · intro B hB
        rw [Finset.mem_filter] at hB; obtain ⟨_, ⟨b5, hBr, hb5dir⟩, hBdirs⟩ := hB
        let z : Fin 5 → ℤ := Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)
        have hz : (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
            (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2) := by
          refine ⟨fun m => ?_, ?_⟩
          · have := betSignedHalf_mem_Icc (B.bets m)
            have hsig : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
            simpa [z, Fin.snoc_castSucc, hsig] using this
          · have := betSignedHalf_mem_Icc b5
            have hsig : b5.sign = dir5.2 := congrArg Prod.snd hb5dir
            rw [show z (Fin.last 4) = betSignedHalf b5 from Fin.snoc_last _ _]; simpa [hsig] using this
        obtain ⟨idx, hidx_mem, _⟩ := huniq z hz
        refine ⟨⟨idx, z⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (DBM.mem_toFinset _ _).mpr hidx_mem⟩, ?_⟩
        cases B with | mk bets rule =>
        simp only at hBr hBdirs z ⊢
        congr 1
        · funext m
          have hzm : z m.castSucc = betSignedHalf (bets m) := Fin.snoc_castSucc _ _ m
          simpa [hzm] using betOfSignedHalf_eq_of_dir (dirs m) (bets m) (hBdirs m) (hzm ▸ hz.1 m)
        · rw [hBr]; congr 1
          have hz4 : z 4 = betSignedHalf b5 := Fin.snoc_last _ _
          have hgoal : ∀ (v : ℤ) (hv : dirLo N dir5.2 ≤ v ∧ v ≤ dirHi N dir5.2), v = betSignedHalf b5 → betOfSignedHalf dir5 v hv = b5 := by
            intro v hv rfl; exact betOfSignedHalf_eq_of_dir dir5 b5 hb5dir hv
          exact hgoal (z 4) _ hz4
      · intro p hp
        set hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
        set b5 : Bet N d := betOfSignedHalf dir5 (p.2 (Fin.last 4)) hz.2
        set B : Bettor N d D :=
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m.castSucc) (hz.1 m),
            rule := ThresholdRule.dynamic dep b5 }
        have hBs : Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5) = p.2 := by
          funext idx; refine Fin.lastCases ?_ ?_ idx
          · rw [Fin.snoc_last]; exact betSignedHalf_betOfSignedHalf dir5 _ hz.2
          · intro m; simp [Fin.snoc_castSucc, B, betSignedHalf_betOfSignedHalf]
        have ⟨hwB, hτB⟩ := hmatch _ (List.getElem_mem p.1.isLt) B b5 rfl (fun _ => rfl) rfl
          (hBs.symm ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
        dsimp only [gB]; rw [hwB]
        congr 1; apply Finset.sum_congr rfl; intro m _
        have hsc : ∀ r : Fin 4, betScoreQ (B.bets r) u = 2 * (p.2 r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1 := by
          intro r; rw [betScoreQ_eq_signedHalf, betSignedHalf_betOfSignedHalf]; rfl
        have hb5_half : betSignedHalf b5 = p.2 (Fin.last 4) := betSignedHalf_betOfSignedHalf dir5 _ hz.2
        have hiff : IsActiveArgmax5 dirs ((st.dynamicCells dep dirs dir5)[p.1]).regime u p.2 m ↔
            IsCanonicalActiveArgmax B (τ B) u m := by
          simp only [Fin.getElem_fin] at hτB ⊢
          cases hreg : ((st.dynamicCells dep dirs dir5)[p.1.val]'p.1.isLt).regime with
          | constTau τ0 =>
            rw [hreg] at hτB
            unfold IsActiveArgmax5 IsCanonicalActiveArgmax
            simp_rw [hsc, hτB]
          | dynTau zAnc =>
            rw [hreg, hb5_half] at hτB
            unfold IsActiveArgmax5 IsCanonicalActiveArgmax
            simp_rw [hsc, hτB]
        simp only [Fin.getElem_fin] at hiff ⊢
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd ⟨h1.1, hiff.mp h1.2⟩ h2
        · exact absurd ⟨h3.1, hiff.mpr h3.2⟩ h1
        · rfl

/-- If two `CompressedState`s represent the SAME `(w, τ)`, then `ellipsoidBalOracle` produces
the EXACT SAME grid point on both! -/
theorem ellipsoidBalOracle_eq_of_represents {N d D : ℕ}
    (st1 st2 : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (h1 : st1.Represents w τ) (h2 : st2.Represents w τ) (W_nat Q_denom : ℕ) :
    ellipsoidBalOracle st1 W_nat Q_denom = ellipsoidBalOracle st2 W_nat Q_denom := by
  have hev : ∀ u : Fin d → ℚ, evalPhiAndSubgrad st1 u = evalPhiAndSubgrad st2 u := fun u => by
    rw [evalPhiAndSubgrad_eq_canonical st1 w τ h1 u, evalPhiAndSubgrad_eq_canonical st2 w τ h2 u]

  have hmin : ∀ (steps : ℕ) (c : Fin d → ℚ) (A : Matrix (Fin d) (Fin d) ℚ)
      (best : Fin d → ℚ) (bestVal : ℚ),
      ellipsoidMinimize.loop st1 steps c A best bestVal =
      ellipsoidMinimize.loop st2 steps c A best bestVal := by
    intro steps
    induction steps with
    | zero => intros; rfl
    | succ k ih =>
      intro c A best bestVal
      simp only [ellipsoidMinimize.loop]
      cases boxSepOracle N c with
      | some g => exact ih _ _ _ _
      | none =>
        simp only [hev]
        split_ifs <;> first | rfl | exact ih _ _ _ _
  have hround : ∀ (u : Fin d → ℚ), bestRoundedGrid st1 u = bestRoundedGrid st2 u := by
    intro u
    unfold bestRoundedGrid
    dsimp only
    have hfold : ∀ (l : List (Fin d → ℕ)) (init : Fin d → ℕ),
        l.foldl (fun best x =>
          if (evalPhiAndSubgrad st1 (gridToQ x)).1 < (evalPhiAndSubgrad st1 (gridToQ best)).1 then x else best) init =
        l.foldl (fun best x =>
          if (evalPhiAndSubgrad st2 (gridToQ x)).1 < (evalPhiAndSubgrad st2 (gridToQ best)).1 then x else best) init := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons, hev]
    exact hfold _ _
  unfold ellipsoidBalOracle
  dsimp only
  rcases d with _ | _ | d'
  · exact hround _
  · have hbisect : ∀ (steps : ℕ) (lo hi : ℚ),
        bisect1D.loop st1 steps lo hi = bisect1D.loop st2 steps lo hi := by
      intro steps
      induction steps with
      | zero => intros; rfl
      | succ k ih =>
        intro lo hi
        simp only [bisect1D.loop, hev]
        split_ifs
        · rfl
        · exact ih _ _
        · exact ih _ _
    have hbis : bisect1D st1 (ellipsoidSteps N 1 W_nat Q_denom) =
        bisect1D st2 (ellipsoidSteps N 1 W_nat Q_denom) := by
      unfold bisect1D; funext _; exact hbisect _ _ _
    change bestRoundedGrid st1 (bisect1D st1 (ellipsoidSteps N 1 W_nat Q_denom)) =
      bestRoundedGrid st2 (bisect1D st2 (ellipsoidSteps N 1 W_nat Q_denom))
    rw [hbis, hround]
  · have hm : ellipsoidMinimize st1 (ellipsoidSteps N (d' + 2) W_nat Q_denom) =
        ellipsoidMinimize st2 (ellipsoidSteps N (d' + 2) W_nat Q_denom) := by
      unfold ellipsoidMinimize; simp only [hev]; exact hmin _ _ _ _ _
    change bestRoundedGrid st1 (ellipsoidMinimize st1 (ellipsoidSteps N (d' + 2) W_nat Q_denom)) =
      bestRoundedGrid st2 (ellipsoidMinimize st2 (ellipsoidSteps N (d' + 2) W_nat Q_denom))
    rw [hm, hround]

/-! ## 3. Compressed State Transitions -/

/-- Initial compressed state representing `(w = 1, τ = initThresholds N d D)`. -/
def initCompressedState (N d D : ℕ) : CompressedState N d D where
  defaultCells := fun dirs => [{ dbm := boxDBM4 N dirs, weight := 1, τ0 := 1 }]
  dynamicCells := fun _ dirs dir5 => [{ dbm := boxDBM5 N dirs dir5, weight := 1, regime := .constTau N }]

theorem initCompressedState_represents (N d D : ℕ) :
    (initCompressedState N d D).Represents (fun _ => 1) (initThresholds N d D) := by
  refine ⟨fun dirs => ?_, fun dep dirs dir5 => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc; simp [initCompressedState] at hc; subst hc; norm_num
    · intro c hc z hz; simp [initCompressedState] at hc; subst hc
      exact (mem_boxDBM4 N dirs z).mp hz
    · intro z hz
      refine ⟨⟨0, by simp [initCompressedState]⟩, (mem_boxDBM4 N dirs z).mpr hz, fun idx _ => ?_⟩
      ext; have := idx.isLt; simp [initCompressedState] at this; omega
    · intro c hc B hBr _ _; simp [initCompressedState] at hc; subst hc
      exact ⟨rfl, by simp [initThresholds, hBr]⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc; simp [initCompressedState] at hc; subst hc; norm_num
    · intro c hc z hz; simp [initCompressedState] at hc; subst hc
      exact (mem_boxDBM5 N dirs dir5 z).mp hz
    · intro z hz
      refine ⟨⟨0, by simp [initCompressedState]⟩, (mem_boxDBM5 N dirs dir5 z).mpr hz, fun idx _ => ?_⟩
      ext; have := idx.isLt; simp [initCompressedState] at this; omega
    · intro c hc B b5 hBr _ _ _; simp [initCompressedState] at hc; subst hc
      exact ⟨rfl, by simp [initThresholds, hBr]⟩

/-- Scale every cell weight by a nonnegative scalar `c : ℚ`. -/
def scaleCompressedState {N d D : ℕ} (c : ℚ) (st : CompressedState N d D) :
    CompressedState N d D where
  defaultCells := fun dirs => (st.defaultCells dirs).map (fun cell => { cell with weight := c * cell.weight })
  dynamicCells := fun dep dirs dir5 =>
    (st.dynamicCells dep dirs dir5).map (fun cell => { cell with weight := c * cell.weight })

theorem scaleCompressedState_represents {N d D : ℕ} (c : ℚ) (hc : 0 ≤ c)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) :
    (scaleCompressedState c st).Represents (fun B => c * w B) τ := by
  refine ⟨fun dirs => ?_, fun dep dirs dir5 => ?_⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.1 dirs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cell hmem
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      exact mul_nonneg hc (hw c0 hc0)
    · intro cell hmem z hz
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      exact hbox c0 hc0 z hz
    · intro z hz
      obtain ⟨idx, hmem, hu⟩ := huniq z hz
      refine ⟨⟨idx.val, by simp [scaleCompressedState, idx.isLt]⟩, ?_, fun j hj => ?_⟩
      · simpa [scaleCompressedState] using hmem
      · have hj' : ((st.defaultCells dirs)[j.val]'(by simpa [scaleCompressedState] using j.isLt)).dbm.Mem z := by
          have hmem := hj
          change ((st.defaultCells dirs).map fun cell =>
            ({ dbm := cell.dbm, weight := c * cell.weight, τ0 := cell.τ0 } : DefaultCell))[j.val].dbm.Mem z at hmem
          rw [List.getElem_map] at hmem
          exact hmem
        have hjeq := hu ⟨j.val, by simpa [scaleCompressedState] using j.isLt⟩ hj'
        exact Fin.ext (by simpa using congrArg Fin.val hjeq)
    · intro cell hmem B hBr hBdirs hzm
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      have ⟨hwB, hτB⟩ := hmatch c0 hc0 B hBr hBdirs hzm
      exact ⟨by dsimp only; rw [hwB], hτB⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.2 dep dirs dir5
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro cell hmem
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      exact mul_nonneg hc (hw c0 hc0)
    · intro cell hmem z hz
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      exact hbox c0 hc0 z hz
    · intro z hz
      obtain ⟨idx, hmem, hu⟩ := huniq z hz
      refine ⟨⟨idx.val, by simp [scaleCompressedState, idx.isLt]⟩, ?_, fun j hj => ?_⟩
      · simpa [scaleCompressedState] using hmem
      · have hj' : ((st.dynamicCells dep dirs dir5)[j.val]'(by simpa [scaleCompressedState] using j.isLt)).dbm.Mem z := by
          have hmem := hj
          change ((st.dynamicCells dep dirs dir5).map fun cell =>
            ({ dbm := cell.dbm, weight := c * cell.weight, regime := cell.regime } : DynamicCell))[j.val].dbm.Mem z at hmem
          rw [List.getElem_map] at hmem
          exact hmem
        have hjeq := hu ⟨j.val, by simpa [scaleCompressedState] using j.isLt⟩ hj'
        exact Fin.ext (by simpa using congrArg Fin.val hjeq)
    · intro cell hmem B b5 hBr hBdirs hb5 hzm
      simp only [scaleCompressedState, List.mem_map] at hmem
      rcases hmem with ⟨c0, hc0, rfl⟩
      have ⟨hwB, hτB⟩ := hmatch c0 hc0 B b5 hBr hBdirs hb5 hzm
      exact ⟨by dsimp only; rw [hwB], hτB⟩

/-- Helper: exact Euclidean-division characterization `2 * z ≤ A ↔ z ≤ A / 2` for `z, A : ℤ`. -/
private theorem two_mul_le_iff_le_ediv (z A : ℤ) : 2 * z ≤ A ↔ z ≤ A / 2 := by
  omega

/-- Helper: unique membership in a `flatMap` of pairwise-disjoint sub-lists. -/
private theorem existsUnique_flatMap {α β : Type*} {P : β → Prop}
    (L : List α) (f : α → List β)
    (h1 : ∃! i : Fin L.length, ∃ b ∈ f L[i], P b)
    (h2 : ∀ i : Fin L.length, (∃ b ∈ f L[i], P b) → ∃! j : Fin (f L[i]).length, P (f L[i])[j]) :
    ∃! idx : Fin (L.flatMap f).length, P (L.flatMap f)[idx] := by
  induction L with
  | nil =>
    obtain ⟨i, _, _⟩ := h1; exact Fin.elim0 i
  | cons a as ih =>
    obtain ⟨i0, hi0_ex, hi0_uniq⟩ := h1
    by_cases hhead : ∃ b ∈ f a, P b
    · have hi0_zero : i0 = ⟨0, by simp⟩ := (hi0_uniq ⟨0, by simp⟩ hhead).symm
      obtain ⟨j0, hj0, hj0_u⟩ := h2 ⟨0, by simp⟩ hhead
      have hj0_lt : j0.val < (f a).length := j0.isLt
      have hlen : j0.val < ((a :: as).flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append]; omega
      refine ⟨⟨j0.val, hlen⟩, ?_, fun k hk => ?_⟩
      · change P ((f a ++ as.flatMap f)[j0.val]'(by simpa [List.flatMap_cons] using hlen))
        rw [List.getElem_append_left hj0_lt]; exact hj0
      · change P ((f a ++ as.flatMap f)[k.val]'(by simpa [List.flatMap_cons] using k.isLt)) at hk
        by_cases hk_lt : k.val < (f a).length
        · rw [List.getElem_append_left hk_lt] at hk
          have := hj0_u ⟨k.val, hk_lt⟩ hk
          exact Fin.ext (by simpa using congrArg Fin.val this)
        · rw [List.getElem_append_right (Nat.le_of_not_lt hk_lt)] at hk
          have hk_sub : k.val - (f a).length < (as.flatMap f).length := by
            have := k.isLt; simp only [List.flatMap_cons, List.length_append] at this; omega
          have hmem_tail : (as.flatMap f)[k.val - (f a).length]'hk_sub ∈ as.flatMap f :=
            List.getElem_mem hk_sub
          rw [List.mem_flatMap] at hmem_tail
          obtain ⟨a', ha', hb'⟩ := hmem_tail
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ha'
          have hreq : (⟨r + 1, by simp; omega⟩ : Fin (a :: as).length) = i0 :=
            hi0_uniq ⟨r + 1, by simp; omega⟩ ⟨_, hb', hk⟩
          rw [hi0_zero] at hreq
          have : r + 1 = 0 := congrArg Fin.val hreq
          omega
    · have hi0_pos : 0 < i0.val := by
        by_contra h0
        have hval0 : i0.val = 0 := by omega
        have heq : i0 = ⟨0, by simp⟩ := Fin.ext hval0
        rw [heq] at hi0_ex; exact hhead hi0_ex
      have hi0_sub : i0.val - 1 < as.length := by have := i0.isLt; simp at this; omega
      have hi0_elem : (a :: as)[i0] = as[i0.val - 1]'hi0_sub := by
        rcases i0 with ⟨v, hv⟩
        cases v with
        | zero => simp at hi0_pos
        | succ m => rfl
      have h1' : ∃! i : Fin as.length, ∃ b ∈ f as[i], P b := by
        refine ⟨⟨i0.val - 1, hi0_sub⟩, ?_, fun r hr => ?_⟩
        · simp only [Fin.getElem_fin]; rw [← hi0_elem]; exact hi0_ex
        · have := hi0_uniq ⟨r.val + 1, by simp [r.isLt]⟩ hr
          have hv : r.val + 1 = i0.val := congrArg Fin.val this
          exact Fin.ext (by dsimp only; omega)
      have h2' : ∀ i : Fin as.length, (∃ b ∈ f as[i], P b) → ∃! j : Fin (f as[i]).length, P (f as[i])[j] :=
        fun i hi => h2 ⟨i.val + 1, by simp [i.isLt]⟩ hi
      obtain ⟨idx, hidx, hidx_u⟩ := ih h1' h2'
      have hlen : (f a).length + idx.val < ((a :: as).flatMap f).length := by
        simp only [List.flatMap_cons, List.length_append]; omega
      refine ⟨⟨(f a).length + idx.val, hlen⟩, ?_, fun k hk => ?_⟩
      · change P ((f a ++ as.flatMap f)[(f a).length + idx.val]'(by simpa [List.flatMap_cons] using hlen))
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp only [Nat.add_sub_cancel_left]
        exact hidx
      · change P ((f a ++ as.flatMap f)[k.val]'(by simpa [List.flatMap_cons] using k.isLt)) at hk
        by_cases hk_lt : k.val < (f a).length
        · rw [List.getElem_append_left hk_lt] at hk
          exact absurd ⟨_, List.getElem_mem hk_lt, hk⟩ hhead
        · rw [List.getElem_append_right (Nat.le_of_not_lt hk_lt)] at hk
          have hk_sub : k.val - (f a).length < (as.flatMap f).length := by
            have := k.isLt; simp only [List.flatMap_cons, List.length_append] at this; omega
          have := hidx_u ⟨k.val - (f a).length, hk_sub⟩ hk
          have hv : k.val - (f a).length = idx.val := congrArg Fin.val this
          exact Fin.ext (by dsimp only; omega)

private theorem existsUnique_of_eq {α : Type*} {P : α → Prop} {L1 L2 : List α}
    (h : L1 = L2) (h2 : ∃! j : Fin L2.length, P L2[j]) :
    ∃! j : Fin L1.length, P L1[j] := h ▸ h2

/-- Update thresholds at depth `j` with proposal `x`: split every dynamic cell at `dep = j`
along `2 * z_4 - zAnc ≤ 1` vs `≥ 2`. -/
def updateCompressedThresholds {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ)
    (st : CompressedState N d D) : CompressedState N d D where
  defaultCells := st.defaultCells
  dynamicCells := fun dep dirs dir5 =>
    if dep.val = j then
      let zAnc : ℤ := signValZ dir5.2 * (x dir5.1 : ℤ)
      let cut : ℤ := (1 + zAnc) / 2
      (st.dynamicCells dep dirs dir5).flatMap fun c =>
        [ { dbm := c.dbm.addHi (Fin.last 4) cut, weight := c.weight, regime := .constTau 1 },
          { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), weight := c.weight, regime := .dynTau zAnc } ]
    else
      st.dynamicCells dep dirs dir5

theorem updateCompressedThresholds_represents {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) :
    (updateCompressedThresholds j x st).Represents w (updateThresholds j x τ) := by
  refine ⟨fun dirs => ?_, fun dep dirs dir5 => ?_⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.1 dirs
    refine ⟨hw, hbox, huniq, fun c hc B hBr hBdirs hzm => ?_⟩
    have ⟨hwB, hτB⟩ := hmatch c hc B hBr hBdirs hzm
    exact ⟨hwB, by simp [updateThresholds, hBr, hτB]⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.2 dep dirs dir5
    by_cases hdep : dep.val = j
    · have hdyn_eq : (updateCompressedThresholds j x st).dynamicCells dep dirs dir5 =
          (st.dynamicCells dep dirs dir5).flatMap fun c =>
            [ { dbm := c.dbm.addHi (Fin.last 4) ((1 + signValZ dir5.2 * (x dir5.1 : ℤ)) / 2), weight := c.weight, regime := .constTau 1 },
              { dbm := c.dbm.addLo (Fin.last 4) ((1 + signValZ dir5.2 * (x dir5.1 : ℤ)) / 2 + 1), weight := c.weight, regime := .dynTau (signValZ dir5.2 * (x dir5.1 : ℤ)) } ] := by
        unfold updateCompressedThresholds; simp [hdep]
      suffices hL : ∀ (L : List DynamicCell), L = (st.dynamicCells dep dirs dir5).flatMap (fun c =>
            [ { dbm := c.dbm.addHi (Fin.last 4) ((1 + signValZ dir5.2 * (x dir5.1 : ℤ)) / 2), weight := c.weight, regime := .constTau 1 },
              { dbm := c.dbm.addLo (Fin.last 4) ((1 + signValZ dir5.2 * (x dir5.1 : ℤ)) / 2 + 1), weight := c.weight, regime := .dynTau (signValZ dir5.2 * (x dir5.1 : ℤ)) } ]) →
          (∀ c ∈ L, 0 ≤ c.weight) ∧
          (∀ c ∈ L, ∀ z : Fin 5 → ℤ, c.dbm.Mem z →
            (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
            (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) ∧
          (∀ z : Fin 5 → ℤ,
            ((∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
             (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) →
            ∃! idx : Fin L.length, L[idx].dbm.Mem z) ∧
          (∀ c ∈ L, ∀ (B : Bettor N d D) (b5 : Bet N d),
            B.rule = ThresholdRule.dynamic dep b5 →
            (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
            (b5.coord, b5.sign) = dir5 →
            c.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
            w B = c.weight ∧
            (updateThresholds j x τ B : ℚ) = (match c.regime with
              | .constTau τ0 => (τ0 : ℚ)
              | .dynTau zAnc => 2 * (betSignedHalf b5 : ℚ) - (zAnc : ℚ))) by
        exact hL _ hdyn_eq
      rintro _ rfl
      set zAnc : ℤ := signValZ dir5.2 * (x dir5.1 : ℤ)
      set cut : ℤ := (1 + zAnc) / 2
      set f : DynamicCell → List DynamicCell := fun c =>
        [ { dbm := c.dbm.addHi (Fin.last 4) cut, weight := c.weight, regime := .constTau 1 },
          { dbm := c.dbm.addLo (Fin.last 4) (cut + 1), weight := c.weight, regime := .dynTau zAnc } ]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with rfl | rfl <;> exact hw c0 hc0
      · intro c hc z hz
        rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with rfl | rfl
        · exact hbox c0 hc0 z ((dbm_mem_addHi _ _ _ _).mp hz).1
        · exact hbox c0 hc0 z ((dbm_mem_addLo _ _ _ _).mp hz).1
      · intro z hz
        obtain ⟨i0, hi0_mem, hi0_uniq⟩ := huniq z hz
        apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) (st.dynamicCells dep dirs dir5) f
        · refine ⟨i0, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
          · by_cases hcut : z (Fin.last 4) ≤ cut
            · exact ⟨{ dbm := (st.dynamicCells dep dirs dir5)[i0].dbm.addHi (Fin.last 4) cut,
                       weight := (st.dynamicCells dep dirs dir5)[i0].weight,
                       regime := .constTau 1 },
                     by simp [f], (dbm_mem_addHi _ _ _ _).mpr ⟨hi0_mem, hcut⟩⟩
            · exact ⟨{ dbm := (st.dynamicCells dep dirs dir5)[i0].dbm.addLo (Fin.last 4) (cut + 1),
                       weight := (st.dynamicCells dep dirs dir5)[i0].weight,
                       regime := .dynTau zAnc },
                     by simp [f], (dbm_mem_addLo _ _ _ _).mpr ⟨hi0_mem, by omega⟩⟩
          · simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hb
            have hmem0 : ((st.dynamicCells dep dirs dir5)[i]).dbm.Mem z := by
              rcases hb with rfl | rfl
              · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
            exact hi0_uniq i hmem0
        · intro i ⟨b, hb, hbm⟩
          simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hb
          have hmem0 : ((st.dynamicCells dep dirs dir5)[i]).dbm.Mem z := by
            rcases hb with rfl | rfl
            · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
            · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
          by_cases hcut : z (Fin.last 4) ≤ cut
          · refine ⟨⟨0, by simp [f]⟩, (dbm_mem_addHi _ _ _ _).mpr ⟨hmem0, hcut⟩, fun idx hidx => ?_⟩
            rcases idx with ⟨v, hv⟩
            dsimp only [f] at hv; simp at hv
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · rfl
            · have := ((dbm_mem_addLo _ _ _ _).mp hidx).2; omega
          · refine ⟨⟨1, by simp [f]⟩, (dbm_mem_addLo _ _ _ _).mpr ⟨hmem0, by omega⟩, fun idx hidx => ?_⟩
            rcases idx with ⟨v, hv⟩
            dsimp only [f] at hv; simp at hv
            have : v = 0 ∨ v = 1 := by omega
            rcases this with rfl | rfl
            · have := ((dbm_mem_addHi _ _ _ _).mp hidx).2; omega
            · rfl
      · intro c hc B b5 hBr hBdirs hb5 hzm
        rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
        simp only [f, List.mem_cons, List.not_mem_nil, or_false] at hc_in
        have hscore : betScore b5 x = 2 * betSignedHalf b5 - zAnc := by
          rw [betScore_eq_signedHalf]
          have hc1 : b5.coord = dir5.1 := congrArg Prod.fst hb5
          have hc2 : b5.sign = dir5.2 := congrArg Prod.snd hb5
          simp only [zAnc, hc1, hc2]
        rcases hc_in with rfl | rfl
        · have ⟨hmem0, hle⟩ := (dbm_mem_addHi _ _ _ _).mp hzm
          have ⟨hwB, _⟩ := hmatch c0 hc0 B b5 hBr hBdirs hb5 hmem0
          rw [Fin.snoc_last] at hle
          have h2le : 2 * betSignedHalf b5 ≤ 1 + zAnc := (two_mul_le_iff_le_ediv _ _).mpr hle
          have hmax : max 1 (betScore b5 x) = 1 := max_eq_left (by omega)
          refine ⟨hwB, ?_⟩
          simp [updateThresholds, hBr, hdep, hmax]
        · have ⟨hmem0, hge⟩ := (dbm_mem_addLo _ _ _ _).mp hzm
          have ⟨hwB, _⟩ := hmatch c0 hc0 B b5 hBr hBdirs hb5 hmem0
          rw [Fin.snoc_last] at hge
          have h2gt : 1 + zAnc < 2 * betSignedHalf b5 := by
            by_contra hle; push Not at hle
            have := (two_mul_le_iff_le_ediv _ _).mp hle; omega
          have hmax : max 1 (betScore b5 x) = 2 * betSignedHalf b5 - zAnc := by
            rw [hscore]; exact max_eq_right (by omega)
          refine ⟨hwB, ?_⟩
          simp [updateThresholds, hBr, hdep, hmax, zAnc]
    · have hdyn_eq : (updateCompressedThresholds j x st).dynamicCells dep dirs dir5 =
          st.dynamicCells dep dirs dir5 := by
        unfold updateCompressedThresholds; simp [hdep]
      suffices hL : ∀ (L : List DynamicCell), L = st.dynamicCells dep dirs dir5 →
          (∀ c ∈ L, 0 ≤ c.weight) ∧
          (∀ c ∈ L, ∀ z : Fin 5 → ℤ, c.dbm.Mem z →
            (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
            (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) ∧
          (∀ z : Fin 5 → ℤ,
            ((∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
             (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) →
            ∃! idx : Fin L.length, L[idx].dbm.Mem z) ∧
          (∀ c ∈ L, ∀ (B : Bettor N d D) (b5 : Bet N d),
            B.rule = ThresholdRule.dynamic dep b5 →
            (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
            (b5.coord, b5.sign) = dir5 →
            c.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
            w B = c.weight ∧
            (updateThresholds j x τ B : ℚ) = (match c.regime with
              | .constTau τ0 => (τ0 : ℚ)
              | .dynTau zAnc => 2 * (betSignedHalf b5 : ℚ) - (zAnc : ℚ))) by
        exact hL _ hdyn_eq
      rintro _ rfl
      refine ⟨hw, hbox, huniq, fun c hc B b5 hBr hBdirs hb5 hzm => ?_⟩
      have ⟨hwB, hτB⟩ := hmatch c hc B b5 hBr hBdirs hb5 hzm
      exact ⟨hwB, by cases hreg : c.regime <;> simpa [updateThresholds, hBr, hdep, hreg] using hτB⟩

/-! ### Round Payoff Splitting & Cell Intersection (`roundCompressedUpdate`) -/

/-- The 15 non-empty bitmasks of `Fin 4` (encoded as `1..15`). -/
private def nonEmptyMasks4 : List ℕ := List.range' 1 15

private theorem nonEmptyMasks4_getElem (k : ℕ) (hk : k < nonEmptyMasks4.length) :
    nonEmptyMasks4[k] = k + 1 := by
  have hk' : k < 15 := by simpa [nonEmptyMasks4] using hk
  interval_cases k <;> rfl

private theorem existsUnique_pair {α : Type*} {P : α → Prop} (a b : α)
    (hcov : P a ∨ P b) (hdisj : ¬(P a ∧ P b)) :
    ∃! idx : Fin ([a, b].length), P ([a, b][idx]) := by
  rcases hcov with ha | hb
  · refine ⟨⟨0, by simp⟩, ha, fun idx hidx => ?_⟩
    rcases idx with ⟨v, hv⟩; simp at hv
    interval_cases v
    · rfl
    · exact absurd ⟨ha, hidx⟩ hdisj
  · refine ⟨⟨1, by simp⟩, hb, fun idx hidx => ?_⟩
    rcases idx with ⟨v, hv⟩; simp at hv
    interval_cases v
    · exact absurd ⟨hidx, hb⟩ hdisj
    · rfl

private theorem existsUnique_triple {α : Type*} {P : α → Prop} (a b c : α)
    (hcov : P a ∨ P b ∨ P c)
    (hab : ¬(P a ∧ P b)) (hac : ¬(P a ∧ P c)) (hbc : ¬(P b ∧ P c)) :
    ∃! idx : Fin ([a, b, c].length), P ([a, b, c][idx]) := by
  rcases hcov with ha | hb | hc
  · refine ⟨⟨0, by simp⟩, ha, fun idx hidx => ?_⟩
    rcases idx with ⟨v, hv⟩; simp at hv
    interval_cases v
    · rfl
    · exact absurd ⟨ha, hidx⟩ hab
    · exact absurd ⟨ha, hidx⟩ hac
  · refine ⟨⟨1, by simp⟩, hb, fun idx hidx => ?_⟩
    rcases idx with ⟨v, hv⟩; simp at hv
    interval_cases v
    · exact absurd ⟨hidx, hb⟩ hab
    · rfl
    · exact absurd ⟨hb, hidx⟩ hbc
  · refine ⟨⟨2, by simp⟩, hc, fun idx hidx => ?_⟩
    rcases idx with ⟨v, hv⟩; simp at hv
    interval_cases v
    · exact absurd ⟨hidx, hc⟩ hac
    · exact absurd ⟨hidx, hc⟩ hbc
    · rfl

/-- Test whether `m : Fin 4` belongs to bitmask `mask : ℕ`. -/
private def inMask4 (mask : ℕ) (m : Fin 4) : Bool := (mask >>> m.val) % 2 == 1

/-- Canonical minimum element of a non-empty bitmask `mask ∈ {1, ..., 15}` (defaults to `0`). -/
private def minMask4 (mask : ℕ) : Fin 4 :=
  if inMask4 mask 0 then 0
  else if inMask4 mask 1 then 1
  else if inMask4 mask 2 then 2
  else 3

private theorem minMask4_mem {mask : ℕ} (h1 : 1 ≤ mask) (h2 : mask ≤ 15) :
    inMask4 mask (minMask4 mask) = true := by
  unfold minMask4 inMask4
  interval_cases mask <;> decide

/-- Bitmask of all `m : Fin 4` achieving `s m = max_r s r`. -/
private def argmaxMask4 (s : Fin 4 → ℤ) : ℕ :=
  let M := max (max (s 0) (s 1)) (max (s 2) (s 3))
  (if s 0 = M then 1 else 0) +
  (if s 1 = M then 2 else 0) +
  (if s 2 = M then 4 else 0) +
  (if s 3 = M then 8 else 0)

private theorem inMask4_argmaxMask4 (s : Fin 4 → ℤ) (m : Fin 4) :
    inMask4 (argmaxMask4 s) m = decide (s m = max (max (s 0) (s 1)) (max (s 2) (s 3))) := by
  set M := max (max (s 0) (s 1)) (max (s 2) (s 3))
  have h0 : (if s 0 = M then 1 else 0) = if decide (s 0 = M) then 1 else 0 := by simp
  have h1 : (if s 1 = M then 2 else 0) = if decide (s 1 = M) then 2 else 0 := by simp
  have h2 : (if s 2 = M then 4 else 0) = if decide (s 2 = M) then 4 else 0 := by simp
  have h3 : (if s 3 = M then 8 else 0) = if decide (s 3 = M) then 8 else 0 := by simp
  unfold argmaxMask4 inMask4
  change ((((if s 0 = M then 1 else 0) + (if s 1 = M then 2 else 0) +
            (if s 2 = M then 4 else 0) + (if s 3 = M then 8 else 0)) >>> m.val) % 2 == 1) =
         decide (s m = M)
  rw [h0, h1, h2, h3]
  rcases m with ⟨m, hm⟩
  interval_cases m
  · change ((((if decide (s 0 = M) then 1 else 0) + (if decide (s 1 = M) then 2 else 0) +
              (if decide (s 2 = M) then 4 else 0) + (if decide (s 3 = M) then 8 else 0)) >>> 0) % 2 == 1) =
           decide (s 0 = M)
    generalize decide (s 0 = M) = b0, decide (s 1 = M) = b1, decide (s 2 = M) = b2, decide (s 3 = M) = b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · change ((((if decide (s 0 = M) then 1 else 0) + (if decide (s 1 = M) then 2 else 0) +
              (if decide (s 2 = M) then 4 else 0) + (if decide (s 3 = M) then 8 else 0)) >>> 1) % 2 == 1) =
           decide (s 1 = M)
    generalize decide (s 0 = M) = b0, decide (s 1 = M) = b1, decide (s 2 = M) = b2, decide (s 3 = M) = b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · change ((((if decide (s 0 = M) then 1 else 0) + (if decide (s 1 = M) then 2 else 0) +
              (if decide (s 2 = M) then 4 else 0) + (if decide (s 3 = M) then 8 else 0)) >>> 2) % 2 == 1) =
           decide (s 2 = M)
    generalize decide (s 0 = M) = b0, decide (s 1 = M) = b1, decide (s 2 = M) = b2, decide (s 3 = M) = b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  · change ((((if decide (s 0 = M) then 1 else 0) + (if decide (s 1 = M) then 2 else 0) +
              (if decide (s 2 = M) then 4 else 0) + (if decide (s 3 = M) then 8 else 0)) >>> 3) % 2 == 1) =
           decide (s 3 = M)
    generalize decide (s 0 = M) = b0, decide (s 1 = M) = b1, decide (s 2 = M) = b2, decide (s 3 = M) = b3
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem argmaxMask4_mem_nonEmptyMasks4 (s : Fin 4 → ℤ) :
    argmaxMask4 s ∈ nonEmptyMasks4 := by
  set M := max (max (s 0) (s 1)) (max (s 2) (s 3))
  have hex : s 0 = M ∨ s 1 = M ∨ s 2 = M ∨ s 3 = M := by
    rcases max_choice (max (s 0) (s 1)) (max (s 2) (s 3)) with h | h
    · rcases max_choice (s 0) (s 1) with h1 | h1
      · left; exact h1.symm.trans h.symm
      · right; left; exact h1.symm.trans h.symm
    · rcases max_choice (s 2) (s 3) with h2 | h2
      · right; right; left; exact h2.symm.trans h.symm
      · right; right; right; exact h2.symm.trans h.symm
  unfold nonEmptyMasks4 argmaxMask4
  rw [List.mem_range']
  have hge1 : 1 ≤ (if s 0 = M then 1 else 0) + (if s 1 = M then 2 else 0) +
      (if s 2 = M then 4 else 0) + (if s 3 = M then 8 else 0) := by
    rcases hex with h | h | h | h <;> simp [h] <;> omega
  have hle15 : (if s 0 = M then 1 else 0) + (if s 1 = M then 2 else 0) +
      (if s 2 = M then 4 else 0) + (if s 3 = M then 8 else 0) ≤ 15 := by
    split_ifs <;> omega
  refine ⟨(if s 0 = M then 1 else 0) + (if s 1 = M then 2 else 0) +
         (if s 2 = M then 4 else 0) + (if s 3 = M then 8 else 0) - 1, by omega, ?_⟩
  dsimp only [M] at hge1 hle15 ⊢; omega

/-- Restrict a DBM (over `k ≥ 4` variables, using `emb : Fin 4 → Fin k`) to the subset where
`mask` is the exact argmax set of `s m = 2 * z (emb m) - c m`. Returns `none` if parity makes
ties impossible. -/
private def restrictArgmaxMask {k : ℕ} (emb : Fin 4 → Fin k) (c : Fin 4 → ℤ)
    (M : DBM k) (mask : ℕ) : Option (DBM k) :=
  let m0 := minMask4 mask
  (List.finRange 4).foldl (fun acc m =>
    acc.bind fun cur =>
      if m = m0 then some cur
      else if inMask4 mask m then
        let diff := c m - c m0
        if diff % 2 = 0 then
          some ((cur.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
        else none
      else
        some (cur.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2))) (some M)

private theorem mem_restrictArgmaxMask {k : ℕ} (emb : Fin 4 → Fin k) (c : Fin 4 → ℤ)
    (M : DBM k) (mask : ℕ) (hmask : mask ∈ nonEmptyMasks4) (z : Fin k → ℤ) :
    (match restrictArgmaxMask emb c M mask with
      | none => False
      | some M' => M'.Mem z) ↔
    (M.Mem z ∧ argmaxMask4 (fun m => 2 * z (emb m) - c m) = mask) := by
  set s : Fin 4 → ℤ := fun m => 2 * z (emb m) - c m
  set m0 := minMask4 mask
  have hm_bounds : 1 ≤ mask ∧ mask ≤ 15 := by
    unfold nonEmptyMasks4 at hmask; rw [List.mem_range'] at hmask; rcases hmask with ⟨t, ht, rfl⟩; omega
  have hm0_in : inMask4 mask m0 = true := minMask4_mem hm_bounds.1 hm_bounds.2
  have hfold : ∀ (l : List (Fin 4)) (acc : Option (DBM k)),
      (match l.foldl (fun cur m =>
        cur.bind fun curM =>
          if m = m0 then some curM
          else if inMask4 mask m then
            let diff := c m - c m0
            if diff % 2 = 0 then
              some ((curM.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
            else none
          else
            some (curM.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2))) acc with
        | none => False | some M' => M'.Mem z) ↔
      ((match acc with | none => False | some curM => curM.Mem z) ∧
       (∀ m ∈ l, (inMask4 mask m = true → s m = s m0) ∧ (inMask4 mask m = false → s m < s m0))) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons m ms ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : (match acc.bind fun curM =>
          if m = m0 then some curM
          else if inMask4 mask m then
            let diff := c m - c m0
            if diff % 2 = 0 then
              some ((curM.addDiff (emb m) (emb m0) (diff / 2)).addDiff (emb m0) (emb m) (-(diff / 2)))
            else none
          else
            some (curM.addDiff (emb m) (emb m0) ((c m - c m0 - 1) / 2)) with
          | none => False | some M' => M'.Mem z) ↔
          ((match acc with | none => False | some curM => curM.Mem z) ∧
           (inMask4 mask m = true → s m = s m0) ∧ (inMask4 mask m = false → s m < s m0)) := by
        cases acc with
        | none => simp
        | some curM =>
          simp only [Option.bind_some]
          by_cases heq : m = m0
          · subst heq; simp [hm0_in]
          · rw [if_neg heq]
            cases hin : inMask4 mask m with
            | true =>
              simp only [↓reduceIte, Bool.true_eq_false, IsEmpty.forall_iff, and_true, true_implies]
              by_cases hpar : (c m - c m0) % 2 = 0
              · rw [if_pos hpar]; dsimp only
                rw [dbm_mem_addDiff, dbm_mem_addDiff]
                constructor
                · intro ⟨⟨hm1, hle1⟩, hle2⟩; exact ⟨hm1, by dsimp only [s]; omega⟩
                · intro ⟨hm1, hseq⟩; refine ⟨⟨hm1, ?_⟩, ?_⟩ <;> (dsimp only [s] at hseq; omega)
              · rw [if_neg hpar]; simp only [false_iff, not_and]
                intro _ hseq; dsimp only [s] at hseq; omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and, true_implies]
              rw [dbm_mem_addDiff]
              constructor
              · intro ⟨hm1, hle⟩; exact ⟨hm1, by dsimp only [s]; omega⟩
              · intro ⟨hm1, hlt⟩; exact ⟨hm1, by dsimp only [s] at hlt; omega⟩
      rw [hstep]
      exact ⟨fun ⟨⟨ha, h1, h2⟩, h3⟩ => ⟨ha, fun r hr => hr.elim (fun h => h ▸ ⟨h1, h2⟩) (h3 r)⟩,
             fun ⟨ha, h⟩ => ⟨⟨ha, (h m (Or.inl rfl)).1, (h m (Or.inl rfl)).2⟩, fun r hr => h r (Or.inr hr)⟩⟩
  unfold restrictArgmaxMask; dsimp only
  rw [hfold (List.finRange 4) (some M)]
  constructor
  · intro ⟨hM, hall⟩
    refine ⟨hM, ?_⟩
    have hmax_eq : max (max (s 0) (s 1)) (max (s 2) (s 3)) = s m0 := by
      have hle : ∀ r : Fin 4, s r ≤ s m0 := fun r => by
        have hr := hall r (List.mem_finRange r)
        cases hin : inMask4 mask r
        · exact le_of_lt (hr.2 hin)
        · exact le_of_eq (hr.1 hin)
      apply le_antisymm
      · exact max_le (max_le (hle 0) (hle 1)) (max_le (hle 2) (hle 3))
      · have hle_all : ∀ r : Fin 4, s r ≤ max (max (s 0) (s 1)) (max (s 2) (s 3)) := fun r => by
          fin_cases r
          · exact le_trans (le_max_left _ _) (le_max_left _ _)
          · exact le_trans (le_max_right _ _) (le_max_left _ _)
          · exact le_trans (le_max_left _ _) (le_max_right _ _)
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
        exact hle_all m0
    have hbit : ∀ r : Fin 4, inMask4 (argmaxMask4 s) r = inMask4 mask r := fun r => by
      rw [inMask4_argmaxMask4, hmax_eq]
      have hr := hall r (List.mem_finRange r)
      cases hin : inMask4 mask r
      · exact decide_eq_false (ne_of_lt (hr.2 hin))
      · exact decide_eq_true (hr.1 hin)
    have ha_mem := argmaxMask4_mem_nonEmptyMasks4 s
    have ha_bounds : 1 ≤ argmaxMask4 s ∧ argmaxMask4 s ≤ 15 := by
      unfold nonEmptyMasks4 at ha_mem; rw [List.mem_range'] at ha_mem
      rcases ha_mem with ⟨t, ht, heq⟩; omega
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    unfold inMask4 at h0 h1 h2 h3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow,
      beq_iff_eq, beq_eq_beq] at h0 h1 h2 h3
    have h0' : argmaxMask4 s % 2 = mask % 2 := by
      have : (argmaxMask4 s % 2 = 1) ↔ (mask % 2 = 1) := by simpa using h0
      omega
    have h1' : (argmaxMask4 s / 2) % 2 = (mask / 2) % 2 := by
      have : ((argmaxMask4 s / 2) % 2 = 1) ↔ ((mask / 2) % 2 = 1) := by simpa using h1
      omega
    have h2' : (argmaxMask4 s / 4) % 2 = (mask / 4) % 2 := by
      have : ((argmaxMask4 s / 4) % 2 = 1) ↔ ((mask / 4) % 2 = 1) := by simpa using h2
      omega
    have h3' : (argmaxMask4 s / 8) % 2 = (mask / 8) % 2 := by
      have : ((argmaxMask4 s / 8) % 2 = 1) ↔ ((mask / 8) % 2 = 1) := by simpa using h3
      omega
    omega
  · intro ⟨hM, hmask_eq⟩
    refine ⟨hM, fun m _ => ?_⟩
    have hmax_m0 : s m0 = max (max (s 0) (s 1)) (max (s 2) (s 3)) := by
      have := inMask4_argmaxMask4 s m0
      rw [hmask_eq, hm0_in] at this
      exact of_decide_eq_true this.symm
    have hbm := inMask4_argmaxMask4 s m
    rw [hmask_eq] at hbm
    have hle_max : s m ≤ max (max (s 0) (s 1)) (max (s 2) (s 3)) := by
      fin_cases m
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · rw [ht] at hbm; have := of_decide_eq_true hbm.symm; omega
    · rw [hf] at hbm; have hne : s m ≠ max (max (s 0) (s 1)) (max (s 2) (s 3)) := by
        intro heq; rw [heq] at hbm; simp at hbm
      omega

/-- Check if all bets in `mask` agree with modified feedback `v'`. -/
private def maskAllAgree {d : ℕ} (dirs : Fin 4 → SignedCoord d) (v' : Fin d → Sign) (mask : ℕ) : Bool :=
  (List.finRange 4).all (fun m => !inMask4 mask m || decide (v' (dirs m).1 = (dirs m).2))

/-- Split a 4D `DefaultCell` into disjoint cells with updated weight `(1 - cFrac) * w * (1 + payoff / 16)`. -/
def splitDefaultByPayoff {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : DefaultCell) : List DefaultCell :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  nonEmptyMasks4.flatMap fun mask =>
    match restrictArgmaxMask id offs c.dbm mask with
    | none => []
    | some M =>
      let m0 := minMask4 mask
      let agree := maskAllAgree dirs v' mask
      let target := offs m0 + c.τ0
      -- Case 1: M > τ0  <==>  2*z_{m0} ≥ target + 1  <==>  z_{m0} ≥ target / 2 + 1
      let payGt : ℚ := if agree then 1 else -1
      let cellGt : DefaultCell :=
        { dbm := M.addLo m0 (target / 2 + 1),
          weight := (1 - cFrac) * c.weight * (1 + payGt / 16),
          τ0 := c.τ0 }
      -- Case 2: M = τ0  <==>  2*z_{m0} = target
      let payEq : ℚ := if agree then 0 else -1
      let cellEq : List DefaultCell :=
        if target % 2 = 0 then
          [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2),
             weight := (1 - cFrac) * c.weight * (1 + payEq / 16),
             τ0 := c.τ0 }]
        else []
      -- Case 3: M < τ0  <==>  2*z_{m0} ≤ target - 1  <==>  z_{m0} ≤ (target - 1) / 2
      let cellLt : DefaultCell :=
        { dbm := M.addHi m0 ((target - 1) / 2),
          weight := (1 - cFrac) * c.weight * (1 + 0 / 16),
          τ0 := c.τ0 }
      cellGt :: cellEq ++ [cellLt]

/-- Split a 5D `DynamicCell` into disjoint cells with updated weight `(1 - cFrac) * w * (1 + payoff / 16)`. -/
def splitDynamicByPayoff {d : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : DynamicCell) : List DynamicCell :=
  let offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  nonEmptyMasks4.flatMap fun mask =>
    match restrictArgmaxMask Fin.castSucc offs c.dbm mask with
    | none => []
    | some M =>
      let m0 := minMask4 mask
      let agree := maskAllAgree dirs v' mask
      let payGt : ℚ := if agree then 1 else -1
      let payEq : ℚ := if agree then 0 else -1
      match c.regime with
      | .constTau τ0 =>
        let target := offs m0 + τ0
        let cellGt : DynamicCell :=
          { dbm := M.addLo m0.castSucc (target / 2 + 1),
            weight := (1 - cFrac) * c.weight * (1 + payGt / 16),
            regime := c.regime }
        let cellEq : List DynamicCell :=
          if target % 2 = 0 then
            [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2),
               weight := (1 - cFrac) * c.weight * (1 + payEq / 16),
               regime := c.regime }]
          else []
        let cellLt : DynamicCell :=
          { dbm := M.addHi m0.castSucc ((target - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + 0 / 16),
            regime := c.regime }
        cellGt :: cellEq ++ [cellLt]
      | .dynTau zAnc =>
        -- M = 2*z_{m0} - offs m0, τ = 2*z_4 - zAnc
        -- M > τ <==> 2*(z_4 - z_{m0}) ≤ zAnc - offs m0 - 1 <==> z_4 - z_{m0} ≤ (zAnc - offs m0 - 1) / 2
        -- M = τ <==> 2*(z_{m0} - z_4) = offs m0 - zAnc
        -- M < τ <==> 2*(z_{m0} - z_4) ≤ offs m0 - zAnc - 1 <==> z_{m0} - z_4 ≤ (offs m0 - zAnc - 1) / 2
        let diff := offs m0 - zAnc
        let cellGt : DynamicCell :=
          { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + payGt / 16),
            regime := c.regime }
        let cellEq : List DynamicCell :=
          if diff % 2 = 0 then
            [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)),
               weight := (1 - cFrac) * c.weight * (1 + payEq / 16),
               regime := c.regime }]
          else []
        let cellLt : DynamicCell :=
          { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + 0 / 16),
            regime := c.regime }
        cellGt :: cellEq ++ [cellLt]

/-- Combine two lists of default cells by pairwise DBM intersection and weight addition,
keeping the threshold from the first list. -/
def addDefaultCellLists (L1 L2 : List DefaultCell) : List DefaultCell :=
  L1.flatMap fun c1 =>
    L2.map fun c2 =>
      { dbm := dbmInter c1.dbm c2.dbm, weight := c1.weight + c2.weight, τ0 := c1.τ0 }

/-- Combine two lists of dynamic cells by pairwise DBM intersection and weight addition,
keeping the threshold regime from the first list. -/
def addDynamicCellLists (L1 L2 : List DynamicCell) : List DynamicCell :=
  L1.flatMap fun c1 =>
    L2.map fun c2 =>
      { dbm := dbmInter c1.dbm c2.dbm, weight := c1.weight + c2.weight, regime := c1.regime }

/-- Exact compressed round wealth update representing `roundWealthUpdate τ x v' w wRet`. -/
def roundCompressedUpdate {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (st stRet : CompressedState N d D) : CompressedState N d D where
  defaultCells := fun dirs =>
    addDefaultCellLists
      ((st.defaultCells dirs).flatMap (splitDefaultByPayoff dirs x v'))
      (stRet.defaultCells dirs)
  dynamicCells := fun dep dirs dir5 =>
    addDynamicCellLists
      ((st.dynamicCells dep dirs dir5).flatMap (splitDynamicByPayoff dirs x v'))
      (stRet.dynamicCells dep dirs dir5)

private theorem weight_factor_nonneg (p : ℚ) (hp : -1 ≤ p) :
    0 ≤ (1 - cFrac) * (1 + p / 16) := by
  have h1 : (0 : ℚ) ≤ 1 - cFrac := by unfold cFrac; norm_num
  have h2 : (0 : ℚ) ≤ 1 + p / 16 := by linarith
  exact mul_nonneg h1 h2

private theorem maskAllAgree_iff {N d D : ℕ} (dirs : Fin 4 → SignedCoord d)
    (v' : Fin d → Sign) (B : Bettor N d D) (x : Fin d → ℕ)
    (hBdirs : ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) :
    maskAllAgree dirs v' (argmaxMask4 (fun m => 2 * betSignedHalf (B.bets m) - signValZ (dirs m).2 * (x (dirs m).1 : ℤ))) =
      decide (∀ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x → v' (B.bets k).coord = (B.bets k).sign) := by
  have hsc : ∀ m : Fin 4,
      2 * betSignedHalf (B.bets m) - signValZ (dirs m).2 * (x (dirs m).1 : ℤ) = betScore (B.bets m) x := by
    intro m
    rw [betScore_eq_signedHalf]
    have h1 : (B.bets m).coord = (dirs m).1 := congrArg Prod.fst (hBdirs m)
    have h2 : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
    rw [h1, h2]
  simp_rw [hsc]
  have hM : max (max (betScore (B.bets 0) x) (betScore (B.bets 1) x))
      (max (betScore (B.bets 2) x) (betScore (B.bets 3) x)) = bettorMaxScore B x := rfl
  unfold maskAllAgree
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
    inMask4_argmaxMask4, hM, decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · intro h k hk
    have hk' := h k
    rcases hk' with hne | hag
    · exact absurd hk hne
    · have h1 : (B.bets k).coord = (dirs k).1 := congrArg Prod.fst (hBdirs k)
      have h2 : (B.bets k).sign = (dirs k).2 := congrArg Prod.snd (hBdirs k)
      rwa [h1, h2]
  · intro h k
    by_cases hk : betScore (B.bets k) x = bettorMaxScore B x
    · right
      have h1 : (B.bets k).coord = (dirs k).1 := congrArg Prod.fst (hBdirs k)
      have h2 : (B.bets k).sign = (dirs k).2 := congrArg Prod.snd (hBdirs k)
      rw [← h1, ← h2]; exact h k hk
    · left; exact hk

/-- Helper: `splitDefaultByPayoff` partitions `c.dbm` cleanly with exact updated weights. -/
private theorem splitDefaultByPayoff_spec {N d D : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : DefaultCell) (hcw : 0 ≤ c.weight) :
    (∀ c' ∈ splitDefaultByPayoff dirs x v' c, 0 ≤ c'.weight) ∧
    (∀ c' ∈ splitDefaultByPayoff dirs x v' c, ∀ z, c'.dbm.Mem z → c.dbm.Mem z) ∧
    (∀ z, c.dbm.Mem z → ∃! idx : Fin (splitDefaultByPayoff dirs x v' c).length,
      ((splitDefaultByPayoff dirs x v' c)[idx]).dbm.Mem z) ∧
    (∀ c' ∈ splitDefaultByPayoff dirs x v' c, ∀ B : Bettor N d D,
      (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
      c'.dbm.Mem (fun m => betSignedHalf (B.bets m)) →
      c'.weight = (1 - cFrac) * c.weight * (1 + (bettorPayoff B c.τ0 x v' : ℚ) / 16) ∧
      c'.τ0 = c.τ0) := by
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  set stepFn : ℕ → List DefaultCell := fun mask =>
    match restrictArgmaxMask id offs c.dbm mask with
    | none => []
    | some M =>
      let m0 := minMask4 mask
      let agree := maskAllAgree dirs v' mask
      let target := offs m0 + c.τ0
      let payGt : ℚ := if agree then 1 else -1
      let cellGt : DefaultCell :=
        { dbm := M.addLo m0 (target / 2 + 1),
          weight := (1 - cFrac) * c.weight * (1 + payGt / 16), τ0 := c.τ0 }
      let payEq : ℚ := if agree then 0 else -1
      let cellEq : List DefaultCell :=
        if target % 2 = 0 then
          [{ dbm := (M.addLo m0 (target / 2)).addHi m0 (target / 2),
             weight := (1 - cFrac) * c.weight * (1 + payEq / 16), τ0 := c.τ0 }]
        else []
      let cellLt : DefaultCell :=
        { dbm := M.addHi m0 ((target - 1) / 2),
          weight := (1 - cFrac) * c.weight * (1 + 0 / 16), τ0 := c.τ0 }
      cellGt :: cellEq ++ [cellLt]
  change (∀ c' ∈ nonEmptyMasks4.flatMap stepFn, 0 ≤ c'.weight) ∧
    (∀ c' ∈ nonEmptyMasks4.flatMap stepFn, ∀ z : Fin 4 → ℤ, c'.dbm.Mem z → c.dbm.Mem z) ∧
    (∀ z : Fin 4 → ℤ, c.dbm.Mem z → ∃! idx : Fin (nonEmptyMasks4.flatMap stepFn).length,
      (nonEmptyMasks4.flatMap stepFn)[idx].dbm.Mem z) ∧
    (∀ c' ∈ nonEmptyMasks4.flatMap stepFn, ∀ (B : Bettor N d D),
      (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
      c'.dbm.Mem (fun m => betSignedHalf (B.bets m)) →
      c'.weight = (1 - cFrac) * c.weight * (1 + (bettorPayoff B c.τ0 x v' : ℚ) / 16) ∧
      c'.τ0 = c.τ0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c' hc'
    rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, _, hc_in⟩
    dsimp only [stepFn] at hc_in
    cases hres : restrictArgmaxMask id offs c.dbm mask with
    | none => rw [hres] at hc_in; simp at hc_in
    | some M =>
      rw [hres] at hc_in
      dsimp only at hc_in
      have hnn : ∀ p : ℚ, -1 ≤ p → 0 ≤ (1 - cFrac) * c.weight * (1 + p / 16) := fun p hp => by
        have := weight_factor_nonneg p hp; nlinarith
      by_cases hpar : (offs (minMask4 mask) + c.τ0) % 2 = 0
      · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with (rfl | rfl) | rfl
        · apply hnn; split_ifs <;> norm_num
        · apply hnn; split_ifs <;> norm_num
        · apply hnn; norm_num
      · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with rfl | rfl
        · apply hnn; split_ifs <;> norm_num
        · apply hnn; norm_num
  · intro c' hc' z hz
    rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
    dsimp only [stepFn] at hc_in
    cases hres : restrictArgmaxMask id offs c.dbm mask with
    | none => rw [hres] at hc_in; simp at hc_in
    | some M =>
      rw [hres] at hc_in; dsimp only at hc_in
      have hM : M.Mem z := by
        by_cases hpar : (offs (minMask4 mask) + c.τ0) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · exact ((dbm_mem_addLo _ _ _ _).mp hz).1
          · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hz).1).1
          · exact ((dbm_mem_addHi _ _ _ _).mp hz).1
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · exact ((dbm_mem_addLo _ _ _ _).mp hz).1
          · exact ((dbm_mem_addHi _ _ _ _).mp hz).1
      have hiff := mem_restrictArgmaxMask id offs c.dbm mask hmask z
      rw [hres] at hiff
      exact (hiff.mp hM).1
  · intro z hz
    set mask0 := argmaxMask4 (fun m => 2 * z m - offs m)
    have hmask0_mem : mask0 ∈ nonEmptyMasks4 := argmaxMask4_mem_nonEmptyMasks4 _
    obtain ⟨i0, hi0, hi0_eq⟩ := List.getElem_of_mem hmask0_mem
    have hres0 : ∃ M0, restrictArgmaxMask id offs c.dbm mask0 = some M0 ∧ M0.Mem z := by
      have hiff := mem_restrictArgmaxMask id offs c.dbm mask0 hmask0_mem z
      cases h : restrictArgmaxMask id offs c.dbm mask0 with
      | none => rw [h] at hiff; exact absurd (hiff.mpr ⟨hz, rfl⟩) id
      | some M0 => rw [h] at hiff; exact ⟨M0, rfl, hiff.mpr ⟨hz, rfl⟩⟩
    obtain ⟨M0, hM0_eq, hM0_mem⟩ := hres0
    apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) nonEmptyMasks4 stepFn
    · refine ⟨⟨i0, hi0⟩, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
      · dsimp only [stepFn]; simp only [Fin.getElem_fin, hi0_eq, hM0_eq]
        by_cases hgt : (offs (minMask4 mask0) + c.τ0) / 2 + 1 ≤ z (minMask4 mask0)
        · exact ⟨_, List.mem_cons_self .., (dbm_mem_addLo _ _ _ _).mpr ⟨hM0_mem, hgt⟩⟩
        · by_cases hlt : z (minMask4 mask0) ≤ (offs (minMask4 mask0) + c.τ0 - 1) / 2
          · exact ⟨{ dbm := M0.addHi (minMask4 mask0) ((offs (minMask4 mask0) + c.τ0 - 1) / 2),
                     weight := (1 - cFrac) * c.weight * (1 + 0 / 16), τ0 := c.τ0 },
                   by simp, (dbm_mem_addHi _ _ _ _).mpr ⟨hM0_mem, hlt⟩⟩
          · have hpar : (offs (minMask4 mask0) + c.τ0) % 2 = 0 := by omega
            exact ⟨{ dbm := (M0.addLo (minMask4 mask0) ((offs (minMask4 mask0) + c.τ0) / 2)).addHi (minMask4 mask0) ((offs (minMask4 mask0) + c.τ0) / 2),
                     weight := (1 - cFrac) * c.weight * (1 + (if maskAllAgree dirs v' mask0 then (0 : ℚ) else -1) / 16), τ0 := c.τ0 },
                   by simp [hpar], (dbm_mem_addHi _ _ _ _).mpr ⟨(dbm_mem_addLo _ _ _ _).mpr ⟨hM0_mem, by omega⟩, by omega⟩⟩
      · dsimp only [stepFn] at hb
        have hmi_mem : nonEmptyMasks4[i] ∈ nonEmptyMasks4 := List.getElem_mem i.isLt
        cases hr : restrictArgmaxMask id offs c.dbm nonEmptyMasks4[i] with
        | none => rw [hr] at hb; simp at hb
        | some Mi =>
          rw [hr] at hb; dsimp only at hb
          have hMi : Mi.Mem z := by
            by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) + c.τ0) % 2 = 0
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with (rfl | rfl) | rfl
              · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hbm).1).1
              · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
          have hiff := mem_restrictArgmaxMask id offs c.dbm nonEmptyMasks4[i] hmi_mem z
          rw [hr] at hiff
          have hmeq : nonEmptyMasks4[i] = mask0 := (hiff.mp hMi).2.symm
          have hval : nonEmptyMasks4[i] = i.val + 1 := nonEmptyMasks4_getElem i.val i.isLt
          have hval0 : nonEmptyMasks4[i0] = i0 + 1 := nonEmptyMasks4_getElem i0 hi0
          have hveq : i.val + 1 = i0 + 1 := hval.symm.trans (hmeq.trans (hi0_eq.symm.trans hval0)); exact Fin.ext (Nat.succ.inj hveq)
    · intro i ⟨b, hb, hbm⟩
      dsimp only [stepFn] at hb
      cases hr : restrictArgmaxMask id offs c.dbm nonEmptyMasks4[i] with
      | none => rw [hr] at hb; simp at hb
      | some Mi =>
        rw [hr] at hb; dsimp only at hb
        have hMi : Mi.Mem z := by
          by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) + c.τ0) % 2 = 0
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
            rcases hb with (rfl | rfl) | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
            · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hbm).1).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
        set m0 := minMask4 nonEmptyMasks4[i]
        set target := offs m0 + c.τ0
        set agree := maskAllAgree dirs v' nonEmptyMasks4[i]
        by_cases hpar : target % 2 = 0
        · have hstep : stepFn nonEmptyMasks4[i] =
              [ { dbm := Mi.addLo m0 (target / 2 + 1),
                  weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), τ0 := c.τ0 },
                { dbm := (Mi.addLo m0 (target / 2)).addHi m0 (target / 2),
                  weight := (1 - cFrac) * c.weight * (1 + (if agree then (0 : ℚ) else -1) / 16), τ0 := c.τ0 },
                { dbm := Mi.addHi m0 ((target - 1) / 2),
                  weight := (1 - cFrac) * c.weight * (1 + 0 / 16), τ0 := c.τ0 } ] := by
            dsimp only [stepFn]; rw [hr]; simp only [m0, target, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
          apply existsUnique_of_eq (P := fun c : DefaultCell => c.dbm.Mem z) hstep
          apply existsUnique_triple (P := fun c : DefaultCell => c.dbm.Mem z)
          · by_cases hgt : target / 2 + 1 ≤ z m0
            · exact Or.inl ((dbm_mem_addLo _ _ _ _).mpr ⟨hMi, hgt⟩)
            · by_cases heq : z m0 = target / 2
              · exact Or.inr (Or.inl ((dbm_mem_addHi _ _ _ _).mpr ⟨(dbm_mem_addLo _ _ _ _).mpr ⟨hMi, by omega⟩, by omega⟩))
              · exact Or.inr (Or.inr ((dbm_mem_addHi _ _ _ _).mpr ⟨hMi, by omega⟩))
          · rintro ⟨ha, hb⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hb).2; omega
          · rintro ⟨ha, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
          · rintro ⟨hb, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hb).1).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
        · have hstep : stepFn nonEmptyMasks4[i] =
              [ { dbm := Mi.addLo m0 (target / 2 + 1),
                  weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), τ0 := c.τ0 },
                { dbm := Mi.addHi m0 ((target - 1) / 2),
                  weight := (1 - cFrac) * c.weight * (1 + 0 / 16), τ0 := c.τ0 } ] := by
            dsimp only [stepFn]; rw [hr]; simp only [m0, target, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
          apply existsUnique_of_eq (P := fun c : DefaultCell => c.dbm.Mem z) hstep
          apply existsUnique_pair (P := fun c : DefaultCell => c.dbm.Mem z)
          · by_cases hgt : target / 2 + 1 ≤ z m0
            · exact Or.inl ((dbm_mem_addLo _ _ _ _).mpr ⟨hMi, hgt⟩)
            · exact Or.inr ((dbm_mem_addHi _ _ _ _).mpr ⟨hMi, by omega⟩)
          · rintro ⟨ha, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
  · intro c' hc' B hBdirs hzm
    rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
    dsimp only [stepFn] at hc_in
    cases hres : restrictArgmaxMask id offs c.dbm mask with
    | none => rw [hres] at hc_in; simp at hc_in
    | some M =>
      rw [hres] at hc_in; dsimp only at hc_in
      set z : Fin 4 → ℤ := fun m => betSignedHalf (B.bets m)
      have hsc : ∀ m : Fin 4, 2 * z m - offs m = betScore (B.bets m) x := fun m => by
        rw [betScore_eq_signedHalf]
        have h1 : (B.bets m).coord = (dirs m).1 := congrArg Prod.fst (hBdirs m)
        have h2 : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
        simp only [z, offs, h1, h2]
      have hM : M.Mem z := by
        by_cases hpar : (offs (minMask4 mask) + c.τ0) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · exact ((dbm_mem_addLo _ _ _ _).mp hzm).1
          · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hzm).1).1
          · exact ((dbm_mem_addHi _ _ _ _).mp hzm).1
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · exact ((dbm_mem_addLo _ _ _ _).mp hzm).1
          · exact ((dbm_mem_addHi _ _ _ _).mp hzm).1
      have hiff := mem_restrictArgmaxMask id offs c.dbm mask hmask z
      rw [hres] at hiff
      have hmask_eq : argmaxMask4 (fun m => 2 * z m - offs m) = mask := (hiff.mp hM).2
      have hm_bounds : 1 ≤ mask ∧ mask ≤ 15 := by
        unfold nonEmptyMasks4 at hmask; rw [List.mem_range'] at hmask; rcases hmask with ⟨t, ht, rfl⟩; omega
      set m0 := minMask4 mask
      have hm0_in : inMask4 mask m0 = true := minMask4_mem hm_bounds.1 hm_bounds.2
      have hmax_m0 : bettorMaxScore B x = 2 * z m0 - offs m0 := by
        have h1 := inMask4_argmaxMask4 (fun m => 2 * z m - offs m) m0
        rw [hmask_eq, hm0_in] at h1
        have h2 := of_decide_eq_true h1.symm
        simp_rw [hsc] at h2
        unfold bettorMaxScore; rw [← h2]; exact (hsc m0).symm
      have hag : maskAllAgree dirs v' mask =
          decide (∀ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x → v' (B.bets k).coord = (B.bets k).sign) := by
        rw [← hmask_eq]; exact maskAllAgree_iff dirs v' B x hBdirs
      by_cases hpar : (offs m0 + c.τ0) % 2 = 0
      · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with (rfl | rfl) | rfl
        · have hge := ((dbm_mem_addLo _ _ _ _).mp hzm).2
          have hgt : bettorMaxScore B x > c.τ0 := by omega
          refine ⟨?_, rfl⟩
          unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
          cases maskAllAgree dirs v' mask <;> simp
        · have hge := ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hzm).1).2
          have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
          have heq : bettorMaxScore B x = c.τ0 := by omega
          have hnotgt : ¬(bettorMaxScore B x > c.τ0) := by omega
          refine ⟨?_, rfl⟩
          unfold bettorPayoff; dsimp only; rw [← hag, if_neg hnotgt, if_pos heq]
          cases maskAllAgree dirs v' mask <;> simp
        · have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
          have hlt : bettorMaxScore B x < c.τ0 := by omega
          refine ⟨?_, rfl⟩
          unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp
      · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
        rcases hc_in with rfl | rfl
        · have hge := ((dbm_mem_addLo _ _ _ _).mp hzm).2
          have hgt : bettorMaxScore B x > c.τ0 := by omega
          refine ⟨?_, rfl⟩
          unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
          cases maskAllAgree dirs v' mask <;> simp
        · have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
          have hlt : bettorMaxScore B x < c.τ0 := by omega
          refine ⟨?_, rfl⟩
          unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp

/-- Helper: `splitDynamicByPayoff` partitions `c.dbm` cleanly with exact updated weights. -/
private theorem splitDynamicByPayoff_spec {N d D : ℕ} (dirs : Fin 4 → SignedCoord d)
    (x : Fin d → ℕ) (v' : Fin d → Sign) (c : DynamicCell) (hcw : 0 ≤ c.weight) :
    (∀ c' ∈ splitDynamicByPayoff dirs x v' c, 0 ≤ c'.weight) ∧
    (∀ c' ∈ splitDynamicByPayoff dirs x v' c, ∀ z, c'.dbm.Mem z → c.dbm.Mem z) ∧
    (∀ z, c.dbm.Mem z → ∃! idx : Fin (splitDynamicByPayoff dirs x v' c).length,
      ((splitDynamicByPayoff dirs x v' c)[idx]).dbm.Mem z) ∧
    (∀ c' ∈ splitDynamicByPayoff dirs x v' c, ∀ (B : Bettor N d D) (b5 : Bet N d) (τB : ℤ),
      (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
      (τB : ℚ) = (match c.regime with
        | .constTau τ0 => (τ0 : ℚ)
        | .dynTau zAnc => 2 * (betSignedHalf b5 : ℚ) - (zAnc : ℚ)) →
      c'.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
      c'.weight = (1 - cFrac) * c.weight * (1 + (bettorPayoff B τB x v' : ℚ) / 16) ∧
      c'.regime = c.regime) := by
  set offs : Fin 4 → ℤ := fun m => signValZ (dirs m).2 * (x (dirs m).1 : ℤ)
  have hnn : ∀ p : ℚ, -1 ≤ p → 0 ≤ (1 - cFrac) * c.weight * (1 + p / 16) := fun p hp => by
    have := weight_factor_nonneg p hp; nlinarith
  cases hreg : c.regime with
  | constTau τ0 =>
    set stepFn : ℕ → List DynamicCell := fun mask =>
      match restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => []
      | some M =>
        let m0 := minMask4 mask
        let agree := maskAllAgree dirs v' mask
        let target := offs m0 + τ0
        let payGt : ℚ := if agree then 1 else -1
        let cellGt : DynamicCell :=
          { dbm := M.addLo m0.castSucc (target / 2 + 1),
            weight := (1 - cFrac) * c.weight * (1 + payGt / 16), regime := .constTau τ0 }
        let payEq : ℚ := if agree then 0 else -1
        let cellEq : List DynamicCell :=
          if target % 2 = 0 then
            [{ dbm := (M.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2),
               weight := (1 - cFrac) * c.weight * (1 + payEq / 16), regime := .constTau τ0 }]
          else []
        let cellLt : DynamicCell :=
          { dbm := M.addHi m0.castSucc ((target - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .constTau τ0 }
        cellGt :: cellEq ++ [cellLt]
    have hdef : splitDynamicByPayoff dirs x v' c = nonEmptyMasks4.flatMap stepFn := by
      unfold splitDynamicByPayoff; simp only [hreg]; rfl
    suffices hgoal : ∀ (L : List DynamicCell), L = nonEmptyMasks4.flatMap stepFn →
        (∀ c' ∈ L, 0 ≤ c'.weight) ∧
        (∀ c' ∈ L, ∀ z : Fin 5 → ℤ, c'.dbm.Mem z → c.dbm.Mem z) ∧
        (∀ z : Fin 5 → ℤ, c.dbm.Mem z → ∃! idx : Fin L.length, L[idx].dbm.Mem z) ∧
        (∀ c' ∈ L, ∀ (B : Bettor N d D) (b5 : Bet N d) (τB : ℤ),
          (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
          (τB : ℚ) = (τ0 : ℚ) →
          c'.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
          c'.weight = (1 - cFrac) * c.weight * (1 + (bettorPayoff B τB x v' : ℚ) / 16) ∧
          c'.regime = .constTau τ0) by
      exact hgoal _ hdef
    rintro _ rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c' hc'
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, _, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        by_cases hpar : (offs (minMask4 mask) + τ0) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; norm_num
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; norm_num
    · intro c' hc' z hz
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        have hM : M.Mem z := by
          by_cases hpar : (offs (minMask4 mask) + τ0) % 2 = 0
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with (rfl | rfl) | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hz).1
            · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hz).1).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hz).1
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with rfl | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hz).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hz).1
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask hmask z
        rw [hres] at hiff; exact (hiff.mp hM).1
    · intro z hz
      set mask0 := argmaxMask4 (fun m => 2 * z m.castSucc - offs m)
      have hmask0_mem : mask0 ∈ nonEmptyMasks4 := argmaxMask4_mem_nonEmptyMasks4 _
      obtain ⟨i0, hi0, hi0_eq⟩ := List.getElem_of_mem hmask0_mem
      have hres0 : ∃ M0, restrictArgmaxMask Fin.castSucc offs c.dbm mask0 = some M0 ∧ M0.Mem z := by
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask0 hmask0_mem z
        cases h : restrictArgmaxMask Fin.castSucc offs c.dbm mask0 with
        | none => rw [h] at hiff; exact absurd (hiff.mpr ⟨hz, rfl⟩) id
        | some M0 => rw [h] at hiff; exact ⟨M0, rfl, hiff.mpr ⟨hz, rfl⟩⟩
      obtain ⟨M0, hM0_eq, hM0_mem⟩ := hres0
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) nonEmptyMasks4 stepFn
      · refine ⟨⟨i0, hi0⟩, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
        · dsimp only [stepFn]; simp only [Fin.getElem_fin, hi0_eq, hM0_eq]
          by_cases hgt : (offs (minMask4 mask0) + τ0) / 2 + 1 ≤ z (minMask4 mask0).castSucc
          · exact ⟨_, List.mem_cons_self .., (dbm_mem_addLo _ _ _ _).mpr ⟨hM0_mem, hgt⟩⟩
          · by_cases hlt : z (minMask4 mask0).castSucc ≤ (offs (minMask4 mask0) + τ0 - 1) / 2
            · exact ⟨{ dbm := M0.addHi (minMask4 mask0).castSucc ((offs (minMask4 mask0) + τ0 - 1) / 2),
                       weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .constTau τ0 },
                     by simp, (dbm_mem_addHi _ _ _ _).mpr ⟨hM0_mem, hlt⟩⟩
            · have hpar : (offs (minMask4 mask0) + τ0) % 2 = 0 := by omega
              exact ⟨{ dbm := (M0.addLo (minMask4 mask0).castSucc ((offs (minMask4 mask0) + τ0) / 2)).addHi (minMask4 mask0).castSucc ((offs (minMask4 mask0) + τ0) / 2),
                       weight := (1 - cFrac) * c.weight * (1 + (if maskAllAgree dirs v' mask0 then (0 : ℚ) else -1) / 16), regime := .constTau τ0 },
                     by simp [hpar], (dbm_mem_addHi _ _ _ _).mpr ⟨(dbm_mem_addLo _ _ _ _).mpr ⟨hM0_mem, by omega⟩, by omega⟩⟩
        · dsimp only [stepFn] at hb
          have hmi_mem : nonEmptyMasks4[i] ∈ nonEmptyMasks4 := List.getElem_mem i.isLt
          cases hr : restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] with
          | none => rw [hr] at hb; simp at hb
          | some Mi =>
            rw [hr] at hb; dsimp only at hb
            have hMi : Mi.Mem z := by
              by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) + τ0) % 2 = 0
              · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                rcases hb with (rfl | rfl) | rfl
                · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
                · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hbm).1).1
                · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
              · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
                · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
            have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] hmi_mem z
            rw [hr] at hiff
            have hmeq : nonEmptyMasks4[i] = mask0 := (hiff.mp hMi).2.symm
            have hval : nonEmptyMasks4[i] = i.val + 1 := nonEmptyMasks4_getElem i.val i.isLt
            have hval0 : nonEmptyMasks4[i0] = i0 + 1 := nonEmptyMasks4_getElem i0 hi0
            have hveq : i.val + 1 = i0 + 1 := hval.symm.trans (hmeq.trans (hi0_eq.symm.trans hval0)); exact Fin.ext (Nat.succ.inj hveq)
      · intro i ⟨b, hb, hbm⟩
        dsimp only [stepFn] at hb
        cases hr : restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] with
        | none => rw [hr] at hb; simp at hb
        | some Mi =>
          rw [hr] at hb; dsimp only at hb
          have hMi : Mi.Mem z := by
            by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) + τ0) % 2 = 0
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with (rfl | rfl) | rfl
              · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hbm).1).1
              · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact ((dbm_mem_addLo _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addHi _ _ _ _).mp hbm).1
          set m0 := minMask4 nonEmptyMasks4[i]
          set target := offs m0 + τ0
          set agree := maskAllAgree dirs v' nonEmptyMasks4[i]
          by_cases hpar : target % 2 = 0
          · have hstep : stepFn nonEmptyMasks4[i] =
                [ { dbm := Mi.addLo m0.castSucc (target / 2 + 1),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), regime := .constTau τ0 },
                  { dbm := (Mi.addLo m0.castSucc (target / 2)).addHi m0.castSucc (target / 2),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (0 : ℚ) else -1) / 16), regime := .constTau τ0 },
                  { dbm := Mi.addHi m0.castSucc ((target - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .constTau τ0 } ] := by
              dsimp only [stepFn]; rw [hr]; simp only [m0, target, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
            apply existsUnique_of_eq (P := fun c : DynamicCell => c.dbm.Mem z) hstep
            apply existsUnique_triple (P := fun c : DynamicCell => c.dbm.Mem z)
            · by_cases hgt : target / 2 + 1 ≤ z m0.castSucc
              · exact Or.inl ((dbm_mem_addLo _ _ _ _).mpr ⟨hMi, hgt⟩)
              · by_cases heq : z m0.castSucc = target / 2
                · exact Or.inr (Or.inl ((dbm_mem_addHi _ _ _ _).mpr ⟨(dbm_mem_addLo _ _ _ _).mpr ⟨hMi, by omega⟩, by omega⟩))
                · exact Or.inr (Or.inr ((dbm_mem_addHi _ _ _ _).mpr ⟨hMi, by omega⟩))
            · rintro ⟨ha, hb⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hb).2; omega
            · rintro ⟨ha, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
            · rintro ⟨hb, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hb).1).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
          · have hstep : stepFn nonEmptyMasks4[i] =
                [ { dbm := Mi.addLo m0.castSucc (target / 2 + 1),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), regime := .constTau τ0 },
                  { dbm := Mi.addHi m0.castSucc ((target - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .constTau τ0 } ] := by
              dsimp only [stepFn]; rw [hr]; simp only [m0, target, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
            apply existsUnique_of_eq (P := fun c : DynamicCell => c.dbm.Mem z) hstep
            apply existsUnique_pair (P := fun c : DynamicCell => c.dbm.Mem z)
            · by_cases hgt : target / 2 + 1 ≤ z m0.castSucc
              · exact Or.inl ((dbm_mem_addLo _ _ _ _).mpr ⟨hMi, hgt⟩)
              · exact Or.inr ((dbm_mem_addHi _ _ _ _).mpr ⟨hMi, by omega⟩)
            · rintro ⟨ha, hc⟩; have := ((dbm_mem_addLo _ _ _ _).mp ha).2; have := ((dbm_mem_addHi _ _ _ _).mp hc).2; omega
    · intro c' hc' B b5 τB hBdirs hτB hzm
      have hτB_eq : τB = τ0 := by exact_mod_cast hτB
      rw [hτB_eq]
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        set z : Fin 5 → ℤ := Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)
        have hsc : ∀ m : Fin 4, 2 * z m.castSucc - offs m = betScore (B.bets m) x := fun m => by
          rw [betScore_eq_signedHalf]
          have h1 : (B.bets m).coord = (dirs m).1 := congrArg Prod.fst (hBdirs m)
          have h2 : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
          simp only [z, Fin.snoc_castSucc, offs, h1, h2]
        have hM : M.Mem z := by
          by_cases hpar : (offs (minMask4 mask) + τ0) % 2 = 0
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with (rfl | rfl) | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hzm).1
            · exact ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hzm).1).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hzm).1
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with rfl | rfl
            · exact ((dbm_mem_addLo _ _ _ _).mp hzm).1
            · exact ((dbm_mem_addHi _ _ _ _).mp hzm).1
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask hmask z
        rw [hres] at hiff
        have hmask_eq : argmaxMask4 (fun m => 2 * z m.castSucc - offs m) = mask := (hiff.mp hM).2
        have hm_bounds : 1 ≤ mask ∧ mask ≤ 15 := by
          unfold nonEmptyMasks4 at hmask; rw [List.mem_range'] at hmask; rcases hmask with ⟨t, ht, rfl⟩; omega
        set m0 := minMask4 mask
        have hm0_in : inMask4 mask m0 = true := minMask4_mem hm_bounds.1 hm_bounds.2
        have hmax_m0 : bettorMaxScore B x = 2 * z m0.castSucc - offs m0 := by
          have h1 := inMask4_argmaxMask4 (fun m => 2 * z m.castSucc - offs m) m0
          rw [hmask_eq, hm0_in] at h1
          have h2 := of_decide_eq_true h1.symm
          simp_rw [hsc] at h2
          unfold bettorMaxScore; rw [← h2]; exact (hsc m0).symm
        have hag : maskAllAgree dirs v' mask =
            decide (∀ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x → v' (B.bets k).coord = (B.bets k).sign) := by
          rw [← hmask_eq]
          have : (fun m => 2 * z m.castSucc - offs m) =
              (fun m => 2 * betSignedHalf (B.bets m) - signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) := by
            funext m; simp [z, offs, Fin.snoc_castSucc]
          rw [this]; exact maskAllAgree_iff dirs v' B x hBdirs
        by_cases hpar : (offs m0 + τ0) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · have hge := ((dbm_mem_addLo _ _ _ _).mp hzm).2
            have hgt : bettorMaxScore B x > τ0 := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
            cases maskAllAgree dirs v' mask <;> simp
          · have hge := ((dbm_mem_addLo _ _ _ _).mp ((dbm_mem_addHi _ _ _ _).mp hzm).1).2
            have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
            have heq : bettorMaxScore B x = τ0 := by omega
            have hnotgt : ¬(bettorMaxScore B x > τ0) := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_neg hnotgt, if_pos heq]
            cases maskAllAgree dirs v' mask <;> simp
          · have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
            have hlt : bettorMaxScore B x < τ0 := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · have hge := ((dbm_mem_addLo _ _ _ _).mp hzm).2
            have hgt : bettorMaxScore B x > τ0 := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
            cases maskAllAgree dirs v' mask <;> simp
          · have hle := ((dbm_mem_addHi _ _ _ _).mp hzm).2
            have hlt : bettorMaxScore B x < τ0 := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp
  | dynTau zAnc =>
    set stepFn : ℕ → List DynamicCell := fun mask =>
      match restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => []
      | some M =>
        let m0 := minMask4 mask
        let agree := maskAllAgree dirs v' mask
        let payGt : ℚ := if agree then 1 else -1
        let payEq : ℚ := if agree then 0 else -1
        let diff := offs m0 - zAnc
        let cellGt : DynamicCell :=
          { dbm := M.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + payGt / 16), regime := .dynTau zAnc }
        let cellEq : List DynamicCell :=
          if diff % 2 = 0 then
            [{ dbm := (M.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)),
               weight := (1 - cFrac) * c.weight * (1 + payEq / 16), regime := .dynTau zAnc }]
          else []
        let cellLt : DynamicCell :=
          { dbm := M.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2),
            weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .dynTau zAnc }
        cellGt :: cellEq ++ [cellLt]
    have hdef : splitDynamicByPayoff dirs x v' c = nonEmptyMasks4.flatMap stepFn := by
      unfold splitDynamicByPayoff; simp only [hreg]; rfl
    suffices hgoal : ∀ (L : List DynamicCell), L = nonEmptyMasks4.flatMap stepFn →
        (∀ c' ∈ L, 0 ≤ c'.weight) ∧
        (∀ c' ∈ L, ∀ z : Fin 5 → ℤ, c'.dbm.Mem z → c.dbm.Mem z) ∧
        (∀ z : Fin 5 → ℤ, c.dbm.Mem z → ∃! idx : Fin L.length, L[idx].dbm.Mem z) ∧
        (∀ c' ∈ L, ∀ (B : Bettor N d D) (b5 : Bet N d) (τB : ℤ),
          (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
          (τB : ℚ) = 2 * (betSignedHalf b5 : ℚ) - (zAnc : ℚ) →
          c'.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
          c'.weight = (1 - cFrac) * c.weight * (1 + (bettorPayoff B τB x v' : ℚ) / 16) ∧
          c'.regime = .dynTau zAnc) by
      exact hgoal _ hdef
    rintro _ rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c' hc'
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, _, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        by_cases hpar : (offs (minMask4 mask) - zAnc) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; norm_num
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · apply hnn; split_ifs <;> norm_num
          · apply hnn; norm_num
    · intro c' hc' z hz
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        have hM : M.Mem z := by
          by_cases hpar : (offs (minMask4 mask) - zAnc) % 2 = 0
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with (rfl | rfl) | rfl
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hz).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hz).1).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hz).1
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with rfl | rfl
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hz).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hz).1
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask hmask z
        rw [hres] at hiff; exact (hiff.mp hM).1
    · intro z hz
      set mask0 := argmaxMask4 (fun m => 2 * z m.castSucc - offs m)
      have hmask0_mem : mask0 ∈ nonEmptyMasks4 := argmaxMask4_mem_nonEmptyMasks4 _
      obtain ⟨i0, hi0, hi0_eq⟩ := List.getElem_of_mem hmask0_mem
      have hres0 : ∃ M0, restrictArgmaxMask Fin.castSucc offs c.dbm mask0 = some M0 ∧ M0.Mem z := by
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask0 hmask0_mem z
        cases h : restrictArgmaxMask Fin.castSucc offs c.dbm mask0 with
        | none => rw [h] at hiff; exact absurd (hiff.mpr ⟨hz, rfl⟩) id
        | some M0 => rw [h] at hiff; exact ⟨M0, rfl, hiff.mpr ⟨hz, rfl⟩⟩
      obtain ⟨M0, hM0_eq, hM0_mem⟩ := hres0
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) nonEmptyMasks4 stepFn
      · refine ⟨⟨i0, hi0⟩, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
        · dsimp only [stepFn]; simp only [Fin.getElem_fin, hi0_eq, hM0_eq]
          by_cases hgt : z (Fin.last 4) - z (minMask4 mask0).castSucc ≤ (zAnc - offs (minMask4 mask0) - 1) / 2
          · exact ⟨_, List.mem_cons_self .., (dbm_mem_addDiff _ _ _ _ _).mpr ⟨hM0_mem, hgt⟩⟩
          · by_cases hlt : z (minMask4 mask0).castSucc - z (Fin.last 4) ≤ (offs (minMask4 mask0) - zAnc - 1) / 2
            · exact ⟨{ dbm := M0.addDiff (minMask4 mask0).castSucc (Fin.last 4) ((offs (minMask4 mask0) - zAnc - 1) / 2),
                       weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .dynTau zAnc },
                     by simp, (dbm_mem_addDiff _ _ _ _ _).mpr ⟨hM0_mem, hlt⟩⟩
            · have hpar : (offs (minMask4 mask0) - zAnc) % 2 = 0 := by omega
              exact ⟨{ dbm := (M0.addDiff (minMask4 mask0).castSucc (Fin.last 4) ((offs (minMask4 mask0) - zAnc) / 2)).addDiff (Fin.last 4) (minMask4 mask0).castSucc (-((offs (minMask4 mask0) - zAnc) / 2)),
                       weight := (1 - cFrac) * c.weight * (1 + (if maskAllAgree dirs v' mask0 then (0 : ℚ) else -1) / 16), regime := .dynTau zAnc },
                     by simp [hpar], (dbm_mem_addDiff _ _ _ _ _).mpr ⟨(dbm_mem_addDiff _ _ _ _ _).mpr ⟨hM0_mem, by omega⟩, by omega⟩⟩
        · dsimp only [stepFn] at hb
          have hmi_mem : nonEmptyMasks4[i] ∈ nonEmptyMasks4 := List.getElem_mem i.isLt
          cases hr : restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] with
          | none => rw [hr] at hb; simp at hb
          | some Mi =>
            rw [hr] at hb; dsimp only at hb
            have hMi : Mi.Mem z := by
              by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) - zAnc) % 2 = 0
              · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                rcases hb with (rfl | rfl) | rfl
                · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
                · exact ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1).1
                · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
              · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
                rcases hb with rfl | rfl
                · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
                · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
            have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] hmi_mem z
            rw [hr] at hiff
            have hmeq : nonEmptyMasks4[i] = mask0 := (hiff.mp hMi).2.symm
            have hval : nonEmptyMasks4[i] = i.val + 1 := nonEmptyMasks4_getElem i.val i.isLt
            have hval0 : nonEmptyMasks4[i0] = i0 + 1 := nonEmptyMasks4_getElem i0 hi0
            have hveq : i.val + 1 = i0 + 1 := hval.symm.trans (hmeq.trans (hi0_eq.symm.trans hval0)); exact Fin.ext (Nat.succ.inj hveq)
      · intro i ⟨b, hb, hbm⟩
        dsimp only [stepFn] at hb
        cases hr : restrictArgmaxMask Fin.castSucc offs c.dbm nonEmptyMasks4[i] with
        | none => rw [hr] at hb; simp at hb
        | some Mi =>
          rw [hr] at hb; dsimp only at hb
          have hMi : Mi.Mem z := by
            by_cases hpar : (offs (minMask4 nonEmptyMasks4[i]) - zAnc) % 2 = 0
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with (rfl | rfl) | rfl
              · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1).1
              · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
            · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl
              · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
              · exact ((dbm_mem_addDiff _ _ _ _ _).mp hbm).1
          set m0 := minMask4 nonEmptyMasks4[i]
          set diff := offs m0 - zAnc
          set agree := maskAllAgree dirs v' nonEmptyMasks4[i]
          by_cases hpar : diff % 2 = 0
          · have hstep : stepFn nonEmptyMasks4[i] =
                [ { dbm := Mi.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), regime := .dynTau zAnc },
                  { dbm := (Mi.addDiff m0.castSucc (Fin.last 4) (diff / 2)).addDiff (Fin.last 4) m0.castSucc (-(diff / 2)),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (0 : ℚ) else -1) / 16), regime := .dynTau zAnc },
                  { dbm := Mi.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .dynTau zAnc } ] := by
              dsimp only [stepFn]; rw [hr]; simp only [m0, diff, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
            apply existsUnique_of_eq (P := fun c : DynamicCell => c.dbm.Mem z) hstep
            apply existsUnique_triple (P := fun c : DynamicCell => c.dbm.Mem z)
            · by_cases hgt : z (Fin.last 4) - z m0.castSucc ≤ (zAnc - offs m0 - 1) / 2
              · exact Or.inl ((dbm_mem_addDiff _ _ _ _ _).mpr ⟨hMi, hgt⟩)
              · by_cases heq : z m0.castSucc - z (Fin.last 4) = diff / 2
                · exact Or.inr (Or.inl ((dbm_mem_addDiff _ _ _ _ _).mpr ⟨(dbm_mem_addDiff _ _ _ _ _).mpr ⟨hMi, by omega⟩, by omega⟩))
                · exact Or.inr (Or.inr ((dbm_mem_addDiff _ _ _ _ _).mpr ⟨hMi, by omega⟩))
            · rintro ⟨ha, hb⟩; have := ((dbm_mem_addDiff _ _ _ _ _).mp ha).2; have := ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hb).1).2; omega
            · rintro ⟨ha, hc⟩; have := ((dbm_mem_addDiff _ _ _ _ _).mp ha).2; have := ((dbm_mem_addDiff _ _ _ _ _).mp hc).2; omega
            · rintro ⟨hb, hc⟩; have := ((dbm_mem_addDiff _ _ _ _ _).mp hb).2; have := ((dbm_mem_addDiff _ _ _ _ _).mp hc).2; omega
          · have hstep : stepFn nonEmptyMasks4[i] =
                [ { dbm := Mi.addDiff (Fin.last 4) m0.castSucc ((zAnc - offs m0 - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + (if agree then (1 : ℚ) else -1) / 16), regime := .dynTau zAnc },
                  { dbm := Mi.addDiff m0.castSucc (Fin.last 4) ((diff - 1) / 2),
                    weight := (1 - cFrac) * c.weight * (1 + 0 / 16), regime := .dynTau zAnc } ] := by
              dsimp only [stepFn]; rw [hr]; simp only [m0, diff, agree, hpar, ↓reduceIte, List.cons_append, List.nil_append]
            apply existsUnique_of_eq (P := fun c : DynamicCell => c.dbm.Mem z) hstep
            apply existsUnique_pair (P := fun c : DynamicCell => c.dbm.Mem z)
            · by_cases hgt : z (Fin.last 4) - z m0.castSucc ≤ (zAnc - offs m0 - 1) / 2
              · exact Or.inl ((dbm_mem_addDiff _ _ _ _ _).mpr ⟨hMi, hgt⟩)
              · exact Or.inr ((dbm_mem_addDiff _ _ _ _ _).mpr ⟨hMi, by omega⟩)
            · rintro ⟨ha, hc⟩; have := ((dbm_mem_addDiff _ _ _ _ _).mp ha).2; have := ((dbm_mem_addDiff _ _ _ _ _).mp hc).2; omega
    · intro c' hc' B b5 τB hBdirs hτB hzm
      have hτB_eq : τB = 2 * betSignedHalf b5 - zAnc := by exact_mod_cast hτB
      rw [hτB_eq]
      rw [List.mem_flatMap] at hc'; rcases hc' with ⟨mask, hmask, hc_in⟩
      dsimp only [stepFn] at hc_in
      cases hres : restrictArgmaxMask Fin.castSucc offs c.dbm mask with
      | none => rw [hres] at hc_in; simp at hc_in
      | some M =>
        rw [hres] at hc_in; dsimp only at hc_in
        set z : Fin 5 → ℤ := Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)
        have hsc : ∀ m : Fin 4, 2 * z m.castSucc - offs m = betScore (B.bets m) x := fun m => by
          rw [betScore_eq_signedHalf]
          have h1 : (B.bets m).coord = (dirs m).1 := congrArg Prod.fst (hBdirs m)
          have h2 : (B.bets m).sign = (dirs m).2 := congrArg Prod.snd (hBdirs m)
          simp only [z, Fin.snoc_castSucc, offs, h1, h2]
        have hz4 : z (Fin.last 4) = betSignedHalf b5 := Fin.snoc_last _ _
        have hM : M.Mem z := by
          by_cases hpar : (offs (minMask4 mask) - zAnc) % 2 = 0
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with (rfl | rfl) | rfl
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1
          · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
            rcases hc_in with rfl | rfl
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1
            · exact ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1
        have hiff := mem_restrictArgmaxMask Fin.castSucc offs c.dbm mask hmask z
        rw [hres] at hiff
        have hmask_eq : argmaxMask4 (fun m => 2 * z m.castSucc - offs m) = mask := (hiff.mp hM).2
        have hm_bounds : 1 ≤ mask ∧ mask ≤ 15 := by
          unfold nonEmptyMasks4 at hmask; rw [List.mem_range'] at hmask; rcases hmask with ⟨t, ht, rfl⟩; omega
        set m0 := minMask4 mask
        have hm0_in : inMask4 mask m0 = true := minMask4_mem hm_bounds.1 hm_bounds.2
        have hmax_m0 : bettorMaxScore B x = 2 * z m0.castSucc - offs m0 := by
          have h1 := inMask4_argmaxMask4 (fun m => 2 * z m.castSucc - offs m) m0
          rw [hmask_eq, hm0_in] at h1
          have h2 := of_decide_eq_true h1.symm
          simp_rw [hsc] at h2
          unfold bettorMaxScore; rw [← h2]; exact (hsc m0).symm
        have hag : maskAllAgree dirs v' mask =
            decide (∀ k : Fin 4, betScore (B.bets k) x = bettorMaxScore B x → v' (B.bets k).coord = (B.bets k).sign) := by
          rw [← hmask_eq]
          have : (fun m => 2 * z m.castSucc - offs m) =
              (fun m => 2 * betSignedHalf (B.bets m) - signValZ (dirs m).2 * (x (dirs m).1 : ℤ)) := by
            funext m; simp [z, offs, Fin.snoc_castSucc]
          rw [this]; exact maskAllAgree_iff dirs v' B x hBdirs
        by_cases hpar : (offs m0 - zAnc) % 2 = 0
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with (rfl | rfl) | rfl
          · have hle := ((dbm_mem_addDiff _ _ _ _ _).mp hzm).2
            have hgt : bettorMaxScore B x > 2 * betSignedHalf b5 - zAnc := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
            cases maskAllAgree dirs v' mask <;> simp
          · have hle1 := ((dbm_mem_addDiff _ _ _ _ _).mp ((dbm_mem_addDiff _ _ _ _ _).mp hzm).1).2
            have hle2 := ((dbm_mem_addDiff _ _ _ _ _).mp hzm).2
            have heq : bettorMaxScore B x = 2 * betSignedHalf b5 - zAnc := by omega
            have hnotgt : ¬(bettorMaxScore B x > 2 * betSignedHalf b5 - zAnc) := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_neg hnotgt, if_pos heq]
            cases maskAllAgree dirs v' mask <;> simp
          · have hle := ((dbm_mem_addDiff _ _ _ _ _).mp hzm).2
            have hlt : bettorMaxScore B x < 2 * betSignedHalf b5 - zAnc := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp
        · simp only [hpar, ↓reduceIte, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc_in
          rcases hc_in with rfl | rfl
          · have hle := ((dbm_mem_addDiff _ _ _ _ _).mp hzm).2
            have hgt : bettorMaxScore B x > 2 * betSignedHalf b5 - zAnc := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [← hag, if_pos hgt]
            cases maskAllAgree dirs v' mask <;> simp
          · have hle := ((dbm_mem_addDiff _ _ _ _ _).mp hzm).2
            have hlt : bettorMaxScore B x < 2 * betSignedHalf b5 - zAnc := by omega
            refine ⟨?_, rfl⟩
            unfold bettorPayoff; dsimp only; rw [if_neg (by omega), if_neg (by omega)]; simp

/-- `roundCompressedUpdate` preserves `CompressedState.Represents` for `roundWealthUpdate`! -/
theorem roundCompressedUpdate_represents {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (st stRet : CompressedState N d D)
    (w wRet : Bettor N d D → ℚ) (τ τRet : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (hrepRet : stRet.Represents wRet τRet) :
    (roundCompressedUpdate x v' st stRet).Represents (roundWealthUpdate τ x v' w wRet) τ := by
  refine ⟨fun dirs => ?_, fun dep dirs dir5 => ?_⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.1 dirs
    obtain ⟨hwR, hboxR, huniqR, hmatchR⟩ := hrepRet.1 dirs
    set L1 := (st.defaultCells dirs).flatMap (splitDefaultByPayoff dirs x v')
    set L2 := stRet.defaultCells dirs
    have hL1_w : ∀ c ∈ L1, 0 ≤ c.weight := by
      intro c hc; rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
      exact (splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)).1 c hc_in
    have hL1_box : ∀ c ∈ L1, ∀ z, c.dbm.Mem z → ∀ m, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2 := by
      intro c hc z hz; rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
      exact hbox c0 hc0 z ((splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)).2.1 c hc_in z hz)
    have hL1_uniq : ∀ z, (∀ m, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2) →
        ∃! idx : Fin L1.length, L1[idx].dbm.Mem z := by
      intro z hz
      obtain ⟨i0, hi0_mem, hi0_u⟩ := huniq z hz
      change ∃! idx : Fin ((st.defaultCells dirs).flatMap (splitDefaultByPayoff dirs x v')).length,
        ((st.defaultCells dirs).flatMap (splitDefaultByPayoff dirs x v'))[idx].dbm.Mem z
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) (st.defaultCells dirs) (splitDefaultByPayoff dirs x v')
      · refine ⟨i0, ?_, fun i ⟨b, hb, hbm⟩ => hi0_u i ((splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.1 b hb z hbm)⟩
        obtain ⟨j0, hj0, _⟩ := (splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i0.isLt))).2.2.1 z hi0_mem
        exact ⟨_, List.getElem_mem j0.isLt, hj0⟩
      · intro i ⟨b, hb, hbm⟩
        have hmem0 := (splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.1 b hb z hbm
        exact (splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.2.1 z hmem0
    unfold roundCompressedUpdate addDefaultCellLists; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      exact add_nonneg (hL1_w c1 hc1) (hwR c2 hc2)
    · intro c hc z hz
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      exact hL1_box c1 hc1 z ((mem_dbmInter _ _ _).mp hz).1
    · intro z hz
      obtain ⟨i1, hi1, hi1_u⟩ := hL1_uniq z hz
      obtain ⟨i2, hi2, hi2_u⟩ := huniqR z hz
      let g : DefaultCell → List DefaultCell := fun c1 =>
        L2.map fun c2 => ({ dbm := dbmInter c1.dbm c2.dbm, weight := c1.weight + c2.weight, τ0 := c1.τ0 } : DefaultCell)
      change ∃! idx : Fin (L1.flatMap g).length, (L1.flatMap g)[idx].dbm.Mem z
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) L1 g
      · refine ⟨i1, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
        · exact ⟨_, List.mem_map.mpr ⟨L2[i2], List.getElem_mem i2.isLt, rfl⟩, (mem_dbmInter _ _ _).mpr ⟨hi1, hi2⟩⟩
        · rw [List.mem_map] at hb; rcases hb with ⟨c2, _, rfl⟩
          exact hi1_u i ((mem_dbmInter _ _ _).mp hbm).1
      · intro i ⟨b, hb, hbm⟩
        rw [List.mem_map] at hb; rcases hb with ⟨c2, _, rfl⟩
        have hm1 := ((mem_dbmInter _ _ _).mp hbm).1
        refine ⟨⟨i2.val, by dsimp only [g]; rw [List.length_map]; exact i2.isLt⟩, ?_, fun j hj => ?_⟩
        · simp only [g, Fin.getElem_fin, List.getElem_map]; exact (mem_dbmInter _ _ _).mpr ⟨hm1, hi2⟩
        · simp only [g, Fin.getElem_fin, List.getElem_map] at hj
          have := hi2_u ⟨j.val, by simpa [g] using j.isLt⟩ ((mem_dbmInter _ _ _).mp hj).2
          exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro c hc B hBr hBdirs hzm
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      have ⟨hm1, hm2⟩ := (mem_dbmInter _ _ _).mp hzm
      rw [List.mem_flatMap] at hc1; rcases hc1 with ⟨c0, hc0, hc1_in⟩
      have hsp := splitDefaultByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)
      have hm0 := hsp.2.1 c1 hc1_in _ hm1
      have ⟨hwB, hτB⟩ := hmatch c0 hc0 B hBr hBdirs hm0
      have ⟨hw1, hτ1⟩ := hsp.2.2.2 c1 hc1_in B hBdirs hm1
      have ⟨hwR_B, _⟩ := hmatchR c2 hc2 B hBr hBdirs hm2
      exact ⟨by unfold roundWealthUpdate; rw [hwB, hτB, hw1, hwR_B], by rw [hτB, hτ1]⟩
  · obtain ⟨hw, hbox, huniq, hmatch⟩ := hrep.2 dep dirs dir5
    obtain ⟨hwR, hboxR, huniqR, hmatchR⟩ := hrepRet.2 dep dirs dir5
    set L1 := (st.dynamicCells dep dirs dir5).flatMap (splitDynamicByPayoff dirs x v')
    set L2 := stRet.dynamicCells dep dirs dir5
    have hL1_w : ∀ c ∈ L1, 0 ≤ c.weight := by
      intro c hc; rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
      exact (splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)).1 c hc_in
    have hL1_box : ∀ c ∈ L1, ∀ z, c.dbm.Mem z →
        (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
        (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2) := by
      intro c hc z hz; rw [List.mem_flatMap] at hc; rcases hc with ⟨c0, hc0, hc_in⟩
      exact hbox c0 hc0 z ((splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)).2.1 c hc_in z hz)
    have hL1_uniq : ∀ z, ((∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
        (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) →
        ∃! idx : Fin L1.length, L1[idx].dbm.Mem z := by
      intro z hz
      obtain ⟨i0, hi0_mem, hi0_u⟩ := huniq z hz
      change ∃! idx : Fin ((st.dynamicCells dep dirs dir5).flatMap (splitDynamicByPayoff dirs x v')).length,
        ((st.dynamicCells dep dirs dir5).flatMap (splitDynamicByPayoff dirs x v'))[idx].dbm.Mem z
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) (st.dynamicCells dep dirs dir5) (splitDynamicByPayoff dirs x v')
      · refine ⟨i0, ?_, fun i ⟨b, hb, hbm⟩ => hi0_u i ((splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.1 b hb z hbm)⟩
        obtain ⟨j0, hj0, _⟩ := (splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i0.isLt))).2.2.1 z hi0_mem
        exact ⟨_, List.getElem_mem j0.isLt, hj0⟩
      · intro i ⟨b, hb, hbm⟩
        have hmem0 := (splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.1 b hb z hbm
        exact (splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' _ (hw _ (List.getElem_mem i.isLt))).2.2.1 z hmem0
    unfold roundCompressedUpdate addDynamicCellLists; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      exact add_nonneg (hL1_w c1 hc1) (hwR c2 hc2)
    · intro c hc z hz
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      exact hL1_box c1 hc1 z ((mem_dbmInter _ _ _).mp hz).1
    · intro z hz
      obtain ⟨i1, hi1, hi1_u⟩ := hL1_uniq z hz
      obtain ⟨i2, hi2, hi2_u⟩ := huniqR z hz
      let g : DynamicCell → List DynamicCell := fun c1 =>
        L2.map fun c2 => ({ dbm := dbmInter c1.dbm c2.dbm, weight := c1.weight + c2.weight, regime := c1.regime } : DynamicCell)
      change ∃! idx : Fin (L1.flatMap g).length, (L1.flatMap g)[idx].dbm.Mem z
      apply existsUnique_flatMap (P := fun c => c.dbm.Mem z) L1 g
      · refine ⟨i1, ?_, fun i ⟨b, hb, hbm⟩ => ?_⟩
        · exact ⟨_, List.mem_map.mpr ⟨L2[i2], List.getElem_mem i2.isLt, rfl⟩, (mem_dbmInter _ _ _).mpr ⟨hi1, hi2⟩⟩
        · rw [List.mem_map] at hb; rcases hb with ⟨c2, _, rfl⟩
          exact hi1_u i ((mem_dbmInter _ _ _).mp hbm).1
      · intro i ⟨b, hb, hbm⟩
        rw [List.mem_map] at hb; rcases hb with ⟨c2, _, rfl⟩
        have hm1 := ((mem_dbmInter _ _ _).mp hbm).1
        refine ⟨⟨i2.val, by dsimp only [g]; rw [List.length_map]; exact i2.isLt⟩, ?_, fun j hj => ?_⟩
        · simp only [g, Fin.getElem_fin, List.getElem_map]; exact (mem_dbmInter _ _ _).mpr ⟨hm1, hi2⟩
        · simp only [g, Fin.getElem_fin, List.getElem_map] at hj
          have := hi2_u ⟨j.val, by simpa [g] using j.isLt⟩ ((mem_dbmInter _ _ _).mp hj).2
          exact Fin.ext (by simpa using congrArg Fin.val this)
    · intro c hc B b5 hBr hBdirs hb5 hzm
      rw [List.mem_flatMap] at hc; rcases hc with ⟨c1, hc1, hc2⟩
      rw [List.mem_map] at hc2; rcases hc2 with ⟨c2, hc2, rfl⟩
      have ⟨hm1, hm2⟩ := (mem_dbmInter _ _ _).mp hzm
      rw [List.mem_flatMap] at hc1; rcases hc1 with ⟨c0, hc0, hc1_in⟩
      have hsp := splitDynamicByPayoff_spec (N := N) (D := D) dirs x v' c0 (hw c0 hc0)
      have hm0 := hsp.2.1 c1 hc1_in _ hm1
      have ⟨hwB, hτB⟩ := hmatch c0 hc0 B b5 hBr hBdirs hb5 hm0
      have ⟨hw1, hreg1⟩ := hsp.2.2.2 c1 hc1_in B b5 (τ B) hBdirs hτB hm1
      have ⟨hwR_B, _⟩ := hmatchR c2 hc2 B b5 hBr hBdirs hb5 hm2
      exact ⟨by unfold roundWealthUpdate; rw [hwB, hw1, hwR_B], by rw [hτB, hreg1]⟩

/-! ## 4. Global Power-of-2 Denominator Bound & Computable `recSolveCompressed` -/

/-- Exact upper bound on the power-of-2 denominator exponent accumulated by a call at
remaining depth `rem`. -/
def qExpBound (N d D : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
    let j := D - (rem + 1)
    let K := if j = 0 then outerRounds N d D else innerRounds
    K * max 18 (14 + qExpBound N d D rem)

/-- Predicate: every bettor weight `w B` is of the form `k / 2^q` for some `k : ℕ`. -/
def HasPow2Denom {N d D : ℕ} (w : Bettor N d D → ℚ) (q : ℕ) : Prop :=
  ∀ B : Bettor N d D, ∃ k : ℕ, w B = (k : ℚ) / ((2 ^ q : ℕ) : ℚ)

private theorem hasPow2Denom_mono {N d D : ℕ} {w : Bettor N d D → ℚ} {q1 q2 : ℕ}
    (h : HasPow2Denom w q1) (hle : q1 ≤ q2) : HasPow2Denom w q2 := by
  intro B
  obtain ⟨k, hk⟩ := h B
  refine ⟨k * 2 ^ (q2 - q1), ?_⟩
  rw [hk]
  have hpow : (2 ^ q2 : ℕ) = 2 ^ q1 * 2 ^ (q2 - q1) := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]; push_cast
  have hne : ((2 : ℚ) ^ (q2 - q1)) ≠ 0 := by positivity
  field_simp [hne]

private theorem hasPow2Denom_cFrac {N d D : ℕ} {w : Bettor N d D → ℚ} {q : ℕ}
    (h : HasPow2Denom w q) : HasPow2Denom (fun B => cFrac * w B) (q + 14) := by
  intro B
  obtain ⟨k, hk⟩ := h B
  refine ⟨k, ?_⟩
  dsimp only; rw [hk]; unfold cFrac
  have h14 : (16384 : ℚ) = (2 : ℚ) ^ 14 := by norm_num
  rw [h14, pow_add]; push_cast; ring

private theorem hasPow2Denom_roundWealthUpdate {N d D : ℕ}
    {w wRet : Bettor N d D → ℚ} {τ : Bettor N d D → ℤ} {x : Fin d → ℕ} {v' : Fin d → Sign}
    {q qRet : ℕ} (hw : HasPow2Denom w q) (hwRet : HasPow2Denom wRet qRet) :
    HasPow2Denom (roundWealthUpdate τ x v' w wRet) (max (q + 18) qRet) := by
  set Q := max (q + 18) qRet
  have hw1 : HasPow2Denom (fun B => (1 - cFrac) * w B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16)) (q + 18) := by
    intro B
    obtain ⟨k, hk⟩ := hw B
    have hp := bettorPayoff_abs_le_one B (τ B) x v'
    set p : ℕ := (16 + bettorPayoff B (τ B) x v').toNat
    have hp_cast : (p : ℚ) = 16 + (bettorPayoff B (τ B) x v' : ℚ) := by
      have : (p : ℤ) = 16 + bettorPayoff B (τ B) x v' := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    refine ⟨16383 * k * p, ?_⟩
    dsimp only; rw [hk]; unfold cFrac
    have h1 : (1 - (1 / 16384 : ℚ)) = 16383 / (2 : ℚ) ^ 14 := by norm_num
    have h2 : (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) = (p : ℚ) / (2 : ℚ) ^ 4 := by
      rw [hp_cast]; ring
    rw [h1, h2]
    have h18 : (2 ^ (q + 18) : ℕ) = 2 ^ q * 2 ^ 14 * 2 ^ 4 := by
      rw [← pow_add, ← pow_add]
    rw [h18]; push_cast; ring
  have hw1' := hasPow2Denom_mono hw1 (le_max_left (q + 18) qRet)
  have hwR' := hasPow2Denom_mono hwRet (le_max_right (q + 18) qRet)
  intro B
  obtain ⟨k1, hk1⟩ := hw1' B
  obtain ⟨k2, hk2⟩ := hwR' B
  refine ⟨k1 + k2, ?_⟩
  unfold roundWealthUpdate
  dsimp only at hk1 hk2 ⊢
  rw [hk1, hk2]; push_cast; ring

/-- **100% Computable Compressed Recursive Solver** (`recSolveCompressed`), using
`ellipsoidBalOracle` directly on the maintained `CompressedState`! -/
def recSolveCompressed {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_denom : ℕ) :
    (rem : ℕ) → List (Fin d → ℕ) → CompressedState N d (recDepth d) →
    (Fin d → ℕ) × CompressedState N d (recDepth d) × Option (Fin d → ℕ)
  | 0, anc, st => (coordMedian anc, st, none)
  | rem + 1, anc, st =>
      let j := recDepth d - (rem + 1)
      let K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
      loop rem anc j K st [] none
where
  loop (rem : ℕ) (anc : List (Fin d → ℕ)) (j : ℕ) :
      ℕ → CompressedState N d (recDepth d) → List (Fin d → ℕ) → Option (Fin d → ℕ) →
      (Fin d → ℕ) × CompressedState N d (recDepth d) × Option (Fin d → ℕ)
    | 0, stCur, ysRev, found => (coordMedian ysRev.reverse, stCur, found)
    | k + 1, stCur, ysRev, found =>
        let x := ellipsoidBalOracle stCur W_nat Q_denom
        let stChild := updateCompressedThresholds j x (scaleCompressedState cFrac stCur)
        let rC := recSolveCompressed f V W_nat Q_denom rem (anc ++ [x]) stChild
        let found1 := found.or (rC.2.2.or (if V rC.1 then some rC.1 else none))
        let v' := modFeedback x rC.1 (f rC.1)
        let stNext := roundCompressedUpdate x v' stCur rC.2.1
        loop rem anc j k stNext (rC.1 :: ysRev) found1

/-- Proof-only canonical balanced-point oracle: equals `ellipsoidBalOracle st W_nat Q_denom`
whenever a `CompressedState` represents `(w, τ)` with `∑ w ≤ W_nat` and `Q_denom`-denominators,
and falls back to an existential balanced grid point otherwise. -/
private theorem exists_balanced_grid {N d D : ℕ} (hN : 1 ≤ N)
    (w : Bettor N d D → ℚ) (hw : ∀ B, 0 ≤ w B) (τ : Bettor N d D → ℤ) (hτ : ∀ B, 1 ≤ τ B) :
    ∃ x : Fin d → ℕ, InGrid N d x ∧ IsBalanced w τ x := by
  have hbox : InBoxQ N d (fun _ => 1) := fun _ => ⟨le_refl _, Nat.one_le_cast.mpr hN⟩
  obtain ⟨x0, hx0, _⟩ := exists_grid_le_PhiQ w τ (fun _ => 1) hbox
  set S : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc 1 N)
  have hne : S.Nonempty := ⟨x0, Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hx0 i))⟩
  obtain ⟨xMin, hxMin_mem, hxMin_le⟩ := S.exists_min_image (fun x => PhiQ w τ (gridToQ x)) hne
  have hxMin : InGrid N d xMin := fun i => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hxMin_mem i)
  exact ⟨xMin, hxMin, grid_minimizer_of_PhiQ_isBalanced w hw τ hτ xMin hxMin
    (fun y hy => hxMin_le y (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (hy i))))⟩

private noncomputable def canonicalBalOracle {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) : Fin d → ℕ := by
  classical
  exact
    if h : (∃ st : CompressedState N d D, st.Represents w τ) ∧
           (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) ∧
           (∑ B, w B ≤ (W_nat : ℚ)) ∧ (∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) then
      ellipsoidBalOracle (Classical.choose h.1) W_nat Q_denom
    else
      if hwt : (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) then
        Classical.choose (exists_balanced_grid hN w hwt.1 τ hwt.2)
      else
        fun _ => 1

private theorem canonicalBalOracle_isValid {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom) :
    IsValidBalOracle (canonicalBalOracle (N := N) (d := d) (D := D) hd hN W_nat Q_denom hQpos) := by
  classical
  intro w τ hw hτ
  unfold canonicalBalOracle
  split_ifs with h hwt
  · exact ellipsoidBalOracle_spec hd hN (Classical.choose h.1) w τ (Classical.choose_spec h.1)
      hw hτ W_nat Q_denom hQpos h.2.2.2.1 h.2.2.2.2
  · exact Classical.choose_spec (exists_balanced_grid hN w hwt.1 τ hwt.2)
  · exact absurd ⟨hw, hτ⟩ hwt

private theorem ellipsoidBalOracle_eq_canonicalBalOracle {N d D : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (W_nat Q_denom : ℕ) (hQpos : 0 < Q_denom)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (hw : ∀ B, 0 ≤ w B) (hτ : ∀ B, 1 ≤ τ B)
    (hW : ∑ B, w B ≤ (W_nat : ℚ)) (hdenom : ∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :
    ellipsoidBalOracle st W_nat Q_denom = canonicalBalOracle hd hN W_nat Q_denom hQpos w τ := by
  classical
  unfold canonicalBalOracle
  have hcond : (∃ st0 : CompressedState N d D, st0.Represents w τ) ∧
      (∀ B, 0 ≤ w B) ∧ (∀ B, 1 ≤ τ B) ∧
      (∑ B, w B ≤ (W_nat : ℚ)) ∧ (∀ B, ∃ k : ℕ, w B = (k : ℚ) / (Q_denom : ℚ)) :=
    ⟨⟨st, hrep⟩, hw, hτ, hW, hdenom⟩
  rw [dif_pos hcond]
  exact ellipsoidBalOracle_eq_of_represents st (Classical.choose hcond.1) w τ
    hrep (Classical.choose_spec hcond.1) W_nat Q_denom

/-- **Exact Simulation Theorem**: `recSolveCompressed` produces the EXACT SAME `(y, found)`
and a `CompressedState` representing the exact output wealth `wOut` as `recSolveTrackV`
with `canonicalBalOracle`! -/
theorem recSolveCompressed_simulates {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (W_nat Q_exp : ℕ) :
    let Q_denom := 2 ^ Q_exp
    let hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
    let bal := canonicalBalOracle (N := N) (d := d) (D := recDepth d) hd hN W_nat Q_denom hQpos
    ∀ (rem : ℕ) (anc : List (Fin d → ℕ)) (hanc : ∀ z ∈ anc, InGrid N d z)
      (hanc_ne : rem = 0 → anc ≠ [])
      (st : CompressedState N d (recDepth d))
      (w : Bettor N d (recDepth d) → ℚ) (τ : Bettor N d (recDepth d) → ℤ)
      (qCur : ℕ)
      (hrep : st.Represents w τ)
      (hwPos : ∀ B, 0 < w B) (hτ : ∀ B, 1 ≤ τ B)
      (hW : ∑ B, w B ≤ (W_nat : ℚ))
      (hq : HasPow2Denom w qCur)
      (hq_le : qCur + qExpBound N d (recDepth d) rem ≤ Q_exp),
      let rC := recSolveCompressed f V W_nat Q_denom rem anc st
      let rT := recSolveTrackV f V bal rem anc w τ
      rC.1 = rT.1 ∧
      rC.2.2 = rT.2.2 ∧
      rC.2.1.Represents rT.2.1 τ ∧
      HasPow2Denom rT.2.1 (qCur + qExpBound N d (recDepth d) rem) := by
  intro Q_denom hQpos bal rem
  have hbal : IsValidBalOracle bal := canonicalBalOracle_isValid hd hN W_nat Q_denom hQpos
  induction rem with
  | zero =>
    intro anc _ _ st w τ qCur hrep _ _ _ hq _
    simp only [recSolveCompressed, recSolveTrackV, qExpBound, add_zero]
    exact ⟨trivial, trivial, hrep, hq⟩
  | succ rem ih =>
    intro anc hanc _ st w τ qCur hrep hwPos hτ hW hq hq_le
    set j := recDepth d - (rem + 1)
    set K := if j = 0 then outerRounds N d (recDepth d) else innerRounds
    set stepQ := max 18 (14 + qExpBound N d (recDepth d) rem)
    have hq_exp_eq : qExpBound N d (recDepth d) (rem + 1) = K * stepQ := rfl
    have hloop : ∀ (k : ℕ) (stCur : CompressedState N d (recDepth d))
        (wCur : Bettor N d (recDepth d) → ℚ) (qK : ℕ)
        (ysRev : List (Fin d → ℕ)) (found : Option (Fin d → ℕ)),
        stCur.Represents wCur τ →
        (∀ B, 0 < wCur B) →
        (∑ B, wCur B ≤ (W_nat : ℚ)) →
        HasPow2Denom wCur qK →
        qK + k * stepQ ≤ Q_exp →
        let rC := recSolveCompressed.loop f V W_nat Q_denom rem anc j k stCur ysRev found
        let rT := recSolveTrackV.loop f V bal rem anc τ j k wCur ysRev found
        rC.1 = rT.1 ∧
        rC.2.2 = rT.2.2 ∧
        rC.2.1.Represents rT.2.1 τ ∧
        HasPow2Denom rT.2.1 (qK + k * stepQ) := by
      intro k
      induction k with
      | zero =>
        intro stCur wCur qK ysRev found hrepK _ _ hqK _
        simp only [recSolveCompressed.loop, recSolveTrackV.loop, zero_mul, add_zero]
        exact ⟨trivial, trivial, hrepK, hqK⟩
      | succ k' ihk =>
        intro stCur wCur qK ysRev found hrepK hwK hWK hqK hqK_le
        rw [recSolveCompressed.loop, recSolveTrackV.loop]
        dsimp only
        have hqK_global : HasPow2Denom wCur Q_exp :=
          hasPow2Denom_mono hqK (by have : 0 ≤ (k' + 1) * stepQ := Nat.zero_le _; omega)
        have hx_eq : ellipsoidBalOracle stCur W_nat Q_denom = bal wCur τ :=
          ellipsoidBalOracle_eq_canonicalBalOracle hd hN W_nat Q_denom hQpos stCur wCur τ
            hrepK (fun B => le_of_lt (hwK B)) hτ hWK hqK_global
        rw [hx_eq]
        set x := bal wCur τ
        have hxGrid : InGrid N d x := (hbal wCur τ (fun B => le_of_lt (hwK B)) hτ).1
        set wChild : Bettor N d (recDepth d) → ℚ := fun B => cFrac * wCur B
        set τChild := updateThresholds j x τ
        have hcpos : (0 : ℚ) < cFrac := by unfold cFrac; norm_num
        have hrepChild : (updateCompressedThresholds j x (scaleCompressedState cFrac stCur)).Represents wChild τChild :=
          updateCompressedThresholds_represents j x _ wChild τ
            (scaleCompressedState_represents cFrac (le_of_lt hcpos) stCur wCur τ hrepK)
        have hwChildPos : ∀ B, 0 < wChild B := fun B => mul_pos hcpos (hwK B)
        have hτChild : ∀ B, 1 ≤ τChild B := fun B => updateThresholds_ge_one j x τ hτ B
        have hWChild : ∑ B, wChild B ≤ (W_nat : ℚ) := by
          have hc1 : cFrac ≤ 1 := by unfold cFrac; norm_num
          have hsum : ∑ B, wChild B = cFrac * ∑ B, wCur B := by
            dsimp only [wChild]; rw [← Finset.mul_sum]
          rw [hsum]
          have hsum_nn : 0 ≤ ∑ B, wCur B := Finset.sum_nonneg (fun B _ => le_of_lt (hwK B))
          nlinarith
        have hqChild : HasPow2Denom wChild (qK + 14) := hasPow2Denom_cFrac hqK
        have hqChild_le : (qK + 14) + qExpBound N d (recDepth d) rem ≤ Q_exp := by
          have h1 : 14 + qExpBound N d (recDepth d) rem ≤ stepQ := le_max_right _ _
          have h2 : stepQ ≤ (k' + 1) * stepQ := Nat.le_mul_of_pos_left stepQ (Nat.succ_pos k')
          omega
        have hanc' : ∀ z ∈ anc ++ [x], InGrid N d z := by
          intro z hz; rw [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl; exact hanc z hz; exact hxGrid
        have hC := ih (anc ++ [x]) hanc' (fun _ => by simp)
          (updateCompressedThresholds j x (scaleCompressedState cFrac stCur))
          wChild τChild (qK + 14) hrepChild hwChildPos hτChild hWChild hqChild hqChild_le
        obtain ⟨hC1, hC22, hC_rep, hC_q⟩ := hC
        set rCC := recSolveCompressed f V W_nat Q_denom rem (anc ++ [x])
          (updateCompressedThresholds j x (scaleCompressedState cFrac stCur))
        set rCT := recSolveTrackV f V bal rem (anc ++ [x]) wChild τChild
        have hinvC := recSolve_invariants f bal hbal rem (anc ++ [x]) wChild τChild
          hanc' (fun _ => by simp) hwChildPos hτChild
        have hCT_eq := recSolveTrackV_eq_recSolve f V bal rem (anc ++ [x]) wChild τChild
        have hwRetPos : ∀ B, 0 < rCT.2.1 B := by
          have h2 : rCT.2.1 = (recSolve f bal rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hCT_eq
          rw [h2]; exact hinvC.2.1
        have hWRet : ∑ B, rCT.2.1 B ≤ ∑ B, wChild B := by
          have h2 : rCT.2.1 = (recSolve f bal rem (anc ++ [x]) wChild τChild).2 := congrArg Prod.snd hCT_eq
          rw [h2]; exact hinvC.2.2
        set v' := modFeedback x rCT.1 (f rCT.1)
        set wNext := roundWealthUpdate τ x v' wCur rCT.2.1
        have hwNextPos : ∀ B, 0 < wNext B := by
          intro B; unfold wNext roundWealthUpdate
          have hp := (bettorPayoff_abs_le_one B (τ B) x v').1
          have hpQ : (-1 : ℚ) ≤ (bettorPayoff B (τ B) x v' : ℚ) := by exact_mod_cast hp
          have h1 : (0 : ℚ) < 1 - cFrac := by unfold cFrac; norm_num
          have h2 : (0 : ℚ) < 1 + (bettorPayoff B (τ B) x v' : ℚ) / 16 := by linarith
          linarith [mul_pos (mul_pos h1 (hwK B)) h2, hwRetPos B]
        have hWNext : ∑ B, wNext B ≤ (W_nat : ℚ) := by
          -- By IsBalanced wCur τ x, ∑ B, wCur B * bettorPayoff B (τ B) x v' ≤ 0!
          have hbal_x := (hbal wCur τ (fun B => le_of_lt (hwK B)) hτ).2
          have hpay_le : ∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ) ≤ 0 := hbal_x v'
          have hsum_next : ∑ B, wNext B =
              (1 - cFrac) * ∑ B, wCur B +
              (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) +
              ∑ B, rCT.2.1 B := by
            unfold wNext roundWealthUpdate
            rw [Finset.sum_add_distrib]
            congr 1
            have hterm : ∀ B, (1 - cFrac) * wCur B * (1 + (bettorPayoff B (τ B) x v' : ℚ) / 16) =
                (1 - cFrac) * wCur B + (1 - cFrac) / 16 * (wCur B * (bettorPayoff B (τ B) x v' : ℚ)) := fun B => by ring
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h1c_nn : (0 : ℚ) ≤ (1 - cFrac) / 16 := by unfold cFrac; norm_num
          have hmul_le : (1 - cFrac) / 16 * (∑ B, wCur B * (bettorPayoff B (τ B) x v' : ℚ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h1c_nn hpay_le
          have hsum_child : ∑ B, wChild B = cFrac * ∑ B, wCur B := by
            dsimp only [wChild]; rw [← Finset.mul_sum]
          linarith
        have hrepNext : (roundCompressedUpdate x v' stCur rCC.2.1).Represents wNext τ :=
          roundCompressedUpdate_represents x v' stCur rCC.2.1 wCur rCT.2.1 τ τChild hrepK hC_rep
        have hqNext0 : HasPow2Denom wNext (max (qK + 18) ((qK + 14) + qExpBound N d (recDepth d) rem)) :=
          hasPow2Denom_roundWealthUpdate hqK hC_q
        have hqNext : HasPow2Denom wNext (qK + stepQ) :=
          hasPow2Denom_mono hqNext0 (by dsimp only [stepQ]; omega)
        have hqNext_le : (qK + stepQ) + k' * stepQ ≤ Q_exp := by
          have : (k' + 1) * stepQ = stepQ + k' * stepQ := by ring
          omega
        have hstep_ih := ihk (roundCompressedUpdate x v' stCur rCC.2.1) wNext (qK + stepQ)
          (rCT.1 :: ysRev) (found.or (rCT.2.2.or (if V rCT.1 then some rCT.1 else none)))
          hrepNext hwNextPos hWNext hqNext hqNext_le
        rw [hC1, hC22]
        have heq_exp : (qK + stepQ) + k' * stepQ = qK + (k' + 1) * stepQ := by ring
        rw [heq_exp] at hstep_ih
        exact hstep_ih
    rw [recSolveCompressed, recSolveTrackV]
    exact hloop K st w qCur [] none hrep hwPos hW hq (by rw [← hq_exp_eq]; exact hq_le)

/-! ## 5. Unconditional Zero-Oracle Solvers -/

/-- **100% Computable, Zero-Oracle Multi-Solution $L_\infty$-HV Solver** (Fearnley Theorem 3.1). -/
def fearnleySolveMultiSolHV_zeroOracle {N d : ℕ}
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool) : Fin d → ℕ :=
  let D := recDepth d
  let W_nat := Fintype.card (Bettor N d D)
  let Q_denom := 2 ^ qExpBound N d D D
  let r := recSolveCompressed f V W_nat Q_denom D [] (initCompressedState N d D)
  match r.2.2 with
  | some q => q
  | none => if V r.1 then r.1 else recoverEven r.1 (f r.1)

/-- **Unconditional Zero-Oracle Correctness for Multi-Solution $L_\infty$-HV**:
No external `balOracle` hypothesis! -/
theorem fearnleySolveMultiSolHV_zeroOracle_valid {N d : ℕ} (hd : 0 < d) (hN : 1 ≤ N)
    (f : (Fin d → ℕ) → Fin d → Sign) (V : (Fin d → ℕ) → Bool)
    (h : Fin d → ℕ) (hhGrid : InGrid N d h) (hheven : ∀ i, Even (h i))
    (hVh : V h = true)
    (horacle : ∀ x : Fin d → ℕ, InGrid N d x → V x = false → IsLInfOracleAt h f x) :
    InGrid N d (fearnleySolveMultiSolHV_zeroOracle (N := N) f V) ∧
    V (fearnleySolveMultiSolHV_zeroOracle (N := N) f V) = true := by
  set D := recDepth d
  set W_nat := Fintype.card (Bettor N d D)
  set Q_exp := qExpBound N d D D
  set Q_denom := 2 ^ Q_exp
  have hQpos : 0 < Q_denom := Nat.pos_of_ne_zero (by positivity)
  set bal := canonicalBalOracle (N := N) (d := d) (D := D) hd hN W_nat Q_denom hQpos
  have hsim := recSolveCompressed_simulates hd hN f V W_nat Q_exp D []
    (fun _ hz => by cases hz) (fun h0 => absurd h0 (ne_of_gt (recDepth_pos d)))
    (initCompressedState N d D) (fun _ => 1) (initThresholds N d D) 0
    (initCompressedState_represents N d D)
    (fun _ => by norm_num) (initThresholds_ge_one hN)
    (by simp [W_nat, D])
    (fun _ => ⟨1, by norm_num⟩)
    (by simp [Q_exp, D])
  have heq : fearnleySolveMultiSolHV_zeroOracle (N := N) f V = fearnleySolveMultiSolHV (N := N) f V bal := by
    unfold fearnleySolveMultiSolHV_zeroOracle fearnleySolveMultiSolHV
    dsimp only
    have h1 := hsim.1
    have h2 := hsim.2.1
    dsimp only [D, W_nat, Q_exp, Q_denom, bal] at h1 h2 ⊢
    rw [h1, h2]
    rfl
  rw [heq]
  exact fearnleySolveMultiSolHV_valid hd hN f V h hhGrid hheven hVh horacle bal
    (canonicalBalOracle_isValid hd hN W_nat Q_denom hQpos)

/-- **100% Computable, Zero-Oracle Entropy-Game Contraction Solver**:
Computes a `ValidContractionAnswer G x` for any integer entropy game `G` with zero external oracles! -/
def fearnleyContractionAnswer {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : Fin n → ℚ :=
  let k := fearnleyMeshK G
  let xGrid := fearnleySolveMultiSolHV_zeroOracle (N := 2 ^ k + 1) (d := n)
    (contractionHV_f G) (contractionHV_V G)
  fun i => (canonicalBitWidth G : ℚ) * gridToUnitQ k xGrid i

/-- **Main Theorem (Zero-Oracle Contraction Answer)**:
For EVERY integer entropy game `G : Game (Fin n) (Fin m) (Fin r)` with `0 < n`,
`fearnleyContractionAnswer G` unconditionally satisfies `ValidContractionAnswer G`! -/
theorem fearnleyContractionAnswer_valid {n m r : ℕ} (hn : 0 < n)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    ValidContractionAnswer G (fearnleyContractionAnswer G) := by
  set k := fearnleyMeshK G
  have ⟨⟨h, hhGrid, hheven, hVh, horacle⟩, hsound⟩ := entropyGame_to_multiSolHV G
  have ⟨hxGrid, hxV⟩ := fearnleySolveMultiSolHV_zeroOracle_valid (N := 2 ^ k + 1) hn (Nat.succ_le_succ (Nat.zero_le _))
    (contractionHV_f G) (contractionHV_V G) h hhGrid hheven hVh horacle
  exact hsound _ hxGrid hxV

/-- **Unconditional Zero-Oracle Exact Solver for Integer-Weight Entropy Games** (no oracle input!). -/
def solveIntGameZeroOracle {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    ExactGameSolution G :=
  TM2.BitPolyDyadic.solveIntGameFast G (fearnleyContractionAnswer G)

theorem solveIntGameZeroOracle_correct {n m r : ℕ} (hn : 0 < n)
    (G : Game (Fin n) (Fin m) (Fin r)) :
    let sol := solveIntGameZeroOracle G
    let Mmat := G.roundMatrix sol.despotPolicy sol.tribunePolicy
    ((∀ (τ : TribuneHistoryStrategy G) (i : Fin n),
        historyPayoff G (DespotPolicy.toHistory sol.despotPolicy) τ i ≤ stateRadius Mmat i) ∧
     (∀ (σ : DespotHistoryStrategy G) (i : Fin n),
        stateRadius Mmat i ≤ historyPayoff G σ (TribunePolicy.toHistory sol.tribunePolicy) i)) ∧
    (∀ i : Fin n,
      let p := polyListToPoly (sol.valuePolyCoeffs i)
      p.Monic ∧
      p.natDegree ≤ n ∧
      (p.map (Int.castRingHom ℂ)).IsRoot (stateRadius Mmat i : ℂ) ∧
      (∀ rv : ℝ, (p.map (Int.castRingHom ℂ)).IsRoot (rv : ℂ) → rv ≤ stateRadius Mmat i)) :=
  TM2.BitPolyDyadic.solveIntGameFast_correct G (fearnleyContractionAnswer G) (fearnleyContractionAnswer_valid hn G)

end Fearnley
end EntropyGames
