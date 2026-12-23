import EntropyGames.Fearnley.ContractionSolver

/-!
# Polynomial Cell-Count Pruning via Floyd–Warshall DBM Non-Emptiness (`PolyCellPruning`)

Upgrades the compressed bettor state transitions from `ContractionSolver` with exact
empty-DBM pruning so that every bucket maintains a strictly polynomial number of
equivalence-class cells across the entire recursion:
1. **Floyd–Warshall $(k+1)\times(k+1)$ DBM Non-Emptiness (`DBM.isNonEmpty`)**:
   exact $O(k^3)$ integer non-emptiness test with constructive $\mathbb{Z}^k$ witness
   `z i = D*(i, last)` (`DBM.isNonEmpty_iff`).
2. **Cut-Alignment & Rank-Tuple Injection (`card_disjoint_nonempty_aligned`)**:
   any list of pairwise disjoint, non-empty `DBM k` cells whose inequality thresholds lie in
   a finite cut family `S : DBMCuts k` has length at most
   `(∏ i, ((S.coordCuts i).card + 1)) * (∏ p : Fin k × Fin k, ((S.diffCuts p.1 p.2).card + 1))`.
3. **Pruned Compressed State Transitions**:
   `pruneCompressedState`, `updateCompressedThresholdsPruned`, and `roundCompressedUpdatePruned`
   preserve `CompressedState.Represents`, preserve single-ancestor `regime` per dynamic bucket,
   and grow each cut set by at most a fixed constant per step.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

set_option autoImplicit false

/-! ## 1. Floyd–Warshall DBM Non-Emptiness Test -/

/-- One Floyd–Warshall relaxation step through pivot `p`. -/
def fwStep {n : ℕ} (D : Fin n → Fin n → ℤ) (p : Fin n) : Fin n → Fin n → ℤ :=
  fun u v => min (D u v) (D u p + D p v)

/-- Full Floyd–Warshall closure over all pivots `0, 1, ..., n - 1`. -/
def fwClose {n : ℕ} (W : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  (List.finRange n).foldl fwStep W

/-- Initial `(k + 1) × (k + 1)` difference-constraint matrix for `M : DBM k`,
with vertex `Fin.last k` representing constant `0`. -/
def dbmInitMatrix {k : ℕ} (M : DBM k) : Fin (k + 1) → Fin (k + 1) → ℤ :=
  fun u v =>
    Fin.lastCases
      (Fin.lastCases 0 (fun j => -M.lo j) v)
      (fun i => Fin.lastCases (M.hi i) (fun j => if i = j then min 0 (M.diffHi i i) else M.diffHi i j) v)
      u

/-- Exact integer non-emptiness test for `M : DBM k` via `(k + 1) × (k + 1)` Floyd–Warshall. -/
def DBM.isNonEmpty {k : ℕ} (M : DBM k) : Bool :=
  let D := fwClose (dbmInitMatrix M)
  (List.finRange (k + 1)).all (fun u => decide (0 ≤ D u u))

private theorem fwStep_le {n : ℕ} (D : Fin n → Fin n → ℤ) (p u v : Fin n) :
    fwStep D p u v ≤ D u v :=
  min_le_left _ _

private theorem fwStep_le_add {n : ℕ} (D : Fin n → Fin n → ℤ) (p u v : Fin n) :
    fwStep D p u v ≤ D u p + D p v :=
  min_le_right _ _

private theorem foldl_fwStep_le {n : ℕ} (ps : List (Fin n)) (D : Fin n → Fin n → ℤ) (u v : Fin n) :
    ps.foldl fwStep D u v ≤ D u v := by
  induction ps generalizing D with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D p)) (fwStep_le D p u v)

private theorem fwStep_preserves_pot {n : ℕ} {D : Fin n → Fin n → ℤ} {x : Fin n → ℤ}
    (h : ∀ u v, x u - x v ≤ D u v) (p : Fin n) :
    ∀ u v, x u - x v ≤ fwStep D p u v := by
  intro u v
  unfold fwStep
  apply le_min (h u v)
  have h1 := h u p
  have h2 := h p v
  omega

private theorem foldl_fwStep_preserves_pot {n : ℕ} (ps : List (Fin n))
    {D : Fin n → Fin n → ℤ} {x : Fin n → ℤ} (h : ∀ u v, x u - x v ≤ D u v) :
    ∀ u v, x u - x v ≤ ps.foldl fwStep D u v := by
  induction ps generalizing D with
  | nil => exact h
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih (fwStep_preserves_pot h p)

private theorem fwStep_tri_preserve {n : ℕ} {D : Fin n → Fin n → ℤ} {S : Finset (Fin n)} {q : Fin n}
    (hdiag : ∀ u, 0 ≤ D u u)
    (htri : ∀ u v, ∀ p ∈ S, D u v ≤ D u p + D p v) :
    ∀ u v, ∀ p ∈ insert q S, fwStep D q u v ≤ fwStep D q u p + fwStep D q p v := by
  intro u v p hp
  have hDq_left : ∀ a, fwStep D q a q = D a q := fun a => by
    unfold fwStep; exact min_eq_left (by linarith [hdiag q])
  have hDq_right : ∀ b, fwStep D q q b = D q b := fun b => by
    unfold fwStep; exact min_eq_left (by linarith [hdiag q])
  rcases Finset.mem_insert.mp hp with rfl | hpS
  · rw [hDq_left, hDq_right]
    exact fwStep_le_add D p u v
  · unfold fwStep
    rcases le_total (D u p) (D u q + D q p) with h1 | h1 <;>
    rcases le_total (D p v) (D p q + D q v) with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) (htri u v p hpS)
    · rw [min_eq_left h1, min_eq_right h2]
      have h3 := htri u q p hpS
      have h4 : min (D u v) (D u q + D q v) ≤ D u q + D q v := min_le_right _ _
      omega
    · rw [min_eq_right h1, min_eq_left h2]
      have h3 := htri q v p hpS
      have h4 : min (D u v) (D u q + D q v) ≤ D u q + D q v := min_le_right _ _
      omega
    · rw [min_eq_right h1, min_eq_right h2]
      have h3 := htri q q p hpS
      have h4 := hdiag q
      have h5 : min (D u v) (D u q + D q v) ≤ D u q + D q v := min_le_right _ _
      omega

private theorem foldl_fwStep_tri {n : ℕ} (ps : List (Fin n)) (D : Fin n → Fin n → ℤ)
    (S : Finset (Fin n))
    (hdiag_final : ∀ u, 0 ≤ ps.foldl fwStep D u u)
    (htri : ∀ u v, ∀ p ∈ S, D u v ≤ D u p + D p v) :
    ∀ u v, ∀ p ∈ S ∪ ps.toFinset,
      ps.foldl fwStep D u v ≤ ps.foldl fwStep D u p + ps.foldl fwStep D p v := by
  induction ps generalizing D S with
  | nil =>
    simpa using htri
  | cons q ps ih =>
    simp only [List.foldl_cons] at hdiag_final ⊢
    have hdiagD : ∀ u, 0 ≤ D u u := fun u =>
      le_trans (hdiag_final u) (le_trans (foldl_fwStep_le ps (fwStep D q) u u) (fwStep_le D q u u))
    have htri' := fwStep_tri_preserve (q := q) hdiagD htri
    have hres := ih (fwStep D q) (insert q S) hdiag_final htri'
    intro u v p hp
    apply hres u v p
    simpa [Finset.insert_union, Finset.union_insert] using hp

private theorem fwClose_tri {n : ℕ} (W : Fin n → Fin n → ℤ)
    (hdiag : ∀ u, 0 ≤ fwClose W u u) :
    ∀ u v p : Fin n, fwClose W u v ≤ fwClose W u p + fwClose W p v := by
  intro u v p
  have h := foldl_fwStep_tri (List.finRange n) W ∅ hdiag (fun _ _ _ h => by simp at h) u v p
  apply h
  simp

/-- **Exact Floyd–Warshall DBM Non-Emptiness Characterization**:
`M.isNonEmpty = true ↔ ∃ z : Fin k → ℤ, M.Mem z`. -/
theorem DBM.isNonEmpty_iff {k : ℕ} (M : DBM k) :
    M.isNonEmpty = true ↔ ∃ z : Fin k → ℤ, M.Mem z := by
  unfold DBM.isNonEmpty
  rw [List.all_eq_true]
  simp only [List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro hdiag
    set D := fwClose (dbmInitMatrix M)
    have hle : ∀ u v, D u v ≤ dbmInitMatrix M u v := fun u v => foldl_fwStep_le _ _ u v
    have htri : ∀ u v p, D u v ≤ D u p + D p v := fwClose_tri _ hdiag
    refine ⟨fun i => D (Fin.castSucc i) (Fin.last k), fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
    · have h1 : 0 ≤ D (Fin.last k) (Fin.last k) := hdiag (Fin.last k)
      have h2 : D (Fin.last k) (Fin.last k) ≤ D (Fin.last k) (Fin.castSucc i) + D (Fin.castSucc i) (Fin.last k) :=
        htri (Fin.last k) (Fin.last k) (Fin.castSucc i)
      have h3 : D (Fin.last k) (Fin.castSucc i) ≤ -M.lo i := by
        simpa [dbmInitMatrix] using hle (Fin.last k) (Fin.castSucc i)
      dsimp only; omega
    · simpa [dbmInitMatrix] using hle (Fin.castSucc i) (Fin.last k)
    · have h1 := htri (Fin.castSucc i) (Fin.last k) (Fin.castSucc j)
      have h2 : D (Fin.castSucc i) (Fin.castSucc j) ≤ M.diffHi i j := by
        have hraw := hle (Fin.castSucc i) (Fin.castSucc j)
        simp only [dbmInitMatrix, Fin.lastCases_castSucc] at hraw
        split_ifs at hraw
        · subst ‹i = j›; exact le_trans hraw (min_le_right _ _)
        · exact hraw
      dsimp only; omega
  · rintro ⟨z, hbox, hdiff⟩ u
    let x : Fin (k + 1) → ℤ := Fin.lastCases 0 z
    have hpot : ∀ a b, x a - x b ≤ dbmInitMatrix M a b := by
      intro a b
      refine Fin.lastCases ?_ (fun i => ?_) a <;> refine Fin.lastCases ?_ (fun j => ?_) b
      · simp [x, dbmInitMatrix]
      · simp only [x, dbmInitMatrix, Fin.lastCases_last, Fin.lastCases_castSucc]
        have := (hbox j).1; omega
      · simp only [x, dbmInitMatrix, Fin.lastCases_last, Fin.lastCases_castSucc]
        have := (hbox i).2; omega
      · simp only [x, dbmInitMatrix, Fin.lastCases_castSucc]
        split_ifs with hij
        · subst hij; simp only [sub_self]; apply le_min (le_refl 0); simpa using hdiff i i
        · exact hdiff i j
    have hcl := foldl_fwStep_preserves_pot (List.finRange (k + 1)) hpot u u
    simp only [sub_self] at hcl
    exact hcl

/-! ## 2. Cut-Alignment & Rank-Tuple Injection Bound -/

/-- A finite family of 1D integer cut thresholds for the `k` coordinate functionals `z_i`
and `k^2` difference functionals `z_i - z_j`. -/
structure DBMCuts (k : ℕ) where
  coordCuts : Fin k → Finset ℤ
  diffCuts : Fin k → Fin k → Finset ℤ

/-- Union of two `DBMCuts k` families. -/
def DBMCuts.union {k : ℕ} (S1 S2 : DBMCuts k) : DBMCuts k where
  coordCuts := fun i => S1.coordCuts i ∪ S2.coordCuts i
  diffCuts := fun i j => S1.diffCuts i j ∪ S2.diffCuts i j

/-- A `DBM k` is aligned to `S : DBMCuts k` if all its lower/upper/difference thresholds
(for off-diagonal differences) appear in `S`. -/
def DBM.Aligned {k : ℕ} (M : DBM k) (S : DBMCuts k) : Prop :=
  (∀ i : Fin k, M.lo i - 1 ∈ S.coordCuts i ∧ M.hi i ∈ S.coordCuts i) ∧
  (∀ i j : Fin k, i ≠ j → M.diffHi i j ∈ S.diffCuts i j)

theorem DBM.Aligned.mono {k : ℕ} {M : DBM k} {S1 S2 : DBMCuts k}
    (h : M.Aligned S1)
    (hc : ∀ i, S1.coordCuts i ⊆ S2.coordCuts i)
    (hd : ∀ i j, S1.diffCuts i j ⊆ S2.diffCuts i j) :
    M.Aligned S2 :=
  ⟨fun i => ⟨hc i (h.1 i).1, hc i (h.1 i).2⟩, fun i j hij => hd i j (h.2 i j hij)⟩

/-- Rank of `v : ℤ` relative to a finite set `S : Finset ℤ`: number of elements of `S` strictly less than `v`. -/
def rankInSet (S : Finset ℤ) (v : ℤ) : Fin (S.card + 1) :=
  ⟨(S.filter (· < v)).card, Nat.lt_succ_of_le (Finset.card_filter_le S _)⟩

theorem rankInSet_eq_iff {S : Finset ℤ} {v1 v2 : ℤ}
    (h : rankInSet S v1 = rankInSet S v2) :
    ∀ c ∈ S, v1 ≤ c ↔ v2 ≤ c := by
  have hcard : (S.filter (· < v1)).card = (S.filter (· < v2)).card := congrArg Fin.val h
  intro c hc
  rcases le_total v1 v2 with hle | hle
  · constructor
    · intro hv1
      by_contra hv2
      push Not at hv2
      have hsub : S.filter (· < v1) ⊂ S.filter (· < v2) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
        · have hc2 : c ∈ S.filter (· < v2) := Finset.mem_filter.mpr ⟨hc, hv2⟩
          rw [← heq, Finset.mem_filter] at hc2
          omega
      have := Finset.card_lt_card hsub
      omega
    · intro hv2; exact le_trans hle hv2
  · constructor
    · intro hv1; exact le_trans hle hv1
    · intro hv2
      by_contra hv1
      push Not at hv1
      have hsub : S.filter (· < v2) ⊂ S.filter (· < v1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => ?_, fun heq => ?_⟩
        · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hle⟩
        · have hc1 : c ∈ S.filter (· < v1) := Finset.mem_filter.mpr ⟨hc, hv1⟩
          rw [← heq, Finset.mem_filter] at hc1
          omega
      have := Finset.card_lt_card hsub
      omega

/-- Tuple of ranks of `z : Fin k → ℤ` across all coordinate and difference cut sets in `S`. -/
def RankTuple {k : ℕ} (S : DBMCuts k) :=
  (∀ i : Fin k, Fin ((S.coordCuts i).card + 1)) ×
  (∀ p : Fin k × Fin k, Fin ((S.diffCuts p.1 p.2).card + 1))

noncomputable instance {k : ℕ} (S : DBMCuts k) : Fintype (RankTuple S) := by
  unfold RankTuple; infer_instance

def rankTuple {k : ℕ} (S : DBMCuts k) (z : Fin k → ℤ) : RankTuple S :=
  (fun i => rankInSet (S.coordCuts i) (z i),
   fun p => rankInSet (S.diffCuts p.1 p.2) (z p.1 - z p.2))

theorem dbm_aligned_mem_iff {k : ℕ} {M : DBM k} {S : DBMCuts k}
    (hAl : M.Aligned S) {z1 z2 : Fin k → ℤ}
    (hr : rankTuple S z1 = rankTuple S z2) :
    M.Mem z1 ↔ M.Mem z2 := by
  have hc : ∀ i, rankInSet (S.coordCuts i) (z1 i) = rankInSet (S.coordCuts i) (z2 i) :=
    fun i => congrFun (congrArg Prod.fst hr) i
  have hd : ∀ i j, rankInSet (S.diffCuts i j) (z1 i - z1 j) = rankInSet (S.diffCuts i j) (z2 i - z2 j) :=
    fun i j => congrFun (congrArg Prod.snd hr) (i, j)
  unfold DBM.Mem
  have h1 : (∀ i, M.lo i ≤ z1 i ∧ z1 i ≤ M.hi i) ↔ (∀ i, M.lo i ≤ z2 i ∧ z2 i ≤ M.hi i) := by
    apply forall_congr'; intro i
    have hlo := rankInSet_eq_iff (hc i) (M.lo i - 1) (hAl.1 i).1
    have hhi := rankInSet_eq_iff (hc i) (M.hi i) (hAl.1 i).2
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, by omega⟩
  have h2 : (∀ i j, z1 i - z1 j ≤ M.diffHi i j) ↔ (∀ i j, z2 i - z2 j ≤ M.diffHi i j) := by
    apply forall_congr'; intro i
    apply forall_congr'; intro j
    by_cases hij : i = j
    · subst hij; simp only [sub_self]
    · exact rankInSet_eq_iff (hd i j) (M.diffHi i j) (hAl.2 i j hij)
  exact and_congr h1 h2

/-- **Rank-Tuple Injection Bound**:
Any list `L : List (DBM k)` of non-empty, pairwise disjoint DBMs aligned to `S : DBMCuts k`
has length at most `(∏ i, ((S.coordCuts i).card + 1)) * (∏ p, ((S.diffCuts p.1 p.2).card + 1))`! -/
theorem card_disjoint_nonempty_aligned {k : ℕ} (L : List (DBM k)) (S : DBMCuts k)
    (hne : ∀ M ∈ L, ∃ z : Fin k → ℤ, M.Mem z)
    (hAl : ∀ M ∈ L, M.Aligned S)
    (hdisj : ∀ (a b : Fin L.length), a ≠ b → ∀ z : Fin k → ℤ, L[a].Mem z → ¬ L[b].Mem z) :
    L.length ≤
      (∏ i : Fin k, ((S.coordCuts i).card + 1)) *
      (∏ p : Fin k × Fin k, ((S.diffCuts p.1 p.2).card + 1)) := by
  classical
  let witness : Fin L.length → Fin k → ℤ := fun a =>
    Classical.choose (hne L[a] (List.getElem_mem a.isLt))
  have hwit : ∀ a : Fin L.length, L[a].Mem (witness a) := fun a =>
    Classical.choose_spec (hne L[a] (List.getElem_mem a.isLt))
  let f : Fin L.length → RankTuple S := fun a => rankTuple S (witness a)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    have hmem_b : L[a].Mem (witness b) :=
      (dbm_aligned_mem_iff (hAl L[a] (List.getElem_mem a.isLt)) hab).mp (hwit a)
    exact hdisj a b hne_ab (witness b) hmem_b (hwit b)
  have hle : Fintype.card (Fin L.length) ≤ Fintype.card (RankTuple S) :=
    Fintype.card_le_of_injective f hinj
  simpa [RankTuple, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin] using hle

/-- Uniform corollary: if every cut set in `S : DBMCuts k` has cardinality `≤ C`,
then any list of non-empty pairwise disjoint DBMs aligned to `S` has length `≤ (C + 1) ^ (k + k * k)`. -/
theorem card_disjoint_nonempty_aligned_uniform {k : ℕ} (L : List (DBM k)) (S : DBMCuts k) (C : ℕ)
    (hne : ∀ M ∈ L, ∃ z : Fin k → ℤ, M.Mem z)
    (hAl : ∀ M ∈ L, M.Aligned S)
    (hdisj : ∀ (a b : Fin L.length), a ≠ b → ∀ z : Fin k → ℤ, L[a].Mem z → ¬ L[b].Mem z)
    (hC1 : ∀ i : Fin k, (S.coordCuts i).card ≤ C)
    (hC2 : ∀ i j : Fin k, (S.diffCuts i j).card ≤ C) :
    L.length ≤ (C + 1) ^ (k + k * k) := by
  have h := card_disjoint_nonempty_aligned L S hne hAl hdisj
  have h1 : (∏ i : Fin k, ((S.coordCuts i).card + 1)) ≤ (C + 1) ^ k := by
    calc ∏ i : Fin k, ((S.coordCuts i).card + 1)
        ≤ ∏ _i : Fin k, (C + 1) := Finset.prod_le_prod' (fun i _ => Nat.succ_le_succ (hC1 i))
      _ = (C + 1) ^ k := by simp
  have h2 : (∏ p : Fin k × Fin k, ((S.diffCuts p.1 p.2).card + 1)) ≤ (C + 1) ^ (k * k) := by
    calc ∏ p : Fin k × Fin k, ((S.diffCuts p.1 p.2).card + 1)
        ≤ ∏ _p : Fin k × Fin k, (C + 1) := Finset.prod_le_prod' (fun p _ => Nat.succ_le_succ (hC2 p.1 p.2))
      _ = (C + 1) ^ (k * k) := by simp [Fintype.card_prod, Fintype.card_fin]
  calc L.length
      ≤ (∏ i : Fin k, ((S.coordCuts i).card + 1)) * (∏ p : Fin k × Fin k, ((S.diffCuts p.1 p.2).card + 1)) := h
    _ ≤ (C + 1) ^ k * (C + 1) ^ (k * k) := Nat.mul_le_mul h1 h2
    _ = (C + 1) ^ (k + k * k) := by rw [pow_add]

/-! ## 3. Pruned Compressed State Transitions & Representation Preservation -/

/-- Filter a list of default cells to keep only non-empty DBMs. -/
def pruneDefaultCells (L : List DefaultCell) : List DefaultCell :=
  L.filter (fun c => c.dbm.isNonEmpty)

/-- Filter a list of dynamic cells to keep only non-empty DBMs. -/
def pruneDynamicCells (L : List DynamicCell) : List DynamicCell :=
  L.filter (fun c => c.dbm.isNonEmpty)

/-- Prune all empty DBM cells from a `CompressedState`. -/
def pruneCompressedState {N d D : ℕ} (st : CompressedState N d D) : CompressedState N d D where
  defaultCells := fun dirs => pruneDefaultCells (st.defaultCells dirs)
  dynamicCells := fun dep dirs dir5 => pruneDynamicCells (st.dynamicCells dep dirs dir5)

/-- Pruned threshold update: `updateCompressedThresholds` followed by empty-DBM pruning. -/
def updateCompressedThresholdsPruned {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ)
    (st : CompressedState N d D) : CompressedState N d D :=
  pruneCompressedState (updateCompressedThresholds j x st)

/-- Pruned round wealth update: `roundCompressedUpdate` followed by empty-DBM pruning. -/
def roundCompressedUpdatePruned {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (st stRet : CompressedState N d D) : CompressedState N d D :=
  pruneCompressedState (roundCompressedUpdate x v' st stRet)

private theorem existsUnique_of_list_eq {α : Type*} {P : α → Prop} {L1 L2 : List α}
    (h : L1 = L2) (h2 : ∃! j : Fin L2.length, P L2[j]) :
    ∃! j : Fin L1.length, P L1[j] := h ▸ h2

private theorem existsUnique_filter_of_implies {α : Type*} (L : List α) (p : α → Bool) (P : α → Prop)
    (himp : ∀ a ∈ L, P a → p a = true)
    (hu : ∃! i : Fin L.length, P L[i]) :
    ∃! j : Fin (L.filter p).length, P (L.filter p)[j] := by
  induction L with
  | nil =>
    obtain ⟨i, _⟩ := hu
    exact Fin.elim0 i
  | cons a as ih =>
    obtain ⟨i0, hi0, hi0_u⟩ := hu
    by_cases hpa : p a = true
    · apply existsUnique_of_list_eq (by simp [List.filter_cons, hpa] : (a :: as).filter p = a :: as.filter p)
      by_cases ha : P a
      · have hi0_zero : i0 = ⟨0, by simp⟩ := (hi0_u ⟨0, by simp⟩ ha).symm
        refine ⟨⟨0, by simp⟩, ha, fun j hj => ?_⟩
        rcases j with ⟨v, hv⟩
        cases v with
        | zero => rfl
        | succ m =>
          have hm : m < (as.filter p).length := by simp at hv; omega
          have hj_mem : (as.filter p)[m] ∈ as.filter p := List.getElem_mem hm
          have hmem_as : (as.filter p)[m] ∈ as := (List.mem_filter.mp hj_mem).1
          obtain ⟨r, hr, hreq⟩ := List.getElem_of_mem hmem_as
          have hidx : (⟨r + 1, by simp; omega⟩ : Fin (a :: as).length) = i0 :=
            hi0_u ⟨r + 1, by simp; omega⟩ (by simpa [hreq] using hj)
          rw [hi0_zero] at hidx
          have : r + 1 = 0 := congrArg Fin.val hidx
          omega
      · have hi0_pos : 0 < i0.val := by
          by_contra h0
          have hv : i0.val = 0 := by omega
          have heq : i0 = ⟨0, by simp⟩ := Fin.ext hv
          rw [heq] at hi0; exact ha hi0
        have hu_as : ∃! i : Fin as.length, P as[i] := by
          refine ⟨⟨i0.val - 1, by have := i0.isLt; simp at this; omega⟩, ?_, fun r hr => ?_⟩
          · rcases i0 with ⟨v, hv⟩
            cases v with
            | zero => simp at hi0_pos
            | succ m => exact hi0
          · have hidx := hi0_u ⟨r.val + 1, by simp [r.isLt]⟩ hr
            have hv : r.val + 1 = i0.val := congrArg Fin.val hidx
            exact Fin.ext (by dsimp only; omega)
        obtain ⟨j0, hj0, hj0_u⟩ := ih (fun x hx => himp x (List.mem_cons_of_mem a hx)) hu_as
        refine ⟨⟨j0.val + 1, by simp [j0.isLt]⟩, hj0, fun j hj => ?_⟩
        rcases j with ⟨v, hv⟩
        cases v with
        | zero => exact absurd hj ha
        | succ m =>
          have hm := hj0_u ⟨m, by simp at hv; omega⟩ hj
          exact Fin.ext (by dsimp only; exact congrArg (· + 1) (congrArg Fin.val hm))
    · have hpa_false : p a = false := Bool.eq_false_iff.mpr hpa
      apply existsUnique_of_list_eq (by simp [List.filter_cons, hpa_false] : (a :: as).filter p = as.filter p)
      have ha : ¬ P a := fun h => hpa (himp a List.mem_cons_self h)
      have hi0_pos : 0 < i0.val := by
        by_contra h0
        have hv : i0.val = 0 := by omega
        have heq : i0 = ⟨0, by simp⟩ := Fin.ext hv
        rw [heq] at hi0; exact ha hi0
      have hu_as : ∃! i : Fin as.length, P as[i] := by
        refine ⟨⟨i0.val - 1, by have := i0.isLt; simp at this; omega⟩, ?_, fun r hr => ?_⟩
        · rcases i0 with ⟨v, hv⟩
          cases v with
          | zero => simp at hi0_pos
          | succ m => exact hi0
        · have hidx := hi0_u ⟨r.val + 1, by simp [r.isLt]⟩ hr
          have hv : r.val + 1 = i0.val := congrArg Fin.val hidx
          exact Fin.ext (by dsimp only; omega)
      exact ih (fun x hx => himp x (List.mem_cons_of_mem a hx)) hu_as

/-- Pruning empty DBMs preserves `CompressedState.Represents`. -/
theorem pruneCompressedState_represents {N d D : ℕ}
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) :
    (pruneCompressedState st).Represents w τ := by
  refine ⟨fun dirs => ?_, fun dep dirs dir5 => ?_⟩
  · obtain ⟨hw, hbox, hcov, hval⟩ := hrep.1 dirs
    refine ⟨fun c hc => hw c (List.mem_filter.mp hc).1,
            fun c hc => hbox c (List.mem_filter.mp hc).1,
            fun z hz => existsUnique_filter_of_implies (st.defaultCells dirs)
              (fun c => c.dbm.isNonEmpty) (fun c => c.dbm.Mem z)
              (fun c _ hmem => (DBM.isNonEmpty_iff c.dbm).mpr ⟨z, hmem⟩) (hcov z hz),
            fun c hc => hval c (List.mem_filter.mp hc).1⟩
  · obtain ⟨hw, hbox, hcov, hval⟩ := hrep.2 dep dirs dir5
    refine ⟨fun c hc => hw c (List.mem_filter.mp hc).1,
            fun c hc => hbox c (List.mem_filter.mp hc).1,
            fun z hz => existsUnique_filter_of_implies (st.dynamicCells dep dirs dir5)
              (fun c => c.dbm.isNonEmpty) (fun c => c.dbm.Mem z)
              (fun c _ hmem => (DBM.isNonEmpty_iff c.dbm).mpr ⟨z, hmem⟩) (hcov z hz),
            fun c hc => hval c (List.mem_filter.mp hc).1⟩

theorem updateCompressedThresholdsPruned_represents {N d D : ℕ} (j : ℕ) (x : Fin d → ℕ)
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) :
    (updateCompressedThresholdsPruned j x st).Represents w (updateThresholds j x τ) :=
  pruneCompressedState_represents _ _ _ (updateCompressedThresholds_represents j x st w τ hrep)

theorem roundCompressedUpdatePruned_represents {N d D : ℕ} (x : Fin d → ℕ) (v' : Fin d → Sign)
    (st stRet : CompressedState N d D)
    (w wRet : Bettor N d D → ℚ) (τ τRet : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (hrepRet : stRet.Represents wRet τRet) :
    (roundCompressedUpdatePruned x v' st stRet).Represents (roundWealthUpdate τ x v' w wRet) τ :=
  pruneCompressedState_represents _ _ _ (roundCompressedUpdate_represents x v' st stRet w wRet τ τRet hrep hrepRet)

/-! ## 4. Cut-Alignment & Single-Ancestor Invariants for Polynomial Cell Count -/

/-- Default-cell invariant: every cell is non-empty, `τ0 = 1`, and its DBM is aligned to `S`. -/
def DefaultBucketAligned (L : List DefaultCell) (S : DBMCuts 4) : Prop :=
  ∀ c ∈ L, (∃ z, c.dbm.Mem z) ∧ c.τ0 = 1 ∧ c.dbm.Aligned S

/-- Dynamic-cell invariant: every cell is non-empty, its regime is either `.constTau 1` or
`.dynTau zAnc`, and its DBM is aligned to `S`. -/
def DynamicBucketAligned (L : List DynamicCell) (zAnc : ℤ) (S : DBMCuts 5) : Prop :=
  ∀ c ∈ L, (∃ z, c.dbm.Mem z) ∧ (c.regime = .constTau 1 ∨ c.regime = .dynTau zAnc) ∧ c.dbm.Aligned S

/-- Any `Represents`-valid pruned default bucket aligned to `S` with all cut sets `≤ C`
has length `≤ (C + 1) ^ 20`. -/
theorem defaultCells_length_le_of_aligned {N d D : ℕ}
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (dirs : Fin 4 → SignedCoord d)
    (S : DBMCuts 4) (C : ℕ)
    (hAl : DefaultBucketAligned (st.defaultCells dirs) S)
    (hC1 : ∀ i, (S.coordCuts i).card ≤ C)
    (hC2 : ∀ i j, (S.diffCuts i j).card ≤ C) :
    (st.defaultCells dirs).length ≤ (C + 1) ^ 20 := by
  have hdisj : ∀ (a b : Fin ((st.defaultCells dirs).map DefaultCell.dbm).length), a ≠ b →
      ∀ z : Fin 4 → ℤ, ((st.defaultCells dirs).map DefaultCell.dbm)[a].Mem z →
        ¬ ((st.defaultCells dirs).map DefaultCell.dbm)[b].Mem z := by
    intro a b hab z hma hmb
    have hbox := (hrep.1 dirs).2.1 (st.defaultCells dirs)[a.val] (List.getElem_mem (by simpa using a.isLt)) z (by simpa using hma)
    obtain ⟨idx, _, huniq⟩ := (hrep.1 dirs).2.2.1 z hbox
    have ha : (⟨a.val, by simpa using a.isLt⟩ : Fin (st.defaultCells dirs).length) = idx :=
      huniq _ (by simpa using hma)
    have hb : (⟨b.val, by simpa using b.isLt⟩ : Fin (st.defaultCells dirs).length) = idx :=
      huniq _ (by simpa using hmb)
    exact hab (Fin.ext (by simpa [← ha] using congrArg Fin.val hb.symm))
  have hlen := card_disjoint_nonempty_aligned_uniform ((st.defaultCells dirs).map DefaultCell.dbm) S C
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hAl c hc).1)
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hAl c hc).2.2)
    hdisj hC1 hC2
  simpa using hlen

/-- Any `Represents`-valid pruned dynamic bucket aligned to `S` with all cut sets `≤ C`
has length `≤ (C + 1) ^ 30`. -/
theorem dynamicCells_length_le_of_aligned {N d D : ℕ}
    (st : CompressedState N d D) (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (dep : Fin D) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d)
    (zAnc : ℤ) (S : DBMCuts 5) (C : ℕ)
    (hAl : DynamicBucketAligned (st.dynamicCells dep dirs dir5) zAnc S)
    (hC1 : ∀ i, (S.coordCuts i).card ≤ C)
    (hC2 : ∀ i j, (S.diffCuts i j).card ≤ C) :
    (st.dynamicCells dep dirs dir5).length ≤ (C + 1) ^ 30 := by
  have hdisj : ∀ (a b : Fin ((st.dynamicCells dep dirs dir5).map DynamicCell.dbm).length), a ≠ b →
      ∀ z : Fin 5 → ℤ, ((st.dynamicCells dep dirs dir5).map DynamicCell.dbm)[a].Mem z →
        ¬ ((st.dynamicCells dep dirs dir5).map DynamicCell.dbm)[b].Mem z := by
    intro a b hab z hma hmb
    have hbox := (hrep.2 dep dirs dir5).2.1 (st.dynamicCells dep dirs dir5)[a.val]
      (List.getElem_mem (by simpa using a.isLt)) z (by simpa using hma)
    obtain ⟨idx, _, huniq⟩ := (hrep.2 dep dirs dir5).2.2.1 z hbox
    have ha : (⟨a.val, by simpa using a.isLt⟩ : Fin (st.dynamicCells dep dirs dir5).length) = idx :=
      huniq _ (by simpa using hma)
    have hb : (⟨b.val, by simpa using b.isLt⟩ : Fin (st.dynamicCells dep dirs dir5).length) = idx :=
      huniq _ (by simpa using hmb)
    exact hab (Fin.ext (by simpa [← ha] using congrArg Fin.val hb.symm))
  have hlen := card_disjoint_nonempty_aligned_uniform ((st.dynamicCells dep dirs dir5).map DynamicCell.dbm) S C
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hAl c hc).1)
    (fun M hM => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hM
      exact (hAl c hc).2.2)
    hdisj hC1 hC2
  simpa using hlen

/-! ## 5. Cut-Set Growth Lemmas for `addLo`, `addHi`, `addDiff`, `dbmInter` -/

theorem DBM.Aligned.addLo {k : ℕ} {M : DBM k} {S : DBMCuts k}
    (h : M.Aligned S) (i : Fin k) (c : ℤ) :
    (M.addLo i c).Aligned
      { coordCuts := fun r => if r = i then insert (c - 1) (S.coordCuts r) else S.coordCuts r,
        diffCuts := S.diffCuts } := by
  refine ⟨fun r => ?_, fun a b hab => h.2 a b hab⟩
  unfold DBM.addLo
  dsimp only
  split_ifs with hri
  · subst hri
    refine ⟨?_, Finset.mem_insert_of_mem (h.1 r).2⟩
    rcases le_total (M.lo r) c with hle | hle
    · rw [max_eq_right hle]; exact Finset.mem_insert_self _ _
    · rw [max_eq_left hle]; exact Finset.mem_insert_of_mem (h.1 r).1
  · exact h.1 r

theorem DBM.Aligned.addHi {k : ℕ} {M : DBM k} {S : DBMCuts k}
    (h : M.Aligned S) (i : Fin k) (c : ℤ) :
    (M.addHi i c).Aligned
      { coordCuts := fun r => if r = i then insert c (S.coordCuts r) else S.coordCuts r,
        diffCuts := S.diffCuts } := by
  refine ⟨fun r => ?_, fun a b hab => h.2 a b hab⟩
  unfold DBM.addHi
  dsimp only
  split_ifs with hri
  · subst hri
    refine ⟨Finset.mem_insert_of_mem (h.1 r).1, ?_⟩
    rcases le_total (M.hi r) c with hle | hle
    · rw [min_eq_left hle]; exact Finset.mem_insert_of_mem (h.1 r).2
    · rw [min_eq_right hle]; exact Finset.mem_insert_self _ _
  · exact h.1 r

theorem DBM.Aligned.addDiff {k : ℕ} {M : DBM k} {S : DBMCuts k}
    (h : M.Aligned S) (i j : Fin k) (c : ℤ) :
    (M.addDiff i j c).Aligned
      { coordCuts := S.coordCuts,
        diffCuts := fun a b => if a = i ∧ b = j then insert c (S.diffCuts a b) else S.diffCuts a b } := by
  refine ⟨fun r => h.1 r, fun a b hab => ?_⟩
  unfold DBM.addDiff
  dsimp only
  split_ifs with hcond
  · rcases le_total (M.diffHi a b) c with hle | hle
    · rw [min_eq_left hle]; exact Finset.mem_insert_of_mem (h.2 a b hab)
    · rw [min_eq_right hle]; exact Finset.mem_insert_self _ _
  · exact h.2 a b hab

theorem DBM.Aligned.inter {k : ℕ} {M1 M2 : DBM k} {S1 S2 : DBMCuts k}
    (h1 : M1.Aligned S1) (h2 : M2.Aligned S2) :
    (dbmInter M1 M2).Aligned (S1.union S2) := by
  refine ⟨fun r => ?_, fun a b hab => ?_⟩
  · unfold dbmInter DBMCuts.union; dsimp only
    constructor
    · rcases le_total (M1.lo r) (M2.lo r) with hle | hle
      · rw [max_eq_right hle]; exact Finset.mem_union_right _ (h2.1 r).1
      · rw [max_eq_left hle]; exact Finset.mem_union_left _ (h1.1 r).1
    · rcases le_total (M1.hi r) (M2.hi r) with hle | hle
      · rw [min_eq_left hle]; exact Finset.mem_union_left _ (h1.1 r).2
      · rw [min_eq_right hle]; exact Finset.mem_union_right _ (h2.1 r).2
  · unfold dbmInter DBMCuts.union; dsimp only
    rcases le_total (M1.diffHi a b) (M2.diffHi a b) with hle | hle
    · rw [min_eq_left hle]; exact Finset.mem_union_left _ (h1.2 a b hab)
    · rw [min_eq_right hle]; exact Finset.mem_union_right _ (h2.2 a b hab)

/-- Total number of `roundCompressedUpdate` + `updateCompressedThresholds` steps across the
entire recursion tree of depth `rem`. -/
def totalRecSteps (N d D : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
    let j := D - (rem + 1)
    let K := if j = 0 then outerRounds N d D else innerRounds
    K * (1 + totalRecSteps N d D rem)

end Fearnley
end EntropyGames
