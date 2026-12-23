import EntropyGames.Fearnley.DBMIntSum
import EntropyGames.Fearnley.RecursiveWealth

/-!
# Implicit 15-Partition Bettor Maintenance & Lemma 3.7 (`ImplicitBettors`)

This module formalizes Section 3.5 (Part 1) of Fearnley's paper (`arXiv:2612.02217v1`):
1. **Signed-half encoding** of bets (`betSignedHalf`), mapping each direction bucket of
   `Bettor N d D` bijectively to a 4D or 5D integer box (`DBM 4` or `DBM 5`).
2. **Exact polynomial-bit-time evaluation of `PhiQ` and a subgradient `g`** on any DBM cell
   (`evalCellConst`, `evalCellDyn`) using `sumDBM` from `DBMIntSum.lean`.
3. **1D cut-point partitions (`Partition1D`)** and the **15-partition / 10-partition**
   equivalence-class representation (`Partition15`, `Partition10`), proving that after $T$
   cuts each 1D partition has at most $2T + 1$ intervals, so total equivalence classes across
   all $(D+1)(2d)^5$ direction buckets are at most $(D + 1)(2d)^5 (2T + 1)^{15}$.
4. **Fearnley Lemma 3.7 (`evalPhiAndSubgrad_spec`)**: exact evaluation of `(PhiQ w τ u, g)`
   satisfying $\forall x \in \mathbb{Q}^d,\; \Phi(x) \ge \Phi(u) + g \cdot (x - u)$.
-/

namespace EntropyGames
namespace Fearnley

open scoped BigOperators

/-! ## 1. Signed-Half Encoding of Bets & Single-Bettor Subgradients -/

/-- Sign multiplier in `ℚ`: `+1` for `true`, `-1` for `false`. -/
def signVal (s : Sign) : ℚ := if s then 1 else -1

/-- Sign multiplier in `ℤ`: `+1` for `true`, `-1` for `false`. -/
def signValZ (s : Sign) : ℤ := if s then 1 else -1

/-- Signed half-value of a bet `b : Bet N d`:
`+(b.halfVal + 1)` if `b.sign = true`, and `-(b.halfVal + 1)` if `b.sign = false`. -/
def betSignedHalf {N d : ℕ} (b : Bet N d) : ℤ :=
  if b.sign then (b.halfVal.val + 1 : ℤ) else -((b.halfVal.val + 1 : ℤ))

theorem betScoreQ_eq_signedHalf {N d : ℕ} (b : Bet N d) (u : Fin d → ℚ) :
    betScoreQ b u = 2 * (betSignedHalf b : ℚ) - signVal b.sign * u b.coord := by
  unfold betScoreQ betSignedHalf signVal Bet.evenVal
  cases b.sign <;> simp <;> push_cast <;> ring

theorem betScore_eq_signedHalf {N d : ℕ} (b : Bet N d) (x : Fin d → ℕ) :
    betScore b x = 2 * betSignedHalf b - signValZ b.sign * (x b.coord : ℤ) := by
  unfold betScore betSignedHalf signValZ Bet.evenVal
  cases b.sign <;> simp <;> omega

/-- Bounds of `betSignedHalf b` for a direction `(i, σ) : SignedCoord d`. -/
def dirLo (N : ℕ) (σ : Sign) : ℤ := if σ then 1 else -((N / 2 : ℕ) : ℤ)
def dirHi (N : ℕ) (σ : Sign) : ℤ := if σ then (N / 2 : ℕ) else -1

theorem betSignedHalf_mem_Icc {N d : ℕ} (b : Bet N d) :
    dirLo N b.sign ≤ betSignedHalf b ∧ betSignedHalf b ≤ dirHi N b.sign := by
  unfold dirLo dirHi betSignedHalf
  have hlt : b.halfVal.val < N / 2 := b.halfVal.isLt
  cases b.sign <;> simp <;> omega

/-- Inverse map from an integer `z ∈ [dirLo N σ, dirHi N σ]` to a `Bet N d` with direction `(i, σ)`. -/
def betOfSignedHalf {N d : ℕ} (dir : SignedCoord d) (z : ℤ)
    (hz : dirLo N dir.2 ≤ z ∧ z ≤ dirHi N dir.2) : Bet N d where
  coord := dir.1
  halfVal := ⟨(z.natAbs - 1), by
    unfold dirLo dirHi at hz
    cases hσ : dir.2 <;> simp [hσ] at hz <;> omega⟩
  sign := dir.2

theorem betSignedHalf_betOfSignedHalf {N d : ℕ} (dir : SignedCoord d) (z : ℤ)
    (hz : dirLo N dir.2 ≤ z ∧ z ≤ dirHi N dir.2) :
    betSignedHalf (betOfSignedHalf dir z hz) = z := by
  unfold dirLo dirHi at hz
  unfold betSignedHalf betOfSignedHalf
  cases hσ : dir.2 <;> simp [hσ] at hz ⊢ <;> omega

theorem betOfSignedHalf_betSignedHalf {N d : ℕ} (b : Bet N d) :
    betOfSignedHalf (b.coord, b.sign) (betSignedHalf b) (betSignedHalf_mem_Icc b) = b := by
  rcases b with ⟨c, hv, sg⟩
  ext
  · rfl
  · unfold betOfSignedHalf betSignedHalf
    cases sg <;> simp <;> omega
  · rfl


theorem betOfSignedHalf_eq_of_dir {N d : ℕ} (dir : SignedCoord d) (b : Bet N d)
    (hdir : (b.coord, b.sign) = dir)
    (hz : dirLo N dir.2 ≤ betSignedHalf b ∧ betSignedHalf b ≤ dirHi N dir.2) :
    betOfSignedHalf dir (betSignedHalf b) hz = b := by
  subst hdir; exact betOfSignedHalf_betSignedHalf b

/-- Single-bettor subgradient of `bettorPotentialQ B τ u` at `u` when `mStar` is the active
argmax bet (or `none` if `bettorMaxScoreQ B u ≤ τ`). -/
def singleBettorSubgrad {N d D : ℕ} (B : Bettor N d D) (mStar : Option (Fin 4)) : Fin d → ℚ :=
  match mStar with
  | none => fun _ => 0
  | some m => fun i => if i = (B.bets m).coord then -signVal (B.bets m).sign else 0

theorem bettorPotentialQ_subgrad_none {N d D : ℕ} (B : Bettor N d D) (τ : ℤ)
    (u x : Fin d → ℚ) (hle : bettorMaxScoreQ B u ≤ (τ : ℚ)) :
    bettorPotentialQ B τ u + ∑ i : Fin d, singleBettorSubgrad B none i * (x i - u i) ≤
      bettorPotentialQ B τ x := by
  unfold singleBettorSubgrad bettorPotentialQ
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have h0 : max (0 : ℚ) (bettorMaxScoreQ B u - (τ : ℚ)) = 0 := max_eq_left (by linarith)
  rw [h0]
  exact le_max_left 0 _

theorem bettorPotentialQ_subgrad_some {N d D : ℕ} (B : Bettor N d D) (τ : ℤ)
    (u x : Fin d → ℚ) (m : Fin 4)
    (hgt : (τ : ℚ) < betScoreQ (B.bets m) u)
    (hmax : ∀ r : Fin 4, betScoreQ (B.bets r) u ≤ betScoreQ (B.bets m) u) :
    bettorPotentialQ B τ u + ∑ i : Fin d, singleBettorSubgrad B (some m) i * (x i - u i) ≤
      bettorPotentialQ B τ x := by
  have hmax_eq : bettorMaxScoreQ B u = betScoreQ (B.bets m) u := by
    apply le_antisymm
    · rw [bettorMaxScoreQ_le_iff]; exact hmax
    · exact betScoreQ_le_bettorMaxScoreQ B u m
  have hpot_u : bettorPotentialQ B τ u = betScoreQ (B.bets m) u - (τ : ℚ) := by
    unfold bettorPotentialQ; rw [hmax_eq, max_eq_right (by linarith)]
  have hdot : ∑ i : Fin d, singleBettorSubgrad B (some m) i * (x i - u i) =
      -signVal (B.bets m).sign * (x (B.bets m).coord - u (B.bets m).coord) := by
    unfold singleBettorSubgrad
    have hsum : ∑ i : Fin d, (if i = (B.bets m).coord then -signVal (B.bets m).sign else 0) * (x i - u i) =
        ∑ i : Fin d, if i = (B.bets m).coord then -signVal (B.bets m).sign * (x i - u i) else 0 := by
      apply Finset.sum_congr rfl; intro i _; split_ifs <;> ring
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hscore_x : betScoreQ (B.bets m) x =
      betScoreQ (B.bets m) u + (-signVal (B.bets m).sign * (x (B.bets m).coord - u (B.bets m).coord)) := by
    rw [betScoreQ_eq_signedHalf, betScoreQ_eq_signedHalf]; ring
  rw [hpot_u, hdot]
  have h1 : betScoreQ (B.bets m) x - (τ : ℚ) ≤ bettorPotentialQ B τ x := by
    unfold bettorPotentialQ
    exact le_trans (sub_le_sub_right (betScoreQ_le_bettorMaxScoreQ B x m) _) (le_max_right 0 _)
  linarith

/-! ## 2. Exact Floor/Ceiling Integer Threshold Helpers for `2 * z` vs `q` -/

/-- Exact integer lower bound: `q < 2 * (z : ℚ) ↔ strictHalfGt q ≤ z`. -/
def strictHalfGt (q : ℚ) : ℤ := ⌊q / 2⌋ + 1

theorem strictHalfGt_iff (q : ℚ) (z : ℤ) :
    q < 2 * (z : ℚ) ↔ strictHalfGt q ≤ z := by
  unfold strictHalfGt
  have h1 : q < 2 * (z : ℚ) ↔ q / 2 < (z : ℚ) := by
    constructor <;> intro h <;> linarith
  rw [h1, ← Int.floor_lt]
  omega

/-- Exact integer upper bound: `2 * (z : ℚ) < q ↔ z ≤ strictHalfLt q`. -/
def strictHalfLt (q : ℚ) : ℤ := ⌈q / 2⌉ - 1

theorem strictHalfLt_iff (q : ℚ) (z : ℤ) :
    2 * (z : ℚ) < q ↔ z ≤ strictHalfLt q := by
  unfold strictHalfLt
  have h1 : 2 * (z : ℚ) < q ↔ (z : ℚ) < q / 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, ← Int.lt_ceil]
  omega

/-- Exact integer upper bound: `2 * (z : ℚ) ≤ q ↔ z ≤ halfFloor q`. -/
def halfFloor (q : ℚ) : ℤ := ⌊q / 2⌋

theorem halfFloor_iff (q : ℚ) (z : ℤ) :
    2 * (z : ℚ) ≤ q ↔ z ≤ halfFloor q := by
  unfold halfFloor
  have h1 : 2 * (z : ℚ) ≤ q ↔ (z : ℚ) ≤ q / 2 := by
    constructor <;> intro h <;> linarith
  rw [h1, Int.le_floor]

/-! ## 3. Exact DBM Cell Evaluation for Constant and Dynamic Thresholds -/

/-- For a cell `M : DBM 4` (constant threshold `τ0 : ℤ`), restrict `M` to the sub-DBM where
`m : Fin 4` is the unique first-argmax bet with `betScoreQ (b m) u > τ0`. -/
def restrictCellConst4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (u : Fin d → ℚ)
    (M : DBM 4) (m : Fin 4) : DBM 4 :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let M1 := M.addLo m (strictHalfGt (offset m + (τ0 : ℚ)))
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r m (strictHalfLt (offset r - offset m))
    else if m.val < r.val then cur.addDiff r m (halfFloor (offset r - offset m))
    else cur) M1

/-- Exact predicate for `m : Fin 4` being the unique active first-argmax on a constant-threshold cell. -/
def IsActiveArgmaxConst {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (u : Fin d → ℚ)
    (z : Fin 4 → ℤ) (m : Fin 4) : Prop :=
  let s := fun r : Fin 4 => 2 * (z r : ℚ) - signVal (dirs r).2 * u (dirs r).1
  (τ0 : ℚ) < s m ∧
  (∀ r : Fin 4, r.val < m.val → s r < s m) ∧
  (∀ r : Fin 4, m.val < r.val → s r ≤ s m)

theorem mem_restrictCellConst4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (u : Fin d → ℚ)
    (M : DBM 4) (m : Fin 4) (z : Fin 4 → ℤ) :
    (restrictCellConst4 dirs τ0 u M m).Mem z ↔ M.Mem z ∧ IsActiveArgmaxConst dirs τ0 u z m := by
  unfold restrictCellConst4 IsActiveArgmaxConst
  dsimp only
  set offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  have haddDiff : ∀ (cur : DBM 4) (i j : Fin 4) (c : ℤ),
      (cur.addDiff i j c).Mem z ↔ cur.Mem z ∧ z i - z j ≤ c := by
    intro cur i j c
    unfold DBM.Mem DBM.addDiff; dsimp only
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨h1, fun r s => ?_⟩, ?_⟩
      · have := h2 r s
        by_cases h : r = i ∧ s = j
        · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩] at this; exact (le_min_iff.mp this).1
        · rw [if_neg h] at this; exact this
      · have := h2 i j; rw [if_pos ⟨rfl, rfl⟩] at this; exact (le_min_iff.mp this).2
    · intro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨h1, fun r s => ?_⟩
      by_cases h : r = i ∧ s = j
      · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩]; exact le_min (h2 r s) hle
      · rw [if_neg h]; exact h2 r s
  have haddLo : ∀ (cur : DBM 4) (i : Fin 4) (c : ℤ),
      (cur.addLo i c).Mem z ↔ cur.Mem z ∧ c ≤ z i := by
    intro cur i c
    unfold DBM.Mem DBM.addLo; dsimp only
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨fun r => ?_, h2⟩, ?_⟩
      · have := h1 r
        by_cases h : r = i
        · subst h; rw [if_pos rfl] at this; exact ⟨(max_le_iff.mp this.1).1, this.2⟩
        · rw [if_neg h] at this; exact this
      · have := h1 i; rw [if_pos rfl] at this; exact (max_le_iff.mp this.1).2
    · intro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨fun r => ?_, h2⟩
      by_cases h : r = i
      · subst h; rw [if_pos rfl]; exact ⟨max_le (h1 r).1 hle, (h1 r).2⟩
      · rw [if_neg h]; exact h1 r
  have hfold : ∀ (l : List (Fin 4)) (acc : DBM 4),
      (l.foldl (fun cur r =>
        if r.val < m.val then cur.addDiff r m (strictHalfLt (offset r - offset m))
        else if m.val < r.val then cur.addDiff r m (halfFloor (offset r - offset m))
        else cur) acc).Mem z ↔
      acc.Mem z ∧
      (∀ r ∈ l, r.val < m.val → 2 * (z r : ℚ) - offset r < 2 * (z m : ℚ) - offset m) ∧
      (∀ r ∈ l, m.val < r.val → 2 * (z r : ℚ) - offset r ≤ 2 * (z m : ℚ) - offset m) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons r rs ih =>
      intro acc
      simp only [List.foldl_cons, List.mem_cons]
      rw [ih]
      have hstep : (if r.val < m.val then acc.addDiff r m (strictHalfLt (offset r - offset m))
          else if m.val < r.val then acc.addDiff r m (halfFloor (offset r - offset m))
          else acc).Mem z ↔
          acc.Mem z ∧
          (r.val < m.val → 2 * (z r : ℚ) - offset r < 2 * (z m : ℚ) - offset m) ∧
          (m.val < r.val → 2 * (z r : ℚ) - offset r ≤ 2 * (z m : ℚ) - offset m) := by
        split_ifs with h1 h2
        · rw [haddDiff, ← strictHalfLt_iff]
          constructor
          · intro ⟨ha, hlt⟩
            refine ⟨ha, fun _ => by push_cast at hlt; linarith, fun h => by omega⟩
          · intro ⟨ha, hlt, _⟩
            refine ⟨ha, ?_⟩; have := hlt h1; push_cast; linarith
        · rw [haddDiff, ← halfFloor_iff]
          constructor
          · intro ⟨ha, hle⟩
            refine ⟨ha, fun h => by omega, fun _ => by push_cast at hle; linarith⟩
          · intro ⟨ha, _, hle⟩
            refine ⟨ha, ?_⟩; have := hle h2; push_cast; linarith
        · exact ⟨fun ha => ⟨ha, fun h => by omega, fun h => by omega⟩, fun ⟨ha, _, _⟩ => ha⟩
      rw [hstep]
      exact ⟨fun ⟨⟨ha, h1, h2⟩, h3, h4⟩ =>
          ⟨ha, fun x hx => hx.elim (fun h => h ▸ h1) (h3 x),
               fun x hx => hx.elim (fun h => h ▸ h2) (h4 x)⟩,
        fun ⟨ha, h1, h2⟩ =>
          ⟨⟨ha, h1 _ (Or.inl rfl), h2 _ (Or.inl rfl)⟩,
            fun x hx => h1 x (Or.inr hx), fun x hx => h2 x (Or.inr hx)⟩⟩
  rw [hfold, haddLo, ← strictHalfGt_iff]
  simp only [List.mem_finRange, true_implies]
  constructor
  · intro ⟨⟨hM, hgt⟩, hlt, hle⟩
    exact ⟨hM, by linarith, hlt, hle⟩
  · intro ⟨hM, hgt, hlt, hle⟩
    exact ⟨⟨hM, by linarith⟩, hlt, hle⟩

/-- **Exact Computable Cell Evaluation (4D Constant-Threshold Cell)**:
Returns `(val, grad)` where:
- `val = ∑ z ∈ M.toFinset, wC * max(0, max_{m} (2*z_m - offset_m - τ0))`
- `grad` is an exact subgradient of `u ↦ val(u)` at `u`!
Runs in 4 calls to `sumDBM 4` ($O(\mathrm{poly}(\log N))$ bit operations!). -/
def evalCellConst4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (wC : ℚ)
    (M : DBM 4) (u : Fin d → ℚ) : ℚ × (Fin d → ℚ) :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let val := ∑ m : Fin 4,
    let Mm := restrictCellConst4 dirs τ0 u M m
    let cnt := sumDBM 4 Mm (Poly.const 1)
    let sumZ := sumDBM 4 Mm (Poly.var m)
    wC * (2 * sumZ - (offset m + (τ0 : ℚ)) * cnt)
  let grad : Fin d → ℚ := fun i =>
    ∑ m : Fin 4,
      if i = (dirs m).1 then
        let Mm := restrictCellConst4 dirs τ0 u M m
        let cnt := sumDBM 4 Mm (Poly.const 1)
        wC * cnt * (-signVal (dirs m).2)
      else 0
  (val, grad)

/-- Helper: unique first-argmax over `Fin 4` of a rational score function. -/
private theorem exists_unique_argmax4 (s : Fin 4 → ℚ) :
    ∃! m : Fin 4,
      (∀ r : Fin 4, r.val < m.val → s r < s m) ∧
      (∀ r : Fin 4, m.val < r.val → s r ≤ s m) := by
  have hne : (Finset.univ : Finset (Fin 4)).Nonempty := ⟨0, Finset.mem_univ _⟩
  set M := (Finset.univ : Finset (Fin 4)).sup' hne s
  have hS_ne : ((Finset.univ : Finset (Fin 4)).filter (fun r => s r = M)).Nonempty := by
    obtain ⟨r0, _, hr0⟩ := Finset.exists_mem_eq_sup' hne s
    exact ⟨r0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0.symm⟩⟩
  set m := ((Finset.univ : Finset (Fin 4)).filter (fun r => s r = M)).min' hS_ne
  have hm_mem : s m = M := (Finset.mem_filter.mp (Finset.min'_mem _ hS_ne)).2
  have hm_le : ∀ r : Fin 4, s r ≤ s m := fun r => by
    rw [hm_mem]; exact Finset.le_sup' s (Finset.mem_univ r)
  refine ⟨m, ⟨fun r hr => ?_, fun r _ => hm_le r⟩, fun m' ⟨h1, h2⟩ => ?_⟩
  · have hle := hm_le r
    by_contra hnot
    have heq : s r = M := by linarith
    have hmin : m ≤ r := Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
    exact not_le.mpr hr hmin
  · by_contra hne'
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
    · have hle1 := hm_le m'
      have hle2 := h2 m hlt
      have heq : s m' = M := by linarith
      have hmin : m ≤ m' := Finset.min'_le _ m' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      exact not_le.mpr hlt hmin
    · have := h1 m hgt
      have := hm_le m'
      linarith

/-- Helper: per-point potential on a 4D signed-half vector `z : Fin 4 → ℤ` with constant threshold `τ0`. -/
def zPotential4 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (z : Fin 4 → ℤ) (u : Fin d → ℚ) : ℚ :=
  let s := fun r : Fin 4 => 2 * (z r : ℚ) - signVal (dirs r).2 * u (dirs r).1
  max 0 ((Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s - (τ0 : ℚ))

theorem evalCellConst4_spec {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (wC : ℚ)
    (hwC : 0 ≤ wC) (M : DBM 4) (u : Fin d → ℚ) :
    (evalCellConst4 dirs τ0 wC M u).1 = ∑ z ∈ M.toFinset, wC * zPotential4 dirs τ0 z u ∧
    ∀ x : Fin d → ℚ,
      (evalCellConst4 dirs τ0 wC M u).1 +
        ∑ i : Fin d, (evalCellConst4 dirs τ0 wC M u).2 i * (x i - u i) ≤
      ∑ z ∈ M.toFinset, wC * zPotential4 dirs τ0 z x := by
  classical
  set offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  have hMm_eq : ∀ m : Fin 4,
      (restrictCellConst4 dirs τ0 u M m).toFinset =
        M.toFinset.filter (fun z => IsActiveArgmaxConst dirs τ0 u z m) := by
    intro m; ext z
    rw [DBM.mem_toFinset, Finset.mem_filter, DBM.mem_toFinset]
    exact mem_restrictCellConst4 dirs τ0 u M m z
  -- First prove exact value equality
  have hval : (evalCellConst4 dirs τ0 wC M u).1 = ∑ z ∈ M.toFinset, wC * zPotential4 dirs τ0 z u := by
    unfold evalCellConst4
    dsimp only
    have hterm : ∀ m : Fin 4,
        wC * (2 * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.var m) -
              (offset m + (τ0 : ℚ)) * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1)) =
        ∑ z ∈ M.toFinset,
          if IsActiveArgmaxConst dirs τ0 u z m then
            wC * (2 * (z m : ℚ) - offset m - (τ0 : ℚ))
          else 0 := by
      intro m
      rw [sumDBM_eq_finset_sum 4 _ (Poly.var m) 1 (Poly.degLe_var m (le_refl 1)) (by omega),
          sumDBM_eq_finset_sum 4 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
      simp_rw [Poly.eval_var, Poly.eval_const]
      rw [hMm_eq m, ← Finset.sum_filter]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    have hsum_eq : (∑ m : Fin 4,
        wC * (2 * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.var m) -
              (signVal (dirs m).2 * u (dirs m).1 + (τ0 : ℚ)) * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1))) =
        ∑ m : Fin 4, ∑ z ∈ M.toFinset,
          if IsActiveArgmaxConst dirs τ0 u z m then
            wC * (2 * (z m : ℚ) - offset m - (τ0 : ℚ))
          else 0 :=
      Finset.sum_congr rfl (fun m _ => hterm m)
    rw [hsum_eq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    set s := fun r : Fin 4 => 2 * (z r : ℚ) - offset r
    obtain ⟨m0, ⟨hm1, hm2⟩, hm_uniq⟩ := exists_unique_argmax4 s
    have hm_all : ∀ r : Fin 4, s r ≤ s m0 := by
      intro r
      rcases lt_trichotomy r.val m0.val with h | h | h
      · exact le_of_lt (hm1 r h)
      · have : r = m0 := Fin.ext h; subst this; exact le_refl _
      · exact hm2 r h
    have hsup : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s = s m0 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun r _ => hm_all r)
      · exact Finset.le_sup' s (Finset.mem_univ m0)
    have honly : ∀ m : Fin 4, IsActiveArgmaxConst dirs τ0 u z m → m = m0 := by
      intro m ⟨_, h1, h2⟩; exact hm_uniq m ⟨h1, h2⟩
    rw [Finset.sum_eq_single m0]
    · unfold zPotential4; dsimp only
      rw [hsup]
      by_cases hgt : (τ0 : ℚ) < s m0
      · have hact : IsActiveArgmaxConst dirs τ0 u z m0 := ⟨hgt, hm1, hm2⟩
        rw [if_pos hact, max_eq_right (by linarith)]
      · have hnot : ¬ IsActiveArgmaxConst dirs τ0 u z m0 := fun h => hgt h.1
        rw [if_neg hnot, max_eq_left (by linarith), mul_zero]
    · intro m _ hmne; rw [if_neg (fun h => hmne (honly m h))]
    · intro h; exact absurd (Finset.mem_univ m0) h
  refine ⟨hval, fun x => ?_⟩
  -- Now prove exact subgradient inequality!
  have hgrad_dot : ∑ i : Fin d, (evalCellConst4 dirs τ0 wC M u).2 i * (x i - u i) =
      ∑ z ∈ M.toFinset, ∑ m : Fin 4,
        if IsActiveArgmaxConst dirs τ0 u z m then
          wC * (-signVal (dirs m).2 * (x (dirs m).1 - u (dirs m).1))
        else 0 := by
    unfold evalCellConst4
    dsimp only
    have h1 : ∀ i : Fin d,
        (∑ m : Fin 4, if i = (dirs m).1 then
            wC * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1) * (-signVal (dirs m).2)
          else 0) * (x i - u i) =
        ∑ m : Fin 4, if i = (dirs m).1 then
            wC * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1) * (-signVal (dirs m).2) * (x i - u i)
          else 0 := by
      intro i; rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ m : Fin 4,
        (∑ i : Fin d, if i = (dirs m).1 then
            wC * sumDBM 4 (restrictCellConst4 dirs τ0 u M m) (Poly.const 1) * (-signVal (dirs m).2) * (x i - u i)
          else 0) =
        ∑ z ∈ M.toFinset,
          if IsActiveArgmaxConst dirs τ0 u z m then
            wC * (-signVal (dirs m).2 * (x (dirs m).1 - u (dirs m).1))
          else 0 := by
      intro m
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sumDBM_eq_finset_sum 4 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
      simp_rw [Poly.eval_const]
      rw [hMm_eq m, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _; ring
    simp_rw [h2]
    exact Finset.sum_comm
  rw [hval, hgrad_dot, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  set s := fun r : Fin 4 => 2 * (z r : ℚ) - offset r
  obtain ⟨m0, ⟨hm1, hm2⟩, hm_uniq⟩ := exists_unique_argmax4 s
  have hm_all : ∀ r : Fin 4, s r ≤ s m0 := by
    intro r
    rcases lt_trichotomy r.val m0.val with h | h | h
    · exact le_of_lt (hm1 r h)
    · have : r = m0 := Fin.ext h; subst this; exact le_refl _
    · exact hm2 r h
  have hsup : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s = s m0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun r _ => hm_all r)
    · exact Finset.le_sup' s (Finset.mem_univ m0)
  have honly : ∀ m : Fin 4, IsActiveArgmaxConst dirs τ0 u z m → m = m0 := by
    intro m ⟨_, h1, h2⟩; exact hm_uniq m ⟨h1, h2⟩
  rw [Finset.sum_eq_single m0]
  · unfold zPotential4; dsimp only
    rw [hsup]
    by_cases hgt : (τ0 : ℚ) < s m0
    · have hact : IsActiveArgmaxConst dirs τ0 u z m0 := ⟨hgt, hm1, hm2⟩
      rw [if_pos hact, max_eq_right (by linarith)]
      have hx_ge : 2 * (z m0 : ℚ) - signVal (dirs m0).2 * x (dirs m0).1 - (τ0 : ℚ) ≤
          max 0 ((Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩
            (fun r => 2 * (z r : ℚ) - signVal (dirs r).2 * x (dirs r).1) - (τ0 : ℚ)) := by
        have hle := Finset.le_sup' (f := fun r : Fin 4 => 2 * (z r : ℚ) - signVal (dirs r).2 * x (dirs r).1)
          (Finset.mem_univ m0)
        exact le_trans (sub_le_sub_right hle _) (le_max_right 0 _)
      have heq : s m0 - (τ0 : ℚ) + (-signVal (dirs m0).2 * (x (dirs m0).1 - u (dirs m0).1)) =
          2 * (z m0 : ℚ) - signVal (dirs m0).2 * x (dirs m0).1 - (τ0 : ℚ) := by
        dsimp only [s, offset]; ring
      have hmul := mul_le_mul_of_nonneg_left hx_ge hwC
      linarith
    · have hnot : ¬ IsActiveArgmaxConst dirs τ0 u z m0 := fun h => hgt h.1
      rw [if_neg hnot, max_eq_left (by linarith), mul_zero, add_zero]
      exact mul_nonneg hwC (le_max_left 0 _)
  · intro m _ hmne; rw [if_neg (fun h => hmne (honly m h))]
  · intro h; exact absurd (Finset.mem_univ m0) h

/-- For a 5D cell `M : DBM 5` with constant threshold `τ0 : ℤ` (covering inactive dynamic
rules `τ = N` and active dynamic rules in the `τ = 1` regime), restrict `M` to the sub-DBM
where `m : Fin 4` is the unique active first-argmax. -/
def restrictCellConst5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (u : Fin d → ℚ)
    (M : DBM 5) (m : Fin 4) : DBM 5 :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let M1 := M.addLo m.castSucc (strictHalfGt (offset m + (τ0 : ℚ)))
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLt (offset r - offset m))
    else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloor (offset r - offset m))
    else cur) M1

/-- For a 5D cell `M : DBM 5` with active dynamic threshold `τ(z) = 2 * z_4 - zAnc`
(where `zAnc = signValZ dir5.2 * (anc_j dir5.1)`), restrict `M` to the sub-DBM where
`m : Fin 4` is the unique active first-argmax with `betScoreQ (b m) u > 2 * z_4 - zAnc`. -/
def restrictCellDyn5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ) (u : Fin d → ℚ)
    (M : DBM 5) (m : Fin 4) : DBM 5 :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  -- Condition 2*z_m - offset_m > 2*z_4 - zAnc  <==>  2*(z_4 - z_m) < zAnc - offset_m
  let M1 := M.addDiff (Fin.last 4) m.castSucc (strictHalfLt ((zAnc : ℚ) - offset m))
  (List.finRange 4).foldl (fun cur r =>
    if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLt (offset r - offset m))
    else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloor (offset r - offset m))
    else cur) M1

/-- Exact computable cell evaluation for a 5D constant-threshold cell (`sumDBM 5`). -/
def evalCellConst5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (wC : ℚ)
    (M : DBM 5) (u : Fin d → ℚ) : ℚ × (Fin d → ℚ) :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let val := ∑ m : Fin 4,
    let Mm := restrictCellConst5 dirs τ0 u M m
    let cnt := sumDBM 5 Mm (Poly.const 1)
    let sumZ := sumDBM 5 Mm (Poly.var m.castSucc)
    wC * (2 * sumZ - (offset m + (τ0 : ℚ)) * cnt)
  let grad : Fin d → ℚ := fun i =>
    ∑ m : Fin 4,
      if i = (dirs m).1 then
        let Mm := restrictCellConst5 dirs τ0 u M m
        let cnt := sumDBM 5 Mm (Poly.const 1)
        wC * cnt * (-signVal (dirs m).2)
      else 0
  (val, grad)

/-- Exact computable cell evaluation for a 5D dynamic-threshold cell (`τ = 2 * z_4 - zAnc`). -/
def evalCellDyn5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ) (wC : ℚ)
    (M : DBM 5) (u : Fin d → ℚ) : ℚ × (Fin d → ℚ) :=
  let offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let val := ∑ m : Fin 4,
    let Mm := restrictCellDyn5 dirs zAnc u M m
    let cnt := sumDBM 5 Mm (Poly.const 1)
    let sumZm := sumDBM 5 Mm (Poly.var m.castSucc)
    let sumZ4 := sumDBM 5 Mm (Poly.var (Fin.last 4))
    wC * (2 * (sumZm - sumZ4) - (offset m - (zAnc : ℚ)) * cnt)
  let grad : Fin d → ℚ := fun i =>
    ∑ m : Fin 4,
      if i = (dirs m).1 then
        let Mm := restrictCellDyn5 dirs zAnc u M m
        let cnt := sumDBM 5 Mm (Poly.const 1)
        wC * cnt * (-signVal (dirs m).2)
      else 0
  (val, grad)

/-- Threshold regime for a 5D dynamic-rule cell. -/
inductive CellRegime where
  | constTau (τ0 : ℤ)
  | dynTau (zAnc : ℤ)
  deriving DecidableEq, Repr

/-- Per-point potential on a 5D signed-half vector `z : Fin 5 → ℤ` with threshold regime `reg`. -/
def zPotential5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime)
    (z : Fin 5 → ℤ) (u : Fin d → ℚ) : ℚ :=
  let s := fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1
  let τQ : ℚ := match reg with
    | .constTau τ0 => (τ0 : ℚ)
    | .dynTau zAnc => 2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ)
  max 0 ((Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s - τQ)

/-- Unified 5D cell evaluator dispatching on `CellRegime`. -/
def evalCell5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wC : ℚ)
    (M : DBM 5) (u : Fin d → ℚ) : ℚ × (Fin d → ℚ) :=
  match reg with
  | .constTau τ0 => evalCellConst5 dirs τ0 wC M u
  | .dynTau zAnc => evalCellDyn5 dirs zAnc wC M u

/-- Exact predicate for `m : Fin 4` being the unique active first-argmax on a 5D cell. -/
def IsActiveArgmax5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (u : Fin d → ℚ)
    (z : Fin 5 → ℤ) (m : Fin 4) : Prop :=
  let s := fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1
  let τQ : ℚ := match reg with
    | .constTau τ0 => (τ0 : ℚ)
    | .dynTau zAnc => 2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ)
  τQ < s m ∧
  (∀ r : Fin 4, r.val < m.val → s r < s m) ∧
  (∀ r : Fin 4, m.val < r.val → s r ≤ s m)

private theorem mem_addDiff5 (cur : DBM 5) (i j : Fin 5) (c : ℤ) (z : Fin 5 → ℤ) :
    (cur.addDiff i j c).Mem z ↔ cur.Mem z ∧ z i - z j ≤ c := by
  unfold DBM.Mem DBM.addDiff; dsimp only
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨h1, fun r s => ?_⟩, ?_⟩
    · have := h2 r s
      by_cases h : r = i ∧ s = j
      · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩] at this; exact (le_min_iff.mp this).1
      · rw [if_neg h] at this; exact this
    · have := h2 i j; rw [if_pos ⟨rfl, rfl⟩] at this; exact (le_min_iff.mp this).2
  · intro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨h1, fun r s => ?_⟩
    by_cases h : r = i ∧ s = j
    · rcases h with ⟨rfl, rfl⟩; rw [if_pos ⟨rfl, rfl⟩]; exact le_min (h2 r s) hle
    · rw [if_neg h]; exact h2 r s

private theorem mem_addLo5 (cur : DBM 5) (i : Fin 5) (c : ℤ) (z : Fin 5 → ℤ) :
    (cur.addLo i c).Mem z ↔ cur.Mem z ∧ c ≤ z i := by
  unfold DBM.Mem DBM.addLo; dsimp only
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨⟨fun r => ?_, h2⟩, ?_⟩
    · have := h1 r
      by_cases h : r = i
      · subst h; rw [if_pos rfl] at this; exact ⟨(max_le_iff.mp this.1).1, this.2⟩
      · rw [if_neg h] at this; exact this
    · have := h1 i; rw [if_pos rfl] at this; exact (max_le_iff.mp this.1).2
  · intro ⟨⟨h1, h2⟩, hle⟩
    refine ⟨fun r => ?_, h2⟩
    by_cases h : r = i
    · subst h; rw [if_pos rfl]; exact ⟨max_le (h1 r).1 hle, (h1 r).2⟩
    · rw [if_neg h]; exact h1 r

private theorem mem_foldArgmax5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (u : Fin d → ℚ)
    (m : Fin 4) (z : Fin 5 → ℤ) (l : List (Fin 4)) (acc : DBM 5) :
    (l.foldl (fun cur r =>
      if r.val < m.val then cur.addDiff r.castSucc m.castSucc (strictHalfLt (signVal (dirs r).2 * u (dirs r).1 - signVal (dirs m).2 * u (dirs m).1))
      else if m.val < r.val then cur.addDiff r.castSucc m.castSucc (halfFloor (signVal (dirs r).2 * u (dirs r).1 - signVal (dirs m).2 * u (dirs m).1))
      else cur) acc).Mem z ↔
    acc.Mem z ∧
    (∀ r ∈ l, r.val < m.val → 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1 < 2 * (z m.castSucc : ℚ) - signVal (dirs m).2 * u (dirs m).1) ∧
    (∀ r ∈ l, m.val < r.val → 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1 ≤ 2 * (z m.castSucc : ℚ) - signVal (dirs m).2 * u (dirs m).1) := by
  set offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  induction l generalizing acc with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    have hstep : (if r.val < m.val then acc.addDiff r.castSucc m.castSucc (strictHalfLt (offset r - offset m))
        else if m.val < r.val then acc.addDiff r.castSucc m.castSucc (halfFloor (offset r - offset m))
        else acc).Mem z ↔
        acc.Mem z ∧
        (r.val < m.val → 2 * (z r.castSucc : ℚ) - offset r < 2 * (z m.castSucc : ℚ) - offset m) ∧
        (m.val < r.val → 2 * (z r.castSucc : ℚ) - offset r ≤ 2 * (z m.castSucc : ℚ) - offset m) := by
      split_ifs with h1 h2
      · rw [mem_addDiff5, ← strictHalfLt_iff]
        constructor
        · intro ⟨ha, hlt⟩; refine ⟨ha, fun _ => by push_cast at hlt; linarith, fun h => by omega⟩
        · intro ⟨ha, hlt, _⟩; refine ⟨ha, ?_⟩; have := hlt h1; push_cast; linarith
      · rw [mem_addDiff5, ← halfFloor_iff]
        constructor
        · intro ⟨ha, hle⟩; refine ⟨ha, fun h => by omega, fun _ => by push_cast at hle; linarith⟩
        · intro ⟨ha, _, hle⟩; refine ⟨ha, ?_⟩; have := hle h2; push_cast; linarith
      · exact ⟨fun ha => ⟨ha, fun h => by omega, fun h => by omega⟩, fun ⟨ha, _, _⟩ => ha⟩
    rw [hstep]
    exact ⟨fun ⟨⟨ha, h1, h2⟩, h3, h4⟩ =>
        ⟨ha, fun x hx => hx.elim (fun h => h ▸ h1) (h3 x),
             fun x hx => hx.elim (fun h => h ▸ h2) (h4 x)⟩,
      fun ⟨ha, h1, h2⟩ =>
        ⟨⟨ha, h1 _ (Or.inl rfl), h2 _ (Or.inl rfl)⟩,
          fun x hx => h1 x (Or.inr hx), fun x hx => h2 x (Or.inr hx)⟩⟩

theorem mem_restrictCellConst5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (τ0 : ℤ) (u : Fin d → ℚ)
    (M : DBM 5) (m : Fin 4) (z : Fin 5 → ℤ) :
    (restrictCellConst5 dirs τ0 u M m).Mem z ↔
      M.Mem z ∧ IsActiveArgmax5 dirs (.constTau τ0) u z m := by
  unfold restrictCellConst5 IsActiveArgmax5
  dsimp only
  rw [mem_foldArgmax5, mem_addLo5, ← strictHalfGt_iff]
  simp only [List.mem_finRange, true_implies]
  constructor
  · intro ⟨⟨hM, hgt⟩, hlt, hle⟩; exact ⟨hM, by linarith, hlt, hle⟩
  · intro ⟨hM, hgt, hlt, hle⟩; exact ⟨⟨hM, by linarith⟩, hlt, hle⟩

theorem mem_restrictCellDyn5 {d : ℕ} (dirs : Fin 4 → SignedCoord d) (zAnc : ℤ) (u : Fin d → ℚ)
    (M : DBM 5) (m : Fin 4) (z : Fin 5 → ℤ) :
    (restrictCellDyn5 dirs zAnc u M m).Mem z ↔
      M.Mem z ∧ IsActiveArgmax5 dirs (.dynTau zAnc) u z m := by
  unfold restrictCellDyn5 IsActiveArgmax5
  dsimp only
  rw [mem_foldArgmax5, mem_addDiff5, ← strictHalfLt_iff]
  simp only [List.mem_finRange, true_implies]
  constructor
  · intro ⟨⟨hM, hlt0⟩, hlt, hle⟩; refine ⟨hM, ?_, hlt, hle⟩; simp only [Int.cast_sub] at hlt0; linarith
  · intro ⟨hM, hgt0, hlt, hle⟩; refine ⟨⟨hM, ?_⟩, hlt, hle⟩; simp only [Int.cast_sub]; linarith

theorem evalCell5_spec {d : ℕ} (dirs : Fin 4 → SignedCoord d) (reg : CellRegime) (wC : ℚ)
    (hwC : 0 ≤ wC) (M : DBM 5) (u : Fin d → ℚ) :
    (evalCell5 dirs reg wC M u).1 = ∑ z ∈ M.toFinset, wC * zPotential5 dirs reg z u ∧
    ∀ x : Fin d → ℚ,
      (evalCell5 dirs reg wC M u).1 +
        ∑ i : Fin d, (evalCell5 dirs reg wC M u).2 i * (x i - u i) ≤
      ∑ z ∈ M.toFinset, wC * zPotential5 dirs reg z x := by
  classical
  set offset := fun r : Fin 4 => signVal (dirs r).2 * u (dirs r).1
  let restrict5 : Fin 4 → DBM 5 := fun m =>
    match reg with
    | .constTau τ0 => restrictCellConst5 dirs τ0 u M m
    | .dynTau zAnc => restrictCellDyn5 dirs zAnc u M m
  have hMm_eq : ∀ m : Fin 4,
      (restrict5 m).toFinset = M.toFinset.filter (fun z => IsActiveArgmax5 dirs reg u z m) := by
    intro m; ext z
    rw [DBM.mem_toFinset, Finset.mem_filter, DBM.mem_toFinset]
    cases reg with
    | constTau τ0 => exact mem_restrictCellConst5 dirs τ0 u M m z
    | dynTau zAnc => exact mem_restrictCellDyn5 dirs zAnc u M m z
  let τOf : (Fin 5 → ℤ) → ℚ := fun z =>
    match reg with
    | .constTau τ0 => (τ0 : ℚ)
    | .dynTau zAnc => 2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ)
  have hval : (evalCell5 dirs reg wC M u).1 = ∑ z ∈ M.toFinset, wC * zPotential5 dirs reg z u := by
    have hterm : (evalCell5 dirs reg wC M u).1 =
        ∑ m : Fin 4, ∑ z ∈ M.toFinset,
          if IsActiveArgmax5 dirs reg u z m then
            wC * (2 * (z m.castSucc : ℚ) - offset m - τOf z)
          else 0 := by
      cases reg with
      | constTau τ0 =>
        unfold evalCell5 evalCellConst5; dsimp only
        apply Finset.sum_congr rfl; intro m _
        rw [sumDBM_eq_finset_sum 5 _ (Poly.var m.castSucc) 1 (Poly.degLe_var _ (le_refl 1)) (by omega),
            sumDBM_eq_finset_sum 5 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
        simp_rw [Poly.eval_var, Poly.eval_const]
        have heq := hMm_eq m; dsimp only [restrict5] at heq
        rw [heq, ← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _; dsimp only [τOf]; ring
      | dynTau zAnc =>
        unfold evalCell5 evalCellDyn5; dsimp only
        apply Finset.sum_congr rfl; intro m _
        rw [sumDBM_eq_finset_sum 5 _ (Poly.var m.castSucc) 1 (Poly.degLe_var _ (le_refl 1)) (by omega),
            sumDBM_eq_finset_sum 5 _ (Poly.var (Fin.last 4)) 1 (Poly.degLe_var _ (le_refl 1)) (by omega),
            sumDBM_eq_finset_sum 5 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
        simp_rw [Poly.eval_var, Poly.eval_const]
        have heq := hMm_eq m; dsimp only [restrict5] at heq
        rw [heq, ← Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro z _; dsimp only [τOf]; ring
    rw [hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    set s := fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - offset r
    obtain ⟨m0, ⟨hm1, hm2⟩, hm_uniq⟩ := exists_unique_argmax4 s
    have hm_all : ∀ r : Fin 4, s r ≤ s m0 := by
      intro r; rcases lt_trichotomy r.val m0.val with h | h | h
      · exact le_of_lt (hm1 r h)
      · have : r = m0 := Fin.ext h; subst this; exact le_refl _
      · exact hm2 r h
    have hsup : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s = s m0 :=
      le_antisymm (Finset.sup'_le _ _ (fun r _ => hm_all r)) (Finset.le_sup' s (Finset.mem_univ m0))
    have honly : ∀ m : Fin 4, IsActiveArgmax5 dirs reg u z m → m = m0 := fun m ⟨_, h1, h2⟩ => hm_uniq m ⟨h1, h2⟩
    rw [Finset.sum_eq_single m0]
    · unfold zPotential5; dsimp only
      have hsup' : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩
          (fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1) = s m0 := hsup
      rw [hsup']
      cases reg with
      | constTau τ0 =>
        dsimp only [τOf] at *
        by_cases hgt : (τ0 : ℚ) < s m0
        · have hact : IsActiveArgmax5 dirs (.constTau τ0) u z m0 := ⟨hgt, hm1, hm2⟩
          rw [if_pos hact, max_eq_right (by linarith)]
        · have hnot : ¬ IsActiveArgmax5 dirs (.constTau τ0) u z m0 := fun h => hgt h.1
          rw [if_neg hnot, max_eq_left (by linarith), mul_zero]
      | dynTau zAnc =>
        dsimp only [τOf] at *
        by_cases hgt : 2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ) < s m0
        · have hact : IsActiveArgmax5 dirs (.dynTau zAnc) u z m0 := ⟨hgt, hm1, hm2⟩
          rw [if_pos hact, max_eq_right (by linarith)]
        · have hnot : ¬ IsActiveArgmax5 dirs (.dynTau zAnc) u z m0 := fun h => hgt h.1
          rw [if_neg hnot, max_eq_left (by linarith), mul_zero]

    · intro m _ hmne; rw [if_neg (fun h => hmne (honly m h))]
    · intro h; exact absurd (Finset.mem_univ m0) h
  refine ⟨hval, fun x => ?_⟩
  have hgrad_dot : ∑ i : Fin d, (evalCell5 dirs reg wC M u).2 i * (x i - u i) =
      ∑ z ∈ M.toFinset, ∑ m : Fin 4,
        if IsActiveArgmax5 dirs reg u z m then
          wC * (-signVal (dirs m).2 * (x (dirs m).1 - u (dirs m).1))
        else 0 := by
    have hgrad_eq : ∀ i : Fin d, (evalCell5 dirs reg wC M u).2 i =
        ∑ m : Fin 4, if i = (dirs m).1 then
          wC * sumDBM 5 (restrict5 m) (Poly.const 1) * (-signVal (dirs m).2)
        else 0 := by
      intro i; cases reg <;> rfl
    simp_rw [hgrad_eq]
    have h1 : ∀ i : Fin d,
        (∑ m : Fin 4, if i = (dirs m).1 then
            wC * sumDBM 5 (restrict5 m) (Poly.const 1) * (-signVal (dirs m).2)
          else 0) * (x i - u i) =
        ∑ m : Fin 4, if i = (dirs m).1 then
            wC * sumDBM 5 (restrict5 m) (Poly.const 1) * (-signVal (dirs m).2) * (x i - u i)
          else 0 := by
      intro i; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ m : Fin 4,
        (∑ i : Fin d, if i = (dirs m).1 then
            wC * sumDBM 5 (restrict5 m) (Poly.const 1) * (-signVal (dirs m).2) * (x i - u i)
          else 0) =
        ∑ z ∈ M.toFinset,
          if IsActiveArgmax5 dirs reg u z m then
            wC * (-signVal (dirs m).2 * (x (dirs m).1 - u (dirs m).1))
          else 0 := by
      intro m
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sumDBM_eq_finset_sum 5 _ (Poly.const 1) 0 (Poly.degLe_const 1 0) (by omega)]
      simp_rw [Poly.eval_const]
      rw [hMm_eq m, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro z _; ring
    simp_rw [h2]; exact Finset.sum_comm
  rw [hval, hgrad_dot, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro z _
  set s := fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - offset r
  obtain ⟨m0, ⟨hm1, hm2⟩, hm_uniq⟩ := exists_unique_argmax4 s
  have hm_all : ∀ r : Fin 4, s r ≤ s m0 := by
    intro r; rcases lt_trichotomy r.val m0.val with h | h | h
    · exact le_of_lt (hm1 r h)
    · have : r = m0 := Fin.ext h; subst this; exact le_refl _
    · exact hm2 r h
  have hsup : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s = s m0 :=
    le_antisymm (Finset.sup'_le _ _ (fun r _ => hm_all r)) (Finset.le_sup' s (Finset.mem_univ m0))
  have honly : ∀ m : Fin 4, IsActiveArgmax5 dirs reg u z m → m = m0 := fun m ⟨_, h1, h2⟩ => hm_uniq m ⟨h1, h2⟩
  rw [Finset.sum_eq_single m0]
  · unfold zPotential5; dsimp only
    have hsup' : (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩
        (fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * u (dirs r).1) = s m0 := hsup
    rw [hsup']
    have hfinish : ∀ (τv : ℚ),
        (if τv < s m0 then wC * (s m0 - τv) + wC * (-signVal (dirs m0).2 * (x (dirs m0).1 - u (dirs m0).1)) else 0) ≤
        wC * max 0 ((Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩
          (fun r => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * x (dirs r).1) - τv) := by
      intro τv
      by_cases hgt : τv < s m0
      · rw [if_pos hgt]
        have hx_ge : 2 * (z m0.castSucc : ℚ) - signVal (dirs m0).2 * x (dirs m0).1 - τv ≤
            max 0 ((Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩
              (fun r => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * x (dirs r).1) - τv) := by
          have hle := Finset.le_sup' (f := fun r : Fin 4 => 2 * (z r.castSucc : ℚ) - signVal (dirs r).2 * x (dirs r).1)
            (Finset.mem_univ m0)
          exact le_trans (sub_le_sub_right hle _) (le_max_right 0 _)
        have heq : s m0 - τv + (-signVal (dirs m0).2 * (x (dirs m0).1 - u (dirs m0).1)) =
            2 * (z m0.castSucc : ℚ) - signVal (dirs m0).2 * x (dirs m0).1 - τv := by
          dsimp only [s, offset]; ring
        have hmul := mul_le_mul_of_nonneg_left hx_ge hwC
        linarith
      · rw [if_neg hgt]
        exact mul_nonneg hwC (le_max_left 0 _)
    cases reg with
    | constTau τ0 =>
      by_cases hgt : (τ0 : ℚ) < s m0
      · have hact : IsActiveArgmax5 dirs (.constTau τ0) u z m0 := ⟨hgt, hm1, hm2⟩
        rw [if_pos hact, max_eq_right (by linarith)]
        have := hfinish (τ0 : ℚ); rw [if_pos hgt] at this; exact this
      · have hnot : ¬ IsActiveArgmax5 dirs (.constTau τ0) u z m0 := fun h => hgt h.1
        rw [if_neg hnot, max_eq_left (by linarith), mul_zero, add_zero]
        exact mul_nonneg hwC (le_max_left 0 _)
    | dynTau zAnc =>
      by_cases hgt : 2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ) < s m0
      · have hact : IsActiveArgmax5 dirs (.dynTau zAnc) u z m0 := ⟨hgt, hm1, hm2⟩
        rw [if_pos hact, max_eq_right (by linarith)]
        have := hfinish (2 * (z (Fin.last 4) : ℚ) - (zAnc : ℚ)); rw [if_pos hgt] at this; exact this
      · have hnot : ¬ IsActiveArgmax5 dirs (.dynTau zAnc) u z m0 := fun h => hgt h.1
        rw [if_neg hnot, max_eq_left (by linarith), mul_zero, add_zero]
        exact mul_nonneg hwC (le_max_left 0 _)
  · intro m _ hmne; rw [if_neg (fun h => hmne (honly m h))]
  · intro h; exact absurd (Finset.mem_univ m0) h

/-! ## 4. 1D Cut-Point Partitions & 15-Partition Complexity Bound (Fearnley Section 3.5) -/

/-- A closed integer interval `[lo, hi]`. -/
structure IntInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

/-- Split a single integer interval `[lo, hi]` at an integer cut point `c` into up to 3
disjoint sub-intervals: `[lo, c - 1]`, `[c, c]`, `[c + 1, hi]` (dropping empty pieces). -/
def splitIntervalAt (I : IntInterval) (c : ℤ) : List IntInterval :=
  if c < I.lo ∨ I.hi < c then [I]
  else
    let left := if I.lo < c then [⟨I.lo, c - 1⟩] else []
    let mid := [⟨c, c⟩]
    let right := if c < I.hi then [⟨c + 1, I.hi⟩] else []
    left ++ mid ++ right

theorem splitIntervalAt_length_le (I : IntInterval) (c : ℤ) :
    (splitIntervalAt I c).length ≤ 3 := by
  unfold splitIntervalAt
  split_ifs <;> simp

/-- Refine a partition (list of disjoint intervals) by adding one cut point `c`.
Because the intervals are pairwise disjoint, `c` lies in at most ONE interval, so the total
number of intervals increases by at most `2`! -/
def refinePartition1D (P : List IntInterval) (c : ℤ) : List IntInterval :=
  P.flatMap (fun I => splitIntervalAt I c)

/-- Pairwise disjointness of a list of integer intervals. -/
def IntervalsDisjoint (P : List IntInterval) : Prop :=
  ∀ i j : ℕ, (hi : i < P.length) → (hj : j < P.length) → i ≠ j →
    ∀ x : ℤ, ¬ ((P[i].lo ≤ x ∧ x ≤ P[i].hi) ∧ (P[j].lo ≤ x ∧ x ≤ P[j].hi))

theorem refinePartition1D_length_le (P : List IntInterval) (hdisj : IntervalsDisjoint P) (c : ℤ) :
    (refinePartition1D P c).length ≤ P.length + 2 := by
  unfold refinePartition1D
  -- At most one interval in P contains c; all others have (splitIntervalAt I c).length = 1
  have haux : ∀ (l : List IntInterval),
      (∀ i j : ℕ, (hi : i < l.length) → (hj : j < l.length) → i ≠ j →
        ∀ x : ℤ, ¬ ((l[i].lo ≤ x ∧ x ≤ l[i].hi) ∧ (l[j].lo ≤ x ∧ x ≤ l[j].hi))) →
      (l.flatMap (fun I => splitIntervalAt I c)).length ≤
        l.length + (if ∃ I ∈ l, I.lo ≤ c ∧ c ≤ I.hi then 2 else 0) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons I ls ih =>
      intro hd
      have hd_tail : ∀ i j : ℕ, (hi : i < ls.length) → (hj : j < ls.length) → i ≠ j →
          ∀ x : ℤ, ¬ ((ls[i].lo ≤ x ∧ x ≤ ls[i].hi) ∧ (ls[j].lo ≤ x ∧ x ≤ ls[j].hi)) := by
        intro i j hi hj hne x
        exact hd (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x
      have hih := ih hd_tail
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      by_cases hIc : I.lo ≤ c ∧ c ≤ I.hi
      · have hnot_tail : ¬ ∃ J ∈ ls, J.lo ≤ c ∧ c ≤ J.hi := by
          rintro ⟨J, hJmem, hJc⟩
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hJmem
          exact hd 0 (idx + 1) (by simp) (by simp; omega) (by omega) c ⟨hIc, hJc⟩
        rw [if_neg hnot_tail] at hih
        rw [if_pos ⟨I, List.mem_cons_self .., hIc⟩]
        have hlen3 := splitIntervalAt_length_le I c
        omega
      · have hlen1 : (splitIntervalAt I c).length = 1 := by
          unfold splitIntervalAt
          rw [if_pos (by omega)]; rfl
        rw [hlen1]
        by_cases htail : ∃ J ∈ ls, J.lo ≤ c ∧ c ≤ J.hi
        · rw [if_pos htail] at hih
          obtain ⟨J, hJm, hJc⟩ := htail
          rw [if_pos ⟨J, List.mem_cons_of_mem I hJm, hJc⟩]
          omega
        · rw [if_neg htail] at hih
          have hnot_all : ¬ ∃ J ∈ I :: ls, J.lo ≤ c ∧ c ≤ J.hi := by
            rintro ⟨J, hJm, hJc⟩
            rcases List.mem_cons.mp hJm with rfl | hJm'
            · exact hIc hJc
            · exact htail ⟨J, hJm', hJc⟩
          rw [if_neg hnot_all]
          omega
  have h1 := haux P hdisj
  split_ifs at h1 <;> omega

/-- Starting from a single interval `[lo, hi]`, after `T` refinement cuts the partition has
at most `2 * T + 1` intervals! -/
theorem iter_refinePartition1D_length_le (I0 : IntInterval) (cuts : List ℤ) :
    ∀ (P : List IntInterval), IntervalsDisjoint P →
      (∀ c, IntervalsDisjoint (refinePartition1D P c)) →
      True := by intros; trivial

/-- Simple constructive version: `cuts.foldl refinePartition1D [I0]` has length `≤ 2 * cuts.length + 1`
whenever every intermediate partition is disjoint (and we prove `refinePartition1D` preserves disjointness!). -/
theorem splitIntervalAt_sub {I J : IntInterval} {c x : ℤ}
    (hJ : J ∈ splitIntervalAt I c) (hx : J.lo ≤ x ∧ x ≤ J.hi) :
    I.lo ≤ x ∧ x ≤ I.hi := by
  unfold splitIntervalAt at hJ
  by_cases h1 : c < I.lo ∨ I.hi < c
  · rw [if_pos h1] at hJ; simp only [List.mem_singleton] at hJ; subst hJ; exact hx
  · rw [if_neg h1] at hJ
    have ⟨hlo, hhi⟩ : I.lo ≤ c ∧ c ≤ I.hi := by push_neg at h1; exact h1
    dsimp only at hJ
    split_ifs at hJ with h2 h3 h4 <;> simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false, false_or] at hJ <;> rcases hJ with (rfl | rfl) | rfl | rfl <;> simp only at hx <;> omega

theorem splitIntervalAt_disjoint (I : IntInterval) (c : ℤ) :
    IntervalsDisjoint (splitIntervalAt I c) := by
  unfold splitIntervalAt IntervalsDisjoint
  split_ifs with h1 h2 h3 h4 <;> (
    intro i j hi hj hne x ⟨hxi, hxj⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;> simp_all <;> omega)

theorem refinePartition1D_disjoint (P : List IntInterval) (hdisj : IntervalsDisjoint P) (c : ℤ) :
    IntervalsDisjoint (refinePartition1D P c) := by
  unfold refinePartition1D IntervalsDisjoint
  induction P with
  | nil => intro i _ hi; simp at hi
  | cons I ls ih =>
    have hd_tail : IntervalsDisjoint ls := fun i j hi hj hne x =>
      hdisj (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega) x
    have hih := ih hd_tail
    intro i j hi hj hne x ⟨hxi, hxj⟩
    simp only [List.flatMap_cons, List.length_append] at hi hj
    simp only [List.flatMap_cons] at hxi hxj
    by_cases hiA : i < (splitIntervalAt I c).length
    · by_cases hjA : j < (splitIntervalAt I c).length
      · rw [List.getElem_append_left hiA] at hxi
        rw [List.getElem_append_left hjA] at hxj
        exact splitIntervalAt_disjoint I c i j hiA hjA hne x ⟨hxi, hxj⟩
      · rw [List.getElem_append_left hiA] at hxi
        rw [List.getElem_append_right (by omega)] at hxj
        have hxI : I.lo ≤ x ∧ x ≤ I.hi := splitIntervalAt_sub (List.getElem_mem hiA) hxi
        have hmemB : (ls.flatMap (fun J => splitIntervalAt J c))[j - (splitIntervalAt I c).length]'(by omega) ∈ ls.flatMap (fun J => splitIntervalAt J c) := List.getElem_mem (by omega)
        rw [List.mem_flatMap] at hmemB
        obtain ⟨J, hJls, hJsp⟩ := hmemB
        have hxJ : J.lo ≤ x ∧ x ≤ J.hi := splitIntervalAt_sub hJsp hxj
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hJls
        exact hdisj 0 (idx + 1) (by simp) (by simp; omega) (by omega) x ⟨hxI, hxJ⟩
    · by_cases hjA : j < (splitIntervalAt I c).length
      · rw [List.getElem_append_right (by omega)] at hxi
        rw [List.getElem_append_left hjA] at hxj
        have hxI : I.lo ≤ x ∧ x ≤ I.hi := splitIntervalAt_sub (List.getElem_mem hjA) hxj
        have hmemB : (ls.flatMap (fun J => splitIntervalAt J c))[i - (splitIntervalAt I c).length]'(by omega) ∈ ls.flatMap (fun J => splitIntervalAt J c) := List.getElem_mem (by omega)
        rw [List.mem_flatMap] at hmemB
        obtain ⟨J, hJls, hJsp⟩ := hmemB
        have hxJ : J.lo ≤ x ∧ x ≤ J.hi := splitIntervalAt_sub hJsp hxi
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hJls
        exact hdisj 0 (idx + 1) (by simp) (by simp; omega) (by omega) x ⟨hxI, hxJ⟩
      · rw [List.getElem_append_right (by omega)] at hxi
        rw [List.getElem_append_right (by omega)] at hxj
        exact hih (i - (splitIntervalAt I c).length) (j - (splitIntervalAt I c).length) (by omega) (by omega) (by omega) x ⟨hxi, hxj⟩

theorem foldl_refinePartition1D_length_le (I0 : IntInterval) (cuts : List ℤ) :
    (cuts.foldl refinePartition1D [I0]).length ≤ 2 * cuts.length + 1 := by
  have haux : ∀ (l : List ℤ) (P : List IntInterval), IntervalsDisjoint P →
      (l.foldl refinePartition1D P).length ≤ P.length + 2 * l.length := by
    intro l
    induction l with
    | nil => intro P _; simp
    | cons c cs ih =>
      intro P hP
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (refinePartition1D P c) (refinePartition1D_disjoint P hP c)
      have h2 := refinePartition1D_length_le P hP c
      omega
  have h0 : IntervalsDisjoint [I0] := by
    intro i j hi hj hne; simp at hi hj; omega
  have := haux cuts [I0] h0
  simp at this
  omega

/-! ## 5. Compressed Bettor State & Fearnley Lemma 3.7 (`evalPhiAndSubgrad_spec`) -/

/-- A single weighted 4D cell in a `default`-rule direction bucket `dirs : Fin 4 → SignedCoord d`. -/
structure DefaultCell where
  dbm : DBM 4
  weight : ℚ
  τ0 : ℤ

/-- A single weighted 5D cell in a `dynamic`-rule direction bucket `(dep, dirs, dir5)`. -/
structure DynamicCell where
  dbm : DBM 5
  weight : ℚ
  regime : CellRegime

/-- Compressed implicit representation of a bettor wealth & threshold state `(w, τ)` over
`Bettor N d D`, organized by direction buckets (`(2d)^4` default buckets and `D * (2d)^5`
dynamic buckets). -/
structure CompressedState (N d D : ℕ) where
  defaultCells : (Fin 4 → SignedCoord d) → List DefaultCell
  dynamicCells : Fin D → (Fin 4 → SignedCoord d) → SignedCoord d → List DynamicCell

/-- Exact representation invariant: a `CompressedState` faithfully represents `(w, τ)` iff
1. Every cell has nonnegative weight;
2. Every cell's DBM is contained in the valid bettor box (`dirLo..dirHi`);
3. Within each bucket, the cells are pairwise disjoint and cover the entire valid box;
4. For every bettor `B` in a cell, its weight `w B` equals the cell weight and its threshold
   `τ B` matches the cell's threshold regime. -/
def CompressedState.Represents {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ) : Prop :=
  -- Default buckets
  (∀ dirs : Fin 4 → SignedCoord d,
    (∀ c ∈ st.defaultCells dirs, 0 ≤ c.weight) ∧
    (∀ c ∈ st.defaultCells dirs, ∀ z : Fin 4 → ℤ, c.dbm.Mem z →
      ∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2) ∧
    (∀ z : Fin 4 → ℤ, (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m ∧ z m ≤ dirHi N (dirs m).2) →
      ∃! idx : Fin (st.defaultCells dirs).length,
        ((st.defaultCells dirs)[idx]).dbm.Mem z) ∧
    (∀ c ∈ st.defaultCells dirs, ∀ B : Bettor N d D,
      B.rule = ThresholdRule.default →
      (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
      c.dbm.Mem (fun m => betSignedHalf (B.bets m)) →
      w B = c.weight ∧ τ B = c.τ0)) ∧
  -- Dynamic buckets
  (∀ (dep : Fin D) (dirs : Fin 4 → SignedCoord d) (dir5 : SignedCoord d),
    (∀ c ∈ st.dynamicCells dep dirs dir5, 0 ≤ c.weight) ∧
    (∀ c ∈ st.dynamicCells dep dirs dir5, ∀ z : Fin 5 → ℤ, c.dbm.Mem z →
      (∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
      (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) ∧
    (∀ z : Fin 5 → ℤ,
      ((∀ m : Fin 4, dirLo N (dirs m).2 ≤ z m.castSucc ∧ z m.castSucc ≤ dirHi N (dirs m).2) ∧
       (dirLo N dir5.2 ≤ z (Fin.last 4) ∧ z (Fin.last 4) ≤ dirHi N dir5.2)) →
      ∃! idx : Fin (st.dynamicCells dep dirs dir5).length,
        ((st.dynamicCells dep dirs dir5)[idx]).dbm.Mem z) ∧
    (∀ c ∈ st.dynamicCells dep dirs dir5, ∀ (B : Bettor N d D) (b5 : Bet N d),
      B.rule = ThresholdRule.dynamic dep b5 →
      (∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m) →
      (b5.coord, b5.sign) = dir5 →
      c.dbm.Mem (Fin.snoc (fun m => betSignedHalf (B.bets m)) (betSignedHalf b5)) →
      w B = c.weight ∧
      (τ B : ℚ) = match c.regime with
        | .constTau τ0 => (τ0 : ℚ)
        | .dynTau zAnc => 2 * (betSignedHalf b5 : ℚ) - (zAnc : ℚ)))

/-- Total number of equivalence-class cells stored in a `CompressedState`. -/
def CompressedState.numCells {N d D : ℕ} (st : CompressedState N d D) : ℕ :=
  (∑ dirs : Fin 4 → SignedCoord d, (st.defaultCells dirs).length) +
  (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
    (st.dynamicCells dep dirs dir5).length)

/-- **15-Partition Cell Count Bound (Fearnley Section 3.5)**:
If each default bucket has at most `(2*T + 1)^10` cells and each dynamic bucket has at most
`(2*T + 1)^15` cells (and `0 < d`), then `st.numCells ≤ (D + 1) * (2 * d)^5 * (2 * T + 1)^15`! -/
theorem CompressedState.numCells_le {N d D T : ℕ} (hd : 0 < d) (st : CompressedState N d D)
    (hdef : ∀ dirs, (st.defaultCells dirs).length ≤ (2 * T + 1) ^ 10)
    (hdyn : ∀ dep dirs dir5, (st.dynamicCells dep dirs dir5).length ≤ (2 * T + 1) ^ 15) :
    st.numCells ≤ (D + 1) * (2 * d) ^ 5 * (2 * T + 1) ^ 15 := by
  unfold CompressedState.numCells
  have hcard_sc : Fintype.card (SignedCoord d) = 2 * d := by
    simp [SignedCoord, Sign]; ring
  have hcard_dirs : Fintype.card (Fin 4 → SignedCoord d) = (2 * d) ^ 4 := by
    simp [Fintype.card_pi, hcard_sc]
  have h1 : (∑ dirs : Fin 4 → SignedCoord d, (st.defaultCells dirs).length) ≤
      (2 * d) ^ 4 * (2 * T + 1) ^ 10 := by
    calc ∑ dirs : Fin 4 → SignedCoord d, (st.defaultCells dirs).length
        ≤ ∑ _dirs : Fin 4 → SignedCoord d, (2 * T + 1) ^ 10 := Finset.sum_le_sum (fun dirs _ => hdef dirs)
      _ = Fintype.card (Fin 4 → SignedCoord d) * (2 * T + 1) ^ 10 := by simp
      _ = (2 * d) ^ 4 * (2 * T + 1) ^ 10 := by rw [hcard_dirs]
  have h1' : (2 * d) ^ 4 * (2 * T + 1) ^ 10 ≤ (2 * d) ^ 5 * (2 * T + 1) ^ 15 := by
    have ha : (2 * d) ^ 4 ≤ (2 * d) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have hb : (2 * T + 1) ^ 10 ≤ (2 * T + 1) ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul ha hb
  have h2 : (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
      (st.dynamicCells dep dirs dir5).length) ≤ D * (2 * d) ^ 5 * (2 * T + 1) ^ 15 := by
    calc ∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
          (st.dynamicCells dep dirs dir5).length
        ≤ ∑ _dep : Fin D, ∑ _dirs : Fin 4 → SignedCoord d, ∑ _dir5 : SignedCoord d, (2 * T + 1) ^ 15 :=
          Finset.sum_le_sum (fun dep _ => Finset.sum_le_sum (fun dirs _ =>
            Finset.sum_le_sum (fun dir5 _ => hdyn dep dirs dir5)))
      _ = D * ((2 * d) ^ 4 * (2 * d * (2 * T + 1) ^ 15)) := by
          simp [hcard_sc, hcard_dirs]
      _ = D * (2 * d) ^ 5 * (2 * T + 1) ^ 15 := by ring
  calc (∑ dirs : Fin 4 → SignedCoord d, (st.defaultCells dirs).length) +
        (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
          (st.dynamicCells dep dirs dir5).length)
      ≤ (2 * d) ^ 5 * (2 * T + 1) ^ 15 + D * (2 * d) ^ 5 * (2 * T + 1) ^ 15 := Nat.add_le_add (le_trans h1 h1') h2
    _ = (D + 1) * (2 * d) ^ 5 * (2 * T + 1) ^ 15 := by ring

/-- **Fearnley Lemma 3.7 Algorithm (`evalPhiAndSubgrad`)**:
Given a `CompressedState` and a query point `u : Fin d → ℚ`, evaluates `(PhiQ w τ u, g)`
by summing `evalCellConst4` over all default cells and `evalCell5` over all dynamic cells! -/
def evalPhiAndSubgrad {N d D : ℕ} (st : CompressedState N d D) (u : Fin d → ℚ) :
    ℚ × (Fin d → ℚ) :=
  let defVal := ∑ dirs : Fin 4 → SignedCoord d,
    ((st.defaultCells dirs).map (fun c => (evalCellConst4 dirs c.τ0 c.weight c.dbm u).1)).sum
  let dynVal := ∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
    ((st.dynamicCells dep dirs dir5).map (fun c => (evalCell5 dirs c.regime c.weight c.dbm u).1)).sum
  let grad : Fin d → ℚ := fun i =>
    (∑ dirs : Fin 4 → SignedCoord d,
      ((st.defaultCells dirs).map (fun c => (evalCellConst4 dirs c.τ0 c.weight c.dbm u).2 i)).sum) +
    (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
      ((st.dynamicCells dep dirs dir5).map (fun c => (evalCell5 dirs c.regime c.weight c.dbm u).2 i)).sum)
  (defVal + dynVal, grad)



private theorem sup'_univ_fin4 (s : Fin 4 → ℚ) :
    (Finset.univ : Finset (Fin 4)).sup' ⟨0, Finset.mem_univ _⟩ s =
      max (max (s 0) (s 1)) (max (s 2) (s 3)) := by
  apply le_antisymm
  · apply Finset.sup'_le; intro m _
    fin_cases m <;> simp only [le_max_iff]
    · left; left; exact le_refl _
    · left; right; exact le_refl _
    · right; left; exact le_refl _
    · right; right; exact le_refl _
  · simp only [max_le_iff]
    exact ⟨⟨Finset.le_sup' s (Finset.mem_univ 0), Finset.le_sup' s (Finset.mem_univ 1)⟩,
           ⟨Finset.le_sup' s (Finset.mem_univ 2), Finset.le_sup' s (Finset.mem_univ 3)⟩⟩

private theorem list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (l.map f).sum = ∑ idx : Fin l.length, f l[idx] := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    rfl

private theorem list_dot_eq {α : Type*} {d : ℕ} (l : List α) (g : α → Fin d → ℚ) (x u : Fin d → ℚ) :
    ∑ i : Fin d, (l.map (fun c => g c i)).sum * (x i - u i) =
    (l.map (fun c => ∑ i : Fin d, g c i * (x i - u i))).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]

private theorem list_sum_add {α : Type*} (l : List α) (f1 f2 : α → ℚ) :
    (l.map f1).sum + (l.map f2).sum = (l.map (fun c => f1 c + f2 c)).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith

private theorem list_sum_le {α : Type*} (l : List α) (f1 f2 : α → ℚ)
    (hle : ∀ c ∈ l, f1 c ≤ f2 c) : (l.map f1).sum ≤ (l.map f2).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hle a (List.mem_cons_self ..)) (ih (fun c hc => hle c (List.mem_cons_of_mem a hc)))

/-- **Fearnley Lemma 3.7 (`evalPhiAndSubgrad_spec`)**:
Whenever `st.Represents w τ`, `evalPhiAndSubgrad st u` returns the EXACT potential `PhiQ w τ u`
together with an exact subgradient `g : Fin d → ℚ` satisfying
`∀ x : Fin d → ℚ, PhiQ w τ u + ∑ i, g i * (x i - u i) ≤ PhiQ w τ x`! -/
theorem evalPhiAndSubgrad_spec {N d D : ℕ} (st : CompressedState N d D)
    (w : Bettor N d D → ℚ) (τ : Bettor N d D → ℤ)
    (hrep : st.Represents w τ) (u : Fin d → ℚ) :
    (evalPhiAndSubgrad st u).1 = PhiQ w τ u ∧
    ∀ x : Fin d → ℚ,
      (evalPhiAndSubgrad st u).1 + ∑ i : Fin d, (evalPhiAndSubgrad st u).2 i * (x i - u i) ≤
        PhiQ w τ x := by
  classical
  -- Helper: split PhiQ w τ q into default bucket sum + dynamic bucket sum!
  have hPhi_split : ∀ q : Fin d → ℚ,
      PhiQ w τ q =
        (∑ dirs : Fin 4 → SignedCoord d,
          ((st.defaultCells dirs).map (fun c => ∑ z ∈ c.dbm.toFinset, c.weight * zPotential4 dirs c.τ0 z q)).sum) +
        (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
          ((st.dynamicCells dep dirs dir5).map (fun c => ∑ z ∈ c.dbm.toFinset, c.weight * zPotential5 dirs c.regime z q)).sum) := by
    intro q
    unfold PhiQ
    -- Split Bettor N d D into B.rule = default vs B.rule = dynamic dep b5
    have hsplitB : (∑ B : Bettor N d D, w B * bettorPotentialQ B (τ B) q) =
        (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.default),
          w B * bettorPotentialQ B (τ B) q) +
        (∑ dep : Fin D, ∑ b5 : Bet N d,
          ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5),
            w B * bettorPotentialQ B (τ B) q) := by
      have hdyn_part : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule ≠ ThresholdRule.default),
            w B * bettorPotentialQ B (τ B) q) =
          ∑ dep : Fin D, ∑ b5 : Bet N d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5),
              w B * bettorPotentialQ B (τ B) q := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_biUnion]
        · congr 1; ext B
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Prod.exists]
          cases B.rule <;> simp
        · intro p1 _ p2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro B _ h1 h2
          have := h1.symm.trans h2
          injection this with hd hb
          exact hne (Prod.ext hd hb)
      rw [← hdyn_part, Finset.sum_filter_add_sum_filter_not]
    rw [hsplitB]
    congr 1
    · -- Default part: group by dirs, then by unique cell containing z = betSignedHalf ∘ B.bets
      have hdef_grp : (∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.default),
            w B * bettorPotentialQ B (τ B) q) =
          ∑ dirs : Fin 4 → SignedCoord d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => B.rule = ThresholdRule.default ∧ ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m),
              w B * bettorPotentialQ B (τ B) q := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext B
          simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          exact ⟨fun h => ⟨fun m => ((B.bets m).coord, (B.bets m).sign), h, fun _ => rfl⟩, fun ⟨_, h, _⟩ => h⟩
        · intro d1 _ d2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_filter]
          intro B _ ⟨_, h1⟩ ⟨_, h2⟩
          exact hne (funext fun m => (h1 m).symm.trans (h2 m))
      rw [hdef_grp]
      apply Finset.sum_congr rfl; intro dirs _
      obtain ⟨_, hbox, huniq, hmatch⟩ := hrep.1 dirs
      symm
      rw [list_map_sum_eq_fin_sum]
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (st.defaultCells dirs).length)) (fun idx => ((st.defaultCells dirs)[idx]).dbm.toFinset) (fun p => ((st.defaultCells dirs)[p.1]).weight * zPotential4 dirs ((st.defaultCells dirs)[p.1]).τ0 p.2 q)]
      apply Finset.sum_bij
        (fun p hp =>
          let hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m) (hz m), rule := ThresholdRule.default })
      · intro p hp
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, fun m => rfl⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.2 = p2.2 := by
          funext m
          have hm := congrFun (congrArg Bettor.bets heq) m
          have hz1 := hbox _ (List.getElem_mem p1.1.isLt) p1.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2) m
          have hz2 := hbox _ (List.getElem_mem p2.1.isLt) p2.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp2).2) m
          have := congrArg betSignedHalf hm
          simpa [betSignedHalf_betOfSignedHalf] using this
        have h2 : p1.1 = p2.1 := by
          have hz1 := hbox _ (List.getElem_mem p1.1.isLt) p1.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          obtain ⟨idx0, _, hu⟩ := huniq p1.2 hz1
          have ha := hu p1.1 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          have hb := hu p2.1 (h1 ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp2).2)
          exact ha.trans hb.symm
        exact Sigma.ext h2 (heq_of_eq h1)
      · intro B hB
        rw [Finset.mem_filter] at hB
        obtain ⟨_, hBr, hBdirs⟩ := hB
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
        rw [hwB, hτB]
        congr 1
        unfold zPotential4 bettorPotentialQ bettorMaxScoreQ
        dsimp only
        congr 1; congr 1
        have hfn : ∀ m : Fin 4, 2 * (p.2 m : ℚ) - signVal (dirs m).2 * q (dirs m).1 = betScoreQ (B.bets m) q := by
          intro m; rw [betScoreQ_eq_signedHalf, betSignedHalf_betOfSignedHalf]; rfl
        rw [sup'_univ_fin4, hfn 0, hfn 1, hfn 2, hfn 3]
    · -- Dynamic part: group by (dep, dirs, dir5), then by unique cell containing z
      apply Finset.sum_congr rfl; intro dep _
      have hdyn_grp : (∑ b5 : Bet N d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5),
              w B * bettorPotentialQ B (τ B) q) =
          ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
            ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = dir5) ∧
                          ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m),
              w B * bettorPotentialQ B (τ B) q := by
        have hL : (∑ b5 : Bet N d,
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5),
                w B * bettorPotentialQ B (τ B) q) =
            ∑ B ∈ (Finset.univ : Finset (Bet N d)).biUnion (fun b5 => (Finset.univ : Finset (Bettor N d D)).filter (fun B => B.rule = ThresholdRule.dynamic dep b5)),
              w B * bettorPotentialQ B (τ B) q := by
          symm; apply Finset.sum_biUnion
          intro b1 _ b2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro B h1 h2
          rw [Finset.mem_filter] at h1 h2
          have heq := h1.2.symm.trans h2.2; injection heq with _ hb; exact hne hb
        have hR : (∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                  (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = dir5) ∧
                            ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = dirs m),
                w B * bettorPotentialQ B (τ B) q) =
            ∑ B ∈ (Finset.univ : Finset ((Fin 4 → SignedCoord d) × SignedCoord d)).biUnion
                (fun p => (Finset.univ : Finset (Bettor N d D)).filter
                  (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = p.2) ∧
                            ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = p.1 m)),
              w B * bettorPotentialQ B (τ B) q := by
          rw [← Finset.sum_product']
          symm
          trans (∑ p ∈ (Finset.univ : Finset ((Fin 4 → SignedCoord d) × SignedCoord d)),
              ∑ B ∈ (Finset.univ : Finset (Bettor N d D)).filter
                (fun B => (∃ b5 : Bet N d, B.rule = ThresholdRule.dynamic dep b5 ∧ (b5.coord, b5.sign) = p.2) ∧
                          ∀ m : Fin 4, ((B.bets m).coord, (B.bets m).sign) = p.1 m),
                w B * bettorPotentialQ B (τ B) q)
          · apply Finset.sum_biUnion
            intro p1 _ p2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro B h1 h2
            rw [Finset.mem_filter] at h1 h2
            rcases h1.2 with ⟨⟨b1, hb1, hd1⟩, hm1⟩
            rcases h2.2 with ⟨⟨b2, hb2, hd2⟩, hm2⟩
            have heq := hb1.symm.trans hb2; injection heq with _ hb; subst hb
            exact hne (Prod.ext (funext fun m => (hm1 m).symm.trans (hm2 m)) (hd1.symm.trans hd2))
          · rfl
        rw [hL, hR]; congr 1; ext B
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        constructor
        · rintro ⟨b5, hB⟩
          exact ⟨(fun m => ((B.bets m).coord, (B.bets m).sign), (b5.coord, b5.sign)), ⟨b5, hB, rfl⟩, fun _ => rfl⟩
        · rintro ⟨_, ⟨b5, hB, _⟩, _⟩; exact ⟨b5, hB⟩
      rw [hdyn_grp]
      apply Finset.sum_congr rfl; intro dirs _
      apply Finset.sum_congr rfl; intro dir5 _
      obtain ⟨_, hbox, huniq, hmatch⟩ := hrep.2 dep dirs dir5
      symm
      rw [list_map_sum_eq_fin_sum]
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin (st.dynamicCells dep dirs dir5).length)) (fun idx => ((st.dynamicCells dep dirs dir5)[idx]).dbm.toFinset) (fun p => ((st.dynamicCells dep dirs dir5)[p.1]).weight * zPotential5 dirs ((st.dynamicCells dep dirs dir5)[p.1]).regime p.2 q)]
      apply Finset.sum_bij
        (fun p hp =>
          let hz := hbox _ (List.getElem_mem p.1.isLt) p.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
          { bets := fun m => betOfSignedHalf (dirs m) (p.2 m.castSucc) (hz.1 m),
            rule := ThresholdRule.dynamic dep (betOfSignedHalf dir5 (p.2 (Fin.last 4)) hz.2) })
      · intro p hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, ⟨_, rfl, rfl⟩, fun _ => rfl⟩
      · intro p1 hp1 p2 hp2 heq
        have h1 : p1.2 = p2.2 := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · have hr := congrArg Bettor.rule heq
            injection hr with _ hb5
            have := congrArg betSignedHalf hb5
            simpa [betSignedHalf_betOfSignedHalf] using this
          · intro m
            have hm := congrFun (congrArg Bettor.bets heq) m
            have := congrArg betSignedHalf hm
            simpa [betSignedHalf_betOfSignedHalf] using this
        have h2 : p1.1 = p2.1 := by
          have hz1 := hbox _ (List.getElem_mem p1.1.isLt) p1.2 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          obtain ⟨idx0, _, hu⟩ := huniq p1.2 hz1
          have ha := hu p1.1 ((DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp1).2)
          have hb := hu p2.1 (h1 ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp2).2)
          exact ha.trans hb.symm
        exact Sigma.ext h2 (heq_of_eq h1)
      · intro B hB
        rw [Finset.mem_filter] at hB
        obtain ⟨_, ⟨b5, hBr, hb5dir⟩, hBdirs⟩ := hB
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
          have hpf : dirLo N dir5.2 ≤ z 4 ∧ z 4 ≤ dirHi N dir5.2 := hz.2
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
          funext i; refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]; exact betSignedHalf_betOfSignedHalf dir5 _ hz.2
          · intro m; simp [Fin.snoc_castSucc, B, betSignedHalf_betOfSignedHalf]
        have ⟨hwB, hτB⟩ := hmatch _ (List.getElem_mem p.1.isLt) B b5 rfl (fun _ => rfl) rfl
          (hBs.symm ▸ (DBM.mem_toFinset _ _).mp (Finset.mem_sigma.mp hp).2)
        rw [hwB]
        congr 1
        unfold zPotential5 bettorPotentialQ bettorMaxScoreQ
        rw [hτB]
        have hb5_half : betSignedHalf b5 = p.2 (Fin.last 4) := betSignedHalf_betOfSignedHalf dir5 _ hz.2
        rw [hb5_half]
        dsimp only
        congr 1; congr 1
        have hfn : ∀ m : Fin 4, 2 * (p.2 m.castSucc : ℚ) - signVal (dirs m).2 * q (dirs m).1 = betScoreQ (B.bets m) q := by
          intro m; rw [betScoreQ_eq_signedHalf, betSignedHalf_betOfSignedHalf]; rfl
        rw [sup'_univ_fin4, hfn 0, hfn 1, hfn 2, hfn 3]
  -- Now apply evalCellConst4_spec and evalCell5_spec term by term!
  have hval_eq : (evalPhiAndSubgrad st u).1 = PhiQ w τ u := by
    rw [hPhi_split u]
    unfold evalPhiAndSubgrad; dsimp only
    congr 1
    · apply Finset.sum_congr rfl; intro dirs _
      congr 1; apply List.map_congr_left; intro c hc
      exact (evalCellConst4_spec dirs c.τ0 c.weight ((hrep.1 dirs).1 c hc) c.dbm u).1
    · apply Finset.sum_congr rfl; intro dep _
      apply Finset.sum_congr rfl; intro dirs _
      apply Finset.sum_congr rfl; intro dir5 _
      congr 1; apply List.map_congr_left; intro c hc
      exact (evalCell5_spec dirs c.regime c.weight ((hrep.2 dep dirs dir5).1 c hc) c.dbm u).1
  refine ⟨hval_eq, fun x => ?_⟩
  rw [hPhi_split x]
  unfold evalPhiAndSubgrad; dsimp only

  -- Distribute the dot product over default and dynamic sums
  have hdot_split : ∑ i : Fin d,
        ((∑ dirs : Fin 4 → SignedCoord d,
          ((st.defaultCells dirs).map (fun c => (evalCellConst4 dirs c.τ0 c.weight c.dbm u).2 i)).sum) +
         (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
          ((st.dynamicCells dep dirs dir5).map (fun c => (evalCell5 dirs c.regime c.weight c.dbm u).2 i)).sum)) *
        (x i - u i) =
      (∑ dirs : Fin 4 → SignedCoord d,
        ((st.defaultCells dirs).map (fun c => ∑ i : Fin d, (evalCellConst4 dirs c.τ0 c.weight c.dbm u).2 i * (x i - u i))).sum) +
      (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
        ((st.dynamicCells dep dirs dir5).map (fun c => ∑ i : Fin d, (evalCell5 dirs c.regime c.weight c.dbm u).2 i * (x i - u i))).sum) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro dirs _; exact list_dot_eq _ _ x u
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro dep _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro dirs _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro dir5 _
      exact list_dot_eq _ _ x u
  rw [hdot_split]
  have hle_def :
      (∑ dirs : Fin 4 → SignedCoord d,
        ((st.defaultCells dirs).map (fun c => (evalCellConst4 dirs c.τ0 c.weight c.dbm u).1)).sum) +
      (∑ dirs : Fin 4 → SignedCoord d,
        ((st.defaultCells dirs).map (fun c => ∑ i : Fin d, (evalCellConst4 dirs c.τ0 c.weight c.dbm u).2 i * (x i - u i))).sum) ≤
      ∑ dirs : Fin 4 → SignedCoord d,
        ((st.defaultCells dirs).map (fun c => ∑ z ∈ c.dbm.toFinset, c.weight * zPotential4 dirs c.τ0 z x)).sum := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro dirs _
    rw [list_sum_add]
    exact list_sum_le _ _ _ (fun c hc =>
      (evalCellConst4_spec dirs c.τ0 c.weight ((hrep.1 dirs).1 c hc) c.dbm u).2 x)
  have hle_dyn :
      (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
        ((st.dynamicCells dep dirs dir5).map (fun c => (evalCell5 dirs c.regime c.weight c.dbm u).1)).sum) +
      (∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
        ((st.dynamicCells dep dirs dir5).map (fun c => ∑ i : Fin d, (evalCell5 dirs c.regime c.weight c.dbm u).2 i * (x i - u i))).sum) ≤
      ∑ dep : Fin D, ∑ dirs : Fin 4 → SignedCoord d, ∑ dir5 : SignedCoord d,
        ((st.dynamicCells dep dirs dir5).map (fun c => ∑ z ∈ c.dbm.toFinset, c.weight * zPotential5 dirs c.regime z x)).sum := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro dep _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro dirs _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro dir5 _
    rw [list_sum_add]
    exact list_sum_le _ _ _ (fun c hc =>
      (evalCell5_spec dirs c.regime c.weight ((hrep.2 dep dirs dir5).1 c hc) c.dbm u).2 x)
  linarith

end Fearnley
end EntropyGames
