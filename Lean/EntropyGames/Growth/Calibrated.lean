import EntropyGames.Growth.PadBits
import EntropyGames.Growth.Report

/-! Transfer rate optimality and one-sided *row* inequalities from the
    precision-padded instance. The quantifier over rows permits independent
    replies at a Tribune state shared by several Despot states. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyDyadic TM2.BitPolyAlgebra Fearnley FullHistory Isolation
set_option autoImplicit false
variable {n m r : ℕ} (hn : 0 < n) (G : Game (Fin n) (Fin m) (Fin r)) (k : ℕ)

def liftMax (τ : TribuneHistoryStrategy G) : TribuneHistoryStrategy (padGame hn G k) :=
  fun h i a => ⟨oldIndex r k (τ h i a).val,Finset.mem_map.mpr ⟨_,(τ h i a).property,rfl⟩⟩

theorem lift_project (t : (padGame hn G k).TribunePolicy) :
    liftMax hn G k (TribunePolicy.toHistory (originalPolicy hn G k t)) =
      TribunePolicy.toHistory t := by
  funext h i a
  apply Subtype.ext
  exact Fin.ext rfl

theorem old_row (p : Fin r) (j : Fin n) :
    (padGame hn G k).weight (oldIndex r k p) j = G.weight p j := by
  change (if h : p.val < r then G.weight ⟨p.val,h⟩ j else 1) = _
  simp [p.isLt]

theorem padded_weight (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G)
    (l : ℕ) (h : List (Fin n)) (i : Fin n) :
    historyWeight (padGame hn G k) σ (liftMax hn G k τ) l h i =
      historyWeight G σ τ l h i := by
  induction l generalizing h i with
  | zero => rfl
  | succ l ih =>
    simp only [historyWeight]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg₂ (· * ·) (congrArg (Nat.cast : ℕ → ℝ) (old_row hn G k _ j)) (ih _ j)

theorem padded_payoff (σ : DespotHistoryStrategy G) (τ : TribuneHistoryStrategy G)
    (i : Fin n) :
    historyPayoff (padGame hn G k) σ (liftMax hn G k τ) i = historyPayoff G σ τ i := by
  unfold historyPayoff
  simp only [padded_weight]

def fineGame := padGame hn G (extra G)

def fineSolution : ExactGameSolution G :=
  projectSolution hn G (extra G)
    (solveIntGameFast (fineGame hn G) (fearnleyContractionAnswerPoly (fineGame hn G)))

def fineMatrix :=
  G.roundMatrix (fineSolution hn G).despotPolicy (fineSolution hn G).tribunePolicy

theorem fineMatrix_eq :
    fineMatrix hn G = chosenMatrix (internalInput (fineGame hn G)) :=
  matrix_projection hn G (extra G)
    (solveIntGameFast (fineGame hn G) (fearnleyContractionAnswerPoly (fineGame hn G)))

theorem fine_optimal :
    let s := fineSolution hn G
    let A := fineMatrix hn G
    (∀ τ i, historyPayoff G (DespotPolicy.toHistory s.despotPolicy) τ i ≤ stateRadius A i) ∧
    (∀ σ i, stateRadius A i ≤ historyPayoff G σ (TribunePolicy.toHistory s.tribunePolicy) i) := by
  intro s A
  let H := fineGame hn G
  let z := solveIntGameFast H (fearnleyContractionAnswerPoly H)
  have hh := (solveIntGameFast_correct H _ (fearnleyContractionAnswerPoly_valid hn H)).1
  have eq : A = H.roundMatrix z.despotPolicy z.tribunePolicy := fineMatrix_eq hn G
  rw [eq]
  constructor
  · intro τ i
    rw [← padded_payoff hn G (extra G)]
    exact hh.1 _ i
  · intro σ i
    rw [← padded_payoff hn G (extra G)]
    change _ ≤ historyPayoff H σ (liftMax hn G (extra G)
      (TribunePolicy.toHistory (originalPolicy hn G (extra G) z.tribunePolicy))) i
    erw [lift_project hn G (extra G) z.tribunePolicy]
    exact hh.2 _ i

def LocalRows (s : ExactGameSolution G) (x : Fin n → ℝ) (δ : ℝ) : Prop :=
  (∀ i, ∀ p ∈ G.nextP (s.despotPolicy.val i), G.actionScore x δ p ≤ x i + δ^2) ∧
  (∀ i, ∀ a ∈ G.nextT i, x i - δ^2 ≤ G.actionScore x δ (s.tribunePolicy.val a))

theorem local_rows_fast (y : Fin n → ℚ) (hv : ValidContractionAnswer G y) :
    let x := fun i => (y i : ℝ)
    let δ := (2:ℝ)⁻¹ ^ canonicalDyadicK G
    LocalRows G (solveIntGameFast G y) x δ := by
  intro x δ
  let b := canonicalBitWidth G
  let l := canonicalDyadicK G
  let P := fpPrec l b
  let Y := fun i => quantizeY l P (y i)
  let score := fun p => evalActionScoreFP G Y l b p
  let g := Classical.choice (greedy_exists G (G.actionScore x δ))
  let a := greedyRecoverFP G score l b
  have he : ∀ p, |G.actionScore x δ p - δ * ((score p : ℝ) / 2^P)| ≤ δ^2 / 4 :=
    fun p => evalActionScoreFP_error G y l b p (fun i => (hv.1 i).1)
      (rowSum_le_two_pow_explicitSize G p)
  have hg := greedyValueError g a (δ^2/4) he
  constructor
  · intro i p hp
    exact upperResidual _ _ _ _ _ _ (he p) (hg i) (a.max_t (a.s.val i) p hp) (hv.2 i)
  · intro i t ht
    exact lowerResidual _ _ _ _ _ _ (he (a.t.val t)) (hg i) (a.min_s i t ht) (hv.2 i)

noncomputable def fineDelta := (2:ℝ)⁻¹ ^ canonicalDyadicK (fineGame hn G)
noncomputable def fineVector (i : Fin n) := (fearnleyContractionAnswerPoly (fineGame hn G) i : ℝ)

theorem fine_local : LocalRows G (fineSolution hn G) (fineVector hn G) (fineDelta hn G) := by
  let H := fineGame hn G
  let z := solveIntGameFast H (fearnleyContractionAnswerPoly H)
  let x := fineVector hn G
  let δ := fineDelta hn G
  have hh := local_rows_fast H _ (fearnleyContractionAnswerPoly_valid hn H)
  have he (p : Fin r) : H.actionScore x δ (oldIndex r (extra G) p) = G.actionScore x δ p := by
    unfold Game.actionScore
    simp only [H,fineGame,old_row]
  constructor
  · intro i p hp
    rw [← he p]
    exact hh.1 i _ (Finset.mem_map.mpr ⟨p,hp,rfl⟩)
  · intro i t ht
    rw [← he]
    have hp : oldIndex r (extra G) ((fineSolution hn G).tribunePolicy.val t) =
        z.tribunePolicy.val t := Fin.ext rfl
    rw [hp]
    exact hh.2 i t ht

theorem fine_valid :
    0 < fineDelta hn G ∧ fineDelta hn G ≤ 1/4 ∧
    100 * Real.log ((2 * (2:ℝ)^canonicalBitWidth G) ^ (12*n^3)) ≤ Real.log (1 / fineDelta hn G) ∧
    LocalRows G (fineSolution hn G) (fineVector hn G) (fineDelta hn G) := by
  refine ⟨by unfold fineDelta; positivity,?_,fine_log_discount hn G (one_le_pow₀ (by norm_num))
    (le_refl _),fine_local hn G⟩
  have hk : 2 ≤ canonicalDyadicK (fineGame hn G) := by unfold canonicalDyadicK polyDyadicK; omega
  exact (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hk).trans (by norm_num)

end EntropyGames.Growth
