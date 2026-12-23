import EntropyGames.Growth.PrecisionMachine

/-!
# Simultaneous comparisons for the two rectangular row families

A best reply to a fixed Despot strategy may depend on the source as well
as on the current Tribune state. We use a legal history strategy to realize
every such row selection, so the comparison of the first coordinates is
unconditional. The equal-rate comparison is factored out separately.
-/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r))

def rows (p : Fin n → Fin r) (i j : Fin n) := G.weight (p i) j

def upperLegal (s : G.DespotPolicy) (p : Fin n → Fin r) :=
  ∀ i, p i ∈ G.nextP (s.val i)

noncomputable def reply (s : G.DespotPolicy) (p : Fin n → Fin r) (hp : upperLegal G s p) :
    TribuneHistoryStrategy G :=
  fun _ i a => if h : a = s.val i then ⟨p i, h.symm ▸ hp i⟩
    else ⟨(G.nextP_nonempty a).choose,(G.nextP_nonempty a).choose_spec⟩

theorem row_payoff (s : G.DespotPolicy) (p : Fin n → Fin r) (hp : upperLegal G s p) (i : Fin n) :
    historyPayoff G (DespotPolicy.toHistory s) (reply G s p hp) i = stateRadius (rows G p) i := by
  have hweights (k : ℕ) (h : List (Fin n)) (j : Fin n) :
      historyWeight G (DespotPolicy.toHistory s) (reply G s p hp) k h j =
        roundHistoryWeight (rows G p) k j := by
    induction k generalizing h j with
    | zero => rfl
    | succ k ih =>
      unfold historyWeight roundHistoryWeight
      apply Finset.sum_congr rfl
      intro l _
      rw [ih (h ++ [j]) l]
      simp [reply,DespotPolicy.toHistory,rows]
  have hm : ∀ a, ∃ b, 0 < rows G p a b := by
    intro a
    by_contra! h
    have hz : ∀ b, G.weight (p a) b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hp' := G.weight_pos (p a)
    simp [hz] at hp'
  unfold historyPayoff
  simp only [hweights]
  exact limsup_roundHistoryWeight_eq_stateRadius _ hm i

variable (hn : 0 < n)

theorem rate_rows (p : Fin n → Fin r)
    (hp : upperLegal G (fineSolution hn G).despotPolicy p) (s : G.DespotPolicy) (i : Fin n) :
    stateRadius (rows G p) i ≤ stateRadius (fineMatrix hn G) i ∧
    stateRadius (fineMatrix hn G) i ≤
      stateRadius (G.roundMatrix s (fineSolution hn G).tribunePolicy) i := by
  have h := fine_optimal hn G
  rw [← row_payoff G _ p hp, ← historyPayoff_positional G s (fineSolution hn G).tribunePolicy]
  exact ⟨h.1 _ i,h.2 _ i⟩

private theorem mono_score (x y : Fin n → ℝ) {δ : ℝ} (p : Fin r)
    (hd : 0 < δ) (hd' : δ ≤ 1) (h : ∀ j, x j ≤ y j) :
    G.actionScore x δ p ≤ G.actionScore y δ p := by
  unfold Game.actionScore
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply Real.log_le_log
  · have hpos : ∃ j, 0 < G.weight p j := by
      by_contra! he
      have hz : ∀ j, G.weight p j = 0 := fun j => Nat.eq_zero_of_le_zero (he j)
      have hp := G.weight_pos p
      simp [hz] at hp
    obtain ⟨j,hj⟩ := hpos
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j,Finset.mem_univ _,mul_pos (Nat.cast_pos.mpr hj) (Real.exp_pos _)⟩
  · refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h j) (sub_nonneg.mpr hd')) hd.le)

private theorem score_gap (x y : Fin n → ℝ) {δ M : ℝ} (p : Fin r)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hM : 0 ≤ M) (h : ∀ j, x j - y j ≤ M) :
    G.actionScore x δ p - G.actionScore y δ p ≤ (1-δ)*M := by
  let z := fun j => min (x j) (y j)
  have hz : ∀ j, |x j - z j| ≤ M := by
    intro j
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    unfold z
    rcases le_total (x j) (y j) with hxy|hyx
    · rw [min_eq_left hxy,sub_self]; exact hM
    · rw [min_eq_right hyx]; exact h j
  exact (sub_le_sub_left (mono_score G z y p hd hd' (fun _ => min_le_right _ _)) _).trans
    ((le_abs_self _).trans (actionScore_lipschitz G x z δ M p hd hd' hz))

theorem row_comparison (p : Fin n → Fin r) (x y : Fin n → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1)
    (h : ∀ i, x i - y i ≤ G.actionScore x δ (p i) - G.actionScore y δ (p i) + δ^2) :
    ∀ i, x i ≤ y i + δ := by
  intro i
  by_contra! bad
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image (fun j => x j - y j)
    ⟨i,Finset.mem_univ _⟩
  have hmax : ∀ l, x l - y l ≤ x j - y j := fun l => hj l (Finset.mem_univ _)
  have hlt : δ < x j - y j := by linarith [hmax i]
  have hgap := score_gap G x y (p j) hd hd' (hd.trans hlt).le hmax
  nlinarith [h j]

def FixedRows (p : Fin n → Fin r) (δ : ℝ) (y : Fin n → ℝ) :=
  ∀ i, G.actionScore y δ (p i) = y i

theorem fixed_pair_gap (p : Fin n → Fin r)
    (hp : upperLegal G (fineSolution hn G).despotPolicy p) (s : G.DespotPolicy)
    (x y : Fin n → ℝ) (hx : FixedRows G p (fineDelta hn G) x)
    (hy : FixedRows G (fun i => (fineSolution hn G).tribunePolicy.val (s.val i)) (fineDelta hn G) y)
    (i : Fin n) : x i ≤ y i + 2 * fineDelta hn G := by
  obtain ⟨hd,hd',_,hu,hl⟩ := fine_valid hn G
  have h1 : fineDelta hn G ≤ 1 := by linarith
  let z := fineVector hn G
  have ha := row_comparison G p x z hd h1 (fun a => by
    rw [hx]
    have h := hu a (p a) (hp a)
    unfold z; linarith) i
  have hb := row_comparison G (fun j => (fineSolution hn G).tribunePolicy.val (s.val j))
    z y hd h1 (fun a => by
      have e : G.actionScore y (fineDelta hn G) ((fineSolution hn G).tribunePolicy.val (s.val a)) =
          y a := hy a
      rw [e]
      have h := hl a (s.val a) (s.property a)
      unfold z; linarith) i
  linarith

end EntropyGames.Growth
