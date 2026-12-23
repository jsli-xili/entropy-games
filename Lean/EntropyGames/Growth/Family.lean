import EntropyGames.Growth.Windows

/-! Optimize the two row families separately at an auxiliary discount. -/
namespace EntropyGames.Growth
open Filter
open scoped Classical
set_option autoImplicit false
variable {n b : ℕ} {δ B L t : ℝ} {A D : Fin n → Fin n → ℕ}
  {x : Fin n → ℝ} (h : Scale n b δ B L t)

variable {m l : ℕ} (G : Game (Fin n) (Fin m) (Fin l)) (hn : 0 < n)

def upperGame (s : G.DespotPolicy) : Game (Fin n) (Fin m) (Fin l) where
  nextT i := {s.val i}
  nextP := G.nextP
  weight := G.weight
  nextT_nonempty _ := Finset.singleton_nonempty _
  nextP_nonempty := G.nextP_nonempty
  weight_pos := G.weight_pos

def lowerGame (u : G.TribunePolicy) : Game (Fin n) (Fin m) (Fin l) where
  nextT := G.nextT
  nextP a := {u.val a}
  weight := G.weight
  nextT_nonempty := G.nextT_nonempty
  nextP_nonempty _ := Finset.singleton_nonempty _
  weight_pos := G.weight_pos

include h

theorem family_fixed {a c : ℕ} (F : Game (Fin n) (Fin a) (Fin c))
    (hb : ∀ p, ∑ j, F.weight p j ≤ 2^b) :
    ∃ y, ∃ g : GreedyPair F (F.actionScore y δ),
      (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧ ∀ i, g.value i = y i := by
  have hw : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hB : Real.log ((2:ℝ)^b) ≤ B := (Real.log_le_iff_le_exp (by positivity)).mpr
    (by rw [h.expB];linarith)
  obtain ⟨y,⟨hy,he⟩,_⟩ := exists_unique_discounted_fixedPoint F B ((2:ℝ)^b) δ
    hw hB h.pos (by linarith [h.quarter]) (fun p => by exact_mod_cast hb p)
  exact ⟨y,Classical.choice (greedy_exists F (F.actionScore y δ)),hy,he⟩

variable (hb : b = canonicalBitWidth G)
include hb

theorem fixed_eq (p : Fin n → Fin l) (y : Fin n → ℝ) (box : ∀ i, 0 ≤ y i ∧ y i ≤ B)
    (hf : FixedRows G p δ y) : Equilibrium (rows G p) y b δ B := by
  have live (i : Fin n) : ∃ j, 0 < rows G p i j := by
    by_contra! hh
    have hz : ∀ j, rows G p i j = 0 := fun j => Nat.eq_zero_of_le_zero (hh j)
    have hp : 0 < ∑ j, rows G p i j := G.weight_pos (p i)
    simp [hz] at hp
  refine ⟨fun i => by rw [hb];exact rowSum_le_two_pow_explicitSize G (p i),live,box,?_⟩
  intro i
  have he : matrixDiscounted (rows G p) y δ i = y i := hf i
  rw [matrixRowIdentity _ _ _ _ h.pos.ne' (live i),he]
  simp

theorem family_windows :
    let S := fineSolution hn G
    let M := fineMatrix hn G
    ∃ u v, Window M u b δ B L t ∧ Window M v b δ B L t ∧
      (∀ i, ∀ p ∈ G.nextP (S.despotPolicy.val i), G.actionScore u δ p ≤ u i) ∧
      (∀ i, ∀ a ∈ G.nextT i, v i ≤ G.actionScore v δ (S.tribunePolicy.val a)) := by
  intro S M
  let s := S.despotPolicy
  let z := S.tribunePolicy
  let q := fun i => z.val (s.val i)
  have bound (p) : ∑ j, G.weight p j ≤ 2^b := by
    rw [hb]
    exact rowSum_le_two_pow_explicitSize G p
  obtain ⟨u,a,bu,ha⟩ := family_fixed h (upperGame G s) bound
  obtain ⟨v,c,bv,hc⟩ := family_fixed h (lowerGame G z) bound
  obtain ⟨y,g,by',hg⟩ := family_fixed h (oneRow G q) (fun i => bound (q i))
  have fy : FixedRows G q δ y := by
    intro i
    have he := hg i
    unfold GreedyPair.value at he
    rw [show g.s.val i = i from Finset.mem_singleton.mp (g.s.property i),
      show g.t.val i = i from Finset.mem_singleton.mp (g.t.property i)] at he
    exact he
  let p := fun i => a.t.val (s.val i)
  let σ : G.DespotPolicy := c.s
  let w := fun i => z.val (σ.val i)
  have fp : FixedRows G p δ u := by
    intro i
    have he := ha i
    unfold GreedyPair.value at he
    rw [show a.s.val i = s.val i from Finset.mem_singleton.mp (a.s.property i)] at he
    exact he
  have ct (j) : c.t.val j = z.val j := Finset.mem_singleton.mp (c.t.property j)
  have fw : FixedRows G w δ v := by
    intro i
    have he := hc i
    unfold GreedyPair.value at he
    rw [ct] at he
    exact he
  have hu (i) (j) (hj : j ∈ G.nextP (s.val i)) : G.actionScore u δ j ≤ u i :=
    (a.max_t (s.val i) j hj).trans_eq (fp i)
  have hv (i) (j) (hj : j ∈ G.nextT i) : v i ≤ G.actionScore v δ (z.val j) := by
    have he := (hc i).symm.trans_le (c.min_s i j hj)
    rw [ct] at he
    exact he
  have hd := h.pos
  have h₁ : δ ≤ 1 := by linarith [h.quarter]
  have hyu := row_comparison G q y u hd h₁ (fun i => by
    rw [fy]
    linarith [hu i (q i) (z.property _),sq_nonneg δ])
  have hvy := row_comparison G q v y hd h₁ (fun i => by
    rw [fy]
    change v i - y i ≤ G.actionScore v δ (z.val (s.val i)) - y i + δ^2
    linarith [hv i _ (s.property i),sq_nonneg δ])
  have e : Equilibrium M y b δ B := fixed_eq h G hb q y by' fy
  have eu := fixed_eq h G hb p u bu fp
  have ev := fixed_eq h G hb w v bv fw
  have slack := mul_le_mul_of_nonneg_left (show 1 ≤ (n:ℝ)*t by linarith [h.nt,h.small.1]) hd.le
  have ord := sandwich G hn p (fun i => a.t.property _) σ
  refine ⟨u,v,⟨e.rows,rate_one e,bu,?_,?_⟩,⟨e.rows,rate_one e,bv,?_,?_⟩,hu,hv⟩
  · intro i
    linarith [discount_lower h e i,hyu i]
  · intro i
    have o : OrderLE (rows G p) M i := (ord i).1
    linarith [order_centre h eu.rows e.rows (rate_one eu i) o,discount_upper h eu i]
  · intro i
    have o : OrderLE M (rows G w) i := (ord i).2
    linarith [order_centre h e.rows ev.rows (rate_one e i) o,discount_lower h ev i]
  · intro i
    linarith [discount_upper h e i,hvy i]

end EntropyGames.Growth
