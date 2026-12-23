import EntropyGames.Growth.AllStates
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Requesting finer precision without changing legal plays

The rate solver chooses its mesh from the encoded input size. Adding isolated
People vertices increases this size without changing any menu or any legal
transition. This permits reuse of the verified compiler and all its internal
resource bounds at the finer discount required for degree separation.
-/
namespace EntropyGames.Growth
open TM2.BitPolyDyadic Fearnley
set_option autoImplicit false
variable {n m r : ℕ}
variable (hn : 0 < n) (G : Game (Fin n) (Fin m) (Fin r))

def oldIndex (r k : ℕ) : Fin r ↪ Fin (r+k) :=
  Fin.castAddEmb k

def extra (G : Game (Fin n) (Fin m) (Fin r)) := 150 * n * (canonicalBitWidth G + 1)

def padGame (hn : 0 < n) (G : Game (Fin n) (Fin m) (Fin r)) (k : ℕ) :
    Game (Fin n) (Fin m) (Fin (r+k)) where
  nextT := G.nextT
  nextP a := (G.nextP a).map (oldIndex r k)
  weight p j := if hp : p.val < r then G.weight ⟨p.val,hp⟩ j else 1
  nextT_nonempty := G.nextT_nonempty
  nextP_nonempty a := Finset.Nonempty.map (f := oldIndex r k) (G.nextP_nonempty a)
  weight_pos p := by
    by_cases hp : p.val < r
    · simpa [hp] using G.weight_pos ⟨p.val,hp⟩
    · simp [hp,hn]

theorem legal_row (k : ℕ) (a : Fin m) (p : Fin (r+k)) (hp : p ∈ (padGame hn G k).nextP a) :
    p.val < r := by
  obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hp
  exact q.isLt

def originalPolicy (k : ℕ) (t : (padGame hn G k).TribunePolicy) : G.TribunePolicy :=
  ⟨fun a => ⟨(t.val a).val,legal_row hn G k a _ (t.property a)⟩,by
    intro a
    obtain ⟨q,hq,e⟩ := Finset.mem_map.mp (t.property a)
    have ee : q = ⟨(t.val a).val,legal_row hn G k a _ (t.property a)⟩ :=
      Fin.ext (congrArg (fun u : Fin (r+k) => u.val) e)
    exact (congrArg (fun p => p ∈ G.nextP a) ee).mp hq⟩

def projectSolution (k : ℕ) (s : ExactGameSolution (padGame hn G k)) : ExactGameSolution G :=
  ⟨s.despotPolicy,originalPolicy hn G k s.tribunePolicy,s.valuePolyCoeffs⟩

theorem matrix_projection (k : ℕ) (s : ExactGameSolution (padGame hn G k)) :
    let y := projectSolution hn G k s
    G.roundMatrix y.despotPolicy y.tribunePolicy =
      (padGame hn G k).roundMatrix s.despotPolicy s.tribunePolicy := by
  intro y
  funext i j
  let a := s.despotPolicy.val i
  have h := legal_row hn G k a _ (s.tribunePolicy.property a)
  change G.weight ⟨_,h⟩ j =
    (if hh : (s.tribunePolicy.val a).val < r then G.weight ⟨_,hh⟩ j else 1)
  simp only [h,↓reduceDIte]

theorem solution_projection (k : ℕ) (s : ExactGameSolution (padGame hn G k)) :
    encodeExactSolution (projectSolution hn G k s) = encodeExactSolution s := rfl

theorem fine_exponent :
    1200 * n ^ 3 * (canonicalBitWidth G + 1) ≤
      canonicalDyadicK (padGame hn G (extra G)) := by
  have h := (explicitIntGameSize_dominates (padGame hn G (extra G))).2.2.1
  have h' : extra G ≤ explicitIntGameSize (padGame hn G (extra G)) := by omega
  calc
    _ = 4 * n^2 * (2 * extra G) := by unfold extra; ring
    _ ≤ 4 * n^2 * (canonicalBitWidth (padGame hn G (extra G)) + 1) :=
      Nat.mul_le_mul_left _ (by unfold canonicalBitWidth; omega)
    _ ≤ _ := by unfold canonicalDyadicK polyDyadicK; omega

theorem fine_log_discount {W : ℝ} (hw : 1 ≤ W)
    (hu : W ≤ (2:ℝ) ^ canonicalBitWidth G) :
    100 * Real.log ((2*W) ^ (12*n^3)) ≤
      Real.log (1 / ((2:ℝ)⁻¹ ^ canonicalDyadicK (padGame hn G (extra G)))) := by
  have hL : Real.log (2*W) ≤ ((canonicalBitWidth G : ℝ)+1)*Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2 * W)
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
    rw [← pow_succ',Real.log_pow] at h
    push_cast at h
    linarith
  have he : (1200:ℝ) * n^3 * (canonicalBitWidth G + 1 : ℝ) ≤
      (canonicalDyadicK (padGame hn G (extra G)) : ℝ) := by exact_mod_cast fine_exponent hn G
  rw [one_div,← inv_pow,inv_inv,Real.log_pow,Real.log_pow]
  push_cast
  have hpos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  nlinarith only [mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ 1200 * n^3),
    mul_le_mul_of_nonneg_right he hpos]

theorem sorted_padding (k : ℕ) (a : Fin m) :
    (((padGame hn G k).nextP a).sort (· ≤ ·)).map Fin.val =
      ((G.nextP a).sort (· ≤ ·)).map Fin.val := by
  have e : ((G.nextP a).sort (· ≤ ·)).map (oldIndex r k) =
      ((G.nextP a).map (oldIndex r k)).sort (· ≤ ·) :=
    Finset.map_sort (s := G.nextP a) (f := oldIndex r k) (r := (· ≤ ·)) (r' := (· ≤ ·))
      (fun _ _ _ _ => Iff.rfl)
  change (((G.nextP a).map (oldIndex r k)).sort (· ≤ ·)).map _ = _
  rw [← e,List.map_map]; rfl

def weights (G : Game (Fin n) (Fin m) (Fin r)) :=
  (List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j

theorem weights_pad (k : ℕ) :
    weights (padGame hn G k) = weights G ++ List.replicate k (List.replicate n 1) := by
  unfold weights
  rw [← List.ofFn_eq_map,List.ofFn_add]
  congr 1
  · rw [List.ofFn_eq_map]
    apply List.map_congr_left
    intro p _
    simp [padGame,p.isLt]
  · rw [← List.ofFn_const]
    congr 1
    funext p
    simp [padGame]

end EntropyGames.Growth
