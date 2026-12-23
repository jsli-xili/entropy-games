import Products.Family
import Clocked.Results

/-! Dense rational families. A positive common denominator 2d keeps
    the encoding of normalized games unchanged. There are no liveness
    or row-sum conditions. The fourth header field is ignored. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

abbrev Entries (n m : ℕ) := Fin m → Fin n → Fin n → ℕ
variable {n m : ℕ} (M : Fin m → Mat (Fin n))

def pack (d s : ℕ) (N : Entries n m) : Code :=
  (n,m,d,s,List.ofFn (fun a => List.ofFn fun i => List.ofFn (N a i)))

def Represents (d : ℕ) (N : Entries n m) :=
  0 < d ∧ ∀ a i j, (N a i j : ℚ) = (2*d:ℚ) * M a i j

def Stores (y : ℕ) :=
  ∃ (d s : ℕ) (N : Entries n m), readTable y = pack d s N ∧ Represents M d N

theorem nonneg_of_stores {y : ℕ} (h : Stores M y) : Nonneg M := by
  obtain ⟨d,_,N,_,hd,hN⟩ := h
  intro a i j
  apply nonneg_of_mul_nonneg_right _ (show (0:ℚ) < 2*d by positivity)
  rw [← hN]
  exact Nat.cast_nonneg _

theorem encodable (h : Nonneg M) : ∃ y, Stores M y := by
  let d := ∏ a, ∏ i, ∏ j, (M a i j).den
  let N : Entries n m := fun a i j => 2*((M a i j).num.toNat * (d / (M a i j).den))
  have hd : 0 < d :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨Encodable.encode (pack d 0 N),d,0,N,?_,hd,?_⟩
  · rw [readTable,Encodable.encodek];rfl
  intro a i j
  have hv : (M a i j).den ∣ d := by
    refine dvd_trans (Finset.dvd_prod_of_mem (fun k => (M a i k).den) (Finset.mem_univ j)) ?_
    refine dvd_trans (Finset.dvd_prod_of_mem (fun k => ∏ z, (M a k z).den)
      (Finset.mem_univ i)) ?_
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have hp : (0:ℚ) < (M a i j).den := Nat.cast_pos.mpr (M a i j).pos
  have hc : ((M a i j).num.toNat:ℚ) = ((M a i j).num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h a i j))
  dsimp only [N]
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_div hv hp.ne',hc]
  conv_rhs => rhs; rw [← Rat.num_div_den (M a i j)]
  ring

variable (d s : ℕ) (N : Entries n m) (hm : 0 < m)

theorem update_at (a : ℕ) (v : List ℕ) (i : Fin n) :
    (update (pack d s N) a v).getD i.val 0 =
      ∑ j : Fin n, N (index hm a) i j * v.getD j.val 0 := by
  unfold update
  dsimp only [pack]
  rw [range_get]
  change dot n (((List.ofFn _).getD (index hm a).val []).getD i.val []) v = _
  rw [tab_get,tab_get,dot_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [tab_get]

theorem count_rows (hr : Represents M d N) (w : List ℕ) (i : Fin n) :
    (countAt (pack d s N) w i.val n : ℚ) =
      (2*d:ℚ)^w.length * (∑ j, word M (w.map (index hm)) i j) := by
  induction w generalizing i with
  | nil =>
    simp [countAt,columnAt,basis,pack,word,Matrix.one_apply]
  | cons a w ih =>
    change ((update (pack d s N) a (columnAt (pack d s N) w n)).getD i.val 0 : ℚ) = _
    rw [update_at d s N hm,Nat.cast_sum]
    have he (l : Fin n) : word M ((a::w).map (index hm)) i l =
        ∑ z, M (index hm a) i z * word M (w.map (index hm)) z l := by
      simp [word,Matrix.mul_apply]
    simp only [he,List.length_cons,pow_succ]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul,hr.2]
    unfold countAt at ih
    rw [ih k,← Finset.mul_sum]
    ring

end Products
