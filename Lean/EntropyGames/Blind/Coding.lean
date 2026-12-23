import EntropyGames.Blind.Primitive
import EntropyGames.Blind.Decision

/-! Scalar weights are stored as natural numerators and one positive
    denominator. The column labelled n is the all-ones terminal vector. -/
namespace EntropyGames.Blind
set_option autoImplicit false

variable {n m : ℕ} (G : Arena (Fin n) (Fin m))

def denominator := ∏ a, ∏ i, ∏ j, (G.mat a i j).den

def numerator (a : Fin m) (i j : Fin n) :=
  (G.mat a i j).num.toNat * (denominator G / (G.mat a i j).den)

theorem den_pos : 0 < denominator G :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem numerator_eq (a : Fin m) (i j : Fin n) :
    (numerator G a i j : ℚ) = (denominator G:ℚ) * G.mat a i j := by
  have h : (G.mat a i j).den ∣ denominator G := by
    refine dvd_trans (Finset.dvd_prod_of_mem (fun k => (G.mat a i k).den) (Finset.mem_univ j)) ?_
    refine dvd_trans (Finset.dvd_prod_of_mem (fun k => ∏ z, (G.mat a k z).den)
      (Finset.mem_univ i)) ?_
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  have hd : (0:ℚ) < (G.mat a i j).den := Nat.cast_pos.mpr (G.mat a i j).pos
  have hp : ((G.mat a i j).num.toNat:ℚ) = ((G.mat a i j).num:ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (G.nonneg a i j))
  rw [numerator,Nat.cast_mul,Nat.cast_div h hd.ne',hp]
  conv_rhs => rhs; rw [← Rat.num_div_den (G.mat a i j)]
  ring

def data (s : Fin n) : Code :=
  (n,m,denominator G,s.val,List.ofFn (fun a => List.ofFn fun i => List.ofFn (numerator G a i)))

def index (h : 0 < n) (k : ℕ) : Fin n := ⟨k % n,Nat.mod_lt _ h⟩

@[simp] theorem index_val (h : 0 < n) (i : Fin n) : index h i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem tab_get {V : Type} (f : Fin n → V) (i : Fin n) (z : V) :
    (List.ofFn f).getD i.val z = f i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem range_get {V : Type} (f : ℕ → V) (i : Fin n) (z : V) :
    ((List.range n).map f).getD i.val z = f i.val := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem dot_sum (r v : List ℕ) : dot n r v =
    ∑ i : Fin n, r.getD i.val 0 * v.getD i.val 0 := by
  unfold dot
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

theorem update_get (s : Fin n) (hm : 0 < m) (a : ℕ) (v : List ℕ) (i : Fin n) :
    (update (data G s) a v).getD i.val 0 =
      ∑ j : Fin n, numerator G (index hm a) i j * v.getD j.val 0 := by
  unfold update
  dsimp only [data]
  rw [range_get]
  change dot n (((List.ofFn _).getD (index hm a).val []).getD i.val []) v = _
  rw [tab_get,tab_get,dot_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [tab_get]

def terminal (j : ℕ) (i : Fin n) : ℚ := if j = n ∨ i.val = j then 1 else 0

theorem count_formula (s : Fin n) (hm : 0 < m) (w : List ℕ) (i : Fin n) (j : ℕ) :
    (countAt (data G s) w i.val j : ℚ) =
    (denominator G:ℚ)^w.length *
      (∑ l, product G (w.map (index hm)) i l * terminal j l) := by
  induction w generalizing i with
  | nil =>
    simp only [countAt,columnAt,List.foldr_nil,basis,data,range_get]
    simp only [product,List.map_nil,List.prod_nil,List.length_nil,pow_zero,
      Matrix.one_apply,ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    unfold terminal
    by_cases he : j = n ∨ i.val = j <;> simp [he]
  | cons a w ih =>
    change ((update (data G s) a (columnAt (data G s) w j)).getD i.val 0 : ℚ) = _
    rw [update_get G s hm,Nat.cast_sum]
    have hprod (l : Fin n) : product G ((a::w).map (index hm)) i l =
        ∑ z, G.mat (index hm a) i z * product G (w.map (index hm)) z l := by
      simp [product,Matrix.mul_apply]
    simp only [hprod,Finset.sum_mul,List.length_cons,pow_succ]
    conv_rhs => rhs; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.cast_mul,numerator_eq]
    unfold countAt at ih
    rw [ih k]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem column_eq (s : Fin n) (hm : 0 < m) (w : List ℕ) (i j : Fin n) :
    (countAt (data G s) w i.val j.val : ℚ) =
      (denominator G:ℚ)^w.length * product G (w.map (index hm)) i j := by
  rw [count_formula G s hm]
  have hj : j.val ≠ n := ne_of_lt j.isLt
  simp [terminal,hj,Fin.val_inj]

theorem row_eq (s : Fin n) (hm : 0 < m) (w : List ℕ) (i : Fin n) :
    (countAt (data G s) w i.val n : ℚ) =
      (denominator G:ℚ)^w.length * total G i (w.map (index hm)) := by
  rw [count_formula G s hm]
  simp [terminal,total]

end EntropyGames.Blind
