import Products.Family
import Products.Phases

/-! The output pair is exactly the two adjacency matrices divided by
    two. Numbering the vertices preserves each normalized row sum. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

variable {S Q A : Type} [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q]

def half (G : Arena Q A) (a : A) : Mat Q := (1/2:ℚ) • G.mat a

omit [Fintype Q] [DecidableEq Q] in
theorem half_nn (G : Arena Q A) : Nonneg (half G) :=
  fun a i j => mul_nonneg (by norm_num : (0:ℚ) ≤ 1/2) (G.nonneg _ _ _)

theorem half_word (G : Arena Q A) (w : List A) :
    word (half G) w = (1/2:ℚ)^w.length • product G w := by
  induction w with
  | nil => simp [word,product]
  | cons a w ih =>
    change half G a * word (half G) w = _ • (G.mat a * product G w)
    rw [ih,half,Matrix.smul_mul,Matrix.mul_smul,smul_smul,List.length_cons,pow_succ']

theorem half_row (G : Arena Q A) (w : List A) (i : Q) :
    rowSum (word (half G) w) i = mass G i w / 2^w.length := by
  rw [half_word]
  simp only [rowSum,mass,total,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rw [one_div,inv_pow,mul_comm,div_eq_mul_inv]

variable (W : Wiring S) (e : Q ≃ S) (f : A ≃ Bool)

theorem row_play (w : List A) (j : Q) :
    rowSum (word (half (renamed (wireGame W) e f)) w) j =
      (play W (w.map f) (e j) : ℝ) := by
  rw [half_row,mass,total_renamed,play_total,List.length_map]
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  field_simp

theorem all_iff :
    Uniform (half (renamed (wireGame W) e f)) ↔ AllRows (wireGame W) := by
  rw [uniform_iff _ (half_nn _)]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨C,fun j w => ?_⟩
    have hh := hC (w.map f.symm) (e.symm j)
    rw [half_row,mass,total_renamed,List.length_map,Equiv.apply_symm_apply] at hh
    simp only [List.map_map,Equiv.self_comp_symm,List.map_id_fun] at hh
    exact (div_le_iff₀ (by positivity)).mp hh
  · rintro ⟨C,hC⟩
    refine ⟨C,fun w j => ?_⟩
    rw [half_row,mass,total_renamed,div_le_iff₀ (by positivity)]
    simpa only [List.length_map,mass] using hC (e j) (w.map f)

theorem cyclic {A : Type} (M : A → Mat Q) (u : List A) (hu : 0 < u.length) (n : ℕ) :
    word M (prefixWord (cycle u hu) (u.length*n)) = word M u ^ n := by
  induction n with
  | zero => simp [prefixWord,word]
  | succ n ih =>
    rw [Nat.mul_succ,add_comm,cycle_prefix,pow_succ',← ih]
    simp [word]

theorem cycle_map (u : List A) (hu : 0 < u.length) (hv : 0 < (u.map f).length) (n : ℕ) :
    (prefixWord (cycle u hu) n).map f = prefixWord (cycle (u.map f) hv) n := by
  simp only [prefixWord,List.map_ofFn]
  congr 1
  funext j
  simp [cycle]

theorem promise (i : S) (hs : Sparse W i) (hp : PeriodicBound (wireGame W) i) :
    Restricted (half (renamed (wireGame W) e f)) := by
  constructor
  · intro a j k
    change (1/2:ℚ) * (wireGame W).mat (f a) (e j) (e k) = 0 ∨
      (1/2:ℚ) * (wireGame W).mat (f a) (e j) (e k) = 1/2
    rcases hs.2.1 (f a) (e j) (e k) with h|h <;> simp [h]
  intro u hu
  have hv : 0 < (u.map f).length := by simpa using hu
  obtain ⟨D,hD,hb⟩ := cycle_bound W i _ hv hs hp
  refine radius_one _ (e.symm i) ?_ hD ?_
  · intro n j k
    rw [← cyclic _ u hu]
    exact word_nn _ (half_nn _) _ j k
  · intro n j
    rw [← cyclic _ u hu,row_play,cycle_map f u hu hv]
    exact ⟨by exact_mod_cast play_ge W _ _,hb _ _⟩

end Products
