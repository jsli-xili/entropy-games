import EntropyGames.Blind.ReadWrite
import EntropyGames.Blind.Deposit

/-! Exact correspondence on all block horizons and its effect on growth. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype A] [Fintype Q] [DecidableEq Q] (P : PFA Q A)
variable {d : ℕ} (X : Source P d) (m : Mode)

theorem block_max (n : ℕ) :
    best (binary (compiler P X) m) (gate P X P.start 0) ((d+2)*n) / 2^((d+2)*n) =
      best (resetGame P m) (some P.start) n / 2^n := by
  let B := binary (compiler P X) m
  let I := gate P X P.start 0
  let R := resetGame P m
  let J := some P.start
  have peak {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [Nonempty T]
      (G : Arena S T) (i : S) (w : List T) : total G i w ≤ best G i w.length := by
    have hu := le_H G i w
    unfold mass H at hu
    exact_mod_cast hu
  apply le_antisymm
  · obtain ⟨w,hw,he⟩ := H_word B I ((d+2)*n)
    unfold mass H at he
    have he' : total B I w = best B I ((d+2)*n) := by exact_mod_cast he
    let f := fun j => w.getD j false
    have hf : prefixWord f w.length = w := by
      have eq : (fun i : Fin w.length => f i.val) = w.get := by
        funext i
        simp [f,List.getD_eq_getElem?_getD,i.isLt]
      unfold prefixWord
      rw [eq,List.ofFn_get]
    have h := all_prefixes P X m f w.length
    rw [hf,sim_norm,norm_eq,hw,Nat.mul_div_cancel_left _ (by omega : 0 < d+2),prefix_length] at h
    have hi := peak R J (prefixWord (chunks P X f) n)
    rw [prefix_length] at hi
    rw [← he']
    exact h.trans (div_le_div_of_nonneg_right hi (by positivity))
  · obtain ⟨v,hv,he⟩ := H_word R J n
    unfold mass H at he
    have he' : total R J v = best R J n := by exact_mod_cast he
    obtain ⟨w,hw,h⟩ := write_word P X m v
    have eq : sim P X m w P.start = normCount P m v := h _
    rw [sim_norm,norm_eq,hw,hv] at eq
    have hi := peak B I w
    rw [hw,hv] at hi
    rw [← he',← eq]
    exact div_le_div_of_nonneg_right hi (by positivity)

theorem block_roots {n : ℕ} (hn : 0 < n) :
    (root (binary (compiler P X) m) (gate P X P.start 0) ((d+2)*n) / 2)^(d+2) =
      root (resetGame P m) (some P.start) n / 2 := by
  have hn' : 0 < (d+2)*n := by positivity
  have ht := block_max P X m n
  have hh : H (binary (compiler P X) m) (gate P X P.start 0) ((d+2)*n) / 2^((d+2)*n) =
      H (resetGame P m) (some P.start) n / 2^n := by
    unfold H
    exact_mod_cast ht
  have hp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a^n = b^n) : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exact (ne_of_lt (pow_lt_pow_left₀ h ha.le hn.ne') he).elim
    · exact h
    exact (ne_of_lt (pow_lt_pow_left₀ h hb.le hn.ne') he.symm).elim
  apply hp (pow_pos (div_pos (root_pos _ _ _) (by norm_num)) _)
    (div_pos (root_pos _ _ _) (by norm_num))
  rw [← pow_mul,div_pow,div_pow,root_pow _ _ hn',root_pow _ _ hn]
  exact hh

theorem block_rate :
    (rate (binary (compiler P X) m) (gate P X P.start 0) / 2)^(d+2) =
      rate (resetGame P m) (some P.start) / 2 := by
  have h : Tendsto (fun k : ℕ => (d+2)*k) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    nlinarith
  have hl := (((rate_limit (binary (compiler P X) m) (gate P X P.start 0)).comp h).div_const 2).pow (d+2)
  have hr := (rate_limit (resetGame P m) (some P.start)).div_const 2
  exact tendsto_nhds_unique (hl.congr' ((eventually_gt_atTop 0).mono
    (fun k hk => block_roots P X m hk))) hr

theorem binary_strict : Strict (binary (compiler P X) .amplify) (gate P X P.start 0) ↔
    ∃ w, 4/5 < accept P w := by
  rw [← strict_reduction]
  unfold Strict
  have hp := rate_pos (binary (compiler P X) .amplify) (gate P X P.start 0)
  have he := block_rate P X .amplify
  constructor
  · intro h
    have hh := one_lt_pow₀ ((one_lt_div (by norm_num : (0:ℝ) < 2)).mpr h)
      (show d+2 ≠ 0 by omega)
    linarith
  · intro h
    by_contra! hh
    have hu := pow_le_one₀ (n := d+2) (div_pos hp (show (0:ℝ) < 2 by norm_num)).le
      ((div_le_one (by norm_num : (0:ℝ) < 2)).mpr hh)
    linarith

end EntropyGames.Blind
