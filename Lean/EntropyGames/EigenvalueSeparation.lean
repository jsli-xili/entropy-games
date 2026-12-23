import EntropyGames.PerronRoot
import EntropyGames.MainTheorems
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators Matrix.Norms.Operator
open Polynomial

/-- Elementary logarithmic separation on `[1, W]`: for `1 ≤ a, b ≤ W`,
`|a - b| / W ≤ |Real.log a - Real.log b|`. -/
theorem abs_sub_div_le_abs_log_sub {a b W : ℝ}
    (ha1 : 1 ≤ a) (haW : a ≤ W) (hb1 : 1 ≤ b) (hbW : b ≤ W) :
    |a - b| / W ≤ |Real.log a - Real.log b| := by
  have hW : 0 < W := lt_of_lt_of_le zero_lt_one (ha1.trans haW)
  have hle : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ W → (y - x) / W ≤ Real.log y - Real.log x := by
    intro x y hx1 hxy hyW
    have hx : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hy : 0 < y := lt_of_lt_of_le zero_lt_one (hx1.trans hxy)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)] at hlog
    have h1 : (y - x) / y ≤ Real.log y - Real.log x := by
      have heq : 1 - x / y = (y - x) / y := by field_simp [ne_of_gt hy]
      linarith
    have h2 : (y - x) / W ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyW
    exact h2.trans h1
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one ha1) hab)),
      neg_sub]
    exact hle a b ha1 hab hbW
  · rw [abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (lt_of_lt_of_le zero_lt_one hb1) hba))]
    exact hle b a hb1 hba haW

/-- Product of norms of a multiset of complex numbers bounded by `C` is at most `C ^ card`. -/
theorem norm_multiset_prod_le_pow {s : Multiset ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ z ∈ s, ‖z‖ ≤ C) :
    ‖s.prod‖ ≤ C ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    refine mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      (norm_nonneg _) hC

/-- If `a ∈ s` and every element of `s` has norm at most `C`, then
`‖s.prod‖ ≤ ‖a‖ * C ^ (s.card - 1)`. -/
theorem norm_multiset_prod_le_mul_pow {s : Multiset ℂ} {a : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : a ∈ s) (hs : ∀ z ∈ s, ‖z‖ ≤ C) :
    ‖s.prod‖ ≤ ‖a‖ * C ^ (s.card - 1) := by
  have hcons : a ::ₘ s.erase a = s := Multiset.cons_erase ha
  rw [← hcons, Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left
    (norm_multiset_prod_le_pow hC fun z hz => hs z (Multiset.mem_of_mem_erase hz))
    (norm_nonneg a)

/-- Evaluation of the derivative of a split monic complex polynomial at a root `α` equals the
product of `α - r` over the remaining roots. -/
theorem eval_derivative_eq_prod_erase {f : ℂ[X]} (hf : f.Monic) (α : ℂ) (hα : α ∈ f.roots) :
    (derivative f).eval α = ((f.roots.erase α).map fun r => α - r).prod := by
  have hsplit : f.Splits := IsAlgClosed.splits f
  have hcard : f.roots.card = f.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hprod : (f.roots.map fun r => X - C r).prod = f :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf hcard
  let q : ℂ[X] := ((f.roots.erase α).map fun r => X - C r).prod
  have hfac : f = (X - C α) * q := by
    rw [← hprod, ← Multiset.cons_erase hα, Multiset.map_cons, Multiset.prod_cons]
  have hderiv : derivative f = q + (X - C α) * derivative q := by
    rw [hfac, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [hderiv, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  simp only [q, eval_multiset_prod, Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]

/-- For a monic polynomial `p` of positive degree over a characteristic-zero ring,
`(derivative p).natDegree = p.natDegree - 1`. -/
theorem natDegree_derivative_of_monic_pos {R : Type*} [CommRing R] [CharZero R] [Nontrivial R]
    {p : R[X]} (hp : p.Monic) (hd : 1 ≤ p.natDegree) :
    (derivative p).natDegree = p.natDegree - 1 := by
  apply le_antisymm (natDegree_derivative_le p)
  apply le_natDegree_of_ne_zero
  rw [coeff_derivative, Nat.sub_add_cancel hd, coeff_natDegree, hp.leadingCoeff, one_mul]
  exact_mod_cast (show p.natDegree - 1 + 1 ≠ 0 by omega)

/-- Separation of two distinct complex roots `a, b` of monic integer polynomials `f₁, f₂ ∈ ℤ[X]`
of degrees at most `n` whose complex roots all lie in the closed disk of radius `W ≥ 1`. -/
theorem int_poly_root_separation {f₁ f₂ : ℤ[X]} {n : ℕ} {W : ℝ} {a b : ℂ}
    (hf₁ : f₁.Monic) (hf₂ : f₂.Monic)
    (hd₁ : f₁.natDegree ≤ n) (hd₂ : f₂.natDegree ≤ n)
    (hW : 1 ≤ W)
    (ha : (f₁.map (Int.castRingHom ℂ)).IsRoot a)
    (hb : (f₂.map (Int.castRingHom ℂ)).IsRoot b)
    (hr₁ : ∀ z : ℂ, (f₁.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ W)
    (hr₂ : ∀ z : ℂ, (f₂.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ W)
    (hab : a ≠ b) :
    1 / (2 * W) ^ (2 * n ^ 2) ≤ ‖a - b‖ := by
  have h2W : 1 ≤ 2 * W := by linarith
  have h2W_pos : 0 < 2 * W := by linarith
  have hpow_pos : 0 < (2 * W) ^ (2 * n ^ 2) := by positivity
  have hIntA : IsIntegral ℤ a := ⟨f₁, hf₁, by
    simpa [aeval_def, eval₂_eq_eval_map] using ha⟩
  have hIntB : IsIntegral ℤ b := ⟨f₂, hf₂, by
    simpa [aeval_def, eval₂_eq_eval_map] using hb⟩
  let pa : ℤ[X] := minpoly ℤ a
  let pb : ℤ[X] := minpoly ℤ b
  have hpa_monic : pa.Monic := minpoly.monic hIntA
  have hpb_monic : pb.Monic := minpoly.monic hIntB
  have hpa_dvd : pa ∣ f₁ := minpoly.isIntegrallyClosed_dvd hIntA (by
    simpa [aeval_def, eval₂_eq_eval_map] using ha)
  have hpb_dvd : pb ∣ f₂ := minpoly.isIntegrallyClosed_dvd hIntB (by
    simpa [aeval_def, eval₂_eq_eval_map] using hb)
  have hpa_deg : pa.natDegree ≤ n :=
    (natDegree_le_of_dvd hpa_dvd hf₁.ne_zero).trans hd₁
  have hpb_deg : pb.natDegree ≤ n :=
    (natDegree_le_of_dvd hpb_dvd hf₂.ne_zero).trans hd₂
  let paC : ℂ[X] := pa.map (Int.castRingHom ℂ)
  let pbC : ℂ[X] := pb.map (Int.castRingHom ℂ)
  have hpaC_monic : paC.Monic := hpa_monic.map _
  have hpbC_monic : pbC.Monic := hpb_monic.map _
  have hpaC_root_a : paC.IsRoot a := by
    have := minpoly.aeval ℤ a
    simpa [paC, pa, aeval_def, eval₂_eq_eval_map] using this
  have hpbC_root_b : pbC.IsRoot b := by
    have := minpoly.aeval ℤ b
    simpa [pbC, pb, aeval_def, eval₂_eq_eval_map] using this
  have hpaC_roots_bound : ∀ z ∈ paC.roots, ‖z‖ ≤ W := by
    intro z hz
    have hrz : paC.IsRoot z := (mem_roots hpaC_monic.ne_zero).mp hz
    have hdvdC : paC ∣ f₁.map (Int.castRingHom ℂ) := by
      obtain ⟨q, hq⟩ := hpa_dvd
      exact ⟨q.map (Int.castRingHom ℂ), by rw [hq, Polynomial.map_mul]⟩
    obtain ⟨q, hq⟩ := hdvdC
    apply hr₁ z
    rw [IsRoot, hq, eval_mul, hrz.eq_zero, zero_mul]
  have hpbC_roots_bound : ∀ z ∈ pbC.roots, ‖z‖ ≤ W := by
    intro z hz
    have hrz : pbC.IsRoot z := (mem_roots hpbC_monic.ne_zero).mp hz
    have hdvdC : pbC ∣ f₂.map (Int.castRingHom ℂ) := by
      obtain ⟨q, hq⟩ := hpb_dvd
      exact ⟨q.map (Int.castRingHom ℂ), by rw [hq, Polynomial.map_mul]⟩
    obtain ⟨q, hq⟩ := hdvdC
    apply hr₂ z
    rw [IsRoot, hq, eval_mul, hrz.eq_zero, zero_mul]
  let paQ : ℚ[X] := pa.map (Int.castRingHom ℚ)
  let pbQ : ℚ[X] := pb.map (Int.castRingHom ℚ)
  have hpaQ_eq : paQ = minpoly ℚ a := by
    simpa [paQ, pa] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIntA).symm
  have hpbQ_eq : pbQ = minpoly ℚ b := by
    simpa [pbQ, pb] using (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hIntB).symm
  have hpaQ_irred : Irreducible paQ := by
    rw [hpaQ_eq]; exact minpoly.irreducible (hIntA.tower_top)
  have hpbQ_irred : Irreducible pbQ := by
    rw [hpbQ_eq]; exact minpoly.irreducible (hIntB.tower_top)
  have hpaQ_monic : paQ.Monic := hpa_monic.map _
  have hpbQ_monic : pbQ.Monic := hpb_monic.map _
  -- Suffices to show `1 ≤ ‖a - b‖ * (2 * W) ^ (2 * n ^ 2)`
  suffices hmain : 1 ≤ ‖a - b‖ * (2 * W) ^ (2 * n ^ 2) by
    exact (div_le_iff₀ hpow_pos).mpr hmain
  by_cases hpeq : pa = pb
  · -- Case 2: same minimal polynomial `pa = pb`, use `resultant pa (derivative pa)`
    have hpaC_root_b : paC.IsRoot b := by
      simpa [paC, hpeq] using hpbC_root_b
    have ha_mem : a ∈ paC.roots := (mem_roots hpaC_monic.ne_zero).mpr hpaC_root_a
    have hb_mem : b ∈ paC.roots := (mem_roots hpaC_monic.ne_zero).mpr hpaC_root_b
    have hb_erase : b ∈ paC.roots.erase a := (Multiset.mem_erase_of_ne hab.symm).mpr hb_mem
    have hsplit : paC.Splits := IsAlgClosed.splits paC
    have hcard : paC.roots.card = pa.natDegree := by
      rw [← hsplit.natDegree_eq_card_roots, hpa_monic.natDegree_map]
    have hd_ge2 : 2 ≤ pa.natDegree := by
      have h1 : 1 ≤ (paC.roots.erase a).card := Multiset.card_pos.mpr (fun h => by simp [h] at hb_erase)
      have h2 : (paC.roots.erase a).card + 1 = paC.roots.card := by
        have hpos : 1 ≤ paC.roots.card :=
          Multiset.card_pos.mpr (fun h => by simp [h] at ha_mem)
        rw [Multiset.card_erase_of_mem ha_mem, Nat.pred_eq_sub_one, Nat.sub_add_cancel hpos]
      omega
    have hderiv_deg : (derivative pa).natDegree = pa.natDegree - 1 :=
      natDegree_derivative_of_monic_pos hpa_monic (by omega)
    have hderivQ_deg : (derivative paQ).natDegree = pa.natDegree - 1 := by
      rw [natDegree_derivative_of_monic_pos hpaQ_monic (by rw [hpa_monic.natDegree_map]; omega),
        hpa_monic.natDegree_map]
    have hderivC_deg : (derivative paC).natDegree = pa.natDegree - 1 := by
      rw [natDegree_derivative_of_monic_pos hpaC_monic (by rw [hpa_monic.natDegree_map]; omega),
        hpa_monic.natDegree_map]
    have hres_ne : resultant pa (derivative pa) ≠ 0 := by
      intro hzero
      have hQ : resultant paQ (derivative paQ) = 0 := by
        have hmap := resultant_map_map (Int.castRingHom ℚ) (f := pa) (g := derivative pa)
          (m := pa.natDegree) (n := (derivative pa).natDegree)
        rw [hzero, map_zero] at hmap
        have hm : paQ.natDegree = pa.natDegree := hpa_monic.natDegree_map _
        have hn : (derivative paQ).natDegree = (derivative pa).natDegree := by
          rw [hderivQ_deg, hderiv_deg]
        rw [← derivative_map] at hmap
        change paQ.resultant (derivative paQ) pa.natDegree (derivative pa).natDegree = 0 at hmap
        rw [← hm, ← hn] at hmap
        exact hmap
      have hcop : IsCoprime paQ (derivative paQ) := hpaQ_irred.separable
      exact ((resultant_eq_zero_iff.mp hQ).2) hcop
    have hres_ge1 : (1 : ℝ) ≤ ‖((resultant pa (derivative pa) : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have h1 : (1 : ℤ) ≤ |resultant pa (derivative pa)| := Int.one_le_abs hres_ne
      exact_mod_cast h1
    have hres_C : ((resultant pa (derivative pa) : ℤ) : ℂ) =
        resultant paC (derivative paC) paC.natDegree (derivative paC).natDegree := by
      have hmap := resultant_map_map (Int.castRingHom ℂ) (f := pa) (g := derivative pa)
        (m := pa.natDegree) (n := (derivative pa).natDegree)
      have hm : paC.natDegree = pa.natDegree := hpa_monic.natDegree_map _
      have hn : (derivative paC).natDegree = (derivative pa).natDegree := by
        rw [hderivC_deg, hderiv_deg]
      rw [← derivative_map] at hmap
      change paC.resultant (derivative paC) pa.natDegree (derivative pa).natDegree =
        ((resultant pa (derivative pa) : ℤ) : ℂ) at hmap
      rw [hm, hn]
      exact hmap.symm
    have hprod_eval : resultant paC (derivative paC) paC.natDegree (derivative paC).natDegree =
        (paC.roots.map (derivative paC).eval).prod := by
      rw [resultant_eq_prod_eval paC (derivative paC) (derivative paC).natDegree le_rfl hsplit,
        hpaC_monic.leadingCoeff, one_pow, one_mul]
    have hdiff_le : ∀ x ∈ paC.roots, ∀ y ∈ paC.roots, ‖x - y‖ ≤ 2 * W := by
      intro x hx y hy
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ W + W := add_le_add (hpaC_roots_bound x hx) (hpaC_roots_bound y hy)
        _ = 2 * W := by ring
    have heval_le : ∀ α ∈ paC.roots,
        ‖(derivative paC).eval α‖ ≤ (2 * W) ^ (pa.natDegree - 1) := by
      intro α hα
      rw [eval_derivative_eq_prod_erase hpaC_monic α hα]
      have h1 := norm_multiset_prod_le_pow (le_of_lt h2W_pos)
        (s := (paC.roots.erase α).map fun r => α - r) fun z hz => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
          exact hdiff_le α hα r (Multiset.mem_of_mem_erase hr)
      rw [Multiset.card_map, Multiset.card_erase_of_mem hα, hcard] at h1
      exact h1
    have heval_a : ‖(derivative paC).eval a‖ ≤ ‖a - b‖ * (2 * W) ^ (pa.natDegree - 2) := by
      rw [eval_derivative_eq_prod_erase hpaC_monic a ha_mem]
      have h1 := norm_multiset_prod_le_mul_pow (le_of_lt h2W_pos)
        (s := (paC.roots.erase a).map fun r => a - r) (a := a - b)
        (Multiset.mem_map.mpr ⟨b, hb_erase, rfl⟩) fun z hz => by
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hz
          exact hdiff_le a ha_mem r (Multiset.mem_of_mem_erase hr)
      rw [Multiset.card_map, Multiset.card_erase_of_mem ha_mem, hcard] at h1
      have hsub : pa.natDegree.pred - 1 = pa.natDegree - 2 := by rw [Nat.pred_eq_sub_one]; omega
      rwa [hsub] at h1
    have hres_le : ‖(paC.roots.map (derivative paC).eval).prod‖ ≤
        ‖a - b‖ * (2 * W) ^ (pa.natDegree * (pa.natDegree - 1) - 1) := by
      have hcons : a ::ₘ paC.roots.erase a = paC.roots := Multiset.cons_erase ha_mem
      rw [← hcons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      have hrest := norm_multiset_prod_le_pow (pow_nonneg (le_of_lt h2W_pos) (pa.natDegree - 1))
        (s := (paC.roots.erase a).map (derivative paC).eval) fun z hz => by
          obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hz
          exact heval_le α (Multiset.mem_of_mem_erase hα)
      rw [Multiset.card_map, Multiset.card_erase_of_mem ha_mem, hcard, ← pow_mul] at hrest
      have hpred : pa.natDegree.pred = pa.natDegree - 1 := rfl
      rw [hpred] at hrest
      calc
        ‖(derivative paC).eval a‖ * ‖((paC.roots.erase a).map (derivative paC).eval).prod‖
            ≤ (‖a - b‖ * (2 * W) ^ (pa.natDegree - 2)) *
                (2 * W) ^ ((pa.natDegree - 1) * (pa.natDegree - 1)) :=
          mul_le_mul heval_a hrest (norm_nonneg _) (mul_nonneg (norm_nonneg _) (by positivity))
        _ = ‖a - b‖ * (2 * W) ^ (pa.natDegree - 2 + (pa.natDegree - 1) * (pa.natDegree - 1)) := by
          rw [mul_assoc, ← pow_add]
        _ = ‖a - b‖ * (2 * W) ^ (pa.natDegree * (pa.natDegree - 1) - 1) := by
          congr 2
          have hd1 : 1 ≤ pa.natDegree := by omega
          have hge1 : 1 ≤ pa.natDegree * (pa.natDegree - 1) :=
            Nat.mul_pos (by omega) (by omega)
          zify [hd_ge2, hd1, hge1]
          ring
    have hexp_le : pa.natDegree * (pa.natDegree - 1) - 1 ≤ 2 * n ^ 2 := by
      have h1 : pa.natDegree * (pa.natDegree - 1) ≤ pa.natDegree * pa.natDegree :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : pa.natDegree * pa.natDegree ≤ n * n := Nat.mul_le_mul hpa_deg hpa_deg
      have h3 : n * n = n ^ 2 := (sq n).symm
      omega
    have hpow_le : (2 * W) ^ (pa.natDegree * (pa.natDegree - 1) - 1) ≤ (2 * W) ^ (2 * n ^ 2) :=
      pow_le_pow_right₀ h2W hexp_le
    rw [hres_C, hprod_eval] at hres_ge1
    exact hres_ge1.trans (hres_le.trans (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)))
  · -- Case 1: distinct minimal polynomials `pa ≠ pb`, use `resultant pa pb`
    have hneQ : paQ ≠ pbQ := by
      intro hQ
      apply hpeq
      exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hQ
    have hcopQ : IsCoprime paQ pbQ := by
      refine hpaQ_irred.coprime_iff_not_dvd.mpr fun hdvd => hneQ ?_
      obtain ⟨u, hu⟩ := hdvd
      have hu_unit : IsUnit u := (hpbQ_irred.isUnit_or_isUnit hu).resolve_left hpaQ_irred.not_isUnit
      have hassoc : Associated paQ pbQ := ⟨hu_unit.unit, by rw [hu, IsUnit.unit_spec]⟩
      exact eq_of_monic_of_associated hpaQ_monic hpbQ_monic hassoc
    have hres_ne : resultant pa pb ≠ 0 := by
      intro hzero
      have hQ : resultant paQ pbQ = 0 := by
        have hmap := resultant_map_map (Int.castRingHom ℚ) (f := pa) (g := pb)
          (m := pa.natDegree) (n := pb.natDegree)
        rw [hzero, map_zero] at hmap
        change paQ.resultant pbQ pa.natDegree pb.natDegree = 0 at hmap
        rw [← hpa_monic.natDegree_map (Int.castRingHom ℚ),
          ← hpb_monic.natDegree_map (Int.castRingHom ℚ)] at hmap
        exact hmap
      exact ((resultant_eq_zero_iff.mp hQ).2) hcopQ
    have hres_ge1 : (1 : ℝ) ≤ ‖((resultant pa pb : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      have h1 : (1 : ℤ) ≤ |resultant pa pb| := Int.one_le_abs hres_ne
      exact_mod_cast h1
    have hres_C : ((resultant pa pb : ℤ) : ℂ) = resultant paC pbC := by
      have hmap := resultant_map_map (Int.castRingHom ℂ) (f := pa) (g := pb)
        (m := pa.natDegree) (n := pb.natDegree)
      change paC.resultant pbC pa.natDegree pb.natDegree = ((resultant pa pb : ℤ) : ℂ) at hmap
      have hm : paC.natDegree = pa.natDegree := hpa_monic.natDegree_map _
      have hn : pbC.natDegree = pb.natDegree := hpb_monic.natDegree_map _
      rw [hm, hn]
      exact hmap.symm
    have hsplitA : paC.Splits := IsAlgClosed.splits paC
    have hsplitB : pbC.Splits := IsAlgClosed.splits pbC
    have hprod_sub : resultant paC pbC = ((paC.roots ×ˢ pbC.roots).map fun ij => ij.1 - ij.2).prod :=
      resultant_eq_prod_roots_sub paC pbC hpaC_monic hpbC_monic hsplitA hsplitB
    have ha_mem : a ∈ paC.roots := (mem_roots hpaC_monic.ne_zero).mpr hpaC_root_a
    have hb_mem : b ∈ pbC.roots := (mem_roots hpbC_monic.ne_zero).mpr hpbC_root_b
    have hab_mem : a - b ∈ (paC.roots ×ˢ pbC.roots).map fun ij => ij.1 - ij.2 :=
      Multiset.mem_map.mpr ⟨(a, b), Multiset.mem_product.mpr ⟨ha_mem, hb_mem⟩, rfl⟩
    have hres_le := norm_multiset_prod_le_mul_pow (le_of_lt h2W_pos) hab_mem fun z hz => by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨hx, hy⟩ := Multiset.mem_product.mp hxy
      calc
        ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ ≤ W + W := add_le_add (hpaC_roots_bound x hx) (hpbC_roots_bound y hy)
        _ = 2 * W := by ring
    have hcard_prod : ((paC.roots ×ˢ pbC.roots).map fun ij => ij.1 - ij.2).card =
        pa.natDegree * pb.natDegree := by
      rw [Multiset.card_map, Multiset.card_product,
        ← hsplitA.natDegree_eq_card_roots, ← hsplitB.natDegree_eq_card_roots,
        hpa_monic.natDegree_map, hpb_monic.natDegree_map]
    rw [hcard_prod] at hres_le
    have hexp_le : pa.natDegree * pb.natDegree - 1 ≤ 2 * n ^ 2 := by
      have h1 : pa.natDegree * pb.natDegree ≤ n * n := Nat.mul_le_mul hpa_deg hpb_deg
      have h2 : n * n = n ^ 2 := (sq n).symm
      omega
    have hpow_le : (2 * W) ^ (pa.natDegree * pb.natDegree - 1) ≤ (2 * W) ^ (2 * n ^ 2) :=
      pow_le_pow_right₀ h2W hexp_le
    rw [hres_C, hprod_sub] at hres_ge1
    exact hres_ge1.trans (hres_le.trans (mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)))

/-- Integer principal submatrix of a natural-number matrix `M` on `S`. -/
def submatrixZ {I : Type*} (M : I → I → ℕ) (S : Finset I) :
    Matrix {i // i ∈ S} {i // i ∈ S} ℤ :=
  Matrix.of fun a b => (M a.val b.val : ℤ)

/-- Every complex root of the characteristic polynomial of a nonnegative integer submatrix
with row sums at most `W` has modulus at most `W`. -/
theorem charpoly_root_norm_le {I : Type*} [Fintype I]
    (M : I → I → ℕ) (S : Finset I) (W : ℝ) (hW : 0 ≤ W)
    (hM : ∀ a ∈ S, (∑ b ∈ S, (M a b : ℝ)) ≤ W) :
    letI := Classical.decEq I
    ∀ z : ℂ, ((submatrixZ M S).charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ W := by
  classical
  intro z hz
  have hmap : (submatrixZ M S).charpoly.map (Int.castRingHom ℂ) =
      (submatrixC (fun a b => (M a b : ℝ)) S).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
  rw [hmap] at hz
  have hmem : z ∈ spectrum ℂ (submatrixC (fun a b => (M a b : ℝ)) S) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hz
  have hle_rad : (‖z‖₊ : ENNReal) ≤ spectralRadius ℂ (submatrixC (fun a b => (M a b : ℝ)) S) :=
    le_iSup₂_of_le z (spectrum_subset_quasispectrum ℂ _ hmem) le_rfl
  have hle_norm : spectralRadius ℂ (submatrixC (fun a b => (M a b : ℝ)) S) ≤
      (‖submatrixC (fun a b => (M a b : ℝ)) S‖₊ : ENNReal) :=
    spectralRadius_le_nnnorm _
  have hreal : ‖z‖ ≤ ‖submatrixC (fun a b => (M a b : ℝ)) S‖ := by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hle_rad.trans hle_norm)
    simpa using this
  have hnorm : ‖submatrixC (fun a b => (M a b : ℝ)) S‖ ≤ W := by
    have hmapR : submatrixC (fun a b => (M a b : ℝ)) S =
        (submatrixR (fun a b => (M a b : ℝ)) S).map Complex.ofReal := rfl
    rw [hmapR]
    refine linfty_norm_map_ofReal_le _ (fun a b => Nat.cast_nonneg _) W hW fun a => ?_
    have hsum : (∑ b : {i // i ∈ S}, (M a.val b.val : ℝ)) =
        ∑ b ∈ S, (M a.val b : ℝ) :=
      Finset.sum_attach S (fun b => (M a.val b : ℝ))
    rw [hsum]
    exact hM a.val a.property
  exact hreal.trans hnorm

/-- Lemma 3 of the paper: uniform separation of distinct statewise log-radii of nonnegative
integer matrices with row sums in `[1, W]`. -/
theorem stateRadius_log_separation {I : Type*} [Fintype I]
    (M₁ M₂ : I → I → ℕ) (W : ℝ) (hW : 1 ≤ W)
    (hM₁ : ∀ a, 1 ≤ (∑ b : I, (M₁ a b : ℝ)) ∧ (∑ b : I, (M₁ a b : ℝ)) ≤ W)
    (hM₂ : ∀ a, 1 ≤ (∑ b : I, (M₂ a b : ℝ)) ∧ (∑ b : I, (M₂ a b : ℝ)) ≤ W)
    (i₁ i₂ : I)
    (hne : Real.log (stateRadius M₁ i₁) ≠ Real.log (stateRadius M₂ i₂)) :
    separationGap (Fintype.card I) W ≤
      |Real.log (stateRadius M₁ i₁) - Real.log (stateRadius M₂ i₂)| := by
  classical
  let laws := radiusLaws_inst I
  have hm₁ : ∀ a, ∃ b, 0 < M₁ a b := by
    intro a; by_contra! h
    have hz : ∀ b, M₁ a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hrow := (hM₁ a).1; simp [hz] at hrow; linarith
  have hm₂ : ∀ a, ∃ b, 0 < M₂ a b := by
    intro a; by_contra! h
    have hz : ∀ b, M₂ a b = 0 := fun b => Nat.eq_zero_of_le_zero (h b)
    have hrow := (hM₂ a).1; simp [hz] at hrow; linarith
  set a : ℝ := stateRadius M₁ i₁
  set b : ℝ := stateRadius M₂ i₂
  have hab : (a : ℂ) ≠ (b : ℂ) := by
    intro heq
    apply hne
    rw [Complex.ofReal_injective heq]
  have ha1 : 1 ≤ a := stateRadius_ge_one laws M₁ hm₁ i₁
  have hb1 : 1 ≤ b := stateRadius_ge_one laws M₂ hm₂ i₂
  let U₁ := reachSet (fun x y => 0 < M₁ x y) i₁
  let U₂ := reachSet (fun x y => 0 < M₂ x y) i₂
  have hU₁_row : ∀ x ∈ U₁, (∑ y ∈ U₁, (M₁ x y : ℝ)) ≤ W := fun x _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U₁)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (hM₁ x).2
  have hU₂_row : ∀ x ∈ U₂, (∑ y ∈ U₂, (M₂ x y : ℝ)) ≤ W := fun x _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U₂)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (hM₂ x).2
  have haW : a ≤ W :=
    laws.upper (fun x y => (M₁ x y : ℝ)) U₁ W (reachSet_nonempty _ i₁)
      (fun _ _ => Nat.cast_nonneg _) hU₁_row
  have hbW : b ≤ W :=
    laws.upper (fun x y => (M₂ x y : ℝ)) U₂ W (reachSet_nonempty _ i₂)
      (fun _ _ => Nat.cast_nonneg _) hU₂_row
  let f₁ : ℤ[X] := (submatrixZ M₁ U₁).charpoly
  let f₂ : ℤ[X] := (submatrixZ M₂ U₂).charpoly
  have hf₁ : f₁.Monic := Matrix.charpoly_monic _
  have hf₂ : f₂.Monic := Matrix.charpoly_monic _
  have hd₁ : f₁.natDegree ≤ Fintype.card I := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe]
    exact Finset.card_le_univ U₁
  have hd₂ : f₂.natDegree ≤ Fintype.card I := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_coe]
    exact Finset.card_le_univ U₂
  have hmap₁ : f₁.map (Int.castRingHom ℂ) =
      (submatrixC (fun x y => (M₁ x y : ℝ)) U₁).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
  have hmap₂ : f₂.map (Int.castRingHom ℂ) =
      (submatrixC (fun x y => (M₂ x y : ℝ)) U₂).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
  have ha_root : (f₁.map (Int.castRingHom ℂ)).IsRoot (a : ℂ) := by
    rw [hmap₁]; exact stateRadius_isRoot_charpoly M₁ i₁
  have hb_root : (f₂.map (Int.castRingHom ℂ)).IsRoot (b : ℂ) := by
    rw [hmap₂]; exact stateRadius_isRoot_charpoly M₂ i₂
  have hsep_ab : 1 / (2 * W) ^ (2 * (Fintype.card I) ^ 2) ≤ |a - b| := by
    have h := int_poly_root_separation hf₁ hf₂ hd₁ hd₂ hW ha_root hb_root
      (charpoly_root_norm_le M₁ U₁ W (le_trans zero_le_one hW) hU₁_row)
      (charpoly_root_norm_le M₂ U₂ W (le_trans zero_le_one hW) hU₂_row) hab
    have hnorm : ‖(a : ℂ) - (b : ℂ)‖ = |a - b| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rwa [hnorm] at h
  have hlog := abs_sub_div_le_abs_log_sub ha1 haW hb1 hbW
  have hW_pos : 0 < W := lt_of_lt_of_le zero_lt_one hW
  calc
    separationGap (Fintype.card I) W
        = (1 / (2 * W) ^ (2 * (Fintype.card I) ^ 2)) / W := by
          unfold separationGap; ring
    _ ≤ |a - b| / W := div_le_div_of_nonneg_right hsep_ab (le_of_lt hW_pos)
    _ ≤ |Real.log a - Real.log b| := hlog

/-- Uniform log-payoff separation across all positional policy pairs of a finite entropy game. -/
theorem game_logPayoff_separation {D T P : Type*} [Fintype D]
    (G : Game D T P) (W : ℝ) (hW : 1 ≤ W)
    (hM : ∀ p, (∑ j : D, (G.weight p j : ℝ)) ≤ W)
    (s : G.DespotPolicy) (t : G.TribunePolicy)
    (s' : G.DespotPolicy) (t' : G.TribunePolicy) (i : D)
    (hne : G.logPayoff s t i ≠ G.logPayoff s' t' i) :
    separationGap (Fintype.card D) W ≤ |G.logPayoff s t i - G.logPayoff s' t' i| := by
  have hrow : ∀ (s₀ : G.DespotPolicy) (t₀ : G.TribunePolicy) (a : D),
      1 ≤ (∑ b : D, (G.roundMatrix s₀ t₀ a b : ℝ)) ∧
      (∑ b : D, (G.roundMatrix s₀ t₀ a b : ℝ)) ≤ W := by
    intro s₀ t₀ a
    constructor
    · have hp : 1 ≤ ∑ b : D, G.weight (t₀.val (s₀.val a)) b := G.weight_pos _
      exact_mod_cast hp
    · exact hM (t₀.val (s₀.val a))
  exact stateRadius_log_separation (G.roundMatrix s t) (G.roundMatrix s' t') W hW
    (hrow s t) (hrow s' t') i i hne

end EntropyGames
