import Clocked.Results

/-! The verifier uses natural arithmetic only. Each fraction has
    a strictly positive numerator and denominator. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec
abbrev Frac := ℕ × ℕ
def val (p : Frac) : ℚ := p.1 / (p.2:ℚ)
def Good (p : Frac) := 0 < p.1 ∧ 0 < p.2

def Close (p q e : Frac) :=
  q.1 * (p.2 * e.2) < (p.1 * e.2 + e.1 * p.2) * q.2

theorem good_pr : PrimrecPred Good :=
  (nat_lt.comp (const 0) fst).and (nat_lt.comp (const 0) snd)

theorem close_pr {X : Type} [Primcodable X] {p q e : X → Frac}
    (hp : Primrec p) (hq : Primrec q) (he : Primrec e) :
    PrimrecPred (fun x => Close (p x) (q x) (e x)) :=
  nat_lt.comp (nat_mul.comp (fst.comp hq) (nat_mul.comp (snd.comp hp) (snd.comp he)))
    (nat_mul.comp (nat_add.comp (nat_mul.comp (fst.comp hp) (snd.comp he))
      (nat_mul.comp (fst.comp he) (snd.comp hp))) (snd.comp hq))

theorem positive {p : Frac} (h : Good p) : 0 < val p :=
  div_pos (Nat.cast_pos.mpr h.1) (Nat.cast_pos.mpr h.2)

theorem represent (r : ℚ) (hr : 0 < r) : ∃ p : Frac, Good p ∧ val p = r := by
  have hnum : 0 < r.num := Rat.num_pos.mpr hr
  refine ⟨(r.num.toNat,r.den),⟨by dsimp; omega,r.pos⟩,?_⟩
  have h : (r.num.toNat:ℚ) = (r.num:ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum.le
  simp only [val,h,Rat.num_div_den]

theorem close_iff {p q e : Frac} (hp : Good p) (hq : Good q) (he : Good e) :
    Close p q e ↔ val q - val p < val e := by
  have h₁ : (0:ℚ) < p.2 := Nat.cast_pos.mpr hp.2
  have h₂ : (0:ℚ) < q.2 := Nat.cast_pos.mpr hq.2
  have h₃ : (0:ℚ) < e.2 := Nat.cast_pos.mpr he.2
  rw [sub_lt_iff_lt_add,add_comm (val e),val,val,val,div_add_div _ _ h₁.ne' h₃.ne',
    div_lt_div_iff₀ h₂ (mul_pos h₁ h₃)]
  unfold Close
  norm_cast
  rw [mul_comm p.2 e.1]

end Brackets
