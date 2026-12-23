import Brackets.Fractions

/-! A witness is a positive path followed by a nonempty return word.
    Cross multiplication removes every division from its test. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec

def Lower (g : Code) (p : Frac) (t : Test) :=
  let j := t.1 % g.1
  0 < countAt g t.2.1 g.2.2.2.1 j ∧ 0 < t.2.2.length ∧
  (p.1*g.2.2.1)^t.2.2.length < countAt g t.2.2 j j * p.2^t.2.2.length

theorem lower_pr {X : Type} [Primcodable X] {g : X → Code} {p : X → Frac}
    {t : X → Test} (hg : Primrec g) (hp : Primrec p) (ht : Primrec t) :
    PrimrecPred (fun x => Lower (g x) (p x) (t x)) := by
  have hj := nat_mod.comp (fst.comp ht) (fst.comp hg)
  have hw := snd.comp (snd.comp ht)
  have hk := list_length.comp hw
  have hi := fst.comp (snd.comp (snd.comp (snd.comp hg)))
  have hd := fst.comp (snd.comp (snd.comp hg))
  exact (nat_lt.comp (const 0) (count_pr hg (fst.comp (snd.comp ht)) hi hj)).and
    ((nat_lt.comp (const 0) hk).and
    (nat_lt.comp (pow_pr.comp (nat_mul.comp (fst.comp hp) hd) hk)
      (nat_mul.comp (count_pr hg hw hj hj) (pow_pr.comp (snd.comp hp) hk))))

variable {n m : ℕ} (G : Arena (Fin n) (Fin m)) (s : Fin n) (hm : 0 < m)
include hm

theorem lower_spec {p : Frac} (hp : Good p) (j : Fin n) (v w : List ℕ) :
    Lower (data G s) p (j.val,v,w) ↔
      lowOK G s (val p) (j,v.map (index hm),w.map (index hm)) := by
  have hd (k : ℕ) : (0:ℚ) < (denominator G:ℚ)^k :=
    pow_pos (Nat.cast_pos.mpr (den_pos G)) _
  have hq : (0:ℚ) < (p.2:ℚ)^w.length := pow_pos (Nat.cast_pos.mpr hp.2) _
  simp only [Lower,lowOK,List.length_map,show (data G s).1 = n from rfl,
    show (data G s).2.2.1 = denominator G from rfl,show (data G s).2.2.2.1 = s.val from rfl,
    Nat.mod_eq_of_lt j.isLt]
  rw [← Nat.cast_pos (α:=ℚ),column_eq G s hm,mul_pos_iff_of_pos_left (hd _)]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← Nat.cast_lt (α:=ℚ),Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_mul,
    column_eq G s hm,val,div_pow,div_lt_iff₀ hq,mul_pow,mul_comm ((p.1:ℚ)^w.length),
    mul_assoc,mul_lt_mul_iff_right₀ (hd _)]

theorem lower_iff {p : Frac} (hp : Good p) :
    (∃ t, Lower (data G s) p t) ↔ (val p:ℝ) < rate G s := by
  rw [← low_exact G s _ (positive hp)]
  constructor
  · rintro ⟨⟨j,v,w⟩,h⟩
    let i := index (Nat.zero_lt_of_lt s.isLt) j
    refine ⟨_,(lower_spec G s hm hp i v w).mp ?_⟩
    simpa only [Lower,i,index,show (data G s).1 = n from rfl,Nat.mod_mod] using h
  · rintro ⟨⟨j,v,w⟩,h⟩
    refine ⟨_,(lower_spec G s hm hp j (v.map Fin.val) (w.map Fin.val)).mpr ?_⟩
    rw [map_index,map_index]
    exact h

end Brackets
