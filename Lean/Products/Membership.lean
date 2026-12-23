import Products.Storage

/-! A single primitive recursive relation checks all rows and all
    finite words, including families with zero rows. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

def testRow (g : Code) (c i : ℕ) (w : List ℕ) :=
  g.2.1 = 0 ∨ g.1 ≤ i ∨ countAt g w i g.1 ≤ c * (2*g.2.2.1)^w.length

def test (yc : ℕ × ℕ) (u : ℕ) :=
  testRow (readTable yc.1) yc.2 (readTest u).1 (readTest u).2.1

def Yes (y : ℕ) := ∃ c, ∀ u, test (y,c) u

open Primrec in
theorem test_pr : PrimrecRel test := by
  let X := (ℕ × ℕ) × ℕ
  have hg : Primrec (fun p : X => readTable p.1.1) := readTable_pr.comp (fst.comp fst)
  have ht : Primrec (fun p : X => readTest p.2) :=
    option_getD_default.comp (Primrec.decode.comp snd)
  have hi := fst.comp ht
  have hw := fst.comp (snd.comp ht)
  have hd := fst.comp (snd.comp (snd.comp hg))
  have hm : PrimrecPred (fun p : X => (readTable p.1.1).2.1 = 0) :=
    Primrec.eq.comp (fst.comp (snd.comp hg)) (const 0)
  exact hm.or ((nat_le.comp (fst.comp hg) hi).or
    (nat_le.comp (count_pr hg hw hi (fst.comp hg))
      (nat_mul.comp (snd.comp fst)
        (pow_pr.comp (nat_mul.comp (const 2) hd) (list_length.comp hw)))))

theorem quantifiers (y : ℕ) :
    Yes y ↔ ∃ c, ∀ i w, testRow (readTable y) c i w := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,fun i w => ?_⟩
    simpa only [test,readTest,Encodable.encodek,Option.getD_some] using
      hc (Encodable.encode ((i,w,[]) : EntropyGames.Blind.Test))
  · rintro ⟨c,hc⟩
    exact ⟨c,fun _ => hc _ _⟩

variable {n m : ℕ} (M : Fin m → Mat (Fin n))
variable {d : ℕ} {N : Entries n m}

theorem row_test (hr : Represents M d N) (s : ℕ) (hm : 0 < m) (c : ℕ)
    (i : Fin n) (w : List ℕ) :
    testRow (pack d s N) c i.val w ↔ rowSum (word M (w.map (index hm))) i ≤ c := by
  have hp : (0:ℚ) < (2*d:ℚ)^w.length :=
    pow_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hr.1)) _
  have hh : countAt (pack d s N) w i.val n ≤ c * (2*d)^w.length ↔
      rowSum (word M (w.map (index hm))) i ≤ c := by
    rw [← Nat.cast_le (α:=ℚ),count_rows M d s N hm hr,Nat.cast_mul,Nat.cast_pow,
        Nat.cast_mul,Nat.cast_ofNat,mul_comm (c:ℚ),mul_le_mul_iff_right₀ hp]
    unfold rowSum
    norm_cast
  exact (or_iff_right hm.ne').trans ((or_iff_right (not_le.mpr i.isLt)).trans hh)

theorem membership {y : ℕ} (h : Stores M y) : Yes y ↔ Uniform M := by
  rw [uniform_iff _ (nonneg_of_stores M h),quantifiers]
  obtain ⟨d,s,N,hg,hr⟩ := h
  rw [hg]
  by_cases hm : 0 < m
  · constructor
    · rintro ⟨c,hc⟩
      refine ⟨c,fun w i => ?_⟩
      have ht := (row_test M hr s hm c i (w.map Fin.val)).mp (hc _ _)
      rw [map_index] at ht
      exact ht
    · rintro ⟨D,hD⟩
      obtain ⟨c,hc⟩ := exists_nat_gt D
      refine ⟨c,fun i w => ?_⟩
      by_cases hi : i < n
      · exact (row_test M hr s hm c ⟨i,hi⟩ w).mpr ((hD _ _).trans hc.le)
      · exact Or.inr (Or.inl (not_lt.mp hi))
  · have hz : m = 0 := by omega
    constructor
    · intro _
      refine ⟨1,fun w i => ?_⟩
      cases w with
      | nil => simp [rowSum,word,Matrix.one_apply]
      | cons a _ => have := a.isLt; omega
    · exact fun _ => ⟨1,fun _ _ => Or.inl hz⟩

end Products
