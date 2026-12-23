import EntropyGames.Blind.Coding

/-! Uniform primitive-recursive matrices for the two arithmetical predicates.
    The predicates below are total on codes. Their specified meanings concern
    valid encodings of games and designated initial states. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Primrec

def readTest (u : ℕ) : Test := (Encodable.decode u).getD default
def readWord (u : ℕ) : List ℕ := (Encodable.decode u).getD default

def exceeds (g : Code) (u : ℕ) := diagonalTest g (readTest u)
def boundedBy (x : Code × ℕ) (u : ℕ) := growthTest x.1 x.2 (readWord u)

theorem exceeds_pr : PrimrecRel exceeds :=
  diagonal_pr.comp fst (option_getD_default.comp (Primrec.decode.comp snd))

theorem boundedBy_pr : PrimrecRel boundedBy :=
  growth_pr.comp fst (option_getD_default.comp (Primrec.decode.comp snd))

variable {n m : ℕ} (G : Arena (Fin n) (Fin m)) (s : Fin n) (hm : 0 < m)
include hm

theorem diagonal_spec (j : Fin n) (p w : List ℕ) :
    (0 < countAt (data G s) p s.val j.val ∧ 0 < w.length ∧
        (2*denominator G)^w.length < countAt (data G s) w j.val j.val) ↔
      lowOK G s 2 (j,p.map (index hm),w.map (index hm)) := by
  have hp : (0:ℚ) < (denominator G:ℚ)^p.length :=
    pow_pos (Nat.cast_pos.mpr (den_pos G)) _
  have hw : (0:ℚ) < (denominator G:ℚ)^w.length :=
    pow_pos (Nat.cast_pos.mpr (den_pos G)) _
  have h₁ : 0 < countAt (data G s) p s.val j.val ↔ 0 < product G (p.map (index hm)) s j := by
    rw [← Nat.cast_pos (α := ℚ),column_eq G s hm]
    exact mul_pos_iff_of_pos_left hp
  have h₂ : (2*denominator G)^w.length < countAt (data G s) w j.val j.val ↔
      (2:ℚ)^w.length < product G (w.map (index hm)) j j := by
    rw [← Nat.cast_lt (α := ℚ),column_eq G s hm,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
      mul_pow,mul_comm ((2:ℚ)^_),mul_lt_mul_iff_right₀ hw]
  simp only [lowOK,List.length_map,h₁,h₂]

theorem growth_spec (c : ℕ) (w : List ℕ) :
    growthTest (data G s) c w ↔ wordOK G s c (w.map (index hm)) := by
  have hd : (0:ℚ) < (denominator G:ℚ)^w.length :=
    pow_pos (Nat.cast_pos.mpr (den_pos G)) _
  change countAt (data G s) w s.val n ≤ c*(2*denominator G)^w.length ↔ _
  rw [← Nat.cast_le (α := ℚ),row_eq G s hm,Nat.cast_mul,Nat.cast_pow,Nat.cast_mul,
    Nat.cast_ofNat,mul_pow,mul_comm ((2:ℚ)^_),mul_left_comm,mul_le_mul_iff_right₀ hd]
  simp only [wordOK,List.length_map]

omit hm in
theorem map_index {k : ℕ} (hk : 0 < k) (w : List (Fin k)) :
    (w.map Fin.val).map (index hk) = w := by
  simp [List.map_map,Function.comp_def]

theorem strict_iff_exists :
    Strict G s ↔ ∃ u : ℕ, exceeds (data G s) u := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have hn : 0 < n := Nat.zero_lt_of_lt s.isLt
  rw [strict_words]
  constructor
  · rintro ⟨⟨j,p,w⟩,h⟩
    let t : Test := (j.val,p.map Fin.val,w.map Fin.val)
    refine ⟨Encodable.encode t,?_⟩
    rw [exceeds,show readTest (Encodable.encode t) = t by simp only [readTest,Encodable.encodek,Option.getD_some]]
    change 0 < countAt (data G s) (p.map Fin.val) s.val (j.val % n) ∧
      0 < (w.map Fin.val).length ∧ (2*denominator G)^(w.map Fin.val).length <
      countAt (data G s) (w.map Fin.val) (j.val % n) (j.val % n)
    rw [Nat.mod_eq_of_lt j.isLt,diagonal_spec G s hm,map_index,map_index]
    exact h
  rintro ⟨u,hu⟩
  let z := readTest u
  exact ⟨_,(diagonal_spec G s hm (index hn z.1) z.2.1 z.2.2).mp hu⟩

theorem bounded_iff_exists_forall [NeZero m] :
    Bounded G s ↔ ∃ c : ℕ, ∀ u : ℕ, boundedBy (data G s,c) u := by
  rw [bounded_words]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,fun u => (growth_spec G s hm c (readWord u)).mpr (hc _)⟩
  rintro ⟨c,hc⟩
  refine ⟨c,fun w => ?_⟩
  have hh := hc (Encodable.encode (w.map Fin.val))
  simp only [boundedBy,readWord,Encodable.encodek,Option.getD_some,growth_spec G s hm,map_index] at hh
  exact hh

omit hm in
theorem upper_levels :
    ∃ (P : Code → ℕ → Prop) (R : Code × ℕ → ℕ → Prop),
      PrimrecRel P ∧ PrimrecRel R ∧
      ∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (s : Fin n),
        (Strict G s ↔ ∃ u : ℕ, P (data G s) u) ∧
        (Bounded G s ↔ ∃ c : ℕ, ∀ u : ℕ, R (data G s,c) u) :=
  ⟨exceeds,boundedBy,exceeds_pr,boundedBy_pr,fun G s =>
    ⟨strict_iff_exists G s (NeZero.pos _),bounded_iff_exists_forall G s (NeZero.pos _)⟩⟩

end EntropyGames.Blind
