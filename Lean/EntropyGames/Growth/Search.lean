import EntropyGames.Growth.Masks

/-! Fixed-length binary search using strict comparisons at positive integers.
    A tie takes the upper half. This convention computes a floor, including
    at exact dyadic eigenvalues. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyAlgebra TM2.BitPolyArith TM2.BitPolyDyadicBits
set_option autoImplicit false

def trial (clock k a : Word) := replicateFalse (dropUnary (true :: k) clock) ++ (true :: a)

theorem trial_poly {m : ℕ} {c k a : Env m → Word} (hc : BitPoly c)
    (hk : BitPoly k) (ha : BitPoly a) :
    BitPoly (fun v => trial (c v) (k v) (a v)) :=
  BitPoly.append (BitPoly.replicateFalse (dropUnary_bitPoly (BitPoly.cons true hk) hc))
    (BitPoly.cons true ha)

def descend (clock : Word) (cmp : Word → Word) (c : Word) :=
  fixedLoop (fun k a => bitIf (cmp (trial clock k a)) (false :: a) (true :: a)) [] c

theorem descend_len (clock : Word) (cmp : Word → Word) (c : Word) :
    (descend clock cmp c).length = c.length := by
  induction c with
  | nil => rfl
  | cons b c ih =>
    change (bitIf (cmp (trial clock c (descend clock cmp c)))
      (false::descend clock cmp c) (true::descend clock cmp c)).length = _
    unfold bitIf; split <;> simp [ih]

def search (clock : Word) (cmp : Word → Word) := descend clock cmp clock

theorem search_poly {m : ℕ} {clock : Env m → Word} {cmp : Env (m+1) → Word}
    (hc : BitPoly clock) (hf : BitPoly cmp) :
    BitPoly (fun v => search (clock v) (fun z => cmp (Fin.cons z v))) := by
  have hc' : BitPoly (fun v : Env (m+2) => clock (fun i => v i.succ.succ)) :=
    BitPoly.comp hc (fun i => BitPoly.proj i.succ.succ)
  have ht := trial_poly hc' (BitPoly.proj 0) (BitPoly.proj 1)
  have hh : BitPoly (fun v : Env (m+2) =>
      cmp (Fin.cons (trial (clock (fun i => v i.succ.succ)) (v 0) (v 1))
        (fun i => v i.succ.succ))) :=
    BitPoly.comp hf (fun i => Fin.cases ht (fun j => BitPoly.proj j.succ.succ) i)
  exact BitPoly.fixedLoop 1 1 hc (BitPoly.const [])
    (BitPoly.bitIf hh (BitPoly.cons false (BitPoly.proj 1)) (BitPoly.cons true (BitPoly.proj 1)))
    (fun c v => by
      change (descend (clock v) (fun z => cmp (Fin.cons z v)) c).length ≤ _
      rw [descend_len,pow_one,one_mul]; omega)

def InBin (x : ℝ) (a : Word) : Prop :=
  (binVal a : ℝ) ≤ x ∧ x < (binVal a : ℝ) + 1

theorem search_spec (clock : Word) (cmp : Word → Word) (x : ℝ)
    (h0 : 0 ≤ x) (hb : x < 2^clock.length)
    (hc : ∀ z : Word, 0 < binVal z → binVal z < 2^clock.length →
      cmp z = flag (x < binVal z)) :
    InBin x (search clock cmp) := by
  have inv : ∀ t : Word, t.length ≤ clock.length →
      let a := descend clock cmp t
      let w := (2 : ℝ) ^ (clock.length - t.length)
      w * binVal a ≤ x ∧ x < w * (binVal a + 1 : ℝ) := by
    intro t ht
    induction t with
    | nil => simpa [descend,fixedLoop,binVal] using And.intro h0 hb
    | cons b t ih =>
      simp only [List.length_cons] at ht
      specialize ih (by omega)
      let a := descend clock cmp t
      let z := trial clock t a
      let d := clock.length - (t.length + 1)
      have hw : clock.length - t.length = d + 1 := by unfold d; omega
      have hz : binVal z = 2^d * (1 + 2 * binVal a) := by
        simp [z,trial,replicateFalse,dropUnary_eq,binVal_append,binVal_replicate_false,binVal_cons,d]
      have hz0 : 0 < binVal z := by rw [hz]; positivity
      have hl : z.length = clock.length := by
        simp [z,trial,replicateFalse,dropUnary_eq,a,descend_len]; omega
      have hzlt := binVal_lt_two_pow z
      rw [hl] at hzlt
      have hcmp := hc z hz0 hzlt
      have hf : descend clock cmp (b :: t) = bitIf (cmp z) (false::a) (true::a) := rfl
      dsimp only at ih ⊢
      rw [hw,pow_succ] at ih
      rw [hf,hcmp,List.length_cons]
      change (2:ℝ)^d * _ ≤ x ∧ x < (2:ℝ)^d * _
      change 2^d * 2 * (binVal a : ℝ) ≤ x ∧ x < 2^d * 2 * ((binVal a : ℝ)+1) at ih
      by_cases he : x < binVal z
      · simp only [flag,he,↓reduceIte,bitIf,binVal_cons,Bool.toNat_false]
        rw [hz] at he
        push_cast at he ⊢
        constructor <;> linarith
      · simp only [flag,he,↓reduceIte,bitIf,binVal_cons,Bool.toNat_true]
        rw [hz] at he
        push_cast at he ⊢
        constructor <;> linarith
  simpa [InBin,search] using inv clock le_rfl

theorem bins_eq_iff {x y : ℝ} {a b : Word}
    (ha : InBin x a) (hb : InBin y b) (sep : x ≠ y → 1 ≤ |x-y|) :
    binVal a = binVal b ↔ x = y := by
  unfold InBin at ha hb
  constructor
  · intro h
    rw [h] at ha
    by_contra hn
    exact (not_lt_of_ge (sep hn)) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · rintro rfl
    have h₁ : binVal a < binVal b + 1 := by exact_mod_cast ha.1.trans_lt hb.2
    have h₂ : binVal b < binVal a + 1 := by exact_mod_cast hb.1.trans_lt ha.2
    omega

end EntropyGames.Growth
