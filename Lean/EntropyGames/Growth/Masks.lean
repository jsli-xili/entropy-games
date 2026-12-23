import EntropyGames.TM2.BitPolySolver
import EntropyGames.TM2.BitPolyFearnleyPrim

/-! Boolean table construction and finite existential tests over unary indices. -/
namespace EntropyGames.Growth
open TM2 TM2.BitPolyArith TM2.BitPolyAlgebra EntropyGames.BitPolyFaddeev
open TM2.BitPolyFearnleyPrim
open scoped Classical
set_option autoImplicit false

abbrev Word := List Bool
abbrev Env (m : ℕ) := Fin m → Word
noncomputable def flag (P : Prop) : Word := if P then [true] else []

theorem flag_and (P Q : Prop) : boolAnd (flag P) (flag Q) = flag (P ∧ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [flag,p,q,boolAnd]

theorem flag_not (P : Prop) : boolNot (flag P) = flag (¬ P) := by
  by_cases p : P <;> simp [flag,p,boolNot]

def anyBit (f : Word → Word) (c : Word) : Word :=
  fixedLoop (fun u acc => bitIf (f u) [true] acc) [] c

private theorem anyBit_len (f : Word → Word) (c : Word) :
    (anyBit f c).length ≤ 1 := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons b c ih =>
    change (bitIf (f c) [true] (anyBit f c)).length ≤ 1
    unfold bitIf
    split
    · exact le_rfl
    · exact ih

theorem anyBit_poly {m : ℕ} {f : Env (m+1) → Word} {c : Env m → Word}
    (hc : BitPoly c) (hf : BitPoly f) :
    BitPoly (fun v => anyBit (fun u => f (Fin.cons u v)) (c v)) := by
  have hs : BitPoly (fun v : Env (m+2) =>
      bitIf (f (Fin.cons (v 0) (fun j => v j.succ.succ))) [true] (v 1)) :=
    BitPoly.bitIf (BitPoly.comp hf (fun i =>
      Fin.cases (BitPoly.proj 0) (fun j => BitPoly.proj j.succ.succ) i))
      (BitPoly.const [true]) (BitPoly.proj 1)
  exact BitPoly.fixedLoop 1 0 hc (BitPoly.const []) hs (fun c v => by
    rw [pow_zero,one_mul]
    exact anyBit_len (fun u => f (Fin.cons u v)) c)

variable {n : ℕ}

private theorem anyBit_aux (c : Word) (f : Word → Word) (P : Fin n → Prop)
    (h : ∀ u : Word, ∀ hu : u.length < n, f u = flag (P ⟨u.length,hu⟩))
    (hc : c.length ≤ n) :
    anyBit f c = flag (∃ i : Fin n, i.val < c.length ∧ P i) := by
  induction c with
  | nil => simp [anyBit,fixedLoop,flag]
  | cons b c ih =>
    have hcn : c.length < n := hc
    have he : (∃ i : Fin n, i.val < (b::c).length ∧ P i) ↔
        P ⟨c.length,hcn⟩ ∨ ∃ i : Fin n, i.val < c.length ∧ P i := by
      simp only [List.length_cons]
      constructor
      · rintro ⟨i,hi,pi⟩
        by_cases e : i.val = c.length
        · exact Or.inl ((Fin.ext e : i = ⟨c.length,hcn⟩) ▸ pi)
        exact Or.inr ⟨i,by omega,pi⟩
      · rintro (p|⟨i,hi,p⟩)
        · exact ⟨_,Nat.lt_succ_self _,p⟩
        exact ⟨i,by omega,p⟩
    change bitIf (f c) [true] (anyBit f c) = _
    rw [he, h c hcn, ih hcn.le]
    by_cases p : P ⟨c.length,hcn⟩ <;> simp [flag,p,bitIf]

theorem anyBit_spec (c : Word) (hc : c.length = n) (f : Word → Word) (P : Fin n → Prop)
    (h : ∀ u : Word, ∀ hu : u.length < n, f u = flag (P ⟨u.length,hu⟩)) :
    anyBit f c = flag (∃ i, P i) := by
  rw [anyBit_aux c f P h hc.le,hc]
  simp

def table (f : Word → Word) (c : Word) : Word :=
  buildRow (fun u => bitIf (f u) [true] [false]) c

private theorem cell_len (a : Word) : (bitIf a [true] [false]).length = 1 := by
  unfold bitIf; split <;> rfl

theorem table_len (f : Word → Word) (c : Word) :
    (table f c).length = c.length := by
  unfold table
  rw [buildRow_length _ 1 (fun _ => cell_len _),mul_one]

theorem table_poly {m : ℕ} {f : Env (m+1) → Word} {c : Env m → Word}
    (hc : BitPoly c) (hf : BitPoly f) :
    BitPoly (fun v => table (fun u => f (Fin.cons u v)) (c v)) :=
  BitPoly.buildRow 1 0 hc (BitPoly.bitIf hf (BitPoly.const [true]) (BitPoly.const [false]))
    (fun _ _ => by rw [pow_zero,one_mul]; exact (cell_len _).le)

def Models (xs : Word) (P : Fin n → Prop) : Prop :=
  xs.length = n ∧ ∀ u : Word, ∀ hu : u.length < n,
    nthBit xs u = flag (P ⟨u.length,hu⟩)

private theorem table_aux (c : Word) (f : Word → Word) (P : Fin n → Prop)
    (h : ∀ u : Word, ∀ hu : u.length < n, f u = flag (P ⟨u.length,hu⟩))
    (hc : c.length ≤ n) (u : Word) (hu : u.length < c.length) :
    nthBit (table f c) u = flag (P ⟨u.length,hu.trans_le hc⟩) := by
  induction c with
  | nil => simp at hu
  | cons b c ih =>
    change nthBit (table f c ++ bitIf (f c) [true] [false]) u = _
    have hl := table_len f c
    have hcn : c.length < n := hc
    by_cases hu' : u.length < c.length
    · rw [nthBit_eq,List.getElem?_append_left (by omega : u.length < (table f c).length),
        ← nthBit_eq]
      exact ih hcn.le hu'
    · simp only [List.length_cons] at hu
      have eu : u.length = c.length := by omega
      have he : (⟨u.length,hu.trans_le hc⟩ : Fin n) = ⟨c.length,hcn⟩ := Fin.ext eu
      rw [he, nthBit_eq,List.getElem?_append_right (by omega : (table f c).length ≤ u.length),
        h c hcn,hl,eu,Nat.sub_self]
      by_cases p : P ⟨c.length,hcn⟩ <;> simp [flag,p,bitIf]

theorem table_spec (c : Word) (hc : c.length = n) (f : Word → Word) (P : Fin n → Prop)
    (h : ∀ u : Word, ∀ hu : u.length < n, f u = flag (P ⟨u.length,hu⟩)) :
    Models (table f c) P :=
  ⟨(table_len _ _).trans hc, fun u hu => table_aux c f P h hc.le u (by omega)⟩

noncomputable def mask (P : Fin n → Prop) : Word :=
  (List.finRange n).map fun i => decide (P i)

theorem mask_models (P : Fin n → Prop) : Models (mask P) P := by
  refine ⟨by simp [mask],?_⟩
  intro u hu
  rw [nthBit_eq]
  simp [mask,hu,flag]

end EntropyGames.Growth
