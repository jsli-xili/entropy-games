import EntropyGames.TM2.BitPolyFearnleyPrim

/-!
# BitPoly DBM Operations & Floyd–Warshall Non-Emptiness (`BitPolyFearnleyDBM`)

Compiles the fixed-dimension DBM (`k ≤ 5`) engine of Fearnley's polynomial-time solver
into Cobham's `BitPoly` algebra:
1. Generic `BitPoly.encodeFramedList_fin` combinator for fixed-arity `Fin k`-indexed vectors.
2. Exact `encodeDBM` representation and `BitPoly` implementations of `DBM.addLo`,
   `DBM.addHi`, `DBM.addDiff`, and `dbmInter`.
3. Exact `BitPoly` compilation of $(k+1)\times(k+1)$ Floyd–Warshall closure (`fwStepBits`,
   `fwCloseBits`) and `DBM.isNonEmpty` (`dbmIsNonEmptyBits`), with exact equivalence
   `dbmIsNonEmptyBits k (encodeDBM M) = if M.isNonEmpty then [true] else []`.
-/

namespace EntropyGames.TM2
namespace BitPolyFearnleyDBM

open BitPolyAlgebra BitPolyArith BitPolyFearnleyPrim Fearnley

/-- Shorthand for `BitPolyFearnleyPrim.encodeInt` (avoids collision with `TM2.encodeInt`). -/
abbrev encZ (z : ℤ) : List Bool := BitPolyFearnleyPrim.encodeInt z

/-! ## 1. Generic Fixed-Arity `BitPoly` Framed-List Combinator -/

theorem BitPoly.encodeFramedList_list {m : ℕ} :
    ∀ (fs : List ((Fin m → List Bool) → List Bool)),
      (∀ f ∈ fs, BitPoly f) →
      BitPoly (fun v => encodeFramedList (fs.map (fun f => f v)))
  | [], _ => BitPoly.nil
  | f :: fs, hfs => by
    have hf : BitPoly f := hfs f (List.mem_cons_self ..)
    have hrest : BitPoly (fun v => encodeFramedList (fs.map (fun g => g v))) :=
      BitPoly.encodeFramedList_list fs (fun g hg => hfs g (List.mem_cons_of_mem f hg))
    exact (BitPoly.append (BitPoly.frame hf) hrest).of_eq fun v => rfl

theorem BitPoly.encodeFramedList_fin {m k : ℕ} (f : Fin k → (Fin m → List Bool) → List Bool)
    (hf : ∀ i : Fin k, BitPoly (f i)) :
    BitPoly (fun v => encodeFramedList ((List.finRange k).map (fun i => f i v))) := by
  have h := BitPoly.encodeFramedList_list ((List.finRange k).map f) (by
    intro g hg
    rcases List.mem_map.mp hg with ⟨i, _, rfl⟩
    exact hf i)
  exact h.of_eq fun v => by rw [List.map_map]; rfl

/-- Unary constant bitstring of length `i`. -/
def unaryConst (i : ℕ) : List Bool := List.replicate i true

theorem BitPoly.unaryConst {m : ℕ} (i : ℕ) :
    BitPoly (fun _ : Fin m → List Bool => BitPolyFearnleyDBM.unaryConst i) :=
  BitPoly.const _

theorem framedNth_fin {k : ℕ} (f : Fin k → List Bool) (i : Fin k) :
    framedNth (encodeFramedList ((List.finRange k).map f)) (unaryConst i.val) = f i := by
  have hi : (unaryConst i.val).length < ((List.finRange k).map f).length := by
    simp [unaryConst]
  rw [framedNth_encodeFramedList _ _ hi]
  simp [unaryConst]

/-! ## 2. Canonical `DBM k` Encoding & Elementary DBM Operations -/

/-- Canonical prefix-free bitstring encoding of `M : DBM k`. -/
def encodeDBM {k : ℕ} (M : DBM k) : List Bool :=
  pack3
    (encodeFramedList ((List.finRange k).map fun i => encZ (M.lo i)))
    (encodeFramedList ((List.finRange k).map fun i => encZ (M.hi i)))
    (encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j))))

def dbmLoBits (encM : List Bool) (i : ℕ) : List Bool :=
  framedNth (p3_1 encM) (unaryConst i)

def dbmHiBits (encM : List Bool) (i : ℕ) : List Bool :=
  framedNth (p3_2 encM) (unaryConst i)

def dbmDiffBits (encM : List Bool) (i j : ℕ) : List Bool :=
  framedNth (framedNth (p3_3 encM) (unaryConst i)) (unaryConst j)

theorem dbmLoBits_eq {k : ℕ} (M : DBM k) (i : Fin k) :
    dbmLoBits (encodeDBM M) i.val = encZ (M.lo i) := by
  unfold dbmLoBits encodeDBM
  rw [p3_1_pack3, framedNth_fin]

theorem dbmHiBits_eq {k : ℕ} (M : DBM k) (i : Fin k) :
    dbmHiBits (encodeDBM M) i.val = encZ (M.hi i) := by
  unfold dbmHiBits encodeDBM
  rw [p3_2_pack3, framedNth_fin]

theorem dbmDiffBits_eq {k : ℕ} (M : DBM k) (i j : Fin k) :
    dbmDiffBits (encodeDBM M) i.val j.val = encZ (M.diffHi i j) := by
  unfold dbmDiffBits encodeDBM
  rw [p3_3_pack3, framedNth_fin, framedNth_fin]

theorem BitPoly.dbmLoBits {m : ℕ} {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) (i : ℕ) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmLoBits (encM v) i) :=
  BitPoly.framedNth (BitPoly.p3_1 hM) (BitPoly.unaryConst i)

theorem BitPoly.dbmHiBits {m : ℕ} {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) (i : ℕ) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmHiBits (encM v) i) :=
  BitPoly.framedNth (BitPoly.p3_2 hM) (BitPoly.unaryConst i)

theorem BitPoly.dbmDiffBits {m : ℕ} {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) (i j : ℕ) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmDiffBits (encM v) i j) :=
  BitPoly.framedNth (BitPoly.framedNth (BitPoly.p3_3 hM) (BitPoly.unaryConst i)) (BitPoly.unaryConst j)

/-- Bit-level `DBM.addLo` for fixed `k` and coordinate `i : Fin k`. -/
def dbmAddLoBits (k : ℕ) (i : Fin k) (encM c : List Bool) : List Bool :=
  pack3
    (encodeFramedList ((List.finRange k).map fun r =>
      if r = i then intMaxBits (dbmLoBits encM r.val) c else dbmLoBits encM r.val))
    (p3_2 encM)
    (p3_3 encM)

theorem BitPoly.dbmAddLoBits {m : ℕ} (k : ℕ) (i : Fin k)
    {encM c : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmAddLoBits k i (encM v) (c v)) := by
  refine (BitPoly.pack3 (BitPoly.encodeFramedList_fin (fun r v =>
    if r = i then intMaxBits (BitPolyFearnleyDBM.dbmLoBits (encM v) r.val) (c v)
    else BitPolyFearnleyDBM.dbmLoBits (encM v) r.val) fun r => ?_) (BitPoly.p3_2 hM) (BitPoly.p3_3 hM)).of_eq fun _ => rfl
  by_cases hri : r = i
  · subst hri; simp only [↓reduceIte]; exact BitPoly.intMaxBits (BitPoly.dbmLoBits hM r.val) hc
  · simp only [hri, ↓reduceIte]; exact BitPoly.dbmLoBits hM r.val

theorem dbmAddLoBits_eq {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) :
    dbmAddLoBits k i (encodeDBM M) (encZ c) = encodeDBM (M.addLo i c) := by
  unfold dbmAddLoBits DBM.addLo
  change pack3 _ (p3_2 (encodeDBM M)) (p3_3 (encodeDBM M)) = pack3 _ _ _
  have h2 : p3_2 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i => encZ (M.hi i)) := p3_2_pack3 ..
  have h3 : p3_3 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j))) := p3_3_pack3 ..
  rw [h2, h3]
  apply congrArg (fun a => pack3 a _ _)
  apply congrArg encodeFramedList
  apply List.map_congr_left
  intro r _
  by_cases hri : r = i
  · subst hri; simp only [↓reduceIte]
    rw [dbmLoBits_eq M r, intMaxBits_eq]
  · simp only [hri, ↓reduceIte]
    exact dbmLoBits_eq M r

/-- Bit-level `DBM.addHi` for fixed `k` and coordinate `i : Fin k`. -/
def dbmAddHiBits (k : ℕ) (i : Fin k) (encM c : List Bool) : List Bool :=
  pack3
    (p3_1 encM)
    (encodeFramedList ((List.finRange k).map fun r =>
      if r = i then intMinBits (dbmHiBits encM r.val) c else dbmHiBits encM r.val))
    (p3_3 encM)

theorem BitPoly.dbmAddHiBits {m : ℕ} (k : ℕ) (i : Fin k)
    {encM c : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmAddHiBits k i (encM v) (c v)) := by
  refine (BitPoly.pack3 (BitPoly.p3_1 hM) (BitPoly.encodeFramedList_fin (fun r v =>
    if r = i then intMinBits (BitPolyFearnleyDBM.dbmHiBits (encM v) r.val) (c v)
    else BitPolyFearnleyDBM.dbmHiBits (encM v) r.val) fun r => ?_) (BitPoly.p3_3 hM)).of_eq fun _ => rfl
  by_cases hri : r = i
  · subst hri; simp only [↓reduceIte]; exact BitPoly.intMinBits (BitPoly.dbmHiBits hM r.val) hc
  · simp only [hri, ↓reduceIte]; exact BitPoly.dbmHiBits hM r.val

theorem dbmAddHiBits_eq {k : ℕ} (M : DBM k) (i : Fin k) (c : ℤ) :
    dbmAddHiBits k i (encodeDBM M) (encZ c) = encodeDBM (M.addHi i c) := by
  unfold dbmAddHiBits DBM.addHi
  change pack3 (p3_1 (encodeDBM M)) _ (p3_3 (encodeDBM M)) = pack3 _ _ _
  have h1 : p3_1 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i => encZ (M.lo i)) := p3_1_pack3 ..
  have h3 : p3_3 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j => encZ (M.diffHi i j))) := p3_3_pack3 ..
  rw [h1, h3]
  apply congrArg (fun b => pack3 _ b _)
  apply congrArg encodeFramedList
  apply List.map_congr_left
  intro r _
  by_cases hri : r = i
  · subst hri; simp only [↓reduceIte]
    rw [dbmHiBits_eq M r, intMinBits_eq]
  · simp only [hri, ↓reduceIte]
    exact dbmHiBits_eq M r

/-- Bit-level `DBM.addDiff` for fixed `k` and coordinates `i, j : Fin k`. -/
def dbmAddDiffBits (k : ℕ) (i j : Fin k) (encM c : List Bool) : List Bool :=
  pack3
    (p3_1 encM)
    (p3_2 encM)
    (encodeFramedList ((List.finRange k).map fun r =>
      encodeFramedList ((List.finRange k).map fun s =>
        if r = i ∧ s = j then intMinBits (dbmDiffBits encM r.val s.val) c
        else dbmDiffBits encM r.val s.val)))

theorem BitPoly.dbmAddDiffBits {m : ℕ} (k : ℕ) (i j : Fin k)
    {encM c : (Fin m → List Bool) → List Bool} (hM : BitPoly encM) (hc : BitPoly c) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmAddDiffBits k i j (encM v) (c v)) := by
  refine (BitPoly.pack3 (BitPoly.p3_1 hM) (BitPoly.p3_2 hM)
    (BitPoly.encodeFramedList_fin (fun r v =>
      encodeFramedList ((List.finRange k).map fun s =>
        if r = i ∧ s = j then intMinBits (BitPolyFearnleyDBM.dbmDiffBits (encM v) r.val s.val) (c v)
        else BitPolyFearnleyDBM.dbmDiffBits (encM v) r.val s.val)) fun r => ?_)).of_eq fun _ => rfl
  refine BitPoly.encodeFramedList_fin (fun s v =>
    if r = i ∧ s = j then intMinBits (BitPolyFearnleyDBM.dbmDiffBits (encM v) r.val s.val) (c v)
    else BitPolyFearnleyDBM.dbmDiffBits (encM v) r.val s.val) fun s => ?_
  by_cases hrs : r = i ∧ s = j
  · rcases hrs with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    exact BitPoly.intMinBits (BitPoly.dbmDiffBits hM r.val s.val) hc
  · simp only [hrs, ↓reduceIte]
    exact BitPoly.dbmDiffBits hM r.val s.val

theorem dbmAddDiffBits_eq {k : ℕ} (M : DBM k) (i j : Fin k) (c : ℤ) :
    dbmAddDiffBits k i j (encodeDBM M) (encZ c) = encodeDBM (M.addDiff i j c) := by
  unfold dbmAddDiffBits DBM.addDiff
  change pack3 (p3_1 (encodeDBM M)) (p3_2 (encodeDBM M)) _ = pack3 _ _ _
  have h1 : p3_1 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i => encZ (M.lo i)) := p3_1_pack3 ..
  have h2 : p3_2 (encodeDBM M) = encodeFramedList ((List.finRange k).map fun i => encZ (M.hi i)) := p3_2_pack3 ..
  rw [h1, h2]
  apply congrArg (fun d => pack3 _ _ d)
  apply congrArg encodeFramedList
  apply List.map_congr_left; intro r _
  apply congrArg encodeFramedList
  apply List.map_congr_left; intro s _
  by_cases hrs : r = i ∧ s = j
  · rcases hrs with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    rw [dbmDiffBits_eq M r s, intMinBits_eq]
  · simp only [hrs, ↓reduceIte]
    exact dbmDiffBits_eq M r s

/-- Bit-level `dbmInter M1 M2` for fixed `k`. -/
def dbmInterBits (k : ℕ) (encM1 encM2 : List Bool) : List Bool :=
  pack3
    (encodeFramedList ((List.finRange k).map fun i =>
      intMaxBits (dbmLoBits encM1 i.val) (dbmLoBits encM2 i.val)))
    (encodeFramedList ((List.finRange k).map fun i =>
      intMinBits (dbmHiBits encM1 i.val) (dbmHiBits encM2 i.val)))
    (encodeFramedList ((List.finRange k).map fun i =>
      encodeFramedList ((List.finRange k).map fun j =>
        intMinBits (dbmDiffBits encM1 i.val j.val) (dbmDiffBits encM2 i.val j.val))))

theorem BitPoly.dbmInterBits {m : ℕ} (k : ℕ)
    {encM1 encM2 : (Fin m → List Bool) → List Bool} (h1 : BitPoly encM1) (h2 : BitPoly encM2) :
    BitPoly (fun v => BitPolyFearnleyDBM.dbmInterBits k (encM1 v) (encM2 v)) := by
  unfold BitPolyFearnleyDBM.dbmInterBits
  refine BitPoly.pack3 ?_ ?_ ?_
  · exact BitPoly.encodeFramedList_fin (fun (i : Fin k) v => _) fun i =>
      BitPoly.intMaxBits (BitPoly.dbmLoBits h1 i.val) (BitPoly.dbmLoBits h2 i.val)
  · exact BitPoly.encodeFramedList_fin (fun (i : Fin k) v => _) fun i =>
      BitPoly.intMinBits (BitPoly.dbmHiBits h1 i.val) (BitPoly.dbmHiBits h2 i.val)
  · exact BitPoly.encodeFramedList_fin (fun (i : Fin k) v => _) fun i =>
      BitPoly.encodeFramedList_fin (fun (j : Fin k) v => _) fun j =>
        BitPoly.intMinBits (BitPoly.dbmDiffBits h1 i.val j.val) (BitPoly.dbmDiffBits h2 i.val j.val)

theorem dbmInterBits_eq {k : ℕ} (M1 M2 : DBM k) :
    dbmInterBits k (encodeDBM M1) (encodeDBM M2) = encodeDBM (dbmInter M1 M2) := by
  unfold dbmInterBits dbmInter
  have h1 :
      encodeFramedList ((List.finRange k).map fun i =>
        intMaxBits (BitPolyFearnleyDBM.dbmLoBits (encodeDBM M1) i.val)
                   (BitPolyFearnleyDBM.dbmLoBits (encodeDBM M2) i.val)) =
      encodeFramedList ((List.finRange k).map fun i => encZ (max (M1.lo i) (M2.lo i))) := by
    apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    rw [dbmLoBits_eq M1 i, dbmLoBits_eq M2 i, intMaxBits_eq]
  have h2 :
      encodeFramedList ((List.finRange k).map fun i =>
        intMinBits (BitPolyFearnleyDBM.dbmHiBits (encodeDBM M1) i.val)
                   (BitPolyFearnleyDBM.dbmHiBits (encodeDBM M2) i.val)) =
      encodeFramedList ((List.finRange k).map fun i => encZ (min (M1.hi i) (M2.hi i))) := by
    apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    rw [dbmHiBits_eq M1 i, dbmHiBits_eq M2 i, intMinBits_eq]
  have h3 :
      encodeFramedList ((List.finRange k).map fun i =>
        encodeFramedList ((List.finRange k).map fun j =>
          intMinBits (BitPolyFearnleyDBM.dbmDiffBits (encodeDBM M1) i.val j.val)
                     (BitPolyFearnleyDBM.dbmDiffBits (encodeDBM M2) i.val j.val))) =
      encodeFramedList ((List.finRange k).map fun i =>
        encodeFramedList ((List.finRange k).map fun j => encZ (min (M1.diffHi i j) (M2.diffHi i j)))) := by
    apply congrArg encodeFramedList; apply List.map_congr_left; intro i _
    apply congrArg encodeFramedList; apply List.map_congr_left; intro j _
    rw [dbmDiffBits_eq M1 i j, dbmDiffBits_eq M2 i j, intMinBits_eq]
  change pack3 _ _ _ = pack3 _ _ _
  rw [h1, h2, h3]

/-! ## 3. BitPoly $(k+1)\times(k+1)$ Floyd–Warshall Closure & `DBM.isNonEmpty` -/

/-- Canonical encoding of an `n × n` `ℤ` matrix. -/
def encodeIntMat {n : ℕ} (D : Fin n → Fin n → ℤ) : List Bool :=
  encodeFramedList ((List.finRange n).map fun i =>
    encodeFramedList ((List.finRange n).map fun j => encZ (D i j)))

def intMatGetBits (encD : List Bool) (i j : ℕ) : List Bool :=
  framedNth (framedNth encD (unaryConst i)) (unaryConst j)

theorem intMatGetBits_eq {n : ℕ} (D : Fin n → Fin n → ℤ) (i j : Fin n) :
    intMatGetBits (encodeIntMat D) i.val j.val = encZ (D i j) := by
  unfold intMatGetBits encodeIntMat
  rw [framedNth_fin, framedNth_fin]

theorem BitPoly.intMatGetBits {m : ℕ} {encD : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) (i j : ℕ) :
    BitPoly (fun v => BitPolyFearnleyDBM.intMatGetBits (encD v) i j) :=
  BitPoly.framedNth (BitPoly.framedNth hD (BitPoly.unaryConst i)) (BitPoly.unaryConst j)

/-- Bit-level initial `(k+1) × (k+1)` difference matrix `dbmInitMatrix M`. -/
def dbmInitMatrixBits (k : ℕ) (encM : List Bool) : List Bool :=
  encodeFramedList ((List.finRange (k + 1)).map fun u =>
    encodeFramedList ((List.finRange (k + 1)).map fun v =>
      Fin.lastCases
        (Fin.lastCases (encZ 0) (fun j => intNegBits (dbmLoBits encM j.val)) v)
        (fun i => Fin.lastCases (dbmHiBits encM i.val)
          (fun j => if i = j then intMinBits (encZ 0) (dbmDiffBits encM i.val i.val)
                    else dbmDiffBits encM i.val j.val) v)
        u))

theorem BitPoly.dbmInitMatrixBits {m : ℕ} (k : ℕ) {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyDBM.dbmInitMatrixBits k (encM x)) := by
  refine BitPoly.encodeFramedList_fin (fun u x => _) fun u => ?_
  refine BitPoly.encodeFramedList_fin (fun v x => _) fun v => ?_
  refine Fin.lastCases ?_ (fun i => ?_) u
  · simp only [Fin.lastCases_last]
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp only [Fin.lastCases_last]; exact BitPoly.const _
    · simp only [Fin.lastCases_castSucc]; exact BitPoly.intNegBits (BitPoly.dbmLoBits hM j.val)
  · simp only [Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp only [Fin.lastCases_last]; exact BitPoly.dbmHiBits hM i.val
    · simp only [Fin.lastCases_castSucc]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact BitPoly.intMinBits (BitPoly.const _) (BitPoly.dbmDiffBits hM i.val i.val)
      · simp only [hij, ↓reduceIte]
        exact BitPoly.dbmDiffBits hM i.val j.val

theorem dbmInitMatrixBits_eq {k : ℕ} (M : DBM k) :
    dbmInitMatrixBits k (encodeDBM M) = encodeIntMat (dbmInitMatrix M) := by
  unfold dbmInitMatrixBits encodeIntMat dbmInitMatrix
  apply congrArg encodeFramedList; apply List.map_congr_left; intro u _
  apply congrArg encodeFramedList; apply List.map_congr_left; intro v _
  refine Fin.lastCases ?_ (fun i => ?_) u
  · simp only [Fin.lastCases_last]
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp only [Fin.lastCases_last]
    · simp only [Fin.lastCases_castSucc]
      rw [dbmLoBits_eq M j, intNegBits_eq]
  · simp only [Fin.lastCases_castSucc]
    refine Fin.lastCases ?_ (fun j => ?_) v
    · simp only [Fin.lastCases_last]; exact dbmHiBits_eq M i
    · simp only [Fin.lastCases_castSucc]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        rw [dbmDiffBits_eq M i i, intMinBits_eq]
      · simp only [hij, ↓reduceIte]; exact dbmDiffBits_eq M i j

/-- Single Floyd–Warshall relaxation step for pivot `p : Fin n`. -/
def fwStepBits (n : ℕ) (encD : List Bool) (p : Fin n) : List Bool :=
  encodeFramedList ((List.finRange n).map fun u =>
    encodeFramedList ((List.finRange n).map fun v =>
      intMinBits (intMatGetBits encD u.val v.val)
        (intAddBits (intMatGetBits encD u.val p.val) (intMatGetBits encD p.val v.val))))

theorem BitPoly.fwStepBits {m : ℕ} (n : ℕ) (p : Fin n)
    {encD : (Fin m → List Bool) → List Bool} (hD : BitPoly encD) :
    BitPoly (fun x => BitPolyFearnleyDBM.fwStepBits n (encD x) p) :=
  BitPoly.encodeFramedList_fin (fun _ _ => _) fun u =>
    BitPoly.encodeFramedList_fin (fun _ _ => _) fun v =>
      BitPoly.intMinBits (BitPoly.intMatGetBits hD u.val v.val)
        (BitPoly.intAddBits (BitPoly.intMatGetBits hD u.val p.val)
                            (BitPoly.intMatGetBits hD p.val v.val))

theorem fwStepBits_eq {n : ℕ} (D : Fin n → Fin n → ℤ) (p : Fin n) :
    fwStepBits n (encodeIntMat D) p = encodeIntMat (fwStep D p) := by
  unfold fwStepBits fwStep
  change encodeFramedList _ = encodeFramedList _
  apply congrArg encodeFramedList; apply List.map_congr_left; intro u _
  apply congrArg encodeFramedList; apply List.map_congr_left; intro v _
  rw [intMatGetBits_eq D u v, intMatGetBits_eq D u p, intMatGetBits_eq D p v,
      intAddBits_eq, intMinBits_eq]

/-- Full `n`-pivot Floyd–Warshall closure `fwClose`. -/
def fwCloseBits (n : ℕ) (encD : List Bool) : List Bool :=
  (List.finRange n).foldl (fwStepBits n) encD

theorem BitPoly.fwCloseBits {m : ℕ} (n : ℕ)
    {encD : (Fin m → List Bool) → List Bool} (hD : BitPoly encD) :
    BitPoly (fun x => BitPolyFearnleyDBM.fwCloseBits n (encD x)) := by
  have hfold : ∀ (ps : List (Fin n)) (init : (Fin m → List Bool) → List Bool),
      BitPoly init → BitPoly (fun x => ps.foldl (BitPolyFearnleyDBM.fwStepBits n) (init x)) := by
    intro ps
    induction ps with
    | nil => intro init hinit; exact hinit
    | cons p ps ih =>
      intro init hinit
      exact ih (fun x => BitPolyFearnleyDBM.fwStepBits n (init x) p) (BitPoly.fwStepBits n p hinit)
  exact hfold (List.finRange n) encD hD

theorem fwCloseBits_eq {n : ℕ} (D : Fin n → Fin n → ℤ) :
    fwCloseBits n (encodeIntMat D) = encodeIntMat (fwClose D) := by
  unfold fwCloseBits fwClose
  have hfold : ∀ (ps : List (Fin n)) (M : Fin n → Fin n → ℤ),
      ps.foldl (fwStepBits n) (encodeIntMat M) = encodeIntMat (ps.foldl fwStep M) := by
    intro ps
    induction ps with
    | nil => intro M; rfl
    | cons p ps ih =>
      intro M
      simp only [List.foldl_cons, fwStepBits_eq]
      exact ih (fwStep M p)
  exact hfold (List.finRange n) D

/-- Checks whether every diagonal entry of closed matrix `encD` is `≥ 0`. -/
def allDiagNonnegBits (n : ℕ) (encD : List Bool) : List Bool :=
  (List.finRange n).foldl (fun acc u =>
    boolAnd acc (intLeBits (encZ 0) (intMatGetBits encD u.val u.val))) [true]

theorem BitPoly.allDiagNonnegBits {m : ℕ} (n : ℕ) {encD : (Fin m → List Bool) → List Bool}
    (hD : BitPoly encD) :
    BitPoly (fun x => BitPolyFearnleyDBM.allDiagNonnegBits n (encD x)) := by
  have hfold : ∀ (l : List (Fin n)) (init : (Fin m → List Bool) → List Bool),
      BitPoly init →
      BitPoly (fun x => l.foldl (fun acc u =>
        boolAnd acc (intLeBits (encZ 0) (BitPolyFearnleyDBM.intMatGetBits (encD x) u.val u.val))) (init x)) := by
    intro l
    induction l with
    | nil => intro init hinit; exact hinit
    | cons u us ih =>
      intro init hinit
      exact ih _ (BitPoly.boolAnd hinit
        (BitPoly.intLeBits (BitPoly.const (encZ 0)) (BitPoly.intMatGetBits hD u.val u.val)))
  exact hfold (List.finRange n) (fun _ => [true]) (BitPoly.const [true])

/-- Complete `BitPoly` Floyd–Warshall non-emptiness test for `DBM k`. -/
def dbmIsNonEmptyBits (k : ℕ) (encM : List Bool) : List Bool :=
  allDiagNonnegBits (k + 1) (fwCloseBits (k + 1) (dbmInitMatrixBits k encM))

theorem BitPoly.dbmIsNonEmptyBits {m : ℕ} (k : ℕ) {encM : (Fin m → List Bool) → List Bool}
    (hM : BitPoly encM) :
    BitPoly (fun x => BitPolyFearnleyDBM.dbmIsNonEmptyBits k (encM x)) :=
  BitPoly.allDiagNonnegBits (k + 1)
    (BitPoly.fwCloseBits (k + 1) (BitPoly.dbmInitMatrixBits k hM))

theorem dbmIsNonEmptyBits_eq {k : ℕ} (M : DBM k) :
    dbmIsNonEmptyBits k (encodeDBM M) = if M.isNonEmpty then [true] else [] := by
  unfold dbmIsNonEmptyBits DBM.isNonEmpty allDiagNonnegBits
  rw [dbmInitMatrixBits_eq, fwCloseBits_eq]
  set D := fwClose (dbmInitMatrix M)
  have hfold : ∀ (l : List (Fin (k + 1))) (b : Bool),
      l.foldl (fun acc u =>
        boolAnd acc (intLeBits (encZ 0) (intMatGetBits (encodeIntMat D) u.val u.val)))
        (if b then [true] else []) =
      if (b && l.all fun u => decide (0 ≤ D u u)) then [true] else [] := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons u us ih =>
      intro b
      simp only [List.foldl_cons, List.all_cons]
      have hle : intLeBits (encZ 0) (intMatGetBits (encodeIntMat D) u.val u.val) =
          if (0 : ℤ) ≤ D u u then [true] else [] := by
        rw [intMatGetBits_eq D u u, intLeBits_eq]
      rw [hle]
      have hstep : boolAnd (if b then [true] else []) (if (0 : ℤ) ≤ D u u then [true] else []) =
          if (b && decide (0 ≤ D u u)) then [true] else [] := by
        cases b <;> by_cases h : (0 : ℤ) ≤ D u u <;> simp [boolAnd, h]
      rw [hstep, ih (b && decide (0 ≤ D u u))]
      cases b <;> by_cases h0 : (0 : ℤ) ≤ D u u <;> simp [h0]
  simpa using hfold (List.finRange (k + 1)) true

end BitPolyFearnleyDBM
end EntropyGames.TM2
