import EntropyGames.ExactAlgorithm
import EntropyGames.RatGame

namespace EntropyGames
set_option autoImplicit false
open scoped BigOperators

/-! ## 1. Prefix-Free Self-Delimiting Binary Encoding over `Bool`

Every natural number `k : ℕ` is encoded in base 2 using a 2-bit-per-bit prefix-free code:
- bit `0` ↦ `[false, false]`
- bit `1` ↦ `[false, true]`
- terminator ↦ `[true, true]`

This makes every codeword self-delimiting (`PrefixFree`) with length `≤ 2 * (Nat.log 2 k + 2)`,
i.e., genuinely logarithmic in the numeric value `k` (true binary encoding, not unary). -/

/-- Auxiliary binary digit encoder (LSB first, 2 bits per binary digit). -/
def encodeNatBits : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
    false :: ((n + 1) % 2 == 1) :: encodeNatBits ((n + 1) / 2)

/-- Prefix-free binary encoding of a natural number `k : ℕ` over `{false, true}`. -/
def encodeNat (k : ℕ) : List Bool :=
  encodeNatBits k ++ [true, true]

/-- Prefix-free binary decoder for `encodeNat`: returns `some (k, rest)` when the input starts
with a valid `encodeNat k` codeword followed by `rest`. -/
def decodeNat : List Bool → Option (ℕ × List Bool)
  | true :: true :: rest => some (0, rest)
  | false :: b :: rest =>
    match decodeNat rest with
    | some (m, tail) => some (2 * m + (if b then 1 else 0), tail)
    | none => none
  | _ => none

private lemma decodeNat_encodeNatBits_append (k : ℕ) (rest : List Bool) :
    decodeNat (encodeNatBits k ++ [true, true] ++ rest) = some (k, rest) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [encodeNatBits, decodeNat]
    | succ n =>
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      rw [encodeNatBits]
      simp only [List.cons_append, decodeNat]
      rw [ih ((n + 1) / 2) hlt]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      have hmod := Nat.div_add_mod (n + 1) 2
      have hlt2 := Nat.mod_lt (n + 1) (by norm_num : 0 < 2)
      by_cases h1 : (n + 1) % 2 = 1
      · simp [h1]; omega
      · have h0 : (n + 1) % 2 = 0 := by omega
        simp [h0]; omega

/-- Exact prefix-free decoding law for `encodeNat`. -/
theorem decodeNat_encodeNat_append (k : ℕ) (rest : List Bool) :
    decodeNat (encodeNat k ++ rest) = some (k, rest) := by
  simpa [encodeNat, List.append_assoc] using decodeNat_encodeNatBits_append k rest

/-- `encodeNat` is prefix-free: if `encodeNat a ++ r₁ = encodeNat b ++ r₂`, then `a = b ∧ r₁ = r₂`. -/
theorem encodeNat_prefix_free {a b : ℕ} {r₁ r₂ : List Bool}
    (h : encodeNat a ++ r₁ = encodeNat b ++ r₂) : a = b ∧ r₁ = r₂ := by
  have h1 := congrArg decodeNat h
  rw [decodeNat_encodeNat_append, decodeNat_encodeNat_append] at h1
  simpa using h1

/-- `encodeNat` is injective. -/
theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  exact (encodeNat_prefix_free (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Logarithmic bit-length bound for `encodeNatBits`: `(encodeNatBits k).length ≤ 2 * (Nat.log 2 k + 1)`. -/
theorem encodeNatBits_length_le (k : ℕ) :
    (encodeNatBits k).length ≤ 2 * (Nat.log 2 k + 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [encodeNatBits]
    | succ n =>
      have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
      rw [encodeNatBits]
      simp only [List.length_cons]
      have hih := ih ((n + 1) / 2) hlt
      by_cases h0 : (n + 1) / 2 = 0
      · rw [h0, encodeNatBits]; simp
      · have hlog : Nat.log 2 ((n + 1) / 2) + 1 = Nat.log 2 (n + 1) := by
          have hge2 : 2 ≤ n + 1 := by omega
          have hge1 : 1 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have := Nat.log_div_base 2 (n + 1)
          omega
        omega

/-- Logarithmic bit-length bound for `encodeNat`:
`(encodeNat k).length ≤ 2 * (Nat.log 2 k + 2)`. -/
theorem encodeNat_length_le (k : ℕ) :
    (encodeNat k).length ≤ 2 * (Nat.log 2 k + 2) := by
  unfold encodeNat
  simp only [List.length_append, List.length_cons, List.length_nil]
  have := encodeNatBits_length_le k
  omega

/-- Lower bound on `encodeNat` length: every codeword has at least 2 bits (the terminator). -/
theorem encodeNat_length_ge_two (k : ℕ) : 2 ≤ (encodeNat k).length := by
  unfold encodeNat
  simp

/-- Lower bound relating `Nat.log 2 k` to `(encodeNat k).length`. -/
theorem nat_log_le_encodeNat_length (k : ℕ) :
    Nat.log 2 k ≤ (encodeNat k).length := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [encodeNat, encodeNatBits]
    | succ n =>
      by_cases hge2 : 2 ≤ n + 1
      · have hlt : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by norm_num)
        have hih := ih ((n + 1) / 2) hlt
        have hlog : Nat.log 2 ((n + 1) / 2) + 1 = Nat.log 2 (n + 1) := by
          have hge1 : 1 ≤ Nat.log 2 (n + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
          have := Nat.log_div_base 2 (n + 1)
          omega
        unfold encodeNat at hih ⊢
        rw [encodeNatBits]
        simp only [List.cons_append, List.length_cons, List.length_append] at hih ⊢
        omega
      · have h1 : n + 1 = 1 := by omega
        rw [h1]; simp [encodeNat, encodeNatBits]

/-! ## 2. Prefix-Free Encodings for `ℤ`, `ℚ`, and `List α` -/

/-- Prefix-free binary encoding of an integer `z : ℤ` (sign bit + magnitude). -/
def encodeInt (z : ℤ) : List Bool :=
  (z < 0) :: encodeNat z.natAbs

/-- Prefix-free decoder for `encodeInt`. -/
def decodeInt : List Bool → Option (ℤ × List Bool)
  | neg :: rest =>
    match decodeNat rest with
    | some (m, tail) => some (if neg then -(m : ℤ) else (m : ℤ), tail)
    | none => none
  | [] => none

/-- Exact prefix-free decoding law for `encodeInt`. -/
theorem decodeInt_encodeInt_append (z : ℤ) (rest : List Bool) :
    decodeInt (encodeInt z ++ rest) = some (z, rest) := by
  unfold encodeInt
  simp only [List.cons_append, decodeInt, decodeNat_encodeNat_append]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  by_cases hz : z < 0
  · simp only [hz, decide_true, ↓reduceIte]; omega
  · push Not at hz
    simp only [not_lt.mpr hz, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- `encodeInt` is prefix-free. -/
theorem encodeInt_prefix_free {a b : ℤ} {r₁ r₂ : List Bool}
    (h : encodeInt a ++ r₁ = encodeInt b ++ r₂) : a = b ∧ r₁ = r₂ := by
  have h1 := congrArg decodeInt h
  rw [decodeInt_encodeInt_append, decodeInt_encodeInt_append] at h1
  simpa using h1

/-- `encodeInt` is injective. -/
theorem encodeInt_injective : Function.Injective encodeInt := fun a b h =>
  (encodeInt_prefix_free (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Prefix-free binary encoding of a rational number `q : ℚ` as `(num, den)`. -/
def encodeRat (q : ℚ) : List Bool :=
  encodeInt q.num ++ encodeNat q.den

/-- `encodeRat` is prefix-free. -/
theorem encodeRat_prefix_free {a b : ℚ} {r₁ r₂ : List Bool}
    (h : encodeRat a ++ r₁ = encodeRat b ++ r₂) : a = b ∧ r₁ = r₂ := by
  unfold encodeRat at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hnum, hrest⟩ := encodeInt_prefix_free h
  obtain ⟨hden, htail⟩ := encodeNat_prefix_free hrest
  exact ⟨Rat.ext hnum hden, htail⟩

/-- `encodeRat` is injective. -/
theorem encodeRat_injective : Function.Injective encodeRat := fun a b h =>
  (encodeRat_prefix_free (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Prefix-free binary encoding of a list `l : List α` given a prefix-free encoder `enc`. -/
def encodeList {α : Type*} (enc : α → List Bool) (l : List α) : List Bool :=
  encodeNat l.length ++ l.flatMap enc

/-- Prefix-free property for `encodeList` whenever `enc` is prefix-free. -/
theorem encodeList_prefix_free {α : Type*} {enc : α → List Bool}
    (hpf : ∀ {a b : α} {r₁ r₂ : List Bool}, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂)
    {l₁ l₂ : List α} {r₁ r₂ : List Bool}
    (h : encodeList enc l₁ ++ r₁ = encodeList enc l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  unfold encodeList at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hlen, hrest⟩ := encodeNat_prefix_free h
  suffices ∀ (xs ys : List α) (s₁ s₂ : List Bool),
      xs.length = ys.length → xs.flatMap enc ++ s₁ = ys.flatMap enc ++ s₂ → xs = ys ∧ s₁ = s₂ from
    this l₁ l₂ r₁ r₂ hlen hrest
  intro xs
  induction xs with
  | nil =>
    intro ys s₁ s₂ hlen hflat
    cases ys with
    | nil => simpa using hflat
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ys s₁ s₂ hlen hflat
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.flatMap_cons, List.append_assoc] at hflat
      obtain ⟨hxy, htail⟩ := hpf hflat
      obtain ⟨hxs, hs⟩ := ih ys s₁ s₂ (by simpa using hlen) htail
      exact ⟨by rw [hxy, hxs], hs⟩

/-- `encodeList` is injective whenever `enc` is prefix-free. -/
theorem encodeList_injective {α : Type*} {enc : α → List Bool}
    (hpf : ∀ {a b : α} {r₁ r₂ : List Bool}, enc a ++ r₁ = enc b ++ r₂ → a = b ∧ r₁ = r₂) :
    Function.Injective (encodeList enc) := fun a b h =>
  (encodeList_prefix_free hpf (r₁ := []) (r₂ := []) (by simpa using h)).1

/-- Length of `encodeList enc l` equals `(encodeNat l.length).length + ∑ x ∈ l, (enc x).length`. -/
theorem encodeList_length {α : Type*} (enc : α → List Bool) (l : List α) :
    (encodeList enc l).length = (encodeNat l.length).length + (l.map (fun x => (enc x).length)).sum := by
  unfold encodeList
  rw [List.length_append, List.length_flatMap]

/-! ## 3. Explicit Binary Encoding of Finite Entropy Games & Solutions -/

/-- Explicit self-delimiting binary encoding of a finite integer-weight entropy game
`G : Game (Fin n) (Fin m) (Fin r)`:
encodes `(n, m, r)`, the sorted successor lists `nextT i`, `nextP a`, and the weight matrix
`weight p j` in binary. -/
def encodeIntGame {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : List Bool :=
  let nextTLists : List (List ℕ) :=
    (List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val
  let nextPLists : List (List ℕ) :=
    (List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val
  let weightRows : List (List ℕ) :=
    (List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j
  encodeNat n ++ encodeNat m ++ encodeNat r ++
  encodeList (encodeList encodeNat) nextTLists ++
  encodeList (encodeList encodeNat) nextPLists ++
  encodeList (encodeList encodeNat) weightRows

/-- Explicit input bit-length of an integer-weight entropy game. -/
def explicitIntGameSize {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) : ℕ :=
  (encodeIntGame G).length

/-- Explicit self-delimiting binary encoding of a finite rational-weight entropy game
`G : RatGame (Fin n) (Fin m) (Fin r)`. -/
def encodeRatGame {n m r : ℕ} (G : RatGame (Fin n) (Fin m) (Fin r)) : List Bool :=
  let nextTLists : List (List ℕ) :=
    (List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val
  let nextPLists : List (List ℕ) :=
    (List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val
  let weightRows : List (List ℚ) :=
    (List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j
  encodeNat n ++ encodeNat m ++ encodeNat r ++
  encodeList (encodeList encodeNat) nextTLists ++
  encodeList (encodeList encodeNat) nextPLists ++
  encodeList (encodeList encodeRat) weightRows

/-- Explicit input bit-length of a rational-weight entropy game. -/
def explicitRatGameSize {n m r : ℕ} (G : RatGame (Fin n) (Fin m) (Fin r)) : ℕ :=
  (encodeRatGame G).length

/-- Explicit self-delimiting binary encoding of a complete game solution
`(despotPolicy, tribunePolicy, valuePolyCoeffs)` over `Bool`. -/
def encodeExactSolution {n m r : ℕ} {G : Game (Fin n) (Fin m) (Fin r)}
    (sol : ExactGameSolution G) : List Bool :=
  let sList : List ℕ := (List.finRange n).map fun i => (sol.despotPolicy.val i).val
  let tList : List ℕ := (List.finRange m).map fun a => (sol.tribunePolicy.val a).val
  let pLists : List (List ℤ) := (List.finRange n).map fun i => sol.valuePolyCoeffs i
  encodeList encodeNat sList ++ encodeList encodeNat tList ++ encodeList (encodeList encodeInt) pLists

/-- Legacy two-bit alternative to the machine code in `TM2.BitPolyThreshold.encodeOrdering` (`<`, `=`, `>`). -/
def encodeOrderingPair : Ordering → List Bool
  | Ordering.lt => [false, false]
  | Ordering.eq => [false, true]
  | Ordering.gt => [true, false]

/-- `encodeIntGame` is injective on games of the same dimensions `(n, m, r)`. -/
theorem encodeIntGame_injective {n m r : ℕ} :
    Function.Injective (encodeIntGame (n := n) (m := m) (r := r)) := by
  intro G₁ G₂ h
  unfold encodeIntGame at h
  simp only [List.append_assoc] at h
  have h1 := (encodeNat_prefix_free h).2
  have h2 := (encodeNat_prefix_free h1).2
  have h3 := (encodeNat_prefix_free h2).2
  have hpfL : ∀ {a b : List ℕ} {r₁ r₂ : List Bool},
      encodeList encodeNat a ++ r₁ = encodeList encodeNat b ++ r₂ → a = b ∧ r₁ = r₂ :=
    fun h => encodeList_prefix_free encodeNat_prefix_free h
  obtain ⟨hT, h4⟩ := encodeList_prefix_free hpfL h3
  obtain ⟨hP, h5⟩ := encodeList_prefix_free hpfL h4
  obtain ⟨hW, _⟩ := encodeList_prefix_free hpfL (r₁ := []) (r₂ := []) (by simpa using h5)
  cases G₁ with | mk nT1 nP1 w1 hT1 hP1 hw1 =>
  cases G₂ with | mk nT2 nP2 w2 hT2 hP2 hw2 =>
  have heqT : nT1 = nT2 := by
    funext i
    have hi : ((nT1 i).sort (· ≤ ·)).map Fin.val = ((nT2 i).sort (· ≤ ·)).map Fin.val := by
      have hget := congrArg (fun l => l[i.val]?) hT
      simpa using hget
    ext a
    have hmem : a.val ∈ ((nT1 i).sort (· ≤ ·)).map Fin.val ↔ a.val ∈ ((nT2 i).sort (· ≤ ·)).map Fin.val := by
      rw [hi]
    simp only [List.mem_map, Finset.mem_sort] at hmem
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := hmem.mp ⟨a, ha, rfl⟩
      have : b = a := Fin.ext hba
      rwa [← this]
    · intro ha
      obtain ⟨b, hb, hba⟩ := hmem.mpr ⟨a, ha, rfl⟩
      have : b = a := Fin.ext hba
      rwa [← this]
  have heqP : nP1 = nP2 := by
    funext a
    have ha : ((nP1 a).sort (· ≤ ·)).map Fin.val = ((nP2 a).sort (· ≤ ·)).map Fin.val := by
      have hget := congrArg (fun l => l[a.val]?) hP
      simpa using hget
    ext p
    have hmem : p.val ∈ ((nP1 a).sort (· ≤ ·)).map Fin.val ↔ p.val ∈ ((nP2 a).sort (· ≤ ·)).map Fin.val := by
      rw [ha]
    simp only [List.mem_map, Finset.mem_sort] at hmem
    constructor
    · intro hp
      obtain ⟨q, hq, hqp⟩ := hmem.mp ⟨p, hp, rfl⟩
      have : q = p := Fin.ext hqp
      rwa [← this]
    · intro hp
      obtain ⟨q, hq, hqp⟩ := hmem.mpr ⟨p, hp, rfl⟩
      have : q = p := Fin.ext hqp
      rwa [← this]
  have heqW : w1 = w2 := by
    funext p j
    have hp : (List.finRange n).map (fun j => w1 p j) = (List.finRange n).map (fun j => w2 p j) := by
      have hget := congrArg (fun l => l[p.val]?) hW
      simpa using hget
    have hj := congrArg (fun l => l[j.val]?) hp
    simpa using hj
  subst heqT heqP heqW
  rfl

/-- `encodeExactSolution` is injective. -/
theorem encodeExactSolution_injective {n m r : ℕ} {G : Game (Fin n) (Fin m) (Fin r)} :
    Function.Injective (encodeExactSolution (G := G)) := by
  intro sol₁ sol₂ h
  unfold encodeExactSolution at h
  simp only [List.append_assoc] at h
  have hpfZ : ∀ {a b : List ℤ} {r₁ r₂ : List Bool},
      encodeList encodeInt a ++ r₁ = encodeList encodeInt b ++ r₂ → a = b ∧ r₁ = r₂ :=
    fun h => encodeList_prefix_free encodeInt_prefix_free h
  obtain ⟨hs, h1⟩ := encodeList_prefix_free encodeNat_prefix_free h
  obtain ⟨ht, h2⟩ := encodeList_prefix_free encodeNat_prefix_free h1
  obtain ⟨hp, _⟩ := encodeList_prefix_free hpfZ (r₁ := []) (r₂ := []) (by simpa using h2)
  cases sol₁ with | mk s1 t1 p1 =>
  cases sol₂ with | mk s2 t2 p2 =>
  have hsEq : s1 = s2 := by
    apply Subtype.ext; funext i
    have hi := congrArg (fun l => l[i.val]?) hs
    exact Fin.ext (by simpa using hi)
  have htEq : t1 = t2 := by
    apply Subtype.ext; funext a
    have ha := congrArg (fun l => l[a.val]?) ht
    exact Fin.ext (by simpa using ha)
  have hpEq : p1 = p2 := by
    funext i
    have hi := congrArg (fun l => l[i.val]?) hp
    simpa using hi
  subst hsEq htEq hpEq
  rfl

/-! ## 4. Input Size Lower Bounds (Dimensions & Weight Bit-Widths) -/

private lemma sum_ge_length_mul {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, c ≤ f x) : l.length * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

/-- The explicit binary encoding size `explicitIntGameSize G` dominates `n`, `m`, `r`,
and the bit-length `Nat.log 2 (G.weight p j)` of every weight entry. -/
theorem explicitIntGameSize_dominates {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) :
    n ≤ explicitIntGameSize G ∧
    m ≤ explicitIntGameSize G ∧
    r ≤ explicitIntGameSize G ∧
    (∀ p j, Nat.log 2 (G.weight p j) ≤ explicitIntGameSize G) := by
  unfold explicitIntGameSize encodeIntGame
  simp only [List.length_append]
  set L1 := encodeList (encodeList encodeNat) ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val)
  set L2 := encodeList (encodeList encodeNat) ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val)
  set L3 := encodeList (encodeList encodeNat) ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j)
  have hL1 : n ≤ L1.length := by
    rw [encodeList_length]
    have hge : n * 2 ≤ (((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val).map
        (fun x => (encodeList encodeNat x).length)).sum := by
      have := sum_ge_length_mul ((List.finRange n).map fun i => ((G.nextT i).sort (· ≤ ·)).map Fin.val)
        (fun x => (encodeList encodeNat x).length) 2 (fun x _ => by
          rw [encodeList_length]; have := encodeNat_length_ge_two x.length; omega)
      simpa using this
    omega
  have hL2 : m ≤ L2.length := by
    rw [encodeList_length]
    have hge : m * 2 ≤ (((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val).map
        (fun x => (encodeList encodeNat x).length)).sum := by
      have := sum_ge_length_mul ((List.finRange m).map fun a => ((G.nextP a).sort (· ≤ ·)).map Fin.val)
        (fun x => (encodeList encodeNat x).length) 2 (fun x _ => by
          rw [encodeList_length]; have := encodeNat_length_ge_two x.length; omega)
      simpa using this
    omega
  have hL3 : r ≤ L3.length := by
    rw [encodeList_length]
    have hge : r * 2 ≤ (((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j).map
        (fun x => (encodeList encodeNat x).length)).sum := by
      have := sum_ge_length_mul ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j)
        (fun x => (encodeList encodeNat x).length) 2 (fun x _ => by
          rw [encodeList_length]; have := encodeNat_length_ge_two x.length; omega)
      simpa using this
    omega
  refine ⟨by omega, by omega, by omega, fun p j => ?_⟩
  have hmem_row : ((List.finRange n).map fun j => G.weight p j) ∈
      ((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j) :=
    List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩
  have hmem_entry : G.weight p j ∈ (List.finRange n).map (fun j => G.weight p j) :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have hle_row : (encodeNat (G.weight p j)).length ≤
      (encodeList encodeNat ((List.finRange n).map fun j => G.weight p j)).length := by
    rw [encodeList_length]
    have hle_sum : (encodeNat (G.weight p j)).length ≤
        (((List.finRange n).map fun j => G.weight p j).map (fun x => (encodeNat x).length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨G.weight p j, hmem_entry, rfl⟩)
    omega
  have hle_L3 : (encodeList encodeNat ((List.finRange n).map fun j => G.weight p j)).length ≤ L3.length := by
    have hL3_len : L3.length =
        (encodeNat (((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j).length)).length +
        (((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j).map
          (fun x => (encodeList encodeNat x).length)).sum :=
      encodeList_length (encodeList encodeNat) _
    have hle_sum : (encodeList encodeNat ((List.finRange n).map fun j => G.weight p j)).length ≤
        (((List.finRange r).map fun p => (List.finRange n).map fun j => G.weight p j).map
          (fun x => (encodeList encodeNat x).length)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem_row, rfl⟩)
    omega
  have hlog := nat_log_le_encodeNat_length (G.weight p j)
  omega

/-- Row-sum bit-width bound: for any game `G`, every row sum `∑ j, G.weight p j` is at most
`2 ^ (2 * explicitIntGameSize G + 1)`. -/
theorem rowSum_le_two_pow_explicitSize {n m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (p : Fin r) :
    ∑ j : Fin n, G.weight p j ≤ 2 ^ (2 * explicitIntGameSize G + 1) := by
  have hdom := explicitIntGameSize_dominates G
  have hentry : ∀ j : Fin n, G.weight p j < 2 ^ (explicitIntGameSize G + 1) := fun j => by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (G.weight p j)
    have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_succ (hdom.2.2.2 p j))
    exact lt_of_lt_of_le h1 h2
  have hsum : ∑ j : Fin n, G.weight p j ≤ n * 2 ^ (explicitIntGameSize G + 1) := by
    calc ∑ j : Fin n, G.weight p j
        ≤ ∑ _j : Fin n, 2 ^ (explicitIntGameSize G + 1) :=
          Finset.sum_le_sum fun j _ => le_of_lt (hentry j)
      _ = n * 2 ^ (explicitIntGameSize G + 1) := by simp
  have hn_pow : n ≤ 2 ^ explicitIntGameSize G := by
    have h1 : n ≤ explicitIntGameSize G := hdom.1
    have h2 : explicitIntGameSize G ≤ 2 ^ explicitIntGameSize G := by
      clear h1 hsum hentry hdom
      induction explicitIntGameSize G with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 2 (by norm_num); omega
    exact h1.trans h2
  calc ∑ j : Fin n, G.weight p j
      ≤ n * 2 ^ (explicitIntGameSize G + 1) := hsum
    _ ≤ 2 ^ explicitIntGameSize G * 2 ^ (explicitIntGameSize G + 1) :=
        Nat.mul_le_mul_right _ hn_pow
    _ = 2 ^ (2 * explicitIntGameSize G + 1) := by
        rw [← pow_add]; congr 1; omega

end EntropyGames
