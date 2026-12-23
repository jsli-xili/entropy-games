/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitPolyCompiler
import Mathlib.Tactic.DeriveFintype

/-! # Closure properties of clean bitstring machines

Pairing, projections and iteration are implemented by stack operations
and composed with polynomial time bounds.
-/
namespace EntropyGames.TM2

namespace BitStackTM

open BitPolyAlgebra

private theorem runN_chain {K Λ σ : Type} [DecidableEq K] (M : Λ → Stmt K Λ σ)
    {a b : ℕ} {c₁ c₂ c₃ : Cfg K Λ σ}
    (h1 : runN M a c₁ = c₂) (h2 : runN M b c₂ = c₃) :
    runN M (a + b) c₁ = c₃ := by
  rw [runN_add, h1, h2]

private def setOptBit (_ : OptBit) (o : Option Bool) : OptBit := o
private def isSomeBit : OptBit → Bool | none => false | some _ => true
private def getOptBit : OptBit → Bool | none => false | some b => b

/-! ## Additional linear-time stack gadgets -/

/-- Pop `src`, pushing each bit onto `dst` and `true` onto `cnt`. -/
def revMoveCountStmt {K Λ σ : Type} (src dst cnt : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool) : Stmt K Λ σ :=
  .pop src setOpt
    (.branch isSome
      (.push dst getBit (.push cnt (fun _ => true) (.goto fun _ => self)))
      (.goto fun _ => next))

theorem revMoveCount_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (src dst cnt : K)
    (hne1 : src ≠ dst) (hne2 : src ≠ cnt) (hne12 : dst ≠ cnt)
    (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool)
    (hnone : ∀ v, isSome (setOpt v none) = false)
    (hsome : ∀ v b, isSome (setOpt v (some b)) = true)
    (hbit : ∀ v b, getBit (setOpt v (some b)) = b)
    (hM : M self = revMoveCountStmt src dst cnt self next setOpt isSome getBit)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((S src).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v',
        Function.update
          (Function.update (Function.update S src []) dst ((S src).reverse ++ S dst))
          cnt (List.replicate (S src).length true ++ S cnt)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some, hM]
    simp only [revMoveCountStmt, stepAux, hxs, List.head?_nil, List.tail_nil, hnone,
      Bool.false_eq_true, ↓reduceIte, runN_zero, List.reverse_nil, List.nil_append,
      List.replicate_zero]
    congr 1
    funext k
    by_cases h2 : k = cnt
    · subst h2; simp [Function.update_of_ne hne2.symm]
    · by_cases h1 : k = dst
      · subst h1; simp [Function.update_of_ne h2, Function.update_of_ne hne1.symm]
      · by_cases hs : k = src
        · subst hs; simp [Function.update_of_ne h2, Function.update_of_ne h1]
        · simp [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne hs]
  | cons b bs ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some, hM]
    simp only [revMoveCountStmt, stepAux, hxs, List.head?_cons, List.tail_cons, hsome,
      ↓reduceIte, hbit]
    let S₁ := Function.update S src bs
    let S₂ := Function.update S₁ dst (b :: S₁ dst)
    let S₃ := Function.update S₂ cnt (true :: S₂ cnt)
    have hsrc' : S₃ src = bs := by
      simp [S₃, S₂, S₁, Function.update_of_ne hne2, Function.update_of_ne hne1]
    obtain ⟨v', hv'⟩ := ih (setOpt v (some b)) S₃ hsrc'
    refine ⟨v', ?_⟩
    rw [hv']
    congr 1
    funext k
    by_cases h2 : k = cnt
    · subst h2
      have hrep : List.replicate bs.length true ++ true :: S k =
          List.replicate (bs.length + 1) true ++ S k := by
        rw [List.replicate_succ']
        simp [List.append_assoc]
      simp [S₃, S₂, S₁, Function.update_of_ne hne2.symm, Function.update_of_ne hne12.symm, hrep]
    · by_cases h1 : k = dst
      · subst h1
        simp [S₃, S₂, S₁, Function.update_of_ne h2, Function.update_of_ne hne1.symm,
          List.reverse_cons, List.append_assoc]
      · by_cases hs : k = src
        · subst hs; simp [Function.update_of_ne h2, Function.update_of_ne h1]
        · simp [S₃, S₂, S₁, Function.update_of_ne h2, Function.update_of_ne h1,
            Function.update_of_ne hs]

/-- Pop leading `true` bits from `src` onto `cnt`, consuming the terminating
`false` (or stopping on empty `src`). -/
def readLeadTruesStmt {K Λ σ : Type} (src cnt : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isTrue : σ → Bool) : Stmt K Λ σ :=
  .pop src setOpt
    (.branch isTrue
      (.push cnt (fun _ => true) (.goto fun _ => self))
      (.goto fun _ => next))

theorem readLeadTrues_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (src cnt : K) (hne : src ≠ cnt) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isTrue : σ → Bool)
    (hnone : ∀ v, isTrue (setOpt v none) = false)
    (hfalse : ∀ v, isTrue (setOpt v (some false)) = false)
    (htrue : ∀ v, isTrue (setOpt v (some true)) = true)
    (hM : M self = readLeadTruesStmt src cnt self next setOpt isTrue)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((leadingTrues (S src)).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v',
        Function.update
          (Function.update S src ((S src).drop ((leadingTrues (S src)).length + 1)))
          cnt (List.replicate (leadingTrues (S src)).length true ++ S cnt)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    simp only [leadingTrues, List.length_nil, zero_add]
    rw [runN_step_some, hM]
    simp only [readLeadTruesStmt, stepAux, hxs, List.head?_nil, List.tail_nil, hnone,
      Bool.false_eq_true, ↓reduceIte, runN_zero, List.drop_nil, List.replicate_zero,
      List.nil_append]
    congr 1
    funext k
    by_cases h1 : k = cnt
    · subst h1; simp [Function.update_of_ne hne.symm]
    · by_cases hs : k = src
      · subst hs; simp [Function.update_of_ne h1]
      · simp [Function.update_of_ne h1, Function.update_of_ne hs]
  | cons b bs ih =>
    cases b with
    | false =>
      refine ⟨setOpt v (some false), ?_⟩
      simp only [leadingTrues, List.length_nil, zero_add]
      rw [runN_step_some, hM]
      simp only [readLeadTruesStmt, stepAux, hxs, List.head?_cons, List.tail_cons, hfalse,
        Bool.false_eq_true, ↓reduceIte, runN_zero, List.drop_succ_cons, List.drop_zero,
        List.replicate_zero, List.nil_append]
      congr 1
      funext k
      by_cases h1 : k = cnt
      · subst h1; simp [Function.update_of_ne hne.symm]
      · by_cases hs : k = src
        · subst hs; simp [Function.update_of_ne h1]
        · simp [Function.update_of_ne h1, Function.update_of_ne hs]
    | true =>
      rw [leadingTrues, List.length_cons, Nat.succ_add, runN_step_some, hM]
      simp only [readLeadTruesStmt, stepAux, hxs, List.head?_cons, List.tail_cons, htrue,
        ↓reduceIte]
      let S₁ := Function.update S src bs
      let S₂ := Function.update S₁ cnt (true :: S₁ cnt)
      have hsrc' : S₂ src = bs := by simp [S₂, S₁, Function.update_of_ne hne]
      obtain ⟨v', hv'⟩ := ih (setOpt v (some true)) S₂ hsrc'
      refine ⟨v', ?_⟩
      rw [hv']
      congr 1
      funext k
      by_cases h1 : k = cnt
      · subst h1
        have hrep : List.replicate (leadingTrues bs).length true ++ true :: S k =
            List.replicate ((leadingTrues bs).length + 1) true ++ S k := by
          rw [List.replicate_succ']
          simp [List.append_assoc]
        simp [S₂, S₁, Function.update_of_ne hne.symm, hrep]
      · by_cases hs : k = src
        · subst hs
          simp [Function.update_of_ne h1]
        · simp [S₂, S₁, Function.update_of_ne h1, Function.update_of_ne hs]

/-- Pop `cnt.length` bits from `src` (when available) and push them reversed onto `dst`. -/
def takeByCntStmt {K Λ σ : Type} (cnt src dst : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool) : Stmt K Λ σ :=
  .pop cnt setOpt
    (.branch isSome
      (.pop src setOpt
        (.branch isSome
          (.push dst getBit (.goto fun _ => self))
          (.goto fun _ => self)))
      (.goto fun _ => next))

theorem takeByCnt_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (cnt src dst : K)
    (hne1 : cnt ≠ src) (hne2 : cnt ≠ dst) (hne12 : src ≠ dst)
    (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool)
    (hnone : ∀ v, isSome (setOpt v none) = false)
    (hsome : ∀ v b, isSome (setOpt v (some b)) = true)
    (hbit : ∀ v b, getBit (setOpt v (some b)) = b)
    (hM : M self = takeByCntStmt cnt src dst self next setOpt isSome getBit)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((S cnt).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v',
        Function.update
          (Function.update (Function.update S cnt []) src ((S src).drop (S cnt).length))
          dst (((S src).take (S cnt).length).reverse ++ S dst)⟩ := by
  generalize hcs : S cnt = cs
  induction cs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some, hM]
    simp only [takeByCntStmt, stepAux, hcs, List.head?_nil, List.tail_nil, hnone,
      Bool.false_eq_true, ↓reduceIte, runN_zero, List.drop_zero, List.take_zero,
      List.reverse_nil, List.nil_append]
    congr 1
    funext k
    by_cases h2 : k = dst
    · subst h2; simp [Function.update_of_ne hne2.symm]
    · by_cases h1 : k = src
      · subst h1; simp [Function.update_of_ne h2, Function.update_of_ne hne1.symm]
      · by_cases hc : k = cnt
        · subst hc; simp [Function.update_of_ne h2, Function.update_of_ne h1]
        · simp [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne hc]
  | cons c cs ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some, hM]
    simp only [takeByCntStmt, stepAux, hcs, List.head?_cons, List.tail_cons, hsome, ↓reduceIte]
    cases hsrc : S src with
    | nil =>
      let S₁ := Function.update S cnt cs
      have hsrc1 : S₁ src = [] := by simp [S₁, Function.update_of_ne hne1.symm, hsrc]
      rw [show Function.update S cnt cs src = [] from hsrc1]
      simp only [List.head?_nil, List.tail_nil, hnone, Bool.false_eq_true, ↓reduceIte]
      let S₂ := Function.update S₁ src []
      have hcnt2 : S₂ cnt = cs := by simp [S₂, S₁, Function.update_of_ne hne1]
      obtain ⟨v', hv'⟩ := ih (setOpt (setOpt v (some c)) none) S₂ hcnt2
      refine ⟨v', ?_⟩
      rw [hv']
      congr 1
      funext k
      by_cases h2 : k = dst
      · subst h2
        simp [S₂, S₁, Function.update_of_ne hne12.symm, Function.update_of_ne hne2.symm]
      · by_cases h1 : k = src
        · subst h1; simp [S₂, Function.update_of_ne h2]
        · by_cases hc : k = cnt
          · subst hc; simp [Function.update_of_ne h2, Function.update_of_ne h1]
          · simp [S₂, S₁, Function.update_of_ne h2, Function.update_of_ne h1,
              Function.update_of_ne hc]
    | cons b bs =>
      let S₁ := Function.update S cnt cs
      have hsrc1 : S₁ src = b :: bs := by simp [S₁, Function.update_of_ne hne1.symm, hsrc]
      rw [show Function.update S cnt cs src = b :: bs from hsrc1]
      simp only [List.head?_cons, List.tail_cons, hsome, ↓reduceIte, hbit]
      let S₂ := Function.update S₁ src bs
      let S₃ := Function.update S₂ dst (b :: S₂ dst)
      have hcnt3 : S₃ cnt = cs := by
        simp [S₃, S₂, S₁, Function.update_of_ne hne2, Function.update_of_ne hne1]
      obtain ⟨v', hv'⟩ := ih (setOpt (setOpt v (some c)) (some b)) S₃ hcnt3
      refine ⟨v', ?_⟩
      rw [hv']
      congr 1
      funext k
      by_cases h2 : k = dst
      · subst h2
        have ht : ((b :: bs).take (cs.length + 1)).reverse = (bs.take cs.length).reverse ++ [b] := by
          simp [List.reverse_cons]
        simp [S₃, S₂, S₁, Function.update_of_ne hne12, Function.update_of_ne hne12.symm,
          Function.update_of_ne hne2.symm, List.append_assoc]
      · by_cases h1 : k = src
        · subst h1
          have hd : (b :: bs).drop (cs.length + 1) = bs.drop cs.length := rfl
          simp [S₃, S₂, Function.update_of_ne h2, hd]
        · by_cases hc : k = cnt
          · subst hc; simp [Function.update_of_ne h2, Function.update_of_ne h1]
          · simp [S₃, S₂, S₁, Function.update_of_ne h2, Function.update_of_ne h1,
              Function.update_of_ne hc]

/-! ## `CleanPolyTM.unpackFst` and `CleanPolyTM.unpackSnd` -/

private def isTrueBit : OptBit → Bool | some true => true | _ => false

private theorem leadingTrues_length_le (xs : List Bool) : (leadingTrues xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [leadingTrues]
  | cons b bs ih => cases b <;> (simp [leadingTrues]; try omega)

theorem CleanPolyTM.unpackFst : CleanPolyTM unpackFst := by
  let M : BitStackMachine :=
    { K := Fin 4
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 5
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => readLeadTruesStmt 0 3 0 1 setOptBit isTrueBit
        | 1 => takeByCntStmt 3 0 2 1 2 setOptBit isSomeBit getOptBit
        | 2 => drainStmt 0 2 3 setOptBit isSomeBit
        | 3 => revMoveStmt 2 1 3 4 setOptBit isSomeBit getOptBit
        | 4 => .halt }
  refine ⟨M, 5, 1, fun x => ?_⟩
  let len := (leadingTrues x).length
  let S₀ : Fin 4 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := readLeadTrues_runN M.prog 0 3 (by decide) 0 1 setOptBit isTrueBit
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl none S₀
  have hS0 : S₀ 0 = x := by simp [S₀]
  rw [hS0] at h1
  obtain ⟨v1, hv1⟩ := h1
  let S₁ := Function.update (Function.update S₀ 0 (x.drop (len + 1))) 3
    (List.replicate len true ++ S₀ 3)
  have h2 := takeByCnt_runN M.prog 3 0 2 (by decide) (by decide) (by decide) 1 2
    setOptBit isSomeBit getOptBit (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  have hS1_3 : (S₁ 3).length = len := by simp [S₁, S₀]
  rw [hS1_3] at h2
  obtain ⟨v2, hv2⟩ := h2
  let S₂ := Function.update
    (Function.update (Function.update S₁ 3 []) 0 ((S₁ 0).drop len))
    2 (((S₁ 0).take len).reverse ++ S₁ 2)
  have h3 := drain_runN M.prog 0 2 3 setOptBit isSomeBit
    (fun _ => rfl) (fun _ _ => rfl) rfl v2 S₂
  obtain ⟨v3, hv3⟩ := h3
  let S₃ := Function.update S₂ 0 []
  have h4 := revMove_runN M.prog 2 1 (by decide) 3 4 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v3 S₃
  obtain ⟨v4, hv4⟩ := h4
  let T := (len + 1) + (len + 1) + ((S₂ 0).length + 1) + ((S₃ 2).length + 1) + 1
  have hTle : T ≤ 5 * (x.length + 1) ^ 1 := by
    have hlt := leadingTrues_length_le x
    have hs2 : (S₂ 0).length ≤ x.length := by
      simp only [S₂, S₁, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        List.length_drop]
      omega
    have hs3 : (S₃ 2).length ≤ x.length := by
      simp only [S₃, S₂, S₁, S₀, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_self, Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
        List.append_nil, List.length_reverse, List.length_take]
      omega
    dsimp [T, len]
    simp only [pow_one]
    omega
  refine ⟨T, hTle, ?_⟩
  have hrun_all : runN M.prog T (initCfg M x) =
      ⟨none, v4, Function.update (Function.update S₃ 2 []) 1 ((S₃ 2).reverse ++ S₃ 1)⟩ :=
    runN_chain M.prog
      (runN_chain M.prog
        (runN_chain M.prog
          (runN_chain M.prog hv1 hv2) hv3) hv4) rfl
  rw [hrun_all]
  refine ⟨rfl, ?_, ?_⟩
  · change Function.update (Function.update S₃ 2 []) 1 ((S₃ 2).reverse ++ S₃ 1) 1 = BitPolyAlgebra.unpackFst x
    simp [S₃, S₂, S₁, S₀, BitPolyAlgebra.unpackFst, len]
  · intro k hk
    fin_cases k
    · simp [S₃, S₂, S₁, S₀, Function.update]; intro h; cases h
    · exact absurd rfl hk
    · simp [S₃, S₂, S₁, S₀, Function.update]; intro h; cases h
    · simp [S₃, S₂, S₁, S₀, Function.update]; intro h; cases h

theorem CleanPolyTM.unpackSnd : CleanPolyTM unpackSnd := by
  let M : BitStackMachine :=
    { K := Fin 4
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 6
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => readLeadTruesStmt 0 3 0 1 setOptBit isTrueBit
        | 1 => takeByCntStmt 3 0 2 1 2 setOptBit isSomeBit getOptBit
        | 2 => drainStmt 2 2 3 setOptBit isSomeBit
        | 3 => revMoveStmt 0 2 3 4 setOptBit isSomeBit getOptBit
        | 4 => revMoveStmt 2 1 4 5 setOptBit isSomeBit getOptBit
        | 5 => .halt }
  refine ⟨M, 6, 1, fun x => ?_⟩
  let len := (leadingTrues x).length
  let S₀ : Fin 4 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := readLeadTrues_runN M.prog 0 3 (by decide) 0 1 setOptBit isTrueBit
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl none S₀
  have hS0 : S₀ 0 = x := by simp [S₀]
  rw [hS0] at h1
  obtain ⟨v1, hv1⟩ := h1
  let S₁ := Function.update (Function.update S₀ 0 (x.drop (len + 1))) 3
    (List.replicate len true ++ S₀ 3)
  have h2 := takeByCnt_runN M.prog 3 0 2 (by decide) (by decide) (by decide) 1 2
    setOptBit isSomeBit getOptBit (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  have hS1_3 : (S₁ 3).length = len := by simp [S₁, S₀]
  rw [hS1_3] at h2
  obtain ⟨v2, hv2⟩ := h2
  let S₂ := Function.update
    (Function.update (Function.update S₁ 3 []) 0 ((S₁ 0).drop len))
    2 (((S₁ 0).take len).reverse ++ S₁ 2)
  have h3 := drain_runN M.prog 2 2 3 setOptBit isSomeBit
    (fun _ => rfl) (fun _ _ => rfl) rfl v2 S₂
  obtain ⟨v3, hv3⟩ := h3
  let S₃ := Function.update S₂ 2 []
  have h4 := revMove_runN M.prog 0 2 (by decide) 3 4 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v3 S₃
  obtain ⟨v4, hv4⟩ := h4
  let S₄ := Function.update (Function.update S₃ 0 []) 2 ((S₃ 0).reverse ++ S₃ 2)
  have h5 := revMove_runN M.prog 2 1 (by decide) 4 5 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v4 S₄
  obtain ⟨v5, hv5⟩ := h5
  let T := (len + 1) + (len + 1) + ((S₂ 2).length + 1) + ((S₃ 0).length + 1) + ((S₄ 2).length + 1) + 1
  have hTle : T ≤ 6 * (x.length + 1) ^ 1 := by
    have hlt := leadingTrues_length_le x
    have hs2 : (S₂ 2).length ≤ x.length := by
      simp only [S₂, S₁, S₀, Function.update_self,
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),
        List.append_nil, List.length_reverse, List.length_take]
      omega
    have hs3 : (S₃ 0).length ≤ x.length := by
      simp only [S₃, S₂, S₁, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
        Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
        List.length_drop]
      omega
    have hs4 : (S₄ 2).length ≤ x.length := by
      simp only [S₄, S₃, Function.update_self,
        List.append_nil, List.length_reverse]
      exact hs3
    dsimp [T, len]
    simp only [pow_one]
    omega
  refine ⟨T, hTle, ?_⟩
  have hrun_all : runN M.prog T (initCfg M x) =
      ⟨none, v5, Function.update (Function.update S₄ 2 []) 1 ((S₄ 2).reverse ++ S₄ 1)⟩ :=
    runN_chain M.prog
      (runN_chain M.prog
        (runN_chain M.prog
          (runN_chain M.prog
            (runN_chain M.prog hv1 hv2) hv3) hv4) hv5) rfl
  rw [hrun_all]
  refine ⟨rfl, ?_, ?_⟩
  · change Function.update (Function.update S₄ 2 []) 1 ((S₄ 2).reverse ++ S₄ 1) 1 = BitPolyAlgebra.unpackSnd x
    simp [S₄, S₃, S₂, S₁, S₀, BitPolyAlgebra.unpackSnd, len]
  · intro k hk
    fin_cases k
    · simp [S₄, S₃, S₂, S₁, S₀, Function.update]; intro h; cases h
    · exact absurd rfl hk
    · simp [S₄, S₃, S₂, S₁, S₀, Function.update]; intro h; cases h
    · simp [S₄, S₃, S₂, S₁, S₀, Function.update]; intro h; cases h

/-! ## Pairing (`CleanPolyTM.pair`) -/

private inductive PairK (K₁ K₂ : Type) : Type
  | left (k : K₁)
  | right (k : K₂)
  | k0 | k1 | tmp | cnt
  deriving DecidableEq, Fintype


private inductive PairL (Λ₁ Λ₂ : Type) : Type
  | dup1 | dup2 | enter1 | left (l : Λ₁) | enter2 | right (l : Λ₂)
  | mvG1 | mvG2 | mvF1 | mvF2 | sep | mvCnt | done
  deriving DecidableEq, Fintype


private inductive PairS (σ₁ σ₂ : Type) : Type
  | left (s : σ₁)
  | right (s : σ₂)
  | opt (o : OptBit)
  deriving Fintype


/-- Pairing of two `CleanPolyTM` machines using linear-overhead `packPair`. -/
theorem CleanPolyTM.pair {f g : List Bool → List Bool}
    (hf : CleanPolyTM f) (hg : CleanPolyTM g) :
    CleanPolyTM (fun x => packPair (f x) (g x)) := by
  obtain ⟨Cf_len, Df_len, hflen⟩ := CleanPolyTM.length_poly hf
  obtain ⟨Cg_len, Dg_len, hglen⟩ := CleanPolyTM.length_poly hg
  rcases hf with ⟨M₁, C₁, D₁, hM₁⟩
  rcases hg with ⟨M₂, C₂, D₂, hM₂⟩
  let π₁ : PairS M₁.σ M₂.σ → M₁.σ := fun s => match s with | .left v => v | _ => M₁.initVar
  let π₂ : PairS M₁.σ M₂.σ → M₂.σ := fun s => match s with | .right v => v | _ => M₂.initVar
  let setO : PairS M₁.σ M₂.σ → Option Bool → PairS M₁.σ M₂.σ := fun _ o => .opt o
  let isS : PairS M₁.σ M₂.σ → Bool := fun s => match s with | .opt (some _) => true | _ => false
  let getB : PairS M₁.σ M₂.σ → Bool := fun s => match s with | .opt (some b) => b | _ => false
  let M : BitStackMachine :=
    { K := PairK M₁.K M₂.K
      k₀ := .k0
      k₁ := .k1
      k_ne := by intro h; cases h
      Λ := PairL M₁.Λ M₂.Λ
      main := .dup1
      σ := PairS M₁.σ M₂.σ
      initVar := .opt none
      prog := fun l =>
        match l with
        | .dup1 => revMoveStmt .k0 .tmp .dup1 .dup2 setO isS getB
        | .dup2 => revDupStmt .tmp (.left M₁.k₀) (.right M₂.k₀) .dup2 .enter1 setO isS getB
        | .enter1 => .load (fun _ => .left M₁.initVar) (.goto fun _ => .left M₁.main)
        | .left l₁ => liftStmt PairK.left PairL.left PairS.left π₁ .enter2 (M₁.prog l₁)
        | .enter2 => .load (fun _ => .right M₂.initVar) (.goto fun _ => .right M₂.main)
        | .right l₂ => liftStmt PairK.right PairL.right PairS.right π₂ .mvG1 (M₂.prog l₂)
        | .mvG1 => revMoveStmt (.right M₂.k₁) .tmp .mvG1 .mvG2 setO isS getB
        | .mvG2 => revMoveStmt .tmp .k1 .mvG2 .mvF1 setO isS getB
        | .mvF1 => revMoveStmt (.left M₁.k₁) .tmp .mvF1 .mvF2 setO isS getB
        | .mvF2 => revMoveCountStmt .tmp .k1 .cnt .mvF2 .sep setO isS getB
        | .sep => .push .k1 (fun _ => false) (.goto fun _ => .mvCnt)
        | .mvCnt => revMoveStmt .cnt .k1 .mvCnt .done setO isS getB
        | .done => .halt }
  let D := max (max (max D₁ D₂) (max Df_len Dg_len)) 1
  let C := C₁ + C₂ + 3 * Cf_len + 2 * Cg_len + 15
  refine ⟨M, C, D, fun x => ?_⟩
  rcases hM₁ x with ⟨t₁, ht₁, h1none, h1out, h1empty⟩
  obtain ⟨t₁', ht₁'le, h1exact⟩ := exists_haltsExact M₁.prog h1none
  rcases hM₂ x with ⟨t₂, ht₂, h2none, h2out, h2empty⟩
  obtain ⟨t₂', ht₂'le, h2exact⟩ := exists_haltsExact M₂.prog h2none
  let T := (x.length + 1) + (x.length + 1) + 1 + t₁' + 1 + t₂' +
    ((g x).length + 1) + ((g x).length + 1) +
    ((f x).length + 1) + ((f x).length + 1) + 1 + ((f x).length + 1) + 1
  have hTle : T ≤ C * (x.length + 1) ^ D := by
    have hb : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hpow1 : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa using Nat.pow_le_pow_right hb (le_max_right _ 1)
    have hpow0 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hb
    have hd1 : (x.length + 1) ^ D₁ ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have hd2 : (x.length + 1) ^ D₂ ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    have hdf : (x.length + 1) ^ Df_len ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have hdg : (x.length + 1) ^ Dg_len ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    have ht1D : t₁' ≤ C₁ * (x.length + 1) ^ D :=
      ht₁'le.trans (ht₁.trans (Nat.mul_le_mul_left _ hd1))
    have ht2D : t₂' ≤ C₂ * (x.length + 1) ^ D :=
      ht₂'le.trans (ht₂.trans (Nat.mul_le_mul_left _ hd2))
    have hfxD : (f x).length ≤ Cf_len * (x.length + 1) ^ D :=
      (hflen x).trans (Nat.mul_le_mul_left _ hdf)
    have hgxD : (g x).length ≤ Cg_len * (x.length + 1) ^ D :=
      (hglen x).trans (Nat.mul_le_mul_left _ hdg)
    have hCmul : C * (x.length + 1) ^ D =
        C₁ * (x.length + 1) ^ D + C₂ * (x.length + 1) ^ D +
        3 * (Cf_len * (x.length + 1) ^ D) + 2 * (Cg_len * (x.length + 1) ^ D) +
        15 * (x.length + 1) ^ D := by
      dsimp [C]; ring
    dsimp [T]
    omega
  refine ⟨T, hTle, ?_⟩
  let S₀ := (initCfg M x).stk
  -- Phase 1: dup1 (.k0 → .tmp)
  have hd1 := revMove_runN M.prog .k0 .tmp (by intro h; cases h) .dup1 .dup2
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (.opt none) S₀
  have hS0_k0 : S₀ .k0 = x := by simp [S₀, initCfg, M]
  rw [hS0_k0] at hd1
  obtain ⟨v1, hv1⟩ := hd1
  let S₁ := Function.update (Function.update S₀ .k0 []) .tmp (x.reverse ++ S₀ .tmp)
  have hS1_tmp : S₁ .tmp = x.reverse := by simp [S₁, S₀, initCfg, M]
  -- Phase 2: dup2 (.tmp → .left M₁.k₀, .right M₂.k₀)
  have hd2 := revDup_runN M.prog .tmp (.left M₁.k₀) (.right M₂.k₀)
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    .dup2 .enter1 setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  rw [hS1_tmp, List.length_reverse] at hd2
  obtain ⟨v2, hv2⟩ := hd2
  let S₂ := Function.update
    (Function.update (Function.update S₁ .tmp []) (.left M₁.k₀) (x.reverse.reverse ++ S₁ (.left M₁.k₀)))
    (.right M₂.k₀) (x.reverse.reverse ++ S₁ (.right M₂.k₀))
  -- Phase 3: embed M₁
  have hmatch1 : ∀ k, S₂ (.left k) = (initCfg M₁ x).stk k := by
    intro k
    by_cases hk : k = M₁.k₀
    · subst hk; simp [S₂, S₁, S₀, initCfg, M]
    · have hne : (PairK.left k : PairK M₁.K M₂.K) ≠ .left M₁.k₀ := fun h => hk (PairK.left.inj h)
      simp [S₂, S₁, S₀, initCfg, M, Function.update_of_ne hk, Function.update_of_ne hne]
  have hem1 := embed_runN M₁.prog M.prog PairK.left (fun _ _ h => PairK.left.inj h)
    PairL.left PairS.left π₁ (fun _ => rfl) .enter2 (fun _ => rfl) h1exact S₂ hmatch1
  let c3 := runN M.prog t₁' ⟨some (.left M₁.main), .left M₁.initVar, S₂⟩
  obtain ⟨hc3l, _, hc3m, hc3out⟩ := hem1
  -- Phase 4: embed M₂
  have hmatch2 : ∀ k, c3.stk (.right k) = (initCfg M₂ x).stk k := by
    intro k
    rw [hc3out (.right k) (fun _ h => by cases h)]
    by_cases hk : k = M₂.k₀
    · subst hk; simp [S₂, S₁, S₀, initCfg, M]
    · have hne : (PairK.right k : PairK M₁.K M₂.K) ≠ .right M₂.k₀ := fun h => hk (PairK.right.inj h)
      simp [S₂, S₁, S₀, initCfg, M, Function.update_of_ne hk, Function.update_of_ne hne]
  have hem2 := embed_runN M₂.prog M.prog PairK.right (fun _ _ h => PairK.right.inj h)
    PairL.right PairS.right π₂ (fun _ => rfl) .mvG1 (fun _ => rfl) h2exact c3.stk hmatch2
  let c4 := runN M.prog t₂' ⟨some (.right M₂.main), .right M₂.initVar, c3.stk⟩
  obtain ⟨hc4l, _, hc4m, hc4out⟩ := hem2
  have hc4_g : c4.stk (.right M₂.k₁) = g x := (hc4m M₂.k₁).trans h2out
  have hc4_f : c4.stk (.left M₁.k₁) = f x := by
    rw [hc4out (.left M₁.k₁) (fun _ h => by cases h)]
    exact (hc3m M₁.k₁).trans h1out
  have hc4_tmp : c4.stk .tmp = [] := by
    rw [hc4out .tmp (fun _ h => by cases h), hc3out .tmp (fun _ h => by cases h)]
    simp [S₂]
  have hc4_k0 : c4.stk .k0 = [] := by
    rw [hc4out .k0 (fun _ h => by cases h), hc3out .k0 (fun _ h => by cases h)]
    simp [S₂, S₁]
  have hc4_k1 : c4.stk .k1 = [] := by
    rw [hc4out .k1 (fun _ h => by cases h), hc3out .k1 (fun _ h => by cases h)]
    simp [S₂, S₁, S₀, initCfg, M]
  have hc4_cnt : c4.stk .cnt = [] := by
    rw [hc4out .cnt (fun _ h => by cases h), hc3out .cnt (fun _ h => by cases h)]
    simp [S₂, S₁, S₀, initCfg, M]
  have hc4_left_e : ∀ k, k ≠ M₁.k₁ → c4.stk (.left k) = [] := by
    intro k hk
    rw [hc4out (.left k) (fun _ h => by cases h)]
    exact (hc3m k).trans (h1empty k hk)
  have hc4_right_e : ∀ k, k ≠ M₂.k₁ → c4.stk (.right k) = [] := by
    intro k hk
    exact (hc4m k).trans (h2empty k hk)
  -- Phase 5-9: frame packPair (f x) (g x) onto .k1
  have hmg1 := revMove_runN M.prog (.right M₂.k₁) .tmp (by intro h; cases h) .mvG1 .mvG2
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl c4.var c4.stk
  rw [hc4_g] at hmg1
  obtain ⟨v5, hv5⟩ := hmg1
  let S₅ := Function.update (Function.update c4.stk (.right M₂.k₁) []) .tmp ((g x).reverse ++ c4.stk .tmp)
  have hS5_tmp : S₅ .tmp = (g x).reverse := by simp [S₅, hc4_tmp]
  have hmg2 := revMove_runN M.prog .tmp .k1 (by intro h; cases h) .mvG2 .mvF1
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v5 S₅
  rw [hS5_tmp, List.length_reverse] at hmg2
  obtain ⟨v6, hv6⟩ := hmg2
  let S₆ := Function.update (Function.update S₅ .tmp []) .k1 ((g x).reverse.reverse ++ S₅ .k1)
  have hS6_f : S₆ (.left M₁.k₁) = f x := by simp [S₆, S₅, hc4_f]
  have hmf1 := revMove_runN M.prog (.left M₁.k₁) .tmp (by intro h; cases h) .mvF1 .mvF2
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v6 S₆
  rw [hS6_f] at hmf1
  obtain ⟨v7, hv7⟩ := hmf1
  let S₇ := Function.update (Function.update S₆ (.left M₁.k₁) []) .tmp ((f x).reverse ++ S₆ .tmp)
  have hS7_tmp : S₇ .tmp = (f x).reverse := by simp [S₇, S₆]
  have hmf2 := revMoveCount_runN M.prog .tmp .k1 .cnt
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    .mvF2 .sep setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v7 S₇
  rw [hS7_tmp, List.length_reverse] at hmf2
  obtain ⟨v8, hv8⟩ := hmf2
  let S₈ := Function.update
    (Function.update (Function.update S₇ .tmp []) .k1 ((f x).reverse.reverse ++ S₇ .k1))
    .cnt (List.replicate (f x).length true ++ S₇ .cnt)
  let S₉ := Function.update S₈ .k1 (false :: S₈ .k1)
  have hS9_cnt : S₉ .cnt = List.replicate (f x).length true := by
    simp [S₉, S₈, S₇, S₆, S₅, hc4_cnt]
  have hmc := revMove_runN M.prog .cnt .k1 (by intro h; cases h) .mvCnt .done
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v8 S₉
  rw [hS9_cnt, List.length_replicate] at hmc
  obtain ⟨v10, hv10⟩ := hmc
  let S₁₀ := Function.update (Function.update S₉ .cnt []) .k1
    ((List.replicate (f x).length true).reverse ++ S₉ .k1)
  have hc3_eq : c3 = ⟨some .enter2, c3.var, c3.stk⟩ := by
    rcases h : c3 with ⟨l', v', S'⟩
    have : l' = some .enter2 := by change c3.l = some .enter2 at hc3l; simpa [h] using hc3l
    subst this; rfl
  have hc4_eq : c4 = ⟨some .mvG1, c4.var, c4.stk⟩ := by
    rcases h : c4 with ⟨l', v', S'⟩
    have : l' = some .mvG1 := by change c4.l = some .mvG1 at hc4l; simpa [h] using hc4l
    subst this; rfl
  have hrun_all : runN M.prog T (initCfg M x) = ⟨none, v10, S₁₀⟩ :=
    runN_chain M.prog
      (runN_chain M.prog
        (runN_chain M.prog
          (runN_chain M.prog
            (runN_chain M.prog
              (runN_chain M.prog
                (runN_chain M.prog
                  (runN_chain M.prog
                    (runN_chain M.prog
                      (runN_chain M.prog
                        (runN_chain M.prog
                          (runN_chain M.prog hv1 hv2)
                          (rfl : runN M.prog 1 ⟨some .enter1, v2, S₂⟩ = ⟨some (.left M₁.main), .left M₁.initVar, S₂⟩))
                        hc3_eq)
                      (rfl : runN M.prog 1 ⟨some .enter2, c3.var, c3.stk⟩ = ⟨some (.right M₂.main), .right M₂.initVar, c3.stk⟩))
                    hc4_eq)
                  hv5)
                hv6)
              hv7)
            hv8)
          (rfl : runN M.prog 1 ⟨some .sep, v8, S₈⟩ = ⟨some .mvCnt, v8, S₉⟩))
        hv10)
      rfl
  rw [hrun_all]
  refine ⟨rfl, ?_, ?_⟩
  · simp [S₁₀, S₉, S₈, S₇, S₆, S₅, hc4_k1, packPair, M]
  · intro k hk
    cases k with
    | k1 => exact absurd rfl hk
    | k0 => simp [S₁₀, S₉, S₈, S₇, S₆, S₅, hc4_k0]
    | tmp => simp [S₁₀, S₉, S₈, S₇]
    | cnt => simp [S₁₀]
    | left k₁ =>
      by_cases h1 : k₁ = M₁.k₁
      · subst h1; simp [S₁₀, S₉, S₈, S₇]
      · have hne : (PairK.left k₁ : PairK M₁.K M₂.K) ≠ .left M₁.k₁ := fun h => h1 (PairK.left.inj h)
        simp [S₁₀, S₉, S₈, S₇, S₆, S₅, Function.update_of_ne hne, hc4_left_e k₁ h1]
    | right k₂ =>
      by_cases h2 : k₂ = M₂.k₁
      · subst h2; simp [S₁₀, S₉, S₈, S₇, S₆, S₅]
      · have hne : (PairK.right k₂ : PairK M₁.K M₂.K) ≠ .right M₂.k₁ := fun h => h2 (PairK.right.inj h)
        simp [S₁₀, S₉, S₈, S₇, S₆, S₅, Function.update_of_ne hne, hc4_right_e k₂ h2]

end BitStackTM
end EntropyGames.TM2
