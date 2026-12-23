/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitPolyCore

/-!
# Finite-alphabet stack machines

Execution semantics, subroutine embedding and polynomial output-length bounds.
-/
namespace EntropyGames.TM2

namespace BitStackTM

open BitPolyAlgebra

/-- Exact mirror of Mathlib `Turing.TM2.Stmt` with `Bool` stack alphabet. -/
inductive Stmt (K Λ σ : Type) : Type
  | push (k : K) (f : σ → Bool) (q : Stmt K Λ σ)
  | peek (k : K) (f : σ → Option Bool → σ) (q : Stmt K Λ σ)
  | pop (k : K) (f : σ → Option Bool → σ) (q : Stmt K Λ σ)
  | branch (f : σ → Bool) (q₁ q₂ : Stmt K Λ σ)
  | goto (f : σ → Λ)
  | halt
  | load (f : σ → σ) (q : Stmt K Λ σ)

/-- Exact mirror of Mathlib `Turing.TM2.Cfg` with `Bool` stack alphabet. -/
structure Cfg (K Λ σ : Type) where
  l : Option Λ
  var : σ
  stk : K → List Bool

/-- Exact mirror of Mathlib `Turing.TM2.stepAux`. -/
def stepAux {K Λ σ : Type} [DecidableEq K] :
    Stmt K Λ σ → σ → (K → List Bool) → Cfg K Λ σ
  | .push k f q, v, S => stepAux q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => stepAux q (f v (S k).head?) S
  | .pop k f q, v, S => stepAux q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load f q, v, S => stepAux q (f v) S
  | .branch f q₁ q₂, v, S => if f v then stepAux q₁ v S else stepAux q₂ v S
  | .goto f, v, S => ⟨some (f v), v, S⟩
  | .halt, v, S => ⟨none, v, S⟩

/-- Exact mirror of Mathlib `Turing.TM2.step`. -/
def step {K Λ σ : Type} [DecidableEq K] (M : Λ → Stmt K Λ σ) :
    Cfg K Λ σ → Option (Cfg K Λ σ)
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some (stepAux (M l) v S)

/-- Deterministic `n`-step execution, remaining fixed once halted. -/
def runN {K Λ σ : Type} [DecidableEq K] (M : Λ → Stmt K Λ σ) :
    ℕ → Cfg K Λ σ → Cfg K Λ σ
  | 0, c => c
  | n + 1, c =>
    match step M c with
    | none => c
    | some c' => runN M n c'

@[simp] theorem runN_zero {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (c : Cfg K Λ σ) : runN M 0 c = c := rfl

theorem runN_halted {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (n : ℕ) (c : Cfg K Λ σ) (h : c.l = none) :
    runN M n c = c := by
  induction n with
  | zero => rfl
  | succ n _ =>
    cases c with
    | mk l v S =>
      cases h
      rfl

theorem runN_add {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (a b : ℕ) (c : Cfg K Λ σ) :
    runN M (a + b) c = runN M b (runN M a c) := by
  induction a generalizing c with
  | zero => simp [runN]
  | succ a ih =>
    rw [Nat.succ_add]
    cases c with
    | mk l v S =>
      cases l with
      | none =>
        simp [runN, step, runN_halted]
      | some lab =>
        exact ih (stepAux (M lab) v S)

theorem runN_step_some {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (n : ℕ) (l : Λ) (v : σ) (S : K → List Bool) :
    runN M (n + 1) ⟨some l, v, S⟩ = runN M n (stepAux (M l) v S) := rfl

/-- Exact first-halting execution witness: `c` halts at step `t` with
configuration `c_end`, and is not halted at any strictly earlier step. -/
def HaltsExact {K Λ σ : Type} [DecidableEq K] (M : Λ → Stmt K Λ σ)
    (t : ℕ) (c c_end : Cfg K Λ σ) : Prop :=
  runN M t c = c_end ∧ c_end.l = none ∧ ∀ s < t, (runN M s c).l ≠ none

theorem exists_haltsExact {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) {t : ℕ} {c : Cfg K Λ σ}
    (h : (runN M t c).l = none) :
    ∃ t' ≤ t, HaltsExact M t' c (runN M t c) := by
  induction t generalizing c with
  | zero =>
    exact ⟨0, le_rfl, rfl, h, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
  | succ t ih =>
    cases c with
    | mk l v S =>
      cases l with
      | none =>
        have hrun : runN M (t + 1) ⟨none, v, S⟩ = ⟨none, v, S⟩ := runN_halted M (t + 1) _ rfl
        rw [hrun]
        exact ⟨0, Nat.zero_le _, rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩
      | some lab =>
        have h' : (runN M t (stepAux (M lab) v S)).l = none := h
        obtain ⟨t', ht'le, hrun', hnone', hlt'⟩ := ih h'
        refine ⟨t' + 1, Nat.succ_le_succ ht'le, hrun', hnone', ?_⟩
        intro s hs
        cases s with
        | zero => simp [runN]
        | succ s =>
          exact hlt' s (Nat.lt_of_succ_lt_succ hs)

/-! ## Finite-alphabet multi-stack machine structure and output-length bound -/

/-- A fixed finite-alphabet multi-stack Turing machine with `Bool` on every
stack, matching `FiniteAlphabetMachine` (`Turing.FinTM2` with finite stack
alphabets and `Bool` I/O). -/
structure BitStackMachine where
  K : Type
  [kDec : DecidableEq K]
  [kFin : Fintype K]
  k₀ : K
  k₁ : K
  k_ne : k₀ ≠ k₁
  Λ : Type
  [lFin : Fintype Λ]
  main : Λ
  σ : Type
  [sFin : Fintype σ]
  initVar : σ
  prog : Λ → Stmt K Λ σ

attribute [instance] BitStackMachine.kDec BitStackMachine.kFin
  BitStackMachine.lFin BitStackMachine.sFin

def initCfg (M : BitStackMachine) (x : List Bool) : Cfg M.K M.Λ M.σ :=
  ⟨some M.main, M.initVar, Function.update (fun _ => []) M.k₀ x⟩

/-- Clean polynomial-time realization on a `BitStackMachine`: starting with `x`
on `k₀` and all other stacks empty, the machine halts in `≤ C * (x.length + 1)^D`
transitions with `f x` on `k₁` and all non-output stacks empty. -/
def CleanPolyTM (f : List Bool → List Bool) : Prop :=
  ∃ (M : BitStackMachine) (C D : ℕ),
    ∀ x : List Bool, ∃ t ≤ C * (x.length + 1) ^ D,
      let c := runN M.prog t (initCfg M x)
      c.l = none ∧ c.stk M.k₁ = f x ∧ ∀ k, k ≠ M.k₁ → c.stk k = []

/-- Maximum number of `push` operations executed along any branch of a statement. -/
def stmtPushes {K Λ σ : Type} : Stmt K Λ σ → ℕ
  | .push _ _ q => stmtPushes q + 1
  | .peek _ _ q => stmtPushes q
  | .pop _ _ q => stmtPushes q
  | .load _ q => stmtPushes q
  | .branch _ q₁ q₂ => max (stmtPushes q₁) (stmtPushes q₂)
  | .goto _ => 0
  | .halt => 0

theorem stepAux_stk_length_le {K Λ σ : Type} [DecidableEq K]
    (q : Stmt K Λ σ) (v : σ) (S : K → List Bool) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + stmtPushes q := by
  induction q generalizing v S with
  | push j f q ih =>
    have h1 := ih v (Function.update S j (f v :: S j))
    by_cases hjk : k = j
    · subst hjk
      simp only [stepAux, stmtPushes, Function.update_self, List.length_cons] at h1 ⊢
      omega
    · simp only [stepAux, stmtPushes, Function.update_of_ne hjk] at h1 ⊢
      omega
  | peek j f q ih => exact ih (f v (S j).head?) S
  | pop j f q ih =>
    have h1 := ih (f v (S j).head?) (Function.update S j (S j).tail)
    by_cases hjk : k = j
    · subst hjk
      have htl : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      simp only [stepAux, stmtPushes, Function.update_self] at h1 ⊢
      omega
    · simp only [stepAux, stmtPushes, Function.update_of_ne hjk] at h1 ⊢
      exact h1
  | load f q ih => exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, stmtPushes]
    split
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
  | goto f => simp [stepAux, stmtPushes]
  | halt => simp [stepAux, stmtPushes]

def maxPushes (M : BitStackMachine) : ℕ :=
  Finset.univ.sup (fun l : M.Λ => stmtPushes (M.prog l))

theorem runN_stk_length_le (M : BitStackMachine) (t : ℕ)
    (c : Cfg M.K M.Λ M.σ) (k : M.K) :
    ((runN M.prog t c).stk k).length ≤ (c.stk k).length + maxPushes M * t := by
  induction t generalizing c with
  | zero => simp [runN]
  | succ t ih =>
    cases c with
    | mk l v S =>
      cases l with
      | none =>
        rw [runN_halted M.prog (t + 1) _ rfl]
        omega
      | some lab =>
        have hstep := stepAux_stk_length_le (M.prog lab) v S k
        have hmax : stmtPushes (M.prog lab) ≤ maxPushes M :=
          Finset.le_sup (f := fun l : M.Λ => stmtPushes (M.prog l)) (Finset.mem_univ lab)
        have hrec := ih (stepAux (M.prog lab) v S)
        simp only [runN_step_some, Nat.mul_succ] at hrec ⊢
        omega

/-- Every `CleanPolyTM` function has polynomially bounded output length. -/
theorem CleanPolyTM.length_poly {f : List Bool → List Bool} (hf : CleanPolyTM f) :
    ∃ C D : ℕ, ∀ x : List Bool, (f x).length ≤ C * (x.length + 1) ^ D := by
  rcases hf with ⟨M, C, D, hM⟩
  refine ⟨maxPushes M * C, D, fun x => ?_⟩
  rcases hM x with ⟨t, ht, _, hout, _⟩
  have hlen := runN_stk_length_le M t (initCfg M x) M.k₁
  have hinit : ((initCfg M x).stk M.k₁).length = 0 := by
    simp [initCfg, Function.update_of_ne M.k_ne.symm]
  rw [hout, hinit, zero_add] at hlen
  exact hlen.trans (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ht)

/-! ## General subroutine embedding theorem -/

/-- Lift a statement of sub-machine `M₁` into a host machine `M₂`, redirecting
`.halt` to `exitL`. -/
def liftStmt {K₁ Λ₁ σ₁ K₂ Λ₂ σ₂ : Type}
    (ιK : K₁ → K₂) (ιΛ : Λ₁ → Λ₂) (ισ : σ₁ → σ₂) (πσ : σ₂ → σ₁) (exitL : Λ₂) :
    Stmt K₁ Λ₁ σ₁ → Stmt K₂ Λ₂ σ₂
  | .push k f q => .push (ιK k) (fun s => f (πσ s)) (liftStmt ιK ιΛ ισ πσ exitL q)
  | .peek k f q => .peek (ιK k) (fun s o => ισ (f (πσ s) o)) (liftStmt ιK ιΛ ισ πσ exitL q)
  | .pop k f q => .pop (ιK k) (fun s o => ισ (f (πσ s) o)) (liftStmt ιK ιΛ ισ πσ exitL q)
  | .load f q => .load (fun s => ισ (f (πσ s))) (liftStmt ιK ιΛ ισ πσ exitL q)
  | .branch f q₁ q₂ =>
    .branch (fun s => f (πσ s))
      (liftStmt ιK ιΛ ισ πσ exitL q₁) (liftStmt ιK ιΛ ισ πσ exitL q₂)
  | .goto f => .goto (fun s => ιΛ (f (πσ s)))
  | .halt => .goto (fun _ => exitL)

private theorem stepAux_liftStmt {K₁ Λ₁ σ₁ K₂ Λ₂ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂]
    (ιK : K₁ → K₂) (hιK : Function.Injective ιK)
    (ιΛ : Λ₁ → Λ₂) (ισ : σ₁ → σ₂) (πσ : σ₂ → σ₁) (hσ : ∀ s, πσ (ισ s) = s)
    (exitL : Λ₂) (q : Stmt K₁ Λ₁ σ₁) (v : σ₁)
    (S₁ : K₁ → List Bool) (S₂ : K₂ → List Bool)
    (hmatch : ∀ k, S₂ (ιK k) = S₁ k) :
    let r₁ := stepAux q v S₁
    let r₂ := stepAux (liftStmt ιK ιΛ ισ πσ exitL q) (ισ v) S₂
    r₂.l = (match r₁.l with | none => some exitL | some l => some (ιΛ l)) ∧
    r₂.var = ισ r₁.var ∧
    (∀ k, r₂.stk (ιK k) = r₁.stk k) ∧
    (∀ k₂, (∀ k₁, ιK k₁ ≠ k₂) → r₂.stk k₂ = S₂ k₂) := by
  induction q generalizing v S₁ S₂ with
  | push k f q ih =>
    simp only [stepAux, liftStmt, hσ]
    have hmatch' : ∀ j, Function.update S₂ (ιK k) (f v :: S₂ (ιK k)) (ιK j) =
        Function.update S₁ k (f v :: S₁ k) j := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp [hmatch]
      · have hne : ιK j ≠ ιK k := fun heq => hjk (hιK heq)
        simp [Function.update_of_ne hjk, Function.update_of_ne hne, hmatch]
    obtain ⟨hl, hv, hm, hout⟩ := ih v _ _ hmatch'
    refine ⟨hl, hv, hm, fun k₂ hk₂ => ?_⟩
    rw [hout k₂ hk₂, Function.update_of_ne (Ne.symm (hk₂ k))]
  | peek k f q ih =>
    simp only [stepAux, liftStmt, hσ, hmatch]
    exact ih (f v (S₁ k).head?) S₁ S₂ hmatch
  | pop k f q ih =>
    simp only [stepAux, liftStmt, hσ, hmatch]
    have hmatch' : ∀ j, Function.update S₂ (ιK k) (S₁ k).tail (ιK j) =
        Function.update S₁ k (S₁ k).tail j := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        simp
      · have hne : ιK j ≠ ιK k := fun heq => hjk (hιK heq)
        simp [Function.update_of_ne hjk, Function.update_of_ne hne, hmatch]
    obtain ⟨hl, hv, hm, hout⟩ := ih (f v (S₁ k).head?) _ _ hmatch'
    refine ⟨hl, hv, hm, fun k₂ hk₂ => ?_⟩
    rw [hout k₂ hk₂, Function.update_of_ne (Ne.symm (hk₂ k))]
  | load f q ih =>
    simp only [stepAux, liftStmt, hσ]
    exact ih (f v) S₁ S₂ hmatch
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, liftStmt, hσ]
    cases f v
    · exact ih₂ v S₁ S₂ hmatch
    · exact ih₁ v S₁ S₂ hmatch
  | goto f =>
    simp [stepAux, liftStmt, hσ, hmatch]
  | halt =>
    simp [stepAux, liftStmt, hmatch]

/-- Master subroutine embedding theorem: if `M₁` halts for the first time at
step `t` (`HaltsExact`) starting from `⟨some l₁, v₁, S₁⟩`, then any host
machine `M₂` embedding `M₁` reaches `some exitL` in exactly `t` steps with
matching internal stacks and completely untouched external stacks. -/
theorem embed_runN {K₁ Λ₁ σ₁ K₂ Λ₂ σ₂ : Type}
    [DecidableEq K₁] [DecidableEq K₂]
    (M₁ : Λ₁ → Stmt K₁ Λ₁ σ₁) (M₂ : Λ₂ → Stmt K₂ Λ₂ σ₂)
    (ιK : K₁ → K₂) (hιK : Function.Injective ιK)
    (ιΛ : Λ₁ → Λ₂) (ισ : σ₁ → σ₂) (πσ : σ₂ → σ₁) (hσ : ∀ s, πσ (ισ s) = s)
    (exitL : Λ₂)
    (hprog : ∀ l, M₂ (ιΛ l) = liftStmt ιK ιΛ ισ πσ exitL (M₁ l))
    {t : ℕ} {l₁ : Λ₁} {v₁ : σ₁} {S₁ : K₁ → List Bool} {c_end : Cfg K₁ Λ₁ σ₁}
    (hhalt : HaltsExact M₁ t ⟨some l₁, v₁, S₁⟩ c_end)
    (S₂ : K₂ → List Bool) (hmatch : ∀ k, S₂ (ιK k) = S₁ k) :
    let r₂ := runN M₂ t ⟨some (ιΛ l₁), ισ v₁, S₂⟩
    r₂.l = some exitL ∧
    r₂.var = ισ c_end.var ∧
    (∀ k, r₂.stk (ιK k) = c_end.stk k) ∧
    (∀ k₂, (∀ k₁, ιK k₁ ≠ k₂) → r₂.stk k₂ = S₂ k₂) := by
  induction t generalizing l₁ v₁ S₁ S₂ with
  | zero =>
    rcases hhalt with ⟨hrun, hnone, _⟩
    simp [runN] at hrun
    rw [← hrun] at hnone
    contradiction
  | succ t ih =>
    rcases hhalt with ⟨hrun, hnone, hlt⟩
    rw [runN_step_some] at hrun
    have hstep := stepAux_liftStmt ιK hιK ιΛ ισ πσ hσ exitL (M₁ l₁) v₁ S₁ S₂ hmatch
    obtain ⟨hl, hv, hm, hout⟩ := hstep
    let r₁ := stepAux (M₁ l₁) v₁ S₁
    let r₂ := stepAux (liftStmt ιK ιΛ ισ πσ exitL (M₁ l₁)) (ισ v₁) S₂
    have hr2_step : runN M₂ (t + 1) ⟨some (ιΛ l₁), ισ v₁, S₂⟩ = runN M₂ t r₂ := by
      rw [runN_step_some, hprog l₁]
    rw [hr2_step]
    cases hr1l : r₁.l with
    | none =>
      have ht0 : t = 0 := by
        by_contra hne
        have h1lt : 1 < t + 1 := by omega
        have hne1 := hlt 1 h1lt
        change r₁.l ≠ none at hne1
        exact hne1 hr1l
      subst ht0
      simp only [runN_zero] at hrun ⊢
      subst hrun
      have hl' : r₂.l = some exitL := by
        change r₂.l = (match r₁.l with | none => some exitL | some l => some (ιΛ l)) at hl
        rw [hr1l] at hl; exact hl
      exact ⟨hl', hv, hm, hout⟩
    | some l₁' =>
      have hr1_eq : r₁ = ⟨some l₁', r₁.var, r₁.stk⟩ := by
        rcases h : r₁ with ⟨l', v', S'⟩
        have : l' = some l₁' := by simpa [h] using hr1l
        subst this; rfl
      have hhalt' : HaltsExact M₁ t ⟨some l₁', r₁.var, r₁.stk⟩ c_end := by
        refine ⟨?_, hnone, ?_⟩
        · simpa [← hr1_eq] using hrun
        · intro s hs
          have hne := hlt (s + 1) (Nat.succ_lt_succ hs)
          rw [runN_step_some] at hne
          simpa [← hr1_eq] using hne
      have hl' : r₂.l = some (ιΛ l₁') := by
        change r₂.l = (match r₁.l with | none => some exitL | some l => some (ιΛ l)) at hl
        rw [hr1l] at hl; exact hl
      have hr2_eq : r₂ = ⟨some (ιΛ l₁'), ισ r₁.var, r₂.stk⟩ := by
        rcases h : r₂ with ⟨l', v', S'⟩
        have h1 : l' = some (ιΛ l₁') := by simpa [h] using hl'
        have h2 : v' = ισ r₁.var := by change r₂.var = ισ r₁.var at hv; simpa [h] using hv
        subst h1; subst h2; rfl
      rw [hr2_eq]
      obtain ⟨hl', hv', hm', hout'⟩ := ih hhalt' r₂.stk hm
      refine ⟨hl', hv', hm', fun k₂ hk₂ => (hout' k₂ hk₂).trans (hout k₂ hk₂)⟩

/-! ## Reusable linear-time stack gadgets -/

/-- Pop `src` until empty, then jump to `next`. -/
def drainStmt {K Λ σ : Type} (src : K) (self next : Λ) (setOpt : σ → Option Bool → σ)
    (isSome : σ → Bool) : Stmt K Λ σ :=
  .pop src setOpt (.branch isSome (.goto fun _ => self) (.goto fun _ => next))

theorem drain_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (src : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool)
    (hnone : ∀ v, isSome (setOpt v none) = false)
    (hsome : ∀ v b, isSome (setOpt v (some b)) = true)
    (hM : M self = drainStmt src self next setOpt isSome)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((S src).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v', Function.update S src []⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some, hM]
    simp only [drainStmt, stepAux, hxs, List.head?_nil, List.tail_nil, hnone, Bool.false_eq_true,
      ↓reduceIte, runN_zero]
  | cons b bs ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some, hM]
    simp only [drainStmt, stepAux, hxs, List.head?_cons, List.tail_cons, hsome, ↓reduceIte]
    have hupd : Function.update S src bs src = bs := Function.update_self src bs S
    obtain ⟨v', hv'⟩ := ih (setOpt v (some b)) (Function.update S src bs) hupd
    refine ⟨v', ?_⟩
    rw [hv']
    congr 1
    simp [Function.update_idem]

/-- Pop `src` and push each bit onto `dst` until `src` is empty, then jump to `next`. -/
def revMoveStmt {K Λ σ : Type} (src dst : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool) : Stmt K Λ σ :=
  .pop src setOpt
    (.branch isSome
      (.push dst getBit (.goto fun _ => self))
      (.goto fun _ => next))

theorem revMove_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (src dst : K) (hne : src ≠ dst) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool)
    (hnone : ∀ v, isSome (setOpt v none) = false)
    (hsome : ∀ v b, isSome (setOpt v (some b)) = true)
    (hbit : ∀ v b, getBit (setOpt v (some b)) = b)
    (hM : M self = revMoveStmt src dst self next setOpt isSome getBit)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((S src).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v',
        Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some, hM]
    simp only [revMoveStmt, stepAux, hxs, List.head?_nil, List.tail_nil, hnone, Bool.false_eq_true,
      ↓reduceIte, runN_zero, List.reverse_nil, List.nil_append]
    congr 1
    funext k
    by_cases hk : k = dst
    · subst hk; simp [Function.update_of_ne hne.symm]
    · by_cases hs : k = src
      · subst hs; simp [Function.update_of_ne hk]
      · simp [Function.update_of_ne hk, Function.update_of_ne hs]
  | cons b bs ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some, hM]
    simp only [revMoveStmt, stepAux, hxs, List.head?_cons, List.tail_cons, hsome, ↓reduceIte, hbit]
    let S' := Function.update (Function.update S src bs) dst (b :: Function.update S src bs dst)
    have hsrc' : S' src = bs := by
      simp [S', Function.update_of_ne hne]
    obtain ⟨v', hv'⟩ := ih (setOpt v (some b)) S' hsrc'
    refine ⟨v', ?_⟩
    rw [hv']
    congr 1
    funext k
    by_cases hk : k = dst
    · subst hk
      simp [S', Function.update_of_ne hne.symm, List.reverse_cons, List.append_assoc]
    · by_cases hs : k = src
      · subst hs; simp [Function.update_of_ne hk]
      · simp [S', Function.update_of_ne hk, Function.update_of_ne hs]

/-- Pop `src` and push each bit onto BOTH `dst₁` and `dst₂` until `src` is empty. -/
def revDupStmt {K Λ σ : Type} (src dst₁ dst₂ : K) (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool) : Stmt K Λ σ :=
  .pop src setOpt
    (.branch isSome
      (.push dst₁ getBit (.push dst₂ getBit (.goto fun _ => self)))
      (.goto fun _ => next))

theorem revDup_runN {K Λ σ : Type} [DecidableEq K]
    (M : Λ → Stmt K Λ σ) (src dst₁ dst₂ : K)
    (hne1 : src ≠ dst₁) (hne2 : src ≠ dst₂) (hne12 : dst₁ ≠ dst₂)
    (self next : Λ)
    (setOpt : σ → Option Bool → σ) (isSome : σ → Bool) (getBit : σ → Bool)
    (hnone : ∀ v, isSome (setOpt v none) = false)
    (hsome : ∀ v b, isSome (setOpt v (some b)) = true)
    (hbit : ∀ v b, getBit (setOpt v (some b)) = b)
    (hM : M self = revDupStmt src dst₁ dst₂ self next setOpt isSome getBit)
    (v : σ) (S : K → List Bool) :
    ∃ v', runN M ((S src).length + 1) ⟨some self, v, S⟩ =
      ⟨some next, v',
        Function.update
          (Function.update (Function.update S src []) dst₁ ((S src).reverse ++ S dst₁))
          dst₂ ((S src).reverse ++ S dst₂)⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing v S with
  | nil =>
    refine ⟨setOpt v none, ?_⟩
    rw [List.length_nil, zero_add, runN_step_some, hM]
    simp only [revDupStmt, stepAux, hxs, List.head?_nil, List.tail_nil, hnone, Bool.false_eq_true,
      ↓reduceIte, runN_zero, List.reverse_nil, List.nil_append]
    congr 1
    funext k
    by_cases h2 : k = dst₂
    · subst h2; simp [Function.update_of_ne hne2.symm]
    · by_cases h1 : k = dst₁
      · subst h1; simp [Function.update_of_ne h2, Function.update_of_ne hne1.symm]
      · by_cases hs : k = src
        · subst hs; simp [Function.update_of_ne h2, Function.update_of_ne h1]
        · simp [Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne hs]
  | cons b bs ih =>
    rw [List.length_cons, Nat.succ_add, runN_step_some, hM]
    simp only [revDupStmt, stepAux, hxs, List.head?_cons, List.tail_cons, hsome, ↓reduceIte, hbit]
    let S₁ := Function.update S src bs
    let S₂ := Function.update S₁ dst₁ (b :: S₁ dst₁)
    let S₃ := Function.update S₂ dst₂ (b :: S₂ dst₂)
    have hsrc' : S₃ src = bs := by
      simp [S₃, S₂, S₁, Function.update_of_ne hne2, Function.update_of_ne hne1]
    obtain ⟨v', hv'⟩ := ih (setOpt v (some b)) S₃ hsrc'
    refine ⟨v', ?_⟩
    rw [hv']
    congr 1
    funext k
    by_cases h2 : k = dst₂
    · subst h2
      simp [S₃, S₂, S₁, Function.update_of_ne hne2.symm, Function.update_of_ne hne12.symm,
        List.reverse_cons, List.append_assoc]
    · by_cases h1 : k = dst₁
      · subst h1
        simp [S₃, S₂, S₁, Function.update_of_ne h2, Function.update_of_ne hne1.symm,
          List.reverse_cons, List.append_assoc]
      · by_cases hs : k = src
        · subst hs; simp [Function.update_of_ne h2, Function.update_of_ne h1]
        · simp [S₃, S₂, S₁, Function.update_of_ne h2, Function.update_of_ne h1,
            Function.update_of_ne hs]

end BitStackTM
end EntropyGames.TM2
