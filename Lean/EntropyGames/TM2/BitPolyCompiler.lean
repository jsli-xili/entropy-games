/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitStackMachine
import Mathlib.Tactic.DeriveFintype

/-!
# Compilation of polynomial-time bitstring functions

Primitive stack operations, composition and bounded iteration realize `BitPoly` functions on finite-alphabet machines.
-/
namespace EntropyGames.TM2

namespace BitStackTM

open BitPolyAlgebra

/-! ## Elementary `CleanPolyTM` machines -/

/-- Convenience state type holding at most one popped bit. -/
abbrev OptBit := Option Bool

private def setOptBit (_ : OptBit) (o : Option Bool) : OptBit := o
private def isSomeBit : OptBit → Bool | none => false | some _ => true
private def getOptBit : OptBit → Bool | none => false | some b => b

/-- Reversal `x ↦ x.reverse` in `x.length + 2` steps. -/
theorem CleanPolyTM.rev : CleanPolyTM List.reverse := by
  let M : BitStackMachine :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 2
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => revMoveStmt 0 1 0 1 setOptBit isSomeBit getOptBit
        | 1 => .halt }
  refine ⟨M, 2, 1, fun x => ?_⟩
  refine ⟨x.length + 2, by simp; omega, ?_⟩
  let S₀ : Fin 2 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := revMove_runN M.prog 0 1 (by decide) 0 1 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl none S₀
  have hlen : (S₀ 0).length = x.length := by simp [S₀]
  rw [hlen] at h1
  obtain ⟨v', hv'⟩ := h1
  have hstep : runN M.prog (x.length + 2) (initCfg M x) =
      runN M.prog 1 (runN M.prog (x.length + 1) ⟨some 0, none, S₀⟩) := by
    simpa [Nat.add_assoc, initCfg, S₀] using runN_add M.prog (x.length + 1) 1 (initCfg M x)
  rw [hstep, hv']
  simp only [runN_step_some, runN_zero, M, stepAux]
  refine ⟨trivial, ?_, ?_⟩
  · simp [S₀]
  · intro k hk
    fin_cases k
    · simp
    · exact absurd rfl hk

/-- Identity `x ↦ x` in `2 * x.length + 3` steps. -/
theorem CleanPolyTM.id : CleanPolyTM (fun x => x) := by
  let M : BitStackMachine :=
    { K := Fin 3
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 3
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => revMoveStmt 0 2 0 1 setOptBit isSomeBit getOptBit
        | 1 => revMoveStmt 2 1 1 2 setOptBit isSomeBit getOptBit
        | 2 => .halt }
  refine ⟨M, 3, 1, fun x => ?_⟩
  refine ⟨2 * x.length + 3, by simp; omega, ?_⟩
  let S₀ : Fin 3 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := revMove_runN M.prog 0 2 (by decide : (0 : Fin 3) ≠ 2) 0 1 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl none S₀
  have hlen0 : (S₀ 0).length = x.length := by simp [S₀]
  rw [hlen0] at h1
  obtain ⟨v1, hv1⟩ := h1
  let S₁ := Function.update (Function.update S₀ 0 []) 2 (S₀ 0).reverse
  have hS1 : Function.update (Function.update S₀ 0 []) 2 ((S₀ 0).reverse ++ S₀ 2) = S₁ := by
    simp [S₁, S₀]
  rw [hS1] at hv1
  have h2 := revMove_runN M.prog 2 1 (by decide : (2 : Fin 3) ≠ 1) 1 2 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  have hlen1 : (S₁ 2).length = x.length := by simp [S₁, S₀]
  rw [hlen1] at h2
  obtain ⟨v2, hv2⟩ := h2
  have hsplit : 2 * x.length + 3 = (x.length + 1) + ((x.length + 1) + 1) := by omega
  rw [hsplit, runN_add]
  dsimp only [initCfg]
  change (let c := runN M.prog ((x.length + 1) + 1) (runN M.prog (x.length + 1) ⟨some 0, none, S₀⟩); _)
  rw [hv1, runN_add, hv2]
  simp only [runN_step_some, runN_zero, M, stepAux]
  refine ⟨trivial, ?_, ?_⟩
  · simp [S₁, S₀]
  · intro k hk
    fin_cases k
    · simp [S₁, S₀]
    · exact absurd rfl hk
    · simp [S₁, S₀]

/-- Constant empty list `x ↦ []` in `x.length + 2` steps. -/
theorem CleanPolyTM.nil : CleanPolyTM (fun _ => []) := by
  let M : BitStackMachine :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 2
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => drainStmt 0 0 1 setOptBit isSomeBit
        | 1 => .halt }
  refine ⟨M, 2, 1, fun x => ?_⟩
  refine ⟨x.length + 2, by simp; omega, ?_⟩
  let S₀ : Fin 2 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := drain_runN M.prog 0 0 1 setOptBit isSomeBit
    (fun _ => rfl) (fun _ _ => rfl) rfl none S₀
  have hlen0 : (S₀ 0).length = x.length := by simp [S₀]
  rw [hlen0] at h1
  obtain ⟨v1, hv1⟩ := h1
  have hsplit : x.length + 2 = (x.length + 1) + 1 := by omega
  rw [hsplit, runN_add]
  dsimp only [initCfg]
  change (let c := runN M.prog 1 (runN M.prog (x.length + 1) ⟨some 0, none, S₀⟩); _)
  rw [hv1]
  simp only [runN_step_some, runN_zero, M, stepAux]
  refine ⟨trivial, ?_, ?_⟩
  · simp [S₀]
  · intro k hk
    fin_cases k
    · simp [S₀]
    · exact absurd rfl hk

/-- Prepend a constant bit `x ↦ b :: x` in `2 * x.length + 3` steps. -/
theorem CleanPolyTM.cons (b : Bool) : CleanPolyTM (fun x => b :: x) := by
  let M : BitStackMachine :=
    { K := Fin 3
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 3
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => revMoveStmt 0 2 0 1 setOptBit isSomeBit getOptBit
        | 1 => revMoveStmt 2 1 1 2 setOptBit isSomeBit getOptBit
        | 2 => .push 1 (fun _ => b) .halt }
  refine ⟨M, 3, 1, fun x => ?_⟩
  refine ⟨2 * x.length + 3, by simp; omega, ?_⟩
  let S₀ : Fin 3 → List Bool := Function.update (fun _ => []) 0 x
  have h1 := revMove_runN M.prog 0 2 (by decide : (0 : Fin 3) ≠ 2) 0 1 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl none S₀
  have hlen0 : (S₀ 0).length = x.length := by simp [S₀]
  rw [hlen0] at h1
  obtain ⟨v1, hv1⟩ := h1
  let S₁ := Function.update (Function.update S₀ 0 []) 2 (S₀ 0).reverse
  have hS1 : Function.update (Function.update S₀ 0 []) 2 ((S₀ 0).reverse ++ S₀ 2) = S₁ := by
    simp [S₁, S₀]
  rw [hS1] at hv1
  have h2 := revMove_runN M.prog 2 1 (by decide : (2 : Fin 3) ≠ 1) 1 2 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  have hlen1 : (S₁ 2).length = x.length := by simp [S₁, S₀]
  rw [hlen1] at h2
  obtain ⟨v2, hv2⟩ := h2
  have hsplit : 2 * x.length + 3 = (x.length + 1) + ((x.length + 1) + 1) := by omega
  rw [hsplit, runN_add]
  dsimp only [initCfg]
  change (let c := runN M.prog ((x.length + 1) + 1) (runN M.prog (x.length + 1) ⟨some 0, none, S₀⟩); _)
  rw [hv1, runN_add, hv2]
  simp only [runN_step_some, runN_zero, M, stepAux]
  refine ⟨trivial, ?_, ?_⟩
  · simp [S₁, S₀]
  · intro k hk
    fin_cases k
    · simp [S₁, S₀]
    · exact absurd rfl hk
    · simp [S₁, S₀]

/-- Tail `x ↦ x.tail` in `2 * x.tail.length + 4` steps. -/
theorem CleanPolyTM.tail : CleanPolyTM List.tail := by
  let M : BitStackMachine :=
    { K := Fin 3
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 4
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => .pop 0 setOptBit (.goto fun _ => 1)
        | 1 => revMoveStmt 0 2 1 2 setOptBit isSomeBit getOptBit
        | 2 => revMoveStmt 2 1 2 3 setOptBit isSomeBit getOptBit
        | 3 => .halt }
  refine ⟨M, 4, 1, fun x => ?_⟩
  have htl : x.tail.length ≤ x.length := by cases x <;> simp
  refine ⟨2 * x.tail.length + 4, by simp; omega, ?_⟩
  let S₀ : Fin 3 → List Bool := Function.update (fun _ => []) 0 x
  let S_tl : Fin 3 → List Bool := Function.update (fun _ => []) 0 x.tail
  have hstep0 : runN M.prog 1 (initCfg M x) = ⟨some 1, x.head?, S_tl⟩ := by
    simp only [initCfg, runN_step_some, runN_zero, M, stepAux, setOptBit, Function.update_self,
      Function.update_idem]
    rfl
  have h1 := revMove_runN M.prog 0 2 (by decide) 1 2 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl x.head? S_tl
  have hlen0 : (S_tl 0).length = x.tail.length := by simp [S_tl]
  rw [hlen0] at h1
  obtain ⟨v1, hv1⟩ := h1
  let S₁ := Function.update (Function.update S_tl 0 []) 2 (S_tl 0).reverse
  have hS1 : Function.update (Function.update S_tl 0 []) 2 ((S_tl 0).reverse ++ S_tl 2) = S₁ := by
    simp [S₁, S_tl]
  rw [hS1] at hv1
  have h2 := revMove_runN M.prog 2 1 (by decide) 2 3 setOptBit isSomeBit getOptBit
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  have hlen1 : (S₁ 2).length = x.tail.length := by simp [S₁, S_tl]
  rw [hlen1] at h2
  obtain ⟨v2, hv2⟩ := h2
  have hsplit : 2 * x.tail.length + 4 = 1 + ((x.tail.length + 1) + ((x.tail.length + 1) + 1)) := by
    omega
  rw [hsplit, runN_add, hstep0, runN_add, hv1, runN_add, hv2]
  simp only [runN_step_some, runN_zero, M, stepAux]
  refine ⟨trivial, ?_, ?_⟩
  · simp [S₁, S_tl]
  · intro k hk
    fin_cases k
    · simp [S₁, S_tl]
    · exact absurd rfl hk
    · simp [S₁, S_tl]

/-! ## Composition (`CleanPolyTM.comp`) -/

private inductive CompK (K₁ K₂ : Type) : Type
  | left (k : K₁)
  | right (k : K₂)
  | tmp
  deriving DecidableEq, Fintype


private inductive CompL (Λ₁ Λ₂ : Type) : Type
  | left (l : Λ₁)
  | move1
  | move2
  | enterRight
  | right (l : Λ₂)
  | done
  deriving DecidableEq, Fintype


private inductive CompS (σ₁ σ₂ : Type) : Type
  | left (s : σ₁)
  | right (s : σ₂)
  | opt (o : OptBit)
  deriving Fintype


/-- Composition of two `CleanPolyTM` machines. -/
theorem CleanPolyTM.comp {f g : List Bool → List Bool}
    (hg : CleanPolyTM g) (hf : CleanPolyTM f) :
    CleanPolyTM (fun x => f (g x)) := by
  obtain ⟨Cg_len, Dg_len, hglen⟩ := CleanPolyTM.length_poly hg
  rcases hg with ⟨M₁, C₁, D₁, hM₁⟩
  rcases hf with ⟨M₂, C₂, D₂, hM₂⟩
  let π₁ : CompS M₁.σ M₂.σ → M₁.σ := fun s => match s with | .left v => v | _ => M₁.initVar
  let π₂ : CompS M₁.σ M₂.σ → M₂.σ := fun s => match s with | .right v => v | _ => M₂.initVar
  let setO : CompS M₁.σ M₂.σ → Option Bool → CompS M₁.σ M₂.σ := fun _ o => .opt o
  let isS : CompS M₁.σ M₂.σ → Bool := fun s => match s with | .opt (some _) => true | _ => false
  let getB : CompS M₁.σ M₂.σ → Bool := fun s => match s with | .opt (some b) => b | _ => false
  let M : BitStackMachine :=
    { K := CompK M₁.K M₂.K
      k₀ := .left M₁.k₀
      k₁ := .right M₂.k₁
      k_ne := by intro h; cases h
      Λ := CompL M₁.Λ M₂.Λ
      main := .left M₁.main
      σ := CompS M₁.σ M₂.σ
      initVar := .left M₁.initVar
      prog := fun l =>
        match l with
        | .left l₁ => liftStmt CompK.left CompL.left CompS.left π₁ .move1 (M₁.prog l₁)
        | .move1 => revMoveStmt (.left M₁.k₁) .tmp .move1 .move2 setO isS getB
        | .move2 => revMoveStmt .tmp (.right M₂.k₀) .move2 .enterRight setO isS getB
        | .enterRight => .load (fun _ => .right M₂.initVar) (.goto fun _ => .right M₂.main)
        | .right l₂ => liftStmt CompK.right CompL.right CompS.right π₂ .done (M₂.prog l₂)
        | .done => .halt }
  let D := max (max D₁ Dg_len) (Dg_len * D₂)
  let C := C₁ + 2 * Cg_len + C₂ * (Cg_len + 1) ^ D₂ + 4
  refine ⟨M, C, D, fun x => ?_⟩
  rcases hM₁ x with ⟨t₁, ht₁, h1none, h1out, h1empty⟩
  obtain ⟨t₁', ht₁'le, h1exact⟩ := exists_haltsExact M₁.prog h1none
  rcases hM₂ (g x) with ⟨t₂, ht₂, h2none, h2out, h2empty⟩
  obtain ⟨t₂', ht₂'le, h2exact⟩ := exists_haltsExact M₂.prog h2none
  let T := t₁' + ((g x).length + 1) + ((g x).length + 1) + 1 + t₂' + 1
  have hTle : T ≤ C * (x.length + 1) ^ D := by
    have hb : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hp1 : (x.length + 1) ^ D₁ ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_left _ _).trans (le_max_left _ _))
    have hpg : (x.length + 1) ^ Dg_len ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_right _ _).trans (le_max_left _ _))
    have hp2 : (x.length + 1) ^ (Dg_len * D₂) ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb (le_max_right _ _)
    have hp0 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hb
    have hgx : (g x).length ≤ Cg_len * (x.length + 1) ^ Dg_len := hglen x
    have hgx1 : (g x).length + 1 ≤ (Cg_len + 1) * (x.length + 1) ^ Dg_len := by
      have h1 : 1 ≤ (x.length + 1) ^ Dg_len := Nat.one_le_pow Dg_len _ hb
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add hgx h1
    have ht2b : t₂' ≤ C₂ * (Cg_len + 1) ^ D₂ * (x.length + 1) ^ (Dg_len * D₂) := by
      calc
        t₂' ≤ t₂ := ht₂'le
        _ ≤ C₂ * ((g x).length + 1) ^ D₂ := ht₂
        _ ≤ C₂ * ((Cg_len + 1) * (x.length + 1) ^ Dg_len) ^ D₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hgx1 D₂)
        _ = C₂ * ((Cg_len + 1) ^ D₂ * ((x.length + 1) ^ Dg_len) ^ D₂) := by rw [Nat.mul_pow]
        _ = C₂ * (Cg_len + 1) ^ D₂ * (x.length + 1) ^ (Dg_len * D₂) := by
          rw [← Nat.pow_mul, Nat.mul_assoc]
    have ht1b : t₁' ≤ C₁ * (x.length + 1) ^ D :=
      ht₁'le.trans (ht₁.trans (Nat.mul_le_mul_left _ hp1))
    have hgxD : (g x).length ≤ Cg_len * (x.length + 1) ^ D :=
      hgx.trans (Nat.mul_le_mul_left _ hpg)
    have ht2D : t₂' ≤ C₂ * (Cg_len + 1) ^ D₂ * (x.length + 1) ^ D :=
      ht2b.trans (Nat.mul_le_mul_left _ hp2)
    have hCmul : C * (x.length + 1) ^ D =
        C₁ * (x.length + 1) ^ D + 2 * (Cg_len * (x.length + 1) ^ D) +
        C₂ * (Cg_len + 1) ^ D₂ * (x.length + 1) ^ D + 4 * (x.length + 1) ^ D := by
      dsimp [C]; ring
    dsimp [T]
    omega
  refine ⟨T, hTle, ?_⟩
  -- Phase 1: embed M₁
  have hmatch1 : ∀ k, (initCfg M x).stk (.left k) = (initCfg M₁ x).stk k := by
    intro k
    by_cases hk : k = M₁.k₀
    · subst hk; simp [initCfg, M]
    · have hne : (CompK.left k : CompK M₁.K M₂.K) ≠ .left M₁.k₀ := fun h => hk (CompK.left.inj h)
      simp [initCfg, M, Function.update_of_ne hk, Function.update_of_ne hne]
  have hem1 := embed_runN M₁.prog M.prog CompK.left (fun _ _ h => CompK.left.inj h)
    CompL.left CompS.left π₁ (fun _ => rfl) .move1 (fun _ => rfl) h1exact (initCfg M x).stk hmatch1
  let c1 := runN M.prog t₁' (initCfg M x)
  obtain ⟨hc1l, _, hc1m, hc1out⟩ := hem1
  have hc1_eq : c1 = ⟨some .move1, c1.var, c1.stk⟩ := by
    rcases h : c1 with ⟨l', v', S'⟩
    have : l' = some .move1 := by change c1.l = some .move1 at hc1l; simpa [h] using hc1l
    subst this; rfl
  have hc1_k1 : c1.stk (.left M₁.k₁) = g x := (hc1m M₁.k₁).trans h1out
  have hc1_tmp : c1.stk .tmp = [] := by
    have h := hc1out .tmp (fun _ h => by cases h)
    simpa [c1, initCfg, M] using h
  have hc1_right : ∀ k, c1.stk (.right k) = [] := by
    intro k
    have h := hc1out (.right k) (fun _ h => by cases h)
    simpa [c1, initCfg, M] using h
  have hc1_left_empty : ∀ k, k ≠ M₁.k₁ → c1.stk (.left k) = [] := by
    intro k hk
    exact (hc1m k).trans (h1empty k hk)
  -- Phase 2: move1 (.left M₁.k₁ → .tmp)
  have hm1 := revMove_runN M.prog (.left M₁.k₁) .tmp (by intro h; cases h) .move1 .move2
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl c1.var c1.stk
  rw [hc1_k1] at hm1
  obtain ⟨v2, hv2⟩ := hm1
  let S2 := Function.update (Function.update c1.stk (.left M₁.k₁) []) .tmp ((g x).reverse ++ c1.stk .tmp)
  have hS2_tmp : S2 .tmp = (g x).reverse := by simp [S2, hc1_tmp]
  -- Phase 3: move2 (.tmp → .right M₂.k₀)
  have hm2 := revMove_runN M.prog .tmp (.right M₂.k₀) (by intro h; cases h) .move2 .enterRight
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v2 S2
  rw [hS2_tmp, List.length_reverse] at hm2
  obtain ⟨v3, hv3⟩ := hm2
  let S3 := Function.update (Function.update S2 .tmp []) (.right M₂.k₀)
    ((g x).reverse.reverse ++ S2 (.right M₂.k₀))
  have hS3_match : ∀ k, S3 (.right k) = (initCfg M₂ (g x)).stk k := by
    intro k
    by_cases hk : k = M₂.k₀
    · subst hk
      have hne1 : (CompK.right M₂.k₀ : CompK M₁.K M₂.K) ≠ .tmp := by intro h; cases h
      have hne2 : (CompK.right M₂.k₀ : CompK M₁.K M₂.K) ≠ .left M₁.k₁ := by intro h; cases h
      simp [S3, S2, initCfg, hc1_right]
    · have hne0 : (CompK.right k : CompK M₁.K M₂.K) ≠ .right M₂.k₀ := fun h => hk (CompK.right.inj h)
      have hne1 : (CompK.right k : CompK M₁.K M₂.K) ≠ .tmp := by intro h; cases h
      have hne2 : (CompK.right k : CompK M₁.K M₂.K) ≠ .left M₁.k₁ := by intro h; cases h
      simp [S3, S2, initCfg, Function.update_of_ne hk, Function.update_of_ne hne0,
        hc1_right]
  have hS3_nonright : ∀ k, (∀ k₂, CompK.right k₂ ≠ k) → S3 k = [] := by
    intro k hk
    cases k with
    | tmp => simp [S3]
    | right k₂ => exact absurd rfl (hk k₂)
    | left k₁ =>
      by_cases h1 : k₁ = M₁.k₁
      · subst h1; simp [S3, S2]
      · have hne : (CompK.left k₁ : CompK M₁.K M₂.K) ≠ .left M₁.k₁ := fun h => h1 (CompK.left.inj h)
        simp [S3, S2, Function.update_of_ne hne, hc1_left_empty k₁ h1]
  -- Phase 4: enterRight + embed M₂ + halt
  have hem2 := embed_runN M₂.prog M.prog CompK.right (fun _ _ h => CompK.right.inj h)
    CompL.right CompS.right π₂ (fun _ => rfl) .done (fun _ => rfl) h2exact S3 hS3_match
  let c4 := runN M.prog t₂' ⟨some (.right M₂.main), .right M₂.initVar, S3⟩
  obtain ⟨hc4l, _, hc4m, hc4out⟩ := hem2
  have hrun_all : runN M.prog T (initCfg M x) = ⟨none, c4.var, c4.stk⟩ := by
    dsimp [T]
    rw [runN_add M.prog (t₁' + ((g x).length + 1) + ((g x).length + 1) + 1 + t₂') 1,
      runN_add M.prog (t₁' + ((g x).length + 1) + ((g x).length + 1) + 1) t₂',
      runN_add M.prog (t₁' + ((g x).length + 1) + ((g x).length + 1)) 1,
      runN_add M.prog (t₁' + ((g x).length + 1)) ((g x).length + 1),
      runN_add M.prog t₁' ((g x).length + 1)]
    change runN M.prog 1 (runN M.prog t₂' (runN M.prog 1
      (runN M.prog ((g x).length + 1) (runN M.prog ((g x).length + 1) c1)))) = _
    rw [hc1_eq, hv2, hv3]
    have henter : runN M.prog 1 ⟨some .enterRight, v3, S3⟩ =
        ⟨some (.right M₂.main), .right M₂.initVar, S3⟩ := rfl
    rw [henter]
    change runN M.prog 1 c4 = _
    have hc4_eq : c4 = ⟨some .done, c4.var, c4.stk⟩ := by
      rcases h : c4 with ⟨l', v', S'⟩
      have : l' = some .done := by change c4.l = some .done at hc4l; simpa [h] using hc4l
      subst this; rfl
    rw [hc4_eq]
    rfl
  rw [hrun_all]
  refine ⟨rfl, (hc4m M₂.k₁).trans h2out, fun k hk => ?_⟩
  cases k with
  | right k₂ =>
    have hne : k₂ ≠ M₂.k₁ := fun h => hk (congrArg CompK.right h)
    exact (hc4m k₂).trans (h2empty k₂ hne)
  | left k₁ =>
    rw [hc4out (.left k₁) (fun _ h => by cases h)]
    exact hS3_nonright (.left k₁) (fun _ h => by cases h)
  | tmp =>
    rw [hc4out .tmp (fun _ h => by cases h)]
    exact hS3_nonright .tmp (fun _ h => by cases h)

/-! ## Tuple encoding and Cobham soundness interface -/

/-- Pack a fixed-arity tuple of bitstrings into a single bitstring via `packPair`. -/
def packTuple : ∀ {m : ℕ}, (Fin m → List Bool) → List Bool
  | 0, _ => []
  | _ + 1, v => packPair (v 0) (packTuple (Fin.tail v))

/-- Unpack a single bitstring into a fixed-arity tuple via `unpackFst`/`unpackSnd`. -/
def unpackTuple : ∀ (m : ℕ), List Bool → (Fin m → List Bool)
  | 0, _ => Fin.elim0
  | m + 1, x => Fin.cons (unpackFst x) (unpackTuple m (unpackSnd x))

@[simp] theorem unpackTuple_packTuple {m : ℕ} (v : Fin m → List Bool) :
    unpackTuple m (packTuple v) = v := by
  induction m with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [unpackTuple, packTuple]
    · intro j
      simp [unpackTuple, packTuple, ih (Fin.tail v), Fin.tail]

/-- Exact machine-level closure obligations needed to complete Cobham soundness
into `CleanPolyTM` (pairing, 3-way branching, `unpackFst`/`unpackSnd`, and
single-state polynomial-length-bounded iteration). -/
def CleanPolyTMClosures : Prop :=
  CleanPolyTM unpackFst ∧
  CleanPolyTM unpackSnd ∧
  (∀ f g : List Bool → List Bool, CleanPolyTM f → CleanPolyTM g →
    CleanPolyTM (fun x => packPair (f x) (g x))) ∧
  (∀ c f₀ f₁ f₂ : List Bool → List Bool,
    CleanPolyTM c → CleanPolyTM f₀ → CleanPolyTM f₁ → CleanPolyTM f₂ →
    CleanPolyTM (fun x => match c x with
      | [] => f₀ x | false :: _ => f₁ x | true :: _ => f₂ x)) ∧
  (∀ (base step0 step1 : List Bool → List Bool) (C D : ℕ),
    CleanPolyTM base → CleanPolyTM step0 → CleanPolyTM step1 →
    (∀ clock env,
      (recBits (fun _ : Fin 1 → List Bool => base env)
        (fun w => step0 (packPair (w 0) (packPair (w 1) (w 2))))
        (fun w => step1 (packPair (w 0) (packPair (w 1) (w 2))))
        clock ![env]).length ≤ C * (clock.length + env.length + 1) ^ D) →
    CleanPolyTM (fun x =>
      recBits (fun _ : Fin 1 → List Bool => base (unpackSnd x))
        (fun w => step0 (packPair (w 0) (packPair (w 1) (w 2))))
        (fun w => step1 (packPair (w 0) (packPair (w 1) (w 2))))
        (unpackFst x) ![unpackSnd x]))

/-- Every `BitPoly` function of any arity compiles to a `CleanPolyTM`
operating on `packTuple`, given the 5 elementary machine closures above. -/
theorem BitPoly.toCleanPolyTM (hcl : CleanPolyTMClosures)
    {m : ℕ} {f : (Fin m → List Bool) → List Bool} (hf : BitPoly f) :
    CleanPolyTM (fun x => f (unpackTuple m x)) := by
  rcases hcl with ⟨hFst, hSnd, hPair, hCond, hRec⟩
  have hproj : ∀ (k : ℕ) (i : Fin k), CleanPolyTM (fun x => unpackTuple k x i) := by
    intro k
    induction k with
    | zero => intro i; exact Fin.elim0 i
    | succ k ih =>
      intro i
      refine Fin.cases ?_ ?_ i
      · exact hFst
      · intro j
        exact CleanPolyTM.comp hSnd (ih j)
  have hpack : ∀ (r : ℕ) (hs : Fin r → List Bool → List Bool),
      (∀ i, CleanPolyTM (hs i)) → CleanPolyTM (fun x => packTuple (fun i => hs i x)) := by
    intro r
    induction r with
    | zero =>
      intro _ _
      exact CleanPolyTM.nil
    | succ r ih =>
      intro hs hhs
      exact hPair _ _ (hhs 0) (ih (fun j => hs j.succ) (fun j => hhs j.succ))
  induction hf with
  | @proj m i => exact hproj m i
  | nil => exact CleanPolyTM.nil
  | cons b _ ih => exact CleanPolyTM.comp ih (CleanPolyTM.cons b)
  | tail _ ih => exact CleanPolyTM.comp ih CleanPolyTM.tail
  | cond _ _ _ _ ihc ih0 ih1 ih2 => exact hCond _ _ _ _ ihc ih0 ih1 ih2
  | @comp m r g hs _ _ ihg ihhs =>
    have hp := hpack r (fun i x => hs i (unpackTuple m x)) ihhs
    have hcomp := CleanPolyTM.comp hp ihg
    simpa only [unpackTuple_packTuple] using hcomp
  | @boundedRec m base step0 step1 C D _ _ _ hlen ihb ih0 ih1 =>
    let base1 : List Bool → List Bool := fun env => base (unpackTuple m env)
    let step0_1 : List Bool → List Bool := fun w => step0 (unpackTuple (m + 2) w)
    let step1_1 : List Bool → List Bool := fun w => step1 (unpackTuple (m + 2) w)
    have hrec_eq : ∀ clock env,
        recBits (fun _ : Fin 1 → List Bool => base1 env)
          (fun w => step0_1 (packPair (w 0) (packPair (w 1) (w 2))))
          (fun w => step1_1 (packPair (w 0) (packPair (w 1) (w 2))))
          clock ![env] =
        recBits base step0 step1 clock (unpackTuple m env) := by
      intro clock env
      induction clock with
      | nil => rfl
      | cons b cs ih =>
        have hup : ∀ a, unpackTuple (m + 2) (packPair cs (packPair a env)) =
            Fin.cons cs (Fin.cons a (unpackTuple m env)) := by
          intro a
          funext i
          refine Fin.cases ?_ ?_ i
          · simp [unpackTuple]
          · intro j
            refine Fin.cases ?_ ?_ j
            · simp [unpackTuple]
            · intro l
              simp [unpackTuple]
        cases b <;> (
          simp only [recBits, ih, step0_1, step1_1]
          exact congrArg _ (hup _))
    have htuple_le : ∀ (k : ℕ) (s : List Bool), tupleLen (unpackTuple k s) ≤ s.length := by
      intro k
      induction k with
      | zero => intro s; simp [tupleLen]
      | succ k ih =>
        intro s
        have hsum : tupleLen (unpackTuple (k + 1) s) =
            (unpackFst s).length + tupleLen (unpackTuple k (unpackSnd s)) := by
          simp [unpackTuple, tupleLen_cons]
        rw [hsum]
        have h1 := ih (unpackSnd s)
        have hfs : (unpackFst s).length + (unpackSnd s).length ≤ s.length := by
          unfold unpackFst unpackSnd
          simp only [List.length_take, List.length_drop]
          omega
        omega
    have hlen1 : ∀ clock env,
        (recBits (fun _ : Fin 1 → List Bool => base1 env)
          (fun w => step0_1 (packPair (w 0) (packPair (w 1) (w 2))))
          (fun w => step1_1 (packPair (w 0) (packPair (w 1) (w 2))))
          clock ![env]).length ≤ C * (clock.length + env.length + 1) ^ D := by
      intro clock env
      rw [hrec_eq]
      have ht := htuple_le m env
      exact (hlen clock (unpackTuple m env)).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D))
    have hres := hRec base1 step0_1 step1_1 C D ihb ih0 ih1 hlen1
    simpa only [hrec_eq, unpackTuple, Fin.cons_zero, Fin.tail_cons] using hres

/-- Unary Cobham soundness corollary. -/
theorem BitPoly.toCleanPolyTM_unary (hcl : CleanPolyTMClosures)
    {f : (Fin 1 → List Bool) → List Bool} (hf : BitPoly f) :
    CleanPolyTM (fun x => f ![x]) := by
  have h1 := BitPoly.toCleanPolyTM hcl hf
  have hwrap : CleanPolyTM (fun x => packPair x []) :=
    hcl.2.2.1 (fun x => x) (fun _ => []) CleanPolyTM.id CleanPolyTM.nil
  have hcomp := CleanPolyTM.comp hwrap h1
  have heq : (fun x => f (unpackTuple 1 (packPair x []))) = (fun x => f ![x]) := by
    funext x
    congr 1
    funext i
    fin_cases i
    simp [unpackTuple]
  rwa [heq] at hcomp

end BitStackTM
end EntropyGames.TM2
