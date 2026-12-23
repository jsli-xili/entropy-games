/-
Copyright (c) 2026 Jiashuo Li and Haoran Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EntropyGames.TM2.BitStackToFinTM2

/-!
# Simultaneous bit-time and peak total stack space on `Turing.FinTM2`

Space counts the total number of symbols across all stacks of every
configuration along a terminating `Turing.FinTM2` execution. Because every
`BitStackMachine` instruction pushes at most `maxPushes M` symbols per step,
any polynomial-time `BitPoly` function is realized by a `FiniteAlphabetMachine`
in simultaneous polynomial bit-time and polynomial peak total stack space.
-/

namespace EntropyGames.TM2
namespace BitStackTM

open BitPolyAlgebra

/-- Exact total symbol count across all stacks of a Mathlib `FinTM2` configuration. -/
def tm2CfgSpace (tm : Turing.FinTM2) (c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ) : ℕ :=
  letI := tm.kFin
  ∑ k : tm.K, (c.stk k).length

/-- Simultaneous bit-time and peak total stack-space witness on Mathlib's `Turing.FinTM2`. -/
structure TM2OutputsInTimeSpace (tm : Turing.FinTM2)
    (l : List (tm.Γ tm.k₀)) (o : Option (List (tm.Γ tm.k₁))) (T S : ℕ) where
  toTime : Turing.TM2OutputsInTime tm l o T
  space_le : ∀ s ≤ toTime.steps, ∀ c,
    (flip bind tm.step)^[s] (some (Turing.initList tm l)) = some c →
    tm2CfgSpace tm c ≤ S

/-- Exact total bit count across all stacks of a `BitStackMachine` configuration. -/
def cfgSpace (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ) : ℕ :=
  ∑ k : M.K, (c.stk k).length

theorem runN_cfgSpace_le (M : BitStackMachine) (t : ℕ) (c : Cfg M.K M.Λ M.σ) :
    cfgSpace M (runN M.prog t c) ≤ cfgSpace M c + Fintype.card M.K * (maxPushes M * t) := by
  unfold cfgSpace
  calc ∑ k : M.K, ((runN M.prog t c).stk k).length
      ≤ ∑ k : M.K, ((c.stk k).length + maxPushes M * t) :=
        Finset.sum_le_sum fun k _ => runN_stk_length_le M t c k
    _ = (∑ k : M.K, (c.stk k).length) + ∑ _k : M.K, (maxPushes M * t) :=
        Finset.sum_add_distrib
    _ = (∑ k : M.K, (c.stk k).length) + Fintype.card M.K * (maxPushes M * t) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private theorem stepAux_toTM2Stmt_space {K Λ σ : Type} [DecidableEq K]
    (initVar : σ) (q : Stmt K Λ σ) (v : σ) (S : K → List Bool) :
    Turing.TM2.stepAux (toTM2Stmt initVar q) v S =
      toTM2Cfg initVar (stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih => exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih => exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases hf : f v
    · simp only [toTM2Stmt, Turing.TM2.stepAux, stepAux, hf, Bool.cond_false, Bool.false_eq_true,
        ↓reduceIte]
      exact ih₂ v S
    · simp only [toTM2Stmt, Turing.TM2.stepAux, stepAux, hf, Bool.cond_true, ↓reduceIte]
      exact ih₁ v S
  | goto f => rfl
  | halt => rfl

private theorem evals_prefix_of_haltsExact (M : BitStackMachine) {t : ℕ}
    {c c_end : Cfg M.K M.Λ M.σ} (hhalt : HaltsExact M.prog t c c_end) :
    ∀ s ≤ t,
      (flip bind (toFinTM2 M).step)^[s] (some (toTM2Cfg M.initVar c)) =
        some (toTM2Cfg M.initVar (runN M.prog s c)) := by
  intro s hs
  induction s generalizing t c with
  | zero => rfl
  | succ s ih =>
    rcases hhalt with ⟨hrun, hnone, hlt⟩
    have hne0 : c.l ≠ none := hlt 0 (by omega)
    cases c with
    | mk l v S =>
      cases l with
      | none => exact absurd rfl hne0
      | some lab =>
        cases t with
        | zero => omega
        | succ t =>
          rw [Function.iterate_succ_apply]
          have hstep :
              (flip bind (toFinTM2 M).step) (some (toTM2Cfg M.initVar ⟨some lab, v, S⟩)) =
                some (toTM2Cfg M.initVar (stepAux (M.prog lab) v S)) := by
            change Turing.TM2.step (toFinTM2 M).m ⟨some lab, v, S⟩ = _
            simp only [Turing.TM2.step, toFinTM2]
            rw [stepAux_toTM2Stmt_space]
          rw [hstep]
          have hhalt' : HaltsExact M.prog t (stepAux (M.prog lab) v S) c_end := by
            refine ⟨hrun, hnone, fun r hr => ?_⟩
            exact hlt (r + 1) (Nat.succ_lt_succ hr)
          rw [runN_step_some]
          exact ih hhalt' (by omega)

private theorem toTM2Cfg_initCfg_space (M : BitStackMachine) (x : List Bool) :
    toTM2Cfg M.initVar (initCfg M x) = Turing.initList (toFinTM2 M) x := by
  unfold toTM2Cfg initCfg Turing.initList toFinTM2
  simp only
  congr 1
  funext k
  by_cases hk : k = M.k₀
  · subst hk; simp
  · simp [hk]

private theorem toTM2Cfg_halt_space (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ)
    (hnone : c.l = none) (hclean : ∀ k, k ≠ M.k₁ → c.stk k = []) :
    toTM2Cfg M.initVar c = Turing.haltList (toFinTM2 M) (c.stk M.k₁) := by
  unfold toTM2Cfg Turing.haltList toFinTM2
  simp only [hnone]
  congr 1
  funext k
  by_cases hk : k = M.k₁
  · subst hk; simp
  · simp only [hk, ↓reduceDIte]; exact hclean k hk

private theorem cfgSpace_initCfg (M : BitStackMachine) (x : List Bool) :
    cfgSpace M (initCfg M x) = x.length := by
  unfold cfgSpace initCfg
  rw [Finset.sum_eq_single M.k₀]
  · simp
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ M.k₀) h

private theorem tm2CfgSpace_toTM2Cfg (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ) :
    tm2CfgSpace (toFinTM2 M) (toTM2Cfg M.initVar c) = cfgSpace M c := by
  unfold tm2CfgSpace cfgSpace toTM2Cfg toFinTM2
  congr 1

/-- Every `CleanPolyTM f` is realized in simultaneous polynomial bit-time and
polynomial peak total stack space by a `FiniteAlphabetMachine`. -/
theorem cleanPolyTM_to_polyBitTM2_time_space {f : List Bool → List Bool} (hf : CleanPolyTM f) :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T S : ℕ),
        C * (x.length + 1) ^ D ≤ T →
        C * (x.length + 1) ^ D ≤ S →
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f x).map M.outputAlphabet.invFun))
          T S) := by
  rcases hf with ⟨M, C₀, D₀, hM⟩
  let Kmul := Fintype.card M.K * maxPushes M
  let C := (C₀ + 1) * (Kmul + 1) + 1
  let D := D₀ + 1
  refine ⟨toFiniteAlphabetMachine M, C, D, fun x T S hT hS => ?_⟩
  rcases hM x with ⟨t, ht, hnone, hout, hclean⟩
  obtain ⟨t', ht'le, hexact⟩ := exists_haltsExact M.prog hnone
  have hpow_le : (x.length + 1) ^ D₀ ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ D₀)
  have hlen_le : x.length ≤ (x.length + 1) ^ D := by
    calc x.length ≤ x.length + 1 := Nat.le_succ _
      _ = (x.length + 1) ^ 1 := (pow_one _).symm
      _ ≤ (x.length + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have hC₀_le : C₀ ≤ C := by
    dsimp [C]
    calc C₀ ≤ C₀ + 1 := Nat.le_succ _
      _ ≤ (C₀ + 1) * (Kmul + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      _ ≤ (C₀ + 1) * (Kmul + 1) + 1 := Nat.le_succ _
  have h1KC_le : 1 + Kmul * C₀ ≤ C := by
    dsimp [C]
    have hmul : Kmul * C₀ ≤ (C₀ + 1) * (Kmul + 1) := by
      calc Kmul * C₀ = C₀ * Kmul := Nat.mul_comm _ _
        _ ≤ (C₀ + 1) * (Kmul + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have ht_le_C : t ≤ C * (x.length + 1) ^ D := by
    calc t ≤ C₀ * (x.length + 1) ^ D₀ := ht
      _ ≤ C₀ * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hpow_le
      _ ≤ C * (x.length + 1) ^ D := Nat.mul_le_mul_right _ hC₀_le
  have ht'_le_T : t' ≤ T := (ht'le.trans ht_le_C).trans hT
  have heval :
      (flip bind (toFinTM2 M).step)^[t'] (some (Turing.initList (toFinTM2 M) x)) =
        some (Turing.haltList (toFinTM2 M) (f x)) := by
    rw [← toTM2Cfg_initCfg_space M x]
    have hpref := evals_prefix_of_haltsExact M hexact t' (le_refl t')
    rw [hexact.1, toTM2Cfg_halt_space M _ hnone hclean, hout] at hpref
    exact hpref
  have hmap_in : x.map (toFiniteAlphabetMachine M).inputAlphabet.invFun = x := by
    simp [toFiniteAlphabetMachine]
  have hmap_out : (f x).map (toFiniteAlphabetMachine M).outputAlphabet.invFun = f x := by
    simp [toFiniteAlphabetMachine]
  rw [hmap_in, hmap_out]
  refine ⟨{
    toTime := {
      steps := t'
      evals_in_steps := by
        change (flip bind (toFinTM2 M).step)^[t'] (some (Turing.initList (toFinTM2 M) x)) =
          some (Turing.haltList (toFinTM2 M) (f x))
        exact heval
      steps_le_m := ht'_le_T
    }
    space_le := fun s hs c hc => by
      have hpref := evals_prefix_of_haltsExact M hexact s hs
      rw [toTM2Cfg_initCfg_space M x] at hpref
      have hc' : (flip bind (toFinTM2 M).step)^[s] (some (Turing.initList (toFinTM2 M) x)) = some c := hc
      have hc_eq : c = toTM2Cfg M.initVar (runN M.prog s (initCfg M x)) :=
        Option.some.inj (hc'.symm.trans hpref)
      rw [hc_eq]
      change tm2CfgSpace (toFinTM2 M) (toTM2Cfg M.initVar (runN M.prog s (initCfg M x))) ≤ S
      rw [tm2CfgSpace_toTM2Cfg]
      have hsp := runN_cfgSpace_le M s (initCfg M x)
      rw [cfgSpace_initCfg] at hsp
      have hs_le_t : s ≤ t := hs.trans ht'le
      have hKs : Kmul * s ≤ Kmul * (C₀ * (x.length + 1) ^ D) :=
        Nat.mul_le_mul_left Kmul (hs_le_t.trans (ht.trans (Nat.mul_le_mul_left C₀ hpow_le)))
      have hbound : x.length + Kmul * s ≤ C * (x.length + 1) ^ D := by
        calc x.length + Kmul * s
            ≤ (x.length + 1) ^ D + Kmul * (C₀ * (x.length + 1) ^ D) := Nat.add_le_add hlen_le hKs
          _ = (1 + Kmul * C₀) * (x.length + 1) ^ D := by ring
          _ ≤ C * (x.length + 1) ^ D := Nat.mul_le_mul_right _ h1KC_le
      have hsp' : cfgSpace M (runN M.prog s (initCfg M x)) ≤ x.length + Kmul * s := by
        simpa [Kmul, Nat.mul_assoc] using hsp
      exact hsp'.trans (hbound.trans hS)
  }⟩

/-- Unconditional Cobham soundness theorem into `FiniteAlphabetMachine` with
simultaneous polynomial bit-time and polynomial peak total stack space. -/
theorem bitPoly_soundness_time_space
    {f : (Fin 1 → List Bool) → List Bool} (hf : BitPoly f) :
    ∃ (M : FiniteAlphabetMachine) (C D : ℕ),
      ∀ (x : List Bool) (T S : ℕ),
        C * (x.length + 1) ^ D ≤ T →
        C * (x.length + 1) ^ D ≤ S →
        Nonempty (TM2OutputsInTimeSpace M.tm
          (x.map M.inputAlphabet.invFun)
          (some ((f ![x]).map M.outputAlphabet.invFun))
          T S) :=
  cleanPolyTM_to_polyBitTM2_time_space (BitPoly.toCleanPolyTM_unary cleanPolyTMClosures hf)

end BitStackTM
end EntropyGames.TM2
