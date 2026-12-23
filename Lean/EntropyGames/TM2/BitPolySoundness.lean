/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/
import EntropyGames.TM2.BitPolyClosures
import Mathlib.Tactic.DeriveFintype

/-! # Soundness of the polynomial-time bitstring algebra

Branching and bounded recursion preserve `CleanPolyTM`. The resulting
closure theorem realizes unary `BitPoly` functions on `Turing.FinTM2`
with finite stack alphabets and polynomial bit-time.
-/
namespace EntropyGames.TM2

namespace BitStackTM

open BitPolyAlgebra

private theorem runN_chain {K Λ σ : Type} [DecidableEq K] (M : Λ → Stmt K Λ σ)
    {a b : ℕ} {c₁ c₂ c₃ : Cfg K Λ σ}
    (h1 : runN M a c₁ = c₂) (h2 : runN M b c₂ = c₃) :
    runN M (a + b) c₁ = c₃ := by
  rw [runN_add, h1, h2]

/-! ## 2-way and 3-way branching (`CleanPolyTM.cond2`, `CleanPolyTM.cond`) -/

private inductive Cond2K (Kc Kf Kt : Type) : Type
  | kc (k : Kc)
  | kf (k : Kf)
  | kt (k : Kt)
  | k0 | k1 | save | tmp
  deriving DecidableEq, Fintype


private inductive Cond2L (Λc Λf Λt : Type) : Type
  | dup1 | dup2 | enterC | lc (l : Λc) | peekC | drainC | dispatch
  | mvF1 | mvF2 | enterF | lf (l : Λf) | outF1 | outF2
  | mvT1 | mvT2 | enterT | lt (l : Λt) | outT1 | outT2
  | done
  deriving DecidableEq, Fintype


private inductive Cond2S (σc σf σt : Type) : Type
  | sc (s : σc)
  | sf (s : σf)
  | st (s : σt)
  | ctrl (tag : Bool) (o : OptBit)
  deriving Fintype


/-- 2-way branching on whether `c x` starts with `true`. -/
theorem CleanPolyTM.cond2 {c f_false f_true : List Bool → List Bool}
    (hc : CleanPolyTM c) (hf : CleanPolyTM f_false) (ht : CleanPolyTM f_true) :
    CleanPolyTM (fun x => match c x with | true :: _ => f_true x | _ => f_false x) := by
  obtain ⟨Cc_len, Dc_len, hclen⟩ := CleanPolyTM.length_poly hc
  obtain ⟨Cf_len, Df_len, hflen⟩ := CleanPolyTM.length_poly hf
  obtain ⟨Ct_len, Dt_len, htlen⟩ := CleanPolyTM.length_poly ht
  rcases hc with ⟨Mc, Cc, Dc, hMc⟩
  rcases hf with ⟨Mf, Cf, Df, hMf⟩
  rcases ht with ⟨Mt, Ct, Dt, hMt⟩
  let πc : Cond2S Mc.σ Mf.σ Mt.σ → Mc.σ := fun s => match s with | .sc v => v | _ => Mc.initVar
  let πf : Cond2S Mc.σ Mf.σ Mt.σ → Mf.σ := fun s => match s with | .sf v => v | _ => Mf.initVar
  let πt : Cond2S Mc.σ Mf.σ Mt.σ → Mt.σ := fun s => match s with | .st v => v | _ => Mt.initVar
  let getTag : Cond2S Mc.σ Mf.σ Mt.σ → Bool := fun s => match s with | .ctrl b _ => b | _ => false
  let setO : Cond2S Mc.σ Mf.σ Mt.σ → Option Bool → Cond2S Mc.σ Mf.σ Mt.σ :=
    fun s o => .ctrl (getTag s) o
  let isS : Cond2S Mc.σ Mf.σ Mt.σ → Bool :=
    fun s => match s with | .ctrl _ (some _) => true | _ => false
  let getB : Cond2S Mc.σ Mf.σ Mt.σ → Bool :=
    fun s => match s with | .ctrl _ (some b) => b | _ => false
  let setTagFromHead : Cond2S Mc.σ Mf.σ Mt.σ → Option Bool → Cond2S Mc.σ Mf.σ Mt.σ :=
    fun _ o => .ctrl (match o with | some true => true | _ => false) none
  let M : BitStackMachine :=
    { K := Cond2K Mc.K Mf.K Mt.K
      k₀ := .k0
      k₁ := .k1
      k_ne := by intro h; cases h
      Λ := Cond2L Mc.Λ Mf.Λ Mt.Λ
      main := .dup1
      σ := Cond2S Mc.σ Mf.σ Mt.σ
      initVar := .ctrl false none
      prog := fun l =>
        match l with
        | .dup1 => revMoveStmt .k0 .tmp .dup1 .dup2 setO isS getB
        | .dup2 => revDupStmt .tmp (.kc Mc.k₀) .save .dup2 .enterC setO isS getB
        | .enterC => .load (fun _ => .sc Mc.initVar) (.goto fun _ => .lc Mc.main)
        | .lc lc => liftStmt Cond2K.kc Cond2L.lc Cond2S.sc πc .peekC (Mc.prog lc)
        | .peekC => .peek (.kc Mc.k₁) setTagFromHead (.goto fun _ => .drainC)
        | .drainC => drainStmt (.kc Mc.k₁) .drainC .dispatch setO isS
        | .dispatch => .branch getTag (.goto fun _ => .mvT1) (.goto fun _ => .mvF1)
        | .mvF1 => revMoveStmt .save .tmp .mvF1 .mvF2 setO isS getB
        | .mvF2 => revMoveStmt .tmp (.kf Mf.k₀) .mvF2 .enterF setO isS getB
        | .enterF => .load (fun _ => .sf Mf.initVar) (.goto fun _ => .lf Mf.main)
        | .lf lf => liftStmt Cond2K.kf Cond2L.lf Cond2S.sf πf .outF1 (Mf.prog lf)
        | .outF1 => revMoveStmt (.kf Mf.k₁) .tmp .outF1 .outF2 setO isS getB
        | .outF2 => revMoveStmt .tmp .k1 .outF2 .done setO isS getB
        | .mvT1 => revMoveStmt .save .tmp .mvT1 .mvT2 setO isS getB
        | .mvT2 => revMoveStmt .tmp (.kt Mt.k₀) .mvT2 .enterT setO isS getB
        | .enterT => .load (fun _ => .st Mt.initVar) (.goto fun _ => .lt Mt.main)
        | .lt lt => liftStmt Cond2K.kt Cond2L.lt Cond2S.st πt .outT1 (Mt.prog lt)
        | .outT1 => revMoveStmt (.kt Mt.k₁) .tmp .outT1 .outT2 setO isS getB
        | .outT2 => revMoveStmt .tmp .k1 .outT2 .done setO isS getB
        | .done => .halt }
  let D := max (max (max Dc Df) (max Dt Dc_len)) (max (max Df_len Dt_len) 1)
  let C := Cc + Cf + Ct + Cc_len + 2 * Cf_len + 2 * Ct_len + 16
  refine ⟨M, C, D, fun x => ?_⟩
  rcases hMc x with ⟨tc, htc, hcnone, hcout, hcempty⟩
  obtain ⟨tc', htc'le, hcexact⟩ := exists_haltsExact Mc.prog hcnone
  have hdrain_tag : ∀ (b : Bool) (S : Cond2K Mc.K Mf.K Mt.K → List Bool),
      ∃ o', runN M.prog ((S (.kc Mc.k₁)).length + 1) ⟨some .drainC, .ctrl b none, S⟩ =
        ⟨some .dispatch, .ctrl b o', Function.update S (.kc Mc.k₁) []⟩ := by
    intro b S
    generalize hxs : S (.kc Mc.k₁) = xs
    have hloop : ∀ (xs : List Bool) (o : OptBit) (S : Cond2K Mc.K Mf.K Mt.K → List Bool),
        S (.kc Mc.k₁) = xs →
        ∃ o', runN M.prog (xs.length + 1) ⟨some .drainC, .ctrl b o, S⟩ =
          ⟨some .dispatch, .ctrl b o', Function.update S (.kc Mc.k₁) []⟩ := by
      intro xs
      induction xs with
      | nil =>
        intro o S hS
        refine ⟨none, ?_⟩
        rw [List.length_nil, zero_add, runN_step_some]
        have hprog : M.prog .drainC = drainStmt (.kc Mc.k₁) .drainC .dispatch setO isS := rfl
        rw [hprog]
        simp only [drainStmt, stepAux, hS, List.head?_nil, List.tail_nil, setO, getTag, isS,
          Bool.false_eq_true, ↓reduceIte, runN_zero]
      | cons a as ih =>
        intro o S hS
        rw [List.length_cons, Nat.succ_add, runN_step_some]
        have hprog : M.prog .drainC = drainStmt (.kc Mc.k₁) .drainC .dispatch setO isS := rfl
        rw [hprog]
        simp only [drainStmt, stepAux, hS, List.head?_cons, List.tail_cons, setO, getTag, isS,
          ↓reduceIte]
        obtain ⟨o', ho'⟩ := ih (some a) (Function.update S (.kc Mc.k₁) as) (Function.update_self _ _ _)
        refine ⟨o', ?_⟩
        rw [ho']
        congr 1
        simp [Function.update_idem]
    exact hloop xs none S hxs
  let S₀ := (initCfg M x).stk
  have hd1 := revMove_runN M.prog .k0 .tmp (by intro h; cases h) .dup1 .dup2
    setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (.ctrl false none) S₀
  have hS0_k0 : S₀ .k0 = x := by simp [S₀, initCfg, M]
  rw [hS0_k0] at hd1
  obtain ⟨v1, hv1⟩ := hd1
  let S₁ := Function.update (Function.update S₀ .k0 []) .tmp (x.reverse ++ S₀ .tmp)
  have hS1_tmp : S₁ .tmp = x.reverse := by simp [S₁, S₀, initCfg, M]
  have hd2 := revDup_runN M.prog .tmp (.kc Mc.k₀) .save
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    .dup2 .enterC setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
  rw [hS1_tmp, List.length_reverse] at hd2
  obtain ⟨v2, hv2⟩ := hd2
  let S₂ := Function.update
    (Function.update (Function.update S₁ .tmp []) (.kc Mc.k₀) (x.reverse.reverse ++ S₁ (.kc Mc.k₀)))
    .save (x.reverse.reverse ++ S₁ .save)
  have hmatchC : ∀ k, S₂ (.kc k) = (initCfg Mc x).stk k := by
    intro k
    by_cases hk : k = Mc.k₀
    · subst hk; simp [S₂, S₁, S₀, initCfg, M]
    · have hne : (Cond2K.kc k : Cond2K Mc.K Mf.K Mt.K) ≠ .kc Mc.k₀ := fun h => hk (Cond2K.kc.inj h)
      simp [S₂, S₁, S₀, initCfg, M, Function.update_of_ne hk, Function.update_of_ne hne]
  have hemC := embed_runN Mc.prog M.prog Cond2K.kc (fun _ _ h => Cond2K.kc.inj h)
    Cond2L.lc Cond2S.sc πc (fun _ => rfl) .peekC (fun _ => rfl) hcexact S₂ hmatchC
  let c3 := runN M.prog tc' ⟨some (.lc Mc.main), .sc Mc.initVar, S₂⟩
  obtain ⟨hc3l, _, hc3m, hc3out⟩ := hemC
  have hc3_out : c3.stk (.kc Mc.k₁) = c x := (hc3m Mc.k₁).trans hcout
  let tag : Bool := match c x with | true :: _ => true | _ => false
  have hpeek_eq : runN M.prog 1 ⟨some .peekC, c3.var, c3.stk⟩ =
      ⟨some .drainC, .ctrl tag none, c3.stk⟩ := by
    simp only [runN_step_some, runN_zero, M, stepAux, setTagFromHead, hc3_out]
    cases hcx : c x with
    | nil => simp [tag, hcx]
    | cons b bs => cases b <;> simp [tag, hcx]
  obtain ⟨od, hdrain⟩ := hdrain_tag tag c3.stk
  rw [hc3_out] at hdrain
  let S₄ := Function.update c3.stk (.kc Mc.k₁) []
  have hc3out' : ∀ k, (∀ k', Cond2K.kc k' ≠ k) → c3.stk k = S₂ k := hc3out
  have hS4_save : S₄ .save = x := by
    dsimp only [S₄]
    rw [Function.update_of_ne (by intro h; cases h)]
    rw [hc3out' .save (fun _ h => by cases h)]
    simp [S₂, S₁, S₀, initCfg, M]
  have hS4_empty : ∀ k, k ≠ .save → S₄ k = [] := by
    intro k hk
    cases k with
    | save => exact absurd rfl hk
    | kc k₁ =>
      by_cases h1 : k₁ = Mc.k₁
      · subst h1; simp [S₄]
      · have hne : (Cond2K.kc k₁ : Cond2K Mc.K Mf.K Mt.K) ≠ .kc Mc.k₁ := fun h => h1 (Cond2K.kc.inj h)
        simp only [S₄, Function.update_of_ne hne]; exact (hc3m k₁).trans (hcempty k₁ h1)
    | kf k₂ =>
      dsimp only [S₄]; rw [Function.update_of_ne (by intro h; cases h)]
      rw [hc3out' (.kf k₂) (fun _ h => by cases h)]
      simp [S₂, S₁, S₀, initCfg, M]
    | kt k₃ =>
      dsimp only [S₄]; rw [Function.update_of_ne (by intro h; cases h)]
      rw [hc3out' (.kt k₃) (fun _ h => by cases h)]
      simp [S₂, S₁, S₀, initCfg, M]
    | k0 =>
      dsimp only [S₄]; rw [Function.update_of_ne (by intro h; cases h)]
      rw [hc3out' .k0 (fun _ h => by cases h)]
      simp [S₂, S₁]
    | k1 =>
      dsimp only [S₄]; rw [Function.update_of_ne (by intro h; cases h)]
      rw [hc3out' .k1 (fun _ h => by cases h)]
      simp [S₂, S₁, S₀, initCfg, M]
    | tmp =>
      dsimp only [S₄]; rw [Function.update_of_ne (by intro h; cases h)]
      rw [hc3out' .tmp (fun _ h => by cases h)]
      simp [S₂]
  have hprefix : runN M.prog ((x.length + 1) + (x.length + 1) + 1 + tc' + 1 + ((c x).length + 1)) (initCfg M x) =
      ⟨some .dispatch, .ctrl tag od, S₄⟩ := by
    have heC : runN M.prog 1 ⟨some .enterC, v2, S₂⟩ =
        ⟨some (.lc Mc.main), .sc Mc.initVar, S₂⟩ := rfl
    have hc3_eq : runN M.prog tc' ⟨some (.lc Mc.main), .sc Mc.initVar, S₂⟩ =
        ⟨some .peekC, c3.var, c3.stk⟩ := by
      have h : c3.l = some .peekC := hc3l; change c3 = _; rw [← h]
    exact runN_chain M.prog
      (runN_chain M.prog
        (runN_chain M.prog
          (runN_chain M.prog
            (runN_chain M.prog hv1 hv2) heC) hc3_eq) hpeek_eq) hdrain
  have hb : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hpow0 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hb
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ D := by
    simpa using Nat.pow_le_pow_right hb ((le_max_right _ 1).trans (le_max_right _ _))
  have hpc : (x.length + 1) ^ Dc ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hpf : (x.length + 1) ^ Df ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hpt : (x.length + 1) ^ Dt ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hpcl : (x.length + 1) ^ Dc_len ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hpfl : (x.length + 1) ^ Df_len ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have hptl : (x.length + 1) ^ Dt_len ≤ (x.length + 1) ^ D :=
    Nat.pow_le_pow_right hb (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
  have htcD : tc' ≤ Cc * (x.length + 1) ^ D := htc'le.trans (htc.trans (Nat.mul_le_mul_left _ hpc))
  have hcxD : (c x).length ≤ Cc_len * (x.length + 1) ^ D := (hclen x).trans (Nat.mul_le_mul_left _ hpcl)
  have hCmul : C * (x.length + 1) ^ D =
      Cc * (x.length + 1) ^ D + Cf * (x.length + 1) ^ D + Ct * (x.length + 1) ^ D +
      Cc_len * (x.length + 1) ^ D + 2 * (Cf_len * (x.length + 1) ^ D) +
      2 * (Ct_len * (x.length + 1) ^ D) + 16 * (x.length + 1) ^ D := by
    dsimp [C]; ring
  have runBranch :
      ∀ (Mb : BitStackMachine) (fb : List Bool → List Bool)
        (embK : Mb.K → Cond2K Mc.K Mf.K Mt.K) (hembK : Function.Injective embK)
        (embL : Mb.Λ → Cond2L Mc.Λ Mf.Λ Mt.Λ)
        (embS : Mb.σ → Cond2S Mc.σ Mf.σ Mt.σ) (πb : Cond2S Mc.σ Mf.σ Mt.σ → Mb.σ)
        (hπb : ∀ s, πb (embS s) = s)
        (lMv1 lMv2 lEnter lOut1 lOut2 : Cond2L Mc.Λ Mf.Λ Mt.Λ) (b : Bool),
        (∀ k, embK k ≠ .save ∧ embK k ≠ .tmp ∧ embK k ≠ .k1) →
        M.prog lMv1 = revMoveStmt .save .tmp lMv1 lMv2 setO isS getB →
        M.prog lMv2 = revMoveStmt .tmp (embK Mb.k₀) lMv2 lEnter setO isS getB →
        M.prog lEnter = Stmt.load (fun _ => embS Mb.initVar) (Stmt.goto (fun _ => embL Mb.main)) →
        (∀ l, M.prog (embL l) = liftStmt embK embL embS πb lOut1 (Mb.prog l)) →
        M.prog lOut1 = revMoveStmt (embK Mb.k₁) .tmp lOut1 lOut2 setO isS getB →
        M.prog lOut2 = revMoveStmt .tmp .k1 lOut2 .done setO isS getB →
        runN M.prog 1 ⟨some .dispatch, .ctrl b od, S₄⟩ = ⟨some lMv1, .ctrl b od, S₄⟩ →
        tag = b →
        (match c x with | true :: _ => f_true x | _ => f_false x) = fb x →
        (∃ tb, tb ≤ (if b then Ct else Cf) * (x.length + 1) ^ D ∧
          (fb x).length ≤ (if b then Ct_len else Cf_len) * (x.length + 1) ^ D ∧
          (runN Mb.prog tb (initCfg Mb x)).l = none ∧
          (runN Mb.prog tb (initCfg Mb x)).stk Mb.k₁ = fb x ∧
          ∀ k, k ≠ Mb.k₁ → (runN Mb.prog tb (initCfg Mb x)).stk k = []) →
        ∃ t ≤ C * (x.length + 1) ^ D,
          (runN M.prog t (initCfg M x)).l = none ∧
          (runN M.prog t (initCfg M x)).stk M.k₁ =
            (match c x with | true :: _ => f_true x | _ => f_false x) ∧
          ∀ k, k ≠ M.k₁ → (runN M.prog t (initCfg M x)).stk k = [] := by
    intro Mb fb embK hembK embL embS πb hπb lMv1 lMv2 lEnter lOut1 lOut2 b
      hembNe hMv1 hMv2 hEnt hEmb hOut1 hOut2 hdisp htag hout_eq ⟨tb, htbD, hfbD, hbnone, hbout, hbempty⟩
    obtain ⟨tb', htb'le, hbexact⟩ := exists_haltsExact Mb.prog hbnone
    let T := ((x.length + 1) + (x.length + 1) + 1 + tc' + 1 + ((c x).length + 1)) +
      (1 + (x.length + 1) + (x.length + 1) + 1 + tb' + ((fb x).length + 1) + ((fb x).length + 1) + 1)
    have htb'D : tb' ≤ (if b then Ct else Cf) * (x.length + 1) ^ D := htb'le.trans htbD
    refine ⟨T, by dsimp [T]; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at htb'D hfbD <;> omega, ?_⟩
    have hm1 := revMove_runN M.prog .save .tmp (by intro h; cases h) lMv1 lMv2
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hMv1 (.ctrl b od) S₄
    rw [hS4_save] at hm1; obtain ⟨v5, hv5⟩ := hm1
    let S₅ := Function.update (Function.update S₄ .save []) .tmp (x.reverse ++ S₄ .tmp)
    have hS5_tmp : S₅ .tmp = x.reverse := by simp [S₅, hS4_empty .tmp (by intro h; cases h)]
    have hm2 := revMove_runN M.prog .tmp (embK Mb.k₀) (hembNe Mb.k₀).2.1.symm lMv2 lEnter
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hMv2 v5 S₅
    rw [hS5_tmp, List.length_reverse] at hm2; obtain ⟨v6, hv6⟩ := hm2
    let S₆ := Function.update (Function.update S₅ .tmp []) (embK Mb.k₀) (x.reverse.reverse ++ S₅ (embK Mb.k₀))
    have hmatchB : ∀ k, S₆ (embK k) = (initCfg Mb x).stk k := by
      intro k
      by_cases hk : k = Mb.k₀
      · subst hk; simp [S₆, S₅, initCfg, (hembNe Mb.k₀).1, (hembNe Mb.k₀).2.1,
          hS4_empty (embK Mb.k₀) (hembNe Mb.k₀).1]
      · have hne : embK k ≠ embK Mb.k₀ := fun h => hk (hembK h)
        simp [S₆, S₅, initCfg, Function.update_of_ne hk, Function.update_of_ne hne,
          (hembNe k).1, (hembNe k).2.1, hS4_empty (embK k) (hembNe k).1]
    have hemB := embed_runN Mb.prog M.prog embK hembK embL embS πb hπb lOut1 hEmb hbexact S₆ hmatchB
    let c7 := runN M.prog tb' ⟨some (embL Mb.main), embS Mb.initVar, S₆⟩
    obtain ⟨hc7l, _, hc7m, hc7out⟩ := hemB
    have hc7_out : c7.stk (embK Mb.k₁) = fb x := (hc7m Mb.k₁).trans hbout
    have ho1 := revMove_runN M.prog (embK Mb.k₁) .tmp (hembNe Mb.k₁).2.1 lOut1 lOut2
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hOut1 c7.var c7.stk
    rw [hc7_out] at ho1; obtain ⟨v8, hv8⟩ := ho1
    let S₈ := Function.update (Function.update c7.stk (embK Mb.k₁) []) .tmp ((fb x).reverse ++ c7.stk .tmp)
    have hc7_tmp : c7.stk .tmp = [] := by
      have hc7out_tmp := hc7out .tmp (fun k h => (hembNe k).2.1 h); change c7.stk .tmp = _ at hc7out_tmp; rw [hc7out_tmp]; simp [S₆, (hembNe Mb.k₀).2.1.symm]
    have hS8_tmp : S₈ .tmp = (fb x).reverse := by simp [S₈, hc7_tmp]
    have ho2 := revMove_runN M.prog .tmp .k1 (by intro h; cases h) lOut2 .done
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hOut2 v8 S₈
    rw [hS8_tmp, List.length_reverse] at ho2; obtain ⟨v9, hv9⟩ := ho2
    let S₉ := Function.update (Function.update S₈ .tmp []) .k1 ((fb x).reverse.reverse ++ S₈ .k1)
    have hrun_all : runN M.prog T (initCfg M x) = ⟨none, v9, S₉⟩ := by
      dsimp [T]
      have heB : runN M.prog 1 ⟨some lEnter, v6, S₆⟩ = ⟨some (embL Mb.main), embS Mb.initVar, S₆⟩ := by
        simp [runN_step_some, runN_zero, hEnt, stepAux]
      have hc7_eq : runN M.prog tb' ⟨some (embL Mb.main), embS Mb.initVar, S₆⟩ = ⟨some lOut1, c7.var, c7.stk⟩ := by
        have h : c7.l = some lOut1 := hc7l; change c7 = _; rw [← h]
      have hdone : runN M.prog 1 ⟨some .done, v9, S₉⟩ = ⟨none, v9, S₉⟩ := rfl
      have hpref' : runN M.prog ((x.length + 1) + (x.length + 1) + 1 + tc' + 1 + ((c x).length + 1)) (initCfg M x) =
          ⟨some .dispatch, .ctrl b od, S₄⟩ := by rw [hprefix, htag]
      exact runN_chain M.prog hpref'
        (runN_chain M.prog (runN_chain M.prog (runN_chain M.prog (runN_chain M.prog
          (runN_chain M.prog (runN_chain M.prog (runN_chain M.prog hdisp hv5) hv6) heB) hc7_eq) hv8) hv9) hdone)
    rw [hrun_all]; dsimp only; rw [hout_eq]
    have hc7out' : ∀ k, (∀ k', embK k' ≠ k) → c7.stk k = S₆ k := hc7out
    have hc7_k1 : c7.stk .k1 = [] := by
      rw [hc7out' .k1 (fun k h => (hembNe k).2.2 h)]
      simp [S₆, S₅, (hembNe Mb.k₀).2.2.symm, hS4_empty .k1 (by intro h; cases h)]
    refine ⟨rfl, by simp [M, S₉, S₈, hc7_k1, (hembNe Mb.k₁).2.2.symm], fun k hk => ?_⟩
    change k ≠ .k1 at hk
    by_cases htmp : k = .tmp
    · subst htmp; simp [S₉]
    · by_cases hmem : ∃ k', embK k' = k
      · obtain ⟨k', rfl⟩ := hmem
        by_cases h1 : k' = Mb.k₁
        · subst h1; simp [S₉, S₈, (hembNe Mb.k₁).2.1, (hembNe Mb.k₁).2.2]
        · have hne : embK k' ≠ embK Mb.k₁ := fun h => h1 (hembK h)
          simp only [S₉, S₈, Function.update_of_ne hk, Function.update_of_ne htmp, Function.update_of_ne hne]
          exact by change c7.stk (embK k') = _; exact (hc7m k').trans (hbempty k' h1)
      · have hne_all : ∀ k', embK k' ≠ k := fun k' h => hmem ⟨k', h⟩
        simp only [S₉, S₈, Function.update_of_ne hk, Function.update_of_ne htmp,
          Function.update_of_ne (hne_all Mb.k₁).symm]
        rw [hc7out' k hne_all]
        simp only [S₆, S₅, Function.update_of_ne (hne_all Mb.k₀).symm, Function.update_of_ne htmp]
        by_cases hsave : k = .save
        · subst hsave; simp
        · simp [Function.update_of_ne hsave, hS4_empty k hsave]
  cases htag : tag with
  | false =>
    rcases hMf x with ⟨tf, htf, hfnone, hfout, hfempty⟩
    exact runBranch Mf f_false Cond2K.kf (fun _ _ h => Cond2K.kf.inj h) Cond2L.lf Cond2S.sf πf
      (fun _ => rfl) .mvF1 .mvF2 .enterF .outF1 .outF2 false
      (fun _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩)
      rfl rfl rfl (fun _ => rfl) rfl rfl rfl htag
      (by cases hcx : c x with | nil => rfl | cons b bs => cases b with | false => rfl | true => simp [tag, hcx] at htag)
      ⟨tf, htf.trans (Nat.mul_le_mul_left _ hpf), (hflen x).trans (Nat.mul_le_mul_left _ hpfl), hfnone, hfout, hfempty⟩
  | true =>
    rcases hMt x with ⟨tt, htt, htnone, htout, htempty⟩
    exact runBranch Mt f_true Cond2K.kt (fun _ _ h => Cond2K.kt.inj h) Cond2L.lt Cond2S.st πt
      (fun _ => rfl) .mvT1 .mvT2 .enterT .outT1 .outT2 true
      (fun _ => ⟨(by intro h; cases h), (by intro h; cases h), (by intro h; cases h)⟩)
      rfl rfl rfl (fun _ => rfl) rfl rfl rfl htag
      (by cases hcx : c x with | nil => simp [tag, hcx] at htag | cons b bs => cases b with | false => simp [tag, hcx] at htag | true => rfl)
      ⟨tt, htt.trans (Nat.mul_le_mul_left _ hpt), (htlen x).trans (Nat.mul_le_mul_left _ hptl), htnone, htout, htempty⟩

private def isNonEmptyBits : List Bool → List Bool
  | [] => []
  | _ :: _ => [true]

private theorem CleanPolyTM.isNonEmpty : CleanPolyTM isNonEmptyBits := by
  let M : BitStackMachine :=
    { K := Fin 2
      k₀ := 0
      k₁ := 1
      k_ne := by decide
      Λ := Fin 3
      main := 0
      σ := OptBit
      initVar := none
      prog := fun l =>
        match l with
        | 0 => .peek 0 (fun _ o => o)
            (.branch (fun o => match o with | some _ => true | none => false)
              (.push 1 (fun _ => true) (.goto fun _ => 1))
              (.goto fun _ => 2))
        | 1 => drainStmt 0 1 2 (fun _ o => o) (fun o => match o with | some _ => true | none => false)
        | 2 => .halt }
  refine ⟨M, 2, 1, fun x => ?_⟩
  cases x with
  | nil =>
    refine ⟨2, by simp, ?_⟩
    have hrun : runN M.prog 2 (initCfg M []) = ⟨none, none, Function.update (fun _ => []) 0 []⟩ := by
      simp [initCfg, M, runN, step, stepAux]
    rw [hrun]
    refine ⟨rfl, by simp [isNonEmptyBits], fun k hk => ?_⟩
    fin_cases k
    · simp
    · exact absurd rfl hk
  | cons b bs =>
    let S₀ : Fin 2 → List Bool := Function.update (fun _ => []) 0 (b :: bs)
    let S₁ : Fin 2 → List Bool := Function.update S₀ 1 [true]
    have hstep0 : runN M.prog 1 (initCfg M (b :: bs)) = ⟨some 1, some b, S₁⟩ := by
      simp [initCfg, M, runN, step, stepAux, S₁, S₀]
    have hd := drain_runN M.prog 0 1 2 (fun _ o => o)
      (fun o => match o with | some _ => true | none => false)
      (fun _ => rfl) (fun _ _ => rfl) rfl (some b) S₁
    have hlen : (S₁ 0).length = bs.length + 1 := by simp [S₁, S₀]
    rw [hlen] at hd
    obtain ⟨v', hv'⟩ := hd
    refine ⟨1 + (bs.length + 1 + 1) + 1, by simp; omega, ?_⟩
    have hdone : runN M.prog 1 ⟨some 2, v', Function.update S₁ 0 []⟩ =
        ⟨none, v', Function.update S₁ 0 []⟩ := rfl
    rw [runN_chain M.prog (runN_chain M.prog hstep0 hv') hdone]
    refine ⟨rfl, by simp [M, S₁, S₀, isNonEmptyBits], fun k hk => ?_⟩
    fin_cases k
    · simp [S₁, S₀]
    · exact absurd rfl hk

/-- 3-way branching derived directly from two calls to `CleanPolyTM.cond2`. -/
theorem CleanPolyTM.cond {c f₀ f₁ f₂ : List Bool → List Bool}
    (hc : CleanPolyTM c) (h0 : CleanPolyTM f₀) (h1 : CleanPolyTM f₁) (h2 : CleanPolyTM f₂) :
    CleanPolyTM (fun x => match c x with | [] => f₀ x | false :: _ => f₁ x | true :: _ => f₂ x) := by
  have hne : CleanPolyTM (fun x => isNonEmptyBits (c x)) :=
    CleanPolyTM.comp hc CleanPolyTM.isNonEmpty
  have hinner := CleanPolyTM.cond2 hc h1 h2
  have houter := CleanPolyTM.cond2 hne h0 hinner
  have heq : (fun x => match isNonEmptyBits (c x) with
      | true :: _ => (match c x with | true :: _ => f₂ x | _ => f₁ x)
      | _ => f₀ x) =
      (fun x => match c x with | [] => f₀ x | false :: _ => f₁ x | true :: _ => f₂ x) := by
    funext x
    cases c x with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  rwa [heq] at houter

/-! ## Single-state polynomial-time iterator `CleanPolyTM.iter` and `CleanPolyTM.boundedRec` -/

/-- Iterate a unary bitstring transition `clock.length` times. -/
def iterN (step : List Bool → List Bool) : List Bool → List Bool → List Bool
  | [], s => s
  | _ :: cs, s => iterN step cs (step s)

theorem iterN_eq_iterate (step : List Bool → List Bool) (cs s : List Bool) :
    iterN step cs s = step^[cs.length] s := by
  induction cs generalizing s with
  | nil => rfl
  | cons _ cs ih =>
    simp [iterN, ih, Function.iterate_succ_apply]

private inductive IterK (K : Type) : Type
  | sub (k : K)
  | k0 | k1 | clk | tmp | cnt
  deriving DecidableEq, Fintype


private inductive IterL (Λ : Type) : Type
  | readLen | takeClk | initMv1 | initMv2 | loopPop
  | sub (l : Λ) | afterMv1 | afterMv2 | finMv1 | finMv2 | done
  deriving DecidableEq, Fintype


private inductive IterS (σ : Type) : Type
  | sub (s : σ)
  | opt (o : OptBit)
  deriving Fintype


/-- Clean 10-label polynomial-time iterator composed with an input-preparation
machine `mkInit`: computes `iterN step (BitPolyAlgebra.unpackFst (mkInit x)) (BitPolyAlgebra.unpackSnd (mkInit x))`
whenever intermediate states along `mkInit x` are polynomially bounded in `x.length`. -/
theorem CleanPolyTM.iterOn {mkInit step : List Bool → List Bool}
    (hinit : CleanPolyTM mkInit) (hstep : CleanPolyTM step)
    (Cb Db : ℕ)
    (hbound : ∀ (x : List Bool) (i : ℕ), i ≤ (BitPolyAlgebra.unpackFst (mkInit x)).length →
      (step^[i] (BitPolyAlgebra.unpackSnd (mkInit x))).length ≤ Cb * (x.length + 1) ^ Db) :
    CleanPolyTM (fun x => iterN step (BitPolyAlgebra.unpackFst (mkInit x)) (BitPolyAlgebra.unpackSnd (mkInit x))) := by
  -- First build the universal 10-label iterator machine `M_it` with per-input bound in terms of `B`.
  have hM_it : ∃ (M : BitStackMachine) (C₁ D₁ : ℕ),
      ∀ (y : List Bool) (B : ℕ),
        (∀ j ≤ (BitPolyAlgebra.unpackFst y).length, (step^[j] (BitPolyAlgebra.unpackSnd y)).length ≤ B) →
        ∃ t ≤ (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + 4 * y.length + 2 * B + 8,
          let c := runN M.prog t (initCfg M y)
          c.l = none ∧ c.stk M.k₁ = iterN step (BitPolyAlgebra.unpackFst y) (BitPolyAlgebra.unpackSnd y) ∧
          ∀ k, k ≠ M.k₁ → c.stk k = [] := by
    rcases hstep with ⟨M₁, C₁, D₁, hM₁⟩
    let π₁ : IterS M₁.σ → M₁.σ := fun s => match s with | .sub v => v | _ => M₁.initVar
    let setO : IterS M₁.σ → Option Bool → IterS M₁.σ := fun _ o => .opt o
    let isS : IterS M₁.σ → Bool := fun s => match s with | .opt (some _) => true | _ => false
    let isT : IterS M₁.σ → Bool := fun s => match s with | .opt (some true) => true | _ => false
    let getB : IterS M₁.σ → Bool := fun s => match s with | .opt (some b) => b | _ => false
    let M : BitStackMachine :=
      { K := IterK M₁.K
        k₀ := .k0
        k₁ := .k1
        k_ne := by intro h; cases h
        Λ := IterL M₁.Λ
        main := .readLen
        σ := IterS M₁.σ
        initVar := .opt none
        prog := fun l =>
          match l with
          | .readLen => readLeadTruesStmt .k0 .cnt .readLen .takeClk setO isT
          | .takeClk => takeByCntStmt .cnt .k0 .clk .takeClk .initMv1 setO isS getB
          | .initMv1 => revMoveStmt .k0 .tmp .initMv1 .initMv2 setO isS getB
          | .initMv2 => revMoveStmt .tmp (.sub M₁.k₀) .initMv2 .loopPop setO isS getB
          | .loopPop => .pop .clk setO
              (.branch isS
                (.load (fun _ => .sub M₁.initVar) (.goto fun _ => .sub M₁.main))
                (.goto fun _ => .finMv1))
          | .sub l₁ => liftStmt IterK.sub IterL.sub IterS.sub π₁ .afterMv1 (M₁.prog l₁)
          | .afterMv1 => revMoveStmt (.sub M₁.k₁) .tmp .afterMv1 .afterMv2 setO isS getB
          | .afterMv2 => revMoveStmt .tmp (.sub M₁.k₀) .afterMv2 .loopPop setO isS getB
          | .finMv1 => revMoveStmt (.sub M₁.k₀) .tmp .finMv1 .finMv2 setO isS getB
          | .finMv2 => revMoveStmt .tmp .k1 .finMv2 .done setO isS getB
          | .done => .halt }
    -- Loop invariant: starting at .loopPop with clk = cs, sub k0 = s, all other stacks empty
    have hloop : ∀ (B : ℕ) (cs s : List Bool) (v : IterS M₁.σ) (S : IterK M₁.K → List Bool),
        S .clk = cs →
        S (.sub M₁.k₀) = s →
        (∀ k, k ≠ .clk → k ≠ .sub M₁.k₀ → S k = []) →
        (∀ j ≤ cs.length, (step^[j] s).length ≤ B) →
        ∃ (t : ℕ) (v' : IterS M₁.σ),
          t ≤ cs.length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + 1 ∧
          runN M.prog t ⟨some .loopPop, v, S⟩ =
            ⟨some .finMv1, v', Function.update (fun _ => []) (.sub M₁.k₀) (iterN step cs s)⟩ := by
      intro B cs
      induction cs with
      | nil =>
        intro s v S hclk hs hempty _
        refine ⟨1, .opt none, by simp, ?_⟩
        simp only [runN_step_some, runN_zero, M, stepAux, hclk, List.head?_nil, List.tail_nil,
          setO, isS, Bool.false_eq_true, ↓reduceIte, iterN]
        congr 1
        funext k
        by_cases hk : k = .sub M₁.k₀
        · subst hk; simp [hs]
        · by_cases hc : k = .clk
          · subst hc; simp
          · simp [Function.update_of_ne hk, Function.update_of_ne hc, hempty k hc hk]
      | cons b cs ih =>
        intro s v S hclk hs hempty hB
        have hsB : s.length ≤ B := hB 0 (Nat.zero_le _)
        have hssB : (step s).length ≤ B := hB 1 (by simp)
        rcases hM₁ s with ⟨t₁, ht₁, h1none, h1out, h1empty⟩
        obtain ⟨t₁', ht₁'le, h1exact⟩ := exists_haltsExact M₁.prog h1none
        let S₁ := Function.update S .clk cs
        have hpop : runN M.prog 1 ⟨some .loopPop, v, S⟩ =
            ⟨some (.sub M₁.main), .sub M₁.initVar, S₁⟩ := by
          simp [runN_step_some, runN_zero, M, stepAux, hclk, setO, isS, S₁]
        have hmatch : ∀ k, S₁ (.sub k) = (initCfg M₁ s).stk k := by
          intro k
          by_cases hk : k = M₁.k₀
          · subst hk; simp [S₁, initCfg, hs]
          · have hne : (IterK.sub k : IterK M₁.K) ≠ .sub M₁.k₀ := fun h => hk (IterK.sub.inj h)
            simp [S₁, initCfg, Function.update_of_ne hk, hempty (.sub k) (by intro h; cases h) hne]
        have hem := embed_runN M₁.prog M.prog IterK.sub (fun _ _ h => IterK.sub.inj h)
          IterL.sub IterS.sub π₁ (fun _ => rfl) .afterMv1 (fun _ => rfl) h1exact S₁ hmatch
        let c2 := runN M.prog t₁' ⟨some (.sub M₁.main), .sub M₁.initVar, S₁⟩
        obtain ⟨hc2l, _, hc2m, hc2out⟩ := hem
        have hc2_k1 : c2.stk (.sub M₁.k₁) = step s := (hc2m M₁.k₁).trans h1out
        have hc2_tmp : c2.stk .tmp = [] := by
          have hc2out_tmp := hc2out .tmp (fun _ h => by cases h); change c2.stk .tmp = _ at hc2out_tmp; rw [hc2out_tmp]
          simp [S₁, hempty .tmp (by intro h; cases h) (by intro h; cases h)]
        have hm1 := revMove_runN M.prog (.sub M₁.k₁) .tmp (by intro h; cases h) .afterMv1 .afterMv2
          setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl c2.var c2.stk
        rw [hc2_k1] at hm1
        obtain ⟨v3, hv3⟩ := hm1
        let S₃ := Function.update (Function.update c2.stk (.sub M₁.k₁) []) .tmp ((step s).reverse ++ c2.stk .tmp)
        have hS3_tmp : S₃ .tmp = (step s).reverse := by simp [S₃, hc2_tmp]
        have hm2 := revMove_runN M.prog .tmp (.sub M₁.k₀) (by intro h; cases h) .afterMv2 .loopPop
          setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v3 S₃
        rw [hS3_tmp, List.length_reverse] at hm2
        obtain ⟨v4, hv4⟩ := hm2
        let S₄ := Function.update (Function.update S₃ .tmp []) (.sub M₁.k₀)
          ((step s).reverse.reverse ++ S₃ (.sub M₁.k₀))
        have hc2out' : ∀ k, (∀ k', IterK.sub k' ≠ k) → c2.stk k = S₁ k := hc2out
        have hS4_clk : S₄ .clk = cs := by
          dsimp only [S₄, S₃]
          rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
              Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h)]
          rw [hc2out' .clk (fun _ h => by cases h)]
          simp [S₁]
        have hS4_k0 : S₄ (.sub M₁.k₀) = step s := by
          have hk0 : c2.stk (.sub M₁.k₀) = [] := (hc2m M₁.k₀).trans (h1empty M₁.k₀ M₁.k_ne)
          have hne : (IterK.sub M₁.k₀ : IterK M₁.K) ≠ .sub M₁.k₁ := fun h => M₁.k_ne (IterK.sub.inj h)
          simp [S₄, S₃, Function.update_of_ne hne, hk0]
        have hS4_empty : ∀ k, k ≠ .clk → k ≠ .sub M₁.k₀ → S₄ k = [] := by
          intro k hc hk0
          cases k with
          | clk => exact absurd rfl hc
          | tmp => simp [S₄]
          | sub k₁ =>
            have hne0 : k₁ ≠ M₁.k₀ := fun h => hk0 (congrArg IterK.sub h)
            by_cases h1 : k₁ = M₁.k₁
            · subst h1; simp [S₄, S₃, Function.update_of_ne hk0]
            · have hne1 : (IterK.sub k₁ : IterK M₁.K) ≠ .sub M₁.k₁ := fun h => h1 (IterK.sub.inj h)
              dsimp only [S₄, S₃]; rw [Function.update_of_ne hk0, Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h), Function.update_of_ne hne1]; exact (hc2m k₁).trans (h1empty k₁ h1)
          | k0 =>
            dsimp only [S₄, S₃]
            rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h)]
            rw [hc2out' .k0 (fun _ h => by cases h)]
            simp [S₁, hempty .k0 (by intro h; cases h) (by intro h; cases h)]
          | k1 =>
            dsimp only [S₄, S₃]
            rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h)]
            rw [hc2out' .k1 (fun _ h => by cases h)]
            simp [S₁, hempty .k1 (by intro h; cases h) (by intro h; cases h)]
          | cnt =>
            dsimp only [S₄, S₃]
            rw [Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h),
                Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h)]
            rw [hc2out' .cnt (fun _ h => by cases h)]
            simp [S₁, hempty .cnt (by intro h; cases h) (by intro h; cases h)]
        have hB' : ∀ j ≤ cs.length, (step^[j] (step s)).length ≤ B := by
          intro j hj
          have := hB (j + 1) (Nat.succ_le_succ hj)
          simpa [Function.iterate_succ_apply] using this
        obtain ⟨t_rest, v_end, ht_rest, hrun_rest⟩ := ih (step s) v4 S₄ hS4_clk hS4_k0 hS4_empty hB'
        let t_step := 1 + t₁' + ((step s).length + 1) + ((step s).length + 1)
        have ht_step : t_step ≤ C₁ * (B + 1) ^ D₁ + 2 * B + 3 := by
          have ht1B : t₁' ≤ C₁ * (B + 1) ^ D₁ :=
            ht₁'le.trans (ht₁.trans (Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left (by omega) D₁)))
          dsimp [t_step]
          omega
        refine ⟨t_step + t_rest, v_end, ?_, ?_⟩
        · have hsum := Nat.add_le_add ht_step ht_rest
          have hmul : (b :: cs).length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + 1 =
              (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + (cs.length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + 1) := by
            simp only [List.length_cons, Nat.succ_mul]; omega
          omega
        · rw [runN_add]
          have hstep_run : runN M.prog t_step ⟨some .loopPop, v, S⟩ = ⟨some .loopPop, v4, S₄⟩ := by
            dsimp [t_step]
            have hc2_eq : runN M.prog t₁' ⟨some (.sub M₁.main), .sub M₁.initVar, S₁⟩ =
                ⟨some .afterMv1, c2.var, c2.stk⟩ := by
              have h : c2.l = some .afterMv1 := hc2l; change c2 = _; rw [← h]
            exact runN_chain M.prog
              (runN_chain M.prog (runN_chain M.prog hpop hc2_eq) hv3) hv4
          rw [hstep_run, hrun_rest]
          rfl
    -- Combine setup + loop + teardown for any `(y, B)`
    refine ⟨M, C₁, D₁, fun y B hB_y => ?_⟩
    let len := (leadingTrues y).length
    let S₀ := (initCfg M y).stk
    have h1 := readLeadTrues_runN M.prog .k0 .cnt (by intro h; cases h) .readLen .takeClk
      setO isT (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (.opt none) S₀
    have hS0_k0 : S₀ .k0 = y := by simp [S₀, initCfg, M]
    rw [hS0_k0] at h1
    obtain ⟨v1, hv1⟩ := h1
    let S₁ := Function.update (Function.update S₀ .k0 (y.drop (len + 1))) .cnt
      (List.replicate len true ++ S₀ .cnt)
    have h2 := takeByCnt_runN M.prog .cnt .k0 .clk
      (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
      .takeClk .initMv1 setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v1 S₁
    have hS1_cnt : (S₁ .cnt).length = len := by simp [S₁, S₀, initCfg, M]
    rw [hS1_cnt] at h2
    obtain ⟨v2, hv2⟩ := h2
    let S₂ := Function.update
      (Function.update (Function.update S₁ .cnt []) .k0 ((S₁ .k0).drop len))
      .clk (((S₁ .k0).take len).reverse ++ S₁ .clk)
    have hS2_k0 : S₂ .k0 = BitPolyAlgebra.unpackSnd y := by simp [S₂, S₁, BitPolyAlgebra.unpackSnd, len]
    have hS2_clk : S₂ .clk = (BitPolyAlgebra.unpackFst y).reverse := by simp [S₂, S₁, S₀, initCfg, M, BitPolyAlgebra.unpackFst, len]
    have hm1 := revMove_runN M.prog .k0 .tmp (by intro h; cases h) .initMv1 .initMv2
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v2 S₂
    rw [hS2_k0] at hm1
    obtain ⟨v3, hv3⟩ := hm1
    let S₃ := Function.update (Function.update S₂ .k0 []) .tmp ((BitPolyAlgebra.unpackSnd y).reverse ++ S₂ .tmp)
    have hS3_tmp : S₃ .tmp = (BitPolyAlgebra.unpackSnd y).reverse := by simp [S₃, S₂, S₁, S₀, initCfg, M]
    have hm2 := revMove_runN M.prog .tmp (.sub M₁.k₀) (by intro h; cases h) .initMv2 .loopPop
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v3 S₃
    rw [hS3_tmp, List.length_reverse] at hm2
    obtain ⟨v4, hv4⟩ := hm2
    let S₄ := Function.update (Function.update S₃ .tmp []) (.sub M₁.k₀)
      ((BitPolyAlgebra.unpackSnd y).reverse.reverse ++ S₃ (.sub M₁.k₀))
    have hS4_clk : S₄ .clk = (BitPolyAlgebra.unpackFst y).reverse := by simp [S₄, S₃, hS2_clk]
    have hS4_k0 : S₄ (.sub M₁.k₀) = BitPolyAlgebra.unpackSnd y := by simp [S₄, S₃, S₂, S₁, S₀, initCfg, M]
    have hS4_empty : ∀ k, k ≠ .clk → k ≠ .sub M₁.k₀ → S₄ k = [] := by
      intro k hc hk0
      cases k with
      | clk => exact absurd rfl hc
      | tmp => simp [S₄]
      | k0 => simp [S₄, S₃]
      | cnt => simp [S₄, S₃, S₂]
      | k1 => simp [S₄, S₃, S₂, S₁, S₀, initCfg, M]
      | sub k₁ =>
        have hne : (IterK.sub k₁ : IterK M₁.K) ≠ .sub M₁.k₀ := hk0
        simp [S₄, S₃, S₂, S₁, S₀, initCfg, M, Function.update_of_ne hne]
    have hB_ok : ∀ j ≤ (BitPolyAlgebra.unpackFst y).reverse.length, (step^[j] (BitPolyAlgebra.unpackSnd y)).length ≤ B := by
      intro j hj; rw [List.length_reverse] at hj; exact hB_y j hj
    obtain ⟨t_loop, v5, ht_loop, hrun_loop⟩ := hloop B (BitPolyAlgebra.unpackFst y).reverse (BitPolyAlgebra.unpackSnd y) v4 S₄
      hS4_clk hS4_k0 hS4_empty hB_ok
    let out := iterN step (BitPolyAlgebra.unpackFst y) (BitPolyAlgebra.unpackSnd y)
    have hout_eq : iterN step (BitPolyAlgebra.unpackFst y).reverse (BitPolyAlgebra.unpackSnd y) = out := by
      dsimp only [out]; rw [iterN_eq_iterate, iterN_eq_iterate, List.length_reverse]
    rw [hout_eq] at hrun_loop
    let S₅ : IterK M₁.K → List Bool := Function.update (fun _ => []) (.sub M₁.k₀) out
    have hf1 := revMove_runN M.prog (.sub M₁.k₀) .tmp (by intro h; cases h) .finMv1 .finMv2
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v5 S₅
    have hS5_k0 : S₅ (.sub M₁.k₀) = out := by simp [S₅]
    rw [hS5_k0] at hf1
    obtain ⟨v6, hv6⟩ := hf1
    let S₆ := Function.update (Function.update S₅ (.sub M₁.k₀) []) .tmp (out.reverse ++ S₅ .tmp)
    have hS6_tmp : S₆ .tmp = out.reverse := by simp [S₆, S₅]
    have hf2 := revMove_runN M.prog .tmp .k1 (by intro h; cases h) .finMv2 .done
      setO isS getB (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v6 S₆
    rw [hS6_tmp, List.length_reverse] at hf2
    obtain ⟨v7, hv7⟩ := hf2
    let S₇ := Function.update (Function.update S₆ .tmp []) .k1 (out.reverse.reverse ++ S₆ .k1)
    let T := (len + 1) + (len + 1) + ((BitPolyAlgebra.unpackSnd y).length + 1) + ((BitPolyAlgebra.unpackSnd y).length + 1) +
      t_loop + (out.length + 1) + (out.length + 1) + 1
    have hTle : T ≤ (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) + 4 * y.length + 2 * B + 8 := by
      have hlt : len ≤ y.length := by dsimp [len]; generalize y = z; induction z with | nil => simp [leadingTrues] | cons b bs ih => cases b <;> simp [leadingTrues]; exact ih
      have hsnd : (BitPolyAlgebra.unpackSnd y).length ≤ y.length := by
        unfold BitPolyAlgebra.unpackSnd; simp only [List.length_drop]; omega
      have houtB : out.length ≤ B := by
        dsimp [out]; rw [iterN_eq_iterate]; exact hB_y _ le_rfl
      rw [List.length_reverse] at ht_loop
      dsimp [T]; omega
    refine ⟨T, hTle, ?_⟩
    have hrun_all : runN M.prog T (initCfg M y) = ⟨none, v7, S₇⟩ := by
      dsimp [T]
      have hdone : runN M.prog 1 ⟨some .done, v7, S₇⟩ = ⟨none, v7, S₇⟩ := rfl
      exact runN_chain M.prog
        (runN_chain M.prog
          (runN_chain M.prog
            (runN_chain M.prog
              (runN_chain M.prog
                (runN_chain M.prog
                  (runN_chain M.prog hv1 hv2) hv3) hv4) hrun_loop) hv6) hv7) hdone
    rw [hrun_all]
    refine ⟨rfl, by simp [M, S₇, S₆, S₅, out], fun k hk => ?_⟩
    cases k with
    | k1 => exact absurd rfl hk
    | tmp => simp [S₇]
    | sub k₁ =>
      by_cases h0 : k₁ = M₁.k₀
      · subst h0; simp [S₇, S₆]
      · have hne : (IterK.sub k₁ : IterK M₁.K) ≠ .sub M₁.k₀ := fun h => h0 (IterK.sub.inj h)
        simp [S₇, S₆, S₅]
    | k0 => simp [S₇, S₆, S₅]
    | clk => simp [S₇, S₆, S₅]
    | cnt => simp [S₇, S₆, S₅]
  -- Compose `M_init` and `M_it` using the standard `CleanPolyTM` construction.
  obtain ⟨Cinit_len, Dinit_len, hinit_len⟩ := CleanPolyTM.length_poly hinit
  rcases hinit with ⟨M₀, C₀, D₀, hM₀⟩
  rcases hM_it with ⟨Mit, C₁, D₁, hMit⟩
  let π₀ : (M₀.σ ⊕ Mit.σ) ⊕ OptBit → M₀.σ := fun s => match s with | .inl (.inl v) => v | _ => M₀.initVar
  let πi : (M₀.σ ⊕ Mit.σ) ⊕ OptBit → Mit.σ := fun s => match s with | .inl (.inr v) => v | _ => Mit.initVar
  let setO' : (M₀.σ ⊕ Mit.σ) ⊕ OptBit → Option Bool → (M₀.σ ⊕ Mit.σ) ⊕ OptBit := fun _ o => .inr o
  let isS' : (M₀.σ ⊕ Mit.σ) ⊕ OptBit → Bool := fun s => match s with | .inr (some _) => true | _ => false
  let getB' : (M₀.σ ⊕ Mit.σ) ⊕ OptBit → Bool := fun s => match s with | .inr (some b) => b | _ => false
  let Mcomp : BitStackMachine :=
    { K := (M₀.K ⊕ Mit.K) ⊕ Unit
      k₀ := .inl (.inl M₀.k₀)
      k₁ := .inl (.inr Mit.k₁)
      k_ne := by intro h; cases h
      Λ := (M₀.Λ ⊕ Mit.Λ) ⊕ Fin 4
      main := .inl (.inl M₀.main)
      σ := (M₀.σ ⊕ Mit.σ) ⊕ OptBit
      initVar := .inl (.inl M₀.initVar)
      prog := fun l =>
        match l with
        | .inl (.inl l₀) => liftStmt (fun k => .inl (.inl k)) (fun l => .inl (.inl l))
            (fun s => .inl (.inl s)) π₀ (.inr 0) (M₀.prog l₀)
        | .inr 0 => revMoveStmt (.inl (.inl M₀.k₁)) (.inr ()) (.inr 0) (.inr 1) setO' isS' getB'
        | .inr 1 => revMoveStmt (.inr ()) (.inl (.inr Mit.k₀)) (.inr 1) (.inr 2) setO' isS' getB'
        | .inr 2 => .load (fun _ => .inl (.inr Mit.initVar)) (.goto fun _ => .inl (.inr Mit.main))
        | .inl (.inr li) => liftStmt (fun k => .inl (.inr k)) (fun l => .inl (.inr l))
            (fun s => .inl (.inr s)) πi (.inr 3) (Mit.prog li)
        | .inr 3 => .halt }
  let D := max (max D₀ Dinit_len) (max (Dinit_len + Db * D₁) (max (Dinit_len + Db) Db))
  let C := C₀ + 9 * Cinit_len + Cinit_len * (C₁ * (Cb + 1) ^ D₁ + 2 * Cb + 3) + 2 * Cb + 15
  refine ⟨Mcomp, C, D, fun x => ?_⟩
  rcases hM₀ x with ⟨t₀, ht₀, h0none, h0out, h0empty⟩
  obtain ⟨t₀', ht₀'le, h0exact⟩ := exists_haltsExact M₀.prog h0none
  let y := mkInit x
  let B := Cb * (x.length + 1) ^ Db
  rcases hMit y B (hbound x) with ⟨ti, hti, hinone, hiout, hiempty⟩
  obtain ⟨ti', hti'le, hiexact⟩ := exists_haltsExact Mit.prog hinone
  let T := t₀' + (y.length + 1) + (y.length + 1) + 1 + ti' + 1
  have hTle : T ≤ C * (x.length + 1) ^ D := by
    have hb : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hp0 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hb
    have hpd0 : (x.length + 1) ^ D₀ ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_left _ _).trans (le_max_left _ _))
    have hpdi : (x.length + 1) ^ Dinit_len ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_right _ _).trans (le_max_left _ _))
    have hpdb : (x.length + 1) ^ Db ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hp1 : (x.length + 1) ^ (Dinit_len + Db * D₁) ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_left _ _).trans (le_max_right _ _))
    have hp2 : (x.length + 1) ^ (Dinit_len + Db) ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right hb ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hy : y.length ≤ Cinit_len * (x.length + 1) ^ Dinit_len := hinit_len x
    have hfst : (BitPolyAlgebra.unpackFst y).length ≤ y.length := by
      unfold BitPolyAlgebra.unpackFst; simp only [List.length_take, List.length_drop]; omega
    have hB1 : B + 1 ≤ (Cb + 1) * (x.length + 1) ^ Db := by
      have h1 : 1 ≤ (x.length + 1) ^ Db := Nat.one_le_pow Db _ hb
      dsimp [B]; rw [Nat.add_mul, one_mul]; exact Nat.add_le_add le_rfl h1
    have hBpow : C₁ * (B + 1) ^ D₁ ≤ C₁ * (Cb + 1) ^ D₁ * (x.length + 1) ^ (Db * D₁) := by
      calc
        C₁ * (B + 1) ^ D₁ ≤ C₁ * ((Cb + 1) * (x.length + 1) ^ Db) ^ D₁ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB1 D₁)
        _ = C₁ * ((Cb + 1) ^ D₁ * ((x.length + 1) ^ Db) ^ D₁) := by rw [Nat.mul_pow]
        _ = C₁ * (Cb + 1) ^ D₁ * (x.length + 1) ^ (Db * D₁) := by rw [← Nat.pow_mul, Nat.mul_assoc]
    have hm1 : (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁) ≤
        Cinit_len * (C₁ * (Cb + 1) ^ D₁) * (x.length + 1) ^ D := by
      calc
        (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁)
            ≤ (Cinit_len * (x.length + 1) ^ Dinit_len) * (C₁ * (Cb + 1) ^ D₁ * (x.length + 1) ^ (Db * D₁)) :=
          Nat.mul_le_mul (hfst.trans hy) hBpow
        _ = Cinit_len * (C₁ * (Cb + 1) ^ D₁) * (x.length + 1) ^ (Dinit_len + Db * D₁) := by
          rw [Nat.pow_add]; ring
        _ ≤ Cinit_len * (C₁ * (Cb + 1) ^ D₁) * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hp1
    have hm2 : (BitPolyAlgebra.unpackFst y).length * (2 * B) ≤ Cinit_len * (2 * Cb) * (x.length + 1) ^ D := by
      calc
        (BitPolyAlgebra.unpackFst y).length * (2 * B)
            ≤ (Cinit_len * (x.length + 1) ^ Dinit_len) * (2 * (Cb * (x.length + 1) ^ Db)) :=
          Nat.mul_le_mul (hfst.trans hy) le_rfl
        _ = Cinit_len * (2 * Cb) * (x.length + 1) ^ (Dinit_len + Db) := by rw [Nat.pow_add]; ring
        _ ≤ Cinit_len * (2 * Cb) * (x.length + 1) ^ D := Nat.mul_le_mul_left _ hp2
    have hyD : y.length ≤ Cinit_len * (x.length + 1) ^ D := hy.trans (Nat.mul_le_mul_left _ hpdi)
    have hBD : B ≤ Cb * (x.length + 1) ^ D := Nat.mul_le_mul_left Cb hpdb
    have ht0D : t₀' ≤ C₀ * (x.length + 1) ^ D := ht₀'le.trans (ht₀.trans (Nat.mul_le_mul_left _ hpd0))
    have hexp : (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁ + 2 * B + 3) =
        (BitPolyAlgebra.unpackFst y).length * (C₁ * (B + 1) ^ D₁) + (BitPolyAlgebra.unpackFst y).length * (2 * B) +
        (BitPolyAlgebra.unpackFst y).length * 3 := by ring
    have hCmul : C * (x.length + 1) ^ D =
        C₀ * (x.length + 1) ^ D + 9 * (Cinit_len * (x.length + 1) ^ D) +
        Cinit_len * (C₁ * (Cb + 1) ^ D₁) * (x.length + 1) ^ D +
        Cinit_len * (2 * Cb) * (x.length + 1) ^ D +
        3 * (Cinit_len * (x.length + 1) ^ D) +
        2 * (Cb * (x.length + 1) ^ D) + 15 * (x.length + 1) ^ D := by
      dsimp [C]; ring
    dsimp [T]
    omega
  refine ⟨T, hTle, ?_⟩
  have hmatch0 : ∀ k, (initCfg Mcomp x).stk (.inl (.inl k)) = (initCfg M₀ x).stk k := by
    intro k
    by_cases hk : k = M₀.k₀
    · subst hk; simp [initCfg, Mcomp]
    · have hne : (Sum.inl (Sum.inl k) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inl M₀.k₀) := by
        intro h; exact hk (Sum.inl.inj (Sum.inl.inj h))
      simp [initCfg, Mcomp, Function.update_of_ne hk, Function.update_of_ne hne]
  have hem0 := embed_runN M₀.prog Mcomp.prog (fun k => .inl (.inl k))
    (fun _ _ h => Sum.inl.inj (Sum.inl.inj h))
    (fun l => .inl (.inl l)) (fun s => .inl (.inl s)) π₀ (fun _ => rfl) (.inr 0) (fun _ => rfl)
    h0exact (initCfg Mcomp x).stk hmatch0
  let c1 := runN Mcomp.prog t₀' (initCfg Mcomp x)
  obtain ⟨hc1l, _, hc1m, hc1out⟩ := hem0
  have hc1_y : c1.stk (.inl (.inl M₀.k₁)) = y := (hc1m M₀.k₁).trans h0out
  have hc1_tmp : c1.stk (.inr ()) = [] := by
    have h := hc1out (.inr ()) (fun _ h => by cases h); change c1.stk (.inr ()) = _ at h; rw [h]; simp [initCfg, Mcomp]
  have hc1_it : ∀ k, c1.stk (.inl (.inr k)) = [] := by
    intro k; have h := hc1out (.inl (.inr k)) (fun _ h => by cases h); change c1.stk (.inl (.inr k)) = _ at h; rw [h]; simp [initCfg, Mcomp]
  have hm1 := revMove_runN Mcomp.prog (.inl (.inl M₀.k₁)) (.inr ()) (by intro h; cases h)
    (.inr 0) (.inr 1) setO' isS' getB' (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl c1.var c1.stk
  rw [hc1_y] at hm1
  obtain ⟨v2, hv2⟩ := hm1
  let S2 := Function.update (Function.update c1.stk (.inl (.inl M₀.k₁)) []) (.inr ()) (y.reverse ++ c1.stk (.inr ()))
  have hS2_tmp : S2 (.inr ()) = y.reverse := by simp [S2, hc1_tmp]
  have hm2 := revMove_runN Mcomp.prog (.inr ()) (.inl (.inr Mit.k₀)) (by intro h; cases h)
    (.inr 1) (.inr 2) setO' isS' getB' (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl v2 S2
  rw [hS2_tmp, List.length_reverse] at hm2
  obtain ⟨v3, hv3⟩ := hm2
  let S3 := Function.update (Function.update S2 (.inr ()) []) (.inl (.inr Mit.k₀))
    (y.reverse.reverse ++ S2 (.inl (.inr Mit.k₀)))
  have hmatchI : ∀ k, S3 (.inl (.inr k)) = (initCfg Mit y).stk k := by
    intro k
    by_cases hk : k = Mit.k₀
    · subst hk
      have hne1 : (Sum.inl (Sum.inr Mit.k₀) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inl M₀.k₁) := by intro h; cases h
      simp [S3, S2, initCfg, Function.update_of_ne hne1, hc1_it]
    · have hne : (Sum.inl (Sum.inr k) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inr Mit.k₀) := by
        intro h; exact hk (Sum.inr.inj (Sum.inl.inj h))
      have hne1 : (Sum.inl (Sum.inr k) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inl M₀.k₁) := by intro h; cases h
      simp [S3, S2, initCfg, Function.update_of_ne hk, Function.update_of_ne hne, Function.update_of_ne hne1, hc1_it]
  have hemI := embed_runN Mit.prog Mcomp.prog (fun k => .inl (.inr k))
    (fun _ _ h => Sum.inr.inj (Sum.inl.inj h))
    (fun l => .inl (.inr l)) (fun s => .inl (.inr s)) πi (fun _ => rfl) (.inr 3) (fun _ => rfl)
    hiexact S3 hmatchI
  let c4 := runN Mcomp.prog ti' ⟨some (.inl (.inr Mit.main)), .inl (.inr Mit.initVar), S3⟩
  obtain ⟨hc4l, _, hc4m, hc4out⟩ := hemI
  have hrun_all : runN Mcomp.prog T (initCfg Mcomp x) = ⟨none, c4.var, c4.stk⟩ := by
    dsimp [T]
    have hc1_eq : runN Mcomp.prog t₀' (initCfg Mcomp x) = ⟨some (.inr 0), c1.var, c1.stk⟩ := by
      have h : c1.l = some (.inr 0) := hc1l; change c1 = _; rw [← h]
    have heI : runN Mcomp.prog 1 ⟨some (.inr 2), v3, S3⟩ =
        ⟨some (.inl (.inr Mit.main)), .inl (.inr Mit.initVar), S3⟩ := rfl
    have hc4_eq : runN Mcomp.prog ti' ⟨some (.inl (.inr Mit.main)), .inl (.inr Mit.initVar), S3⟩ =
        ⟨some (.inr 3), c4.var, c4.stk⟩ := by
      have h : c4.l = some (.inr 3) := hc4l; change c4 = _; rw [← h]
    have hdone : runN Mcomp.prog 1 ⟨some (.inr 3), c4.var, c4.stk⟩ = ⟨none, c4.var, c4.stk⟩ := rfl
    exact runN_chain Mcomp.prog
      (runN_chain Mcomp.prog
        (runN_chain Mcomp.prog
          (runN_chain Mcomp.prog
            (runN_chain Mcomp.prog hc1_eq hv2) hv3) heI) hc4_eq) hdone
  rw [hrun_all]
  refine ⟨rfl, (hc4m Mit.k₁).trans hiout, fun k hk => ?_⟩
  rcases k with (k₀ | ki) | ⟨⟩
  · have h := hc4out (.inl (.inl k₀)) (fun _ h => by cases h); change c4.stk (.inl (.inl k₀)) = _ at h; rw [h]
    by_cases h1 : k₀ = M₀.k₁
    · subst h1
      have hne2 : (Sum.inl (Sum.inl M₀.k₁) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inr Mit.k₀) := by intro h; cases h
      simp [S3, S2, Function.update_of_ne hne2]
    · have hne : (Sum.inl (Sum.inl k₀) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inl M₀.k₁) := by
        intro h; exact h1 (Sum.inl.inj (Sum.inl.inj h))
      have hne2 : (Sum.inl (Sum.inl k₀) : (M₀.K ⊕ Mit.K) ⊕ Unit) ≠ .inl (.inr Mit.k₀) := by intro h; cases h
      dsimp only [S3, S2]; rw [Function.update_of_ne hne2, Function.update_of_ne (by intro h; cases h), Function.update_of_ne (by intro h; cases h), Function.update_of_ne hne]; exact (hc1m k₀).trans (h0empty k₀ h1)
  · have hne : ki ≠ Mit.k₁ := fun h => hk (congrArg (fun j => Sum.inl (Sum.inr j)) h)
    exact (hc4m ki).trans (hiempty ki hne)
  · have h := hc4out (.inr ()) (fun _ h => by cases h); change c4.stk (.inr ()) = _ at h; rw [h]; simp [S3]

/-- Bounded recursion on notation derived compositionally from `CleanPolyTM.iterOn`. -/
theorem CleanPolyTM.boundedRec
    {base step0 step1 : List Bool → List Bool} (C D : ℕ)
    (hbase : CleanPolyTM base) (h0 : CleanPolyTM step0) (h1 : CleanPolyTM step1)
    (hlen : ∀ clock env,
      (recBits (fun _ : Fin 1 → List Bool => base env)
        (fun w => step0 (packPair (w 0) (packPair (w 1) (w 2))))
        (fun w => step1 (packPair (w 0) (packPair (w 1) (w 2))))
        clock ![env]).length ≤ C * (clock.length + env.length + 1) ^ D) :
    CleanPolyTM (fun x =>
      recBits (fun _ : Fin 1 → List Bool => base (BitPolyAlgebra.unpackSnd x))
        (fun w => step0 (packPair (w 0) (packPair (w 1) (w 2))))
        (fun w => step1 (packPair (w 0) (packPair (w 1) (w 2))))
        (BitPolyAlgebra.unpackFst x) ![BitPolyAlgebra.unpackSnd x]) := by
  let recF (clock env : List Bool) : List Bool :=
    recBits (fun _ : Fin 1 → List Bool => base env)
      (fun w => step0 (packPair (w 0) (packPair (w 1) (w 2))))
      (fun w => step1 (packPair (w 0) (packPair (w 1) (w 2))))
      clock ![env]
  let iterStep (s : List Bool) : List Bool :=
    let clk_rev := BitPolyAlgebra.unpackFst s
    let r1 := BitPolyAlgebra.unpackSnd s
    let clk_done := BitPolyAlgebra.unpackFst r1
    let r2 := BitPolyAlgebra.unpackSnd r1
    let acc := BitPolyAlgebra.unpackFst r2
    let env := BitPolyAlgebra.unpackSnd r2
    match clk_rev with
    | [] => s
    | false :: rest =>
      packPair rest (packPair (false :: clk_done) (packPair (step0 (packPair clk_done (packPair acc env))) env))
    | true :: rest =>
      packPair rest (packPair (true :: clk_done) (packPair (step1 (packPair clk_done (packPair acc env))) env))
  have hStep : CleanPolyTM iterStep := by
    have hcr := CleanPolyTM.unpackFst
    have hr1 := CleanPolyTM.unpackSnd
    have hcd := CleanPolyTM.comp hr1 CleanPolyTM.unpackFst
    have hr2 := CleanPolyTM.comp hr1 CleanPolyTM.unpackSnd
    have hacc := CleanPolyTM.comp hr2 CleanPolyTM.unpackFst
    have henv := CleanPolyTM.comp hr2 CleanPolyTM.unpackSnd
    have hrest := CleanPolyTM.comp hcr CleanPolyTM.tail
    have harg := CleanPolyTM.pair hcd (CleanPolyTM.pair hacc henv)
    have hb0 := CleanPolyTM.pair hrest
      (CleanPolyTM.pair (CleanPolyTM.comp hcd (CleanPolyTM.cons false))
        (CleanPolyTM.pair (CleanPolyTM.comp harg h0) henv))
    have hb1 := CleanPolyTM.pair hrest
      (CleanPolyTM.pair (CleanPolyTM.comp hcd (CleanPolyTM.cons true))
        (CleanPolyTM.pair (CleanPolyTM.comp harg h1) henv))
    have hcond := CleanPolyTM.cond hcr CleanPolyTM.id hb0 hb1
    have heq_step : (fun x => match BitPolyAlgebra.unpackFst x with
        | [] => x
        | false :: _ => packPair (BitPolyAlgebra.unpackFst x).tail
            (packPair (false :: BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd x))
              (packPair (step0 (packPair (BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd x))
                (packPair (BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x)))
                  (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x))))))
                (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x)))))
        | true :: _ => packPair (BitPolyAlgebra.unpackFst x).tail
            (packPair (true :: BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd x))
              (packPair (step1 (packPair (BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd x))
                (packPair (BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x)))
                  (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x))))))
                (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd x)))))) = iterStep := by
      funext s
      dsimp only [iterStep]
      cases BitPolyAlgebra.unpackFst s with
      | nil => rfl
      | cons b rest => cases b <;> rfl
    rwa [heq_step] at hcond
  have hinv_le : ∀ (i : ℕ) (cs done env : List Bool), i ≤ cs.length →
      iterStep^[i] (packPair cs (packPair done (packPair (recF done env) env))) =
        packPair (cs.drop i)
          (packPair ((cs.take i).reverse ++ done)
            (packPair (recF ((cs.take i).reverse ++ done) env) env)) := by
    intro i
    induction i with
    | zero => intro cs done env _; simp
    | succ i ih =>
      intro cs done env hi
      cases cs with
      | nil => simp at hi
      | cons b cs =>
        rw [Function.iterate_succ_apply]
        have h1 : iterStep (packPair (b :: cs) (packPair done (packPair (recF done env) env))) =
            packPair cs (packPair (b :: done) (packPair (recF (b :: done) env) env)) := by
          cases b <;> simp [iterStep, recF, recBits]
        rw [h1, ih cs (b :: done) env (Nat.le_of_succ_le_succ hi)]
        simp [List.reverse_cons, List.append_assoc]
  let mkInit (x : List Bool) : List Bool :=
    packPair (BitPolyAlgebra.unpackFst x)
      (packPair (BitPolyAlgebra.unpackFst x).reverse
        (packPair [] (packPair (base (BitPolyAlgebra.unpackSnd x)) (BitPolyAlgebra.unpackSnd x))))
  have hInit : CleanPolyTM mkInit :=
    CleanPolyTM.pair CleanPolyTM.unpackFst
      (CleanPolyTM.pair (CleanPolyTM.comp CleanPolyTM.unpackFst CleanPolyTM.rev)
        (CleanPolyTM.pair CleanPolyTM.nil
          (CleanPolyTM.pair (CleanPolyTM.comp CleanPolyTM.unpackSnd hbase) CleanPolyTM.unpackSnd)))
  have hbound : ∀ (x : List Bool) (i : ℕ), i ≤ (BitPolyAlgebra.unpackFst (mkInit x)).length →
      (iterStep^[i] (BitPolyAlgebra.unpackSnd (mkInit x))).length ≤ (2 * C + 8) * (x.length + 1) ^ (max D 1) := by
    intro x i hi
    simp only [mkInit, unpackFst_packPair, unpackSnd_packPair] at hi ⊢
    have hi' : i ≤ (BitPolyAlgebra.unpackFst x).reverse.length := by simpa using hi
    have hrec0 : base (BitPolyAlgebra.unpackSnd x) = recF [] (BitPolyAlgebra.unpackSnd x) := rfl
    rw [hrec0, hinv_le i (BitPolyAlgebra.unpackFst x).reverse [] (BitPolyAlgebra.unpackSnd x) hi']
    simp only [packPair_length, List.append_nil, List.length_drop, List.length_reverse,
      List.length_take]
    have hfs : (BitPolyAlgebra.unpackFst x).length + (BitPolyAlgebra.unpackSnd x).length ≤ x.length := by
      unfold BitPolyAlgebra.unpackFst BitPolyAlgebra.unpackSnd; simp only [List.length_take, List.length_drop]; omega
    have hacc := hlen ((BitPolyAlgebra.unpackFst x).reverse.take i).reverse (BitPolyAlgebra.unpackSnd x)
    have htake : (((BitPolyAlgebra.unpackFst x).reverse.take i).reverse).length ≤ (BitPolyAlgebra.unpackFst x).length := by
      simp only [List.length_reverse, List.length_take]; omega
    have hacc2 : (recF ((BitPolyAlgebra.unpackFst x).reverse.take i).reverse (BitPolyAlgebra.unpackSnd x)).length ≤
        C * (x.length + 1) ^ (max D 1) := by
      have h1 : (((BitPolyAlgebra.unpackFst x).reverse.take i).reverse).length + (BitPolyAlgebra.unpackSnd x).length + 1 ≤ x.length + 1 := by
        omega
      have hp1 := Nat.pow_le_pow_left h1 D
      have hp2 := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left D 1)
      exact hacc.trans (Nat.mul_le_mul_left C (hp1.trans hp2))
    have hpow1 : x.length + 1 ≤ (x.length + 1) ^ (max D 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right D 1)
    have hCmul : (2 * C + 8) * (x.length + 1) ^ (max D 1) =
        2 * (C * (x.length + 1) ^ (max D 1)) + 8 * (x.length + 1) ^ (max D 1) := by ring
    omega
  have hIter := CleanPolyTM.iterOn hInit hStep (2 * C + 8) (max D 1) hbound
  have hExtract : CleanPolyTM (fun s => BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd s))) :=
    CleanPolyTM.comp (CleanPolyTM.comp CleanPolyTM.unpackSnd CleanPolyTM.unpackSnd) CleanPolyTM.unpackFst
  have hFinal := CleanPolyTM.comp hIter hExtract
  have heq : (fun x => BitPolyAlgebra.unpackFst (BitPolyAlgebra.unpackSnd (BitPolyAlgebra.unpackSnd
      (iterN iterStep (BitPolyAlgebra.unpackFst (mkInit x)) (BitPolyAlgebra.unpackSnd (mkInit x)))))) =
      (fun x => recF (BitPolyAlgebra.unpackFst x) (BitPolyAlgebra.unpackSnd x)) := by
    funext x
    simp only [mkInit, unpackFst_packPair, unpackSnd_packPair, iterN_eq_iterate]
    have hrec0 : base (BitPolyAlgebra.unpackSnd x) = recF [] (BitPolyAlgebra.unpackSnd x) := rfl
    have hlen_rev : (BitPolyAlgebra.unpackFst x).length = (BitPolyAlgebra.unpackFst x).reverse.length := (List.length_reverse).symm
    rw [hrec0, hlen_rev, hinv_le _ (BitPolyAlgebra.unpackFst x).reverse [] (BitPolyAlgebra.unpackSnd x) le_rfl]
    simp
    rw [hlen_rev, List.take_length, List.reverse_reverse]
  rwa [heq] at hFinal

/-! ## Unconditional Cobham soundness into Mathlib `Turing.FinTM2` -/

/-- The clean-machine closure properties. -/
theorem cleanPolyTMClosures : CleanPolyTMClosures :=
  ⟨CleanPolyTM.unpackFst,
   CleanPolyTM.unpackSnd,
   fun _ _ hf hg => CleanPolyTM.pair hf hg,
   fun _ _ _ _ hc h0 h1 h2 => CleanPolyTM.cond hc h0 h1 h2,
   fun _ _ _ C D hb h0 h1 hl => CleanPolyTM.boundedRec C D hb h0 h1 hl⟩

/-- Unconditional Cobham soundness theorem into `BitStackTM.CleanPolyTM`. -/
theorem BitPoly.toCleanPolyTM_unconditional {m : ℕ} {f : (Fin m → List Bool) → List Bool}
    (hf : BitPoly f) : CleanPolyTM (fun x => f (unpackTuple m x)) :=
  BitPoly.toCleanPolyTM cleanPolyTMClosures hf

/-- Translate a `BitStackTM.Stmt` to Mathlib's `Turing.TM2.Stmt` over
`Γ := fun _ => Bool`, resetting the internal state to `initVar` upon `.halt`
so the halting configuration matches `Turing.haltList` identically. -/
def toTM2Stmt {K Λ σ : Type} (initVar : σ) :
    Stmt K Λ σ → Turing.TM2.Stmt (fun _ : K => Bool) Λ σ
  | .push k f q => .push k f (toTM2Stmt initVar q)
  | .peek k f q => .peek k f (toTM2Stmt initVar q)
  | .pop k f q => .pop k f (toTM2Stmt initVar q)
  | .load f q => .load f (toTM2Stmt initVar q)
  | .branch f q₁ q₂ => .branch f (toTM2Stmt initVar q₁) (toTM2Stmt initVar q₂)
  | .goto f => .goto f
  | .halt => .load (fun _ => initVar) .halt

/-- Translate a `BitStackTM.Cfg` to Mathlib's `Turing.TM2.Cfg`, resetting `var`
to `initVar` when `l = none`. -/
def toTM2Cfg {K Λ σ : Type} (initVar : σ) (c : Cfg K Λ σ) :
    Turing.TM2.Cfg (fun _ : K => Bool) Λ σ where
  l := c.l
  var := match c.l with | none => initVar | some _ => c.var
  stk := c.stk

/-- Convert a `BitStackMachine` to a Mathlib `Turing.FinTM2` with `Bool` on all stacks. -/
@[reducible] def toFinTM2 (M : BitStackMachine) : Turing.FinTM2 where
  K := M.K
  kDecidableEq := M.kDec
  kFin := M.kFin
  k₀ := M.k₀
  k₁ := M.k₁
  Γ := fun _ => Bool
  Λ := M.Λ
  main := M.main
  ΛFin := M.lFin
  σ := M.σ
  initialState := M.initVar
  σFin := M.sFin
  Γk₀Fin := inferInstance
  m := fun l => toTM2Stmt M.initVar (M.prog l)

private theorem stepAux_toTM2Stmt {K Λ σ : Type} [DecidableEq K]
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

private theorem evals_haltsExact (M : BitStackMachine) {t : ℕ}
    {c c_end : Cfg M.K M.Λ M.σ} (hhalt : HaltsExact M.prog t c c_end) :
    (flip bind (toFinTM2 M).step)^[t] (some (toTM2Cfg M.initVar c)) =
      some (toTM2Cfg M.initVar c_end) := by
  induction t generalizing c with
  | zero =>
    rcases hhalt with ⟨hrun, _, _⟩
    simp [runN] at hrun
    subst hrun
    rfl
  | succ t ih =>
    rcases hhalt with ⟨hrun, hnone, hlt⟩
    have hne0 : c.l ≠ none := hlt 0 (Nat.succ_pos t)
    cases c with
    | mk l v S =>
      cases l with
      | none => exact absurd rfl hne0
      | some lab =>
        rw [Function.iterate_succ_apply]
        have hstep : (flip bind (toFinTM2 M).step) (some (toTM2Cfg M.initVar ⟨some lab, v, S⟩)) =
            some (toTM2Cfg M.initVar (stepAux (M.prog lab) v S)) := by
          change Turing.TM2.step (toFinTM2 M).m ⟨some lab, v, S⟩ = _
          simp only [Turing.TM2.step, toFinTM2]
          rw [stepAux_toTM2Stmt]
        rw [hstep]
        apply ih
        refine ⟨hrun, hnone, fun s hs => ?_⟩
        exact hlt (s + 1) (Nat.succ_lt_succ hs)

private theorem toTM2Cfg_initCfg (M : BitStackMachine) (x : List Bool) :
    toTM2Cfg M.initVar (initCfg M x) = Turing.initList (toFinTM2 M) x := by
  unfold toTM2Cfg initCfg Turing.initList toFinTM2
  simp only
  congr 1
  funext k
  by_cases hk : k = M.k₀
  · subst hk
    simp
  · simp [hk]

private theorem toTM2Cfg_halt (M : BitStackMachine) (c : Cfg M.K M.Λ M.σ)
    (hnone : c.l = none) (hclean : ∀ k, k ≠ M.k₁ → c.stk k = []) :
    toTM2Cfg M.initVar c = Turing.haltList (toFinTM2 M) (c.stk M.k₁) := by
  unfold toTM2Cfg Turing.haltList toFinTM2
  cases c with
  | mk l v S =>
    cases hnone
    simp only
    congr 1
    funext k
    by_cases hk : k = M.k₁
    · subst hk
      simp
    · simp only [hk, ↓reduceDIte]; exact hclean k hk

/-- Unconditional bridge: every `CleanPolyTM f` is realized in polynomial
`Turing.TM2OutputsInTime` steps by `toFinTM2 M` (with `Bool` on every stack). -/
theorem cleanPolyTM_to_finTM2 {f : List Bool → List Bool} (hf : CleanPolyTM f) :
    ∃ (M : BitStackMachine) (C D : ℕ),
      ∀ (x : List Bool) (T : ℕ), C * (x.length + 1) ^ D ≤ T →
        Nonempty (Turing.TM2OutputsInTime (toFinTM2 M) x (some (f x)) T) := by
  rcases hf with ⟨M, C, D, hM⟩
  refine ⟨M, C, D, fun x T hT => ?_⟩
  rcases hM x with ⟨t, ht, hnone, hout, hclean⟩
  obtain ⟨t', ht'le, hexact⟩ := exists_haltsExact M.prog hnone
  have heval := evals_haltsExact M hexact
  rw [toTM2Cfg_initCfg, toTM2Cfg_halt M _ hnone hclean, hout] at heval
  refine ⟨{
    steps := t'
    evals_in_steps := heval
    steps_le_m := ht'le.trans (ht.trans hT)
  }⟩

end BitStackTM
end EntropyGames.TM2
