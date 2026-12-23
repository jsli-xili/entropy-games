import Clocked.Plan

/-! The projection preserves every word and every finite-horizon
    adaptive optimum. No bijection on histories is needed. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false
open Filter
open scoped Topology
variable {U V : Type} [DecidableEq U] [DecidableEq V] {W : Wiring U} {Z : Wiring V}
  {π : U → V} (hp : Hom W Z π)
include hp

theorem step_map (a : Bool) {f : U → ℚ} {g : V → ℚ}
    (hf : ∀ i, f i = g (π i)) (i : U) :
    step W a f i = step Z a g (π i) := by
  simp only [step,← hp.pair,hp.special,hf,hp.add,Prod.map_fst,Prod.map_snd]

theorem play_map (w : List Bool) (i : U) : play W w i = play Z w (π i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => exact step_map hp a ih i

theorem obs_map (n : ℕ) (i : U) : observed W n i = observed Z n (π i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg₂ max (step_map hp false ih i) (step_map hp true ih i)

variable [Fintype U] [Fintype V]

theorem total_map (i : U) (w : List Bool) :
    total (wireGame W) i w = total (wireGame Z) (π i) w := by
  rw [play_total,play_total,play_map hp]

theorem strict_map (i : U) :
    Strict (wireGame W) i ↔ Strict (wireGame Z) (π i) := by
  have he : root (wireGame W) i = root (wireGame Z) (π i) := by
    funext k
    simp only [root,EntropyGames.Blind.H,best,total_map hp]
  have h := rate_limit (wireGame W) i
  rw [he] at h
  rw [Strict,Strict,tendsto_nhds_unique h (rate_limit _ _)]

theorem bound_map (i : U) :
    Bounded (wireGame W) i ↔ Bounded (wireGame Z) (π i) := by
  simp only [Bounded,EntropyGames.Blind.H,best,total_map hp]

theorem stream_map (i : U) (f : ℕ → Bool) :
    streamRoot (wireGame W) i f = streamRoot (wireGame Z) (π i) f := by
  funext k
  simp only [streamRoot,mass,total_map hp]

theorem linear_map (i : U) (h : LinearFull Z (π i)) : LinearFull W i := by
  obtain ⟨c,hc,ho⟩ := h
  refine ⟨c,hc,fun n hn => ?_⟩
  obtain ⟨hu,σ,hσ⟩ := ho n hn
  obtain ⟨s,hs⟩ := (observed_max W n i).1
  obtain ⟨t,ht⟩ := (observed_max Z n (π i)).1
  constructor
  · intro r
    apply (adaptive_upper W r n [] i).trans
    rw [obs_map hp,← ht]
    exact hu t
  · refine ⟨s,?_⟩
    dsimp only at hs
    rw [hs,obs_map hp]
    exact hσ.trans (adaptive_upper Z σ n [] (π i))

omit hp in
theorem sparse_map {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)
    {d : ℕ} (X : Source P d) (m : Mode) {ρ : U → Node Q d}
    (hh : Hom W (machine P X m) ρ) (i : U) (hi : ρ i = gate P X P.start 0)
    (hc : Commands P) : Sparse W i := by
  refine ⟨?_,fun a j k => unit_weight W j k a,wire_degree W⟩
  obtain ⟨a,ha⟩ := hc.2
  let v := [a].map some ++ [none]
  have hg : 1 < normCount P m v := by
    have hb (m : Mode) : normCount P m [] = 1 := by simp [normCount]
    unfold v
    cases m with
    | amplify => rw [amplify_reset,hb];linarith
    | deposit => rw [deposit_reset,hb];linarith
  obtain ⟨w,_,hw⟩ := write_word P X m v
  by_contra hn
  have he := flat_if_missing W i hn w
  rw [play_map hh,hi] at he
  exact hg.ne ((hw P.start).symm.trans he).symm

end Clocked
