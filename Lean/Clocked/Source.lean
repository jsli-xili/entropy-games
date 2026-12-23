import Clocked.Loader
import Clocked.Odds

/-! Each primitive predicate uses one fixed pair of stochastic machines.
    The instance parameter only sets the timer's reload value. -/
namespace Clocked
open TrialMachine CounterCompiler EntropyGames.Blind AppendixTrials
set_option autoImplicit false

theorem range_loader {I X A : Type} [DecidableEq I] (M : Machine I X A) (i : I) (x n : ℕ) :
    (∃ r, allowed (loader M i) x r ∧ exactFields r.2 ∧ r.1 = n) ↔
      Runs M M.start (addInput i 0 x) n := by
  have equiv (w : List (A ⊕ Bool)) :
      (syntaxOK (loader M i) (pad x w) ∧ exactFields (record (loader M i) (pad x w)).2 ∧
        (record (loader M i) (pad x w)).1 = n) ↔
        checks M (normal M.start) (embed (addInput i 0 x)) n w := by
    rw [record_exact,record_size,syntaxOK,pad,loader_end,loader_labels,load_marks,checks,
        ← load_legal, (embed_zero _).mpr rfl]
    rfl
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,he,hn⟩
    exact recover_run _ _ _ _ w ((equiv w).mp ⟨hw,he,hn⟩)
  · intro h
    obtain ⟨w,hw⟩ := compile_run _ h
    have hh := (equiv w).mpr hw
    exact ⟨_,⟨w,hh.1,rfl⟩,hh.2⟩

def coreMachine (p : Block) := bank (capacity p) (base p) (base p).length

def parser (p : Block) :=
  loader (unary (coreMachine p) 0) (finite (capacity p) 1)

variable {p : Block} {R : CounterCompiler.Test}

theorem parser_spec (h : Evaluates p R) (x n : ℕ) :
    (∃ r, allowed (parser p) x r ∧ exactFields r.2 ∧ r.1 = n) ↔
      0 < n ∧ ∃ k, R (x,n,k) := by
  rw [parser,range_loader,input_shift]
  have hb := base_spec (e:=(base p).length) h (Contains.self (base p))
    (addInput 0 (addInput 1 0 x) n)
  have hr : 1 ≤ capacity p := le_trans (by decide : 1 ≤ 3) (le_max_left _ _)
  have hf : finite (capacity p) 0 = 0 := by ext;simp [finite]
  unfold CounterCompiler.H at hb
  rw [← cut_input _ _ _ (Nat.zero_le _),← cut_input _ _ _ hr,hf] at hb
  refine and_congr_right (fun _ => ?_)
  have hz : CounterCompiler.cut (capacity p) 0 = 0 := rfl
  rw [hz] at hb
  refine hb.trans ?_
  simp [addInput]

def amplifier (p : Block) := automaton (strictW (system (parser p)))
def accumulator (p : Block) := automaton (listW (system (parser p)))

theorem amplifier_dyadic (p : Block) : Dyadic (amplifier p) := automaton_dyadic _
theorem accumulator_dyadic (p : Block) : Dyadic (accumulator p) := automaton_dyadic _

theorem rate_input (h : Evaluates p R) (x : ℕ) :
    (∃ w, 4/5 < accept (timed (amplifier p) singleDriver x) w) ↔
      ∃ n, 0 < n ∧ ∃ k, R (x,n,k) := by
  rw [amplifier,strict_timed]
  constructor
  · rintro ⟨r,hr,he⟩
    exact ⟨r.1,(parser_spec h _ _).mp ⟨r,hr,he,rfl⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨r,hr,he,_⟩ := (parser_spec h _ _).mpr hn
    exact ⟨r,hr,he⟩

theorem value_input (h : Evaluates p R) (x : ℕ) :
    ValueOne (timed (accumulator p) listDriver x) ↔
      ∀ N : ℕ, ∃ n, N < n ∧ ∃ k, R (x,n,k) := by
  rw [accumulator,value_timed]
  constructor
  · intro hv N
    obtain ⟨r,hr,he,hn⟩ := hv N
    exact ⟨r.1,hn,((parser_spec h _ _).mp ⟨r,hr,he,rfl⟩).2⟩
  · intro hv N
    obtain ⟨n,hn,hk⟩ := hv N
    obtain ⟨r,hr,he,hs⟩ := (parser_spec h x n).mpr ⟨by omega,hk⟩
    exact ⟨r,hr,he,by omega⟩

theorem accumulator_lt (p : Block) (x : ℕ) :
    ∀ w, accept (timed (accumulator p) listDriver x) w < 1 :=
  timed_lt _ _

end Clocked
