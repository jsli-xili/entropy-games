import EntropyGames.RatGame

/- Complete histories for pure strategies. No new assumption on the game.
   The complete transcript records (Despot, Tribune, People) for every earlier
   round. The compressed transcript in HistoryDeterminacy records Despot
   states only. For each fixed pair we reconstruct exactly the visited transcript. -/

namespace EntropyGames.FullHistory
set_option autoImplicit false
variable {D T P : Type} [Fintype D] [Fintype P]
variable (R : RatGame D T P)

def MinStrategy :=
  List (D × T × P) → (i : D) → {t : T // t ∈ R.nextT i}

def MaxStrategy :=
  List (D × T × P) → D → (t : T) → {p : P // p ∈ R.nextP t}

def minPos (s : R.toIntGame.DespotPolicy) : MinStrategy R :=
  fun _ i => ⟨s.val i, s.property i⟩

def maxPos (t : R.toIntGame.TribunePolicy) : MaxStrategy R :=
  fun _ _ a => ⟨t.val a, t.property a⟩

variable (σ : MinStrategy R) (τ : MaxStrategy R)

def weight : ℕ → List (D × T × P) → D → ℝ
  | 0, _, _ => 1
  | k+1, h, i =>
    let a := (σ h i).val
    let b := (τ h i a).val
    ∑ j : D, (R.weight b j : ℝ) * weight k (h ++ [(i, a, b)]) j

noncomputable def payoff (i : D) : ℝ :=
  Filter.limsup (fun k : ℕ => (weight R σ τ k [] i) ^ ((k : ℝ)⁻¹)) Filter.atTop

def replay (l : List D) : List (D × T × P) :=
  l.foldl (fun h i =>
    let a := (σ h i).val
    h ++ [(i, a, (τ h i a).val)]) []

def projectMin : DespotHistoryStrategy R.toIntGame :=
  fun l i => σ (replay R σ τ l) i

def projectMax : TribuneHistoryStrategy R.toIntGame :=
  fun l i a => τ (replay R σ τ l) i a

theorem replay_snoc (l : List D) (i : D) :
    replay R σ τ (l ++ [i]) =
      let h := replay R σ τ l
      let a := (σ h i).val
      h ++ [(i, a, (τ h i a).val)] := by
  unfold replay
  rw [List.foldl_append]
  rfl

theorem weight_eq (k : ℕ) (l : List D) (i : D) :
    weight R σ τ k (replay R σ τ l) i =
      ratHistoryWeight R (projectMin R σ τ) (projectMax R σ τ) k l i := by
  induction k generalizing l i with
  | zero => rfl
  | succ k ih =>
    rw [weight, ratHistoryWeight]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := ih (l ++ [i]) j
    rw [replay_snoc] at h
    exact congrArg (fun x : ℝ => (R.weight (projectMax R σ τ l i
      (projectMin R σ τ l i).val).val j : ℝ) * x) h

theorem payoff_eq (i : D) :
    payoff R σ τ i =
      ratHistoryPayoff R (projectMin R σ τ) (projectMax R σ τ) i := by
  unfold payoff ratHistoryPayoff
  apply Filter.limsup_congr
  exact Filter.Eventually.of_forall fun k =>
    congrArg (fun x : ℝ => x ^ ((k : ℝ)⁻¹)) (weight_eq R σ τ k [] i)

theorem transfer_saddle
    (s : R.toIntGame.DespotPolicy) (t : R.toIntGame.TribunePolicy) (v : D → ℝ)
    (h : (∀ b i, ratHistoryPayoff R (DespotPolicy.toHistory s) b i ≤ v i) ∧
         (∀ a i, v i ≤ ratHistoryPayoff R a (TribunePolicy.toHistory t) i)) :
    (∀ b i, payoff R (minPos R s) b i ≤ v i) ∧
    (∀ a i, v i ≤ payoff R a (maxPos R t) i) := by
  constructor
  · intro b i
    rw [payoff_eq]
    exact h.1 (projectMax R (minPos R s) b) i
  · intro a i
    rw [payoff_eq]
    exact h.2 (projectMin R a (maxPos R t)) i

end EntropyGames.FullHistory
