import EntropyGames.TM2.BitPolyOracleEval

/- A test of the mathematical specification of the final machine. Prove that
   complete input and output streams can be distinguished even when an
   unknown suffix is present. No assumption about the solver is used. -/
namespace EntropyGames.Contract
open TM2 TM2.BitPolyRatSolver
set_option autoImplicit false

private theorem positions {n : ℕ} {α : Type} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) : f = g := by
  funext i
  have hh := congrArg (fun x => x[i.val]?) h
  simpa using hh

private theorem edges {n m : ℕ} (f g : Fin n → Finset (Fin m))
    (h : (List.finRange n).map (fun i => ((f i).sort (· ≤ ·)).map Fin.val) =
      (List.finRange n).map (fun i => ((g i).sort (· ≤ ·)).map Fin.val)) : f = g := by
  funext i
  have hi : ((f i).sort (· ≤ ·)).map Fin.val = ((g i).sort (· ≤ ·)).map Fin.val :=
    congrFun (positions h) i
  ext a
  have hm : a.val ∈ ((f i).sort (· ≤ ·)).map Fin.val ↔
      a.val ∈ ((g i).sort (· ≤ ·)).map Fin.val := by rw [hi]
  simp only [List.mem_map, Finset.mem_sort] at hm
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := hm.mp ⟨a,ha,rfl⟩
    exact (Fin.ext he : v = a) ▸ hv
  · intro ha
    obtain ⟨v,hv,he⟩ := hm.mpr ⟨a,ha,rfl⟩
    exact (Fin.ext he : v = a) ▸ hv

structure Query where
  n : ℕ
  m : ℕ
  r : ℕ
  R : RatGame (Fin n) (Fin m) (Fin r)
  q : ℚ

def input (x : Query) := encodeRatGame x.R ++ encodeRat x.q

theorem input_prefix {x y : Query} {u v : List Bool}
    (h : input x ++ u = input y ++ v) : x = y ∧ u = v := by
  obtain ⟨n,m,r,R,q⟩ := x
  obtain ⟨n',m',r',S,p⟩ := y
  simp only [input,encodeRatGame,List.append_assoc] at h
  obtain ⟨hn,h⟩ := encodeNat_prefix_free h
  subst n'
  obtain ⟨hm,h⟩ := encodeNat_prefix_free h
  subst m'
  obtain ⟨hr,h⟩ := encodeNat_prefix_free h
  subst r'
  obtain ⟨hs,h⟩ := encodeList_prefix_free (encodeList_prefix_free encodeNat_prefix_free) h
  obtain ⟨ht,h⟩ := encodeList_prefix_free (encodeList_prefix_free encodeNat_prefix_free) h
  obtain ⟨hw,h⟩ := encodeList_prefix_free (encodeList_prefix_free encodeRat_prefix_free) h
  obtain ⟨hq,hu⟩ := encodeRat_prefix_free h
  have he := edges R.nextT S.nextT hs
  have hf := edges R.nextP S.nextP ht
  have hg : R.weight = S.weight := by
    funext i
    exact positions (congrFun (positions hw) i)
  have heq : R = S := by
    cases R; cases S
    simp only at he hf hg
    congr
  subst p
  subst S
  exact ⟨rfl,hu⟩

variable {n m r : ℕ} {G : Game (Fin n) (Fin m) (Fin r)}
private theorem solution_prefix {s t : ExactGameSolution G} {u v : List Bool}
    (h : encodeExactSolution s ++ u = encodeExactSolution t ++ v) : s = t ∧ u = v := by
  simp only [encodeExactSolution,List.append_assoc] at h
  obtain ⟨h₁,h⟩ := encodeList_prefix_free encodeNat_prefix_free h
  obtain ⟨h₂,h⟩ := encodeList_prefix_free encodeNat_prefix_free h
  obtain ⟨h₃,h⟩ := encodeList_prefix_free (encodeList_prefix_free encodeInt_prefix_free) h
  refine ⟨encodeExactSolution_injective ?_,h⟩
  simp only [encodeExactSolution,h₁,h₂,h₃]

theorem different_codes (o : Ordering) :
    EntropyGames.encodeOrderingPair o ≠ BitPolyThreshold.encodeOrdering o := by
  cases o <;> simp [EntropyGames.encodeOrderingPair, BitPolyThreshold.encodeOrdering, encodeNat, encodeNatBits]

private theorem order_prefix {a b : Ordering} {u v : List Bool}
    (h : BitPolyThreshold.encodeOrdering a ++ u = BitPolyThreshold.encodeOrdering b ++ v) :
    a = b ∧ u = v := by
  cases a <;> cases b <;> simp [BitPolyThreshold.encodeOrdering,encodeNat,encodeNatBits] at h ⊢ <;>
    assumption

def output (s : ExactGameSolution G) (o : Fin n → Ordering) (z : Ordering) :=
  encodeRatFullSolution s o ++ BitPolyThreshold.encodeOrdering z

theorem output_prefix {s t : ExactGameSolution G} {o w : Fin n → Ordering}
    {a b : Ordering} {u v : List Bool}
    (h : output s o a ++ u = output t w b ++ v) :
    s = t ∧ o = w ∧ a = b ∧ u = v := by
  simp only [output,encodeRatFullSolution,List.append_assoc] at h
  obtain ⟨hs,h⟩ := solution_prefix h
  obtain ⟨ho,h⟩ := encodeList_prefix_free order_prefix h
  exact ⟨hs,positions ho,order_prefix h⟩

end EntropyGames.Contract
