import Automata.Table

/-! A binary unit-weight table can be written from two lists of
    successor lists. The encoding uses the same numbering as dense. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

open EntropyGames.Blind

abbrev Graph := ℕ × ℕ × List (List (List ℕ))

def bit (r : List ℕ) (j : ℕ) : ℕ := if j ∈ r then 1 else 0

def rowBits (n : ℕ) (r : List ℕ) := (List.range n).map (bit r)
def matrixBits (n : ℕ) (m : List (List ℕ)) := m.map (rowBits n)

def expand (g : Graph) : Code :=
  (g.1,2,1,g.2.1,g.2.2.map (matrixBits g.1))

open Primrec in
theorem bit_pr : Primrec₂ bit := by
  have he : PrimrecRel (fun (i j : ℕ) => i = j) := Primrec.eq
  have hm : PrimrecPred (fun p : List ℕ × ℕ => p.2 ∈ p.1) :=
    (he.exists_mem_list.comp fst snd).of_eq fun p => by simp
  exact to₂ (Primrec.ite hm (const 1) (const 0))

open Primrec in
theorem row_pr : Primrec₂ rowBits :=
  to₂ (list_map (list_range.comp fst) (to₂ (bit_pr.comp (snd.comp fst) snd)))

open Primrec in
theorem matrix_pr : Primrec₂ matrixBits :=
  to₂ (list_map snd (to₂ (row_pr.comp (fst.comp fst) snd)))

open Primrec in
theorem expand_pr : Primrec expand :=
  fst.pair ((const 2).pair ((const 1).pair ((fst.comp snd).pair
    (list_map (snd.comp snd) (to₂ (matrix_pr.comp (fst.comp fst) snd))))))

variable {S : Type} [Fintype S] [Encodable S] [DecidableEq S] (W : Wiring S)
abbrev Number (S : Type) [Fintype S] := Fin (Fintype.card S)
def rank (s : S) := ((enumeration S).symm s).val

def edges (i : S) (a : Bool) :=
  [rank (W.pair i a).1,rank (W.pair i a).2] ++
    if i = W.z ∧ a = true then [rank W.extra] else []

def graph (i : S) : Graph :=
  (Fintype.card S, rank i, List.ofFn fun a : Fin 2 =>
    List.ofFn fun j : Number S => edges W (enumeration S j) (twoBits a))

omit [DecidableEq S] in
theorem rank_iff (j : Number S) (s : S) : j.val = rank s ↔ enumeration S j = s := by
  rw [rank,← Fin.ext_iff,Equiv.eq_symm_apply]

theorem edge_bit (a : Bool) (i : S) (j : Number S) :
    (bit (edges W i a) j.val : ℚ) = (wireGame W).mat a i (enumeration S j) := by
  change _ = wireWeight W a i (enumeration S j)
  have hsep := W.separate i a
  by_cases h : i = W.z ∧ a = true
  · obtain ⟨rfl,rfl⟩ := h
    have hf := W.fresh₁
    have hg := W.fresh₂
    simp [bit,edges,rank_iff,wireWeight]
    split_ifs <;> norm_num <;> grind
  · simp [bit,edges,h,rank_iff,wireWeight]
    split_ifs <;> norm_num <;> grind

theorem den_unit :
    denominator (renamed (wireGame W) (enumeration S) twoBits) = 1 := by
  refine Finset.prod_eq_one (fun a _ => Finset.prod_eq_one fun i _ =>
    Finset.prod_eq_one fun j _ => ?_)
  change ((wireGame W).mat (twoBits a) (enumeration S i) (enumeration S j)).den = 1
  rcases unit_weight W (enumeration S i) (enumeration S j) (twoBits a) with h|h <;> simp [h]

theorem expand_graph (i : S) : expand (graph W i) = dense (wireGame W) i := by
  let G := renamed (wireGame W) (enumeration S) twoBits
  have hrow (a : Fin 2) (j : Number S) :
      rowBits (Fintype.card S) (edges W (enumeration S j) (twoBits a)) =
        List.ofFn (numerator G a j) := by
    apply List.ext_getElem
    · simp [rowBits]
    intro k hk hk'
    have hn : k < Fintype.card S := by simpa [rowBits] using hk
    simp only [rowBits,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    apply Nat.cast_injective (R:=ℚ)
    rw [numerator_eq,show denominator G = 1 from den_unit W,Nat.cast_one,one_mul]
    exact edge_bit W (twoBits a) (enumeration S j) ⟨k,hn⟩
  unfold dense data
  rw [den_unit]
  simp only [expand,graph,rank,matrixBits,List.map_ofFn,Function.comp_def,hrow]
  rfl

end CounterCompiler
