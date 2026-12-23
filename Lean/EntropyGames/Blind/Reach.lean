import EntropyGames.Blind.Dyadic
import EntropyGames.Blind.ReadWrite

/-! The unique row of degree three survives restriction to reachable states. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)
variable {d : ℕ} (X : Source P d) (m : Mode)

theorem flat_if_missing {S : Type} [Fintype S] [DecidableEq S] (W : Wiring S) (i : S)
    (h : ¬ Via (wireGame W) i W.z) (w : List Bool) : play W w i = 1 := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    have hi : i ≠ W.z := fun he => h (he ▸ via_self _ _)
    have hv (j : S) (he : j = (W.pair i a).1 ∨ j = (W.pair i a).2) :
        ¬ Via (wireGame W) j W.z := by
      intro hj
      apply h
      refine via_trans _ (j:=j) ⟨[a],?_⟩ hj
      simp only [entry,product,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
      change 0 < ((wireWeight W a i j : ℚ) : ℝ)
      rcases he with rfl | rfl <;> simp [wireWeight,hi] <;> split <;> norm_num
    rw [play,step,ih _ (hv _ (.inl rfl)),ih _ (hv _ (.inr rfl))]
    norm_num [hi]

theorem exceptional_reachable (hc : Commands P) :
    Via (binary (compiler P X) m) (gate P X P.start 0) shared := by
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
  have hh : sim P X m w P.start = 1 :=
    flat_if_missing (machine P X m) (gate P X P.start 0) hn w
  exact hg.ne ((hw P.start).symm.trans hh).symm

end EntropyGames.Blind
