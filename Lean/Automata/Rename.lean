import Automata.Enumerate
import EntropyGames.Blind.Hierarchy

/-! Number the states and actions without changing any finite horizon.
    The result can be passed to the original primitive recursive tests. -/
namespace TrialMachine
open EntropyGames.Blind
set_option autoImplicit false
variable {Q A : Type} [Fintype Q]

variable {S B : Type} [Fintype S] (G : Arena Q A) (e : S ≃ Q) (f : B ≃ A)

def renamed : Arena S B where
  mat b := Matrix.of fun i j => G.mat (f b) (e i) (e j)
  nonneg b i j := G.nonneg _ _ _
  live b i := by
    obtain ⟨j,hj⟩ := G.live (f b) (e i)
    exact ⟨e.symm j,by simpa using hj⟩

variable [DecidableEq Q] [DecidableEq S]

theorem product_renamed (v : List B) (i j : S) :
    product (renamed G e f) v i j = product G (v.map f) (e i) (e j) := by
  induction v generalizing i with
  | nil => simp [product,Matrix.one_apply]
  | cons a v ih =>
    have hm {T C : Type} [Fintype T] [DecidableEq T] (H : Arena T C)
        (c : C) (u : List C) (x y : T) :
        product H (c::u) x y = ∑ j, H.mat c x j * product H u j y := by
      simp [product,Matrix.mul_apply]
    rw [List.map_cons,hm,hm]
    simp only [ih]
    exact e.sum_comp (fun k => G.mat (f a) (e i) k * product G (v.map f) k (e j))

theorem total_renamed (v : List B) (i : S) :
    total (renamed G e f) i v = total G (e i) (v.map f) := by
  simp only [total,product_renamed]
  exact e.sum_comp _

variable [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem horizon_renamed (i : S) (k : ℕ) :
    H (renamed G e f) i k = H G (e i) k := by
  apply le_antisymm
  · obtain ⟨w,rfl,hw⟩ := H_word (renamed G e f) i k
    rw [← hw,mass,total_renamed]
    simpa only [mass,List.length_map] using le_H G (e i) (w.map f)
  · obtain ⟨v,rfl,hv⟩ := H_word G (e i) k
    rw [← hv]
    have h := le_H (renamed G e f) i (v.map f.symm)
    rw [mass,total_renamed] at h
    simpa [List.map_map,Function.comp_def,mass] using h

theorem rate_renamed (i : S) :
    rate (renamed G e f) i = rate G (e i) := by
  apply tendsto_nhds_unique (rate_limit (renamed G e f) i)
  have he : root (renamed G e f) i = root G (e i) := by
    funext k
    simp only [root,horizon_renamed]
  rw [he]
  exact rate_limit G (e i)

theorem bounded_renamed (i : S) :
    Bounded (renamed G e f) i ↔ Bounded G (e i) := by
  simp only [Bounded,horizon_renamed]

end TrialMachine
