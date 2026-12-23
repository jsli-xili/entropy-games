import Brackets.Upper
import Brackets.Lower

/-! A witness carries the two endpoints, a returning word, and a
    closed-set bound. Both endpoints are produced by a single search. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Primrec
abbrev Window := Frac × Frac
abbrev Cert := Window × Test × (List ℕ × ℕ)

def Verify (g : Code) (e : Frac) (c : Cert) :=
  Good c.1.1 ∧ Good c.1.2 ∧ Close c.1.1 c.1.2 e ∧
  Lower g c.1.1 c.2.1 ∧ Upper g c.1.2 c.2.2

def Accurate (r : ℝ) (e : Frac) (w : Window) :=
  Good w.1 ∧ Good w.2 ∧ (val w.1:ℝ) < r ∧ r < (val w.2:ℝ) ∧ val w.2 - val w.1 < val e

def request (x : ℕ) : ℕ × Frac := (Encodable.decode x).getD default
def witness (k : ℕ) : Cert := (Encodable.decode k).getD default
def checks (x k : ℕ) :=
  Verify (readTable (request x).1) (request x).2 (witness k)

theorem verify_pr {X : Type} [Primcodable X] {g : X → Code} {e : X → Frac} {c : X → Cert}
    (hg : Primrec g) (he : Primrec e) (hc : Primrec c) :
    PrimrecPred (fun x => Verify (g x) (e x) (c x)) := by
  have hp := fst.comp (fst.comp hc)
  have hq := snd.comp (fst.comp hc)
  unfold Verify
  exact (good_pr.comp hp).and ((good_pr.comp hq).and
    ((close_pr hp hq he).and ((lower_pr hg hp (fst.comp (snd.comp hc))).and
      (upper_pr hg hq (snd.comp (snd.comp hc))))))

theorem checks_pr : PrimrecRel checks := by
  have hi : Primrec request := option_getD_default.comp Primrec.decode
  have hw : Primrec witness := option_getD_default.comp Primrec.decode
  have hx : Primrec (fun z : ℕ × ℕ => request z.1) := hi.comp fst
  have hc : Primrec (fun z : ℕ × ℕ => witness z.2) := hw.comp snd
  have hg := readTable_pr.comp (fst.comp hx)
  exact verify_pr hg (snd.comp hx) hc

variable {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (s : Fin n)
  {e : Frac} (he : Good e)
include he

theorem accurate {c : Cert} (hc : Verify (data G s) e c) :
    Accurate (rate G s) e c.1 := by
  obtain ⟨hp,hq,hd,hl,hu⟩ := hc
  exact ⟨hp,hq,(lower_iff G s (NeZero.pos m) hp).mp ⟨_,hl⟩,
    (Brackets.upper_iff G s hq).mp ⟨_,hu⟩,(close_iff hp hq he).mp hd⟩

theorem exists_cert : ∃ c, Verify (data G s) e c := by
  obtain ⟨⟨a,b,t,u⟩,ha,hb,hw,hl,hu⟩ := bracket_exists G s (val e) (positive he)
  change 0 < a at ha
  change 0 < b at hb
  obtain ⟨p,hp,hpa⟩ := represent a ha
  obtain ⟨q,hq,hqb⟩ := represent b hb
  have hl' : (val p:ℝ) < rate G s := by
    rw [hpa]
    exact (low_exact G s a ha).mp ⟨t,hl⟩
  have hu' : rate G s < (val q:ℝ) := by
    rw [hqb]
    exact (high_exact G s b hb).mp ⟨u,hu⟩
  obtain ⟨t',ht⟩ := (lower_iff G s (NeZero.pos m) hp).mpr hl'
  obtain ⟨u',hu'⟩ := (Brackets.upper_iff G s hq).mpr hu'
  refine ⟨((p,q),t',u'),hp,hq,(close_iff hp hq he).mpr ?_,ht,hu'⟩
  rw [hpa,hqb]
  exact hw

end Brackets
