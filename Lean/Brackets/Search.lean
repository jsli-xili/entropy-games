import Brackets.Certificate

/-! A single Mathlib partial-recursive code accepts the game table and
    a rational accuracy. It returns only the four endpoint integers. -/
namespace Brackets
open EntropyGames.Blind TrialMachine
set_option autoImplicit false
open Nat.Partrec Encodable

theorem search_code {P : ℕ → ℕ → Prop} (hP : PrimrecRel P) {out : ℕ → ℕ}
    (hout : Primrec out) :
    ∃ c : Nat.Partrec.Code, ∀ x, (∃ k, P x k) →
      ∃ k, P x k ∧ c.eval x = Part.some (out k) := by
  classical
  let t (x k : ℕ) := Part.some (decide (P x k))
  have hp : Partrec₂ t := by
    have hh : Primrec (fun p : ℕ × ℕ => decide (P p.1 p.2)) :=
      PrimrecPred.decide hP
    exact hh.to_comp.partrec
  have hf : Partrec (fun x => Nat.rfind (t x)) := Partrec.rfind hp
  have he : Primrec₂ (fun (_ k : ℕ) => out k) :=
    Primrec.to₂ (hout.comp Primrec.snd)
  have hm : Partrec (fun x => Part.map (fun k => out k) (Nat.rfind (t x))) :=
    hf.map he.to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hm)
  refine ⟨c,fun x hx => ?_⟩
  have hd : (Nat.rfind (t x)).Dom := by
    refine (@Nat.rfind_dom (t x)).mpr ?_
    obtain ⟨n,hn⟩ := hx
    exact ⟨n,by simp [t,hn],fun _ => trivial⟩
  let k := (Nat.rfind (t x)).get hd
  have hk : k ∈ Nat.rfind (t x) := ⟨hd,rfl⟩
  refine ⟨k,?_,?_⟩
  · simpa [t] using Nat.rfind_spec hk
  · rw [hc,Part.eq_some_iff]
    exact (Part.mem_map_iff _).mpr ⟨k,hk,rfl⟩

theorem finder :
    ∃ c : Nat.Partrec.Code, ∀ x, (∃ k, checks x k) →
      ∃ k, checks x k ∧ c.eval x = Part.some (encode (witness k).1) := by
  have hw : Primrec witness := Primrec.option_getD_default.comp Primrec.decode
  have he : Primrec (fun k => encode (witness k).1) :=
    Primrec.encode.comp (Primrec.fst.comp hw)
  exact search_code checks_pr he

def input {n m : ℕ} (G : Arena (Fin n) (Fin m)) (s : Fin n) (e : Frac) :=
  encode (encode (data G s),e)

theorem read_input {n m : ℕ} (G : Arena (Fin n) (Fin m)) (s : Fin n) (e : Frac) (k : ℕ) :
    checks (input G s e) k ↔ Verify (data G s) e (witness k) := by
  simp only [checks,input,request,encodek,Option.getD_some,readTable]

theorem approximation_machine :
    ∃ c : Nat.Partrec.Code,
    ∀ {n m : ℕ} [NeZero m] (G : Arena (Fin n) (Fin m)) (s : Fin n)
      (e : Frac), Good e →
    ∃ (w : Window) (b : ℕ), c.eval (input G s e) = Part.some (encode w) ∧
      c.evaln b (input G s e) = some (encode w) ∧ Accurate (rate G s) e w := by
  obtain ⟨c,hc⟩ := finder
  refine ⟨c,?_⟩
  intro n m _ G s e he
  obtain ⟨v,hv⟩ := exists_cert G s he
  have hex : ∃ k, checks (input G s e) k := by
    refine ⟨encode v,(read_input _ _ _ _).mpr ?_⟩
    simpa only [witness,encodek,Option.getD_some] using hv
  obtain ⟨k,hk,ho⟩ := hc _ hex
  obtain ⟨b,hb⟩ := Code.evaln_complete.mp (Part.eq_some_iff.mp ho)
  exact ⟨_,b,ho,hb,accurate G s he ((read_input G s e k).mp hk)⟩

end Brackets
