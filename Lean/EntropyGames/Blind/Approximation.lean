import EntropyGames.Blind.Certificates

/-! Exhaustive search for a strict rational bracket, with kernel-checked termination. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] [Fintype A] [Nonempty A]
variable (G : Arena Q A)

abbrev Bracket (Q A : Type) := ℚ × ℚ × LowCert Q A × HighCert Q

def valid (i : Q) (ε : ℚ) (e : Bracket Q A) : Prop :=
  0 < e.1 ∧ 0 < e.2.1 ∧ e.2.1 - e.1 < ε ∧
    lowOK G i e.1 e.2.2.1 ∧ highOK G i e.2.1 e.2.2.2

instance (i : Q) (ε : ℚ) (e : Bracket Q A) : Decidable (valid G i ε e) := by
  unfold valid; infer_instance

theorem bracket_exists (i : Q) (ε : ℚ) (hε : 0 < ε) : ∃ e, valid G i ε e := by
  have he : (0:ℝ) < ε := by exact_mod_cast hε
  have hr := rate_pos G i
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (show max 0 (rate G i - ε/2) < rate G i
    from max_lt hr (by linarith))
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show rate G i < rate G i + ε/2 by linarith)
  have h₁ : 0 < p := by exact_mod_cast (max_lt_iff.mp hp).1
  have h₂ : 0 < q := by exact_mod_cast (hr.trans hq)
  have h₃ : q - p < ε := by
    exact_mod_cast (show (q:ℝ)-p < ε by linarith [(max_lt_iff.mp hp).2])
  obtain ⟨u,hu⟩ := (low_exact G i p h₁).mpr hp'
  obtain ⟨v,hv⟩ := (high_exact G i q h₂).mpr hq
  exact ⟨(p,q,u,v),h₁,h₂,h₃,hu,hv⟩

variable [Encodable Q] [Encodable A]

def candidate (i : Q) (n : ℕ) : Bracket Q A :=
  (Encodable.decode (α := Bracket Q A) n).getD (0,0,(i,[],[]),([],0))

theorem search_terminates (i : Q) (ε : ℚ) (hε : 0 < ε) :
    ∃ n, valid G i ε (candidate (A := A) i n) := by
  obtain ⟨e,he⟩ := bracket_exists G i ε hε
  exact ⟨Encodable.encode e,by simpa [candidate,Encodable.encodek] using he⟩

def search (i : Q) (ε : ℚ) (hε : 0 < ε) : Bracket Q A :=
  candidate i (Nat.find (search_terminates G i ε hε))

def approximate (i : Q) (ε : ℚ) (hε : 0 < ε) : ℚ × ℚ :=
  let e := search G i ε hε
  (e.1,e.2.1)

theorem approximate_spec (i : Q) (ε : ℚ) (hε : 0 < ε) :
    let p := approximate G i ε hε
    0 < p.1 ∧ (p.1:ℝ) < rate G i ∧ rate G i < (p.2:ℝ) ∧ p.2-p.1 < ε := by
  let e := search G i ε hε
  have h : valid G i ε e := Nat.find_spec (search_terminates G i ε hε)
  exact ⟨h.1,(low_exact G i e.1 h.1).mp ⟨_,h.2.2.2.1⟩,
    (high_exact G i e.2.1 h.2.1).mp ⟨_,h.2.2.2.2⟩,h.2.2.1⟩

end EntropyGames.Blind
