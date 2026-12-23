import Universal.Factor

/-! A fixed counter bank and a fixed two-action body for each
    predicate. The input parameter determines the extra rows. -/
namespace CounterCompiler
set_option autoImplicit false
open TrialMachine

def leftFamily (r : ℕ) (L : Rows) (x : ℕ) : Graph :=
  rateGraph (program (listing r L x)) 0

def rightFamily (r : ℕ) (L : Rows) (x : ℕ) : Graph :=
  boundGraph (program (listing r L x)) 0

theorem listed (r : ℕ) (L : Rows) (x : ℕ) :
    inputProgram (code r L x) = listing r L x := by
  rw [inputProgram,code,Encodable.encodek];rfl

theorem left_eq (r : ℕ) (L : Rows) (x : ℕ) :
    finish (leftFamily r L x) = strictMap (code r L x) := by
  rw [strict_factor,Function.comp_apply]
  exact congrArg (fun p : Program => finish (rateGraph (program p) 0)) (listed r L x).symm

theorem right_eq (r : ℕ) (L : Rows) (x : ℕ) :
    finish (rightFamily r L x) = boundMap (code r L x) := by
  rw [bound_factor,Function.comp_apply]
  exact congrArg (fun p : Program => finish (boundGraph (program p) 0)) (listed r L x).symm

theorem fixed_rate {P : ℕ → Prop} (hp : REPred P) :
    ∃ r L, Primrec (code r L) ∧ ∀ x,
      (P x ↔ RateYes (finish (leftFamily r L x))) ∧
      RateCertificate (expand (leftFamily r L x)) (P x) := by
  obtain ⟨B,hB,hb⟩ := re_normal hp
  let T : Test := fun v => B (v.1,v.2.2)
  have ht : PrimrecPred T := hB.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  obtain ⟨p,he⟩ := evaluator ht
  refine ⟨capacity p,base p,specialize_pr p,fun x => ?_⟩
  have hs (n : ℕ) : indexed (specialize p x) n ↔ 0 < n ∧ P x := by
    rw [specialize_spec he,hb]
  have hv : P x ↔ ∃ n, indexed (specialize p x) n := by
    constructor
    · exact fun hx => ⟨1,(hs 1).mpr ⟨by decide,hx⟩⟩
    · rintro ⟨n,hn⟩;exact ((hs n).mp hn).2
  have hu (g : Graph) : expand g = readTable (finish g) := by
    rw [readTable,finish,Encodable.encodek];rfl
  rw [hu,left_eq]
  exact ⟨hv.trans (natural_spec _).1.symm,by rw [hv];exact (natural_certificates _).1⟩

theorem fixed_bound {R : ℕ × ℕ × ℕ → Prop} (hr : ComputablePred R) :
    ∃ r L, Primrec (code r L) ∧ ∀ x,
      ((∃ j, ∀ t, R (x,j,t)) ↔ BoundYes (finish (rightFamily r L x))) ∧
      BoundCertificate (expand (rightFamily r L x)) (∃ j, ∀ t, R (x,j,t)) := by
  obtain ⟨B,hB,hb⟩ := bad_witness hr
  obtain ⟨p,he⟩ := evaluator (window_pr hB)
  refine ⟨capacity p,base p,specialize_pr p,fun x => ?_⟩
  have hs (n : ℕ) : indexed (specialize p x) n ↔ 0 < n ∧ ∀ j < n, ∃ t, ¬R (x,j,t) := by
    rw [specialize_spec he,window_spec]
    exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => hb x j
  have hv : (∃ j, ∀ t, R (x,j,t)) ↔ boundedInputs (specialize p x) := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,fun n hn => ?_⟩
      by_contra! h
      obtain ⟨t,ht⟩ := ((hs n).mp hn).2 j h
      exact ht (hj t)
    · rintro ⟨N,hN⟩
      by_contra! h
      exact (Nat.lt_succ_self N).not_ge (hN (N+1) ((hs _).mpr ⟨by omega,fun j _ => h j⟩))
  have hu (g : Graph) : expand g = readTable (finish g) := by
    rw [readTable,finish,Encodable.encodek];rfl
  rw [hu,right_eq]
  exact ⟨hv.trans (natural_spec _).2.symm,by rw [hv];exact (natural_certificates _).2⟩

end CounterCompiler
