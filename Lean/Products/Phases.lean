import Products.All

/-! For a fixed period, only finitely many phases occur after a move.
    Their bounds give a single constant for all powers and all rows. -/
namespace Products
open EntropyGames.Blind TrialMachine
set_option autoImplicit false

variable {S : Type} [Fintype S] [DecidableEq S] (W : Wiring S) (i : S)
variable (u : List Bool) (hu : 0 < u.length)

def shift (r : ℕ) (k : ℕ) := cycle u hu (r+k)

theorem phase (r : ℕ) : shift u hu (r % u.length) = shift u hu r := by
  funext k
  unfold shift cycle
  simp [Nat.mod_add_mod]

theorem shifted_periodic (v : List Bool) (r : ℕ) :
    EventuallyPeriodic (prepend v (shift u hu r)) := by
  refine ⟨v.length,u.length,hu,?_⟩
  intro n hn
  have h : ¬ n+u.length < v.length := by omega
  simp only [prepend,h,not_lt.mpr hn,↓reduceDIte,shift]
  rw [show r + (n+u.length-v.length) = u.length + (r + (n-v.length)) by omega,cycle_shift]

theorem shift_cons (r n : ℕ) :
    prefixWord (shift u hu r) (n+1) =
      cycle u hu r :: prefixWord (shift u hu (r+1)) n := by
  simp [prefixWord,List.ofFn_succ,shift,add_assoc,add_comm 1]

theorem cycle_bound (hs : Sparse W i) (hp : PeriodicBound (wireGame W) i) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n j, (play W (prefixWord (cycle u hu) n) j : ℝ) ≤ D := by
  obtain ⟨v,hv⟩ := hs.1
  have hz (r : Fin u.length) : ∃ C : ℝ, ∀ n,
      (play W (prefixWord (shift u hu r.val) n) W.z : ℝ) ≤ C := by
    obtain ⟨c,hc⟩ := hp _ (shifted_periodic u hu v r.val)
    refine ⟨(c:ℝ) * 2^v.length / entry (wireGame W) v i W.z,fun n => ?_⟩
    apply transfer_z W i v hv
    have ht := hc (v.length+n)
    rw [prepend_prefix] at ht
    rw [prefix_length]
    unfold mass
    exact_mod_cast ht
  obtain ⟨D,hD,hz'⟩ := uniform_constant
    (p:=fun r : Fin u.length => fun D => ∀ n,
      (play W (prefixWord (shift u hu r.val) n) W.z : ℝ) ≤ D)
    hz (fun _ _ _ h h' n => (h' n).trans h)
  have he (r n : ℕ) : (play W (prefixWord (shift u hu r) n) W.z : ℝ) ≤ D := by
    rw [← phase u hu r]
    exact hz' ⟨_,Nat.mod_lt r hu⟩ n
  have hl (n r : ℕ) (j : S) : (play W (prefixWord (shift u hu r) n) j : ℝ) ≤ D := by
    induction n generalizing r j with
    | zero => simpa [prefixWord,play] using hD
    | succ n ih =>
      have hz0 := he r (n+1)
      rw [shift_cons] at hz0 ⊢
      exact propagate W _ _ hz0 (ih (r+1)) j
  refine ⟨D,hD,fun n j => ?_⟩
  have he0 : shift u hu 0 = cycle u hu := by funext k; simp [shift]
  simpa only [he0] using hl n 0 j

end Products
