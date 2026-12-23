import EntropyGames.Blind.FullBlock
import EntropyGames.Blind.Source

/-! The full observer restarts after a failed fair choice and resets
    accepting branches. Every two blocks add at least 1/8. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)
variable {d : ℕ} (X : Source P d) (m : Mode)


def Commands : Prop :=
  (∃ a : A, ∀ (i : Q) (g : Q → ℚ), (∑ j, P.mat a i j * g j) = g P.start) ∧
  ∃ a : A, (1:ℚ)/2 ≤ accept P [a]

theorem observed_command (n : ℕ) (a : Option A) (i : Q) :
    transfer P .deposit a (boundaryValue (compiler P X) n) i ≤
      boundaryValue (compiler P X) (n+(d+2)) i := by
  obtain ⟨u,rfl⟩ := X.onto a
  rw [← transfer_block P X .deposit (boundary_observed _ n) u false i 0]
  have h := feed_observed (machine P X .deposit) (bitsBlock u false true) n (gate P X i 0)
  rw [show (bitsBlock u false true).length = d+2 by simp [bitsBlock]] at h
  exact h

theorem return_all (hc : Commands P) (n : ℕ) (i : Q) :
    boundaryValue (compiler P X) n P.start + (if P.final i then 1/4 else 0) ≤
      boundaryValue (compiler P X) (n+(d+2)) i := by
  cases h : P.final i with
  | false =>
    obtain ⟨a,ha⟩ := hc.1
    have hh := observed_command P X n (some a) i
    simpa [transfer,ha] using hh
  | true =>
    have hh := observed_command P X n none i
    simpa [transfer,h,gain,surplus] using hh

theorem two_blocks (hc : Commands P) (n : ℕ) :
    boundaryValue (compiler P X) n P.start + 1/8 ≤
      boundaryValue (compiler P X) (n+(d+2)+(d+2)) P.start := by
  obtain ⟨a,ha⟩ := hc.2
  refine le_trans ?_ (observed_command P X (n+(d+2)) (some a) P.start)
  simp only [transfer]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (return_all P X hc n i) (P.nonneg a P.start i))
  let x := boundaryValue (compiler P X) n P.start
  have he : (∑ i, P.mat a P.start i * (x + (if P.final i then 1/4 else 0))) =
      x + accept P [a] * (1/4) := by
    simp only [accept,prob,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
    rw [P.stochastic,one_mul]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    cases P.final i <;> simp
  rw [he]
  change x+1/8 ≤ _
  linarith

theorem repeated_lower (hc : Commands P) (k : ℕ) :
    1+(k:ℚ)/8 ≤ boundaryValue (compiler P X) (k*(2*(d+2))) P.start := by
  induction k with
  | zero => simp [boundaryValue,observed]
  | succ k ih =>
    rw [Nat.succ_mul,show 2*(d+2) = d+2+(d+2) by omega,← Nat.add_assoc]
    push_cast
    rw [show 2*(d+2) = d+2+(d+2) by omega] at ih
    exact le_trans (by linarith) (two_blocks P X hc (k*(d+2+(d+2))))

theorem observed_lower (hc : Commands P) (n : ℕ) :
    (n:ℚ)/(16*(d+2:ℚ)) ≤ boundaryValue (compiler P X) n P.start := by
  let k := n/(2*(d+2))
  have h₁ : k*(2*(d+2)) ≤ n := Nat.div_mul_le_self _ _
  have h₂ : n < (k+1)*(2*(d+2)) := by
    have hp : 0 < 2*(d+2) := by omega
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h₃ : (n:ℚ) < ((k:ℚ)+1)*(2*(d+2:ℚ)) := by exact_mod_cast h₂
  refine le_trans ?_ ((repeated_lower P X hc k).trans
    (observed_le (wiring (compiler P X) .deposit) h₁ (rootNode (compiler P X) P.start 0)))
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℚ) d]

theorem full_order (hc : Commands P) (n : ℕ) (hn : 1 ≤ n) :
    let W := machine P X .deposit
    let i := gate P X P.start 0
    (∀ σ : Policy (Node Q d), adaptive W σ n [] i ≤ 2 * ((n:ℚ)*2^n)) ∧
    ∃ σ : Policy (Node Q d), (1/(16*(d+2:ℚ))) * ((n:ℚ)*2^n) ≤ adaptive W σ n [] i := by
  intro W i
  constructor
  · intro σ
    refine (adaptive_upper W σ n [] i).trans ?_
    have hh : observed W n i ≤ 1+(n:ℚ)/4 := observed_upper _ _ _
    have he : (1:ℚ) ≤ n := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left (show observed W n i ≤ 2*n by linarith)
      (show (0:ℚ) ≤ 2^n by positivity)]
  refine ⟨horizonPolicy W n,?_⟩
  rw [adaptive_optimal W n n [] i (by simp)]
  have hh : (n:ℚ)/(16*(d+2:ℚ)) ≤ observed W n i := observed_lower P X hc n
  convert mul_le_mul_of_nonneg_left hh (show (0:ℚ) ≤ 2^n by positivity) using 1
  ring

end EntropyGames.Blind
