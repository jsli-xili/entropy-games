import EntropyGames.Blind.Feed

/-! The last two rounds are shared across all accepting leaves.
    The only additional edge contributes one quarter of a continuation. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {Q : Type} [DecidableEq Q] {d k : ℕ} (D : Plant Q d) (m : Mode)

def price (g : Q → ℚ) (b : Bool) : Leaf Q → ℚ
  | none => if b then gain m * g D.start + surplus m else g D.start
  | some none => 1
  | some (some q) => g q

def Boundary (f : Node Q d → ℚ) (g : Q → ℚ) :=
  (∀ b, f (dead b) = 1) ∧ ∀ q r, f (rootNode D q r) = g q

theorem dead_step {f : Node Q d → ℚ} (hd : ∀ b, f (dead b) = 1) (a b : Bool) :
    step (wiring D m) a f (dead b) = 1 := by
  unfold dead at *
  simp [step,wiring,wiringPair,shared,dead,hd]
 

theorem carry_step {f : Node Q d → ℚ} {g : Q → ℚ} (h : Boundary D f g)
    (a : Bool) (q : Q) (b : Bool) : step (wiring D m) a f (carry q b) = g q := by
  simp [step,wiring,carry,wiringPair,shared,h.2]
 

theorem special_step {f : Node Q d → ℚ} {g : Q → ℚ} (h : Boundary D f g)
    (u : Bool) :
    step (wiring D m) u f shared = (g D.start + g D.start +
      (if u then f (third D m) else 0)) / 2 := by
  simp [step,wiring,shared,wiringPair,h.2]

theorem last_two {f : Node Q d → ℚ} {g : Q → ℚ} (h : Boundary D f g)
    (a b : Bool) (T : Tree Q 0) (r : Fin 3) :
    feed (wiring D m) [a,b] f (stage (Nat.zero_le d) T r) =
      price D m g b (T emptyBits emptyBits) := by
  change step (wiring D m) a (step (wiring D m) b f) (stage _ T r) = _
  rw [step]
  have hn : stage (Nat.zero_le d) T r ≠ (wiring D m).z := by simp [wiring,stage,shared]
  have hpair : (wiring D m).pair (stage (Nat.zero_le d) T r) a =
      leafPair D (T emptyBits emptyBits) := rfl
  simp only [hn,false_and,↓reduceIte,add_zero,hpair]
  cases he : T emptyBits emptyBits with
  | none =>
    simp only [leafPair,carry_step D m h,special_step D m h,price]
    cases m <;> cases b <;> simp [third,h.1,h.2,gain,surplus] <;> ring
  | some val =>
    cases val <;> simp [leafPair,dead_step D m h.1,carry_step D m h,price]

def bitsBlock (u : Bits d) (a b : Bool) := List.ofFn u ++ [a,b]

theorem feed_block {f : Node Q d → ℚ} {g : Q → ℚ} (h : Boundary D f g)
    (u : Bits d) (a b : Bool) (i : Q) (r : Fin 3) :
    feed (wiring D m) (bitsBlock u a b) f (rootNode D i r) =
      average (fun v => price D m g b (D.tree i u v)) := by
  rw [bitsBlock,feed_append]
  exact tree_feed D m _ _ (last_two D m h a b) _ _ _ _

theorem partial_play (h : k ≤ d) (T : Tree Q k) (r : Fin 3)
    (u : List Bool) (hu : u.length < k+2) :
    play (wiring D m) u (stage h T r) = 1 := by
  induction k generalizing r u with
  | zero =>
    cases u with
    | nil => rfl
    | cons a u =>
      have he : u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hu;omega)
      subst u
      rw [play,step]
      have hn : stage h T r ≠ (wiring D m).z := by simp [wiring,stage,shared]
      norm_num [play,hn]
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons a u =>
      have hl : u.length < k+2 := by simp only [List.length_cons] at hu;omega
      rw [play,stage_step,ih _ _ _ u hl,ih _ _ _ u hl]
      norm_num

end EntropyGames.Blind
