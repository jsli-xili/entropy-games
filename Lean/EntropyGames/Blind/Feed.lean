import EntropyGames.Blind.Plant

/-! Normalized evaluation down a complete tree reads one global bit and
    one independent branch bit per level. -/
namespace EntropyGames.Blind
set_option autoImplicit false
variable {S Q : Type} [DecidableEq S] [DecidableEq Q] {d k : ℕ}

def feed (W : Wiring S) (u : List Bool) (f : S → ℚ) : S → ℚ := u.foldr (step W) f

theorem feed_append (W : Wiring S) (u v : List Bool) (f : S → ℚ) :
    feed W (u++v) f = feed W u (feed W v f) := List.foldr_append

theorem feed_play (W : Wiring S) (u v : List Bool) :
    play W (u++v) = feed W u (play W v) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,play,ih];rfl

theorem feed_observed (W : Wiring S) (u : List Bool) (k : ℕ) (i : S) :
    feed W u (observed W k) i ≤ observed W (k+u.length) i := by
  induction u generalizing i with
  | nil => exact le_rfl
  | cons a u ih =>
    change step W a (feed W u (observed W k)) i ≤ _
    rw [List.length_cons,← Nat.add_assoc,observed]
    exact (step_mono W a ih i).trans (by cases a <;> simp)

def average : {k : ℕ} → (Bits k → ℚ) → ℚ
  | 0, f => f emptyBits
  | k+1, f => (average (fun b : Bits k => f (headBit false b)) +
      average (fun b : Bits k => f (headBit true b))) / 2

theorem average_const (c : ℚ) : average (fun _ : Bits k => c) = c := by
  induction k with
  | zero => rfl
  | succ k h => rw [average,h];ring

theorem average_le {f g : Bits k → ℚ} (h : ∀ i, f i ≤ g i) : average f ≤ average g := by
  induction k with
  | zero => exact h _
  | succ k ih =>
    rw [average,average]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact add_le_add (ih (fun _ => h _)) (ih (fun _ => h _))

variable (D : Plant Q d) (m : Mode)

theorem stage_step (f : Node Q d → ℚ) (h : k+1 ≤ d) (T : Tree Q (k+1)) (r : Fin 3) (a : Bool) :
    step (wiring D m) a f (stage h T r) =
      (f (stage (by omega : k ≤ d) (child T a false) 0) +
       f (stage (by omega : k ≤ d) (child T a true) 1))/2 := by
  simp [step,wiring,stage,wiringPair,stagePair,shared]

theorem tree_feed (f : Node Q d → ℚ) (g : Leaf Q → ℚ)
    (hf : ∀ T : Tree Q 0, ∀ r : Fin 3, f (stage (Nat.zero_le d) T r) = g (T emptyBits emptyBits))
    (h : k ≤ d) (T : Tree Q k) (r : Fin 3) (u : Bits k) :
    feed (wiring D m) (List.ofFn u) f (stage h T r) =
      average (fun b => g (T u b)) := by
  induction k generalizing r with
  | zero =>
    have he : u = emptyBits := Subsingleton.elim _ _
    rw [he]
    exact hf T r
  | succ k ih =>
    rw [List.ofFn_succ]
    let v := fun i : Fin k => u i.succ
    have he : headBit (u 0) v = u := by
      funext j
      cases j using Fin.cases <;> simp [headBit,v]
    change step _ (u 0) (feed _ (List.ofFn v) f) _ = _
    rw [stage_step,ih,ih]
    conv_rhs => rw [average]
    simp only [child,he]

theorem dead_play (u : List Bool) (b : Bool) :
    play (wiring D m) u (dead b) = 1 := by
  induction u generalizing b with
  | nil => rfl
  | cons a w ih =>
    rw [play]
    unfold step
    have h : dead (Q:=Q) (d:=d) b ≠ (wiring D m).z := by simp [dead,wiring,shared]
    simp only [h,false_and,↓reduceIte,add_zero]
    change (play (wiring D m) w (dead false) + play (wiring D m) w (dead true))/2 = _
    rw [ih,ih];norm_num

theorem root_tag (q : Q) (r : Fin 3) (u : List Bool) :
    play (wiring D m) u (rootNode D q r) = play (wiring D m) u (rootNode D q 0) := by
  cases u with
  | nil => rfl
  | cons a w =>
    rw [play]
    simp [step,wiring,rootNode,stage,wiringPair,shared]

end EntropyGames.Blind
