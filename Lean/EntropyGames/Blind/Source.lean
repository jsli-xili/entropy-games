import EntropyGames.Blind.Price
import EntropyGames.Blind.Blocks

/-! A finite table of d fair bits per transition, with a surjective code.
    A whole encoded block agrees with one normalized matrix step. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)


structure Source (d : ℕ) where
  read : Bits d → Option A
  onto : Function.Surjective read
  draw : A → Q → Bits d → Q
  law : ∀ a i (g : Q → ℚ),
    average (fun b => g (draw a i b)) = ∑ j, P.mat a i j * g j

variable {d : ℕ} (X : Source P d) (m : Mode)

def compiler : Plant Q d where
  start := P.start
  tree i u b :=
    match X.read u with
    | none => if P.final i then none else some none
    | some a => some (some (X.draw a i b))

def machine := wiring (compiler P X) m

def gate (i : Q) (r : Fin 3) := rootNode (compiler P X) i r

def transfer (a : Option A) (g : Q → ℚ) (i : Q) : ℚ :=
  match a with
  | none => if P.final i then gain m * g P.start + surplus m else 1
  | some t => ∑ j, P.mat t i j * g j

theorem transfer_block {f : Node Q d → ℚ} {g : Q → ℚ}
    (h : Boundary (compiler P X) f g) (u : Bits d) (a : Bool) (i : Q) (r : Fin 3) :
    feed (machine P X m) (bitsBlock u a true) f (gate P X i r) =
      transfer P m (X.read u) g i := by
  rw [machine,gate,feed_block _ _ h]
  cases he : X.read u with
  | none =>
    cases hf : P.final i <;> simp [compiler,transfer,he,hf,price,average_const]
  | some t =>
    simpa only [compiler,transfer,he,price] using X.law t i g

theorem transfer_value (a : Option A) (t : List (Option A)) (i : Q) :
    transfer P m a (fun j => V P m (fun _ => 1) (some j) t) i =
    V P m (fun _ => 1) (some i) (a::t) := by
  cases a with
  | none => rw [after_reset];simp [transfer]
  | some a => rw [ordinary];rfl

def sim (w : List Bool) (i : Q) := play (machine P X m) w (gate P X i 0)

theorem play_boundary (w : List Bool) :
    Boundary (compiler P X) (play (machine P X m) w) (sim P X m w) :=
  ⟨dead_play _ _ _, fun i r => root_tag _ _ i r w⟩

theorem sim_block (u : Bits d) (a : Bool) (w : List Bool) (i : Q) :
    sim P X m (bitsBlock u a true ++ w) i =
      transfer P m (X.read u) (sim P X m w) i := by
  unfold sim
  rw [feed_play]
  exact transfer_block P X m (play_boundary P X m w) u a i 0

theorem sim_upper (u : Bits d) (a b : Bool) (w : List Bool) (i : Q) :
    sim P X m (bitsBlock u a b ++ w) i ≤
      transfer P m (X.read u) (sim P X m w) i := by
  rw [← sim_block P X m u a w i]
  unfold sim
  rw [feed_play,feed_play]
  change feed (wiring (compiler P X) m) _ _ (rootNode (compiler P X) _ _) ≤
    feed (wiring (compiler P X) m) _ _ (rootNode (compiler P X) _ _)
  rw [feed_block _ _ (play_boundary P X m w),feed_block _ _ (play_boundary P X m w)]
  apply average_le
  intro v
  cases he : (compiler P X).tree i u v with
  | some l => cases l <;> simp [price]
  | none =>
    have hp : 1 ≤ sim P X m w (compiler P X).start := play_ge _ _ _
    cases b <;> cases m <;> simp [price,gain,surplus]
    linarith

omit [DecidableEq Q] in
theorem transfer_mono (a : Option A) {g h : Q → ℚ} (hle : ∀ i, g i ≤ h i) (i : Q) :
    transfer P m a g i ≤ transfer P m a h i := by
  cases a with
  | none =>
    simp only [transfer]
    split
    · exact add_le_add (mul_le_mul_of_nonneg_left (hle _) (by cases m <;> norm_num [gain])) le_rfl
    exact le_rfl
  | some t =>
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle j) (P.nonneg t i j)

end EntropyGames.Blind
