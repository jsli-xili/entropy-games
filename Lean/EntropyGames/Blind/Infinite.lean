import EntropyGames.Blind.BinaryDeposit

/-! A single infinite bit stream realizes every complete prefix of a
    command stream. There is no change of stream with the horizon. -/
namespace EntropyGames.Blind
set_option autoImplicit false
open Filter
open scoped Topology
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)

variable {d : ℕ} (X : Source P d) (m : Mode)

def encodeStream (u : Option A → Bits d) (f : ℕ → Option A) (n : ℕ) : Bool :=
  cycle (bitsBlock (u (f (n/(d+2)))) false true) (by simp [bitsBlock]) n

theorem first_bits (u : Option A → Bits d) (f : ℕ → Option A) :
    prefixWord (encodeStream u f) (d+2) = bitsBlock (u (f 0)) false true := by
  apply List.ext_getElem
  · simp [bitsBlock]
  intro j hj hj'
  rw [prefix_length] at hj
  simp only [prefixWord,List.getElem_ofFn]
  simp [encodeStream,cycle,Nat.div_eq_of_lt hj,bitsBlock,Nat.mod_eq_of_lt hj]

theorem shift_bits (u : Option A → Bits d) (f : ℕ → Option A) (n : ℕ) :
    encodeStream u f (d+2+n) = encodeStream u (fun i => f (i+1)) n := by
  unfold encodeStream
  simp only [Nat.add_div_left _ (by omega : 0 < d+2)]
  have e (v : Bits d) : (bitsBlock v false true).length = d+2 := by simp [bitsBlock]
  simp only [cycle,List.get_eq_getElem,e,Nat.add_mod_left]

theorem sim_stream (u : Option A → Bits d) (hu : ∀ a, X.read (u a) = a)
    (f : ℕ → Option A) (k : ℕ) (i : Q) :
    sim P X m (prefixWord (encodeStream u f) ((d+2)*k)) i =
      V P m (fun _ => 1) (some i) (prefixWord f k) := by
  induction k generalizing f i with
  | zero => simp [prefixWord,sim,play]
  | succ k ih =>
    rw [show (d+2)*(k+1) = d+2+(d+2)*k by ring,prefix_add,first_bits,
      show (fun n => encodeStream u f (d+2+n)) = encodeStream u (fun i => f (i+1)) from
        funext (shift_bits u f),sim_block,hu,funext (ih _),transfer_value]
    congr 1
    unfold prefixWord
    rw [List.ofFn_succ]
    rfl

theorem unbounded_stream (h : ValueOne P) :
    ∃ f : ℕ → Bool, ∀ c : ℕ, ∃ k : ℕ, (c:ℚ)*2^k <
      total (binary (compiler P X) .deposit) (gate P X P.start 0) (prefixWord f k) := by
  obtain ⟨f,hf⟩ := one_stream P h
  choose u hu using X.onto
  refine ⟨encodeStream u f,fun c => ?_⟩
  obtain ⟨k,hk⟩ := hf c
  refine ⟨(d+2)*k,?_⟩
  unfold normCount at hk
  rw [← sim_stream P X .deposit u hu,sim_norm,prefix_length] at hk
  exact (lt_div_iff₀ (by positivity)).mp hk

end EntropyGames.Blind
