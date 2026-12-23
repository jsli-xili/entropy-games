import EntropyGames.Blind.Source

/-! Upper estimates hold on every bit prefix. Every command word admits a
    realizing bit word, and periodic input stays periodic when sampled by blocks. -/
namespace EntropyGames.Blind
open Filter
open scoped Topology
set_option autoImplicit false
variable {Q A : Type} [Fintype Q] [DecidableEq Q] (P : PFA Q A)
variable {d : ℕ} (X : Source P d) (m : Mode)


def chunks (f : ℕ → Bool) (k : ℕ) : Option A :=
  X.read (fun j => f ((d+2)*k + j.val))

omit [DecidableEq Q] in
theorem chunks_periodic (f : ℕ → Bool) (h : EventuallyPeriodic f) :
    EventuallyPeriodic (chunks P X f) := by
  obtain ⟨N,p,hp,hs⟩ := h
  have shift (i : ℕ) (hi : N ≤ i) (m : ℕ) : f (m*p+i) = f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,show m*p+p+i = m*p+i+p by omega,hs _ (by omega),ih]
  refine ⟨N,p,hp,?_⟩
  intro k hk
  unfold chunks
  apply congrArg X.read
  funext j
  rw [show (d+2)*(k+p)+j.val = (d+2)*p+((d+2)*k+j.val) by ring]
  exact shift _ (by nlinarith) _

theorem read_bound (f : ℕ → Bool) (n r : ℕ) (hr : r < d+2) (i : Q) :
    sim P X m (prefixWord f ((d+2)*n+r)) i ≤
      V P m (fun _ => 1) (some i) (prefixWord (chunks P X f) n) := by
  induction n generalizing f i with
  | zero =>
    rw [Nat.mul_zero,Nat.zero_add]
    have hh := partial_play (compiler P X) m le_rfl ((compiler P X).tree i) 0
      (prefixWord f r) (by simpa using hr)
    exact hh.le.trans (by simp [prefixWord])
  | succ n ih =>
    let u : Bits d := fun i => f i.val
    let g := fun i => f (d+2+i)
    have hbits : prefixWord f (d+2) = bitsBlock u (f d) (f (d+1)) := by
      rw [prefix_add]
      unfold bitsBlock
      congr 1
    have hc : prefixWord (chunks P X f) (n+1) =
        X.read u :: prefixWord (chunks P X g) n := by
      unfold prefixWord
      rw [List.ofFn_succ]
      congr 1
      · simp [chunks,u]
      apply congrArg List.ofFn
      funext j
      apply congrArg X.read
      funext t
      simp only [g,Fin.val_succ]
      congr 1
      ring
    rw [hc,show (d+2)*(n+1)+r=d+2+((d+2)*n+r) by ring,prefix_add,hbits]
    exact (sim_upper P X m u _ _ _ _).trans
      ((transfer_mono P m (X.read u) (ih g) i).trans_eq (transfer_value P m _ _ _))

theorem all_prefixes (f : ℕ → Bool) (k : ℕ) :
    sim P X m (prefixWord f k) P.start ≤
      normCount P m (prefixWord (chunks P X f) (k/(d+2))) := by
  have hh := read_bound P X m f (k/(d+2)) (k%(d+2)) (Nat.mod_lt _ (by omega)) P.start
  rwa [Nat.div_add_mod] at hh

theorem all_bits (w : List Bool) : ∃ v : List (Option A), v.length ≤ w.length ∧
    sim P X m w P.start ≤ normCount P m v := by
  let f := fun n => w.getD n false
  have hf : prefixWord f w.length = w := by
    have he : (fun i : Fin w.length => f i.val) = w.get := by
      funext i
      simp [f,List.getD_eq_getElem?_getD,i.isLt]
    unfold prefixWord
    rw [he,List.ofFn_get]
  have hh := all_prefixes P X m f w.length
  rw [hf] at hh
  exact ⟨_,by rw [prefix_length];exact Nat.div_le_self _ _,hh⟩

theorem write_word (v : List (Option A)) :
    ∃ w : List Bool, w.length = (d+2)*v.length ∧
      ∀ i, sim P X m w i = V P m (fun _ => 1) (some i) v := by
  induction v with
  | nil => exact ⟨[],by simp,fun i => by simp [sim,play]⟩
  | cons a v ih =>
    obtain ⟨u,hu⟩ := X.onto a
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨bitsBlock u false true ++ w,?_,?_⟩
    · simp [bitsBlock,hw,Nat.mul_succ];ring
    intro i
    rw [sim_block,hu,funext he,transfer_value]

theorem sim_norm (w : List Bool) (i : Q) :
    sim P X m w i =
      total (binary (compiler P X) m) (gate P X i 0) w / 2^w.length := by
  unfold binary
  rw [play_total,mul_div_cancel_left₀ _ (by positivity)]
  rfl

end EntropyGames.Blind
