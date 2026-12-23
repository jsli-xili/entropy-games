import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

namespace EntropyGames
set_option autoImplicit false

theorem shortestPathNodup {I : Type*} [Quiver I] {a b : I}
    (p : Quiver.Path a b) (h : ∀ q : Quiver.Path a b, p.length ≤ q.length) :
    p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    rw [Quiver.Path.vertices_cons, List.nodup_concat]
    constructor
    · intro hm
      obtain ⟨p₁, p₂, heq⟩ := p.exists_eq_comp_of_mem_vertices hm
      have hlen : p.length = p₁.length + p₂.length := by
        rw [heq, Quiver.Path.length_comp]
      have hmin := h p₁
      rw [Quiver.Path.length_cons] at hmin
      omega
    · apply ih
      intro q
      have hh := h (q.cons e)
      simp only [Quiver.Path.length_cons] at hh
      omega

/-- A reachable vertex in a finite directed graph has a simple path
with at most the number of vertices minus one edges. -/
theorem shortPath {I : Type*} [Fintype I] [Quiver I] {a b : I}
    (h : Nonempty (Quiver.Path a b)) :
    ∃ p : Quiver.Path a b, p.length + 1 ≤ Fintype.card I := by
  classical
  obtain ⟨p₀⟩ := h
  have hex : ∃ n : ℕ, ∃ p : Quiver.Path a b, p.length = n :=
    ⟨p₀.length, p₀, rfl⟩
  obtain ⟨p, hp⟩ := Nat.find_spec hex
  have hmin : ∀ q : Quiver.Path a b, p.length ≤ q.length := by
    intro q
    rw [hp]
    exact Nat.find_min' hex ⟨q, rfl⟩
  have hn := shortestPathNodup p hmin
  have hc : p.vertices.toFinset.card ≤ Fintype.card I :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hn, Quiver.Path.vertices_length] at hc
  exact ⟨p, hc⟩

theorem quiverPathPotential {I : Type*} [Quiver I]
    (x : I → ℝ) (c : ℝ) (h : ∀ a b : I, (a ⟶ b) → x b - x a ≤ c)
    {a b : I} (p : Quiver.Path a b) :
    x b ≤ x a + (p.length : ℝ) * c := by
  induction p with
  | nil => simp
  | @cons b d p e ih =>
    have he := h b d e
    rw [Quiver.Path.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem quiverReachablePotential {I : Type*} [Fintype I] [Quiver I]
    (x : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a b : I, (a ⟶ b) → x b - x a ≤ c)
    {a b : I} (hp : Nonempty (Quiver.Path a b)) :
    x b ≤ x a + ((Fintype.card I - 1 : ℕ) : ℝ) * c := by
  obtain ⟨p, hlen⟩ := shortPath hp
  have hlen' : p.length ≤ Fintype.card I - 1 := by omega
  have hlenR : (p.length : ℝ) ≤ ((Fintype.card I - 1 : ℕ) : ℝ) := by
    exact_mod_cast hlen'
  have hmul := mul_le_mul_of_nonneg_right hlenR hc
  have hpath := quiverPathPotential x c h p
  linarith

@[instance_reducible] def relationQuiver {I : Type*} (r : I → I → Prop) : Quiver I where
  Hom a b := PLift (r a b)

def Reachable {I : Type*} (r : I → I → Prop) (a b : I) : Prop :=
  letI : Quiver I := relationQuiver r
  Nonempty (Quiver.Path a b)

theorem reachable_refl {I : Type*} (r : I → I → Prop) (i : I) :
    Reachable r i i := by
  let _ : Quiver I := relationQuiver r
  exact ⟨Quiver.Path.nil⟩

theorem reachable_step {I : Type*} {r : I → I → Prop} {a b c : I}
    (hp : Reachable r a b) (he : r b c) : Reachable r a c := by
  let _ : Quiver I := relationQuiver r
  change Nonempty (Quiver.Path a b) at hp
  change Nonempty (Quiver.Path a c)
  obtain ⟨p⟩ := hp
  exact ⟨p.cons ⟨he⟩⟩

theorem reachable_mono {I : Type*} {r s : I → I → Prop}
    (h : ∀ a b, r a b → s a b) {a b : I}
    (hp : Reachable r a b) : Reachable s a b := by
  let _ : Quiver I := relationQuiver r
  change Nonempty (Quiver.Path a b) at hp
  obtain ⟨p⟩ := hp
  induction p with
  | nil => exact reachable_refl s a
  | @cons b c p e ih =>
    exact reachable_step ih (h b c e.down)

theorem reachablePotential {I : Type*} [Fintype I] {r : I → I → Prop}
    (x : I → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a b, r a b → x b - x a ≤ c)
    {a b : I} (hp : Reachable r a b) :
    x b ≤ x a + ((Fintype.card I - 1 : ℕ) : ℝ) * c := by
  let _ : Quiver I := relationQuiver r
  exact @quiverReachablePotential I _ (relationQuiver r) x c hc
    (fun a b (e : PLift (r a b)) => h a b e.down) a b hp

noncomputable def reachSet {I : Type*} [Fintype I]
    (r : I → I → Prop) (i : I) : Finset I := by
  classical
  exact Finset.univ.filter (Reachable r i)

theorem mem_reachSet {I : Type*} [Fintype I]
    (r : I → I → Prop) (i j : I) :
    j ∈ reachSet r i ↔ Reachable r i j := by
  classical
  simp [reachSet]

theorem reachSet_nonempty {I : Type*} [Fintype I]
    (r : I → I → Prop) (i : I) : (reachSet r i).Nonempty :=
  ⟨i, (mem_reachSet r i i).2 (reachable_refl r i)⟩

theorem reachSet_closed {I : Type*} [Fintype I]
    (r : I → I → Prop) (i : I) {a b : I}
    (ha : a ∈ reachSet r i) (he : r a b) : b ∈ reachSet r i :=
  (mem_reachSet r i b).2 (reachable_step ((mem_reachSet r i a).1 ha) he)

theorem reachSet_mono {I : Type*} [Fintype I] {r s : I → I → Prop}
    (h : ∀ a b, r a b → s a b) (i : I) :
    reachSet r i ⊆ reachSet s i := by
  intro b hb
  exact (mem_reachSet s i b).2 (reachable_mono h ((mem_reachSet r i b).1 hb))

end EntropyGames
