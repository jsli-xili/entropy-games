import EntropyGames.Growth.Order

/-! A deviation in one row of the upper family cannot create an edge to a higher rate. -/
namespace EntropyGames.Growth
set_option autoImplicit false
open scoped Classical
variable {n : ℕ}

theorem reachable_rate {A : Fin n → Fin n → ℕ} {i j : Fin n}
    (p : Reachable (arc A) i j) : stateRadius A j ≤ stateRadius A i := by
  apply principalRadius_mono (fun a b => (A a b : ℝ)) (reachSet (arc A) j)
    (reachSet (arc A) i) (fun _ _ => Nat.cast_nonneg _)
  intro k hk
  exact (mem_reachSet _ _ _).mpr (trans p ((mem_reachSet _ _ _).mp hk))

theorem changed_row {A D : Fin n → Fin n → ℕ} {i j : Fin n}
    (same : ∀ k, k ≠ i → D k = A k) (edge : arc D i j)
    (h : stateRadius A i < stateRadius A j) : stateRadius A j ≤ stateRadius D i := by
  obtain ⟨a,hja,hcrit⟩ := critical_reachable A j
  change blockRadius A a = stateRadius A j at hcrit
  have avoid (k) (hk : Reachable (arc A) k a) : k ≠ i := by
    rintro rfl
    exact h.not_ge (hcrit.symm.le.trans (block_le hk))
  have go (k) (hk : Reachable (arc A) j k) (back : Reachable (arc A) k a) :
      Reachable (arc D) i k := by
    let _ : Quiver (Fin n) := relationQuiver (arc A)
    obtain ⟨p⟩ := hk
    induction p with
    | nil => exact reachable_step (reachable_refl _ _) edge
    | @cons u v q f ih =>
      have hu := trans (reachable_step (reachable_refl _ _) f.down) back
      refine reachable_step (ih hu) ?_
      unfold arc
      rw [same u (avoid u hu)]
      exact f.down
  let S := component A a
  have sub : S ⊆ reachSet (arc D) i := by
    intro k hk
    obtain ⟨hak,hka⟩ := (mem_component _ _ _).mp hk
    exact (mem_reachSet _ _ _).mpr (go k (trans hja hak) hka)
  have eq : submatrixC (fun a b => (A a b : ℝ)) S =
      submatrixC (fun a b => (D a b : ℝ)) S := by
    ext u v
    simp [submatrixC,same u.val (avoid _ ((mem_component _ _ _).mp u.property).2)]
  rw [← hcrit]
  change principalRadius (fun a b => (A a b : ℝ)) S ≤ _
  rw [principalRadius_eq_submatrixC,eq]
  exact principalRadius_mono (fun a b => (D a b : ℝ)) S (reachSet (arc D) i)
    (fun _ _ => Nat.cast_nonneg _) sub

variable {m r : ℕ} (G : Game (Fin n) (Fin m) (Fin r)) (hn : 0 < n)

theorem upper_rate_edge (i : Fin n) (a : Fin r)
    (ha : a ∈ G.nextP ((fineSolution hn G).despotPolicy.val i))
    (j : Fin n) (he : 0 < G.weight a j) :
    stateRadius (fineMatrix hn G) j ≤ stateRadius (fineMatrix hn G) i := by
  let s := fineSolution hn G
  let p (k) := if k = i then a else s.tribunePolicy.val (s.despotPolicy.val k)
  have hp : upperLegal G s.despotPolicy p := by
    intro k
    by_cases hk : k = i
    · subst k; exact (show p i = a by simp [p]).symm ▸ ha
    · simp only [p,hk,↓reduceIte]
      exact s.tribunePolicy.property _
  by_contra! h
  have hs (k) (hk : k ≠ i) : rows G p k = fineMatrix hn G k := by
    funext l
    change G.weight (p k) l = _
    simp only [p,hk,↓reduceIte]
    rfl
  have hd : arc (rows G p) i j := by simpa [arc,rows,p] using he
  exact h.not_ge ((changed_row hs hd h).trans (rate_rows G hn p hp s.despotPolicy i).1)

end EntropyGames.Growth
