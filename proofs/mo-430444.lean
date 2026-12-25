import OMAStatements.S_mo_430444

theorem OMA.solution : type_of% @OMA.S_mo_430444.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B α s hs ω hω
    have hcov : ∀ x : B, ∃ i : ℕ, x ∈ s i := by
      intro x
      have hx : x ∈ ⋃ i : ℕ, s i := by rw [hs]; trivial
      exact Set.mem_iUnion.mp hx
    refine ⟨fun x => ω (Classical.choose (hcov x)) x, ?_, ?_⟩
    · intro i x hxi
      exact hω (Classical.choose (hcov x)) i x (Classical.choose_spec (hcov x)) hxi
    · intro g hg
      funext x
      have h1 := hg (Classical.choose (hcov x)) x (Classical.choose_spec (hcov x))
      exact h1
  · intro B α s hs η₁ η₂ hη
    funext x
    have hx : x ∈ ⋃ i : ℕ, s i := by rw [hs]; trivial
    rcases Set.mem_iUnion.mp hx with ⟨i, hi⟩
    exact hη i x hi
  · intro B R _ s i f g
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · intro B kerDim cokerDim ind k hind hker b₁ b₂
    have h1 := hind b₁
    have h2 := hind b₂
    rw [hker b₁] at h1
    rw [hker b₂] at h2
    omega
