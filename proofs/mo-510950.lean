import OMAStatements.S_mo_510950

theorem OMA.solution : type_of% @OMA.S_mo_510950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ _ K' K hle
    have hmul : (K'.subgroupOf K).index * K.index = K'.index :=
      Subgroup.relIndex_mul_index hle
    refine ⟨hmul, ?_⟩
    intro M hM hne
    have hpos : 0 < (K'.subgroupOf K).index := by
      rcases Nat.eq_zero_or_pos (K'.subgroupOf K).index with h0 | hp
      · rw [h0, zero_mul] at hmul
        exact absurd hmul.symm hne
      · exact hp
    have hK : K.index ≤ K'.index := by
      calc K.index = 1 * K.index := (one_mul _).symm
        _ ≤ (K'.subgroupOf K).index * K.index := Nat.mul_le_mul_right _ hpos
        _ = K'.index := hmul
    exact le_trans hM hK
  · intro X Y x₀ y₀ π 𝒞 hrig hX A hA f a
    exact hrig A hA f (fun a' => hX A hA (π ∘ f) a') a
  · intro A Y X _ _ _ π hπ f hf
    ext a
    apply hπ
    have h1 := DFunLike.congr_fun hf a
    simpa using h1
