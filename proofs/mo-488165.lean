import OMAStatements.S_mo_488165

theorem OMA.solution : type_of% @OMA.S_mo_488165.main := by
  intro R A V W _ _ _ _ _ _ ρ σ Φ hΦ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro χ v hv a
    have h1 := LinearMap.congr_fun (hΦ a) v
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hv a, map_smul]
  · intro a v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h1 := LinearMap.congr_fun (hΦ a) v
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hv, map_zero]
  · intro a w hw
    rcases hw with ⟨v, rfl⟩
    refine ⟨ρ a v, ?_⟩
    exact LinearMap.congr_fun (hΦ a) v
  · intro hInj a hσ
    ext v
    apply hInj
    have h1 := LinearMap.congr_fun (hΦ a) v
    simp only [LinearMap.comp_apply] at h1
    rw [h1, hσ]
    simp
  · intro hSurj a hρ
    ext w
    rcases hSurj w with ⟨v, rfl⟩
    have h1 := LinearMap.congr_fun (hΦ a) v
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hρ]
    simp
