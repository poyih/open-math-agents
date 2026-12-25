import OMAStatements.S_mo_292242

theorem OMA.solution : type_of% @OMA.S_mo_292242.main := by
  intro K V _ _ _ f
  have hiff : LinearMap.ker f ⊓ LinearMap.range f = ⊥ ↔ LinearMap.ker (f * f) = LinearMap.ker f := by
    constructor
    · intro h
      apply le_antisymm
      · intro x hx
        have hfx : f x ∈ LinearMap.ker f ⊓ LinearMap.range f :=
          ⟨by simpa [LinearMap.mem_ker, Module.End.mul_apply] using hx, ⟨x, rfl⟩⟩
        rw [h] at hfx
        exact hfx
      · intro x hx
        simp [LinearMap.mem_ker, Module.End.mul_apply, LinearMap.mem_ker.mp hx]
    · intro h
      rw [eq_bot_iff]
      rintro y ⟨hyk, ⟨x, rfl⟩⟩
      have hx : x ∈ LinearMap.ker (f * f) := by
        simpa [LinearMap.mem_ker, Module.End.mul_apply] using hyk
      rw [h] at hx
      exact hx
  refine ⟨hiff, fun hfd hker => ?_⟩
  have hdisj : Disjoint (LinearMap.ker f) (LinearMap.range f) :=
    disjoint_iff.mpr (hiff.mpr hker)
  have hcodisj : Codisjoint (LinearMap.ker f) (LinearMap.range f) := by
    rw [codisjoint_iff]
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker f) (LinearMap.range f)
    have h2 : LinearMap.ker f ⊓ LinearMap.range f = ⊥ := hiff.mpr hker
    have h3 := LinearMap.finrank_range_add_finrank_ker f
    rw [h2, finrank_bot, add_zero] at h1
    omega
  exact ⟨hdisj, hcodisj⟩
