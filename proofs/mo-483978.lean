import OMAStatements.S_mo_483978

theorem OMA.solution : type_of% @OMA.S_mo_483978.main := by
  intro d n _hd
  constructor
  · rintro ⟨m, hm⟩
    by_contra hndiv
    have hc : (n : ℤ) - m * d ≠ 0 := by
      intro h0
      apply hndiv
      refine ⟨m, ?_⟩
      linarith
    have hcr : ((n - m * d : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    obtain ⟨k, hk⟩ := hm (1 / (2 * ((n - m * d : ℤ) : ℝ)))
    have hhalf : (n : ℝ) * (1 / (2 * ((n - m * d : ℤ) : ℝ))) -
        (m : ℝ) * ((d : ℝ) * (1 / (2 * ((n - m * d : ℤ) : ℝ)))) = 1 / 2 := by
      have : (n : ℝ) * (1 / (2 * ((n - m * d : ℤ) : ℝ))) -
          (m : ℝ) * ((d : ℝ) * (1 / (2 * ((n - m * d : ℤ) : ℝ)))) =
          ((n - m * d : ℤ) : ℝ) / (2 * ((n - m * d : ℤ) : ℝ)) := by
        push_cast
        ring
      rw [this]
      field_simp [hcr]
    rw [hhalf] at hk
    have h2 : (1 : ℝ) = (2 * k : ℤ) := by
      push_cast
      linarith
    have h2z : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  · rintro ⟨m, rfl⟩
    refine ⟨m, fun t => ⟨0, ?_⟩⟩
    push_cast
    ring
