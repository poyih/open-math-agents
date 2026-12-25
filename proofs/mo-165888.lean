import OMAStatements.S_mo_165888

theorem OMA.solution : type_of% @OMA.S_mo_165888.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ d iZ θ h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1, map_zero, zero_add, h2]
    · rw [h2]
  · intro r α
    refine ⟨?_, Real.exp_pos r⟩
    exact ((Real.hasDerivAt_exp r).mul_const α).deriv
  · intro ρ α c
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      have hH : ∀ s : ℝ, deriv (fun t : ℝ => t ^ 2) s = 2 * s := by
        intro s
        have h := (hasDerivAt_pow 2 s).deriv
        simpa using h
      refine ⟨hH ρ, ?_, by ring⟩
      have hfun : deriv (fun t : ℝ => t ^ 2) = fun s : ℝ => 2 * s := funext hH
      rw [hfun]
      have h2 := ((hasDerivAt_id ρ).const_mul (2 : ℝ)).deriv
      simpa using h2
    · dsimp only
      intro hρ
      have hHc : deriv (fun s : ℝ => s ^ 2 + c * s) ρ = 2 * ρ + c := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * ρ) ρ := by
          simpa using hasDerivAt_pow 2 ρ
        have h2 : HasDerivAt (fun s : ℝ => c * s) c ρ := by
          simpa using (hasDerivAt_id ρ).const_mul c
        exact (h1.add h2).deriv
      refine ⟨?_, hHc⟩
      rw [hHc]
      nlinarith
    · intro hρ
      exact mul_eq_zero.trans (or_iff_right hρ.ne')
  · exact Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id
