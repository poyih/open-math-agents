import OMAStatements.S_mo_289610

theorem OMA.solution : type_of% @OMA.S_mo_289610.main := by
  intro L h
  obtain ⟨δ, hδ, hlim⟩ := h (1 / 2) (by norm_num)
  have h1 := hlim (δ / 2) 0 (δ / 2) (by ring) (by linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) (by simp [hδ])
    (by rw [abs_of_pos (by linarith)]; linarith)
  have h0 := hlim 0 0 (δ / 2) (by ring) (by linarith)
    (by simp [hδ]) (by simp [hδ]) (by rw [abs_of_pos (by linarith)]; linarith)
  rw [div_self (by linarith)] at h1
  rw [zero_div] at h0
  rw [abs_lt] at h1 h0
  linarith
