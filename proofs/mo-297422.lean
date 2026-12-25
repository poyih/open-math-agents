import OMAStatements.S_mo_297422

open OMA.S_mo_297422

theorem OMA.solution : type_of% @OMA.S_mo_297422.main := by
  refine ⟨fun x hx => ⟨Real.sqrt (x * (x - 1) * (x + 1)), ?_⟩, ?_⟩
  · change (Real.sqrt (x * (x - 1) * (x + 1))) ^ 2 + 0 ^ 2 = x * (x - 1) * (x + 1)
    rw [zero_pow (by norm_num), add_zero, Real.sq_sqrt]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · intro hconn
    let U : Set (ℝ × ℝ × ℝ) := {q | q.1 < 1 / 2}
    let V : Set (ℝ × ℝ × ℝ) := {q | 1 / 2 < q.1}
    have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
    have hV : IsOpen V := isOpen_lt continuous_const continuous_fst
    have hcov : S ⊆ U ∪ V := by
      intro q hq
      rcases lt_trichotomy q.1 (1 / 2) with h | h | h
      · exact Or.inl h
      · exfalso
        have hsq : q.2.1 ^ 2 + q.2.2 ^ 2 = q.1 * (q.1 - 1) * (q.1 + 1) := hq
        rw [h] at hsq
        nlinarith [sq_nonneg q.2.1, sq_nonneg q.2.2]
      · exact Or.inr h
    have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S ∩ U := ⟨by simp [S], by norm_num [U]⟩
    have h1 : ((1 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ S ∩ V := ⟨by simp [S], by norm_num [V]⟩
    obtain ⟨q, -, hqU, hqV⟩ := hconn U V hU hV hcov ⟨_, h0⟩ ⟨_, h1⟩
    linarith [show q.1 < 1 / 2 from hqU, show 1 / 2 < q.1 from hqV]
