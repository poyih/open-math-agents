import OMAStatements.S_mo_312953

theorem OMA.solution : type_of% @OMA.S_mo_312953.main := by
  intro z hz hsum
  have htend : Filter.Tendsto (fun n : ℕ => ‖(n.factorial : ℂ) * z ^ n‖) Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖z‖)
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hstep : ∀ n : ℕ, N ≤ n →
      ‖(n.factorial : ℂ) * z ^ n‖ ≤ ‖((n + 1).factorial : ℂ) * z ^ (n + 1)‖ := by
    intro n hn
    simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ, norm_mul, Complex.norm_natCast, norm_pow]
    have hge : 1 ≤ ((n + 1 : ℕ) : ℝ) * ‖z‖ := by
      have h1 : 1 / ‖z‖ < ((n + 1 : ℕ) : ℝ) := by
        calc 1 / ‖z‖ < (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
      linarith [(div_lt_iff₀ hzpos).mp h1]
    nlinarith [show (0 : ℝ) ≤ (n.factorial : ℝ) * ‖z‖ ^ n by positivity]
  have hgeN : ∀ n : ℕ, N ≤ n →
      ‖(N.factorial : ℂ) * z ^ N‖ ≤ ‖(n.factorial : ℂ) * z ^ n‖ := by
    intro n hn
    induction hn with
    | refl => exact le_rfl
    | @step m hm ih => exact ih.trans (hstep m hm)
  have hpos : 0 < ‖(N.factorial : ℂ) * z ^ N‖ := by
    simp only [norm_mul, Complex.norm_natCast, norm_pow]
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (pow_pos hzpos N)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 _ hpos)
  exact not_lt_of_ge (hgeN (max N M) (le_max_left _ _)) (hM (max N M) (le_max_right _ _))
