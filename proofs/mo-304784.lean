import OMAStatements.S_mo_304784

theorem OMA.solution : type_of% @OMA.S_mo_304784.main := by
  intro f
  constructor
  · intro hf
    refine ⟨∑ i ∈ Finset.range (f.natDegree / 2 + 1),
      Polynomial.C (f.coeff (2 * i)) * Polynomial.X ^ i, ?_⟩
    ext n
    rw [Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      ← pow_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h2k : k + k = 2 * k := by omega
      rw [h2k]
      by_cases hle : k < f.natDegree / 2 + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [show 2 * k ≠ 2 * b by omega]
        · intro h; exact absurd (Finset.mem_range.mpr hle) h
      · rw [Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro b hb
          rw [Finset.mem_range] at hb
          simp [show 2 * k ≠ 2 * b by omega]
    · subst hk
      rw [Finset.sum_eq_zero]
      · have hneg : ∀ p : Polynomial ℂ,
            (p.comp (-Polynomial.X)).coeff (2 * k + 1) = -p.coeff (2 * k + 1) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [Polynomial.add_comp, hp, hq]; ring
          | monomial m a =>
            have hpow : (-Polynomial.X : Polynomial ℂ) ^ m =
                Polynomial.C ((-1 : ℂ) ^ m) * Polynomial.X ^ m := by
              rw [show (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1) * Polynomial.X by simp,
                mul_pow, ← map_pow]
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
              Polynomial.pow_comp, Polynomial.X_comp, hpow, ← mul_assoc, ← map_mul]
            simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            split_ifs with h
            · subst h; simp [pow_add, pow_mul]
            · simp
        have hc := congrArg (fun p : Polynomial ℂ => p.coeff (2 * k + 1)) hf
        rw [hneg f] at hc
        have h2 : (2 : ℂ) * f.coeff (2 * k + 1) = 0 := by linear_combination -hc
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      · intro b _
        simp [show 2 * k + 1 ≠ 2 * b by omega]
  · rintro ⟨g, rfl⟩
    rw [Polynomial.comp_assoc]
    simp
