import OMAStatements.S_mo_319560

theorem OMA.solution : type_of% @OMA.S_mo_319560.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n L
    induction L with
    | nil => simp
    | cons p tl ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, map_inv, ih, mul_one]
      rw [mul_right_comm (Equiv.Perm.sign p.1), mul_inv_cancel_right, mul_inv_cancel]
  · intro g n r hg hn hr
    dsimp only
    rcases hr with ⟨k, rfl⟩
    have hdiv : (k + k) / 2 = k := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [hdiv]
      have hg1 : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
      push_cast
      rw [hg1]
      ring
    · have hng : 1 * (g - 1) ≤ n * (g - 1) := Nat.mul_le_mul_right _ hn
      omega
    · intro hpos
      rw [hdiv]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hg1 : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ g)]
        simp
      have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      push_cast
      rw [hg1]
      nlinarith
  · intro a b c d z hdet hz
    have hden : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
      intro h0
      have him0 : ((c : ℂ) * z + (d : ℂ)).im = 0 := by rw [h0]; simp
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero] at him0
      have hc0 : c = 0 := (mul_eq_zero.mp him0).resolve_right hz.ne'
      rw [hc0] at h0 hdet
      simp only [Complex.ofReal_zero, zero_mul, zero_add] at h0
      have hd0 : d = 0 := Complex.ofReal_eq_zero.mp h0
      rw [hd0] at hdet
      norm_num at hdet
    have him : (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        z.im / ‖(c : ℂ) * z + (d : ℂ)‖ ^ 2 := by
      rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      have hnum : (a * z.im) * (c * z.re + d) - (a * z.re + b) * (c * z.im) = z.im := by
        calc (a * z.im) * (c * z.re + d) - (a * z.re + b) * (c * z.im)
            = (a * d - b * c) * z.im := by ring
          _ = 1 * z.im := by rw [hdet]
          _ = z.im := one_mul _
      rw [← sub_div, hnum]
    refine ⟨hden, him, ?_, ?_⟩
    · rw [him]
      exact div_pos hz (sq_pos_of_pos (norm_pos_iff.mpr hden))
    · have hnum : ((-a : ℂ) * z + (-b : ℂ)) = -((a : ℂ) * z + (b : ℂ)) := by ring
      have hden' : ((-c : ℂ) * z + (-d : ℂ)) = -((c : ℂ) * z + (d : ℂ)) := by ring
      rw [hnum, hden', neg_div_neg_eq]
