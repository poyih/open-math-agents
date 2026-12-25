import OMAStatements.S_mo_320347

private lemma deriv2_log_sq_add (a c : ℝ) (hpos : 0 < a ^ 2 + c) :
    deriv (fun u => deriv (fun t => Real.log (t ^ 2 + c)) u) a =
      (2 * c - 2 * a ^ 2) / (a ^ 2 + c) ^ 2 := by
  have h1 : ∀ u : ℝ, u ^ 2 + c ≠ 0 →
      HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + c)) ((2 * u) / (u ^ 2 + c)) u := by
    intro u hu
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).add_const c
    exact hsq.log hu
  have hev : deriv (fun t : ℝ => Real.log (t ^ 2 + c)) =ᶠ[nhds a]
      fun u : ℝ => (2 * u) / (u ^ 2 + c) := by
    have hcont : Continuous (fun u : ℝ => u ^ 2 + c) := by fun_prop
    have hne : ∀ᶠ u in nhds a, u ^ 2 + c ≠ 0 :=
      hcont.continuousAt.eventually_ne hpos.ne'
    exact hne.mono fun u hu => (h1 u hu).deriv
  rw [hev.deriv_eq]
  have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 a := by
    simpa using (hasDerivAt_id a).const_mul (2 : ℝ)
  have hden : HasDerivAt (fun u : ℝ => u ^ 2 + c) (2 * a) a := by
    simpa using (hasDerivAt_pow 2 a).add_const c
  have hq : HasDerivAt (fun u : ℝ => 2 * u / (u ^ 2 + c))
      ((2 * (a ^ 2 + c) - 2 * a * (2 * a)) / (a ^ 2 + c) ^ 2) a :=
    hnum.div hden hpos.ne'
  rw [hq.deriv]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_320347.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h ψ hh
    refine ⟨?_, ?_, ?_⟩
    · rw [Real.exp_neg, Real.exp_log hh, inv_mul_cancel₀ hh.ne']
    · have hpos : 0 < Real.exp ψ * h := mul_pos (Real.exp_pos ψ) hh
      rw [Real.exp_neg, Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']
    · intro φ
      rw [← Real.exp_add]
      congr 1
      ring
  · intro x y ε hpos
    dsimp only
    have hx : deriv (fun u => deriv (fun t => Real.log (t ^ 2 + y ^ 2 + ε ^ 2)) u) x =
        (2 * (y ^ 2 + ε ^ 2) - 2 * x ^ 2) / (x ^ 2 + (y ^ 2 + ε ^ 2)) ^ 2 := by
      have h := deriv2_log_sq_add x (y ^ 2 + ε ^ 2) (by linarith)
      simpa [add_assoc] using h
    have hy : deriv (fun v => deriv (fun t => Real.log (x ^ 2 + t ^ 2 + ε ^ 2)) v) y =
        (2 * (x ^ 2 + ε ^ 2) - 2 * y ^ 2) / (y ^ 2 + (x ^ 2 + ε ^ 2)) ^ 2 := by
      have h := deriv2_log_sq_add y (x ^ 2 + ε ^ 2) (by linarith)
      convert h using 1
      congr 1; funext v; congr 1; funext t; ring_nf
    rw [hx, hy]
    have hden1 : x ^ 2 + (y ^ 2 + ε ^ 2) = x ^ 2 + y ^ 2 + ε ^ 2 := by ring
    have hden2 : y ^ 2 + (x ^ 2 + ε ^ 2) = x ^ 2 + y ^ 2 + ε ^ 2 := by ring
    rw [hden1, hden2]
    ring
  · intro x y hne
    dsimp only
    have hpos : 0 < x ^ 2 + y ^ 2 := by
      by_contra hle
      rw [not_lt] at hle
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact hne (Prod.ext hx0 hy0)
    have hx := deriv2_log_sq_add x (y ^ 2) hpos
    have hy : deriv (fun v => deriv (fun t => Real.log (x ^ 2 + t ^ 2)) v) y =
        (2 * x ^ 2 - 2 * y ^ 2) / (y ^ 2 + x ^ 2) ^ 2 := by
      have h := deriv2_log_sq_add y (x ^ 2) (by linarith)
      convert h using 1
      congr 1; funext v; congr 1; funext t; ring_nf
    rw [hx, hy]
    have hden : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := by ring
    rw [hden]
    ring
  · intro V W _ _ _ _ cup w c v₁ v₂
    dsimp only
    refine ⟨by simp, ?_, ?_, ?_⟩
    · simp [map_smul]
    · simpa [map_add] using norm_add_le (cup v₁ w) (cup v₂ w)
    · simp [map_smul, mul_pow]
