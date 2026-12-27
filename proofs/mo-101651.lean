import OMAStatements.S_mo_101651

-- Problem: inverse M-matrix times mixed-sign vector
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hA
  have hcr : ∀ j, (A.updateCol j c).det = A.cramer c j := fun j => (A.cramer_apply c j).symm
  constructor
  · rintro ⟨x, hx, hpos⟩ j
    rw [hcr, ← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hpos j)
  · intro h
    refine ⟨A.det⁻¹ • A.cramer c, ?_, fun j => ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hA, one_smul]
    · have hj := h j
      rw [hcr] at hj
      simp only [Pi.smul_apply, smul_eq_mul]
      have hsq : 0 < A.det * A.det := mul_self_pos.mpr hA
      have : A.det⁻¹ * A.cramer c j = (A.det * A.cramer c j) / (A.det * A.det) := by
        field_simp
      rw [this]
      exact div_nonneg hj hsq.le
