import OMAStatements.S_mo_500098

-- Problem: Congruent subgroups of PGL₂ vs SL₂
-- Upstream: formal-conjectures statements/mo-500098.lean:0 (declaration OMA.S_mo_500098.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Witness: A = [[4, 15], [45, 169]], of determinant 676 - 675 = 1, with inverse
-- [[169, -15], [-45, 4]]. Modulo 15 both A and its inverse reduce to the scalar matrix 4, and
-- 4 * 4 = 16 = 1 modulo 15, so X maps to A X A^-1 trivially modulo 15: each entry of
-- A X A^-1 - X is 15 times an explicit integer combination of the entries of X. On the other
-- hand A and -A reduce to the scalars 4 and -4, neither of which is 1 modulo 15, so no B that
-- is congruent to the identity modulo 15 equals A or -A.

namespace OMA.P500098

/-- The matrix `[[4, 15], [45, 169]]`, of determinant one. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := !![4, 15; 45, 169]

/-- Its inverse `[[169, -15], [-45, 4]]`. -/
def Minv : Matrix (Fin 2) (Fin 2) ℤ := !![169, -15; -45, 4]

theorem M_mul_Minv : M * Minv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]

theorem Minv_mul_M : Minv * M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The witness, as an element of `GL₂(ℤ)`. -/
def A : GL (Fin 2) ℤ := ⟨M, Minv, M_mul_Minv, Minv_mul_M⟩

end OMA.P500098

open OMA.P500098 in
theorem OMA.solution : type_of% @OMA.S_mo_500098.main := by
  refine ⟨A, ?_, ?_⟩
  · intro X
    have hinv : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = Minv := rfl
    have hA : ((A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
    rw [hinv, hA]
    ext i j
    simp only [Matrix.map_apply]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    fin_cases i <;> fin_cases j
    · refine ⟨-(45 * X 0 0 - 12 * X 0 1 + 169 * X 1 0 - 45 * X 1 1), ?_⟩
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
    · refine ⟨-(-4 * X 0 0 + X 0 1 - 15 * X 1 0 + 4 * X 1 1), ?_⟩
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
    · refine ⟨-(507 * X 0 0 - 135 * X 0 1 + 1904 * X 1 0 - 507 * X 1 1), ?_⟩
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
    · refine ⟨-(-45 * X 0 0 + 12 * X 0 1 - 169 * X 1 0 + 45 * X 1 1), ?_⟩
      simp [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
      ring
  · intro B hB
    have hA : ((A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = M := rfl
    have h00 := congrFun (congrFun hB 0) 0
    constructor
    · rintro rfl
      rw [hA] at h00
      simp [M] at h00
      revert h00
      decide
    · rintro rfl
      simp only [Units.val_neg, hA] at h00
      simp [M] at h00
      revert h00
      decide
