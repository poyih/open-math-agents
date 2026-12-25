import OMAStatements.S_mo_471169
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471169.main := by
  intro s ε hs f hf X D x
  dsimp only [X, D]
  have h1 : HasDerivAt (fun t : ℝ => ε / s * t) (ε / s) x := by
    simpa using (hasDerivAt_id x).const_mul (ε / s)
  have h2 : HasDerivAt f (deriv f x) x := (hf x).hasDerivAt
  have h3 : HasDerivAt (fun t : ℝ => ε / s * t * f t)
      (ε / s * f x + ε / s * x * deriv f x) x := h1.mul h2
  rw [h3.deriv]
  have hs0 : s ≠ 0 := ne_of_gt hs
  field_simp [hs0]
  ring
