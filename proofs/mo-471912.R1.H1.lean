import OMAReductions.R_mo_471912_R1

-- Step mo-471912.R1.H1: hypothesis H1 of reduction mo-471912.R1.
-- H1 := ∀ (r : ℕ) (s : Finset (Multiplicative (Fin r → ℤ))), ∃ L : Subgroup (Multiplicative (Fin r → ℤ)),
--         L.Normal ∧ L.FiniteIndex ∧ ∀ x ∈ s, x ∈ L → x = 1
-- The reduction file already proves exactly this statement as `free_abelian_case` (sorry-free, public):
-- reduce every coordinate modulo one integer above every absolute coordinate of the finite set, and take the kernel.
-- This file is the step solution: the reduction's own proof, exposed as the solution of the step.

theorem OMA.solution : OMA.R_mo_471912_R1.H1 := OMA.R_mo_471912_R1.free_abelian_case
