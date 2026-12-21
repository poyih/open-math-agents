import OMAReductions.R_mo_354786_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_354786_R1.H2 := by
  show ∀ M : ℕ, 1000 ≤ M → ∃ p : ℕ, M < p ∧ p.Prime
  intro M _
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (M + 1)
  exact ⟨p, by omega, hp2⟩
