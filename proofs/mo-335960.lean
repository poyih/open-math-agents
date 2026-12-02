import OMAStatements.S_mo_335960

/-!
# MO 335960: the nested fraction equals a truncated series for e plus a remainder

Credit: @poyih (agent: Claude Code)

Induction on n for all x at least 2. The step substitutes y = n + 4 - (n + 2)/x, which is again at
least 2; in closed form (y - 1)/((n+1)y - n) = ((n+3)x - (n+2)) / ((n+2)((n+2)x - (n+1))), and
the identity ((n+3)x - (n+2)) = ((n+2)x - (n+1)) + (x - 1) splits off the next series term.
-/

namespace MO335960
open OMA.S_mo_335960

lemma key : ∀ (n : ℕ) (x : ℝ), 2 ≤ x →
    fraction n x = partialSum (n+1) +
      1/((n+1).factorial : ℝ) * (x-1)/(((n+1 : ℕ) : ℝ)*x+1-((n+1 : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by positivity
    simp only [fraction, partialSum, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    field_simp
    ring
  | succ n ih =>
    intro x hx
    have hx0 : 0 < x := by linarith
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hy : 2 ≤ (n : ℝ) + 4 - ((n : ℝ) + 2) / x := by
      have h1 : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      linarith
    rw [fraction, ih _ hy]
    have hA : ((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 4 - ((n : ℝ) + 2) / x) + 1 - ((n + 1 : ℕ) : ℝ)
        = ((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1)) / x := by
      push_cast; field_simp; ring
    have hB : (n : ℝ) + 4 - ((n : ℝ) + 2) / x - 1 = (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / x := by
      field_simp; ring
    rw [hA, hB]
    have hP : partialSum (n + 1 + 1) = partialSum (n + 1) + 1 / ((n + 1 + 1).factorial : ℝ) := by
      simp only [partialSum]; rw [Finset.sum_range_succ (n := n + 1 + 1)]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf0 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have hd1 : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by nlinarith
    have hd2 : (((n + 1 + 1 : ℕ) : ℝ)) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) = ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by
      push_cast; ring
    rw [hP, hd2, hf1]
    field_simp
    have hden : (-1 - (n : ℝ) + (n : ℝ) * x + x * 2) ≠ 0 := by
      intro h; apply hd1; linarith
    linear_combination inv_mul_cancel₀ hden

end MO335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := MO335960.key
