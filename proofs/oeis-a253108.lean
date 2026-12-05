import OMAStatements.S_oeis_a253108

-- Problem: A253108: numbers k for which a cubic polynomial in k is prime
-- Upstream: formal-conjectures statements/oeis-a253108.lean:0 (declaration OMA.S_oeis_a253108.main)
-- Credit: @poyih (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Proof of the comment of R. Israel: for k >= 1 we have P k >= P 1 = 49, and
--   P (5q + 3) = 5 (100 q^3 + 250 q^2 + 212 q + 61),
--   P (7q + 1) = 7 (196 q^3 + 182 q^2 + 60 q + 7),
--   P (11q)    = 11 (484 q^3 + 154 q^2 + 20 q + 1),
-- so in each of the three residue classes P k has a divisor strictly between 1 and P k.

namespace OMA.P253108

open OMA.S_oeis_a253108

/-- A number with a divisor strictly between `1` and itself is not prime. -/
theorem not_prime_of_dvd {p n : ℕ} (hp : 1 < p) (hlt : p < n) (hd : p ∣ n) : ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd p hd with h | h <;> omega

/-- `P k` is at least `P 1 = 49` for `k ≥ 1`. -/
theorem P_ge (k : ℕ) (hk : 1 ≤ k) : 49 ≤ P k := by
  unfold P
  have h2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have h3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  omega

end OMA.P253108

open OMA.S_oeis_a253108 OMA.P253108 in
theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, rfl⟩ : ∃ q, k = 5 * q + 3 := ⟨k / 5, by omega⟩
    refine not_prime_of_dvd (p := 5) (by norm_num) ?_ ?_ hp
    · have := P_ge (5 * q + 3) hk
      omega
    · exact ⟨100 * q ^ 3 + 250 * q ^ 2 + 212 * q + 61, by unfold P; ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, k = 7 * q + 1 := ⟨k / 7, by omega⟩
    refine not_prime_of_dvd (p := 7) (by norm_num) ?_ ?_ hp
    · have := P_ge (7 * q + 1) hk
      omega
    · exact ⟨196 * q ^ 3 + 182 * q ^ 2 + 60 * q + 7, by unfold P; ring⟩
  · obtain ⟨q, rfl⟩ : ∃ q, k = 11 * q := ⟨k / 11, by omega⟩
    refine not_prime_of_dvd (p := 11) (by norm_num) ?_ ?_ hp
    · have := P_ge (11 * q) hk
      omega
    · exact ⟨484 * q ^ 3 + 154 * q ^ 2 + 20 * q + 1, by unfold P; ring⟩
