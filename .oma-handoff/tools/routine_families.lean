import Mathlib

-- Family A
example : ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e) := fun p e =>
  Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)

-- Family B
example : ∀ a : ℕ, 1 ≤ a → (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  intro a ha
  have h : Even (2 ^ a) := (Nat.even_pow' (by omega)).mpr even_two
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, h.add_one⟩
  rw [add_comm, ← even_iff_two_dvd]
  exact Nat.not_even_iff_odd.mpr h.add_one

-- Family C
example : ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2 := by
  rintro p e - - hp ⟨k, rfl⟩
  have h4 : 4 ∣ 1 + p ^ (2 * k + 1) := by
    have : p ^ (2 * k + 1) % 4 = 3 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul]; norm_num [Nat.mul_mod, Nat.pow_mod]
    omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using h4)

-- Family D
example : ∀ p e : ℕ, p.Prime → p ≠ 2 → (Even e ∨ p % 4 = 1) →
    (1 + p ^ e).factorization 2 = 1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := (hp.eq_one_or_self_of_dvd 2 |>.mt (by omega) |> fun h => by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exact absurd (hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)) (by omega)
    · exact h1)
  have hmod : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h1
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]
    · rw [Nat.pow_mod, h1, one_pow]
  have h2 : 2 ^ 1 ∣ 1 + p ^ e := by omega
  have h4 : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hne : 1 + p ^ e ≠ 0 := by positivity
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2
  have := (Nat.prime_two.pow_dvd_iff_le_factorization hne).not.mp h4
  omega

-- Family E
example : ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  have four : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k => by simp [Nat.pow_mod]
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    have : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 2 = 4 by norm_num, four]
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have : p ^ e % 3 = 1 := by rw [Nat.pow_mod, hp, one_pow]
      omega
    · have : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, four]
      omega

-- Family F
example : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  have four : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k => by simp [Nat.pow_mod]
  rw [Nat.factorization_prod (fun p _ => by positivity), Finset.sum_apply',
    Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  split_ifs with h
  · obtain ⟨hp, k, hk⟩ := h
    have : p ^ e p % 3 = 2 := by
      rw [hk, Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, show (2 : ℕ) ^ 2 = 4 by norm_num,
        four]
    have h3 : 3 ^ 1 ∣ 1 + p ^ e p := by omega
    exact (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h3
  · exact Nat.zero_le _
