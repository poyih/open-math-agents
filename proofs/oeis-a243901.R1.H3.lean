import OMAReductions.R_oeis_a243901_R1

/-!
# oeis-a243901.R1.H3: quadratic residuosity of integers with prime factors dividing q - 1

Reduction oeis-a243901.R1 (`def H3`): for a prime `q` with `q % 8 = 1` and an integer `d`
all of whose prime divisors divide `q - 1`, the class of `d` in `ZMod q` is a square.

Proof (elementary quadratic reciprocity, no root lemma is used):
* `-1` is a square mod `q` because `q % 4 = 1` (`ZMod.exists_sq_eq_neg_one_iff`).
* `2` is a square mod `q` because `q % 8 = 1` (`ZMod.exists_sq_eq_two_iff`).
* For an odd prime `p ∣ q - 1`, quadratic reciprocity with `q % 4 = 1`
  (`ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`) turns `p` being a square mod `q` into
  `q` being a square mod `p`; and `q ≡ 1 (mod p)` makes `(q : ZMod p) = 1`, a square.
* Squares are closed under products (`IsSquare.mul`), so induction over the multiplicative
  structure of `ℕ` (`Nat.recOnMul`) gives the statement for every natural number whose prime
  divisors divide `q - 1`. The value `0` is excluded by the hypothesis itself: a prime `ℓ ≥ q`
  divides `0` but cannot divide `q - 1`.
* The integer case splits on the sign (`Int.natAbs_eq`).

Credit: reduction by @deepqntm (PR 188666, merged 2026-12-20); step proof drafted by the
claudecode desk (round 304), unverified by a local Lean run.
-/

namespace QRPrimeDivisors

/-- The natural-number core: every `m` whose prime divisors all divide `q - 1` has
`(m : ZMod q)` a square, for a prime `q ≡ 1 (mod 8)`. -/
theorem natCast_isSquare (q : ℕ) (hq : q.Prime) (h8 : q % 8 = 1) :
    ∀ m : ℕ, (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ m → ℓ ∣ q - 1) → IsSquare ((m : ℕ) : ZMod q) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hq4 : q % 4 = 1 := by omega
  have hq1le : 1 ≤ q := by have := hq.two_le; omega
  intro m
  induction m using Nat.recOnMul with
  | zero =>
    intro hyp
    exfalso
    obtain ⟨ℓ, hqℓ, hℓ⟩ := Nat.exists_infinite_primes q
    have hle : ℓ ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (hyp ℓ hℓ (dvd_zero ℓ))
    omega
  | one =>
    intro _
    rw [Nat.cast_one]
    exact IsSquare.one
  | prime p hp =>
    intro hyp
    have hpq : p ∣ q - 1 := hyp p hp dvd_rfl
    by_cases hp2 : p = 2
    · subst hp2
      exact_mod_cast (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
    · haveI : Fact p.Prime := ⟨hp⟩
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hq4 hp2]
      have h0 : ((q - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (q - 1) p).mpr hpq
      rw [Nat.cast_sub hq1le, Nat.cast_one] at h0
      rw [sub_eq_zero.mp h0]
      exact IsSquare.one
  | mul a b ha hb =>
    intro hyp
    rw [Nat.cast_mul]
    exact IsSquare.mul
      (ha fun ℓ hℓ h => hyp ℓ hℓ (dvd_mul_of_dvd_left h b))
      (hb fun ℓ hℓ h => hyp ℓ hℓ (dvd_mul_of_dvd_right h a))

end QRPrimeDivisors

theorem OMA.solution : OMA.R_oeis_a243901_R1.H3 := by
  unfold OMA.R_oeis_a243901_R1.H3
  intro q d hq h8 hdiv
  haveI : Fact q.Prime := ⟨hq⟩
  have hm : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ d.natAbs → ℓ ∣ q - 1 :=
    fun ℓ hℓ h => hdiv ℓ hℓ (Int.natCast_dvd.mpr h)
  have hsq : IsSquare ((d.natAbs : ℕ) : ZMod q) := QRPrimeDivisors.natCast_isSquare q hq h8 d.natAbs hm
  rcases Int.natAbs_eq d with hd | hd
  · rw [hd, Int.cast_natCast]
    exact hsq
  · have hneg : IsSquare (-1 : ZMod q) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    rw [hd, Int.cast_neg, Int.cast_natCast, ← neg_one_mul]
    exact IsSquare.mul hneg hsq
