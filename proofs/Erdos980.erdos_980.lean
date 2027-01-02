import FormalConjectures.ErdosProblems.«980»
import Mathlib

-- Assembled from closed R1 tree of Erdos980.erdos_980 (PR lane, 53 family pts)
-- H2 is placed before H1 so H1's 18 @[simp] lemmas and 15 global/local instances
-- cannot interfere with H2; R1.H1's 4 unclosed anonymous `noncomputable section`s
-- (original L2623, L3028, L4124, L4794) are explicitly closed with 4 `end`s.

-- === R1 (reductions/Erdos980.erdos_980.R1.lean) ===
section OMAWrap_R1
-- Reduction Erdos980.erdos_980.R1 of Erdős 980 (Elliott's theorem, all k ≥ 2)
-- Source: P. D. T. A. Elliott, A problem of Erdős concerning power residue sums,
--   Acta Arith. 13 (1967/68), 131-149.
-- Credit: @LordMike
-- The shape (pattern densities plus a uniform tail) follows @marcusbuffett's merged reduction
-- Erdos980.erdos_980.variants.erdos_two.R1 of the quadratic case, generalised to every k.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Erdős 980 from Chebotarev densities and Elliott's tail estimate

Write `q 0 < q 1 < …` for the primes and `n_k(p)` for the least `k`-th power nonresidue mod `p`.
The least nonresidue is always a prime, and `n_k(p) = q i` exactly when `q 0, …, q (i-1)` are
`k`-th power residues mod `p` and `q i` is not.

* `H1` (Chebotarev density theorem, natural-density form, for the Kummer fields
  `ℚ(ζ_k, q_0^(1/k), …, q_i^(1/k))`): for every `k ≥ 2` and every `i` the primes `p ≡ 1 (mod k)`
  with that residue pattern have a natural density `δ i` relative to `x / log x`, and `δ 0 > 0`
  (because `2^(1/k) ∉ ℚ(ζ_k)`). This is the deep input giving the main term. For `k = 2` it is
  `H1` of `Erdos980.erdos_980.variants.erdos_two.R1` (there with the explicit value `2^-(i+1)`).
* `H2` (Elliott's tail estimate, from the Linnik large sieve and a Brun–Titchmarsh bound), only
  for prime exponents `l`: the primes `p ≡ 1 (mod l)` with `n_l(p) ≥ q K` contribute at most
  `ε x / log x` to the sum, uniformly in `x`, once `K` is large. For `l = 2` this is exactly `H2`
  of the quadratic reduction, whose parent is proved upstream.

The prime case of `H2` suffices: if the prime `l` divides `k` and `p ≡ 1 (mod k)`, then a
non-`l`-th power mod `p` is a non-`k`-th power, so `n_k(p) ≤ n_l(p)` (`least_le_of_dvd`).

`main` splits the sum at `q K`, shows from `H2` that the partial sums of `∑ q i * δ i` are
bounded (so the series converges, to `c` say), and that `c ≥ 2 δ 0 > 0`; an `ε/3` argument
then gives `residueSum k x * (log x / x) → c`.
-/

namespace OMA.R_Erdos980_erdos_980_R1
open Filter Asymptotics Erdos980
open scoped Classical Topology BigOperators

lemma leastFacts (k p : ℕ) (hk : k ≠ 0)
    (hn : {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)}.Nonempty) :
    (leastNonresidue k p).Prime ∧
    (¬∃ y : ZMod p, y ^ k = (leastNonresidue k p : ZMod p)) ∧
    ∀ a < leastNonresidue k p, ∃ y : ZMod p, y ^ k = (a : ZMod p) := by
  have hm : 0 < leastNonresidue k p ∧ ¬∃ y : ZMod p, y ^ k = (leastNonresidue k p : ZMod p) :=
    Nat.sInf_mem hn
  have hs : ∀ a < leastNonresidue k p, ∃ y : ZMod p, y ^ k = (a : ZMod p) := by
    intro a ha
    by_cases hz : a = 0
    · subst a; exact ⟨0, by simp [hk]⟩
    by_contra h
    have hh : leastNonresidue k p ≤ a :=
      Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)}) ⟨by omega, h⟩
    omega
  refine ⟨?_, hm.2, hs⟩
  have h1 : leastNonresidue k p ≠ 1 := fun e ↦ hm.2 ⟨1, by rw [e]; simp⟩
  by_contra h
  obtain ⟨a, b, ha, hb, e⟩ :=
    (Nat.not_prime_iff_exists_mul_eq (n := leastNonresidue k p) (by omega)).mp h
  obtain ⟨u, hu⟩ := hs a ha
  obtain ⟨v, hv⟩ := hs b hb
  exact hm.2 ⟨u * v, by rw [mul_pow, hu, hv, ← Nat.cast_mul, e]⟩

lemma least_eq_pattern (k p i : ℕ) (hk : k ≠ 0) :
    leastNonresidue k p = Nat.nth Nat.Prime i ↔
    (∀ j < i, ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime j : ZMod p)) ∧
      ¬ ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime i : ZMod p) := by
  have hq : ∀ j, 0 < Nat.nth Nat.Prime j := fun j ↦ (Nat.prime_nth_prime j).pos
  constructor
  · intro e
    have hn : {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)}.Nonempty := by
      by_contra! hempty
      have hz : leastNonresidue k p = 0 := by simp [leastNonresidue, hempty]
      have := hq i
      omega
    obtain ⟨_, hbad, hsmall⟩ := leastFacts k p hk hn
    rw [e] at hbad hsmall
    exact ⟨fun j hj ↦ hsmall _ ((Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr hj), hbad⟩
  · rintro ⟨hprev, hbad⟩
    have hi : Nat.nth Nat.Prime i ∈ {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)} :=
      ⟨hq i, hbad⟩
    have hle : leastNonresidue k p ≤ Nat.nth Nat.Prime i := Nat.sInf_le hi
    obtain ⟨hp, hnot, _⟩ := leastFacts k p hk ⟨_, hi⟩
    apply le_antisymm hle
    by_contra! hlt
    have he := Nat.nth_count hp
    have hj := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (he.trans_lt hlt)
    exact hnot (he ▸ hprev _ hj)

lemma cutoff (k K p : ℕ) (hk : k ≠ 0) :
    (leastNonresidue k p : ℝ) =
      (∑ i ∈ Finset.range K,
        if leastNonresidue k p = Nat.nth Nat.Prime i then (Nat.nth Nat.Prime i : ℝ) else 0) +
      (if Nat.nth Nat.Prime K ≤ leastNonresidue k p then (leastNonresidue k p : ℝ) else 0) := by
  classical
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  by_cases h : Nat.nth Nat.Prime K ≤ leastNonresidue k p
  · rw [if_pos h, Finset.sum_eq_zero, zero_add]
    intro i hi
    have hlt := hmono (Finset.mem_range.mp hi)
    exact if_neg (by omega)
  rw [if_neg h, add_zero]
  by_cases hn : leastNonresidue k p = 0
  · have hall (i : ℕ) : leastNonresidue k p ≠ Nat.nth Nat.Prime i := by
      have := (Nat.prime_nth_prime i).pos
      omega
    rw [Finset.sum_eq_zero (fun i _ ↦ if_neg (hall i))]
    exact_mod_cast hn
  have hne : {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)}.Nonempty := by
    by_contra! he
    exact hn (by simp [leastNonresidue, he])
  have hp := (leastFacts k p hk hne).1
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime (leastNonresidue k p)) = leastNonresidue k p :=
    Nat.nth_count hp
  have hjk : Nat.count Nat.Prime (leastNonresidue k p) < K :=
    hmono.lt_iff_lt.mp (hj.trans_lt (by omega))
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hjk)]
  · rw [if_pos hj.symm, hj]
  · intro i hi hij
    exact if_neg fun he ↦ hij (hmono.injective (he.symm.trans hj.symm))

/-- Chebotarev density theorem for the Kummer fields `ℚ(ζ_k, q_0^(1/k), …, q_i^(1/k))`: among the
primes `p ≡ 1 (mod k)`, those for which the first `i` primes are `k`-th power residues and the
next prime is not have a natural density `δ i` relative to `x / log x`; and `δ 0 > 0`. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ δ : ℕ → ℝ, 0 < δ 0 ∧ ∀ i : ℕ, Tendsto (fun x : ℝ ↦
    (((Nat.primesBelow ⌈x⌉₊).filter fun p ↦ p % k = 1 ∧
      (∀ j < i, ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime j : ZMod p)) ∧
      ¬ ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime i : ZMod p)).card : ℝ) *
        (Real.log x / x)) atTop (𝓝 (δ i))

/-- Elliott's tail estimate, for prime exponents: for a prime `l`, the mean contribution of the
primes `p ≡ 1 (mod l)` whose least `l`-th power nonresidue is at least the `K`-th prime tends to
zero as `K → ∞`, uniformly in `x`. -/
def H2 : Prop := ∀ l : ℕ, l.Prime → ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % l = 1 ∧
      Nat.nth Nat.Prime K ≤ leastNonresidue l p), (leastNonresidue l p : ℝ)) *
        (Real.log x / x) ≤ ε

/-- For a prime `p ≡ 1 (mod l)` with `l` prime, some positive integer is not an `l`-th power
mod `p`: otherwise `u ↦ u ^ l` would be a bijection of the units, which have an element of
order `l`. -/
lemma exists_nonresidue (l p : ℕ) (hl : l.Prime) (hp : p.Prime) (h : p % l = 1) :
    {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ l = (a : ZMod p)}.Nonempty := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact l.Prime := ⟨hl⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
  have hall : ∀ a : ℕ, 0 < a → ∃ y : ZMod p, y ^ l = (a : ZMod p) := by
    intro a ha
    by_contra hcon
    exact hne a ⟨ha, hcon⟩
  have hdvd : l ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp (by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hl.one_lt])
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card l hdvd
  have hsurj : Function.Surjective (fun u : (ZMod p)ˣ ↦ u ^ l) := by
    intro u
    have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
    obtain ⟨y, hy⟩ := hall (u : ZMod p).val (ZMod.val_pos.mpr hu0)
    rw [ZMod.natCast_zmod_val] at hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hl.ne_zero] at hy
      exact hu0 hy.symm
    exact ⟨Units.mk0 y hy0, Units.ext (by simpa using hy)⟩
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have hg1 : g = 1 := hinj (by
    change g ^ l = 1 ^ l
    rw [one_pow, ← hg, pow_orderOf_eq_one])
  rw [hg1, orderOf_one] at hg
  exact hl.one_lt.ne hg

/-- If the prime `l` divides `k` then, for primes `p ≡ 1 (mod k)`, a non-`l`-th power is a
non-`k`-th power, so `n_k(p) ≤ n_l(p)`. -/
lemma least_le_of_dvd (k l p : ℕ) (hl : l.Prime) (hlk : l ∣ k) (hp : p.Prime)
    (h : p % k = 1) : p % l = 1 ∧ leastNonresidue k p ≤ leastNonresidue l p := by
  have hpl : p % l = 1 := by
    rw [← Nat.mod_mod_of_dvd p hlk, h, Nat.mod_eq_of_lt hl.one_lt]
  refine ⟨hpl, ?_⟩
  have hm : 0 < leastNonresidue l p ∧ ¬∃ y : ZMod p, y ^ l = (leastNonresidue l p : ZMod p) :=
    Nat.sInf_mem (exists_nonresidue l p hl hp hpl)
  refine Nat.sInf_le (s := {a : ℕ | 0 < a ∧ ¬∃ y : ZMod p, y ^ k = (a : ZMod p)}) ⟨hm.1, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨d, rfl⟩ := hlk
  exact hm.2 ⟨y ^ d, by rw [← pow_mul, mul_comm d l, hy]⟩

/-- The tail estimate for every `k ≥ 2`, from the prime case `l = minFac k`. -/
lemma tail_all (h2 : H2) (k : ℕ) (hk : 2 ≤ k) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
      Nat.nth Nat.Prime K ≤ leastNonresidue k p), (leastNonresidue k p : ℝ)) *
        (Real.log x / x) ≤ ε := by
  intro ε hε
  have hl : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
  have hlk : Nat.minFac k ∣ k := Nat.minFac_dvd k
  filter_upwards [h2 _ hl ε hε] with K hK
  filter_upwards [hK, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (Real.log_nonneg hx1.le) (by linarith))) hx
  have key : ∀ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
      Nat.nth Nat.Prime K ≤ leastNonresidue k p),
      p % Nat.minFac k = 1 ∧ leastNonresidue k p ≤ leastNonresidue (Nat.minFac k) p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact least_le_of_dvd k _ p hl hlk (Nat.prime_of_mem_primesBelow hp.1) hp.2.1
  calc (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
          Nat.nth Nat.Prime K ≤ leastNonresidue k p), (leastNonresidue k p : ℝ))
      ≤ ∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1 ∧
          Nat.nth Nat.Prime K ≤ leastNonresidue k p),
            (leastNonresidue (Nat.minFac k) p : ℝ) :=
        Finset.sum_le_sum fun p hp ↦ by exact_mod_cast (key p hp).2
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.cast_nonneg _)
        intro p hp
        have hk' := key p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hk'.1, hp.2.2.trans hk'.2⟩

theorem main : H1 → H2 → type_of% @Erdos980.erdos_980 := by
  classical
  intro h1 h2 k hk
  have hk0 : k ≠ 0 := by omega
  obtain ⟨δ, hδ0, hfreq⟩ := h1 k hk
  have htail := tail_all h2 k hk
  let q := Nat.nth Nat.Prime
  let a := fun i : ℕ ↦ (q i : ℝ) * δ i
  let w := fun x : ℝ ↦ Real.log x / x
  let A := fun x : ℝ ↦ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % k = 1)
  let B := fun i (x : ℝ) ↦ ((A x).filter (fun p ↦ leastNonresidue k p = q i)).card
  let T := fun K (x : ℝ) ↦
    ∑ p ∈ (A x).filter (fun p ↦ q K ≤ leastNonresidue k p), (leastNonresidue k p : ℝ)
  have hw : ∀ x : ℝ, 1 < x → 0 ≤ w x := fun x hx ↦
    div_nonneg (Real.log_nonneg hx.le) (by linarith)
  have hT : ∀ K x, 0 ≤ T K x := fun K x ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hb (i) : Tendsto (fun x ↦ (B i x : ℝ) * w x) atTop (𝓝 (δ i)) := by
    simpa only [B, A, w, q, Finset.filter_filter, least_eq_pattern k _ _ hk0] using hfreq i
  have ht (ε) (he : 0 < ε) : ∀ᶠ K in atTop, ∀ᶠ x in atTop, T K x * w x ≤ ε := by
    simpa only [T, A, q, w, Finset.filter_filter] using htail ε he
  have hδ (i) : 0 ≤ δ i := by
    refine ge_of_tendsto (hb i) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_nonneg (Nat.cast_nonneg _) (hw x hx)
  have ha (i) : 0 ≤ a i := mul_nonneg (Nat.cast_nonneg _) (hδ i)
  have splitSum (K) (x) : residueSum k x =
      (∑ i ∈ Finset.range K, (q i : ℝ) * B i x) + T K x := by
    change ∑ p ∈ A x, (leastNonresidue k p : ℝ) = _
    calc
      _ = ∑ p ∈ A x, ((∑ i ∈ Finset.range K,
        if leastNonresidue k p = q i then (q i : ℝ) else 0) +
        if q K ≤ leastNonresidue k p then (leastNonresidue k p : ℝ) else 0) :=
          Finset.sum_congr rfl fun p _ ↦ cutoff k K p hk0
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_filter]
          simp [B, mul_comm]
        · simp [T, Finset.sum_filter]
  have hbfin (K : ℕ) : Tendsto (fun x ↦
      (∑ i ∈ Finset.range K, (q i : ℝ) * B i x) * w x)
      atTop (𝓝 (∑ i ∈ Finset.range K, a i)) := by
    simp only [Finset.sum_mul, mul_assoc]
    apply tendsto_finsetSum
    intro i _
    exact (hb i).const_mul (q i : ℝ)
  -- the partial sums of `a` are bounded, by the tail estimate with `ε = 1`
  obtain ⟨K₀, hK₀⟩ := (ht 1 one_pos).exists
  have hbound (K : ℕ) : ∑ i ∈ Finset.range K, a i ≤ ∑ i ∈ Finset.range K₀, a i + 1 := by
    refine le_of_tendsto_of_tendsto (hbfin K) ((hbfin K₀).add_const 1) ?_
    filter_upwards [hK₀, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have e1 := splitSum K x
    have e2 := splitSum K₀ x
    have h3 : (∑ i ∈ Finset.range K, (q i : ℝ) * B i x) * w x ≤ residueSum k x * w x := by
      apply mul_le_mul_of_nonneg_right _ (hw x hx1)
      rw [e1]; linarith [hT K x]
    have h4 : residueSum k x * w x =
        (∑ i ∈ Finset.range K₀, (q i : ℝ) * B i x) * w x + T K₀ x * w x := by
      rw [e2, add_mul]
    change (∑ i ∈ Finset.range K, (q i : ℝ) * B i x) * w x ≤
      (∑ i ∈ Finset.range K₀, (q i : ℝ) * B i x) * w x + 1
    linarith
  have hsum : Summable a := summable_of_sum_range_le ha hbound
  have hC : 0 < ∑' i, a i :=
    hsum.tsum_pos ha 0 (mul_pos (by exact_mod_cast (Nat.prime_nth_prime 0).pos) hδ0)
  have hlim : Tendsto (fun x ↦ residueSum k x * w x) atTop (𝓝 (∑' i, a i)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨K, hK, htK⟩ :=
      ((Metric.tendsto_nhds.mp hsum.hasSum.tendsto_sum_nat _ he).and (ht _ he)).exists
    filter_upwards [Metric.tendsto_nhds.mp (hbfin K) _ he, htK, eventually_gt_atTop (1 : ℝ)]
      with x hx tx hxp
    have hnn : 0 ≤ T K x * w x := mul_nonneg (hT K x) (hw x hxp)
    rw [Real.dist_eq, abs_lt] at hK hx ⊢
    rw [splitSum K x, add_mul]
    constructor <;> linarith
  refine ⟨∑' i, a i, hC, ?_⟩
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hd := hlim.div_const (∑' i, a i)
  rw [div_self hC.ne'] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change (residueSum k x * (Real.log x / x)) / (∑' i, a i) =
    residueSum k x / ((∑' i, a i) * x / Real.log x)
  field_simp [hC.ne', (Real.log_pos hx).ne', show x ≠ 0 by linarith]

end OMA.R_Erdos980_erdos_980_R1
end OMAWrap_R1

-- === H2 (proofs/Erdos980.erdos_980.R1.H2.lean) ===
section OMAWrap_H2
/-!
# Reduction of Elliott's tail estimate to simultaneous l-th power residue bounds

For every prime `l`:
1. Elementary pointwise bound `n_l(p) * (n_l(p) - 1) < p`, hence `n_l(p) ≤ 2 √x`.
2. Existence of an order-`l` multiplicative character `χ_p : ZMod p → ℂ` for `p ≡ 1 (mod l)`.
3. Complex second-moment exceptional-set bound: at most `x^(1/3)` primes `p < ⌈x⌉` with
   `p ≡ 1 (mod l)` have `n_l(p) > (log x)^8`.
4. Layer decomposition reducing `OMA.R_Erdos980_erdos_980_R1.H2` to the uniform sieve upper bound
   `SievePatternBound l`.
-/

namespace Erdos980H2

open Erdos980 Finset Filter Asymptotics
open scoped Classical Topology BigOperators

/-- Uniform upper bound for simultaneous `l`-th power residue patterns through
logarithmically many prescribed primes. -/
def SievePatternBound (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ j₀ : ℕ, ∀ᶠ x : ℝ in atTop, ∀ j : ℕ, j₀ ≤ j →
    (2 : ℝ) ^ j ≤ (Real.log x) ^ 10 →
    (((Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
      ∀ i < j, ∃ y : ZMod p, y ^ l = (Nat.nth Nat.Prime i : ZMod p))).card : ℝ) *
      (Real.log x / x) ≤ C / (2 : ℝ) ^ j

section Pointwise

lemma smaller_lth_power {l p b : ℕ} (hl : l ≠ 0) (hb : b < leastNonresidue l p) :
    ∃ y : ZMod p, y ^ l = (b : ZMod p) := by
  by_cases h0 : b = 0
  · exact ⟨0, by simp [h0, hl]⟩
  by_contra h
  exact (not_le_of_gt hb) (Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ¬∃ y : ZMod p, y ^ l = (n : ZMod p)})
    ⟨Nat.pos_of_ne_zero h0, h⟩)

/-- Uniform elementary bound for any prime `l`: `n_l(p) * (n_l(p) - 1) < p`. -/
theorem pointwise_l {l p : ℕ} (hl : l.Prime) (hp : p.Prime) :
    let a := leastNonresidue l p
    a * (a - 1) < p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let a := leastNonresidue l p
  by_cases ha : a = 0
  · change a * (a - 1) < p; simp [ha, hp.pos]
  let S := {v : ℕ | 0 < v ∧ ¬∃ y : ZMod p, y ^ l = (v : ZMod p)}
  have non : S.Nonempty := by
    by_contra empty
    have hs := Set.not_nonempty_iff_eq_empty.mp empty
    exact ha (by change sInf S = 0; simp [hs])
  have haS : a ∈ S := Nat.sInf_mem non
  obtain ⟨apos, notPow⟩ := haS
  have ap : a < p := by
    have noMod : ¬∃ y : ZMod p, y ^ l = ((a % p : ℕ) : ZMod p) := by rwa [ZMod.natCast_mod]
    have nz : a % p ≠ 0 := fun h => noMod ⟨0, by simp [h, hl.ne_zero]⟩
    exact (Nat.sInf_le (s := S) ⟨Nat.pos_of_ne_zero nz, noMod⟩).trans_lt (Nat.mod_lt _ hp.pos)
  change a * (a - 1) < p
  by_contra! h
  let q := (p - 1) / a + 1
  have qa : q < a := by
    have divlt : (p - 1) / a < a - 1 := (Nat.div_lt_iff_lt_mul apos).mpr (by
      rw [Nat.mul_comm]; omega)
    dsimp [q]; omega
  have qp : 0 < q ∧ q < p := ⟨Nat.succ_pos _, qa.trans ap⟩
  let r := a * q - p
  have recomb : a * q = p + r ∧ r < a := by
    have er := Nat.mod_add_div (p - 1) a
    have rem := Nat.mod_lt (p - 1) apos
    have eq : a * q = a * ((p - 1) / a) + a := by dsimp [q]; ring
    dsimp [r]; omega
  obtain ⟨u, hu⟩ := smaller_lth_power hl.ne_zero qa
  obtain ⟨v, hv⟩ := smaller_lth_power hl.ne_zero recomb.2
  have qu : (q : ZMod p) ≠ 0 := by
    intro e
    have hz := (ZMod.natCast_eq_zero_iff _ _).mp e
    exact (not_le_of_gt qp.2) (Nat.le_of_dvd qp.1 hz)
  have prod : (a : ZMod p) * q = (r : ZMod p) := by
    have eq := congrArg (fun n : ℕ => (n : ZMod p)) recomb.1
    simpa using eq
  apply notPow
  exact ⟨v / u, by rw [div_pow, hv, hu, div_eq_iff qu, prod]⟩

theorem rootBound_l {l p : ℕ} (hl : l.Prime) (hp : p.Prime) {x : ℝ} (px : (p : ℝ) ≤ x) :
    (leastNonresidue l p : ℝ) ≤ 2 * Real.sqrt x := by
  let a := leastNonresidue l p
  have ht : a * (a - 1) < p := pointwise_l hl hp
  have hsq : a ^ 2 ≤ 4 * p := by
    cases h : a with
    | zero => simp
    | succ n =>
      rw [h, Nat.succ_sub_one] at ht
      nlinarith [hp.pos]
  have sqR : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hsq
  have sx := Real.sq_sqrt (show 0 ≤ x from (Nat.cast_nonneg p).trans px)
  change (a : ℝ) ≤ 2 * Real.sqrt x
  nlinarith [Real.sqrt_nonneg x, sq_nonneg ((a : ℝ) - 2 * Real.sqrt x)]

end Pointwise

section OrderLChar

/-- Existence of a nontrivial multiplicative character `ZMod p → ℂ` of order dividing `l`
for any primes `l, p` with `p % l = 1`. -/
lemma exists_order_l_char {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) :
    ∃ χ : MulChar (ZMod p) ℂ,
      (∀ x : ZMod p, χ (x ^ l) = if x = 0 then 0 else 1) ∧
      (∀ x : ZMod p, ‖χ x‖ ≤ 1) ∧
      (letI : NeZero p := ⟨hp.ne_zero⟩; ∑ x : ZMod p, χ x = 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have hl_dvd : l ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    exact (Nat.modEq_iff_dvd' hp.one_lt.le).mp
      (by rw [Nat.ModEq, hpl, Nat.mod_eq_of_lt hl.one_lt])
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord_g : orderOf g = Fintype.card (ZMod p)ˣ :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
  have hord_pos : 0 < orderOf g := by rw [hord_g]; exact Fintype.card_pos
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (l : ℂ))
  have hζ_ne0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ_norm : ‖ζ‖ = 1 := by
    dsimp [ζ]
    rw [show 2 * (Real.pi : ℂ) * Complex.I / (l : ℂ) = (((2 * Real.pi / (l : ℝ)) : ℝ) : ℂ) * Complex.I
      by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ l = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have : (l : ℂ) * (2 * Real.pi * Complex.I / (l : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [hl0]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_ne_one : ζ ≠ 1 := by
    dsimp [ζ]
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
    have hnl : (n : ℂ) * (l : ℂ) = 1 := by
      have h2 : (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (l : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * 1 := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (l : ℂ))
            = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (l : ℂ) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I / (l : ℂ)) * (l : ℂ) := by rw [← hn]
          _ = (2 * (Real.pi : ℂ) * Complex.I) * 1 := by field_simp [hl0]
      exact mul_left_cancel₀ h2piI h2
    have hnl_int : (n : ℤ) * (l : ℤ) = 1 := by exact_mod_cast hnl
    have hdvd : (l : ℤ) ∣ 1 := ⟨n, by linarith⟩
    have := Int.le_of_dvd one_pos hdvd
    have := hl.two_le
    omega
  have hζ_ord : ζ ^ orderOf g = 1 := by
    rw [hord_g]
    obtain ⟨m, hm⟩ := hl_dvd
    rw [hm, pow_mul, hζ_pow, one_pow]
  have hex_nat : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, g ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := hg u
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hnn : 0 ≤ z % (orderOf g : ℤ) := Int.emod_nonneg z (by omega)
    rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
    have hmod : g ^ (z % (orderOf g : ℤ)) = g ^ z := zpow_mod_orderOf g z
    rw [hmod]
    exact hz
  let idx : (ZMod p)ˣ → ℕ := fun u => Classical.choose (hex_nat u)
  have hidx_spec : ∀ u : (ZMod p)ˣ, g ^ idx u = u := fun u => Classical.choose_spec (hex_nat u)
  have hpow_eq : ∀ {a b : ℕ}, g ^ a = g ^ b → ζ ^ a = ζ ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have ha : ζ ^ a = ζ ^ (a % orderOf g) := by
      conv_lhs => rw [← Nat.div_add_mod a (orderOf g), pow_add, pow_mul, hζ_ord, one_pow, one_mul]
    have hb : ζ ^ b = ζ ^ (b % orderOf g) := by
      conv_lhs => rw [← Nat.div_add_mod b (orderOf g), pow_add, pow_mul, hζ_ord, one_pow, one_mul]
    rw [ha, hb, hmod]
  let φ : (ZMod p)ˣ →* ℂˣ :=
    { toFun := fun u => Units.mk0 (ζ ^ idx u) (pow_ne_zero _ hζ_ne0)
      map_one' := by
        apply Units.ext
        simpa using hpow_eq (hidx_spec 1 |>.trans (pow_zero g).symm)
      map_mul' := fun u v => by
        apply Units.ext
        have h := hpow_eq (show g ^ idx (u * v) = g ^ (idx u + idx v) by
          rw [pow_add, hidx_spec, hidx_spec, hidx_spec])
        simpa [pow_add] using h }
  let χ : MulChar (ZMod p) ℂ := MulChar.ofUnitHom φ
  have hχ_unit : ∀ u : (ZMod p)ˣ, χ (u : ZMod p) = ζ ^ idx u := fun u => by
    simp [χ, φ]
  have hχ_g : χ (g : ZMod p) = ζ := by
    rw [hχ_unit]
    simpa using hpow_eq (show g ^ idx g = g ^ 1 by rw [pow_one, hidx_spec])
  have hχ_zero : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · simp [hx, hl.ne_zero, hχ_zero]
    · simp only [hx, ↓reduceIte]
      let u : (ZMod p)ˣ := Units.mk0 x hx
      change χ ((u : ZMod p) ^ l) = 1
      rw [map_pow, hχ_unit, ← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
  · intro x
    by_cases hx : x = 0
    · simp [hx, hχ_zero]
    · let u : (ZMod p)ˣ := Units.mk0 x hx
      change ‖χ (u : ZMod p)‖ ≤ 1
      rw [hχ_unit, norm_pow, hζ_norm, one_pow]
  · have hshift : χ (g : ZMod p) * ∑ x : ZMod p, χ x = ∑ x : ZMod p, χ x := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (g : ZMod p) g.ne_zero) _ _ fun x => ?_
      simp [Equiv.mulLeft₀_apply]
    have hsub : (χ (g : ZMod p) - 1) * ∑ x : ZMod p, χ x = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    rcases mul_eq_zero.mp hsub with h | h
    · exact absurd (sub_eq_zero.mp h) (by rw [hχ_g]; exact hζ_ne_one)
    · exact h

noncomputable def chiL (l p : ℕ) : MulChar (ZMod p) ℂ :=
  if h : l.Prime ∧ p.Prime ∧ p % l = 1 then
    Classical.choose (exists_order_l_char h.1 h.2.1 h.2.2)
  else 1

lemma chiL_pow {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) (x : ZMod p) :
    chiL l p (x ^ l) = if x = 0 then 0 else 1 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  exact (Classical.choose_spec (exists_order_l_char hl hp hpl)).1 x

lemma chiL_norm_le_one {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) (x : ZMod p) :
    ‖chiL l p x‖ ≤ 1 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  exact (Classical.choose_spec (exists_order_l_char hl hp hpl)).2.1 x

lemma chiL_sum_zero {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1) [NeZero p] :
    ∑ x : ZMod p, chiL l p x = 0 := by
  have h : l.Prime ∧ p.Prime ∧ p % l = 1 := ⟨hl, hp, hpl⟩
  simp only [chiL, dif_pos h]
  simpa using (Classical.choose_spec (exists_order_l_char hl hp hpl)).2.2

end OrderLChar

section Exceptional

/-- Complex second-moment inequality: a finite family of bounded complex vectors cannot
all equal `1` on a large set `S ⊆ range N` if all pairwise correlations are at most `M`. -/
theorem moment_complex {α : Type*} [DecidableEq α] (P : Finset α) (S : Finset ℕ) (N : ℕ)
    (f : α → ℕ → ℂ) (M : ℝ) (hM : 0 ≤ M) (hS : S ⊆ range N)
    (h1 : ∀ p ∈ P, ∀ m ∈ S, f p m = 1)
    (hd : ∀ p ∈ P, ∑ m ∈ range N, ‖f p m‖ ^ 2 ≤ N)
    (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ‖∑ m ∈ range N, f p m * star (f q m)‖ ≤ M) :
    (S.card : ℝ) * (P.card : ℝ) ^ 2 ≤ (P.card : ℝ) * (N : ℝ) + (P.card : ℝ) ^ 2 * M := by
  let T (m : ℕ) : ℂ := ∑ p ∈ P, f p m
  have full : (∑ m ∈ S, ‖T m‖ ^ 2) = (S.card : ℝ) * (P.card : ℝ) ^ 2 := by
    have on (m) (hm : m ∈ S) : ‖T m‖ ^ 2 = (P.card : ℝ) ^ 2 := by
      have hTm : T m = (P.card : ℂ) := by
        simp [T, sum_congr rfl (fun p hp => h1 p hp m hm)]
      rw [hTm, Complex.norm_natCast]
    rw [sum_congr rfl on, sum_const, nsmul_eq_mul]
  have lb : (S.card : ℝ) * (P.card : ℝ) ^ 2 ≤ ∑ m ∈ range N, ‖T m‖ ^ 2 := by
    rw [← full]
    exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
  have norm_sq_eq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have expan : (∑ m ∈ range N, ‖T m‖ ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re := by
    calc (∑ m ∈ range N, ‖T m‖ ^ 2)
        = ∑ m ∈ range N, (T m * star (T m)).re := by
            refine sum_congr rfl fun m _ => norm_sq_eq (T m)
      _ = ∑ m ∈ range N, (∑ p ∈ P, ∑ q ∈ P, f p m * star (f q m)).re := by
            refine sum_congr rfl fun m _ => congrArg Complex.re ?_
            simp_rw [T, star_sum, sum_mul, mul_sum]
      _ = ∑ m ∈ range N, ∑ p ∈ P, ∑ q ∈ P, (f p m * star (f q m)).re := by
            refine sum_congr rfl fun m _ => by
              rw [Complex.re_sum]
              exact sum_congr rfl fun p _ => Complex.re_sum _ _
      _ = ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ range N, (f p m * star (f q m)).re := by
            rw [sum_comm]
            refine sum_congr rfl fun p _ => sum_comm
      _ = ∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re := by
            refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => (Complex.re_sum _ _).symm
  rw [expan] at lb
  have lineBound (p) (hp : p ∈ P) :
      (∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re) ≤ (N : ℝ) + (P.card : ℝ) * M := by
    have hdiag : (∑ m ∈ range N, f p m * star (f p m)).re ≤ (N : ℝ) := by
      have heq : (∑ m ∈ range N, f p m * star (f p m)).re = ∑ m ∈ range N, ‖f p m‖ ^ 2 := by
        rw [Complex.re_sum]
        refine sum_congr rfl fun m _ => (norm_sq_eq (f p m)).symm
      rw [heq]
      exact hd p hp
    have hoff : (∑ q ∈ P.erase p, (∑ m ∈ range N, f p m * star (f q m)).re) ≤ (P.card : ℝ) * M := by
      calc (∑ q ∈ P.erase p, (∑ m ∈ range N, f p m * star (f q m)).re)
          ≤ ∑ q ∈ P.erase p, M := sum_le_sum fun q hq =>
              (Complex.re_le_norm _).trans (hc p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm)
        _ = ((P.erase p).card : ℝ) * M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (P.card : ℝ) * M := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_le_card (erase_subset p P)) hM
    have ee := sum_erase_add (s := P) (fun q => (∑ m ∈ range N, f p m * star (f q m)).re) hp
    linarith
  have top : (∑ p ∈ P, ∑ q ∈ P, (∑ m ∈ range N, f p m * star (f q m)).re) ≤
      (P.card : ℝ) * ((N : ℝ) + (P.card : ℝ) * M) := by
    calc _ ≤ ∑ _p ∈ P, ((N : ℝ) + (P.card : ℝ) * M) := sum_le_sum lineBound
      _ = (P.card : ℝ) * ((N : ℝ) + (P.card : ℝ) * M) := by rw [sum_const, nsmul_eq_mul]
  nlinarith only [lb, top]

/-- A bounded, zero-average periodic complex sequence has partial sums bounded in norm by its period. -/
theorem interval_bound_complex (f : ℕ → ℂ) {L : ℕ} (hL : 0 < L)
    (per : Function.Periodic f L) (cancel : ∑ i ∈ range L, f i = 0)
    (hh : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ i ∈ range N, f i‖ ≤ (L : ℝ) := by
  have block (k : ℕ) : ∑ i ∈ range (k * L), f i = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih, zero_add]
      convert cancel using 2 with i
      rw [Nat.add_comm]
      exact (per.nat_mul k) i
  have decomp : N = (N / L) * L + N % L := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod N L).symm
  conv_lhs => rw [decomp, sum_range_add, block, zero_add]
  calc ‖∑ i ∈ range (N % L), f ((N / L) * L + i)‖
      ≤ ∑ i ∈ range (N % L), ‖f ((N / L) * L + i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (N % L), (1 : ℝ) := sum_le_sum fun i _ => hh _
    _ = ((N % L : ℕ) : ℝ) := by simp
    _ ≤ (L : ℝ) := by exact_mod_cast (Nat.mod_lt N hL).le

/-- Lifting a function on `ZMod L` to `range L` preserves its sum. -/
lemma sum_mod_complex {L : ℕ} [NeZero L] (g : ZMod L → ℂ) :
    ∑ i ∈ range L, g i = ∑ a : ZMod L, g a := by
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => g i)]
  have agree (i : Fin L) : (i.val : ZMod L) = ZMod.finEquiv L i := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    exact ZMod.natCast_zmod_val (ZMod.finEquiv (k + 1) i)
  simp_rw [agree]
  exact (ZMod.finEquiv L).toEquiv.sum_comp g

lemma correlation_complex {l p q : ℕ} (hl : l.Prime) (hp : p.Prime) (hq : q.Prime)
    (hpl : p % l = 1) (hql : q % l = 1) (hne : p ≠ q) (N : ℕ) :
    ‖∑ m ∈ range N, chiL l p (m : ZMod p) * star (chiL l q (m : ZMod q))‖ ≤ ((p * q : ℕ) : ℝ) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  let e := ZMod.chineseRemainder hcop
  let F (u : ZMod p × ZMod q) : ℂ := chiL l p u.1 * star (chiL l q u.2)
  let G (z : ZMod (p * q)) : ℂ := F (e z)
  have heq (m : ℕ) : chiL l p (m : ZMod p) * star (chiL l q (m : ZMod q)) = G (m : ZMod (p * q)) := by
    simp [G, F, e]
  have periodic : Function.Periodic (fun m : ℕ => G (m : ZMod (p * q))) (p * q) := by
    intro m
    simp only [Nat.cast_add, ZMod.natCast_self, add_zero]
  have cancel : ∑ m ∈ range (p * q), G (m : ZMod (p * q)) = 0 := by
    rw [sum_mod_complex, show (∑ z : ZMod (p * q), G z) = ∑ u : ZMod p × ZMod q, F u from
      e.toEquiv.sum_comp F]
    simp only [F, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, chiL_sum_zero hl hp hpl, zero_mul]
  simp_rw [heq]
  apply interval_bound_complex _ (Nat.mul_pos hp.pos hq.pos) periodic cancel _ N
  intro m
  rw [← heq, norm_mul, norm_star]
  exact mul_le_one₀ (chiL_norm_le_one hl hp hpl _) (norm_nonneg _) (chiL_norm_le_one hl hq hql _)

private def products (y k : ℕ) : Finset ℕ :=
  ((Nat.primesLE y).powersetCard k).image (fun t => ∏ q ∈ t, q)

lemma card_products (y k : ℕ) : (products y k).card = (Nat.primeCounting y).choose k := by
  have contains {s t : Finset ℕ} (ps : s ⊆ Nat.primesLE y) (pt : t ⊆ Nat.primesLE y)
      (he : (∏ q ∈ s, q) = ∏ q ∈ t, q) : s ⊆ t := by
    intro a ha
    have ap := (Nat.mem_primesLE.mp (ps ha)).2
    have hd := Finset.dvd_prod_of_mem (fun x : ℕ => x) ha
    rw [he] at hd
    obtain ⟨b, hb, hab⟩ := (ap.prime.dvd_finsetProd_iff id).mp hd
    have bp := (Nat.mem_primesLE.mp (pt hb)).2
    exact (Nat.prime_dvd_prime_iff_eq ap bp).mp hab ▸ hb
  unfold products
  rw [card_image_of_injOn, card_powersetCard, Nat.primesLE_card_eq_primeCounting]
  intro s hs t ht he
  exact Subset.antisymm (contains (mem_powersetCard.mp hs).1 (mem_powersetCard.mp ht).1 he)
    (contains (mem_powersetCard.mp ht).1 (mem_powersetCard.mp hs).1 he.symm)

lemma products_size (y k : ℕ) : products y k ⊆ range (y ^ k + 1) := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨hs, hk⟩ := mem_powersetCard.mp ht
  have h := t.prod_le_pow_card id y (fun q hq => (Nat.mem_primesLE.mp (hs hq)).1)
  simpa [hk] using h

lemma products_one_l {l y k p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p % l = 1)
    (hy : y < leastNonresidue l p) {m : ℕ} (hm : m ∈ products y k) :
    chiL l p (m : ZMod p) = 1 := by
  have cap := pointwise_l hl hp
  let a := leastNonresidue l p
  change a * (a - 1) < p at cap
  have yp : y < p := by
    by_cases ha : 2 ≤ a
    · have h := Nat.le_mul_of_pos_right a (show 0 < a - 1 by omega)
      omega
    · have := hp.two_le
      omega
  obtain ⟨t, ht, rfl⟩ := mem_image.mp hm
  obtain ⟨hs, _⟩ := mem_powersetCard.mp ht
  rw [Nat.cast_prod, map_prod]
  apply prod_eq_one
  intro q hq
  obtain ⟨hsmall, hprime⟩ := Nat.mem_primesLE.mp (hs hq)
  have hpos := hprime.pos
  have nz : (q : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff q p).mp hz
    have := Nat.le_of_dvd hpos hd
    omega
  obtain ⟨z, hz⟩ := smaller_lth_power hl.ne_zero (hsmall.trans_lt hy)
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl.ne_zero] at hz
    exact nz hz.symm
  rw [← hz, chiL_pow hl hp hpl z, if_neg hz0]

private lemma choose_lower {n k : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : (k : ℝ) * b + k ≤ n) : b ^ k ≤ (n.choose k : ℝ) := by
  have hk : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by nlinarith)
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k n)
  apply (le_div_iff₀ (show (0 : ℝ) < k.factorial by exact_mod_cast k.factorial_pos)).mpr
  have fac : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  calc
    b ^ k * (k.factorial : ℝ) ≤ b ^ k * (k : ℝ) ^ k := by gcongr
    _ = (b * k) ^ k := (mul_pow ..).symm
    _ ≤ _ := by
      gcongr
      rw [Nat.cast_sub (by omega : k ≤ n + 1)]
      push_cast
      linarith

private lemma many_primes {t lv : ℝ} (ht : 2 ≤ t) (hlv : 100 ≤ lv)
    (eq : Real.log t = lv) (htl : 1000 * lv ≤ t) :
    t ^ 8 / (32 * lv) ≤ (Nat.primeCounting ⌊t ^ 8⌋₊ : ℝ) := by
  have positive : 0 < t := by linarith
  have L : Real.log (t ^ 8) = 8 * lv := by rw [Real.log_pow, eq]; norm_num
  have t8 : t ≤ t ^ 8 := by simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 8))
  have logbound : Real.log (t ^ 8 + 2) ≤ 1 + 8 * lv := by
    calc
      _ ≤ Real.log (2 * t ^ 8) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + 8 * lv := by rw [Real.log_mul (by norm_num) (by positivity), L]
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have numerator : t ^ 8 / 4 ≤ (t ^ 8 - 1) * Real.log 2 - Real.log (t ^ 8 + 2) := by
    have := mul_nonneg (show 0 ≤ t ^ 8 - 1 by linarith)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])
    nlinarith
  have bound := Chebyshev.pi_ge' (show 1 < t ^ 8 by linarith)
  rw [L] at bound
  apply le_trans _ bound
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right numerator (show 0 ≤ 32 * lv by linarith)]

lemma smooth_numeric : ∀ᶠ x : ℝ in atTop, ∃ y k : ℕ,
    (y : ℝ) ≤ (Real.log x) ^ 8 ∧ ((y ^ k + 1 : ℕ) : ℝ) ≤ 2 * x ^ ((7 : ℝ) / 3) ∧
    4 * x ^ 2 ≤ ((Nat.primeCounting y).choose k : ℝ) := by
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
    (by norm_num : (0 : ℝ) < 1 / 1000)
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1000,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 100,
    Real.tendsto_log_atTop.eventually little, eventually_ge_atTop (2 : ℝ)] with x ht hlv small hx
  let t := Real.log x
  let lv := Real.log t
  change 1000 ≤ t at ht
  change 100 ≤ lv at hlv
  change ‖lv‖ ≤ 1 / 1000 * ‖t ^ (1 : ℝ)‖ at small
  rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith)] at small
  have htl : 1000 * lv ≤ t := by linarith
  have lt0 : 0 < lv := by linarith
  have tt0 : 0 < t := by linarith
  have xp : 0 < x := by linarith
  let y := ⌊t ^ 8⌋₊
  let k := ⌊7 * t / (24 * lv)⌋₊
  let b := t ^ 7 / 32
  have hku : (k : ℝ) * (24 * lv) ≤ 7 * t :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hkl : 7 * t < ((k : ℝ) + 1) * (24 * lv) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have price := many_primes (by linarith : 2 ≤ t) hlv (rfl : Real.log t = lv) htl
  change t ^ 8 / (32 * lv) ≤ (Nat.primeCounting y : ℝ) at price
  have t7 : 32 ≤ t ^ 7 := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 7)
    simp only [pow_one] at this
    linarith
  have hchoice : b ^ k ≤ ((Nat.primeCounting y).choose k : ℝ) := by
    apply choose_lower (by dsimp [b]; positivity)
    apply le_trans _ price
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [b]
    have a := mul_le_mul_of_nonneg_right hku (show 0 ≤ t ^ 7 by positivity)
    have c := mul_nonneg (show 0 ≤ (k : ℝ) * lv by positivity) (show 0 ≤ t ^ 7 - 32 by linarith)
    nlinarith only [a, c, show 0 ≤ t ^ 8 by positivity]
  have lbLog : (139 / 20 : ℝ) * lv ≤ Real.log b := by
    have log32 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    rw [show Real.log b = 7 * lv - Real.log 32 by
      dsimp [b, lv]; rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]; norm_num, log32]
    linarith [Real.log_two_lt_d9]
  have lo : 4 * x ^ 2 ≤ b ^ k := by
    apply (Real.log_le_log_iff (by positivity) (by dsimp [b]; positivity)).mp
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
    have log4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [log4]
    change 2 * Real.log 2 + 2 * t ≤ (k : ℝ) * Real.log b
    nlinarith only [hkl, htl, ht, Real.log_two_lt_d9,
      mul_le_mul_of_nonneg_left lbLog (show 0 ≤ (k : ℝ) by positivity)]
  have yupper : (y : ℝ) ≤ t ^ 8 := Nat.floor_le (by positivity)
  refine ⟨y, k, yupper, ?_, lo.trans hchoice⟩
  have size : (t ^ 8) ^ k ≤ x ^ ((7 : ℝ) / 3) := by
    rw [Real.rpow_def_of_pos xp]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    change (k : ℝ) * (8 * lv) ≤ t * (7 / 3)
    linarith
  have one : 1 ≤ x ^ ((7 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  push_cast
  have le' := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ y) yupper k
  linarith

/-- For every prime `l`, at most `x^(1/3)` primes `p < ⌈x⌉` with `p % l = 1` have
`leastNonresidue l p > (log x)^8`. -/
theorem exceptional_l {l : ℕ} (hl : l.Prime) :
    ∀ᶠ x : ℝ in atTop,
      (((Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
        (Real.log x) ^ 8 < (leastNonresidue l p : ℝ))).card : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
  classical
  filter_upwards [smooth_numeric, eventually_ge_atTop (1 : ℝ)] with x hs hx
  obtain ⟨y, k, hy, hN, hB⟩ := hs
  let P := (Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
      (Real.log x) ^ 8 < (leastNonresidue l p : ℝ))
  change (P.card : ℝ) ≤ _
  have props (p) (hp : p ∈ P) : p.Prime ∧ p % l = 1 ∧ (p : ℝ) ≤ x ∧ y < leastNonresidue l p := by
    obtain ⟨hpr, hmod, hlt⟩ := mem_filter.mp hp
    obtain ⟨hpx, prime⟩ := Nat.mem_primesBelow.mp hpr
    exact ⟨prime, hmod, (Nat.lt_ceil.mp hpx).le, by exact_mod_cast hy.trans_lt hlt⟩
  let N := y ^ k + 1
  have aux := moment_complex P (products y k) N (fun p m => chiL l p (m : ZMod p))
    (x ^ 2) (sq_nonneg x) (products_size y k)
    (fun p hp m hm => products_one_l hl (props p hp).1 (props p hp).2.1 (props p hp).2.2.2 hm)
    (fun p hp => by
      have h := sum_le_sum (s := range N) (g := fun _ => (1 : ℝ)) fun m _ =>
        show ‖chiL l p (m : ZMod p)‖ ^ 2 ≤ 1 by
          have h1 := chiL_norm_le_one hl (props p hp).1 (props p hp).2.1 (m : ZMod p)
          nlinarith [norm_nonneg (chiL l p (m : ZMod p))]
      simpa using h)
    (fun p hp q hq hne => by
      have prod := correlation_complex hl (props p hp).1 (props q hq).1
        (props p hp).2.1 (props q hq).2.1 hne N
      have hle : ((p * q : ℕ) : ℝ) ≤ x ^ 2 := by
        rw [Nat.cast_mul, sq]
        gcongr
        · exact (props p hp).2.2.1
        · exact (props q hq).2.2.1
      exact prod.trans hle)
  rw [card_products] at aux
  have xp : 0 < x := by linarith
  have er : x ^ ((7 : ℝ) / 3) = x ^ 2 * x ^ ((1 : ℝ) / 3) := by
    rw [show (7 : ℝ) / 3 = 2 + (1 : ℝ) / 3 by norm_num, Real.rpow_add xp, Real.rpow_two]
  rw [er] at hN
  by_contra! bad
  have pos := Real.rpow_pos_of_pos xp ((1 : ℝ) / 3)
  have pp : (0 : ℝ) < P.card := lt_trans pos bad
  have impossible := mul_pos (mul_pos (sq_pos_of_pos xp) pp) (sub_pos.mpr bad)
  dsimp [N] at aux
  nlinarith only [aux, mul_le_mul_of_nonneg_right hB (sq_nonneg (P.card : ℝ)),
    mul_le_mul_of_nonneg_left hN pp.le, impossible, mul_nonneg (sq_nonneg x) (sq_nonneg (P.card : ℝ))]

end Exceptional

section Reduction

/-- Elementary Chebyshev bound: eventually `Nat.nth Nat.Prime j ≤ j ^ 2`. -/
lemma nth_prime_le_sq_eventually : ∀ᶠ j : ℕ in atTop, Nat.nth Nat.Prime j ≤ j ^ 2 := by
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 16)
  have hev : ∀ᶠ j : ℕ in atTop, 100 ≤ j ∧
      ‖Real.log ((j : ℝ) ^ 2)‖ ≤ (1 / 16 : ℝ) * ‖((j : ℝ) ^ 2) ^ ((1 : ℝ) / 2)‖ := by
    refine (eventually_ge_atTop 100).and ?_
    have hsq : Tendsto (fun j : ℕ => (j : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hsq.eventually hlog
  filter_upwards [hev] with j ⟨hj100n, hlj⟩
  have hj100 : (100 : ℝ) ≤ j := by exact_mod_cast hj100n
  have hj1 : (1 : ℝ) < (j : ℝ) ^ 2 := by nlinarith
  have hsqrt : ((j : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = (j : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  rw [hsqrt, Real.norm_of_nonneg (Real.log_nonneg hj1.le),
    Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ j)] at hlj
  have hpi := Chebyshev.pi_ge' hj1
  have hlog2 : Real.log ((j : ℝ) ^ 2 + 2) ≤ Real.log ((j : ℝ) ^ 2) + 1 := by
    calc Real.log ((j : ℝ) ^ 2 + 2)
        ≤ Real.log (2 * (j : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = Real.log 2 + Real.log ((j : ℝ) ^ 2) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ Real.log ((j : ℝ) ^ 2) + 1 := by linarith [Real.log_two_lt_d9]
  have hnum : (j : ℝ) ^ 2 / 4 ≤ ((j : ℝ) ^ 2 - 1) * Real.log 2 - Real.log ((j : ℝ) ^ 2 + 2) := by
    have := mul_nonneg (show 0 ≤ (j : ℝ) ^ 2 - 1 by nlinarith)
      (show 0 ≤ Real.log 2 - 1 / 2 by linarith [Real.log_two_gt_d9])
    nlinarith
  have hlog_pos : 0 < Real.log ((j : ℝ) ^ 2) := Real.log_pos hj1
  have hgt : (j : ℝ) < (Nat.primeCounting (j ^ 2) : ℝ) := by
    have hfl : ⌊(j : ℝ) ^ 2⌋₊ = j ^ 2 := by
      have : ((j ^ 2 : ℕ) : ℝ) = (j : ℝ) ^ 2 := by push_cast; rfl
      rw [← this, Nat.floor_natCast]
    rw [hfl] at hpi
    have h1 : (j : ℝ) < (j : ℝ) ^ 2 / 4 / Real.log ((j : ℝ) ^ 2) := by
      rw [lt_div_iff₀ hlog_pos]
      nlinarith
    have h2 : (j : ℝ) ^ 2 / 4 / Real.log ((j : ℝ) ^ 2) ≤ (Nat.primeCounting (j ^ 2) : ℝ) :=
      le_trans (div_le_div_of_nonneg_right hnum hlog_pos.le) hpi
    linarith
  have hcard : j < Nat.primeCounting (j ^ 2) := by exact_mod_cast hgt
  rw [Nat.primeCounting, Nat.primeCounting'] at hcard
  by_contra! hlt
  have hle : Nat.count Nat.Prime (j ^ 2 + 1) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.count_monotone Nat.Prime (by omega)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hle
  omega

/-- Sum the middle layers and keep the two exceptional pieces unweighted. -/
private theorem weights (T : Finset ℕ) (v : ℕ → ℕ) {K J : ℕ} (hK : 1 ≤ K)
    (hKJ : K ≤ J) (starts : ∀ p ∈ T, K ^ 2 ≤ v p) {w C L B : ℝ}
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (point : ∀ p ∈ T, (v p : ℝ) ≤ B)
    (count : ∀ j ∈ Icc K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * w ≤ C / (2 : ℝ) ^ j) :
    (∑ p ∈ T, (v p : ℝ)) * w ≤ 22 * C * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) +
      L * (C / (2 : ℝ) ^ J) + B * ((T.filter fun p => L < (v p : ℝ)).card : ℝ) * w := by
  classical
  let F (j : ℕ) : ℝ := (2 * (j : ℝ) ^ 2 + 8 * j + 12) / 2 ^ j
  have telescopes (j : ℕ) : ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j = F j - F (j + 1) := by
    simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp; ring
  have sumF : ∑ j ∈ Ico K J, ((j : ℝ) + 1) ^ 2 / (2 : ℝ) ^ j = F K - F J := by
    clear count
    induction J, hKJ using Nat.le_induction with
    | base => simp
    | succ t ht ih => rw [sum_Ico_succ_top ht, ih, telescopes]; ring
  have FK : F K ≤ 22 * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) := by
    have kR : 1 ≤ (K : ℝ) := by exact_mod_cast hK
    dsimp [F]
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr kR) (show 0 ≤ (K : ℝ) by positivity),
      sq_nonneg ((K : ℝ) - 1)]
  let layer (j p : ℕ) : ℝ := if j ^ 2 ≤ v p then ((j : ℝ) + 1) ^ 2 else 0
  let mid (p : ℕ) : ℝ := if J ^ 2 ≤ v p then L else 0
  let far (p : ℕ) : ℝ := if L < (v p : ℝ) then B else 0
  have cost (p) (hp : p ∈ T) : (v p : ℝ) ≤ (∑ j ∈ Ico K J, layer j p) + mid p + far p := by
    have nonneg (j : ℕ) : 0 ≤ layer j p := by dsimp [layer]; split <;> positivity
    have hs := sum_nonneg (s := Ico K J) (fun j _ => nonneg j)
    have hm : 0 ≤ mid p := by dsimp [mid]; split <;> positivity
    have hf : 0 ≤ far p := by dsimp [far]; split <;> positivity
    by_cases big : L < (v p : ℝ)
    · rw [show far p = B from if_pos big]; linarith [point p hp]
    by_cases last : J ^ 2 ≤ v p
    · rw [show mid p = L from if_pos last]; linarith
    let j := Nat.sqrt (v p)
    have low : j ^ 2 ≤ v p := Nat.sqrt_le' _
    have high : v p < (j + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have jmin : K ≤ j := by
      by_contra! h
      have fromStart := starts p hp
      have := Nat.pow_le_pow_left (show j + 1 ≤ K by omega) 2
      omega
    have jmax : j < J := by
      by_contra! h; exact last ((Nat.pow_le_pow_left h 2).trans low)
    have hj : layer j p ≤ ∑ l ∈ Ico K J, layer l p :=
      single_le_sum (f := fun l => layer l p) (fun l _ => nonneg l) (mem_Ico.mpr ⟨jmin, jmax⟩)
    rw [show layer j p = ((j : ℝ) + 1) ^ 2 from if_pos low] at hj
    have vR : (v p : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by exact_mod_cast high.le
    linarith
  have indicator (pred : ℕ → Prop) [DecidablePred pred] (z : ℝ) :
      (∑ p ∈ T, if pred p then z else 0) = ((T.filter pred).card : ℝ) * z := by
    rw [← sum_filter]; simp
  have avg : (∑ p ∈ T, (v p : ℝ)) * w ≤
      (∑ j ∈ Ico K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2) * w +
      (((T.filter fun p => J ^ 2 ≤ v p).card : ℝ) * L) * w +
      (((T.filter fun p => L < (v p : ℝ)).card : ℝ) * B) * w := by
    have h := mul_le_mul_of_nonneg_right (sum_le_sum cost) hw
    simp only [sum_add_distrib, add_mul] at h
    rw [sum_comm (s := T) (t := Ico K J)] at h
    simpa only [layer, mid, far, indicator] using h
  have layers : (∑ j ∈ Ico K J,
      ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2) * w
      ≤ 22 * C * ((K : ℝ) ^ 2 / (2 : ℝ) ^ K) := by
    rw [sum_mul]
    calc (∑ j ∈ Ico K J, ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * ((j : ℝ) + 1) ^ 2 * w)
        ≤ ∑ j ∈ Ico K J, C * (((j : ℝ) + 1) ^ 2 / 2 ^ j) := sum_le_sum <| by
            intro j hj
            have h := count j (mem_Icc.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.le⟩)
            convert mul_le_mul_of_nonneg_right h (sq_nonneg ((j : ℝ) + 1)) using 1 <;> ring
      _ = C * (F K - F J) := by rw [← Finset.mul_sum, sumF]
      _ ≤ C * (22 * ((K : ℝ) ^ 2 / 2 ^ K)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        have : 0 ≤ F J := by dsimp [F]; positivity
        linarith
      _ = _ := by ring
  have middle := mul_le_mul_of_nonneg_left (count J (mem_Icc.mpr ⟨hKJ, le_rfl⟩)) hL
  linarith only [avg, layers, middle]

/-- Reduction of `OMA.R_Erdos980_erdos_980_R1.H2` for a prime `l` to `SievePatternBound l`. -/
theorem tail_of_sieve_pattern_bound {l : ℕ} (hl : l.Prime) (hsieve : SievePatternBound l) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ p % l = 1 ∧
        Nat.nth Nat.Prime K ≤ leastNonresidue l p), (leastNonresidue l p : ℝ)) *
          (Real.log x / x) ≤ ε := by
  classical
  obtain ⟨C, hC, j₀, sieve⟩ := hsieve
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp nth_prime_le_sq_eventually
  have exceptional := exceptional_l hl
  intro ε hε
  have vanish : Tendsto (fun j : ℕ => 22 * C * ((j : ℝ) ^ 2 / (2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : 1 < (2 : ℝ))).const_mul (22 * C)
  obtain ⟨K, hK₀, hK⟩ := ((eventually_ge_atTop (max (max j₀ J₁) 1)).and
    (vanish.eventually_lt_const (by linarith : 0 < ε / 3))).exists
  filter_upwards [eventually_ge_atTop (K ^ 2)] with k hk
  have high : ∀ᶠ x : ℝ in atTop,
      2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * (Real.log x / x) ≤ ε / 3 := by
    have little := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 6)).bound
      (by positivity : 0 < ε / 6)
    filter_upwards [little, eventually_gt_atTop (1 : ℝ)] with x hlx hx
    have xp : 0 < x := by linarith
    change ‖Real.log x‖ ≤ ε / 6 * ‖x ^ ((1 : ℝ) / 6)‖ at hlx
    rw [Real.norm_of_nonneg (Real.log_nonneg hx.le),
      Real.norm_of_nonneg (Real.rpow_nonneg xp.le _)] at hlx
    have mult : Real.sqrt x * x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6) = x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add xp, ← Real.rpow_add xp]
      norm_num
    rw [← mul_div_assoc, div_le_iff₀ xp]
    calc 2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * Real.log x
        ≤ 2 * Real.sqrt x * x ^ ((1 : ℝ) / 3) * (ε / 6 * x ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hlx (by positivity)
      _ = ε / 3 * x := by
        calc _ = ε / 3 * (Real.sqrt x * x ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 6)) := by ring
             _ = _ := by rw [mult]
  filter_upwards [sieve, exceptional, high, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max ((2 : ℝ) ^ K) (6 * C / ε + 1))]
    with x hs he hh hx hlog
  let L := Real.log x
  let w := L / x
  have xp : 0 < x := by linarith
  have lp : 0 < L := Real.log_pos hx
  have hw : 0 ≤ w := div_nonneg lp.le xp.le
  have lK : (2 : ℝ) ^ K ≤ L := (le_max_left ..).trans hlog
  have lC : 6 * C / ε + 1 ≤ L := (le_max_right ..).trans hlog
  have l1 : 1 ≤ L := (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ))).trans lK
  have Lten : L ≤ L ^ 10 := by
    simpa only [pow_one] using (pow_le_pow_right₀ l1 (by decide : 1 ≤ 10))
  obtain ⟨J, jlo, jhi⟩ := exists_nat_pow_near (l1.trans Lten) (by norm_num : 1 < (2 : ℝ))
  have KJ : K ≤ J := by
    by_contra! h
    have h' := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) (show J + 1 ≤ K by omega)
    linarith only [h', lK, Lten, jhi]
  have mid : L ^ 8 * (C / (2 : ℝ) ^ J) ≤ ε / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    rw [pow_succ (2 : ℝ) J] at jhi
    have lc : 6 * C ≤ ε * L := by
      have := (div_le_iff₀ hε).mp (show 6 * C / ε ≤ L by linarith); linarith
    have lc' : 6 * C ≤ ε * L ^ 2 :=
      lc.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L - 1)]) hε.le)
    have z := mul_le_mul_of_nonneg_right lc' (show 0 ≤ L ^ 8 by positivity)
    have z' := mul_le_mul_of_nonneg_left jhi.le hε.le
    nlinarith only [z, z']
  let T := (Nat.primesBelow ⌈x⌉₊).filter fun p => p % l = 1 ∧ Nat.nth Nat.Prime k ≤ leastNonresidue l p
  let v := leastNonresidue l
  have starts (p) (hp : p ∈ T) : K ^ 2 ≤ v p := by
    have monotone := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    exact hk.trans ((monotone.id_le k).trans (mem_filter.mp hp).2.2)
  have point (p) (hp : p ∈ T) : (v p : ℝ) ≤ 2 * Real.sqrt x := by
    have mem := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact rootBound_l hl mem.2 (Nat.lt_ceil.mp mem.1).le
  have count (j) (hj : j ∈ Icc K J) :
      ((T.filter fun p => j ^ 2 ≤ v p).card : ℝ) * w ≤ C / (2 : ℝ) ^ j := by
    obtain ⟨hjk, hjJ⟩ := mem_Icc.mp hj
    have hj0 : j₀ ≤ j := le_trans (le_trans (le_max_left j₀ J₁) (le_max_left _ 1)) (hK₀.trans hjk)
    have hj1 : J₁ ≤ j := le_trans (le_trans (le_max_right j₀ J₁) (le_max_left _ 1)) (hK₀.trans hjk)
    have hpat := hs j hj0 ((pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ)) hjJ).trans jlo)
    apply le_trans _ hpat
    apply mul_le_mul_of_nonneg_right _ hw
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨ht, hv⟩ := mem_filter.mp hp
    obtain ⟨hprime, hmod, _⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨hprime, hmod, fun i hi => smaller_lth_power hl.ne_zero ?_⟩
    have lt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hi
    exact lt.trans_le ((hJ₁ j hj1).trans hv)
  have exSize : ((T.filter fun p => L ^ 8 < (v p : ℝ)).card : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    apply le_trans _ he
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨ht, hv⟩ := mem_filter.mp hp
    obtain ⟨hprime, hmod, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hprime, hmod, hv⟩
  have hK1 : 1 ≤ K := le_trans (le_max_right _ 1) hK₀
  have est := weights T v hK1 KJ starts hw hC.le
    (show 0 ≤ L ^ 8 by positivity) (show 0 ≤ 2 * Real.sqrt x by positivity) point count
  have large : 2 * Real.sqrt x * ((T.filter fun p => L ^ 8 < (v p : ℝ)).card : ℝ) * w ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left exSize (by positivity)) hw).trans hh
  change (∑ p ∈ T, (v p : ℝ)) * w ≤ ε
  linarith only [est, hK, mid, large]

end Reduction

end Erdos980H2

/-
# Multidimensional Large Sieve and Montgomery's Arithmetic Large Sieve

Completely elementary, integral-free proof of the `d`-dimensional large sieve for
`δ`-well-separated points in `(ℝ/ℤ)^d` using a product of 1D trapezoidal Fejér-type kernels,
followed by `d`-dimensional Farey separation and Montgomery's arithmetic large sieve on `ℤ^d`.
-/

namespace Erdos980LS

open Finset Complex
open scoped BigOperators

/-- Additive character `e(x) = exp(2πi x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  simp only [e, Complex.ofReal_neg, mul_neg]
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat, Complex.conj_ofReal, Complex.conj_I]

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  simp only [e, Complex.ofReal_intCast]
  have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [this, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp only [e]
  have : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma e_int_mul (n : ℤ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simp only [e, Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [← Complex.exp_int_mul]
  congr 1; ring

lemma e_nat_mul (n : ℕ) (x : ℝ) : e ((n : ℝ) * x) = (e x) ^ n := by
  simpa using e_int_mul (n : ℤ) x

/-- Distance to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma dist1_le (x : ℝ) (k : ℤ) : dist1 x ≤ |x - k| := round_le x k

lemma dist1_le_half (x : ℝ) : dist1 x ≤ 1 / 2 := abs_sub_round x

lemma dist1_neg (x : ℝ) : dist1 (-x) = dist1 x := by
  apply le_antisymm
  · calc dist1 (-x) ≤ |-x - (-round x : ℤ)| := dist1_le (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = dist1 x := abs_neg _
  · calc dist1 x ≤ |x - (-round (-x) : ℤ)| := dist1_le x (-round (-x))
      _ = |-((-x) - round (-x))| := by push_cast; ring_nf
      _ = dist1 (-x) := abs_neg _

lemma dist1_sub_comm (x y : ℝ) : dist1 (x - y) = dist1 (y - x) := by
  rw [← dist1_neg, neg_sub]

lemma dist1_add_int (x : ℝ) (k : ℤ) : dist1 (x + k) = dist1 x := by
  apply le_antisymm
  · calc dist1 (x + k) ≤ |x + k - (round x + k : ℤ)| := dist1_le (x + k) (round x + k)
      _ = dist1 x := by push_cast; simp [dist1, sub_eq_add_neg]
  · calc dist1 x ≤ |x - (round (x + k) - k : ℤ)| := dist1_le x (round (x + k) - k)
      _ = dist1 (x + k) := by push_cast; unfold dist1; congr 1; ring

lemma four_dist1_le_norm_e_sub_one (x : ℝ) : 4 * dist1 x ≤ ‖e x - 1‖ := by
  set y : ℝ := x - round x
  have hy_half : |y| ≤ 1 / 2 := abs_sub_round x
  have he : e x = e y := by
    have : x = y + round x := by dsimp [y]; ring
    rw [this, e_add_int]
  rw [he]
  have hfac : e y - 1 = e (y / 2) * (e (y / 2) - e (-(y / 2))) := by
    rw [mul_sub, ← e_add, ← e_add]
    have h1 : y / 2 + y / 2 = y := by ring
    have h2 : y / 2 + -(y / 2) = 0 := by ring
    rw [h1, h2, e_zero]
  have hsin : e (y / 2) - e (-(y / 2)) = 2 * Complex.I * Real.sin (Real.pi * y) := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((y / 2 : ℝ) : ℂ) =
        ((Real.pi * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((-(y / 2) : ℝ) : ℂ) =
        -(((Real.pi * y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    simp only [e, h1, h2]
    rw [Complex.exp_neg, Complex.exp_mul_I]
    have hs : Complex.sin ((Real.pi * y : ℝ) : ℂ) = ((Real.sin (Real.pi * y) : ℝ) : ℂ) :=
      (Complex.ofReal_sin _).symm
    have hcs : (Complex.cos ((Real.pi * y : ℝ) : ℂ) + Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I) *
        (Complex.cos ((Real.pi * y : ℝ) : ℂ) - Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I) = 1 := by
      have : (Complex.cos ((Real.pi * y : ℝ) : ℂ)) ^ 2 + (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 = 1 :=
        Complex.cos_sq_add_sin_sq _
      linear_combination this - (Complex.sin ((Real.pi * y : ℝ) : ℂ)) ^ 2 * Complex.I_sq
    have hinv2 : (Complex.cos ((Real.pi * y : ℝ) : ℂ) + Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I)⁻¹ =
        Complex.cos ((Real.pi * y : ℝ) : ℂ) - Complex.sin ((Real.pi * y : ℝ) : ℂ) * Complex.I :=
      inv_eq_of_mul_eq_one_right hcs
    rw [hinv2, hs]; ring
  rw [hfac, norm_mul, norm_e, one_mul, hsin, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpy : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hpi]
    have := mul_le_mul_of_nonneg_left hy_half hpi.le
    linarith
  have hsin_lb : 2 * |y| ≤ |Real.sin (Real.pi * y)| := by
    have h1 := Real.mul_le_sin (abs_nonneg (Real.pi * y)) hpy
    rw [abs_mul, abs_of_pos hpi] at h1
    have h2 : 2 / Real.pi * (Real.pi * |y|) = 2 * |y| := by field_simp [hpi.ne']
    rw [h2] at h1
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h1 ⊢
      exact h1.trans (le_abs_self _)
    · rw [abs_of_nonpos hy] at h1 ⊢
      have hneg : Real.sin (Real.pi * (-y)) = -Real.sin (Real.pi * y) := by
        rw [mul_neg, Real.sin_neg]
      rw [hneg] at h1
      exact h1.trans (neg_le_abs _)
  change 4 * |y| ≤ 2 * |Real.sin (Real.pi * y)|
  linarith

lemma norm_sum_e_Ico_le (a : ℤ) (L : ℕ) (x : ℝ) (hx : 0 < dist1 x) :
    ‖∑ k ∈ Ico a (a + L), e ((k : ℝ) * x)‖ ≤ 1 / (2 * dist1 x) := by
  have hshift : ∑ k ∈ Ico a (a + L), e ((k : ℝ) * x) =
      e ((a : ℝ) * x) * ∑ j ∈ range L, (e x) ^ j := by
    rw [mul_sum]
    refine Finset.sum_bij (fun k _ => (k - a).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_Ico] at hk; rw [mem_range]; omega
    · intro k1 hk1 k2 hk2 h
      rw [mem_Ico] at hk1 hk2; omega
    · intro j hj
      rw [mem_range] at hj
      exact ⟨a + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [mem_Ico] at hk
      rw [← e_nat_mul, ← e_add]
      congr 1
      have hsub : ((k - a).toNat : ℝ) = (k : ℝ) - (a : ℝ) := by
        have : ((k - a).toNat : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hsub]; ring
  rw [hshift, norm_mul, norm_e, one_mul]
  have hne : e x ≠ 1 := by
    intro h1
    have h4 := four_dist1_le_norm_e_sub_one x
    rw [h1, sub_self, norm_zero] at h4
    linarith
  rw [geom_sum_eq hne, norm_div]
  have hnum : ‖(e x) ^ L - 1‖ ≤ 2 := by
    calc ‖(e x) ^ L - 1‖ ≤ ‖(e x) ^ L‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e, one_pow, norm_one]; norm_num
  have hden : 4 * dist1 x ≤ ‖e x - 1‖ := four_dist1_le_norm_e_sub_one x
  have hden_pos : 0 < 4 * dist1 x := by positivity
  calc ‖(e x) ^ L - 1‖ / ‖e x - 1‖
      ≤ 2 / (4 * dist1 x) := div_le_div₀ (by positivity) hnum hden_pos hden
    _ = 1 / (2 * dist1 x) := by field_simp [hx.ne']; ring

/-- 1D trapezoidal Fejér-type weight on `ℤ`, equal to `1` on `Ico M (M + N)` and supported on
`Ico (M - H) (M + N + H)`. -/
noncomputable def trapWeight (M : ℤ) (N H : ℕ) (n : ℤ) : ℝ :=
  (((range H).filter (fun h : ℕ => M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ))).card : ℝ) /
    (H : ℝ)

lemma trapWeight_nonneg (M : ℤ) (N H : ℕ) (n : ℤ) : 0 ≤ trapWeight M N H n := by
  unfold trapWeight; positivity

lemma trapWeight_eq_one {M : ℤ} {N H : ℕ} (hH : 0 < H) {n : ℤ} (hn : n ∈ Ico M (M + N)) :
    trapWeight M N H n = 1 := by
  rw [mem_Ico] at hn
  unfold trapWeight
  have hfil : (range H).filter (fun h : ℕ => M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ)) =
      range H := by
    rw [filter_eq_self]
    intro h hh
    rw [mem_range] at hh
    omega
  rw [hfil, card_range, div_self (Nat.cast_ne_zero.mpr hH.ne')]

lemma trapWeight_fourier (M : ℤ) (N H : ℕ) (_hH : 0 < H) (θ : ℝ) :
    ∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ) =
      ((H : ℂ)⁻¹) * (∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)) *
        (∑ h ∈ range H, e (-((h : ℝ) * θ))) := by
  have hcast : ∀ n : ℤ, (trapWeight M N H n : ℂ) =
      ((H : ℂ)⁻¹) * ∑ h ∈ range H,
        if M ≤ n + (h : ℤ) ∧ n + (h : ℤ) < M + (N : ℤ) + (H : ℤ) then (1 : ℂ) else 0 := by
    intro n
    simp only [trapWeight, div_eq_inv_mul, sum_boole]
    push_cast; rfl
  simp_rw [hcast, mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp_rw [mul_sum]
  rw [sum_comm (s := Ico M (M + (N + H : ℕ)))]
  refine sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  rw [← sum_filter]
  refine Finset.sum_bij (fun n _ => n + (h : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_filter] at hn
    rw [mem_Ico]; push_cast; omega
  · intro n1 _ n2 _ he; omega
  · intro a ha
    rw [mem_Ico] at ha; push_cast at ha
    refine ⟨a - (h : ℤ), mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
  · intro n _
    rw [← e_add]
    congr 1; push_cast; ring

lemma norm_trapWeight_fourier_triv (M : ℤ) (N H : ℕ) (hH : 0 < H) (θ : ℝ) :
    ‖∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ)‖ ≤
      (N : ℝ) + (H : ℝ) := by
  rw [trapWeight_fourier M N H hH θ, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ ≤ ((N + H : ℕ) : ℝ) := by
    calc ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖
        ≤ ∑ _a ∈ Ico M (M + (N + H : ℕ)), (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun a _ => by rw [norm_e])
      _ = ((N + H : ℕ) : ℝ) := by
          simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ico, add_sub_cancel_left,
            Int.toNat_natCast]
  have h2 : ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖ ≤ (H : ℝ) := by
    calc ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
        ≤ ∑ _h ∈ range H, (1 : ℝ) :=
          (norm_sum_le _ _).trans (sum_le_sum fun h _ => by rw [norm_e])
      _ = (H : ℝ) := by simp
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc (H : ℝ)⁻¹ * ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ *
        ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
      ≤ (H : ℝ)⁻¹ * ((N + H : ℕ) : ℝ) * (H : ℝ) := by gcongr
    _ = (N : ℝ) + (H : ℝ) := by push_cast; field_simp [hHpos.ne']

lemma norm_trapWeight_fourier_le (M : ℤ) (N H : ℕ) (hH : 0 < H) (θ : ℝ) (hθ : 0 < dist1 θ) :
    ‖∑ n ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H n : ℂ) * e ((n : ℝ) * θ)‖ ≤
      1 / (4 * (H : ℝ) * dist1 θ ^ 2) := by
  rw [trapWeight_fourier M N H hH θ, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 := norm_sum_e_Ico_le M (N + H) θ hθ
  have h2 : ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖ ≤ 1 / (2 * dist1 θ) := by
    have heq : ∑ h ∈ range H, e (-((h : ℝ) * θ)) = ∑ k ∈ Ico (0 : ℤ) (0 + H), e ((k : ℝ) * (-θ)) := by
      refine Finset.sum_bij (fun h _ => (h : ℤ)) ?_ ?_ ?_ ?_
      · intro h hh; rw [mem_range] at hh; rw [mem_Ico]; omega
      · intro h1 _ h2 _ he; exact_mod_cast he
      · intro k hk; rw [mem_Ico] at hk; exact ⟨k.toNat, mem_range.mpr (by omega), by omega⟩
      · intro h _; congr 1; push_cast; ring
    rw [heq]
    have := norm_sum_e_Ico_le 0 H (-θ) (by rwa [dist1_neg])
    rwa [dist1_neg] at this
  have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  calc (H : ℝ)⁻¹ * ‖∑ a ∈ Ico M (M + (N + H : ℕ)), e ((a : ℝ) * θ)‖ *
        ‖∑ h ∈ range H, e (-((h : ℝ) * θ))‖
      ≤ (H : ℝ)⁻¹ * (1 / (2 * dist1 θ)) * (1 / (2 * dist1 θ)) := by gcongr
    _ = 1 / (4 * (H : ℝ) * dist1 θ ^ 2) := by field_simp [hHpos.ne', hθ.ne']; ring

lemma sum_inv_sq_Icc_le (H : ℕ) : ∑ m ∈ Icc 1 H, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  induction H with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have hk1 : 1 ≤ k := by omega
      have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ t ht iht =>
          rw [show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp)]
          have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
          have hstep : 1 / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
            push_cast
            rw [div_sub_div _ _ ht0.ne' (by positivity)]
            have : (1 : ℝ) * (t + 1) - t * 1 = 1 := by ring
            rw [this]
            gcongr
            nlinarith
          linarith
      have := htel (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

/-- Box of integer vectors in `ℤ^d`. -/
noncomputable def intBox (d : ℕ) (M : ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Ico M (M + N))

/-- Dual `d`-dimensional large sieve inequality for `δ`-separated points in `(ℝ/ℤ)^d`. -/
theorem dual_large_sieve_nd {d : ℕ} {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (x : ι → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∃ i : Fin d, δ ≤ dist1 (x r i - x r' i))
    (M : ℤ) (N : ℕ) (b : ι → ℂ) :
    ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
  let H : ℕ := ⌈1 / δ⌉₊
  have hH_ge : 1 / δ ≤ (H : ℝ) := Nat.le_ceil _
  have hH_pos : 0 < H := by
    have : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH_ge
    exact_mod_cast this
  have hH_le : (H : ℝ) ≤ 2 / δ := by
    have hlt : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / δ by positivity)
    have h1 : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ).mpr hδ1
    have h2 : 2 / δ = 1 / δ + 1 / δ := by ring
    linarith
  let B : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)))
  let W : (Fin d → ℤ) → ℝ := fun n => ∏ i : Fin d, trapWeight M N H (n i)
  have hW_nn (n) : 0 ≤ W n := prod_nonneg fun i _ => trapWeight_nonneg M N H (n i)
  have hsub : intBox d M N ⊆ B := by
    intro n hn
    rw [intBox, Fintype.mem_piFinset] at hn
    rw [Fintype.mem_piFinset]
    intro i
    have hi := mem_Ico.mp (hn i)
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  have hstep1 : ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 := by
    calc ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        = ∑ n ∈ intBox d M N, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 := by
          refine sum_congr rfl fun n hn => ?_
          rw [intBox, Fintype.mem_piFinset] at hn
          have hW1 : W n = 1 := prod_eq_one fun i _ => trapWeight_eq_one hH_pos (hn i)
          rw [hW1, one_mul]
      _ ≤ ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => mul_nonneg (hW_nn n) (sq_nonneg _)
  let K1 (θ : ℝ) : ℂ :=
    ∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)), (trapWeight M N H k : ℂ) * e ((k : ℝ) * θ)
  let K (θ : Fin d → ℝ) : ℂ := ∏ i : Fin d, K1 (θ i)
  have hK_eq (θ : Fin d → ℝ) :
      ∑ n ∈ B, (W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * θ i) = K θ := by
    dsimp [K, K1, B, W]
    rw [← Finset.sum_prod_piFinset]
    refine sum_congr rfl fun n _ => ?_
    have heprod : e (∑ i : Fin d, (n i : ℝ) * θ i) = ∏ i : Fin d, e ((n i : ℝ) * θ i) := by
      simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
    rw [heprod, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  have hnorm_sq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hexpan : ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 =
      (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re := by
    have hinner : ∀ n ∈ B,
        (W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
          star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i))) =
        ∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * ((W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i))) := by
      intro n _
      rw [star_sum, sum_mul]
      simp_rw [mul_sum]
      refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
      rw [star_mul', ← e_neg]
      have hmul : e (∑ i : Fin d, (n i : ℝ) * x r i) * e (-(∑ i : Fin d, (n i : ℝ) * x r' i)) =
          e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i)) := by
        rw [← e_add]
        congr 1
        rw [← sub_eq_add_neg, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring
      calc (W n : ℂ) * (b r * e (∑ i : Fin d, (n i : ℝ) * x r i) *
            (star (b r') * e (-(∑ i : Fin d, (n i : ℝ) * x r' i))))
          = b r * star (b r') * ((W n : ℂ) * (e (∑ i : Fin d, (n i : ℝ) * x r i) *
            e (-(∑ i : Fin d, (n i : ℝ) * x r' i)))) := by ring
        _ = _ := by rw [hmul]
    calc ∑ n ∈ B, W n * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        = ∑ n ∈ B, ((W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
            star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)))).re := by
          refine sum_congr rfl fun n _ => ?_
          rw [Complex.re_ofReal_mul, ← hnorm_sq]
      _ = (∑ n ∈ B, (W n : ℂ) * ((∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)) *
            star (∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)))).re := (Complex.re_sum _ _).symm
      _ = (∑ n ∈ B, ∑ r ∈ R, ∑ r' ∈ R,
            b r * star (b r') * ((W n : ℂ) * e (∑ i : Fin d, (n i : ℝ) * (x r i - x r' i)))).re := by
          congr 1; exact sum_congr rfl hinner
      _ = (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re := by
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun r' _ => ?_
          rw [← mul_sum, hK_eq]
  -- Row-sum bound for `K`
  have hrow (r : ι) (hr : r ∈ R) :
      ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖ ≤ (2 * (N : ℝ) + 6 / δ) ^ d := by
    let u : ι → Fin d → ℝ := fun r' i => (x r i - x r' i) - round (x r i - x r' i)
    let m : ι → Fin d → ℕ := fun r' i => ⌊|u r' i| / δ⌋₊
    let s : ι → Fin d → Bool := fun r' i => decide (0 ≤ u r' i)
    let Φ : ι → (Fin d → ℕ) × (Fin d → Bool) := fun r' => (m r', s r')
    have hinj : Set.InjOn Φ (R : Set ι) := by
      intro r1 hr1 r2 hr2 heq
      by_contra hne
      obtain ⟨i, hi⟩ := hsep r1 hr1 r2 hr2 hne
      have hm : m r1 i = m r2 i := congrFun (congrArg Prod.fst heq) i
      have hs : s r1 i = s r2 i := congrFun (congrArg Prod.snd heq) i
      have h1_lo : (m r1 i : ℝ) * δ ≤ |u r1 i| :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
      have h1_hi : |u r1 i| < ((m r1 i : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      have h2_lo : (m r2 i : ℝ) * δ ≤ |u r2 i| :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
      have h2_hi : |u r2 i| < ((m r2 i : ℝ) + 1) * δ :=
        (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
      rw [← hm] at h2_lo h2_hi
      have hdiff_lt : |u r1 i - u r2 i| < δ := by
        by_cases hpos : 0 ≤ u r1 i
        · have hpos2 : 0 ≤ u r2 i := by
            have : s r2 i = true := by rw [← hs]; simp [s, hpos]
            simpa [s] using this
          rw [abs_of_nonneg hpos] at h1_lo h1_hi
          rw [abs_of_nonneg hpos2] at h2_lo h2_hi
          rw [abs_lt]; constructor <;> linarith
        · have hneg1 : u r1 i < 0 := not_le.mp hpos
          have hneg2 : u r2 i < 0 := by
            have : s r2 i = false := by rw [← hs]; simp [s, hpos]
            exact not_le.mp (by simpa [s] using this)
          rw [abs_of_neg hneg1] at h1_lo h1_hi
          rw [abs_of_neg hneg2] at h2_lo h2_hi
          rw [abs_lt]; constructor <;> linarith
      have hdist_le : dist1 (x r1 i - x r2 i) ≤ |u r1 i - u r2 i| := by
        have hrel : x r1 i - x r2 i = (u r2 i - u r1 i) +
            ((round (x r i - x r2 i) - round (x r i - x r1 i) : ℤ) : ℝ) := by
          dsimp [u]; push_cast; ring
        rw [hrel, dist1_add_int]
        calc dist1 (u r2 i - u r1 i) ≤ |(u r2 i - u r1 i) - (0 : ℤ)| := dist1_le _ 0
          _ = |u r1 i - u r2 i| := by simp [abs_sub_comm]
      linarith
    let bf : ℕ → ℝ := fun k => if k = 0 then (N : ℝ) + (H : ℝ) else (H : ℝ) / (4 * (k : ℝ) ^ 2)
    have hbf_nn (k : ℕ) : 0 ≤ bf k := by dsimp [bf]; split_ifs <;> positivity
    have hK_le (r' : ι) : ‖K (fun i => x r i - x r' i)‖ ≤ ∏ i : Fin d, bf (m r' i) := by
      dsimp [K]
      rw [norm_prod]
      refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
      by_cases hm0 : m r' i = 0
      · simp only [bf, hm0, ↓reduceIte]
        exact norm_trapWeight_fourier_triv M N H hH_pos _
      · simp only [bf, hm0, ↓reduceIte]
        have hm_pos : (1 : ℝ) ≤ (m r' i : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hm0)
        have hdist_ge : (m r' i : ℝ) * δ ≤ dist1 (x r i - x r' i) := by
          have := (le_div_iff₀ hδ).mp (Nat.floor_le (show 0 ≤ |u r' i| / δ by positivity))
          simpa [dist1, u] using this
        have hdist_pos : 0 < dist1 (x r i - x r' i) := lt_of_lt_of_le (by positivity) hdist_ge
        have h1 := norm_trapWeight_fourier_le M N H hH_pos (x r i - x r' i) hdist_pos
        have hH_inv : (m r' i : ℝ) / (H : ℝ) ≤ dist1 (x r i - x r' i) := by
          have : (m r' i : ℝ) / (H : ℝ) ≤ (m r' i : ℝ) * δ := by
            rw [div_le_iff₀ (Nat.cast_pos.mpr hH_pos)]
            calc (m r' i : ℝ) = (m r' i : ℝ) * (δ * (1 / δ)) := by field_simp [hδ.ne']
              _ ≤ (m r' i : ℝ) * (δ * (H : ℝ)) := by gcongr
              _ = (m r' i : ℝ) * δ * (H : ℝ) := by ring
          exact this.trans hdist_ge
        calc ‖K1 (x r i - x r' i)‖
            ≤ 1 / (4 * (H : ℝ) * dist1 (x r i - x r' i) ^ 2) := h1
          _ ≤ 1 / (4 * (H : ℝ) * ((m r' i : ℝ) / (H : ℝ)) ^ 2) := by
              gcongr
          _ = (H : ℝ) / (4 * (m r' i : ℝ) ^ 2) := by
              have hHp : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH_pos.ne'
              have hmp : (m r' i : ℝ) ≠ 0 := by linarith
              field_simp [hHp, hmp]
    let Mset : Finset (Fin d → ℕ) := Fintype.piFinset (fun _ : Fin d => range (H + 1))
    have hΦ_mem : ∀ r' ∈ R, Φ r' ∈ Mset ×ˢ (univ : Finset (Fin d → Bool)) := by
      intro r' _
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr ?_, mem_univ _⟩
      have hle : |u r' i| / δ ≤ (H : ℝ) := by
        have hhalf : |u r' i| ≤ 1 / 2 := abs_sub_round _
        calc |u r' i| / δ ≤ (1 / 2) / δ := by gcongr
          _ ≤ 1 / δ := by gcongr; norm_num
          _ ≤ (H : ℝ) := hH_ge
      have hfl : m r' i ≤ H := Nat.floor_le_of_le hle
      dsimp [Φ]; omega
    calc ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖
        ≤ ∑ r' ∈ R, ∏ i : Fin d, bf (m r' i) := sum_le_sum fun r' _ => hK_le r'
      _ = ∑ p ∈ R.image Φ, ∏ i : Fin d, bf (p.1 i) := by
          rw [sum_image hinj]
      _ ≤ ∑ p ∈ Mset ×ˢ (univ : Finset (Fin d → Bool)), ∏ i : Fin d, bf (p.1 i) :=
          sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hΦ_mem) fun p _ _ =>
            prod_nonneg fun i _ => hbf_nn _
      _ = (univ : Finset (Fin d → Bool)).card * ∑ f ∈ Mset, ∏ i : Fin d, bf (f i) := by
          rw [sum_product_right]
          simp [sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ d * (∑ k ∈ range (H + 1), bf k) ^ d := by
          rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]
          congr 1
          dsimp [Mset]
          exact (Finset.sum_pow' (range (H + 1)) bf d).symm
      _ = (2 * ∑ k ∈ range (H + 1), bf k) ^ d := (mul_pow _ _ _).symm
      _ ≤ (2 * (N : ℝ) + 6 / δ) ^ d := by
          apply pow_le_pow_left₀ (by positivity)
          have hsum_bf : ∑ k ∈ range (H + 1), bf k ≤ (N : ℝ) + 3 / δ := by
            have hsplit : range (H + 1) = insert 0 (Icc 1 H) := by
              ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
            rw [hsplit, sum_insert (by simp)]
            have h0 : bf 0 = (N : ℝ) + (H : ℝ) := by simp [bf]
            have hrest : ∑ k ∈ Icc 1 H, bf k = ((H : ℝ) / 4) * ∑ k ∈ Icc 1 H, (1 : ℝ) / (k : ℝ) ^ 2 := by
              rw [mul_sum]
              refine sum_congr rfl fun k hk => ?_
              have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
              simp only [bf, hk0, ↓reduceIte]; ring
            rw [h0, hrest]
            have h2 := sum_inv_sq_Icc_le H
            have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
            have h3 : (3 : ℝ) / δ = 3 / 2 * (2 / δ) := by ring
            nlinarith [hH_le, h2, hHnn, h3]
          have h6 : 2 * ((N : ℝ) + 3 / δ) = 2 * (N : ℝ) + 6 / δ := by ring
          linarith
  -- Schur test
  have hschur : (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
    calc (∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)).re
        ≤ ‖∑ r ∈ R, ∑ r' ∈ R, b r * star (b r') * K (fun i => x r i - x r' i)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, ‖b r‖ * ‖b r'‖ * ‖K (fun i => x r i - x r' i)‖ := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans
            (sum_le_sum fun r' _ => ?_))
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ ∑ r ∈ R, ∑ r' ∈ R, ((‖b r‖ ^ 2 + ‖b r'‖ ^ 2) / 2) * ‖K (fun i => x r i - x r' i)‖ := by
          refine sum_le_sum fun r _ => sum_le_sum fun r' _ => ?_
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          nlinarith [sq_nonneg (‖b r‖ - ‖b r'‖)]
      _ = (1 / 2 : ℝ) * (∑ r ∈ R, ‖b r‖ ^ 2 * ∑ r' ∈ R, ‖K (fun i => x r i - x r' i)‖) +
          (1 / 2 : ℝ) * (∑ r' ∈ R, ‖b r'‖ ^ 2 * ∑ r ∈ R, ‖K (fun i => x r i - x r' i)‖) := by
          have hsplit : ∀ r r', ((‖b r‖ ^ 2 + ‖b r'‖ ^ 2) / 2) * ‖K (fun i => x r i - x r' i)‖ =
              (1 / 2 : ℝ) * (‖b r‖ ^ 2 * ‖K (fun i => x r i - x r' i)‖) +
              (1 / 2 : ℝ) * (‖b r'‖ ^ 2 * ‖K (fun i => x r i - x r' i)‖) := fun r r' => by ring
          simp_rw [hsplit, sum_add_distrib, ← mul_sum]
          congr 1
          rw [sum_comm]
          congr 1; refine sum_congr rfl fun r' _ => by rw [← mul_sum]
      _ ≤ (1 / 2 : ℝ) * (∑ r ∈ R, ‖b r‖ ^ 2 * (2 * (N : ℝ) + 6 / δ) ^ d) +
          (1 / 2 : ℝ) * (∑ r' ∈ R, ‖b r'‖ ^ 2 * (2 * (N : ℝ) + 6 / δ) ^ d) := by
          gcongr with r hr r' hr'
          · exact hrow r hr
          · have hsym : ∀ r ∈ R, ‖K (fun i => x r i - x r' i)‖ = ‖K (fun i => x r' i - x r i)‖ := by
              intro r _
              dsimp [K, K1]
              rw [norm_prod, norm_prod]
              refine prod_congr rfl fun i _ => ?_
              have hconj : star (∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)),
                  (trapWeight M N H k : ℂ) * e ((k : ℝ) * (x r i - x r' i))) =
                  ∑ k ∈ Ico (M - (H : ℤ)) (M + (N : ℤ) + (H : ℤ)),
                  (trapWeight M N H k : ℂ) * e ((k : ℝ) * (x r' i - x r i)) := by
                rw [star_sum]
                refine sum_congr rfl fun k _ => ?_
                rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, ← e_neg]
                congr 2; ring
              rw [← hconj, norm_star]
            rw [sum_congr rfl hsym]
            exact hrow r' hr'
      _ = (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 := by
          rw [← sum_mul]; ring
  linarith [hstep1, hexpan, hschur]

/-- Primal `d`-dimensional large sieve inequality via duality. -/
theorem large_sieve_points_nd {d : ℕ} {ι : Type*} [DecidableEq ι]
    (R : Finset ι) (x : ι → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → ∃ i : Fin d, δ ≤ dist1 (x r i - x r' i))
    (M : ℤ) (N : ℕ) (F : Finset (Fin d → ℤ)) (hF : F ⊆ intBox d M N) (c : (Fin d → ℤ) → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  let S : ι → ℂ := fun r => ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x r i)
  let b : ι → ℂ := fun r => star (S r)
  have hLHS : ∑ r ∈ R, ‖S r‖ ^ 2 =
      (∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)).re := by
    have heq : ∑ r ∈ R, S r * b r =
        ∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i) := by
      simp_rw [S, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun r _ => by ring
    rw [← heq, Complex.re_sum]
    refine sum_congr rfl fun r _ => ?_
    dsimp [b]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hCS : (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2 ≤
      (∑ n ∈ F, ‖c n‖ ^ 2) * (∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2) := by
    have h1 : ∑ r ∈ R, ‖S r‖ ^ 2 ≤
        ∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ := by
      rw [hLHS]
      calc (∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)).re
          ≤ ‖∑ n ∈ F, c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ :=
            Complex.re_le_norm _
        _ ≤ ∑ n ∈ F, ‖c n * ∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ := by
            refine sum_congr rfl fun n _ => norm_mul _ _
    have hnn : 0 ≤ ∑ r ∈ R, ‖S r‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2
        ≤ (∑ n ∈ F, ‖c n‖ * ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖) ^ 2 :=
          pow_le_pow_left₀ hnn h1 2
      _ ≤ (∑ n ∈ F, ‖c n‖ ^ 2) *
          (∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2) :=
          sum_mul_sq_le_sq_mul_sq F _ _
  have hdual : ∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2 := by
    calc ∑ n ∈ F, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2
        ≤ ∑ n ∈ intBox d M N, ‖∑ r ∈ R, b r * e (∑ i : Fin d, (n i : ℝ) * x r i)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => sq_nonneg _
      _ ≤ (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖b r‖ ^ 2 :=
          dual_large_sieve_nd R x δ hδ hδ1 hsep M N b
      _ = (2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2 := by
          congr 1; refine sum_congr rfl fun r _ => by simp [b]
  by_cases hZ : ∑ r ∈ R, ‖S r‖ ^ 2 = 0
  · rw [hZ]; positivity
  · have hZpos : 0 < ∑ r ∈ R, ‖S r‖ ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hZ)
    have hprod : (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2 ≤
        ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2) * (∑ r ∈ R, ‖S r‖ ^ 2) := by
      calc (∑ r ∈ R, ‖S r‖ ^ 2) ^ 2
          ≤ (∑ n ∈ F, ‖c n‖ ^ 2) * ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ r ∈ R, ‖S r‖ ^ 2) :=
            hCS.trans (mul_le_mul_of_nonneg_left hdual (sum_nonneg fun _ _ => sq_nonneg _))
        _ = ((2 * (N : ℝ) + 6 / δ) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2) * (∑ r ∈ R, ‖S r‖ ^ 2) := by ring
    nlinarith

/-- Primitive `d`-dimensional residue vectors mod `q`: `a ∈ [0, q)^d` with `gcd(q, a_0, ..., a_{d-1}) = 1`. -/
def Und (d q : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset (fun _ : Fin d => range q)).filter (fun a => q.Coprime (univ.gcd a))

lemma farey_sep_nd {d Q q q' : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q) (hq' : 1 ≤ q') (hq'Q : q' ≤ Q)
    {a a' : Fin d → ℕ} (ha : a ∈ Und d q) (ha' : a' ∈ Und d q')
    (hne : (q, a) ≠ (q', a')) :
    ∃ i : Fin d, 1 / (Q : ℝ) ^ 2 ≤ dist1 ((a i : ℝ) / q - (a' i : ℝ) / q') := by
  have ha_lt : ∀ i, a i < q := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)
  have ha'_lt : ∀ i, a' i < q' := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha').1 i)
  have hcop : q.Coprime (univ.gcd a) := (mem_filter.mp ha).2
  have hcop' : q'.Coprime (univ.gcd a') := (mem_filter.mp ha').2
  by_contra! hall
  have heq_rat : ∀ i : Fin d, a i * q' = a' i * q := by
    intro i
    by_contra hne_i
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq'_pos : (0 : ℝ) < q' := by exact_mod_cast (by omega : 0 < q')
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
    have hlt1 : |(a i : ℝ) / q - (a' i : ℝ) / q'| < 1 := by
      have h1 : (0 : ℝ) ≤ (a i : ℝ) / q := by positivity
      have h2 : (a i : ℝ) / q < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast ha_lt i)
      have h3 : (0 : ℝ) ≤ (a' i : ℝ) / q' := by positivity
      have h4 : (a' i : ℝ) / q' < 1 := (div_lt_one hq'_pos).mpr (by exact_mod_cast ha'_lt i)
      rw [abs_lt]; constructor <;> linarith
    have hdist_ge : 1 / ((q : ℝ) * q') ≤ dist1 ((a i : ℝ) / q - (a' i : ℝ) / q') := by
      set k : ℤ := round ((a i : ℝ) / q - (a' i : ℝ) / q')
      change 1 / ((q : ℝ) * q') ≤ |(a i : ℝ) / q - (a' i : ℝ) / q' - (k : ℝ)|
      have hnum_ne : ((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q') ≠ 0 := by
        intro h0
        have hdiff_int : (a i : ℝ) / q - (a' i : ℝ) / q' = (k : ℝ) := by
          have h0R : (a i : ℝ) * q' - (a' i : ℝ) * q - (k : ℝ) * q * q' = 0 := by exact_mod_cast h0
          field_simp [hq_pos.ne', hq'_pos.ne']
          linarith
        rw [hdiff_int] at hlt1
        have hk0 : k = 0 := by
          have : |(k : ℝ)| < 1 := hlt1
          have : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := abs_lt.mp this
          have : -(1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
          omega
        rw [hk0, zero_mul, zero_mul, sub_zero, sub_eq_zero] at h0
        exact hne_i (by exact_mod_cast h0)
      have hnum_ge : (1 : ℝ) ≤ |((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q' : ℤ)| := by
        exact_mod_cast Int.one_le_abs hnum_ne
      have heq_f : |(a i : ℝ) / q - (a' i : ℝ) / q' - (k : ℝ)| =
          |((a i : ℤ) * q' - (a' i : ℤ) * q - k * (q : ℤ) * q' : ℤ)| / ((q : ℝ) * q') := by
        rw [Int.cast_abs, ← abs_of_pos (mul_pos hq_pos hq'_pos), ← abs_div]
        congr 1; push_cast; field_simp [hq_pos.ne', hq'_pos.ne']
      rw [heq_f]
      exact div_le_div_of_nonneg_right hnum_ge (by positivity)
    have hQ2 : 1 / (Q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') := by
      rw [sq]
      gcongr
    linarith [hall i]
  have hdvd1 : q ∣ q' := by
    have hd : q ∣ univ.gcd (fun i => a i * q') :=
      Finset.dvd_gcd fun i _ => ⟨a' i, by rw [heq_rat i, mul_comm]⟩
    have hmul : univ.gcd (fun i => a i * q') = univ.gcd a * q' := by
      rw [Finset.gcd_mul_right]; simp
    rw [hmul] at hd
    exact hcop.dvd_of_dvd_mul_left hd
  have hdvd2 : q' ∣ q := by
    have hd : q' ∣ univ.gcd (fun i => a' i * q) :=
      Finset.dvd_gcd fun i _ => ⟨a i, by rw [← heq_rat i, mul_comm]⟩
    have hmul : univ.gcd (fun i => a' i * q) = univ.gcd a' * q := by
      rw [Finset.gcd_mul_right]; simp
    rw [hmul] at hd
    exact hcop'.dvd_of_dvd_mul_left hd
  have hqq' : q = q' := Nat.dvd_antisymm hdvd1 hdvd2
  have haa' : a = a' := by
    ext i
    have hi := heq_rat i
    rw [hqq'] at hi
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q') hi
  exact hne (Prod.ext hqq' haa')

/-- `d`-dimensional Farey large sieve inequality. -/
theorem large_sieve_farey_nd {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ)
    (F : Finset (Fin d → ℤ)) (hF : F ⊆ intBox d M N) (c : (Fin d → ℤ) → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 ≤
      (2 * (N : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  let R : Finset (ℕ × (Fin d → ℕ)) := (Icc 1 Q).sigma (fun q => Und d q)
    |>.map ⟨fun p => (p.1, p.2), fun p1 p2 h => by
      cases p1; cases p2; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have hδ : 0 < 1 / (Q : ℝ) ^ 2 := by positivity
  have hδ1 : 1 / (Q : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' →
      ∃ i : Fin d, 1 / (Q : ℝ) ^ 2 ≤ dist1 ((r.2 i : ℝ) / r.1 - (r'.2 i : ℝ) / r'.1) := by
    intro r hr r' hr' hne
    obtain ⟨⟨q, a⟩, hqa, rfl⟩ := mem_map.mp hr
    obtain ⟨⟨q', a'⟩, hqa', rfl⟩ := mem_map.mp hr'
    rw [mem_sigma, mem_Icc] at hqa hqa'
    exact farey_sep_nd hqa.1.1 hqa.1.2 hqa'.1.1 hqa'.1.2 hqa.2 hqa'.2 hne
  have hls := large_sieve_points_nd R (fun r i => (r.2 i : ℝ) / r.1) (1 / (Q : ℝ) ^ 2) hδ hδ1
    hsep M N F hF c
  have hsum_eq : ∑ r ∈ R, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((r.2 i : ℝ) / r.1))‖ ^ 2 =
      ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
    dsimp [R]
    rw [sum_map, sum_sigma]
    rfl
  rw [hsum_eq] at hls
  have h6 : 6 / (1 / (Q : ℝ) ^ 2) = 6 * (Q : ℝ) ^ 2 := by field_simp [hQ_pos.ne']
  rwa [h6] at hls

section MontgomeryND

lemma sum_e_orth_1d (p : ℕ) (b b' : ℕ) (hb : b < p) (hb' : b' < p) :
    ∑ a ∈ range p, e (((b : ℝ) - b') * a / p) = if b = b' then (p : ℂ) else 0 := by
  by_cases hbb' : b = b'
  · subst hbb'
    simp [e_zero]
  · simp only [hbb', ↓reduceIte]
    have hp : 0 < p := by omega
    have hmul : ∀ a : ℕ, e (((b : ℝ) - b') * a / p) = (e (((b : ℝ) - b') / p)) ^ a := fun a => by
      rw [← e_nat_mul]; congr 1; ring
    simp_rw [hmul]
    have hne : e (((b : ℝ) - b') / p) ≠ 1 := by
      intro h1
      have h4 := four_dist1_le_norm_e_sub_one (((b : ℝ) - b') / p)
      rw [h1, sub_self, norm_zero] at h4
      have h0 : dist1 (((b : ℝ) - b') / p) = 0 := le_antisymm (by linarith) (dist1_nonneg _)
      have hlt : |((b : ℝ) - b') / p| < 1 := by
        have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
        have hbR : (b : ℝ) < p := by exact_mod_cast hb
        have hb'R : (b' : ℝ) < p := by exact_mod_cast hb'
        have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        have hb'0 : (0 : ℝ) ≤ b' := Nat.cast_nonneg b'
        rw [abs_div, abs_of_pos hpR, div_lt_one hpR, abs_lt]
        constructor <;> linarith
      have hdist_eq : ((b : ℝ) - b') / p = (round (((b : ℝ) - b') / p) : ℤ) := by
        have := abs_eq_zero.mp h0; linarith
      rw [hdist_eq] at hlt
      have hk0 : round (((b : ℝ) - b') / p) = 0 := by
        have : -(1 : ℝ) < (round (((b : ℝ) - b') / p) : ℤ) ∧
            ((round (((b : ℝ) - b') / p) : ℤ) : ℝ) < 1 := abs_lt.mp hlt
        have : -(1 : ℤ) < round (((b : ℝ) - b') / p) ∧ round (((b : ℝ) - b') / p) < 1 :=
          ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
        omega
      rw [hk0, Int.cast_zero, div_eq_zero_iff] at hdist_eq
      rcases hdist_eq with hsub | hp0
      · exact hbb' (by exact_mod_cast sub_eq_zero.mp hsub)
      · exact hp.ne' (by exact_mod_cast hp0)
    rw [geom_sum_eq hne]
    have hp1 : (e (((b : ℝ) - b') / p)) ^ p = 1 := by
      rw [← e_nat_mul]
      have : (p : ℝ) * (((b : ℝ) - b') / p) = ((b : ℤ) - (b' : ℤ) : ℤ) := by
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
        push_cast; field_simp [hpR]
      rw [this, e_int]
    rw [hp1, sub_self, zero_div]

lemma parseval_mod_nd {d : ℕ} (p : ℕ) (_hp : 0 < p) (Z : (Fin d → ℕ) → ℂ) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin d => range p),
      ‖∑ h ∈ Fintype.piFinset (fun _ : Fin d => range p),
          Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      (p : ℝ) ^ d * ∑ h ∈ Fintype.piFinset (fun _ : Fin d => range p), ‖Z h‖ ^ 2 := by
  let P := Fintype.piFinset (fun _ : Fin d => range p)
  have hnorm_sq (z : ℂ) : (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hC : ∑ a ∈ P,
      (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
      star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) =
      ((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h) := by
    calc ∑ a ∈ P,
          (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
          star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)))
        = ∑ a ∈ P, ∑ h ∈ P, ∑ h' ∈ P,
            Z h * star (Z h') * e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
          refine sum_congr rfl fun a _ => ?_
          rw [star_sum, sum_mul]
          refine sum_congr rfl fun h _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun h' _ => ?_
          rw [star_mul', ← e_neg]
          have he : e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
              e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p))) =
              e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
            rw [← e_add]; congr 1
            rw [← sub_eq_add_neg, ← sum_sub_distrib]
            refine sum_congr rfl fun i _ => by ring
          calc Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
                (star (Z h') * e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p))))
              = Z h * star (Z h') * (e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) *
                e (-(∑ i : Fin d, (h' i : ℝ) * ((a i : ℝ) / p)))) := by ring
            _ = _ := by rw [he]
      _ = ∑ h ∈ P, ∑ h' ∈ P, Z h * star (Z h') *
            ∑ a ∈ P, e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun h' _ => by rw [← mul_sum]
      _ = ∑ h ∈ P, ∑ h' ∈ P, Z h * star (Z h') *
            (if h = h' then (p : ℂ) ^ d else 0) := by
          refine sum_congr rfl fun h hh => sum_congr rfl fun h' hh' => ?_
          congr 1
          have hprod : ∑ a ∈ P, e (∑ i : Fin d, ((h i : ℝ) - h' i) * (a i : ℝ) / p) =
              ∏ i : Fin d, ∑ a ∈ range p, e (((h i : ℝ) - h' i) * (a : ℝ) / p) := by
            dsimp [P]
            rw [← Finset.sum_prod_piFinset]
            refine sum_congr rfl fun a _ => ?_
            simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
          rw [hprod]
          have horth : ∀ i : Fin d,
              ∑ a ∈ range p, e (((h i : ℝ) - h' i) * (a : ℝ) / p) =
              if h i = h' i then (p : ℂ) else 0 := fun i =>
            sum_e_orth_1d p (h i) (h' i) (mem_range.mp (Fintype.mem_piFinset.mp hh i))
              (mem_range.mp (Fintype.mem_piFinset.mp hh' i))
          simp_rw [horth]
          by_cases hhh' : h = h'
          · subst hhh'; simp
          · rw [if_neg hhh']
            obtain ⟨i, hi⟩ : ∃ i, h i ≠ h' i := by
              by_contra! hall; exact hhh' (funext hall)
            exact prod_eq_zero (mem_univ i) (if_neg hi)
      _ = ((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h) := by
          rw [mul_sum]
          refine sum_congr rfl fun h hh => ?_
          rw [sum_eq_single h]
          · simp [mul_comm]
          · intro h' _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hh hnot
  calc ∑ a ∈ P, ‖∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2
      = (∑ a ∈ P, (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))) *
          star (∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)))).re := by
        rw [Complex.re_sum]
        exact sum_congr rfl fun a _ => hnorm_sq _
    _ = (((p : ℂ) ^ d) * ∑ h ∈ P, Z h * star (Z h)).re := by rw [hC]
    _ = (p : ℝ) ^ d * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
        have hpR : ((p : ℂ) ^ d) = (((p : ℝ) ^ d : ℝ) : ℂ) := by push_cast; rfl
        rw [hpR, Complex.re_ofReal_mul, Complex.re_sum]
        congr 1; exact sum_congr rfl fun h _ => (hnorm_sq _).symm

/-- Residue vector of `n : Fin d → ℤ` mod `p`. -/
def vecMod {d : ℕ} (p : ℕ) (n : Fin d → ℤ) : Fin d → ℕ :=
  fun i => (n i).natMod p

lemma vecMod_mem {d p : ℕ} (hp : 0 < p) (n : Fin d → ℤ) :
    vecMod p n ∈ Fintype.piFinset (fun _ : Fin d => range p) := by
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range]
  dsimp [vecMod]
  have h1 : (n i).natMod p = (n i % (p : ℤ)).toNat := rfl
  rw [h1]
  have hlt := Int.emod_lt_of_pos (n i) (by exact_mod_cast hp : (0 : ℤ) < p)
  have hnn := Int.emod_nonneg (n i) (by exact_mod_cast hp.ne' : (p : ℤ) ≠ 0)
  omega

lemma e_vecMod {d p : ℕ} (hp : 0 < p) (n : Fin d → ℤ) (a : Fin d → ℕ) :
    e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p)) =
      e (∑ i : Fin d, ((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p)) := by
  have hterm : ∀ i : Fin d,
      e ((n i : ℝ) * ((a i : ℝ) / p)) = e (((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p)) := by
    intro i
    have hdiv : n i = (n i % (p : ℤ)) + (p : ℤ) * (n i / (p : ℤ)) := (Int.emod_add_mul_ediv _ _).symm
    have hnn : 0 ≤ n i % (p : ℤ) := Int.emod_nonneg (n i) (by exact_mod_cast hp.ne')
    have hmod : ((vecMod p n i : ℕ) : ℤ) = n i % (p : ℤ) := Int.toNat_of_nonneg hnn
    have hdiff : (n i : ℝ) * ((a i : ℝ) / p) =
        ((vecMod p n i : ℕ) : ℝ) * ((a i : ℝ) / p) + (((n i / (p : ℤ)) * (a i : ℤ) : ℤ) : ℝ) := by
      have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hnR : (n i : ℝ) = ((vecMod p n i : ℕ) : ℝ) + (p : ℝ) * ((n i / (p : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast (hmod.symm ▸ hdiv)
      rw [hnR]; push_cast; field_simp [hpR]
    rw [hdiff, e_add_int]
  have hprod : ∀ f : Fin d → ℝ, e (∑ i : Fin d, f i) = ∏ i : Fin d, e (f i) := fun f => by
    simp only [e, Complex.ofReal_sum, mul_sum, Complex.exp_sum]
  rw [hprod, hprod]
  exact prod_congr rfl fun i _ => hterm i

/-- Nonnegative local density factor `ω(p) / (p^d - ω(p))`. -/
noncomputable def hfacND (d : ℕ) (Ω : ℕ → Finset (Fin d → ℕ)) (p : ℕ) : ℝ :=
  ((Ω p).card : ℝ) / ((p : ℝ) ^ d - ((Ω p).card : ℝ))

lemma hfacND_nonneg {d : ℕ} (Ω : ℕ → Finset (Fin d → ℕ)) (p : ℕ)
    (hΩ : Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p)) :
    0 ≤ hfacND d Ω p := by
  have hcard : (Ω p).card ≤ p ^ d := by
    calc (Ω p).card ≤ (Fintype.piFinset (fun _ : Fin d => range p)).card := card_le_card hΩ
      _ = p ^ d := by simp [Fintype.card_piFinset]
  have hle : ((Ω p).card : ℝ) ≤ (p : ℝ) ^ d := by exact_mod_cast hcard
  unfold hfacND
  exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hle)

lemma montgomery_prime_nd {d : ℕ} (p : ℕ) (hp : p.Prime)
    (Ω : Finset (Fin d → ℕ)) (hΩ : Ω ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hvan : ∀ n ∈ F, vecMod p n ∈ Ω → c n = 0) :
    ((Ω.card : ℝ) / ((p : ℝ) ^ d - (Ω.card : ℝ))) * ‖∑ n ∈ F, c n‖ ^ 2 ≤
      ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 := by
  let P := Fintype.piFinset (fun _ : Fin d => range p)
  have hcard_P : P.card = p ^ d := by dsimp [P]; rw [Fintype.card_piFinset]; simp
  have hΩ_le : Ω.card ≤ p ^ d := by rw [← hcard_P]; exact card_le_card hΩ
  let Z : (Fin d → ℕ) → ℂ := fun h => ∑ n ∈ F.filter (fun n => vecMod p n = h), c n
  have hZ_sum : ∑ h ∈ P, Z h = ∑ n ∈ F, c n := by
    dsimp [Z]
    rw [← sum_fiberwise_of_maps_to (fun n _ => vecMod_mem hp.pos n)]
  have hZ_van : ∀ h ∈ Ω, Z h = 0 := fun h hh => by
    dsimp [Z]
    exact sum_eq_zero fun n hn => hvan n (mem_filter.mp hn).1 ((mem_filter.mp hn).2.symm ▸ hh)
  have hS_eq : ∀ a : Fin d → ℕ,
      ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p)) =
      ∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p)) := by
    intro a
    rw [← sum_fiberwise_of_maps_to (g := vecMod p) (fun n _ => vecMod_mem hp.pos n)]
    refine sum_congr rfl fun h _ => ?_
    dsimp [Z]
    rw [sum_mul]
    refine sum_congr rfl fun n hn => ?_
    rw [e_vecMod hp.pos n a, (mem_filter.mp hn).2]
  have hparseval : ∑ a ∈ P, ‖∑ h ∈ P, Z h * e (∑ i : Fin d, (h i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      (p : ℝ) ^ d * ∑ h ∈ P, ‖Z h‖ ^ 2 := parseval_mod_nd p hp.pos Z
  simp_rw [← hS_eq] at hparseval
  have hUnd_eq : Und d p = P.erase (fun _ => 0) := by
    ext a
    simp only [Und, P, mem_filter, mem_erase, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨ha, hcop⟩
      refine ⟨?_, ha⟩
      intro ha0
      subst ha0
      have hgcd0 : univ.gcd (fun _ : Fin d => 0) = 0 := by
        rw [Finset.gcd_eq_zero_iff]; intro _ _; rfl
      rw [hgcd0, Nat.coprime_zero_right] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hne, ha⟩
      refine ⟨ha, ?_⟩
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      apply hne
      ext i
      have hdi : p ∣ a i := hdvd.trans (Finset.gcd_dvd (mem_univ i))
      exact Nat.eq_zero_of_dvd_of_lt hdi (ha i)
  have h0_mem : (fun _ : Fin d => 0) ∈ P := Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hp.pos
  have hsplit : ∑ a ∈ P, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 =
      ‖∑ n ∈ F, c n‖ ^ 2 +
      ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2 := by
    rw [hUnd_eq, ← add_sum_erase _ _ h0_mem]
    congr 1
    have : ∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * (((0 : ℕ) : ℝ) / p)) = ∑ n ∈ F, c n := by
      refine sum_congr rfl fun n _ => by simp [e_zero]
    rw [this]
  by_cases hfull : Ω.card = p ^ d
  · have hEq : Ω = P := eq_of_subset_of_card_le hΩ (by rw [hcard_P, hfull])
    have h0 : ∑ n ∈ F, c n = 0 := by
      rw [← hZ_sum]
      exact sum_eq_zero fun h hh => hZ_van h (hEq ▸ hh)
    rw [h0, norm_zero, zero_pow (by decide), mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  · have hlt : Ω.card < p ^ d := lt_of_le_of_ne hΩ_le hfull
    have hrem_pos : (0 : ℝ) < (p : ℝ) ^ d - (Ω.card : ℝ) := by
      have : ((Ω.card : ℕ) : ℝ) < (p : ℝ) ^ d := by exact_mod_cast hlt
      linarith
    have hcs : ‖∑ n ∈ F, c n‖ ^ 2 ≤ ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
      have hsum_sdiff : ∑ n ∈ F, c n = ∑ h ∈ P \ Ω, Z h := by
        rw [← hZ_sum]
        symm
        apply sum_subset sdiff_subset
        intro h hh hnot
        exact hZ_van h (by simpa [hh] using hnot)
      have hcard_sdiff : ((P \ Ω).card : ℝ) = (p : ℝ) ^ d - (Ω.card : ℝ) := by
        rw [card_sdiff_of_subset hΩ, hcard_P, Nat.cast_sub hΩ_le]; push_cast; rfl
      calc ‖∑ n ∈ F, c n‖ ^ 2
          = ‖∑ h ∈ P \ Ω, Z h‖ ^ 2 := by rw [hsum_sdiff]
        _ ≤ (∑ h ∈ P \ Ω, (1 : ℝ) * ‖Z h‖) ^ 2 := by
            apply pow_le_pow_left₀ (norm_nonneg _)
            simpa using norm_sum_le (P \ Ω) Z
        _ ≤ (∑ _h ∈ P \ Ω, (1 : ℝ) ^ 2) * (∑ h ∈ P \ Ω, ‖Z h‖ ^ 2) :=
            sum_mul_sq_le_sq_mul_sq (P \ Ω) _ _
        _ = ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P \ Ω, ‖Z h‖ ^ 2 := by
            simp [hcard_sdiff]
        _ ≤ ((p : ℝ) ^ d - (Ω.card : ℝ)) * ∑ h ∈ P, ‖Z h‖ ^ 2 := by
            gcongr
            exact sdiff_subset
    have h1 : (p : ℝ) ^ d * ‖∑ n ∈ F, c n‖ ^ 2 ≤
        ((p : ℝ) ^ d - (Ω.card : ℝ)) *
          (‖∑ n ∈ F, c n‖ ^ 2 +
            ∑ a ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / p))‖ ^ 2) := by
      rw [← hsplit, hparseval]
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hrem_pos]
    nlinarith

/-- CRT factorization of primitive residue vectors mod `q1 * q2` for coprime `q1, q2`. -/
lemma sum_Und_mul {d : ℕ} (q1 q2 : ℕ) (h1 : 0 < q1) (h2 : 0 < q2) (hcop : q1.Coprime q2)
    (f : (Fin d → ℝ) → ℝ)
    (hper : ∀ x y : Fin d → ℝ, (∀ i, ∃ k : ℤ, x i - y i = k) → f x = f y) :
    ∑ a ∈ Und d (q1 * q2), f (fun i => (a i : ℝ) / (q1 * q2 : ℕ)) =
      ∑ a1 ∈ Und d q1, ∑ a2 ∈ Und d q2,
        f (fun i => (a1 i : ℝ) / q1 + (a2 i : ℝ) / q2) := by
  let φ : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) :=
    fun p i => (p.1 i * q2 + p.2 i * q1) % (q1 * q2)
  have hmap : ∀ a1 ∈ Und d q1, ∀ a2 ∈ Und d q2, φ (a1, a2) ∈ Und d (q1 * q2) := by
    intro a1 ha1 a2 ha2
    have hc1 := (mem_filter.mp ha1).2
    have hc2 := (mem_filter.mp ha2).2
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos h1 h2)), ?_⟩
    rw [Nat.coprime_mul_iff_left]
    constructor
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq1 : p ∣ q1 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd (φ (a1, a2)) := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa1 : p ∣ univ.gcd a1 := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ φ (a1, a2) i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          (Nat.dvd_mod_iff (hpq1.trans (dvd_mul_right q1 q2))).mp hpi
        have hpa1q2 : p ∣ a1 i * q2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpq1 _)).mp hdiv
        have hpnq2 : ¬ p ∣ q2 := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq1 h)
        exact (hp.dvd_mul.mp hpa1q2).resolve_right hpnq2
      exact hp.not_dvd_one (hc1.gcd_eq_one ▸ Nat.dvd_gcd hpq1 hpa1)
    · rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq2 : p ∣ q2 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd (φ (a1, a2)) := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa2 : p ∣ univ.gcd a2 := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ φ (a1, a2) i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          (Nat.dvd_mod_iff (hpq2.trans (dvd_mul_left q2 q1))).mp hpi
        have hpa2q1 : p ∣ a2 i * q1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpq2 _)).mp hdiv
        have hpnq1 : ¬ p ∣ q1 := fun h => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h hpq2)
        exact (hp.dvd_mul.mp hpa2q1).resolve_right hpnq1
      exact hp.not_dvd_one (hc2.gcd_eq_one ▸ Nat.dvd_gcd hpq2 hpa2)
  have hinj : Set.InjOn φ ((Und d q1 ×ˢ Und d q2 : Finset _) : Set _) := by
    rintro ⟨a1, a2⟩ h12 ⟨b1, b2⟩ h12' heq
    rw [mem_coe, mem_product] at h12 h12'
    have ha1 : ∀ i, a1 i < q1 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12.1).1 i)
    have ha2 : ∀ i, a2 i < q2 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12.2).1 i)
    have hb1 : ∀ i, b1 i < q1 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12'.1).1 i)
    have hb2 : ∀ i, b2 i < q2 := fun i => mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp h12'.2).1 i)
    have hmodeq : ∀ i, (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q1 * q2] := fun i =>
      congrFun heq i
    have h1eq : a1 = b1 := by
      ext i
      have hm1 : (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q1] :=
        (hmodeq i).of_dvd (dvd_mul_right q1 q2)
      have hm1' : a1 i * q2 ≡ b1 i * q2 [MOD q1] := by
        simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using hm1
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hm1'
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha1 i), Nat.mod_eq_of_lt (hb1 i)] at hcancel
    have h2eq : a2 = b2 := by
      ext i
      have hm2 : (a1 i * q2 + a2 i * q1) ≡ (b1 i * q2 + b2 i * q1) [MOD q2] :=
        (hmodeq i).of_dvd (dvd_mul_left q2 q1)
      have hm2' : a2 i * q1 ≡ b2 i * q1 [MOD q2] := by
        simpa [Nat.ModEq, Nat.mul_add_mod_self_right, add_comm] using hm2
      have hcancel := Nat.ModEq.cancel_right_of_coprime hcop.symm hm2'
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha2 i), Nat.mod_eq_of_lt (hb2 i)] at hcancel
    exact Prod.ext h1eq h2eq
  have hsurj : ∀ a ∈ Und d (q1 * q2), ∃ p ∈ Und d q1 ×ˢ Und d q2, φ p = a := by
    intro a ha
    have ha_lt : ∀ i, a i < q1 * q2 := fun i =>
      mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp ha).1 i)
    have hcop_a : (q1 * q2).Coprime (univ.gcd a) := (mem_filter.mp ha).2
    have : NeZero q1 := ⟨h1.ne'⟩
    have : NeZero q2 := ⟨h2.ne'⟩
    let inv2 : ℕ := (ZMod.unitOfCoprime q2 hcop.symm)⁻¹.val.val
    let inv1 : ℕ := (ZMod.unitOfCoprime q1 hcop)⁻¹.val.val
    have hinv2 : inv2 * q2 ≡ 1 [MOD q1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [inv2, mul_comm]
    have hinv1 : inv1 * q1 ≡ 1 [MOD q2] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [inv1, mul_comm]
    let a1 : Fin d → ℕ := fun i => (a i * inv2) % q1
    let a2 : Fin d → ℕ := fun i => (a i * inv1) % q2
    have hphi : φ (a1, a2) = a := by
      ext i
      have hm1 : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q1] := by
        calc a1 i * q2 + a2 i * q1
            ≡ a1 i * q2 [MOD q1] := by simp [Nat.ModEq, Nat.add_mul_mod_self_right]
          _ ≡ (a i * inv2) * q2 [MOD q1] := (Nat.mod_modEq _ _).mul_right q2
          _ = a i * (inv2 * q2) := by ring
          _ ≡ a i * 1 [MOD q1] := hinv2.mul_left (a i)
          _ = a i := mul_one _
      have hm2 : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q2] := by
        calc a1 i * q2 + a2 i * q1
            ≡ a2 i * q1 [MOD q2] := by simp [Nat.ModEq, Nat.add_mul_mod_self_right, add_comm]
          _ ≡ (a i * inv1) * q1 [MOD q2] := (Nat.mod_modEq _ _).mul_right q1
          _ = a i * (inv1 * q1) := by ring
          _ ≡ a i * 1 [MOD q2] := hinv1.mul_left (a i)
          _ = a i := mul_one _
      have hboth : (a1 i * q2 + a2 i * q1) ≡ a i [MOD q1 * q2] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      change (a1 i * q2 + a2 i * q1) % (q1 * q2) = a i
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (ha_lt i)] at hboth
    have ha1_mem : a1 ∈ Und d q1 := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ h1), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq1 : p ∣ q1 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd a1 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa : p ∣ univ.gcd a := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ a1 i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          dvd_add (dvd_mul_of_dvd_left hpi _) (dvd_mul_of_dvd_right hpq1 _)
        have hmod : p ∣ (a1 i * q2 + a2 i * q1) % (q1 * q2) :=
          (Nat.dvd_mod_iff (hpq1.trans (dvd_mul_right q1 q2))).mpr hdiv
        rwa [← (show φ (a1, a2) i = a i from congrFun hphi i)]
      exact hp.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (hpq1.trans (dvd_mul_right q1 q2)) hpa)
    have ha2_mem : a2 ∈ Und d q2 := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ h2), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      have hpq2 : p ∣ q2 := hpd.trans (Nat.gcd_dvd_left _ _)
      have hpg : p ∣ univ.gcd a2 := hpd.trans (Nat.gcd_dvd_right _ _)
      have hpa : p ∣ univ.gcd a := Finset.dvd_gcd fun i _ => by
        have hpi : p ∣ a2 i := hpg.trans (Finset.gcd_dvd (mem_univ i))
        have hdiv : p ∣ a1 i * q2 + a2 i * q1 :=
          dvd_add (dvd_mul_of_dvd_right hpq2 _) (dvd_mul_of_dvd_left hpi _)
        have hmod : p ∣ (a1 i * q2 + a2 i * q1) % (q1 * q2) :=
          (Nat.dvd_mod_iff (hpq2.trans (dvd_mul_left q2 q1))).mpr hdiv
        rwa [← (show φ (a1, a2) i = a i from congrFun hphi i)]
      exact hp.not_dvd_one (hcop_a.gcd_eq_one ▸ Nat.dvd_gcd (hpq2.trans (dvd_mul_left q2 q1)) hpa)
    exact ⟨(a1, a2), mem_product.mpr ⟨ha1_mem, ha2_mem⟩, hphi⟩
  rw [← sum_product']
  symm
  refine Finset.sum_bij (fun p _ => φ p) (fun p hp => hmap p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2)
    (fun p1 hp1 p2 hp2 he => hinj (mem_coe.mpr hp1) (mem_coe.mpr hp2) he)
    (fun b hb => let ⟨p, hp, hpe⟩ := hsurj b hb; ⟨p, hp, hpe⟩) ?_
  rintro ⟨a1, a2⟩ _
  apply hper
  intro i
  refine ⟨(((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℤ), ?_⟩
  have hq1R : (q1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne'
  have hq2R : (q2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2.ne'
  have hdiv : ((a1 i : ℝ) * (q2 : ℝ) + (a2 i : ℝ) * (q1 : ℝ)) =
      ((q1 : ℝ) * (q2 : ℝ)) * (((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℝ) +
      ((φ (a1, a2) i : ℕ) : ℝ) := by
    have hnat := (Nat.div_add_mod (a1 i * q2 + a2 i * q1) (q1 * q2)).symm
    have hR : ((a1 i * q2 + a2 i * q1 : ℕ) : ℝ) =
        ((q1 * q2 : ℕ) : ℝ) * (((a1 i * q2 + a2 i * q1) / (q1 * q2) : ℕ) : ℝ) +
        ((φ (a1, a2) i : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_add, Nat.cast_mul] using hR
  rw [Int.cast_natCast, Nat.cast_mul]
  field_simp [hq1R, hq2R]
  linarith [hdiv]

/-- `d`-dimensional Montgomery lemma for squarefree moduli. -/
theorem montgomery_nd {d : ℕ} (Ω : ℕ → Finset (Fin d → ℕ))
    (F : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (hvan : ∀ p, p.Prime → ∀ n ∈ F, vecMod p n ∈ Ω p → c n = 0)
    (q : ℕ) (hq : Squarefree q) :
    (∏ p ∈ q.primeFactors, hfacND d Ω p) * ‖∑ n ∈ F, c n‖ ^ 2 ≤
      ∑ a ∈ Und d q, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq1 : q = 1
    · subst hq1
      simp only [Nat.primeFactors_one, prod_empty, one_mul]
      have hU1 : Und d 1 = {fun _ => 0} := by
        ext a; simp only [Und, mem_filter, Fintype.mem_piFinset, mem_range, mem_singleton]
        constructor
        · rintro ⟨ha, _⟩; ext i; exact Nat.lt_one_iff.mp (ha i)
        · rintro rfl; exact ⟨fun _ => by norm_num, Nat.coprime_one_left _⟩
      rw [hU1, sum_singleton]
      simp [e_zero]
    · have hq0 : q ≠ 0 := hq.ne_zero
      have hq_gt1 : 1 < q := by omega
      obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
      let r := q / p
      have hpr : p * r = q := Nat.mul_div_cancel' hpq
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpq) hp.pos
      have hr_lt : r < q := Nat.div_lt_self (by omega) hp.one_lt
      have hr_sq : Squarefree r := hq.squarefree_of_dvd ⟨p, by rw [mul_comm, hpr]⟩
      have hcop : p.Coprime r := by
        rw [hp.coprime_iff_not_dvd]
        intro hpr_dvd
        have hp2 : p * p ∣ q := by
          obtain ⟨k, hk⟩ := hpr_dvd
          exact ⟨k, by rw [← hpr, hk]; ring⟩
        exact hp.not_isUnit (hq p hp2)
      have hpf : q.primeFactors = insert p r.primeFactors := by
        rw [← hpr, Nat.primeFactors_mul hp.ne_zero hr_pos.ne', hp.primeFactors]
        simp
      have hp_not_mem : p ∉ r.primeFactors := by
        rw [Nat.mem_primeFactors]; intro h; exact hp.coprime_iff_not_dvd.mp hcop h.2.1
      rw [hpf, prod_insert hp_not_mem, ← hpr]
      rw [sum_Und_mul p r hp.pos hr_pos hcop
        (fun x => ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * x i)‖ ^ 2)
        (fun x y hxy => by
          congr 2; refine sum_congr rfl fun n _ => ?_; congr 1
          have hsum : ∑ i : Fin d, (n i : ℝ) * x i =
              (∑ i : Fin d, (n i : ℝ) * y i) +
              ((∑ i : Fin d, n i * Classical.choose (hxy i) : ℤ) : ℝ) := by
            rw [Int.cast_sum, ← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            have hk := Classical.choose_spec (hxy i)
            push_cast; rw [← hk]; ring
          rw [hsum, e_add_int])]
      rw [sum_comm]
      have hinner : ∀ a2 ∈ Und d r,
          hfacND d Ω p * ‖∑ n ∈ F, (c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r)))‖ ^ 2 ≤
          ∑ a1 ∈ Und d p, ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a1 i : ℝ) / p + (a2 i : ℝ) / r))‖ ^ 2 := by
        intro a2 _
        have hmp := montgomery_prime_nd p hp (Ω p) (hΩ p hp) F
          (fun n => c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r)))
          (fun n hn hmem => by rw [hvan p hp n hn hmem, zero_mul])
        refine hmp.trans_eq ?_
        refine sum_congr rfl fun a1 _ => ?_
        congr 2
        refine sum_congr rfl fun n _ => ?_
        rw [mul_assoc, ← e_add]
        congr 2
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by ring
      calc hfacND d Ω p * (∏ p' ∈ r.primeFactors, hfacND d Ω p') * ‖∑ n ∈ F, c n‖ ^ 2
          = hfacND d Ω p * ((∏ p' ∈ r.primeFactors, hfacND d Ω p') * ‖∑ n ∈ F, c n‖ ^ 2) := by ring
        _ ≤ hfacND d Ω p * ∑ a2 ∈ Und d r,
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (ih r hr_lt hr_sq) (hfacND_nonneg Ω p (hΩ p hp))
        _ = ∑ a2 ∈ Und d r, hfacND d Ω p *
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a2 i : ℝ) / r))‖ ^ 2 := by rw [mul_sum]
        _ ≤ ∑ a2 ∈ Und d r, ∑ a1 ∈ Und d p,
              ‖∑ n ∈ F, c n * e (∑ i : Fin d, (n i : ℝ) * ((a1 i : ℝ) / p + (a2 i : ℝ) / r))‖ ^ 2 :=
            sum_le_sum hinner

/-- `d`-dimensional arithmetic large sieve on a box `intBox d M N`. -/
theorem arith_large_sieve_nd {d : ℕ} (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ)
    (A : Finset (Fin d → ℤ)) (hA : A ⊆ intBox d M N)
    (Ω : ℕ → Finset (Fin d → ℕ))
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ A, vecMod p n ∉ Ω p) :
    (A.card : ℝ) * (∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p) ≤
      (2 * (N : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d := by
  let Ω' : ℕ → Finset (Fin d → ℕ) := fun p => if p ≤ Q then Ω p else ∅
  have hΩ' : ∀ p, p.Prime → Ω' p ⊆ Fintype.piFinset (fun _ : Fin d => range p) := fun p hp => by
    dsimp [Ω']; split_ifs
    · exact hΩ p hp
    · exact empty_subset _
  have hvan : ∀ p, p.Prime → ∀ n ∈ A, vecMod p n ∈ Ω' p → (1 : ℂ) = 0 := fun p hp n hn hmem => by
    dsimp [Ω'] at hmem
    split_ifs at hmem with hpQ
    · exact absurd hmem (havoid p hp hpQ n hn)
    · simp at hmem
  have hls := large_sieve_farey_nd Q hQ M N A hA (fun _ => (1 : ℂ))
  have h1 : ∑ n ∈ A, ‖(1 : ℂ)‖ ^ 2 = (A.card : ℝ) := by simp
  rw [h1] at hls
  have hmont : (A.card : ℝ) ^ 2 *
      (∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p) ≤
      ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
        ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 := by
    rw [mul_sum]
    calc ∑ q ∈ (Icc 1 Q).filter Squarefree,
            (A.card : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, hfacND d Ω p
        = ∑ q ∈ (Icc 1 Q).filter Squarefree,
            (∏ p ∈ q.primeFactors, hfacND d Ω' p) * ‖∑ _n ∈ A, (1 : ℂ)‖ ^ 2 := by
          refine sum_congr rfl fun q hq => ?_
          have hqQ : q ≤ Q := (mem_Icc.mp (mem_filter.mp hq).1).2
          have hq0 : q ≠ 0 := (mem_filter.mp hq).2.ne_zero
          have hprod_eq : ∏ p ∈ q.primeFactors, hfacND d Ω' p =
              ∏ p ∈ q.primeFactors, hfacND d Ω p := by
            refine prod_congr rfl fun p hp => ?_
            have hpQ : p ≤ Q := (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.dvd_of_mem_primeFactors hp)).trans hqQ
            simp [hfacND, Ω', hpQ]
          rw [hprod_eq, sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast, mul_comm]
      _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∑ a ∈ Und d q,
            ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 :=
          sum_le_sum fun q hq => montgomery_nd Ω' A (fun _ => 1) hΩ' hvan q (mem_filter.mp hq).2
      _ ≤ ∑ q ∈ Icc 1 Q, ∑ a ∈ Und d q,
            ‖∑ n ∈ A, (1 : ℂ) * e (∑ i : Fin d, (n i : ℝ) * ((a i : ℝ) / q))‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
            sum_nonneg fun _ _ => sq_nonneg _
  by_cases hA0 : A.card = 0
  · rw [hA0, Nat.cast_zero, zero_mul]; positivity
  · have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA0)
    have hcomb := hmont.trans hls
    nlinarith

end MontgomeryND

end Erdos980LS

/-
# Mertens Lower Bound in Arithmetic Progressions and Rankin Sieve-Sum Lower Bound

For any prime `l` (with `d = l - 1 = φ(l)`):
1. Elementary dyadic Chebyshev bounds for `∑_{p ≤ U} log p / p` and `∑' p, log p / p^σ`.
2. Using Mathlib's `DirichletCharacter.LSeries_eq_exp_LSeries` and
   `DirichletCharacter.LFunction_ne_zero_of_one_le_re`, we prove:
     `∑_{p ≤ U, p ≡ 1 (mod l)} 1 / p ≥ (1 / d) log (log U) - C_l`.
3. By Rankin's trick (`α = 1 / (6 * e * d + 1)`, `σ = 1 / (α * log Z)`), we prove the
   truncated squarefree sieve-sum lower bound:
     `∑_{1 ≤ m ≤ Z, μ²(m)=1, ∀ r ∣ m, r ≡ 1 (mod l) ∧ r ∉ Bad} ∏_{r ∣ m} (d / r)`
     `≥ c_l * log Z / ∏_{r ∈ Bad, r prime, r ≡ 1 (mod l)} (1 + d / r)`.
-/

namespace Erdos980Mertens

open Finset Filter ArithmeticFunction
open scoped BigOperators Classical Topology

section ChebyshevDyadic

private lemma dyadic_prime_block_le (k : ℕ) :
    ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤ 3 := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hle : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) / (p : ℝ) ≤
      (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ)) / (2 : ℝ) ^ k := by
    rw [sum_div]
    refine sum_le_sum fun p hp => ?_
    have h2kp : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn h2k_pos h2kp
  have hsub : (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p) ⊆
      (Ioc 0 (2 ^ (k + 1))).filter Nat.Prime := by
    intro p hp
    have hm := Nat.mem_primesBelow.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm.2.pos, hm.1.le⟩, hm.2⟩
  have hth : ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
      Real.log (p : ℝ) ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta, Nat.floor_natCast]
    exact sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  have hbd := Chebyshev.theta_le_log4_mul_x (show (0 : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) by positivity)
  have hlog4 : Real.log 4 ≤ 3 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ)
      ≤ Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ k :=
        hle.trans (div_le_div_of_nonneg_right hth h2k_pos.le)
    _ ≤ (Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right hbd h2k_pos.le
    _ = 2 * Real.log 4 := by
        push_cast; rw [pow_succ]; field_simp [h2k_pos.ne']
    _ ≤ 3 := by linarith

/-- Elementary dyadic Chebyshev bound: `∑_{p ≤ U} log p / p ≤ 6 * log U + 3` for `U ≥ 1`. -/
theorem sum_prime_log_div_le {U : ℝ} (hU : 1 ≤ U) :
    ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤ 6 * Real.log U + 3 := by
  let K : ℕ := ⌊Real.log U / Real.log 2⌋₊ + 1
  have hU_lt : U < (2 : ℝ) ^ K := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log U / Real.log 2 < (K : ℝ) := by
      dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : Real.log U < (K : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt
    rw [← Real.log_pow] at h1
    exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp h1
  have hfl_lt : ⌊U⌋₊ < 2 ^ K := by
    have : (⌊U⌋₊ : ℝ) < (2 : ℝ) ^ K := (Nat.floor_le (by linarith)).trans_lt hU_lt
    exact_mod_cast this
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hcover : Nat.primesBelow (⌊U⌋₊ + 1) ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro p hp
    obtain ⟨hplt, hpr⟩ := Nat.mem_primesBelow.mp hp
    have hp_lt_2K : p < 2 ^ K := by omega
    have hlog_lt : Nat.log 2 p < K := Nat.log_lt_of_lt_pow hpr.ne_zero hp_lt_2K
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) p, hpr⟩,
       Nat.pow_log_le_self 2 hpr.ne_zero⟩⟩
  have hsum_le : ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcover fun p hp _ => by
      obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (Nat.cast_nonneg _)
  calc ∑ p ∈ Nat.primesBelow (⌊U⌋₊ + 1), Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _k ∈ range K, (3 : ℝ) := hsum_le.trans (sum_le_sum fun k _ => dyadic_prime_block_le k)
    _ = 3 * (K : ℝ) := by simp [mul_comm]
    _ ≤ 3 * (Real.log U / Real.log 2 + 1) := by
        gcongr
        dsimp [K]; push_cast
        have hfl := Nat.floor_le (show 0 ≤ Real.log U / Real.log 2 from
          div_nonneg (Real.log_nonneg hU) (Real.log_pos (by norm_num)).le)
        linarith
    _ ≤ 6 * Real.log U + 3 := by
        have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hdiv : Real.log U / Real.log 2 ≤ 2 * Real.log U := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.log_nonneg hU]
        linarith

/-- Elementary bound on `∑_{p ∈ F} log p / p^σ ≤ 12 / (σ - 1)` for `1 < σ ≤ 2` and prime `F`. -/
lemma sum_prime_log_div_rpow_le {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) (F : Finset ℕ)
    (hF : ∀ p ∈ F, p.Prime) :
    ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 12 / (σ - 1) := by
  let M : ℕ := F.sup id + 1
  let K : ℕ := Nat.log 2 M + 1
  have hM_lt : M < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) M
  have hF_sub : F ⊆
      (range K).biUnion (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro q hqF
    have hqpr : q.Prime := hF q hqF
    have hq_le : q < M := Nat.lt_succ_of_le (le_sup (f := id) hqF)
    have hq_lt : q < 2 ^ K := hq_le.trans hM_lt
    have hlog_lt : Nat.log 2 q < K := Nat.log_lt_of_lt_pow hqpr.ne_zero hq_lt
    refine mem_biUnion.mpr ⟨Nat.log 2 q, mem_range.mpr hlog_lt, mem_filter.mpr
      ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_pow_succ_log_self (by decide) q, hqpr⟩,
       Nat.pow_log_le_self 2 hqpr.ne_zero⟩⟩
  have hdisj : Set.PairwiseDisjoint (range K : Set ℕ)
      (fun k => (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)) := by
    intro k1 _ k2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := Nat.mem_primesBelow.mp (mem_filter.mp hp1).1
    have h1' := (mem_filter.mp hp1).2
    have h2 := Nat.mem_primesBelow.mp (mem_filter.mp hp2).1
    have h2' := (mem_filter.mp hp2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (k1 + 1) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (k2 + 1) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hblock (k : ℕ) :
      ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := by
    have hsplit : ∀ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
        Real.log (p : ℝ) / (p : ℝ) ^ σ ≤
          (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := by
      intro p hp
      have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpr.pos
      have h2k_le : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
      have hrpow : (p : ℝ) ^ (1 - σ) ≤ ((2 : ℝ) ^ (1 - σ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h2k_le (by linarith)
      have heq : Real.log (p : ℝ) / (p : ℝ) ^ σ = (Real.log (p : ℝ) / (p : ℝ)) * (p : ℝ) ^ (1 - σ) := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
        field_simp [hp_pos.ne', (Real.rpow_pos_of_pos hp_pos σ).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left hrpow (div_nonneg hlog_nn hp_pos.le)
    calc ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ
        ≤ ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            (Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum hsplit
      _ = (∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
            Real.log (p : ℝ) / (p : ℝ)) * ((2 : ℝ) ^ (1 - σ)) ^ k := (sum_mul ..).symm
      _ ≤ 3 * ((2 : ℝ) ^ (1 - σ)) ^ k :=
          mul_le_mul_of_nonneg_right (dyadic_prime_block_le k) (by positivity)
  have hr_lt1 : (2 : ℝ) ^ (1 - σ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr_nn : 0 ≤ (2 : ℝ) ^ (1 - σ) := by positivity
  have hgeom : ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k ≤ 1 / (1 - (2 : ℝ) ^ (1 - σ)) := by
    rw [geom_sum_eq hr_lt1.ne]
    have hden_pos : 0 < 1 - (2 : ℝ) ^ (1 - σ) := by linarith
    rw [show (((2 : ℝ) ^ (1 - σ)) ^ K - 1) / ((2 : ℝ) ^ (1 - σ) - 1) =
        (1 - ((2 : ℝ) ^ (1 - σ)) ^ K) / (1 - (2 : ℝ) ^ (1 - σ)) by
      field_simp [hden_pos.ne', (show (2 : ℝ) ^ (1 - σ) - 1 ≠ 0 by linarith)]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) hden_pos.le
  have hden_lb : (σ - 1) / 4 ≤ 1 - (2 : ℝ) ^ (1 - σ) := by
    have heq : (2 : ℝ) ^ (1 - σ) = Real.exp (-((σ - 1) * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    rw [heq]
    set t := (σ - 1) * Real.log 2
    have ht_pos : 0 < t := mul_pos (by linarith) (Real.log_pos (by norm_num))
    have ht_le1 : t ≤ 1 := by
      dsimp [t]; nlinarith [Real.log_two_lt_d9]
    have hexp_le : Real.exp (-t) ≤ 1 - t / 2 := by
      have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp t := Real.exp_pos t
      rw [inv_le_comm₀ hexp_pos (by linarith)]
      have h2 : (1 - t / 2) * (1 + t) = 1 + t / 2 - t ^ 2 / 2 := by ring
      have h3 : 1 ≤ (1 - t / 2) * (1 + t) := by nlinarith
      have h4 : (1 - t / 2)⁻¹ ≤ 1 + t := (inv_le_iff_one_le_mul₀' (by linarith)).mpr h3
      exact h4.trans h1
    have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have ht_ge : (σ - 1) / 2 ≤ t := by dsimp [t]; nlinarith
    linarith
  calc ∑ p ∈ F, Real.log (p : ℝ) / (p : ℝ) ^ σ
      ≤ ∑ p ∈ (range K).biUnion (fun k =>
            (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)),
            Real.log (p : ℝ) / (p : ℝ) ^ σ :=
        sum_le_sum_of_subset_of_nonneg hF_sub fun p hp _ => by
          obtain ⟨_, _, hpf⟩ := mem_biUnion.mp hp
          have hpr := Nat.prime_of_mem_primesBelow (mem_filter.mp hpf).1
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)) (by positivity)
    _ = ∑ k ∈ range K, ∑ p ∈ (Nat.primesBelow (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p),
          Real.log (p : ℝ) / (p : ℝ) ^ σ := sum_biUnion hdisj
    _ ≤ ∑ k ∈ range K, 3 * ((2 : ℝ) ^ (1 - σ)) ^ k := sum_le_sum fun k _ => hblock k
    _ = 3 * ∑ k ∈ range K, ((2 : ℝ) ^ (1 - σ)) ^ k := (mul_sum ..).symm
    _ ≤ 3 * (1 / (1 - (2 : ℝ) ^ (1 - σ))) := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 3 * (1 / ((σ - 1) / 4)) := by gcongr
    _ = 12 / (σ - 1) := by field_simp [(show σ - 1 ≠ 0 by linarith)]; ring

end ChebyshevDyadic

section MertensAP

/-- Elementary lower bound `1 / (σ - 1) ≤ ‖riemannZeta σ‖` for `1 < σ`. -/
lemma riemannZeta_norm_ge {σ : ℝ} (hσ : 1 < σ) :
    1 / (σ - 1) ≤ ‖riemannZeta (σ : ℂ)‖ := by
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [← LSeries_one_eq_riemannZeta hre]
  have hsum : Summable (fun n : ℕ => ((n : ℝ) ^ (-σ))) := by
    have h := Real.summable_nat_rpow_inv.mpr hσ
    refine h.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let f : ℕ → ℝ := fun n => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hL_eq : LSeries (1 : ℕ → ℂ) (σ : ℂ) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1; ext n
    by_cases hn : n = 0
    · simp [f, hn]
    · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, f, hn, ↓reduceIte, one_div]
      rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
  have hnn : 0 ≤ ∑' n : ℕ, f n :=
    tsum_nonneg fun n => by dsimp [f]; split_ifs <;> positivity
  rw [hL_eq, Complex.norm_real, Real.norm_of_nonneg hnn]
  change 1 / (σ - 1) ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)
  have hsum_ite : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) :=
    Summable.of_nonneg_of_le
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (fun n => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _)
      hsum
  -- Compare finite partial sums with integral `∫_1^(M+1) t^(-σ) dt`
  have hfin : ∀ M : ℕ, 1 ≤ M →
      (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    intro M hM
    have hpart : (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤
        ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := by
      have hstep : ∀ n ∈ Icc 1 M,
          ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ (n : ℝ) ^ (-σ) := by
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hpos : (0 : ℝ) < n := by linarith
        have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
            HasDerivAt (fun x : ℝ => x ^ (1 - σ) / (1 - σ)) (t ^ (-σ)) t := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le hpos ht.1
          have h1 := (Real.hasDerivAt_rpow_const (Or.inl htpos.ne') (p := 1 - σ)).div_const (1 - σ)
          have hne : (1 : ℝ) - σ ≠ 0 := by linarith
          have hval : (1 - σ) * t ^ (1 - σ - 1) / (1 - σ) = t ^ (-σ) := by
            rw [show 1 - σ - 1 = -σ by ring]; field_simp [hne]
          exact hval ▸ h1
        have hmvt := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (1 - σ) / (1 - σ))
          (fun x : ℝ => x ^ (-σ)) (show (n : ℝ) < ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
          (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (Set.Ioo_subset_Icc_self ht))
        obtain ⟨c, hc, hceq⟩ := hmvt
        have hdiff : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
        rw [hdiff, div_one] at hceq
        have hce : ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) = c ^ (-σ) := by
          rw [hceq]
          have hne : σ - 1 ≠ 0 := by linarith
          have hne' : 1 - σ ≠ 0 := by linarith
          field_simp [hne, hne']; ring
        rw [hce]
        exact Real.rpow_le_rpow_of_nonpos hpos hc.1.le (by linarith)
      have htel : ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (1 - σ) - ((n + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) =
          (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
        rw [← sum_div]
        congr 1
        clear hstep
        induction M, hM using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
            ext m; simp only [mem_Icc, mem_insert]; omega]
          rw [sum_insert (by simp), ih]; ring
      rw [← htel]
      exact sum_le_sum hstep
    calc (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)
        ≤ ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-σ) := hpart
      _ = ∑ n ∈ Icc 1 M, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
          simp [hn0]
      _ ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) :=
          hsum_ite.sum_le_tsum (Icc 1 M) fun n _ => by
            split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  have htend : Tendsto (fun M : ℕ => (1 - ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1)) atTop
      (𝓝 (1 / (σ - 1))) := by
    have hpow : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (1 - σ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (show 0 < σ - 1 by linarith)).comp
        (by
          have : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          exact this) |> fun h => by
            convert h using 1; ext M; congr 1; ring
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    rw [sub_zero] at h1
    exact h1.div_const (σ - 1)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hfin⟩)

set_option maxHeartbeats 800000 in
/-- Mertens lower bound in the progression `p ≡ 1 (mod l)` for any prime `l`. -/
theorem mertens_ap_lower {l : ℕ} (hl : l.Prime) :
    ∃ C : ℝ, ∀ U : ℝ, 3 ≤ U →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (Real.log U) - C ≤
        ∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ) := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have hl_tot : l.totient = l - 1 := Nat.totient_prime hl
  have hd_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := by
    have := hl.two_le; exact_mod_cast (by omega : 0 < l - 1)
  -- Step 1: Uniform lower bound on `Real.log ‖LSeries χ σ‖` for `1 < σ ≤ 2` and `χ ≠ 1`
  have hchar_lb : ∀ χ : DirichletCharacter ℂ l, χ ≠ 1 →
      ∃ c : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 → c ≤ Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro χ hχ
    have hcont : Continuous (fun σ : ℝ => ‖DirichletCharacter.LFunction χ (σ : ℂ)‖) :=
      (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
        |>.norm
    have hcomp : IsCompact (Set.Icc (1 : ℝ) 2) := isCompact_Icc
    have hne : (Set.Icc (1 : ℝ) 2).Nonempty := ⟨1, by norm_num⟩
    obtain ⟨σ₀, hσ₀_mem, hσ₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hpos : 0 < ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖ := by
      rw [norm_pos_iff]
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using hσ₀_mem.1)
    refine ⟨Real.log ‖DirichletCharacter.LFunction χ (σ₀ : ℂ)‖, fun σ hσ1 hσ2 => ?_⟩
    rw [← DirichletCharacter.LFunction_eq_LSeries χ (by simpa using hσ1)]
    exact Real.log_le_log hpos (hσ₀_min ⟨hσ1.le, hσ2⟩)
  -- Step 2: Uniform lower bound for trivial character `χ = 1`
  have htriv_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - Real.log 2 ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
    intro σ hσ1 _hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    have hchg := DirichletCharacter.LSeries_changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) hre
    have h1eq : DirichletCharacter.changeLevel (one_dvd l) (1 : DirichletCharacter ℂ 1) =
        (1 : DirichletCharacter ℂ l) := map_one _
    rw [h1eq, hl.primeFactors, prod_singleton] at hchg
    have hL1 : LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) (σ : ℂ) = riemannZeta (σ : ℂ) := by
      rw [← LSeries_one_eq_riemannZeta hre]
      congr 1; ext n
      simp [MulChar.one_apply (isUnit_of_subsingleton _)]
    have h1l : (1 : DirichletCharacter ℂ 1) (l : ZMod 1) = 1 :=
      MulChar.one_apply (isUnit_of_subsingleton _)
    rw [hL1, h1l, one_mul] at hchg
    have hfac_lb : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (l : ℂ) ^ (-(σ : ℂ))‖ := by
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
      have hnorm : ‖(l : ℂ) ^ (-(σ : ℂ))‖ ≤ 1 / 2 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg l), Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        rw [Real.rpow_neg (Nat.cast_nonneg l)]
        calc ((l : ℝ) ^ σ)⁻¹ ≤ ((2 : ℝ) ^ σ)⁻¹ := by gcongr
          _ ≤ ((2 : ℝ) ^ (1 : ℝ))⁻¹ := by gcongr; norm_num
          _ = 1 / 2 := by norm_num
      have htri := norm_sub_norm_le (1 : ℂ) ((l : ℂ) ^ (-(σ : ℂ)))
      rw [norm_one] at htri
      linarith
    have hzeta := riemannZeta_norm_ge hσ1
    have hprod_lb : (1 / (σ - 1)) / 2 ≤ ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := by
      rw [hchg, norm_mul]
      have h := mul_le_mul hzeta hfac_lb (by norm_num) (norm_nonneg _)
      linarith
    have hpos : 0 < (1 / (σ - 1)) / 2 := by
      have : 0 < σ - 1 := by linarith
      positivity
    calc Real.log (1 / (σ - 1)) - Real.log 2
        = Real.log ((1 / (σ - 1)) / 2) := (Real.log_div (by positivity) (by norm_num)).symm
      _ ≤ Real.log ‖LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ l) n) (σ : ℂ)‖ := Real.log_le_log hpos hprod_lb
  -- Aggregate lower bound over all characters mod `l`
  choose cχ hcχ using fun χ : {χ : DirichletCharacter ℂ l // χ ≠ 1} => hchar_lb χ.1 χ.2
  let C_char : ℝ := Real.log 2 + ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|
  have hsum_log_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Real.log (1 / (σ - 1)) - C_char ≤
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
    intro σ hσ1 hσ2
    rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ l))]
    have htriv := htriv_lb σ hσ1 hσ2
    have hrest : -(∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, |cχ χ|) ≤
        ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ := by
      rw [← sum_neg_distrib]
      have hbij : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ l), Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ∑ χ : {χ : DirichletCharacter ℂ l // χ ≠ 1}, Real.log ‖LSeries (fun n : ℕ => χ.1 n) (σ : ℂ)‖ := by
        symm
        refine Finset.sum_bij (fun χ _ => χ.1) (fun χ _ => mem_erase.mpr ⟨χ.2, mem_univ _⟩)
          (fun a _ b _ h => Subtype.ext h)
          (fun χ hχ => ⟨⟨χ, (mem_erase.mp hχ).1⟩, mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hbij]
      exact sum_le_sum fun χ _ => (neg_abs_le (cχ χ)).trans (hcχ χ σ hσ1 hσ2)
    dsimp [C_char]
    linarith
  -- Step 3: Relate `∑_χ log ‖LSeries χ σ‖` to `∑_{p ≡ 1 (mod l)} 1 / p^σ`
  have hprime_tsum_lb : ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - (C_char / ((l - 1 : ℕ) : ℝ) + 2) ≤
        ∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
    intro σ hσ1 hσ2
    have hre : 1 < (σ : ℂ).re := by simpa using hσ1
    -- For each `χ`, `Real.log ‖LSeries χ σ‖ = (LSeries (fun n => χ n * Λ n / log n) σ).re`
    have hlog_eq (χ : DirichletCharacter ℂ l) :
        Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          (LSeries (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ)).re := by
      rw [← DirichletCharacter.LSeries_eq_exp_LSeries χ hre, Complex.norm_exp, Real.log_exp]
    have hsumm_term (χ : DirichletCharacter ℂ l) :
        Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ) / (Real.log n : ℂ)) (σ : ℂ) n) := by
      have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
        have h := Real.summable_nat_rpow_inv.mpr hσ1
        exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) ^ (-σ)) h1 fun n => ?_
      by_cases hn : n = 0
      · simp [hn]; exact Real.rpow_nonneg le_rfl _
      · by_cases hn1 : n = 1
        · simp [hn1]
        · simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hΛ_le : |Λ n| ≤ Real.log (n : ℝ) := by
            rw [abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log
          have hdiv_le : ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| ≤ 1 := by
            rw [abs_of_pos hlog_pos, div_le_one hlog_pos]
            calc ‖χ n‖ * |Λ n| ≤ 1 * Real.log (n : ℝ) :=
                  mul_le_mul (χ.norm_le_one _) hΛ_le (abs_nonneg _) zero_le_one
              _ = Real.log (n : ℝ) := one_mul _
          have hden : ‖(n : ℂ) ^ (σ : ℂ)‖ = (n : ℝ) ^ σ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          rw [hden, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          calc ‖χ n‖ * |Λ n| / |Real.log (n : ℝ)| * ((n : ℝ) ^ σ)⁻¹
              ≤ 1 * ((n : ℝ) ^ σ)⁻¹ := mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = ((n : ℝ) ^ σ)⁻¹ := one_mul _
    -- Sum over `χ`
    have hsum_orth :
        ∑ χ : DirichletCharacter ℂ l, Real.log ‖LSeries (fun n : ℕ => χ n) (σ : ℂ)‖ =
          ((l - 1 : ℕ) : ℝ) * ∑' n : ℕ,
            if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 := by
      simp_rw [hlog_eq, LSeries]
      rw [← Complex.re_sum, ← Summable.tsum_finsetSum (fun χ _ => hsumm_term χ)]
      have hinner (n : ℕ) :
          ∑ χ : DirichletCharacter ℂ l,
            LSeries.term (fun m : ℕ => χ m * (Λ m : ℂ) / (Real.log m : ℂ)) (σ : ℂ) n =
          ((((l - 1 : ℕ) : ℝ) * (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) : ℝ) : ℂ) := by
        by_cases hn : n = 0
        · simp [hn]
        · simp only [LSeries.term_of_ne_zero hn]
          have hpull : ∑ χ : DirichletCharacter ℂ l,
              (χ n * (Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ) =
              (∑ χ : DirichletCharacter ℂ l, χ n) *
                (((Λ n : ℂ) / (Real.log n : ℂ)) / (n : ℂ) ^ (σ : ℂ)) := by
            rw [sum_mul]; refine sum_congr rfl fun χ _ => by ring
          rw [hpull, DirichletCharacter.sum_characters_eq ℂ (n : ZMod l), hl_tot]
          have hmod_iff : (n : ZMod l) = 1 ↔ n % l = 1 := by
            rw [show (1 : ZMod l) = ((1 : ℕ) : ZMod l) by simp, ZMod.natCast_eq_natCast_iff',
              Nat.mod_eq_of_lt hl.one_lt]
          by_cases hm : n % l = 1
          · rw [if_pos (hmod_iff.mpr hm), if_pos hm]
            rw [← Complex.ofReal_natCast (n := n), ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              Real.rpow_neg (Nat.cast_nonneg n)]
            push_cast
            ring
          · rw [if_neg (mt hmod_iff.mp hm), if_neg hm]; simp
      simp_rw [hinner]
      rw [← Complex.ofReal_tsum, Complex.ofReal_re, tsum_mul_left]
    -- Split `n` into primes and prime powers `p^k` (`k ≥ 2`)
    have hsplit_pp :
        (∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
          (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) + 2 := by
      have hf_summ : Summable (fun n : ℕ =>
          if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        refine Summable.of_nonneg_of_le (fun n => by
          split_ifs
          · by_cases hn : n ≤ 1
            · interval_cases n <;> simp
            · exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) (by positivity)
          · exact le_rfl) (fun n => ?_) h1
        split_ifs
        · by_cases hn : n ≤ 1
          · interval_cases n
            · simp; positivity
            · simp
          · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                    ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
              _ = (n : ℝ) ^ (-σ) := one_mul _
        · positivity
      have hp_summ : Summable (fun p : ℕ =>
          if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
        have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
          have h := Real.summable_nat_rpow_inv.mpr hσ1
          exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
        exact Summable.of_nonneg_of_le
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
          (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
      -- Bound every finite sum over `n ∈ range N` by prime part + non-prime-power tail `≤ 2`
      apply hf_summ.tsum_le_of_sum_range_le
      intro N
      let S1 := (range N).filter Nat.Prime
      let S2 := (range N).filter (fun n => ¬ n.Prime)
      have hpart : (∑ n ∈ range N, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
          (∑ n ∈ S1, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) +
          (∑ n ∈ S2, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) :=
        (sum_filter_add_sum_filter_not (range N) Nat.Prime _).symm
      rw [hpart]
      apply add_le_add
      · -- Prime terms `n ∈ S1`
        have h1 : ∑ n ∈ S1, (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) =
            ∑ p ∈ S1, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0 := by
          refine sum_congr rfl fun n hn => ?_
          have hnpr : n.Prime := (mem_filter.mp hn).2
          have hlog_ne : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hnpr.one_lt)).ne'
          by_cases hm : n % l = 1
          · rw [if_pos hm, if_pos ⟨hnpr, hm⟩, vonMangoldt_apply_prime hnpr, div_self hlog_ne, one_mul]
          · rw [if_neg hm, if_neg (by tauto)]
        rw [h1]
        exact hp_summ.sum_le_tsum S1 fun p _ => by split_ifs <;> positivity
      · -- Non-prime prime powers `p^k` (`k ≥ 2`)
        have hpp_le : ∀ n ∈ S2,
            (if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0) ≤
              if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0 := by
          intro n hn
          have hnp : ¬ n.Prime := (mem_filter.mp hn).2
          by_cases hpp : IsPrimePow n
          · simp only [hpp, hnp, not_false_eq_true, and_self, ↓reduceIte]
            split_ifs
            · have hn2 : 2 ≤ n := hpp.two_le
              have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
              calc (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ)
                  ≤ 1 * (n : ℝ) ^ (-σ) := mul_le_mul_of_nonneg_right
                      ((div_le_one hlog_pos).mpr vonMangoldt_le_log) (by positivity)
                _ = (n : ℝ) ^ (-σ) := one_mul _
                _ ≤ (n : ℝ) ^ (-(1 : ℝ)) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
            · positivity
          · simp only [hpp, false_and, ↓reduceIte]
            split_ifs
            · rw [vonMangoldt_eq_zero_iff.mpr hpp]; simp
            · exact le_rfl
        have hS2_le : ∑ n ∈ S2, (if IsPrimePow n ∧ ¬ n.Prime then (n : ℝ) ^ (-(1 : ℝ)) else 0) ≤ 2 := by
          -- Every non-prime prime power `n < N` is `p ^ (k + 2)` with `p < N`, `k < N`
          have hsub : S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime) ⊆
              ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)) := by
            intro n hn
            obtain ⟨hnS2, hpp, hnp⟩ := mem_filter.mp hn
            have hnN : n < N := mem_range.mp (mem_filter.mp hnS2).1
            rw [isPrimePow_nat_iff] at hpp
            obtain ⟨p, k, hp, hk, rfl⟩ := hpp
            have hk2 : 2 ≤ k := by
              by_contra! hlt
              have hk1 : k = 1 := by omega
              subst hk1; exact hnp (by simpa using hp)
            refine mem_image.mpr ⟨(p, k - 2), mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨?_, hp⟩,
              mem_range.mpr ?_⟩, by congr 1; omega⟩
            · exact lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hnN
            · have h2k : k < 2 ^ k := Nat.lt_two_pow_self
              have hpk : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
              omega
          rw [← sum_filter]
          calc ∑ n ∈ S2.filter (fun n => IsPrimePow n ∧ ¬ n.Prime), (n : ℝ) ^ (-(1 : ℝ))
              ≤ ∑ n ∈ ((Nat.primesBelow N) ×ˢ (range N)).image (fun pk : ℕ × ℕ => pk.1 ^ (pk.2 + 2)),
                  (n : ℝ) ^ (-(1 : ℝ)) :=
                sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ ≤ ∑ pk ∈ (Nat.primesBelow N) ×ˢ (range N),
                  (((pk.1 ^ (pk.2 + 2) : ℕ) : ℝ) ^ (-(1 : ℝ))) :=
                sum_image_le_of_nonneg (f := fun n : ℕ => (n : ℝ) ^ (-(1 : ℝ))) fun _ _ => by positivity
            _ = ∑ p ∈ Nat.primesBelow N, ∑ k ∈ range N, ((p : ℝ)⁻¹ ^ (k + 2)) := by
                rw [sum_product]
                refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
                rw [Real.rpow_neg_one, Nat.cast_pow, inv_pow]
            _ ≤ ∑ p ∈ Nat.primesBelow N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
                refine sum_le_sum fun p hp => ?_
                have hpr := Nat.prime_of_mem_primesBelow hp
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
                have hshift : ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ (k + 2) =
                    ((p : ℝ)⁻¹) ^ 2 * ∑ k ∈ range N, ((p : ℝ)⁻¹) ^ k := by
                  rw [mul_sum]; refine sum_congr rfl fun k _ => by rw [pow_add]; ring
                rw [hshift, geom_sum_eq hp_inv_lt.ne]
                have h1 : (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) ≤ 1 / (1 - (p : ℝ)⁻¹) :=
                  div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p)) N])
                    (by linarith)
                have h2 : (((p : ℝ)⁻¹) ^ N - 1) / ((p : ℝ)⁻¹ - 1) =
                    (1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹) := by
                  rw [← neg_div_neg_eq]; congr 1 <;> ring
                rw [h2]
                calc ((p : ℝ)⁻¹) ^ 2 * ((1 - ((p : ℝ)⁻¹) ^ N) / (1 - (p : ℝ)⁻¹))
                    ≤ ((p : ℝ)⁻¹) ^ 2 * (1 / (1 - (p : ℝ)⁻¹)) :=
                      mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]
            _ ≤ ∑ m ∈ Icc 2 (N + 2), (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
                apply sum_le_sum_of_subset_of_nonneg
                · intro p hp
                  obtain ⟨hpN, hpr⟩ := Nat.mem_primesBelow.mp hp
                  exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
                · intro m hm _
                  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
                  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
                  positivity
            _ ≤ 2 := by
                have htel : ∀ M : ℕ, 2 ≤ M →
                    ∑ m ∈ Icc 2 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
                  intro M hM
                  induction M, hM using Nat.le_induction with
                  | base => norm_num
                  | succ k hk ih =>
                    rw [show Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) by
                      ext m; simp only [mem_Icc, mem_insert]; omega]
                    rw [sum_insert (by simp), ih]
                    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
                    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                    push_cast; field_simp [hk0, hk1]; ring
                rw [htel (N + 2) (by omega)]
                have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
                linarith
        exact (sum_le_sum hpp_le).trans hS2_le
    have h1 := hsum_log_lb σ hσ1 hσ2
    rw [hsum_orth] at h1
    have h2 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) ≤
        ∑' n : ℕ, if n % l = 1 then (Λ n / Real.log (n : ℝ)) * (n : ℝ) ^ (-σ) else 0 :=
      (div_le_iff₀' hd_pos).mpr h1
    have h3 : (Real.log (1 / (σ - 1)) - C_char) / ((l - 1 : ℕ) : ℝ) =
        (1 / ((l - 1 : ℕ) : ℝ)) * Real.log (1 / (σ - 1)) - C_char / ((l - 1 : ℕ) : ℝ) := by ring
    linarith [h2, h3, hsplit_pp]
  -- Step 4: Set `σ = 1 + 1 / log U` and bound tail `p > U` via `sum_prime_log_div_rpow_le`
  refine ⟨C_char / ((l - 1 : ℕ) : ℝ) + 14, fun U hU => ?_⟩
  have hlogU_gt1 : 1 < Real.log U := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he.trans_le hU)
  let σ : ℝ := 1 + 1 / Real.log U
  have hσ1 : 1 < σ := by dsimp [σ]; linarith [show (0 : ℝ) < 1 / Real.log U by positivity]
  have hσ2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log U ≤ 1 := (div_le_one (by linarith)).mpr hlogU_gt1.le
    linarith
  have hσ_sub : 1 / (σ - 1) = Real.log U := by
    dsimp [σ]; field_simp [(by linarith : Real.log U ≠ 0)]; ring
  have hlb := hprime_tsum_lb σ hσ1 hσ2
  rw [hσ_sub] at hlb
  -- Every finite sum of `1_{p prime, p ≡ 1 (l)} p^{-σ}` is bounded by `∑_{p ≤ U, p ≡ 1(l)} 1/p + 12`
  have hp_summ : Summable (fun p : ℕ =>
      if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) := by
    have h1 : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
      have h := Real.summable_nat_rpow_inv.mpr hσ1
      exact h.congr fun n => by rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact Summable.of_nonneg_of_le
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _)
      (fun p => by split_ifs <;> first | exact le_rfl | exact Real.rpow_nonneg (Nat.cast_nonneg p) _) h1
  have htsum_ub : (∑' p : ℕ, if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) ≤
      (∑ p ∈ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1), (1 : ℝ) / (p : ℝ)) + 12 := by
    apply hp_summ.tsum_le_of_sum_range_le
    intro N
    let F := (range N).filter (fun p => p.Prime ∧ p % l = 1)
    have hrew : ∑ p ∈ range N, (if p.Prime ∧ p % l = 1 then (p : ℝ) ^ (-σ) else 0) =
        ∑ p ∈ F, (p : ℝ) ^ (-σ) := (sum_filter _ _).symm
    rw [hrew]
    let F_lo := F.filter (fun p => p ≤ ⌊U⌋₊)
    let F_hi := F.filter (fun p => ¬ p ≤ ⌊U⌋₊)
    rw [← sum_filter_add_sum_filter_not F (fun p => p ≤ ⌊U⌋₊)]
    apply add_le_add
    · -- `p ≤ U`: `p^(-σ) ≤ 1 / p`
      have hle_lo : ∑ p ∈ F_lo, (p : ℝ) ^ (-σ) ≤ ∑ p ∈ F_lo, (1 : ℝ) / (p : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2.1
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpr.one_lt.le) (by linarith)
      have hsub : F_lo ⊆ (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun p => p % l = 1) := by
        intro p hp
        obtain ⟨hpF, hple⟩ := mem_filter.mp hp
        obtain ⟨_, hpr, hmod⟩ := mem_filter.mp hpF
        exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hple, hpr⟩, hmod⟩
      exact hle_lo.trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    · -- `p > U`: `p^(-σ) ≤ (log p / p^σ) / log U`, summed `≤ 12`
      have hhi_pr : ∀ p ∈ F_hi, p.Prime := fun p hp =>
        (mem_filter.mp (mem_filter.mp hp).1).2.1
      have hhi_le : ∀ p ∈ F_hi,
          (p : ℝ) ^ (-σ) ≤ (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := by
        intro p hp
        have hgt : U < (p : ℝ) := by
          have h1 : ⌊U⌋₊ < p := by have := (mem_filter.mp hp).2; omega
          exact (Nat.lt_floor_add_one U).trans_le (by exact_mod_cast h1)
        have hlog_ge : Real.log U ≤ Real.log (p : ℝ) := Real.log_le_log (by linarith) hgt.le
        rw [Real.rpow_neg (Nat.cast_nonneg _), ← one_div]
        rw [le_div_iff₀ (by linarith), div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right hlog_ge (by positivity)
      calc ∑ p ∈ F_hi, (p : ℝ) ^ (-σ)
          ≤ ∑ p ∈ F_hi, (Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := sum_le_sum hhi_le
        _ = (∑ p ∈ F_hi, Real.log (p : ℝ) / (p : ℝ) ^ σ) / Real.log U := (sum_div ..).symm
        _ ≤ (12 / (σ - 1)) / Real.log U :=
            div_le_div_of_nonneg_right (sum_prime_log_div_rpow_le hσ1 hσ2 F_hi hhi_pr) (by linarith)
        _ = 12 := by
            have : σ - 1 = 1 / Real.log U := by dsimp [σ]; ring
            rw [this]; field_simp [(by linarith : Real.log U ≠ 0)]
  linarith

end MertensAP

section RankinSieve

/-- Expanding a finite product `∏_{p ∈ S} (1 + f p)` over subsets `T ⊆ S`. -/
private lemma prod_one_add_eq_sum_powerset {S : Finset ℕ} (f : ℕ → ℝ) :
    ∏ p ∈ S, (1 + f p) = ∑ T ∈ S.powerset, ∏ p ∈ T, f p := by
  have h : ∏ p ∈ S, (1 + f p) = ∏ p ∈ S, (f p + 1) := prod_congr rfl fun _ _ => add_comm _ _
  rw [h, Finset.prod_add f (fun _ => (1 : ℝ)) S]
  refine sum_congr rfl fun T _ => by simp

set_option maxHeartbeats 800000 in
/-- Truncated squarefree sieve-sum lower bound via Rankin's trick and Mertens in AP. -/
theorem rankin_sieve_sum_lower {l : ℕ} (hl : l.Prime) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Z : ℕ), 10 ≤ Z → ∀ (Bad : Finset ℕ),
      (c * Real.log (Z : ℝ)) /
        (∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1), (1 + ((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
      ∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad),
        ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ)) := by
  obtain ⟨C_mert, hMert⟩ := mertens_ap_lower hl
  let d : ℕ := l - 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have := hl.two_le; dsimp [d]; exact_mod_cast (by omega : 0 < l - 1)
  -- Choose `α = 1 / (20 * d + 1)` so `e^(6 * e * d + ...) * Z^(-1/(α log Z)) ≤ 1/2`
  let α : ℝ := 1 / (24 * (d : ℝ) + 1)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by have := hl.two_le; omega)
    linarith
  -- Constant `C_sq = d^2` bounds `∑_{r prime} (d/r)^2 / 2`
  have hsq_sum : ∀ S : Finset ℕ, (∀ r ∈ S, r.Prime) →
      ∑ r ∈ S, (((d : ℝ) / (r : ℝ)) ^ 2) / 2 ≤ (d : ℝ) ^ 2 := by
    intro S hS
    have hsub : S ⊆ Icc 1 (S.sup id + 1) := by
      intro r hr
      exact mem_Icc.mpr ⟨(hS r hr).pos, Nat.le_succ_of_le (le_sup (f := id) hr)⟩
    have h2 : ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
      calc ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2
          ≤ ∑ r ∈ Icc 1 (S.sup id + 1), (1 : ℝ) / (r : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 2 := by
            have htel : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
              intro n hn
              induction n, hn using Nat.le_induction with
              | base => norm_num
              | succ t ht ih =>
                rw [show Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) by
                  ext m; simp only [mem_Icc, mem_insert]; omega]
                rw [sum_insert (by simp)]
                have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
                have hstep : 1 / ((t + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ) := by
                  push_cast
                  rw [div_sub_div _ _ ht0.ne' (by positivity)]
                  have : (1 : ℝ) * (t + 1) - t * 1 = 1 := by ring
                  rw [this]; gcongr; nlinarith
                linarith
            have := htel (S.sup id + 1) (by omega)
            have : (0 : ℝ) ≤ 1 / ((S.sup id + 1 : ℕ) : ℝ) := by positivity
            linarith
    calc ∑ r ∈ S, (((d : ℝ) / (r : ℝ)) ^ 2) / 2
        = ((d : ℝ) ^ 2 / 2) * ∑ r ∈ S, (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
      _ ≤ ((d : ℝ) ^ 2 / 2) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (d : ℝ) ^ 2 := by ring
  -- Pick `Z₀` large enough that `(Z : ℝ)^α ≥ 3` and `Real.log ((Z : ℝ)^α) ≥ 1`
  let Z₀ : ℕ := max 10 (⌈Real.exp (2 / α)⌉₊ + 1)
  have hc_pos : 0 < min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
      (1 / Real.log (Z₀ : ℝ)) := by
    have hZ0 : (10 : ℝ) ≤ Z₀ := by exact_mod_cast le_max_left 10 _
    have hlogZ0 : 0 < Real.log (Z₀ : ℝ) := Real.log_pos (by linarith)
    exact lt_min (by positivity) (by positivity)
  refine ⟨min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
    (1 / Real.log (Z₀ : ℝ)), hc_pos, fun Z hZ10 Bad => ?_⟩
  let D : ℝ := ∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1), (1 + (d : ℝ) / (r : ℝ))
  have hD_ge1 : 1 ≤ D := one_le_prod fun r _ => by
    linarith [show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity]
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  let S_trunc := (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad)
  have h1_mem : 1 ∈ S_trunc := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, by simp⟩
  have hS_ge1 : (1 : ℝ) ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
    calc (1 : ℝ) = ∏ r ∈ (1 : ℕ).primeFactors, ((d : ℝ) / (r : ℝ)) := by simp
      _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
          single_le_sum (f := fun m : ℕ => ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)))
            (fun m _ => prod_nonneg fun r _ => by positivity) h1_mem
  by_cases hZ_small : Z < Z₀
  · -- Small `Z < Z₀`: trivial since `1 ∈ S_trunc` gives RHS `≥ 1` and LHS `≤ 1`
    have hlog_le : Real.log (Z : ℝ) ≤ Real.log (Z₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) (by exact_mod_cast hZ_small.le)
    have hZ0 : (10 : ℝ) ≤ Z₀ := by exact_mod_cast le_max_left 10 _
    have hlogZ0 : 0 < Real.log (Z₀ : ℝ) := Real.log_pos (by linarith)
    have hmin_le : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) ≤ 1 / Real.log (Z₀ : ℝ) := min_le_right _ _
    have hnum_le1 : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ) ≤ 1 := by
      calc _ ≤ (1 / Real.log (Z₀ : ℝ)) * Real.log (Z₀ : ℝ) :=
            mul_le_mul hmin_le hlog_le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Z)))
              (by positivity)
        _ = 1 := by field_simp [hlogZ0.ne']
    have hdiv_le1 : (min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ)) / D ≤ 1 := by
      rw [div_le_one hD_pos]; exact hnum_le1.trans hD_ge1
    exact hdiv_le1.trans hS_ge1
  · -- Large `Z ≥ Z₀`: Rankin's trick with `U = Z^α`
    push Not at hZ_small
    have hZ_pos : (0 : ℝ) < (Z : ℝ) := by exact_mod_cast (by omega : 0 < Z)
    let U : ℝ := (Z : ℝ) ^ α
    have hlogZ_ge : 2 / α ≤ Real.log (Z : ℝ) := by
      have h1 : Real.exp (2 / α) ≤ (Z₀ : ℝ) := by
        have hce : Real.exp (2 / α) ≤ (⌈Real.exp (2 / α)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈Real.exp (2 / α)⌉₊ : ℝ) ≤ Z₀ := by
          exact_mod_cast (Nat.le_succ _).trans (le_max_right 10 _)
        linarith
      have h2 : Real.exp (2 / α) ≤ (Z : ℝ) := h1.trans (by exact_mod_cast hZ_small)
      have := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at this
    have hlogU_eq : Real.log U = α * Real.log (Z : ℝ) := by
      dsimp [U]; rw [Real.log_rpow hZ_pos]
    have hlogU_ge2 : 2 ≤ Real.log U := by
      rw [hlogU_eq]
      have := (div_le_iff₀' hα_pos).mp hlogZ_ge
      linarith
    have hU_ge3 : 3 ≤ U := by
      have he2 : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc (3 : ℝ) ≤ Real.exp 2 := he2
        _ ≤ Real.exp (Real.log U) := Real.exp_le_exp.mpr hlogU_ge2
        _ = U := Real.exp_log (by dsimp [U]; positivity)
    let Pr : Finset ℕ := (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun r => r % l = 1 ∧ r ∉ Bad)
    let P_full : ℝ := ∏ r ∈ Pr, (1 + (d : ℝ) / (r : ℝ))
    have hP_pos : 0 < P_full := prod_pos fun r _ => by positivity
    -- Expand `P_full` as sum over `T ∈ Pr.powerset`, split into `∏ T ≤ Z` and `∏ T > Z`
    have hP_exp : P_full = ∑ T ∈ Pr.powerset, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) :=
      prod_one_add_eq_sum_powerset _
    let PS_le := Pr.powerset.filter (fun T => ∏ r ∈ T, r ≤ Z)
    let PS_gt := Pr.powerset.filter (fun T => ¬ ∏ r ∈ T, r ≤ Z)
    have hPS_le_le_S : ∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤
        ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
      -- Map `T ↦ ∏ r ∈ T, r` is injective into `S_trunc`
      have hmap : ∀ T ∈ PS_le, (∏ r ∈ T, r) ∈ S_trunc := by
        intro T hT
        obtain ⟨hTsub, hprod_le⟩ := mem_filter.mp hT
        have hTPr : T ⊆ Pr := mem_powerset.mp hTsub
        have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
          Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
        have hprod_pos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
        have hsq : Squarefree (∏ r ∈ T, r) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          -- If `p^2 ∣ ∏ T`, since `T` is a set of distinct primes, impossible
          have hpT : p ∈ T := by
            have hd : p ∣ ∏ r ∈ T, r := (dvd_mul_left p p).trans hp2
            obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
            exact (Nat.prime_dvd_prime_iff_eq hp (hTprime r hrT)).mp hpr ▸ hrT
          rw [← mul_prod_erase T (fun r => r) hpT] at hp2
          have hp_er : p ∣ ∏ r ∈ T.erase p, r := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
          obtain ⟨r, hr_er, hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_er
          have hne : r ≠ p := (mem_erase.mp hr_er).1
          have hrpr : r.Prime := hTprime r (mem_erase.mp hr_er).2
          exact hne ((Nat.prime_dvd_prime_iff_eq hp hrpr).mp hpr).symm
        have hpf : (∏ r ∈ T, r).primeFactors = T := by
          ext r
          rw [Nat.mem_primeFactors_of_ne_zero hprod_pos.ne']
          constructor
          · rintro ⟨hr, hdvd⟩
            obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
            exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
          · intro hrT
            exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, hsq, ?_⟩
        rw [hpf]
        intro r hrT
        exact (mem_filter.mp (hTPr hrT)).2
      have hinj : Set.InjOn (fun T : Finset ℕ => ∏ r ∈ T, r) (PS_le : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 heq
        have hpf_eq : ∀ T ∈ PS_le, (∏ r ∈ T, r).primeFactors = T := fun T hT => by
          have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
          have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
            Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
          have hpos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
          ext r
          rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
          constructor
          · rintro ⟨hr, hdvd⟩
            obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
            exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
          · intro hrT; exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
        dsimp only at heq
        rw [← hpf_eq T1 hT1, ← hpf_eq T2 hT2, heq]
      have hpf_id : ∀ T ∈ PS_le, (∏ r ∈ T, r).primeFactors = T := fun T hT => by
        have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
        have hTprime : ∀ r ∈ T, r.Prime := fun r hr =>
          Nat.prime_of_mem_primesBelow (mem_filter.mp (hTPr hr)).1
        have hpos : 0 < ∏ r ∈ T, r := prod_pos fun r hr => (hTprime r hr).pos
        ext r
        rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
        constructor
        · rintro ⟨hr, hdvd⟩
          obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
          exact (Nat.prime_dvd_prime_iff_eq hr (hTprime q hqT)).mp hrq ▸ hqT
        · intro hrT; exact ⟨hTprime r hrT, dvd_prod_of_mem id hrT⟩
      calc ∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
          = ∑ T ∈ PS_le, ∏ r ∈ (∏ q ∈ T, q).primeFactors, ((d : ℝ) / (r : ℝ)) :=
            sum_congr rfl fun T hT => by rw [hpf_id T hT]
        _ = ∑ m ∈ PS_le.image (fun T => ∏ r ∈ T, r), ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
            (Finset.sum_image (f := fun m : ℕ => ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ))) hinj).symm
        _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) fun _ _ _ =>
              prod_nonneg fun _ _ => by positivity
    -- Rankin tail bound: `∑ T ∈ PS_gt, ... ≤ (1 / 2) * P_full`
    let σ : ℝ := 1 / Real.log U
    have hσ_pos : 0 < σ := by dsimp [σ]; exact div_pos zero_lt_one (by linarith)
    have htail : ∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤ (1 / 2 : ℝ) * P_full := by
      have hterm_le : ∀ T ∈ PS_gt,
          ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) ≤
            (Z : ℝ) ^ (-σ) * ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) := by
        intro T hT
        have hgt : Z < ∏ r ∈ T, r := by have := (mem_filter.mp hT).2; omega
        have hTPr : T ⊆ Pr := mem_powerset.mp (mem_filter.mp hT).1
        have hprod_ge : (Z : ℝ) ≤ ((∏ r ∈ T, r : ℕ) : ℝ) := by exact_mod_cast hgt.le
        have hpow_ge : (1 : ℝ) ≤ (Z : ℝ) ^ (-σ) * (((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) := by
          rw [Real.rpow_neg hZ_pos.le, inv_mul_eq_div, one_le_div (by positivity)]
          exact Real.rpow_le_rpow hZ_pos.le hprod_ge hσ_pos.le
        have hprod_rpow : (((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) = ∏ r ∈ T, (r : ℝ) ^ σ := by
          rw [Nat.cast_prod, Real.finsetProd_rpow T _ (fun r _ => Nat.cast_nonneg r)]
        rw [prod_mul_distrib, ← hprod_rpow]
        calc ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
            = 1 * ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) := (one_mul _).symm
          _ ≤ ((Z : ℝ) ^ (-σ) * ((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) * ∏ r ∈ T, ((d : ℝ) / (r : ℝ)) :=
              mul_le_mul_of_nonneg_right hpow_ge (prod_nonneg fun _ _ => by positivity)
          _ = (Z : ℝ) ^ (-σ) * ((∏ r ∈ T, ((d : ℝ) / (r : ℝ))) * ((∏ r ∈ T, r : ℕ) : ℝ) ^ σ) := by ring
      have hratio : (∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ)) / P_full ≤
          Real.exp (24 * (d : ℝ)) := by
        dsimp [P_full]
        rw [← prod_div_distrib]
        have hfac : ∀ r ∈ Pr,
            (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)) ≤
              Real.exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) := by
          intro r hr
          have hrm := Nat.mem_primesBelow.mp (mem_filter.mp hr).1
          have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hrm.2.pos
          have hr_le : (r : ℝ) ≤ U := by
            have : r ≤ ⌊U⌋₊ := by omega
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
          have hσlog : σ * Real.log (r : ℝ) ≤ 1 := by
            dsimp [σ]
            rw [one_div_mul_eq_div, div_le_one (by linarith)]
            exact Real.log_le_log hr_pos hr_le
          have hr_sub : (r : ℝ) ^ σ - 1 ≤ 3 * σ * Real.log (r : ℝ) := by
            rw [Real.rpow_def_of_pos hr_pos, mul_comm (Real.log (r : ℝ)) σ]
            set t := σ * Real.log (r : ℝ)
            have ht_nn : 0 ≤ t := mul_nonneg hσ_pos.le (Real.log_nonneg (by exact_mod_cast hrm.2.one_lt.le))
            have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
              have h1t : 1 - t ≤ (Real.exp t)⁻¹ := by
                have := Real.add_one_le_exp (-t)
                rw [Real.exp_neg] at this
                linarith
              have hexp_pos : 0 < Real.exp t := Real.exp_pos t
              have h3 : (1 - t) * Real.exp t ≤ 1 := by
                have := mul_le_mul_of_nonneg_right h1t hexp_pos.le
                rwa [inv_mul_cancel₀ hexp_pos.ne'] at this
              linarith
            have h3 : Real.exp t ≤ 3 :=
              (Real.exp_le_exp.mpr hσlog).trans (by linarith [Real.exp_one_lt_d9])
            nlinarith
          have h1 : (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)) ≤
              1 + ((d : ℝ) / (r : ℝ)) * ((r : ℝ) ^ σ - 1) := by
            rw [div_le_iff₀ (by positivity)]
            have : (0 : ℝ) ≤ ((d : ℝ) / (r : ℝ)) ^ 2 * ((r : ℝ) ^ σ - 1) := by
              have : 1 ≤ (r : ℝ) ^ σ := Real.one_le_rpow (by exact_mod_cast hrm.2.one_lt.le) hσ_pos.le
              exact mul_nonneg (sq_nonneg _) (by linarith)
            nlinarith
          have h2 : 1 + ((d : ℝ) / (r : ℝ)) * ((r : ℝ) ^ σ - 1) ≤
              1 + 3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)) := by
            have hmul := mul_le_mul_of_nonneg_left hr_sub (show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity)
            have heq : (d : ℝ) / (r : ℝ) * (3 * σ * Real.log (r : ℝ)) =
                3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)) := by ring
            linarith
          exact (h1.trans h2).trans (by linarith [Real.add_one_le_exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ)))])
        calc ∏ r ∈ Pr, ((1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) / (1 + (d : ℝ) / (r : ℝ)))
            ≤ ∏ r ∈ Pr, Real.exp (3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) :=
              prod_le_prod (fun r _ => by positivity) hfac
          _ = Real.exp (∑ r ∈ Pr, 3 * (d : ℝ) * σ * (Real.log (r : ℝ) / (r : ℝ))) :=
              (Real.exp_sum Pr _).symm
          _ ≤ Real.exp (24 * (d : ℝ)) := by
              apply Real.exp_le_exp.mpr
              rw [← mul_sum]
              have hsub : Pr ⊆ Nat.primesBelow (⌊U⌋₊ + 1) := filter_subset _ _
              have hch := sum_prime_log_div_le (by linarith : 1 ≤ U)
              have hsum_le : ∑ r ∈ Pr, Real.log (r : ℝ) / (r : ℝ) ≤ 6 * Real.log U + 3 :=
                (sum_le_sum_of_subset_of_nonneg hsub fun r hr _ =>
                  div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hr).one_lt.le))
                    (Nat.cast_nonneg _)).trans hch
              have hσ_mul : σ * (6 * Real.log U + 3) ≤ 8 := by
                dsimp [σ]
                rw [one_div_mul_eq_div, div_le_iff₀ (by linarith)]
                linarith [hlogU_ge2]
              calc 3 * (d : ℝ) * σ * ∑ r ∈ Pr, Real.log (r : ℝ) / (r : ℝ)
                  ≤ 3 * (d : ℝ) * (σ * (6 * Real.log U + 3)) := by
                    rw [mul_assoc]
                    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le hσ_pos.le) (by positivity)
                _ ≤ 3 * (d : ℝ) * 8 := mul_le_mul_of_nonneg_left hσ_mul (by positivity)
                _ = 24 * (d : ℝ) := by ring
      have hZ_sig : (Z : ℝ) ^ (-σ) * Real.exp (24 * (d : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_def_of_pos hZ_pos, ← Real.exp_add]
        have hexp_eq : Real.log (Z : ℝ) * (-σ) + 24 * (d : ℝ) = -1 := by
          dsimp [σ]
          rw [hlogU_eq]
          have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
          have hlogZ_ne : Real.log (Z : ℝ) ≠ 0 := hlogZ_pos.ne'
          have h1 : Real.log (Z : ℝ) * (-(1 / (α * Real.log (Z : ℝ)))) = -(1 / α) := by
            field_simp [hα_pos.ne', hlogZ_ne]
          rw [h1]
          dsimp [α]
          field_simp [(by positivity : 24 * (d : ℝ) + 1 ≠ 0)]
          ring
        rw [hexp_eq, Real.exp_neg]
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
      calc ∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))
          ≤ ∑ T ∈ PS_gt, (Z : ℝ) ^ (-σ) * ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            sum_le_sum hterm_le
        _ = (Z : ℝ) ^ (-σ) * ∑ T ∈ PS_gt, ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            (mul_sum ..).symm
        _ ≤ (Z : ℝ) ^ (-σ) * ∑ T ∈ Pr.powerset, ∏ r ∈ T, (((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) :=
            mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
              prod_nonneg fun _ _ => by positivity) (by positivity)
        _ = (Z : ℝ) ^ (-σ) * ∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ) := by
            rw [prod_one_add_eq_sum_powerset]
        _ = (Z : ℝ) ^ (-σ) * ((∏ r ∈ Pr, (1 + ((d : ℝ) / (r : ℝ)) * (r : ℝ) ^ σ)) / P_full) * P_full := by
            field_simp [hP_pos.ne']
        _ ≤ ((Z : ℝ) ^ (-σ) * Real.exp (24 * (d : ℝ))) * P_full := by gcongr
        _ ≤ (1 / 2 : ℝ) * P_full := mul_le_mul_of_nonneg_right hZ_sig hP_pos.le
    have hS_ge_halfP : (1 / 2 : ℝ) * P_full ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := by
      have hsplit : P_full = (∑ T ∈ PS_le, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))) +
          (∑ T ∈ PS_gt, ∏ r ∈ T, ((d : ℝ) / (r : ℝ))) := by
        rw [hP_exp]; exact (sum_filter_add_sum_filter_not _ _ _).symm
      linarith
    -- Lower bound `P_full * D` using `mertens_ap_lower` and `log(1 + u) ≥ u - u^2 / 2`
    let Pr_all : Finset ℕ := (Nat.primesBelow (⌊U⌋₊ + 1)).filter (fun r => r % l = 1)
    have hP_mul_D : ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) ≤ P_full * D := by
      let Pr_bad := Pr_all.filter (fun r => r ∈ Bad)
      have hsplit : ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) =
          P_full * ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) := by
        have hPr_eq : Pr_all.filter (fun r => ¬ r ∈ Bad) = Pr := by
          ext r; simp only [Pr_all, Pr, mem_filter]; tauto
        rw [← prod_filter_mul_prod_filter_not Pr_all (fun r => r ∈ Bad), hPr_eq, mul_comm]
      rw [hsplit]
      apply mul_le_mul_of_nonneg_left _ hP_pos.le
      have hsub_bad : Pr_bad ⊆ Bad.filter (fun r => r.Prime ∧ r % l = 1) := by
        intro r hr
        obtain ⟨hr_all, hr_bad⟩ := mem_filter.mp hr
        obtain ⟨hr_pr, hr_mod⟩ := mem_filter.mp hr_all
        exact mem_filter.mpr ⟨hr_bad, Nat.prime_of_mem_primesBelow hr_pr, hr_mod⟩
      have hle_D : ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) ≤ D := by
        dsimp [D]
        rw [← Finset.prod_sdiff hsub_bad]
        have h1 : (1 : ℝ) ≤ ∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1) \ Pr_bad,
            (1 + (d : ℝ) / (r : ℝ)) :=
          one_le_prod fun r _ => by linarith [show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity]
        have h2 : (0 : ℝ) ≤ ∏ r ∈ Pr_bad, (1 + (d : ℝ) / (r : ℝ)) :=
          prod_nonneg fun r _ => by positivity
        nlinarith
      exact hle_D
    have hprod_all_lb : Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * Real.log U ≤
        ∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ)) := by
      have hlog_ge : ∀ r ∈ Pr_all,
          (d : ℝ) / (r : ℝ) - (((d : ℝ) / (r : ℝ)) ^ 2) / 2 ≤ Real.log (1 + (d : ℝ) / (r : ℝ)) := by
        intro r _
        set u := (d : ℝ) / (r : ℝ)
        have hu : 0 ≤ u := by positivity
        have hf_mono : MonotoneOn (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2)) (Set.Ici 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
          · exact ((continuous_const.add continuous_id).continuousOn.log fun t ht => by
              dsimp; have : (0 : ℝ) ≤ t := ht; linarith).sub
              (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2))
          · intro t ht
            have ht0 : 0 < t := by simpa [interior_Ici] using ht
            have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
              have := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
              simpa [one_div] using this
            have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
              have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
              have hval : (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t := by norm_num
              exact hval ▸ hd
            exact (h1.sub h2).differentiableAt.differentiableWithinAt
          · intro t ht
            have ht0 : 0 < t := by simpa [interior_Ici] using ht
            have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
              have := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
              simpa [one_div] using this
            have h2 : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t := by
              have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
              have hval : (1 : ℝ) - (2 : ℕ) * t ^ (2 - 1) / 2 = 1 - t := by norm_num
              exact hval ▸ hd
            have hd : HasDerivAt (fun t : ℝ => Real.log (1 + t) - (t - t ^ 2 / 2))
                (1 / (1 + t) - (1 - t)) t := h1.sub h2
            rw [hd.deriv]
            have : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by
              field_simp [(by linarith : 1 + t ≠ 0)]; ring
            rw [this]; positivity
        have h0 := hf_mono (Set.self_mem_Ici) hu hu
        simp only [add_zero, Real.log_one, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at h0
        linarith
      have hlog_prod : Real.log (∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ))) =
          ∑ r ∈ Pr_all, Real.log (1 + (d : ℝ) / (r : ℝ)) :=
        Real.log_prod fun r _ => by positivity
      have hm := hMert U hU_ge3
      have hsq := hsq_sum Pr_all fun r hr => Nat.prime_of_mem_primesBelow (mem_filter.mp hr).1
      have hsum_d : Real.log (Real.log U) - (d : ℝ) * C_mert ≤ ∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm hd_pos.le
        rw [mul_sum] at hmul
        have hlhs : (d : ℝ) * (1 / (d : ℝ) * Real.log (Real.log U) - C_mert) =
            Real.log (Real.log U) - (d : ℝ) * C_mert := by
          field_simp [hd_pos.ne']
        have hrhs : ∑ r ∈ Pr_all, (d : ℝ) * (1 / (r : ℝ)) = ∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ) :=
          sum_congr rfl fun r _ => by ring
        linarith
      have hlog_lb : Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2 ≤
          Real.log (∏ r ∈ Pr_all, (1 + (d : ℝ) / (r : ℝ))) := by
        rw [hlog_prod]
        calc Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2
            ≤ (∑ r ∈ Pr_all, (d : ℝ) / (r : ℝ)) - ∑ r ∈ Pr_all, (((d : ℝ) / (r : ℝ)) ^ 2) / 2 := by
              linarith
          _ = ∑ r ∈ Pr_all, ((d : ℝ) / (r : ℝ) - (((d : ℝ) / (r : ℝ)) ^ 2) / 2) :=
              (sum_sub_distrib ..).symm
          _ ≤ ∑ r ∈ Pr_all, Real.log (1 + (d : ℝ) / (r : ℝ)) := sum_le_sum hlog_ge
      have hexp := Real.exp_le_exp.mpr hlog_lb
      rw [Real.exp_log (prod_pos fun r _ => by positivity),
        show Real.log (Real.log U) - (d : ℝ) * C_mert - (d : ℝ) ^ 2 =
          (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) + Real.log (Real.log U) by ring,
        Real.exp_add, Real.exp_log (by linarith)] at hexp
      exact hexp
    have hP_lb : (Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * (α * Real.log (Z : ℝ))) / D ≤ P_full := by
      rw [div_le_iff₀ hD_pos, ← hlogU_eq]
      exact hprod_all_lb.trans hP_mul_D
    have hmin_le : min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
        (1 / Real.log (Z₀ : ℝ)) ≤ (1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α :=
      min_le_left _ _
    calc (min ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α)
          (1 / Real.log (Z₀ : ℝ)) * Real.log (Z : ℝ)) / D
        ≤ (((1 / 2 : ℝ) * Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * α) * Real.log (Z : ℝ)) / D := by
          gcongr
      _ = (1 / 2 : ℝ) * ((Real.exp (-(d : ℝ) * C_mert - (d : ℝ) ^ 2) * (α * Real.log (Z : ℝ))) / D) := by
          ring
      _ ≤ (1 / 2 : ℝ) * P_full := mul_le_mul_of_nonneg_left hP_lb (by norm_num)
      _ ≤ ∑ m ∈ S_trunc, ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ)) := hS_ge_halfP

end RankinSieve

end Erdos980Mertens

/-
# Cyclotomic Primary Elements, Stickelberger Factorization, and Eisenstein Reciprocity

For an odd prime `l` and `K = CyclotomicField l ℚ`, `R = 𝓞 K`:
1. Primary elements (`IsPrimary`): existence of `ζ^k * α` primary when `(ζ - 1) ∤ α`,
   and uniqueness up to `±1` for primary elements differing by a torsion unit.
2. `l`-th power residue symbol `powResSymb α 𝔭` and ideal extension `powResIdeal α 𝔞`.
3. Gauss sums `g_t` in `AdjoinRoot (Polynomial.cyclotomic p R)` for a degree-1 prime ideal `𝔭`:
   `Φ_𝔭 := g_1^l ∈ R`, `‖φ Φ_𝔭‖^2 = p^l`, `Φ_𝔭 ≡ -1 (mod l R)`, Stickelberger factorization,
   and Frobenius evaluation `powResIdeal Φ_𝔭 (span {q}) = powResSymb q 𝔭`.
4. Eisenstein Reciprocity (`eisenstein_reciprocity_deg1`) for primary `α ∈ R` whose ideal
   factors into degree-1 prime ideals coprime to `l * q`.
-/

namespace Erdos980Eisenstein

open Ideal NumberField RingOfIntegers Polynomial Finset
open scoped BigOperators Classical Pointwise

abbrev CycK (l : ℕ) := CyclotomicField l ℚ
abbrev CycR (l : ℕ) := 𝓞 (CycK l)

instance instIsCyclotomicCycK (l : ℕ) [hl : Fact l.Prime] :
    IsCyclotomicExtension {l} ℚ (CycK l) := by
  have : NeZero l := ⟨hl.out.ne_zero⟩
  have : NeZero (l : ℚ) := ⟨Nat.cast_ne_zero.mpr hl.out.ne_zero⟩
  exact CyclotomicField.isCyclotomicExtension l ℚ

instance instNumberFieldCycK (l : ℕ) [Fact l.Prime] : NumberField (CycK l) :=
  IsCyclotomicExtension.numberField {l} ℚ (CycK l)

noncomputable def zetaK (l : ℕ) [Fact l.Prime] : CycK l :=
  IsCyclotomicExtension.zeta l ℚ (CycK l)

lemma zetaK_spec (l : ℕ) [Fact l.Prime] : IsPrimitiveRoot (zetaK l) l :=
  IsCyclotomicExtension.zeta_spec l ℚ (CycK l)

noncomputable def zetaR (l : ℕ) [Fact l.Prime] : CycR l :=
  (zetaK_spec l).toInteger

lemma zetaR_spec (l : ℕ) [Fact l.Prime] : IsPrimitiveRoot (zetaR l) l :=
  (zetaK_spec l).toInteger_isPrimitiveRoot

noncomputable def lamR (l : ℕ) [Fact l.Prime] : CycR l :=
  zetaR l - 1

section Helpers

lemma absNorm_eq_card_quotient {l : ℕ} [Fact l.Prime] (I : Ideal (CycR l)) :
    Ideal.absNorm I = Nat.card (CycR l ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma absNorm_span_lamR {l : ℕ} [hl : Fact l.Prime] :
    Ideal.absNorm (span {lamR l}) = l := by
  have hpow : l ^ (0 + 1) = l := pow_one l
  have : IsCyclotomicExtension {l ^ (0 + 1)} ℚ (CycK l) := hpow.symm ▸ instIsCyclotomicCycK l
  have hζ : IsPrimitiveRoot (zetaK l) (l ^ (0 + 1)) := hpow.symm ▸ zetaK_spec l
  have h := IsCyclotomicExtension.Rat.absNorm_span_zeta_sub_one l 0 hζ
  have heq : hζ.toInteger = zetaR l := by
    apply RingOfIntegers.ext
    exact hζ.coe_toInteger.trans (zetaK_spec l).coe_toInteger.symm
  simpa [lamR, heq] using h

lemma zmod_val_neg_of_ne_zero {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    (-x).val = n - x.val := by
  have : NeZero x := ⟨hx⟩
  exact ZMod.val_neg_of_ne_zero x

lemma primRoot_pow_eq_pow_iff_modEq {M : Type*} [CommMonoid M] {ζ : M} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : n ≠ 0) {i j : ℕ} :
    ζ ^ i = ζ ^ j ↔ i ≡ j [MOD n] := by
  rw [(hζ.isOfFinOrder hn).pow_inj_mod, ← hζ.eq_orderOf]; rfl

lemma multiset_prod_pow {α : Type*} [CommMonoid α] (m : Multiset α) (k : ℕ) :
    m.prod ^ k = (m.map (· ^ k)).prod := by
  refine Multiset.induction_on m (by simp) fun a s ih => ?_
  rw [Multiset.prod_cons, mul_pow, ih, Multiset.map_cons, Multiset.prod_cons]

lemma add_pow_eq_of_natCast_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : A) = 0) (x y : A) : (x + y) ^ p = x ^ p + y ^ p := by
  rw [add_pow]
  have hrange : range (p + 1) = insert 0 (insert p (Ioo 0 p)) := by
    ext k; simp only [mem_range, mem_insert, mem_Ioo]; omega
  rw [hrange, sum_insert (by simp [hp.ne_zero.symm]), sum_insert (by simp)]
  have hmid : ∑ k ∈ Ioo 0 p, x ^ k * y ^ (p - k) * (Nat.choose p k : A) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hk0, hkp⟩ := mem_Ioo.mp hk
    obtain ⟨c, hc⟩ := hp.dvd_choose_self hk0.ne' hkp
    rw [hc, Nat.cast_mul, hp0, zero_mul, mul_zero]
  rw [hmid, add_zero]
  simp; ring

lemma sum_pow_eq_of_natCast_eq_zero {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    (hp0 : (p : A) = 0) {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_pow_eq_of_natCast_eq_zero hp hp0, ih]

lemma galRestrict_eq_smul {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (x : CycR l) :
    galRestrict ℤ ℚ (CycK l) (CycR l) σ x = σ • x := by
  apply RingOfIntegers.ext
  exact algebraMap_galRestrict_apply (A := ℤ) (K := ℚ) (L := CycK l) (B := CycR l) σ x

lemma galois_smul_ideal_eq_map {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (I : Ideal (CycR l)) :
    σ • I = Ideal.map ((galRestrict ℤ ℚ (CycK l) (CycR l) σ).toRingEquiv : CycR l →+* CycR l) I := by
  let e := (galRestrict ℤ ℚ (CycK l) (CycR l) σ).toRingEquiv
  have he : ∀ x : CycR l, (e : CycR l →+* CycR l) x = σ • x := fun x => galRestrict_eq_smul σ x
  ext x
  change x ∈ σ • I ↔ x ∈ Ideal.map (e : CycR l →+* CycR l) I
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_map_iff_of_surjective (e : CycR l →+* CycR l) e.surjective]
  constructor
  · intro hx
    exact ⟨σ⁻¹ • x, hx, by rw [he]; exact smul_inv_smul σ x⟩
  · rintro ⟨y, hy, rfl⟩
    rw [he, inv_smul_smul]; exact hy

lemma galois_smul_absNorm {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (I : Ideal (CycR l)) :
    Ideal.absNorm (σ • I) = Ideal.absNorm I := by
  let e := (galRestrict ℤ ℚ (CycK l) (CycR l) σ).toRingEquiv
  have hmap := galois_smul_ideal_eq_map σ I
  rw [absNorm_eq_card_quotient, absNorm_eq_card_quotient]
  exact Nat.card_congr (Ideal.quotientEquiv I (σ • I) e hmap).toEquiv.symm

lemma galois_smul_mul_ideal {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (I J : Ideal (CycR l)) :
    σ • (I * J) = (σ • I) * (σ • J) := by
  rw [galois_smul_ideal_eq_map, galois_smul_ideal_eq_map, galois_smul_ideal_eq_map, Ideal.map_mul]

lemma galois_smul_pow_ideal {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (I : Ideal (CycR l)) (n : ℕ) :
    σ • (I ^ n) = (σ • I) ^ n := by
  rw [galois_smul_ideal_eq_map, galois_smul_ideal_eq_map, Ideal.map_pow]

lemma galois_smul_span_singleton {l : ℕ} [Fact l.Prime] (σ : Gal(CycK l / ℚ)) (x : CycR l) :
    σ • span {x} = span {σ • x} := by
  rw [galois_smul_ideal_eq_map, Ideal.map_span, Set.image_singleton]
  congr 1; exact Set.singleton_eq_singleton_iff.mpr (galRestrict_eq_smul σ x)

lemma star_embedding_eq_smul_neg {l : ℕ} [hl : Fact l.Prime] (φ : CycK l →+* ℂ) (x : CycR l) :
    star (φ (x : CycK l)) =
      φ ((((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm (-1)) • x : CycR l) : CycK l) := by
  let σneg : Gal(CycK l / ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm (-1)
  have hσneg_val : (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σneg).val.val = l - 1 := by
    simp only [σneg, MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
    rw [zmod_val_neg_of_ne_zero (one_ne_zero : (1 : ZMod l) ≠ 0), ZMod.val_one]
  let pb := (zetaK_spec l).integralPowerBasis
  have hgen : pb.gen = zetaR l := (zetaK_spec l).integralPowerBasis_gen
  let e := galRestrict ℤ ℚ (CycK l) (CycR l) σneg
  have he : ∀ y : CycR l, σneg • y = e y := fun y => (galRestrict_eq_smul σneg y).symm
  have hζ_star : (starRingEnd ℂ) (φ ((zetaR l : CycR l) : CycK l)) =
      φ (((σneg • zetaR l : CycR l) : CycK l)) := by
    have h1 : φ ((zetaR l : CycR l) : CycK l) ^ l = 1 := by
      rw [← map_pow, NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_pow,
        (zetaR_spec l).pow_eq_one, map_one, map_one]
    have hnorm1 : ‖φ ((zetaR l : CycR l) : CycK l)‖ = 1 := by
      have h := congrArg norm h1; rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hl.out.ne_zero).mp h
    have hmul1 : φ ((zetaR l : CycR l) : CycK l) * (starRingEnd ℂ) (φ ((zetaR l : CycR l) : CycK l)) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1, one_pow, Complex.ofReal_one]
    have hσζ : σneg • zetaR l = zetaR l ^ (l - 1) := by
      rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq l (CycK l) σneg
        (zetaR_spec l).pow_eq_one, hσneg_val]
    have hmul2 : φ ((zetaR l : CycR l) : CycK l) * φ (((σneg • zetaR l : CycR l) : CycK l)) = 1 := by
      have hpow_emb : φ (((σneg • zetaR l : CycR l) : CycK l)) = φ ((zetaR l : CycR l) : CycK l) ^ (l - 1) := by
        rw [hσζ, NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_pow,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap]
      rw [hpow_emb, ← pow_succ', show l - 1 + 1 = l by have := hl.out.one_lt; omega, h1]
    have hne : φ ((zetaR l : CycR l) : CycK l) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hmul1; exact zero_ne_one hmul1
    exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
  conv_lhs => rw [← pb.basis.sum_repr x]
  conv_rhs => rw [← pb.basis.sum_repr x]
  rw [he, map_sum, NumberField.RingOfIntegers.coe_eq_algebraMap,
    NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, map_sum, map_sum, star_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pb.basis_eq_pow, hgen, zsmul_eq_mul, map_mul, map_intCast, map_pow,
    map_mul, map_intCast, map_pow, map_mul, map_intCast, map_pow, map_mul, map_intCast, map_pow,
    map_mul, map_intCast, map_pow, star_mul', star_pow, Complex.star_def, map_intCast,
    ← he, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
    ← NumberField.RingOfIntegers.coe_eq_algebraMap, hζ_star]

end Helpers

section PrimaryAndTorsion

variable {l : ℕ} [hl : Fact l.Prime]

/-- An element `α ∈ ℤ[ζ_l]` is primary if `(ζ - 1) ∤ α` and `α ≡ c (mod (ζ - 1)^2)` for some `c ∈ ℤ`. -/
def IsPrimary (α : CycR l) : Prop :=
  ¬ (lamR l ∣ α) ∧ ∃ c : ℤ, lamR l ^ 2 ∣ (α - (c : CycR l))

lemma lamR_pow_two_dvd_l (hl2 : l ≠ 2) : lamR l ^ 2 ∣ (l : CycR l) := by
  have hassoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime l (zetaK_spec l)
  have hdvd : lamR l ^ (l - 1) ∣ (l : CycR l) := hassoc.dvd
  have h2le : 2 ≤ l - 1 := by have := hl.out.two_le; omega
  exact (pow_dvd_pow (lamR l) h2le).trans hdvd

lemma lamR_dvd_intCast_iff (c : ℤ) : lamR l ∣ (c : CycR l) ↔ (l : ℤ) ∣ c :=
  IsCyclotomicExtension.Rat.zeta_sub_one_dvd_intCast_iff' l (zetaK_spec l)

lemma lamR_pow_two_dvd_intCast_of_dvd (hl2 : l ≠ 2) {c : ℤ} (hc : (l : ℤ) ∣ c) :
    lamR l ^ 2 ∣ (c : CycR l) := by
  obtain ⟨k, rfl⟩ := hc
  push_cast
  exact dvd_mul_of_dvd_left (lamR_pow_two_dvd_l hl2) (k : CycR l)

lemma zetaR_pow_sub_one_sub_mul_lamR (k : ℕ) :
    lamR l ^ 2 ∣ (zetaR l ^ k - 1 - (k : CycR l) * lamR l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : zetaR l ^ (k + 1) - 1 - ((k + 1 : ℕ) : CycR l) * lamR l =
        (zetaR l ^ k - 1 - (k : CycR l) * lamR l) * zetaR l +
        (k : CycR l) * lamR l ^ 2 := by
      have hζ : zetaR l = 1 + lamR l := by simp [lamR]
      push_cast; rw [pow_succ, hζ]; ring
    rw [hstep]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_left _ _)

lemma exists_decomp_mod_lamR_sq (hl2 : l ≠ 2) (α : CycR l) :
    ∃ c₀ c₁ : ℤ, lamR l ^ 2 ∣ (α - (c₀ : CycR l) - (c₁ : CycR l) * lamR l) := by
  let pb := (zetaK_spec l).subOneIntegralPowerBasis
  have hgen : pb.gen = lamR l := by
    apply RingOfIntegers.ext
    simp only [pb, lamR, zetaR, IsPrimitiveRoot.subOneIntegralPowerBasis_gen, map_sub, map_one]
    exact congrArg (· - 1) (zetaK_spec l).coe_toInteger.symm
  have hdim : pb.dim = l - 1 := by
    have h2 := (zetaK_spec l).integralPowerBasis_dim
    have h3 : Module.finrank ℤ (CycR l) = l - 1 := by
      rw [(zetaK_spec l).integralPowerBasis.finrank, h2, Nat.totient_prime hl.out]
    rw [← pb.finrank, h3]
  have h2le : 2 ≤ pb.dim := by have := hl.out.two_le; omega
  let r := pb.basis.repr α
  let i0 : Fin pb.dim := ⟨0, by omega⟩
  let i1 : Fin pb.dim := ⟨1, by omega⟩
  refine ⟨r i0, r i1, ?_⟩
  have hexp : α = ∑ i : Fin pb.dim, (r i : CycR l) * lamR l ^ (i : ℕ) := by
    conv_lhs => rw [← pb.basis.sum_repr α]
    refine sum_congr rfl fun i _ => by rw [pb.basis_eq_pow, hgen, zsmul_eq_mul]
  have hsplit : α - (r i0 : CycR l) - (r i1 : CycR l) * lamR l =
      ∑ i ∈ univ.filter (fun i : Fin pb.dim => 2 ≤ (i : ℕ)),
        (r i : CycR l) * lamR l ^ (i : ℕ) := by
    rw [hexp]
    have hcompl : univ = insert i0 (insert i1 (univ.filter (fun i : Fin pb.dim => 2 ≤ (i : ℕ)))) := by
      ext i; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
      rcases i with ⟨n, hn⟩; dsimp only
      by_cases h0 : n = 0
      · left; exact Fin.ext h0
      · by_cases h1 : n = 1
        · right; left; exact Fin.ext h1
        · right; right; omega
    conv_lhs => rw [hcompl]
    rw [sum_insert (by simp [i0, i1]), sum_insert (by simp [i1])]
    simp only [i0, i1, pow_zero, mul_one, pow_one]; ring
  rw [hsplit]
  refine Finset.dvd_sum fun i hi =>
    dvd_mul_of_dvd_right (pow_dvd_pow (lamR l) (mem_filter.mp hi).2) _

/-- Any `α ∈ ℤ[ζ_l]` coprime to `ζ - 1` has a primary associate `ζ^k * α` (`k < l`). -/
theorem exists_pow_zeta_mul_isPrimary (hl2 : l ≠ 2) {α : CycR l} (hα : ¬ lamR l ∣ α) :
    ∃ k : ℕ, k < l ∧ IsPrimary (zetaR l ^ k * α) := by
  obtain ⟨c₀, c₁, hmod⟩ := exists_decomp_mod_lamR_sq hl2 α
  have hc0_ndvd : ¬ (l : ℤ) ∣ c₀ := by
    intro hd; apply hα
    have h1 : lamR l ∣ (α - (c₀ : CycR l) - (c₁ : CycR l) * lamR l) := by
      have := (pow_dvd_pow (lamR l) (by decide : 1 ≤ 2)).trans hmod; simpa using this
    have h2 : lamR l ∣ (c₀ : CycR l) := (lamR_dvd_intCast_iff c₀).mpr hd
    have h3 : lamR l ∣ (c₁ : CycR l) * lamR l := dvd_mul_left _ _
    have h4 : α = (α - (c₀ : CycR l) - (c₁ : CycR l) * lamR l) + (c₀ : CycR l) + (c₁ : CycR l) * lamR l := by ring
    rw [h4]; exact dvd_add (dvd_add h1 h2) h3
  have hc0_ne : (c₀ : ZMod l) ≠ 0 := fun h0 => hc0_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd c₀ l).mp h0)
  let kz : ZMod l := -(c₁ : ZMod l) * (c₀ : ZMod l)⁻¹
  refine ⟨kz.val, ZMod.val_lt kz, ?_, ⟨c₀, ?_⟩⟩
  · intro hd
    have hunit : IsUnit (zetaR l ^ kz.val) := ((zetaR_spec l).isUnit hl.out.ne_zero).pow _
    exact hα (hunit.dvd_mul_left.mp hd)
  · have hkz_eq : ((c₁ + (kz.val : ℤ) * c₀ : ℤ) : ZMod l) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; simp [kz, mul_assoc, inv_mul_cancel₀ hc0_ne]
    have hlam_dvd_lin : lamR l ∣ ((c₁ + (kz.val : ℤ) * c₀ : ℤ) : CycR l) :=
      (lamR_dvd_intCast_iff _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp hkz_eq)
    have hlam2_lin : lamR l ^ 2 ∣ ((c₁ : CycR l) + (kz.val : CycR l) * (c₀ : CycR l)) * lamR l := by
      have : ((c₁ + (kz.val : ℤ) * c₀ : ℤ) : CycR l) = (c₁ : CycR l) + (kz.val : CycR l) * (c₀ : CycR l) := by
        push_cast; ring
      rw [← this, sq]; exact mul_dvd_mul_right hlam_dvd_lin (lamR l)
    have hid : zetaR l ^ kz.val * α - (c₀ : CycR l) =
        zetaR l ^ kz.val * (α - (c₀ : CycR l) - (c₁ : CycR l) * lamR l) +
        (zetaR l ^ kz.val - 1 - (kz.val : CycR l) * lamR l) * ((c₀ : CycR l) + (c₁ : CycR l) * lamR l) +
        ((c₁ : CycR l) + (kz.val : CycR l) * (c₀ : CycR l)) * lamR l +
        (kz.val : CycR l) * (c₁ : CycR l) * lamR l ^ 2 := by ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right hmod _)
      (dvd_mul_of_dvd_left (zetaR_pow_sub_one_sub_mul_lamR kz.val) _)) hlam2_lin) (dvd_mul_left _ _)

lemma IsPrimary.mul {α β : CycR l} (hα : IsPrimary α) (hβ : IsPrimary β) :
    IsPrimary (α * β) := by
  refine ⟨?_, ?_⟩
  · intro hd
    have hpr : Prime (lamR l) := (zetaK_spec l).zeta_sub_one_prime'
    exact (hpr.dvd_or_dvd hd).elim hα.1 hβ.1
  · obtain ⟨a, ha⟩ := hα.2; obtain ⟨b, hb⟩ := hβ.2
    refine ⟨a * b, ?_⟩
    have hid : α * β - ((a * b : ℤ) : CycR l) =
        (α - (a : CycR l)) * β + (a : CycR l) * (β - (b : CycR l)) := by push_cast; ring
    rw [hid]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

lemma IsPrimary.galois_smul {α : CycR l} (hα : IsPrimary α) (σ : Gal(CycK l / ℚ)) :
    IsPrimary (σ • α) := by
  let e : CycR l ≃ₐ[ℤ] CycR l := galRestrict ℤ ℚ (CycK l) (CycR l) σ
  have he : ∀ x : CycR l, σ • x = e x := fun x => (galRestrict_eq_smul σ x).symm
  have hlam_assoc : Associated (lamR l) (e (lamR l)) := by
    have := (zetaR_spec l).associated_sub_one_map_sub_one e
    simpa [lamR, map_sub, map_one] using this
  have hlam2_assoc : Associated (lamR l ^ 2) (e (lamR l) ^ 2) := by
    obtain ⟨u, hu⟩ := hlam_assoc; exact ⟨u ^ 2, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
  refine ⟨?_, ?_⟩
  · intro hd; apply hα.1
    rw [he] at hd
    obtain ⟨y, hy⟩ := hlam_assoc.dvd_iff_dvd_left.mp hd
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_mul, e.apply_symm_apply, hy]
  · obtain ⟨c, hc⟩ := hα.2
    refine ⟨c, ?_⟩
    have hc' : e (lamR l) ^ 2 ∣ e (α - (c : CycR l)) := by
      obtain ⟨y, hy⟩ := hc; exact ⟨e y, by rw [hy, map_mul, map_pow]⟩
    rw [map_sub, map_intCast] at hc'
    rw [he]
    exact hlam2_assoc.dvd_iff_dvd_left.mpr hc'

lemma IsPrimary.prod {ι : Type*} (s : Finset ι) (f : ι → CycR l)
    (hf : ∀ i ∈ s, IsPrimary (f i)) : IsPrimary (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun hd => ((zetaK_spec l).zeta_sub_one_prime').not_isUnit (isUnit_of_dvd_one hd), ⟨1, by simp⟩⟩
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma torsion_unit_eq_pm_pow_zeta (hl2 : l ≠ 2) (u : (CycR l)ˣ)
    (hu : ∀ φ : CycK l →+* ℂ, ‖φ ((u : CycR l) : CycK l)‖ = 1) :
    ∃ s : CycR l, (s = 1 ∨ s = -1) ∧ ∃ k : ℕ, k < l ∧ (u : CycR l) = s * zetaR l ^ k := by
  have hmem : u ∈ NumberField.Units.torsion (CycK l) := by
    rw [NumberField.Units.mem_torsion]
    intro w
    rw [← NumberField.InfinitePlace.mk_embedding w, NumberField.InfinitePlace.apply]
    exact hu w.embedding
  rw [← NumberField.Units.rootsOfUnity_eq_torsion, mem_rootsOfUnity] at hmem
  have htors : NumberField.Units.torsionOrder (CycK l) = 2 * l := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := l) (K := CycK l)]
    have hnot : ¬ Even l := fun he => hl2 ((Nat.Prime.even_iff hl.out).mp he)
    rw [if_neg hnot]
  rw [htors] at hmem
  have hsq : ((u : CycR l) ^ l) ^ 2 = 1 := by
    have : (u : CycR l) ^ (2 * l) = 1 := by simpa using congrArg Units.val hmem
    rw [← pow_mul, mul_comm l 2]; exact this
  have hpm : (u : CycR l) ^ l = 1 ∨ (u : CycR l) ^ l = -1 := sq_eq_one_iff.mp hsq
  let s : CycR l := (u : CycR l) ^ l
  have hsl : s ^ l = s := by
    rcases hpm with hs | hs
    · simp [s, hs]
    · simp only [s, hs]; exact (hl.out.odd_of_ne_two hl2).neg_one_pow
  have hss : s * s = 1 := by rcases hpm with hs | hs <;> simp [s, hs]
  have hpow1 : (s * (u : CycR l)) ^ l = 1 := by rw [mul_pow, hsl]; exact hss
  have hpowK : (((s * (u : CycR l) : CycR l) : CycK l)) ^ l = 1 := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_pow, hpow1, map_one]
  obtain ⟨k, hk, hkeq⟩ := (zetaK_spec l).eq_pow_of_pow_eq_one hpowK
  have hR : s * (u : CycR l) = zetaR l ^ k := by
    apply RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap,
      map_pow, show algebraMap (CycR l) (CycK l) (zetaR l) = zetaK l from (zetaK_spec l).coe_toInteger]
    exact hkeq.symm
  refine ⟨s, hpm, k, hk, ?_⟩
  calc (u : CycR l) = (s * s) * (u : CycR l) := by rw [hss, one_mul]
    _ = s * (s * (u : CycR l)) := by ring
    _ = s * zetaR l ^ k := by rw [hR]

theorem isPrimary_unit_eq_pm_one (hl2 : l ≠ 2) {α β : CycR l} {u : (CycR l)ˣ}
    (hα : IsPrimary α) (hβ : IsPrimary β)
    (hu : ∀ φ : CycK l →+* ℂ, ‖φ ((u : CycR l) : CycK l)‖ = 1)
    (heq : β = (u : CycR l) * α) :
    (u : CycR l) = 1 ∨ (u : CycR l) = -1 := by
  obtain ⟨s, hs_pm, k, hk, hu_eq⟩ := torsion_unit_eq_pm_pow_zeta hl2 u hu
  obtain ⟨a, ha⟩ := hα.2; obtain ⟨b, hb⟩ := hβ.2
  have ha_ndvd : ¬ (l : ℤ) ∣ a := by
    intro hd; apply hα.1
    have h1 : lamR l ∣ (α - (a : CycR l)) := by
      have := (pow_dvd_pow (lamR l) (by decide : 1 ≤ 2)).trans ha; simpa using this
    have h2 : lamR l ∣ (a : CycR l) := (lamR_dvd_intCast_iff a).mpr hd
    have : α = (α - (a : CycR l)) + (a : CycR l) := by ring
    rw [this]; exact dvd_add h1 h2
  obtain ⟨sz, hsz_pm, hsz_eq⟩ : ∃ sz : ℤ, (sz = 1 ∨ sz = -1) ∧ (sz : CycR l) = s := by
    rcases hs_pm with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  have hcong : lamR l ^ 2 ∣ ((b - sz * a : ℤ) : CycR l) - ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l := by
    have hid : ((b - sz * a : ℤ) : CycR l) - ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l =
        -(β - (b : CycR l)) + (u : CycR l) * (α - (a : CycR l)) +
        s * (a : CycR l) * (zetaR l ^ k - 1 - (k : CycR l) * lamR l) := by
      rw [heq, hu_eq, ← hsz_eq]; push_cast; ring
    rw [hid]
    exact dvd_add (dvd_add (dvd_neg.mpr hb) (dvd_mul_of_dvd_right ha _))
      (dvd_mul_of_dvd_right (zetaR_pow_sub_one_sub_mul_lamR k) _)
  have hdvd_ba : (l : ℤ) ∣ (b - sz * a) := by
    rw [← lamR_dvd_intCast_iff]
    have h1 : lamR l ∣ ((b - sz * a : ℤ) : CycR l) - ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l := by
      have := (pow_dvd_pow (lamR l) (by decide : 1 ≤ 2)).trans hcong; simpa using this
    have h2 : lamR l ∣ ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l := dvd_mul_left _ _
    have : ((b - sz * a : ℤ) : CycR l) =
        (((b - sz * a : ℤ) : CycR l) - ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l) +
        ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l := by ring
    rw [this]; exact dvd_add h1 h2
  have hlam2_term : lamR l ^ 2 ∣ ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l := by
    have : ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l =
        ((b - sz * a : ℤ) : CycR l) -
        (((b - sz * a : ℤ) : CycR l) - ((sz * a * (k : ℤ) : ℤ) : CycR l) * lamR l) := by ring
    rw [this]; exact dvd_sub (lamR_pow_two_dvd_intCast_of_dvd hl2 hdvd_ba) hcong
  have hlam_ne0 : lamR l ≠ 0 := Prime.ne_zero (zetaK_spec l).zeta_sub_one_prime'
  have hlam_dvd : lamR l ∣ ((sz * a * (k : ℤ) : ℤ) : CycR l) := by
    rw [sq] at hlam2_term; exact (mul_dvd_mul_iff_right hlam_ne0).mp hlam2_term
  have hl_dvd_prod : (l : ℤ) ∣ sz * a * (k : ℤ) := (lamR_dvd_intCast_iff _).mp hlam_dvd
  have hk_zero : k = 0 := by
    rcases (Nat.prime_iff_prime_int.mp hl.out).dvd_or_dvd hl_dvd_prod with hsa | hk'
    · exfalso; exact ha_ndvd (by rcases hsz_pm with rfl | rfl <;> simpa using hsa)
    · exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp hk') hk
  rw [hu_eq, hk_zero, pow_zero, mul_one]; exact hs_pm

end PrimaryAndTorsion

section PowerResidueSymbol

variable {l : ℕ} [hl : Fact l.Prime]

lemma zetaR_isPrimitiveRoot_quot {𝔭 : Ideal (CycR l)} (hlam : lamR l ∉ 𝔭) :
    IsPrimitiveRoot (Ideal.Quotient.mk 𝔭 (zetaR l)) l := by
  refine ⟨by rw [← map_pow, (zetaR_spec l).pow_eq_one, map_one], fun k hk => ?_⟩
  by_contra hndvd
  have hassoc : Associated (zetaR l - 1) (zetaR l ^ k - 1) :=
    (zetaR_spec l).associated_sub_one_pow_sub_one_of_coprime (hl.out.coprime_iff_not_dvd.mpr hndvd).symm
  have hmem : zetaR l ^ k - 1 ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hk, sub_self]
  obtain ⟨u, hu⟩ := hassoc.symm
  exact hlam (by change zetaR l - 1 ∈ 𝔭; rw [← hu]; exact 𝔭.mul_mem_right _ hmem)

lemma dvd_absNorm_sub_one {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) : l ∣ (Ideal.absNorm 𝔭 - 1) := by
  have : 𝔭.IsMaximal := h𝔭.isMaximal hbot
  let : Field (CycR l ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have : Finite (CycR l ⧸ 𝔭) := Ring.HasFiniteQuotients.finiteQuotient hbot
  let : Fintype (CycR l ⧸ 𝔭) := Fintype.ofFinite _
  have hprim := zetaR_isPrimitiveRoot_quot hlam
  have hu : IsUnit (Ideal.Quotient.mk 𝔭 (zetaR l)) := hprim.isUnit hl.out.ne_zero
  have hord_u : orderOf hu.unit = l := by
    rw [← orderOf_units, IsUnit.unit_spec]; exact hprim.eq_orderOf.symm
  have hdvd : orderOf hu.unit ∣ Fintype.card (CycR l ⧸ 𝔭)ˣ := orderOf_dvd_card
  rw [hord_u, Fintype.card_units, ← Nat.card_eq_fintype_card, ← absNorm_eq_card_quotient] at hdvd
  exact hdvd

lemma existsUnique_powResSymb {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α : CycR l} (hα : α ∉ 𝔭) :
    ∃! k : Fin l, Ideal.Quotient.mk 𝔭 (zetaR l ^ (k : ℕ)) =
      (Ideal.Quotient.mk 𝔭 α) ^ ((Ideal.absNorm 𝔭 - 1) / l) := by
  have : 𝔭.IsMaximal := h𝔭.isMaximal hbot
  let : Field (CycR l ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have : Finite (CycR l ⧸ 𝔭) := Ring.HasFiniteQuotients.finiteQuotient hbot
  let : Fintype (CycR l ⧸ 𝔭) := Fintype.ofFinite _
  have hprim := zetaR_isPrimitiveRoot_quot hlam
  have hdvd := dvd_absNorm_sub_one hbot hlam
  set x : CycR l ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 α
  have hx0 : x ≠ 0 := fun h0 => hα (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hpowl : (x ^ ((Ideal.absNorm 𝔭 - 1) / l)) ^ l = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hdvd]
    have hcard : Fintype.card (CycR l ⧸ 𝔭) = Ideal.absNorm 𝔭 := by
      rw [← Nat.card_eq_fintype_card, absNorm_eq_card_quotient]
    rw [← hcard]; exact FiniteField.pow_card_sub_one_eq_one x hx0
  obtain ⟨k, hkl, hkeq⟩ := hprim.eq_pow_of_pow_eq_one hpowl
  refine ⟨⟨k, hkl⟩, by dsimp only; rw [map_pow, hkeq], fun j hj => ?_⟩
  dsimp only at hj; rw [map_pow] at hj
  have hmod : (j : ℕ) ≡ k [MOD l] := (primRoot_pow_eq_pow_iff_modEq hprim hl.out.ne_zero).mp (by rw [hj, hkeq])
  exact Fin.ext (by rw [Nat.ModEq, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt hkl] at hmod; exact hmod)

noncomputable def powResSymb (α : CycR l) (𝔭 : Ideal (CycR l)) : CycR l :=
  if h : 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ lamR l ∉ 𝔭 ∧ α ∉ 𝔭 then
    let _ := h.1
    zetaR l ^ ((existsUnique_powResSymb h.2.1 h.2.2.1 h.2.2.2).exists.choose : ℕ)
  else 1

lemma powResSymb_spec {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α : CycR l} (hα : α ∉ 𝔭) :
    (∃ k < l, powResSymb α 𝔭 = zetaR l ^ k) ∧
    Ideal.Quotient.mk 𝔭 (powResSymb α 𝔭) =
      (Ideal.Quotient.mk 𝔭 α) ^ ((Ideal.absNorm 𝔭 - 1) / l) := by
  have h : 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ lamR l ∉ 𝔭 ∧ α ∉ 𝔭 := ⟨h𝔭, hbot, hlam, hα⟩
  simp only [powResSymb, dif_pos h]
  let k := (existsUnique_powResSymb hbot hlam hα).exists.choose
  exact ⟨⟨k.1, k.2, rfl⟩, (existsUnique_powResSymb hbot hlam hα).exists.choose_spec⟩

lemma powResSymb_pow_l (α : CycR l) (𝔭 : Ideal (CycR l)) :
    powResSymb α 𝔭 ^ l = 1 := by
  by_cases h : 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ lamR l ∉ 𝔭 ∧ α ∉ 𝔭
  · have := h.1
    obtain ⟨⟨k, _, heq⟩, _⟩ := powResSymb_spec h.2.1 h.2.2.1 h.2.2.2
    rw [heq, ← pow_mul, mul_comm, pow_mul, (zetaR_spec l).pow_eq_one, one_pow]
  · simp [powResSymb, dif_neg h]

lemma powResSymb_eq_pow_iff {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α : CycR l} (hα : α ∉ 𝔭) (k : ℕ) :
    powResSymb α 𝔭 = zetaR l ^ k ↔
      Ideal.Quotient.mk 𝔭 (zetaR l ^ k) =
        (Ideal.Quotient.mk 𝔭 α) ^ ((Ideal.absNorm 𝔭 - 1) / l) := by
  obtain ⟨⟨j, _, hj_eq⟩, hj_mk⟩ := powResSymb_spec hbot hlam hα
  have hprim := zetaR_isPrimitiveRoot_quot hlam
  constructor
  · intro h; rw [← h]; exact hj_mk
  · intro hmk
    rw [hj_eq]
    have h1 : (Ideal.Quotient.mk 𝔭 (zetaR l)) ^ j = (Ideal.Quotient.mk 𝔭 (zetaR l)) ^ k := by
      rw [← map_pow, ← hj_eq, hj_mk, ← hmk, map_pow]
    exact (primRoot_pow_eq_pow_iff_modEq (zetaR_spec l) hl.out.ne_zero).mpr
      ((primRoot_pow_eq_pow_iff_modEq hprim hl.out.ne_zero).mp h1)

lemma powResSymb_mul {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α β : CycR l} (hα : α ∉ 𝔭) (hβ : β ∉ 𝔭) :
    powResSymb (α * β) 𝔭 = powResSymb α 𝔭 * powResSymb β 𝔭 := by
  have hαβ : α * β ∉ 𝔭 := fun h => (h𝔭.mem_or_mem h).elim hα hβ
  obtain ⟨⟨i, _, hi⟩, hi_mk⟩ := powResSymb_spec hbot hlam hα
  obtain ⟨⟨j, _, hj⟩, hj_mk⟩ := powResSymb_spec hbot hlam hβ
  rw [hi, hj, ← pow_add, powResSymb_eq_pow_iff hbot hlam hαβ,
    pow_add, map_mul, ← hi, ← hj, hi_mk, hj_mk, ← mul_pow, ← map_mul]

lemma powResSymb_one {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) : powResSymb (1 : CycR l) 𝔭 = 1 := by
  have h1 : (1 : CycR l) ∉ 𝔭 := fun h => h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h isUnit_one)
  conv_rhs => rw [show (1 : CycR l) = zetaR l ^ 0 by simp]
  rw [powResSymb_eq_pow_iff hbot hlam h1]; simp

lemma powResSymb_neg_one (hl2 : l ≠ 2) {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) : powResSymb (-1 : CycR l) 𝔭 = 1 := by
  have h1 : (-1 : CycR l) ∉ 𝔭 := fun h => h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h isUnit_one.neg)
  conv_rhs => rw [show (1 : CycR l) = zetaR l ^ 0 by simp]
  rw [powResSymb_eq_pow_iff hbot hlam h1]
  simp only [pow_zero, map_one, map_neg]
  have : 𝔭.IsMaximal := h𝔭.isMaximal hbot
  let : Field (CycR l ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  by_cases h2 : (2 : CycR l ⧸ 𝔭) = 0
  · have hneg1 : (-1 : CycR l ⧸ 𝔭) = 1 :=
      neg_eq_iff_add_eq_zero.mpr (by rw [show (1 : CycR l ⧸ 𝔭) + 1 = 2 from one_add_one_eq_two]; exact h2)
    rw [hneg1, one_pow]
  · have : Finite (CycR l ⧸ 𝔭) := Ring.HasFiniteQuotients.finiteQuotient hbot
    let : Fintype (CycR l ⧸ 𝔭) := Fintype.ofFinite _
    have : CharP (CycR l ⧸ 𝔭) (ringChar (CycR l ⧸ 𝔭)) := ringChar.charP _
    have hchar_ne2 : ringChar (CycR l ⧸ 𝔭) ≠ 2 := fun hc =>
      h2 (by rw [show (2 : CycR l ⧸ 𝔭) = ((2 : ℕ) : CycR l ⧸ 𝔭) by norm_num, ← hc, CharP.cast_eq_zero])
    have hchar_pr : (ringChar (CycR l ⧸ 𝔭)).Prime :=
      (CharP.char_is_prime_or_zero (CycR l ⧸ 𝔭) _).resolve_right
        (CharP.char_ne_zero_of_finite (CycR l ⧸ 𝔭) _)
    obtain ⟨f, _, hcard⟩ := FiniteField.card (CycR l ⧸ 𝔭) (ringChar (CycR l ⧸ 𝔭))
    have habs_odd : Odd (Ideal.absNorm 𝔭) := by
      rw [absNorm_eq_card_quotient, Nat.card_eq_fintype_card, hcard]
      exact (hchar_pr.odd_of_ne_two hchar_ne2).pow
    have h2dvd : 2 ∣ (Ideal.absNorm 𝔭 - 1) := by obtain ⟨m, hm⟩ := habs_odd; omega
    have hcop : Nat.Coprime 2 l := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h =>
      hl2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hl.out).mp h).symm
    have h2l : 2 * l ∣ (Ideal.absNorm 𝔭 - 1) := hcop.mul_dvd_of_dvd_of_dvd h2dvd (dvd_absNorm_sub_one hbot hlam)
    have heven : Even ((Ideal.absNorm 𝔭 - 1) / l) := by
      obtain ⟨m, hm⟩ := h2l
      refine ⟨m, ?_⟩
      rw [hm, mul_comm 2 l, mul_assoc, Nat.mul_div_cancel_left _ hl.out.pos]; ring
    exact heven.neg_one_pow.symm

lemma powResSymb_congr {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α β : CycR l} (hα : α ∉ 𝔭) (hsub : α - β ∈ 𝔭) :
    powResSymb α 𝔭 = powResSymb β 𝔭 := by
  have hβ : β ∉ 𝔭 := by
    intro h; apply hα
    have : α = (α - β) + β := by ring
    rw [this]; exact 𝔭.add_mem hsub h
  obtain ⟨⟨k, _, hk⟩, hkmk⟩ := powResSymb_spec hbot hlam hα
  rw [hk]; symm
  rw [powResSymb_eq_pow_iff hbot hlam hβ, ← hk, hkmk, Ideal.Quotient.eq.mpr hsub]

lemma powResSymb_eq_one_iff_isPow {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α : CycR l} (hα : α ∉ 𝔭) :
    powResSymb α 𝔭 = 1 ↔ ∃ y : CycR l ⧸ 𝔭, y ^ l = Ideal.Quotient.mk 𝔭 α := by
  have : 𝔭.IsMaximal := h𝔭.isMaximal hbot
  let : Field (CycR l ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have : Finite (CycR l ⧸ 𝔭) := Ring.HasFiniteQuotients.finiteQuotient hbot
  let : Fintype (CycR l ⧸ 𝔭) := Fintype.ofFinite _
  have hdvd := dvd_absNorm_sub_one hbot hlam
  have hcard : Fintype.card (CycR l ⧸ 𝔭)ˣ = Ideal.absNorm 𝔭 - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, absNorm_eq_card_quotient]
  set x : CycR l ⧸ 𝔭 := Ideal.Quotient.mk 𝔭 α
  have hx0 : x ≠ 0 := fun h0 => hα (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  rw [show (1 : CycR l) = zetaR l ^ 0 by simp, powResSymb_eq_pow_iff hbot hlam hα, pow_zero, map_one]
  constructor
  · intro h1
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (CycR l ⧸ 𝔭)ˣ)
    let ux : (CycR l ⧸ 𝔭)ˣ := Units.mk0 x hx0
    obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = ux := by
      obtain ⟨z, hz⟩ := hg ux; dsimp only at hz
      have hpos : 0 < orderOf g := orderOf_pos g
      refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hpos.ne')),
        zpow_mod_orderOf, hz]
    have hg_ord : orderOf g = Ideal.absNorm 𝔭 - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have hpow : g ^ (m * ((Ideal.absNorm 𝔭 - 1) / l)) = 1 := by
      rw [pow_mul, hm]; ext; simpa [ux] using h1.symm
    have hord_dvd : (Ideal.absNorm 𝔭 - 1) ∣ m * ((Ideal.absNorm 𝔭 - 1) / l) := by
      have := orderOf_dvd_of_pow_eq_one hpow
      rwa [hg_ord] at this
    have hl_dvd_m : l ∣ m := by
      have hm_pos : 0 < (Ideal.absNorm 𝔭 - 1) / l := by
        have h2 : 1 < Ideal.absNorm 𝔭 := by
          rw [absNorm_eq_card_quotient, Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
        have hmul := Nat.div_mul_cancel hdvd
        exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega
      obtain ⟨c, hc⟩ := hord_dvd
      refine ⟨c, Nat.eq_of_mul_eq_mul_left hm_pos ?_⟩
      have hdiv := Nat.div_mul_cancel hdvd
      linarith [show m * ((Ideal.absNorm 𝔭 - 1) / l) = (Ideal.absNorm 𝔭 - 1) * c from hc,
                show (Ideal.absNorm 𝔭 - 1) * c = ((Ideal.absNorm 𝔭 - 1) / l) * (l * c) by
                  rw [← mul_assoc, hdiv]]
    obtain ⟨r, rfl⟩ := hl_dvd_m
    refine ⟨((g ^ r : (CycR l ⧸ 𝔭)ˣ) : CycR l ⧸ 𝔭), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hm]; simp [ux, x]
  · rintro ⟨y, hy⟩
    change 1 = x ^ ((Ideal.absNorm 𝔭 - 1) / l)
    rw [← hy, ← pow_mul, mul_comm l, Nat.div_mul_cancel hdvd]
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, zero_pow hl.out.ne_zero] at hy; exact hx0 hy.symm
    have hcard' : Fintype.card (CycR l ⧸ 𝔭) = Ideal.absNorm 𝔭 := by
      rw [← Nat.card_eq_fintype_card, absNorm_eq_card_quotient]
    rw [← hcard']; exact (FiniteField.pow_card_sub_one_eq_one y hy0).symm

lemma powResSymb_galois {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    (hbot : 𝔭 ≠ ⊥) (hlam : lamR l ∉ 𝔭) {α : CycR l} (hα : α ∉ 𝔭) (σ : Gal(CycK l / ℚ)) :
    powResSymb (σ • α) (σ • 𝔭) =
      (powResSymb α 𝔭) ^ (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σ).val.val := by
  let e : CycR l ≃ₐ[ℤ] CycR l := galRestrict ℤ ℚ (CycK l) (CycR l) σ
  have hmap_eq := galois_smul_ideal_eq_map σ 𝔭
  have h𝔭'_prime : (σ • 𝔭).IsPrime := by rw [hmap_eq]; exact Ideal.map_isPrime_of_equiv e.toRingEquiv
  have : (σ • 𝔭).IsPrime := h𝔭'_prime
  have h𝔭'_bot : σ • 𝔭 ≠ ⊥ := fun h0 => hbot (by rw [← inv_smul_smul σ 𝔭, h0]; simp)
  have hlam' : lamR l ∉ σ • 𝔭 := by
    intro hmem
    have hinv : σ⁻¹ • lamR l ∈ 𝔭 := Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hmem
    let e_inv := galRestrict ℤ ℚ (CycK l) (CycR l) σ⁻¹
    have hassoc : Associated (lamR l) (σ⁻¹ • lamR l) := by
      have hev : σ⁻¹ • lamR l = e_inv (lamR l) := (galRestrict_eq_smul σ⁻¹ _).symm
      rw [hev]
      simpa [lamR, map_sub, map_one] using (zetaR_spec l).associated_sub_one_map_sub_one e_inv
    obtain ⟨u, hu⟩ := hassoc.symm
    exact hlam (by rw [← hu]; exact 𝔭.mul_mem_right _ hinv)
  have hα' : σ • α ∉ σ • 𝔭 := fun hmem =>
    hα (by simpa using Ideal.mem_pointwise_smul_iff_inv_smul_mem.mp hmem)
  let qEquiv : (CycR l ⧸ 𝔭) ≃+* (CycR l ⧸ (σ • 𝔭)) :=
    Ideal.quotientEquiv 𝔭 (σ • 𝔭) e.toRingEquiv hmap_eq
  have hq_mk : ∀ x : CycR l, qEquiv (Ideal.Quotient.mk 𝔭 x) = Ideal.Quotient.mk (σ • 𝔭) (σ • x) :=
    fun x => by
      change Ideal.Quotient.mk (σ • 𝔭) (e x) = Ideal.Quotient.mk (σ • 𝔭) (σ • x)
      rw [galRestrict_eq_smul]
  obtain ⟨⟨k, _, hk⟩, hkmk⟩ := powResSymb_spec hbot hlam hα
  rw [hk, ← pow_mul, powResSymb_eq_pow_iff h𝔭'_bot hlam' hα']
  have hζ_smul : σ • (zetaR l ^ k) =
      zetaR l ^ (k * (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σ).val.val) := by
    have h1 : (zetaR l ^ k) ^ l = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (zetaR_spec l).pow_eq_one, one_pow]
    rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq l (CycK l) σ h1, ← pow_mul]
  rw [← hζ_smul, ← hq_mk, ← hk, hkmk, map_pow, hq_mk, galois_smul_absNorm]

noncomputable def powResIdeal (α : CycR l) (𝔞 : Ideal (CycR l)) : CycR l :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map (powResSymb α)).prod

lemma powResIdeal_pow_l (α : CycR l) (𝔞 : Ideal (CycR l)) :
    powResIdeal α 𝔞 ^ l = 1 := by
  unfold powResIdeal
  rw [multiset_prod_pow, Multiset.map_map]
  have h1 : (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (fun 𝔭 => powResSymb α 𝔭 ^ l) =
      (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (fun _ => (1 : CycR l)) :=
    Multiset.map_congr rfl fun 𝔭 _ => powResSymb_pow_l α 𝔭
  change ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map (fun 𝔭 => powResSymb α 𝔭 ^ l)).prod = 1
  rw [h1, Multiset.map_const', Multiset.prod_replicate, one_pow]

lemma powResIdeal_prime {𝔭 : Ideal (CycR l)} (h𝔭 : 𝔭.IsPrime) (hbot : 𝔭 ≠ ⊥) (α : CycR l) :
    powResIdeal α 𝔭 = powResSymb α 𝔭 := by
  unfold powResIdeal
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible (Ideal.prime_of_isPrime hbot h𝔭).irreducible]
  simp [normalize_eq]

lemma powResIdeal_mul {𝔞 𝔟 : Ideal (CycR l)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) (α : CycR l) :
    powResIdeal α (𝔞 * 𝔟) = powResIdeal α 𝔞 * powResIdeal α 𝔟 := by
  unfold powResIdeal
  rw [UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟, Multiset.map_add, Multiset.prod_add]

lemma mem_normalizedFactors_prime {𝔞 𝔭 : Ideal (CycR l)}
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞) :
    𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ 𝔞 ≤ 𝔭 := by
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭
  exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero,
    Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔭)⟩

lemma powResIdeal_mul_left {𝔞 : Ideal (CycR l)}
    (hlam : IsCoprime (span {lamR l}) 𝔞)
    {α β : CycR l} (hα : IsCoprime (span {α}) 𝔞) (hβ : IsCoprime (span {β}) 𝔞) :
    powResIdeal (α * β) 𝔞 = powResIdeal α 𝔞 * powResIdeal β 𝔞 := by
  unfold powResIdeal
  rw [← Multiset.prod_map_mul]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_)
  obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔭
  have : 𝔭.IsPrime := hpr
  have hlam𝔭 : lamR l ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  have hα𝔭 : α ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hα.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  have hβ𝔭 : β ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hβ.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  exact powResSymb_mul hbot hlam𝔭 hα𝔭 hβ𝔭

lemma powResIdeal_one {𝔞 : Ideal (CycR l)} (hlam : IsCoprime (span {lamR l}) 𝔞) :
    powResIdeal (1 : CycR l) 𝔞 = 1 := by
  unfold powResIdeal
  have : (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (powResSymb (1 : CycR l)) =
      (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (fun _ => (1 : CycR l)) := by
    refine Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_
    obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔭
    have : 𝔭.IsPrime := hpr
    have hlam𝔭 : lamR l ∉ 𝔭 := fun hm =>
      hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
    exact powResSymb_one hbot hlam𝔭
  rw [this, Multiset.map_const', Multiset.prod_replicate, one_pow]

lemma powResIdeal_neg_one (hl2 : l ≠ 2) {𝔞 : Ideal (CycR l)}
    (hlam : IsCoprime (span {lamR l}) 𝔞) : powResIdeal (-1 : CycR l) 𝔞 = 1 := by
  unfold powResIdeal
  have : (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (powResSymb (-1 : CycR l)) =
      (UniqueFactorizationMonoid.normalizedFactors 𝔞).map (fun _ => (1 : CycR l)) := by
    refine Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_
    obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔭
    have : 𝔭.IsPrime := hpr
    have hlam𝔭 : lamR l ∉ 𝔭 := fun hm =>
      hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
    exact powResSymb_neg_one hl2 hbot hlam𝔭
  rw [this, Multiset.map_const', Multiset.prod_replicate, one_pow]

lemma powResIdeal_congr {𝔞 : Ideal (CycR l)} (hlam : IsCoprime (span {lamR l}) 𝔞)
    {α β : CycR l} (hα : IsCoprime (span {α}) 𝔞) (hsub : α - β ∈ 𝔞) :
    powResIdeal α 𝔞 = powResIdeal β 𝔞 := by
  unfold powResIdeal
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_)
  obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔭
  have : 𝔭.IsPrime := hpr
  have hlam𝔭 : lamR l ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  have hα𝔭 : α ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hα.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  exact powResSymb_congr hbot hlam𝔭 hα𝔭 (hle hsub)

lemma powResIdeal_prod_left {ι : Type*} (s : Finset ι) (f : ι → CycR l)
    {𝔞 : Ideal (CycR l)} (hlam : IsCoprime (span {lamR l}) 𝔞)
    (hf : ∀ i ∈ s, IsCoprime (span {f i}) 𝔞) :
    powResIdeal (∏ i ∈ s, f i) 𝔞 = ∏ i ∈ s, powResIdeal (f i) 𝔞 := by
  induction s using Finset.induction_on with
  | empty => simp [powResIdeal_one hlam]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hprod_cop : IsCoprime (span {∏ i ∈ s, f i}) 𝔞 := by
      rw [← Ideal.prod_span_singleton]
      exact IsCoprime.prod_left fun i hi => hf i (mem_insert_of_mem hi)
    rw [powResIdeal_mul_left hlam (hf a (mem_insert_self a s)) hprod_cop,
      ih fun i hi => hf i (mem_insert_of_mem hi)]

lemma powResIdeal_pow_left {𝔞 : Ideal (CycR l)} (hlam : IsCoprime (span {lamR l}) 𝔞)
    {α : CycR l} (hα : IsCoprime (span {α}) 𝔞) (n : ℕ) :
    powResIdeal (α ^ n) 𝔞 = powResIdeal α 𝔞 ^ n := by
  induction n with
  | zero => simp [powResIdeal_one hlam]
  | succ n ih =>
    rw [pow_succ, pow_succ, powResIdeal_mul_left hlam
      (by rw [← Ideal.span_singleton_pow]; exact hα.pow_left) hα, ih]

lemma isCoprime_lamR_span_prime {q : ℕ} (hq : q.Prime) (hql : q ≠ l) :
    IsCoprime (span {lamR l}) (span {(q : CycR l)}) := by
  have hnot : ¬ lamR l ∣ (q : CycR l) := fun hd =>
    hql ((Nat.prime_dvd_prime_iff_eq hl.out hq).mp
      (Int.ofNat_dvd.mp ((lamR_dvd_intCast_iff (q : ℤ)).mp (by simpa using hd)))).symm
  have hcop := IsCyclotomicExtension.Rat.isCoprime_of_not_zeta_sub_one_dvd l (zetaK_spec l) hnot
  have h1 : IsCoprime (span {(l : CycR l)}) (span {(q : CycR l)}) := by
    rw [Ideal.isCoprime_iff_exists]
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨a * (l : CycR l), Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)),
      b * (q : CycR l), Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)), hab⟩
  have hassoc := IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime l (zetaK_spec l)
  rw [← Ideal.span_singleton_eq_span_singleton.mpr hassoc, ← Ideal.span_singleton_pow] at h1
  exact (IsCoprime.pow_left_iff (by have := hl.out.one_lt; omega)).mp h1

lemma powResIdeal_galois_span_natCast {q : ℕ} (hq : q.Prime) (hql : q ≠ l)
    {α : CycR l} (hα : IsCoprime (span {α}) (span {(q : CycR l)})) (σ : Gal(CycK l / ℚ)) :
    powResIdeal (σ • α) (span {(q : CycR l)}) =
      (powResIdeal α (span {(q : CycR l)})) ^
        (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σ).val.val := by
  have hq_ne : (span {(q : CycR l)}) ≠ ⊥ := by simp [hq.ne_zero]
  have hlam_cop := isCoprime_lamR_span_prime hq hql
  let e := galRestrict ℤ ℚ (CycK l) (CycR l) σ
  have hsmul_q : σ • (span {(q : CycR l)}) = span {(q : CycR l)} := by
    rw [galois_smul_span_singleton, ← galRestrict_eq_smul, map_natCast]
  have hfac_eq : (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map (fun 𝔭 => σ • 𝔭) =
      UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)}) := by
    have hrel : Multiset.Rel Associated
        ((UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map (fun 𝔭 => σ • 𝔭))
        (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})) := by
      apply UniqueFactorizationMonoid.factors_unique
      · intro 𝔭 h𝔭
        obtain ⟨𝔭₀, h𝔭₀, rfl⟩ := Multiset.mem_map.mp h𝔭
        obtain ⟨hpr, hbot, _⟩ := mem_normalizedFactors_prime h𝔭₀
        have hpr' : (σ • 𝔭₀).IsPrime := by
          rw [galois_smul_ideal_eq_map]; exact Ideal.map_isPrime_of_equiv e.toRingEquiv
        have hbot' : σ • 𝔭₀ ≠ ⊥ := fun h0 => hbot (by rw [← inv_smul_smul σ 𝔭₀, h0]; simp)
        exact (Ideal.prime_of_isPrime hbot' hpr').irreducible
      · intro 𝔭 h𝔭; exact (UniqueFactorizationMonoid.prime_of_normalized_factor 𝔭 h𝔭).irreducible
      · rw [Ideal.prod_normalizedFactors_eq_self hq_ne]
        have hprod_smul : ∀ m : Multiset (Ideal (CycR l)),
            (m.map (fun 𝔭 => σ • 𝔭)).prod = σ • m.prod := fun m => by
          refine Multiset.induction_on m (by rw [Multiset.map_zero, Multiset.prod_zero,
            Ideal.one_eq_top, galois_smul_ideal_eq_map, Ideal.map_top]) fun a s ih => ?_
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, galois_smul_mul_ideal]
        rw [hprod_smul, Ideal.prod_normalizedFactors_eq_self hq_ne, hsmul_q]
        exact Associated.refl _
    exact Multiset.rel_eq.mp (hrel.mono fun _ _ _ _ hab => associated_iff_eq.mp hab)
  unfold powResIdeal
  conv_lhs => rw [← hfac_eq]
  rw [Multiset.map_map, multiset_prod_pow, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 => ?_)
  obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔭
  have : 𝔭.IsPrime := hpr
  have hlam𝔭 : lamR l ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam_cop.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  have hα𝔭 : α ∉ 𝔭 := fun hm =>
    hpr.ne_top (eq_top_iff.mpr <| by rw [← hα.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
  exact powResSymb_galois hbot hlam𝔭 hα𝔭 σ

end PowerResidueSymbol

section GaussSumAndStickelberger

variable {l : ℕ} [hl : Fact l.Prime]

lemma of_mem_map_ideal_iff {A : Type*} [CommRing A] {g : A[X]} (hg : g.Monic) (hdeg : 0 < g.natDegree)
    (I : Ideal A) (r : A) :
    AdjoinRoot.of g r ∈ Ideal.map (AdjoinRoot.of g) I ↔ r ∈ I := by
  constructor
  · intro hmem
    let pb := AdjoinRoot.powerBasis' hg
    have hall : ∀ x ∈ Ideal.map (AdjoinRoot.of g) I, ∀ i : Fin pb.dim, pb.basis.repr x i ∈ I := by
      intro x hx
      rw [Ideal.map] at hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨a, ha, rfl⟩ i
        have h1 : AdjoinRoot.of g a = a • (1 : AdjoinRoot g) := by rw [Algebra.smul_def, mul_one]; rfl
        rw [h1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact I.mul_mem_right _ ha
      · intro i; simp
      · intro x y _ _ hx hy i
        rw [map_add, Finsupp.coe_add, Pi.add_apply]; exact I.add_mem (hx i) (hy i)
      · intro s x _ hx i
        have hs : s = ∑ j : Fin pb.dim, pb.basis.repr s j • pb.basis j := (pb.basis.sum_repr s).symm
        have hx' : x = ∑ k : Fin pb.dim, pb.basis.repr x k • pb.basis k := (pb.basis.sum_repr x).symm
        have hmul : s * x = ∑ j : Fin pb.dim, ∑ k : Fin pb.dim,
            (pb.basis.repr s j * pb.basis.repr x k) • (pb.basis j * pb.basis k) := by
          conv_lhs => rw [hs, hx']
          rw [sum_mul]; refine sum_congr rfl fun j _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
        rw [smul_eq_mul, hmul, map_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        refine I.sum_mem fun j _ => ?_
        rw [map_sum]; simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
        refine I.sum_mem fun k _ => ?_
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact I.mul_mem_right _ (I.mul_mem_left _ (hx k))
    have h0 := hall (AdjoinRoot.of g r) hmem ⟨0, by simpa [pb] using hdeg⟩
    have hrep0 : pb.basis.repr (AdjoinRoot.of g r) ⟨0, by simpa [pb] using hdeg⟩ = r := by
      have h1 : AdjoinRoot.of g r = r • pb.basis ⟨0, by simpa [pb] using hdeg⟩ := by
        rw [pb.basis_eq_pow, pow_zero, Algebra.smul_def, mul_one]; rfl
      rw [h1, map_smul, pb.basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
    rwa [hrep0] at h0
  · exact Ideal.mem_map_of_mem _

lemma zmod_units_pow_sum_eq_zero {p : ℕ} [hp : Fact p.Prime] {s : ℕ} (hs0 : 0 < s) (hs : s < p - 1) :
    ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ s = 0 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have hgs_ne : (g : ZMod p) ^ s ≠ 1 := fun h1 =>
    absurd (Nat.le_of_dvd hs0 (hord ▸ orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using h1))))
      (not_le.mpr hs)
  have hmul : (g : ZMod p) ^ s * ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ s =
      ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ s := by
    rw [mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => by simp [mul_pow]
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hgs_ne)

lemma sum_pow_mul_choose_zmod_eq_zero {p : ℕ} [hp : Fact p.Prime] {d k : ℕ}
    (hd0 : 0 < d) (hdk : d + k < p - 1) :
    ((∑ a ∈ Ico 1 p, a ^ d * Nat.choose a k : ℕ) : ZMod p) = 0 := by
  have hk_lt : k < p := by omega
  have hfac_ne : ((k.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (hp.out.dvd_factorial.mp h) (by omega)
  suffices h : ((k.factorial : ℕ) : ZMod p) * ((∑ a ∈ Ico 1 p, a ^ d * Nat.choose a k : ℕ) : ZMod p) = 0 from
    (mul_eq_zero.mp h).resolve_left hfac_ne
  push_cast; rw [mul_sum]
  have hdesc : ∀ a : ℕ, (k.factorial : ZMod p) * (Nat.choose a k : ZMod p) =
      ∏ i ∈ range k, ((a : ZMod p) - (i : ZMod p)) := by
    intro a
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
    clear hdk hk_lt hfac_ne
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Nat.descFactorial_succ, prod_range_succ, Nat.cast_mul, ← ih]
      by_cases hja : j ≤ a
      · rw [Nat.cast_sub hja]; ring
      · have h0 : Nat.descFactorial a j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        rw [h0, Nat.cast_zero, mul_zero, zero_mul]
  have hrew : ∑ a ∈ Ico 1 p, (k.factorial : ZMod p) * ((a : ZMod p) ^ d * (Nat.choose a k : ZMod p)) =
      ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ d * (∏ i ∈ range k, ((a : ZMod p) - (i : ZMod p))) := by
    have h1 : ∑ a ∈ Ico 1 p, (k.factorial : ZMod p) * ((a : ZMod p) ^ d * (Nat.choose a k : ZMod p)) =
        ∑ a ∈ Ico 1 p, (a : ZMod p) ^ d * ∏ i ∈ range k, ((a : ZMod p) - (i : ZMod p)) :=
      sum_congr rfl fun a _ => by rw [← hdesc a]; ring
    rw [h1]; symm
    refine Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => a.val.val)
      (fun a _ => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => a.ne_zero (by
        have := ZMod.natCast_zmod_val a.val; rw [h0, Nat.cast_zero] at this; exact this.symm),
        ZMod.val_lt a.val⟩)
      (fun a _ b _ h => Units.ext (ZMod.val_injective p h))
      (fun n hn => ?_) (fun _ _ => by simp)
    obtain ⟨hn1, hnp⟩ := mem_Ico.mp hn
    have hne : (n : ZMod p) ≠ 0 := fun h0 =>
      absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0)) (by omega)
    exact ⟨Units.mk0 (n : ZMod p) hne, mem_univ _, by simp [Units.mk0, ZMod.val_natCast_of_lt hnp]⟩
  rw [hrew]
  let P : (ZMod p)[X] := ∏ i ∈ range k, (X - C (i : ZMod p))
  have hP_deg : P.natDegree ≤ k := by
    calc P.natDegree ≤ ∑ i ∈ range k, (X - C (i : ZMod p)).natDegree := natDegree_prod_le _ _
      _ = ∑ _i ∈ range k, 1 := sum_congr rfl fun i _ => natDegree_X_sub_C _
      _ = k := by simp
  have hP_eval : ∀ x : ZMod p, (∏ i ∈ range k, (x - (i : ZMod p))) =
      ∑ j ∈ range (k + 1), P.coeff j * x ^ j := fun x => by
    rw [← show P.eval x = ∏ i ∈ range k, (x - (i : ZMod p)) by simp [P, eval_prod],
      eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
  simp_rw [hP_eval, mul_sum]; rw [sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hpull : ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ d * (P.coeff j * (a : ZMod p) ^ j) =
      P.coeff j * ∑ a : (ZMod p)ˣ, (a : ZMod p) ^ (d + j) := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by rw [pow_add]; ring
  rw [hpull, zmod_units_pow_sum_eq_zero (by omega) (by omega), mul_zero]

set_option maxHeartbeats 1600000 in
/-- Main Stickelberger + Gauss-sum package for a degree-1 prime ideal `𝔭` (`absNorm 𝔭 = p ≠ l`). -/
theorem exists_stickelberger_element (hl2 : l ≠ 2) {𝔭 : Ideal (CycR l)} [h𝔭 : 𝔭.IsPrime]
    {p : ℕ} (hp : p.Prime) (hpl : p ≠ l) (hnorm : Ideal.absNorm 𝔭 = p) :
    ∃ Φ : CycR l,
      IsPrimary Φ ∧
      (∀ φ : CycK l →+* ℂ, ‖φ (Φ : CycK l)‖ ^ 2 = (p : ℝ) ^ l) ∧
      span {Φ} = ∏ t : (ZMod l)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val) ∧
      (∀ q : ℕ, q.Prime → q ≠ l → q ≠ p →
        powResIdeal Φ (span {(q : CycR l)}) = powResSymb (q : CycR l) 𝔭) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbot : 𝔭 ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [hnorm]; exact hp.ne_zero)
  have : 𝔭.IsMaximal := h𝔭.isMaximal hbot
  have hlam : lamR l ∉ 𝔭 := by
    intro hm
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
    rw [absNorm_span_lamR, hnorm] at hdvd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp hdvd)
  have hl_dvd_p1 : l ∣ (p - 1) := by rw [← hnorm]; exact dvd_absNorm_sub_one hbot hlam
  have hp_in_𝔭 : (p : CycR l) ∈ 𝔭 := by rw [← hnorm]; exact Ideal.absNorm_mem 𝔭
  let gP : (CycR l)[X] := Polynomial.cyclotomic p (CycR l)
  have hgP_monic : gP.Monic := Polynomial.cyclotomic.monic p (CycR l)
  have hgP_deg : gP.natDegree = p - 1 := by rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hgP_deg_pos : 0 < gP.natDegree := by rw [hgP_deg]; have := hp.two_le; omega
  let S := AdjoinRoot gP
  let ξ : S := AdjoinRoot.root gP
  let ofR : CycR l →+* S := AdjoinRoot.of gP
  have hgP_eq : gP = ∑ i ∈ range p, (X : (CycR l)[X]) ^ i := Polynomial.cyclotomic_prime (CycR l) p
  have hξ_root : Polynomial.aeval ξ gP = 0 := by rw [AdjoinRoot.aeval_eq]; simp
  have hξ_sum : ∑ i ∈ range p, ξ ^ i = 0 := by
    have h0 := congrArg (Polynomial.aeval ξ) hgP_eq
    rw [hξ_root, map_sum] at h0
    simpa [map_pow] using h0.symm
  have hξ_pow_p : ξ ^ p = 1 := by
    have h0 := congrArg (Polynomial.aeval ξ) (Polynomial.cyclotomic_prime_mul_X_sub_one (CycR l) p)
    simp only [map_mul, map_sub, map_pow, aeval_X, map_one] at h0
    change Polynomial.aeval ξ gP * (ξ - 1) = ξ ^ p - 1 at h0
    rw [hξ_root, zero_mul] at h0
    exact sub_eq_zero.mp h0.symm
  have hξ_units_sum : ∑ a : (ZMod p)ˣ, ξ ^ a.val.val = -1 := by
    have hbi : ∑ a : (ZMod p)ˣ, ξ ^ a.val.val = ∑ i ∈ Ico 1 p, ξ ^ i := by
      refine Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => a.val.val)
        (fun a _ => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => a.ne_zero (by
          have := ZMod.natCast_zmod_val a.val; rw [h0, Nat.cast_zero] at this; exact this.symm),
          ZMod.val_lt a.val⟩)
        (fun a _ b _ h => Units.ext (ZMod.val_injective p h))
        (fun n hn => ?_) (fun _ _ => rfl)
      obtain ⟨hn1, hnp⟩ := mem_Ico.mp hn
      have hne : (n : ZMod p) ≠ 0 := fun h0 =>
        absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0)) (by omega)
      exact ⟨Units.mk0 (n : ZMod p) hne, mem_univ _, by simp [Units.mk0, ZMod.val_natCast_of_lt hnp]⟩
    rw [hbi]
    have hsplit : ∑ i ∈ range p, ξ ^ i = 1 + ∑ i ∈ Ico 1 p, ξ ^ i := by
      rw [show range p = insert 0 (Ico 1 p) by ext i; simp only [mem_range, mem_insert, mem_Ico]; omega,
        sum_insert (by simp), pow_zero]
    rw [hsplit] at hξ_sum; exact eq_neg_of_add_eq_zero_right hξ_sum
  have hξ_pow_mod : ∀ n : ℕ, ξ ^ n = ξ ^ (n % p) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n p]
    rw [pow_add, pow_mul, hξ_pow_p, one_pow, one_mul]
  let χ : (ZMod p)ˣ → CycR l := fun a => powResSymb ((a.val.val : ℕ) : CycR l) 𝔭
  have ha_not_mem : ∀ a : (ZMod p)ˣ, ((a.val.val : ℕ) : CycR l) ∉ 𝔭 := by
    intro a hm
    have ha_pos : 0 < a.val.val := Nat.pos_of_ne_zero fun h0 => a.ne_zero (by
      have := ZMod.natCast_zmod_val a.val; rw [h0, Nat.cast_zero] at this; exact this.symm)
    have hcop : Nat.Coprime a.val.val p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha_pos (ZMod.val_lt a.val))).symm
    have hbez := Nat.gcd_eq_gcd_ab a.val.val p
    rw [hcop.gcd_eq_one] at hbez
    have h1 : (1 : CycR l) ∈ 𝔭 := by
      have hc : (1 : CycR l) = ((a.val.val : ℕ) : CycR l) * (Nat.gcdA a.val.val p : CycR l) +
          (p : CycR l) * (Nat.gcdB a.val.val p : CycR l) := by
        have := congrArg (Int.cast (R := CycR l)) hbez; push_cast at this; exact this
      rw [hc]; exact 𝔭.add_mem (𝔭.mul_mem_right _ hm) (𝔭.mul_mem_right _ hp_in_𝔭)
    exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1 isUnit_one)
  have hχ_mul : ∀ a b : (ZMod p)ˣ, χ (a * b) = χ a * χ b := fun a b => by
    change powResSymb (((a * b).val.val : ℕ) : CycR l) 𝔭 =
      powResSymb ((a.val.val : ℕ) : CycR l) 𝔭 * powResSymb ((b.val.val : ℕ) : CycR l) 𝔭
    have hsub : (((a * b).val.val : ℕ) : CycR l) - ((a.val.val : ℕ) : CycR l) * ((b.val.val : ℕ) : CycR l) ∈ 𝔭 := by
      have hmod : ((a * b).val.val : ℤ) ≡ (a.val.val : ℤ) * (b.val.val : ℤ) [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
      have heq : (((a * b).val.val : ℕ) : CycR l) - ((a.val.val : ℕ) : CycR l) * ((b.val.val : ℕ) : CycR l) =
          (p : CycR l) * (k : CycR l) := by
        have := congrArg (Int.cast (R := CycR l)) hk; push_cast at this; exact this
      rw [heq]; exact 𝔭.mul_mem_right _ hp_in_𝔭
    rw [powResSymb_congr hbot hlam (ha_not_mem (a * b)) hsub,
      powResSymb_mul hbot hlam (ha_not_mem a) (ha_not_mem b)]
  have hχ_one : χ 1 = 1 := by
    change powResSymb (((1 : (ZMod p)ˣ).val.val : ℕ) : CycR l) 𝔭 = 1
    rw [Units.val_one, ZMod.val_one, Nat.cast_one]; exact powResSymb_one hbot hlam
  have hχ_neg_one : χ (-1) = 1 := by
    change powResSymb (((-1 : (ZMod p)ˣ).val.val : ℕ) : CycR l) 𝔭 = 1
    have hsub : (((-1 : (ZMod p)ˣ).val.val : ℕ) : CycR l) - (-1 : CycR l) ∈ 𝔭 := by
      have hmod : ((-1 : (ZMod p)ˣ).val.val : ℤ) ≡ -1 [ZMOD p] := by
        rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
      have heq : (((-1 : (ZMod p)ˣ).val.val : ℕ) : CycR l) - (-1 : CycR l) = (p : CycR l) * (k : CycR l) := by
        have := congrArg (Int.cast (R := CycR l)) hk; push_cast at this; exact this
      rw [heq]; exact 𝔭.mul_mem_right _ hp_in_𝔭
    rw [powResSymb_congr hbot hlam (ha_not_mem (-1)) hsub]; exact powResSymb_neg_one hl2 hbot hlam
  have hχ_pow_l : ∀ a : (ZMod p)ˣ, χ a ^ l = 1 := fun a => powResSymb_pow_l _ _
  have hχ_inv : ∀ a : (ZMod p)ˣ, χ a⁻¹ = χ a ^ (l - 1) := fun a => by
    have h1 : χ a * χ a⁻¹ = 1 := by rw [← hχ_mul, mul_inv_cancel, hχ_one]
    have h2 : χ a * χ a ^ (l - 1) = 1 := by
      rw [← pow_succ', show l - 1 + 1 = l by have := hl.out.one_lt; omega, hχ_pow_l]
    calc χ a⁻¹ = χ a⁻¹ * (χ a * χ a ^ (l - 1)) := by rw [h2, mul_one]
      _ = (χ a * χ a⁻¹) * χ a ^ (l - 1) := by ring
      _ = χ a ^ (l - 1) := by rw [h1, one_mul]
  have hχ_nontriv : ∃ a : (ZMod p)ˣ, χ a ≠ 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    refine ⟨g, fun h1 => ?_⟩
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime hp]
    have hmk := (powResSymb_spec hbot hlam (ha_not_mem g)).2
    change Ideal.Quotient.mk 𝔭 (χ g) = _ at hmk
    rw [h1, map_one, hnorm] at hmk
    -- `g.val.val ^ ((p - 1) / l) - 1 ∈ 𝔭`, so `p ∣ (g.val.val ^ ((p - 1) / l) - 1)` in `ℤ`!
    have hmem_z : (((g.val.val ^ ((p - 1) / l) : ℤ) - 1 : ℤ) : CycR l) ∈ 𝔭 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
        Int.cast_one, ← map_natCast (Ideal.Quotient.mk 𝔭), ← hmk, sub_self]
    have hp_dvd_z : (p : ℤ) ∣ ((g.val.val ^ ((p - 1) / l) : ℤ) - 1) := by
      have hcomap : 𝔭.comap (algebraMap ℤ (CycR l)) = Ideal.span {(p : ℤ)} := by
        symm
        refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (h𝔭.comap _).ne_top ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
        exact hp_in_𝔭
      have hmem_span : ((g.val.val ^ ((p - 1) / l) : ℤ) - 1 : ℤ) ∈ Ideal.span {(p : ℤ)} := by
        rw [← hcomap, Ideal.mem_comap, algebraMap_int_eq]; exact hmem_z
      exact Ideal.mem_span_singleton.mp hmem_span
    have hgp : g ^ ((p - 1) / l) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      have h0 : (((g.val.val ^ ((p - 1) / l) : ℤ) - 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_dvd_z
      push_cast at h0
      rw [ZMod.natCast_zmod_val] at h0
      exact sub_eq_zero.mp h0
    have hdvd : (p - 1) ∣ ((p - 1) / l) := by
      have := orderOf_dvd_of_pow_eq_one hgp
      rwa [hord] at this
    have hlt : (p - 1) / l < p - 1 := Nat.div_lt_self (by have := hp.two_le; omega) hl.out.one_lt
    have hmul := Nat.div_mul_cancel hl_dvd_p1
    have hpos : 0 < (p - 1) / l := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hmul; have := hp.two_le; omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  have hχ_sum_zero : ∑ a : (ZMod p)ˣ, χ a = 0 := by
    obtain ⟨g, hg⟩ := hχ_nontriv
    have hmul : χ g * ∑ a : (ZMod p)ˣ, χ a = ∑ a : (ZMod p)ˣ, χ a := by
      rw [mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun a => (hχ_mul g a).symm
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hmul, sub_self])).resolve_left (sub_ne_zero.mpr hg)
  let gs : ℕ → S := fun t => ∑ a : (ZMod p)ˣ, ofR (χ a ^ t) * ξ ^ a.val.val
  have hτ_root : ∀ c : (ZMod p)ˣ, Polynomial.eval₂ ofR (ξ ^ c.val.val) gP = 0 := fun c => by
    rw [congrArg (Polynomial.eval₂ ofR (ξ ^ c.val.val)) hgP_eq, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have hbi : ∑ i ∈ range p, (ξ ^ c.val.val) ^ i = ∑ i ∈ range p, ξ ^ i := by
      have hrew : ∀ i ∈ range p, (ξ ^ c.val.val) ^ i = ξ ^ ((c.val * (i : ZMod p)).val) := fun i _ => by
        rw [← pow_mul, hξ_pow_mod]; congr 1
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
      rw [sum_congr rfl hrew]
      have hc_inv_mul : c⁻¹.val * c.val = 1 := by exact_mod_cast Units.inv_mul c
      have hc_mul_inv : c.val * c⁻¹.val = 1 := by exact_mod_cast Units.mul_inv c
      refine Finset.sum_bij (fun i _ => (c.val * (i : ZMod p)).val)
        (fun i _ => mem_range.mpr (ZMod.val_lt _))
        (fun i hi j hj heq => ?_)
        (fun j hj => ?_) (fun _ _ => rfl)
      · have h2 : (i : ZMod p) = (j : ZMod p) := by
          have := congrArg (fun x => c⁻¹.val * x) (ZMod.val_injective p heq)
          rw [← mul_assoc, ← mul_assoc, hc_inv_mul, one_mul, one_mul] at this
          exact this
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at h3
      · refine ⟨(c⁻¹.val * (j : ZMod p)).val, mem_range.mpr (ZMod.val_lt _), ?_⟩
        rw [ZMod.natCast_zmod_val, ← mul_assoc, hc_mul_inv, one_mul,
          ZMod.val_natCast_of_lt (mem_range.mp hj)]
    rw [hbi, hξ_sum]
  let τ : (ZMod p)ˣ → (S →+* S) := fun c => AdjoinRoot.lift ofR (ξ ^ c.val.val) (hτ_root c)
  have hτ_ξ : ∀ c : (ZMod p)ˣ, τ c ξ = ξ ^ c.val.val := fun c => AdjoinRoot.lift_root (hτ_root c)
  have hτ_of : ∀ (c : (ZMod p)ˣ) (r : CycR l), τ c (ofR r) = ofR r := fun c r => AdjoinRoot.lift_of (hτ_root c)
  have hτ_gs : ∀ (c : (ZMod p)ˣ) (t : ℕ), τ c (gs t) = ofR (χ c⁻¹ ^ t) * gs t := fun c t => by
    dsimp [gs]; rw [map_sum, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun a => ?_
    rw [map_mul, hτ_of, map_pow (τ c), hτ_ξ, ← pow_mul]
    change ofR (χ a ^ t) * ξ ^ (c.val.val * a.val.val) =
      ofR (χ c⁻¹ ^ t) * (ofR (χ (c * a) ^ t) * ξ ^ (c * a).val.val)
    rw [hξ_pow_mod, ← mul_assoc, ← map_mul, ← mul_pow, ← hχ_mul, inv_mul_cancel_left]
    congr 2; rw [Units.val_mul, ZMod.val_mul]
  have hfixed : ∀ c : (ZMod p)ˣ, τ c (gs 1 ^ l) = gs 1 ^ l := fun c => by
    rw [map_pow, hτ_gs c 1, mul_pow, ← map_pow, pow_one, hχ_pow_l, map_one, one_mul]
  -- Extract `Φ : CycR l` with `ofR Φ = gs 1 ^ l`
  obtain ⟨Φ, hΦ_eq⟩ : ∃ Φ : CycR l, ofR Φ = gs 1 ^ l := by
    let pb := AdjoinRoot.powerBasis' hgP_monic
    let x := gs 1 ^ l
    let i0 : Fin pb.dim := ⟨0, by simpa [pb] using hgP_deg_pos⟩
    let r0 : CycR l := pb.basis.repr x i0
    refine ⟨r0, ?_⟩
    have hx_exp : x = ∑ i : Fin pb.dim, ofR (pb.basis.repr x i) * ξ ^ (i : ℕ) := by
      conv_lhs => rw [← pb.basis.sum_repr x]
      refine sum_congr rfl fun i _ => by rw [pb.basis_eq_pow, Algebra.smul_def]; rfl
    have hsum_τ : ((p - 1 : ℕ) : S) * x = ∑ c : (ZMod p)ˣ, τ c x := by
      rw [sum_congr rfl fun c _ => hfixed c, sum_const, card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime hp, nsmul_eq_mul]
    have hsum_rhs : ∑ c : (ZMod p)ˣ, τ c x =
        ofR (((p - 1 : ℕ) : CycR l) * r0 - ∑ i ∈ univ.filter (fun i : Fin pb.dim => 0 < (i : ℕ)),
          pb.basis.repr x i) := by
      conv_lhs => enter [2, c]; rw [hx_exp, map_sum]
      rw [sum_comm, ← add_sum_erase _ _ (mem_univ i0)]
      have hterm0 : ∑ c : (ZMod p)ˣ, τ c (ofR (pb.basis.repr x i0) * ξ ^ (i0 : ℕ)) =
          ofR (((p - 1 : ℕ) : CycR l) * r0) := by
        simp only [i0, pow_zero, mul_one, hτ_of, sum_const, card_univ, ZMod.card_units_eq_totient,
          Nat.totient_prime hp, nsmul_eq_mul, map_mul, map_natCast]; rfl
      have hrest : ∑ i ∈ univ.erase i0, ∑ c : (ZMod p)ˣ, τ c (ofR (pb.basis.repr x i) * ξ ^ (i : ℕ)) =
          ofR (-(∑ i ∈ univ.filter (fun i : Fin pb.dim => 0 < (i : ℕ)), pb.basis.repr x i)) := by
        have her : univ.erase i0 = univ.filter (fun i : Fin pb.dim => 0 < (i : ℕ)) := by
          ext i
          have hi0_val : (i0 : ℕ) = 0 := rfl
          simp only [mem_erase, mem_univ, and_true, mem_filter, true_and, ne_eq, Fin.ext_iff, hi0_val]
          omega
        rw [her, map_neg, map_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun i hi => ?_
        have hi0 : 0 < (i : ℕ) := (mem_filter.mp hi).2
        have hilt : (i : ℕ) < p := by
          have : (i : ℕ) < p - 1 := by simpa [pb, hgP_deg] using i.2
          have := hp.two_le; omega
        have hi_ne : ((i : ℕ) : ZMod p) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd hi0 ((ZMod.natCast_eq_zero_iff _ p).mp h0)) (by omega)
        let ui : (ZMod p)ˣ := Units.mk0 ((i : ℕ) : ZMod p) hi_ne
        have hinner : ∑ c : (ZMod p)ˣ, τ c (ofR (pb.basis.repr x i) * ξ ^ (i : ℕ)) =
            ofR (pb.basis.repr x i) * ∑ c : (ZMod p)ˣ, ξ ^ (c * ui).val.val := by
          rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
          rw [map_mul, hτ_of, map_pow (τ c), hτ_ξ, ← pow_mul, hξ_pow_mod]
          congr 2
          rw [Units.val_mul, ZMod.val_mul, show ui.val = ((i : ℕ) : ZMod p) from rfl, ZMod.val_natCast_of_lt hilt]
        rw [hinner, Fintype.sum_equiv (Equiv.mulRight ui) (fun c => ξ ^ (c * ui).val.val)
          (fun c => ξ ^ c.val.val) (fun _ => rfl), hξ_units_sum, mul_neg_one]
      rw [hterm0, hrest, ← map_add, sub_eq_add_neg]
    have hcoeff_zero : ∀ i : Fin pb.dim, 0 < (i : ℕ) → pb.basis.repr x i = 0 := by
      intro i hi
      set sc : CycR l := ((p - 1 : ℕ) : CycR l) * r0 -
        ∑ j ∈ univ.filter (fun j : Fin pb.dim => 0 < (j : ℕ)), pb.basis.repr x j
      have heq_s : ((p - 1 : ℕ) : CycR l) • x = ofR sc := by
        rw [Algebra.smul_def, ← hsum_rhs, ← hsum_τ]; simp
      have hrep := congrArg (fun y => pb.basis.repr y i) heq_s
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hrep
      have hrhs_rep : pb.basis.repr (ofR sc) i = 0 := by
        have h1 : ofR sc = sc • pb.basis i0 := by rw [pb.basis_eq_pow, pow_zero, Algebra.smul_def, mul_one]; rfl
        rw [h1, map_smul, pb.basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_of_ne (fun h => absurd (congrArg Fin.val h) (by simp [i0]; omega))]
      rw [hrhs_rep] at hrep
      exact (mul_eq_zero.mp hrep).resolve_left (Nat.cast_ne_zero.mpr (by have := hp.two_le; omega))
    change ofR r0 = x
    rw [hx_exp, Finset.sum_eq_single i0]
    · simp [r0, i0]
    · intro i _ hne
      rw [hcoeff_zero i (Nat.pos_of_ne_zero fun h => hne (Fin.ext h)), map_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  -- Step 2: `gs 1 * gs (l - 1) = p`
  have hprod_gs : gs 1 * gs (l - 1) = ofR (p : CycR l) := by
    dsimp [gs]; rw [sum_mul]; simp_rw [mul_sum]
    have hrew : ∑ a : (ZMod p)ˣ, ∑ b : (ZMod p)ˣ,
        (ofR (χ a ^ 1) * ξ ^ a.val.val) * (ofR (χ b ^ (l - 1)) * ξ ^ b.val.val) =
        ∑ u : (ZMod p)ˣ, ofR (χ u) * ∑ b : (ZMod p)ˣ, ξ ^ ((u.val + 1) * b.val).val := by
      rw [sum_comm]
      have hinner : ∀ b : (ZMod p)ˣ,
          ∑ a : (ZMod p)ˣ, (ofR (χ a ^ 1) * ξ ^ a.val.val) * (ofR (χ b ^ (l - 1)) * ξ ^ b.val.val) =
          ∑ u : (ZMod p)ˣ, ofR (χ u) * ξ ^ ((u.val + 1) * b.val).val := fun b => by
        refine Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ fun a => ?_
        have hχab : χ a ^ 1 * χ b ^ (l - 1) = χ (a * b⁻¹) := by rw [pow_one, ← hχ_inv, hχ_mul]
        have hmul : (ofR (χ a ^ 1) * ξ ^ a.val.val) * (ofR (χ b ^ (l - 1)) * ξ ^ b.val.val) =
            ofR (χ (a * b⁻¹)) * ξ ^ (a.val.val + b.val.val) := by
          rw [← hχab, map_mul, pow_add]; ring
        rw [hmul, hξ_pow_mod]
        change ofR (χ (a * b⁻¹)) * ξ ^ ((a.val.val + b.val.val) % p) =
          ofR (χ (a * b⁻¹)) * ξ ^ (((a * b⁻¹).val + 1) * b.val).val
        congr 2
        have hz : ((a * b⁻¹).val + 1) * b.val = a.val + b.val := by
          have hb_inv : b⁻¹.val * b.val = 1 := by exact_mod_cast Units.inv_mul b
          rw [add_mul, one_mul, Units.val_mul, mul_assoc, hb_inv, mul_one]
        rw [hz, ZMod.val_add]
      simp_rw [hinner]; rw [sum_comm]
      exact sum_congr rfl fun u _ => (mul_sum ..).symm
    rw [hrew]
    have hsplit : ∑ u : (ZMod p)ˣ, ofR (χ u) * ∑ b : (ZMod p)ˣ, ξ ^ ((u.val + 1) * b.val).val =
        ofR (χ (-1)) * ((p - 1 : ℕ) : S) + ∑ u ∈ univ.erase (-1 : (ZMod p)ˣ), ofR (χ u) * (-1 : S) := by
      rw [← add_sum_erase _ _ (mem_univ (-1 : (ZMod p)ˣ))]
      congr 1
      · congr 1
        simp [ZMod.card_units_eq_totient, Nat.totient_prime hp]
      · refine sum_congr rfl fun u hu => ?_
        have hu_ne : u.val + 1 ≠ 0 := fun h0 =>
          (mem_erase.mp hu).1 (Units.ext (eq_neg_of_add_eq_zero_left h0))
        let w : (ZMod p)ˣ := Units.mk0 (u.val + 1) hu_ne
        congr 1
        have heq : ∑ b : (ZMod p)ˣ, ξ ^ ((u.val + 1) * b.val).val =
            ∑ b : (ZMod p)ˣ, ξ ^ (w * b).val.val := rfl
        rw [heq, Fintype.sum_equiv (Equiv.mulLeft w) (fun b => ξ ^ (w * b).val.val)
          (fun b => ξ ^ b.val.val) (fun _ => rfl), hξ_units_sum]
    rw [hsplit, hχ_neg_one, map_one, one_mul]
    have hsum_er : ∑ u ∈ univ.erase (-1 : (ZMod p)ˣ), ofR (χ u) = -1 := by
      have h0 : ∑ u : (ZMod p)ˣ, ofR (χ u) = 0 := by rw [← map_sum, hχ_sum_zero, map_zero]
      rw [← add_sum_erase _ _ (mem_univ (-1 : (ZMod p)ˣ)), hχ_neg_one, map_one] at h0
      exact eq_neg_of_add_eq_zero_right h0
    have hmul_neg : ∑ u ∈ univ.erase (-1 : (ZMod p)ˣ), ofR (χ u) * (-1 : S) = 1 := by
      rw [← sum_mul, hsum_er]; ring
    rw [hmul_neg, map_natCast, ← Nat.cast_one (R := S), ← Nat.cast_add, Nat.sub_add_cancel hp.one_lt.le]
  -- Galois action on `Φ`
  have hgal_S : ∀ σ : Gal(CycK l / ℚ),
      ofR (σ • Φ) = gs (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σ).val.val ^ l := by
    intro σ
    let e := galRestrict ℤ ℚ (CycK l) (CycR l) σ
    let eS : S →+* S := AdjoinRoot.lift (ofR.comp e.toRingHom) ξ (by
      rw [← Polynomial.eval₂_map, Polynomial.map_cyclotomic]; exact AdjoinRoot.eval₂_root gP)
    have heS_of : ∀ r : CycR l, eS (ofR r) = ofR (σ • r) := fun r => by
      change AdjoinRoot.lift (ofR.comp e.toRingHom) ξ _ (AdjoinRoot.of gP r) = ofR (σ • r)
      rw [AdjoinRoot.lift_of]; exact congrArg ofR (galRestrict_eq_smul σ r)
    have heS_ξ : eS ξ = ξ := AdjoinRoot.lift_root _
    rw [← heS_of, hΦ_eq, map_pow]; congr 1
    dsimp [gs]; rw [map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_mul, heS_of, map_pow eS, heS_ξ, pow_one,
      IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq l (CycK l) σ (hχ_pow_l a)]
  -- Step 3: `Φ * σ_{-1}(Φ) = p^l`, hence `‖φ Φ‖^2 = p^l`
  let σneg : Gal(CycK l / ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm (-1)
  have hσneg_val : (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σneg).val.val = l - 1 := by
    simp only [σneg, MulEquiv.apply_symm_apply, Units.val_neg, Units.val_one]
    rw [zmod_val_neg_of_ne_zero (one_ne_zero : (1 : ZMod l) ≠ 0), ZMod.val_one]
  have hΦ_conj_mul : Φ * (σneg • Φ) = (p : CycR l) ^ l := by
    have hS : ofR (Φ * (σneg • Φ)) = ofR ((p : CycR l) ^ l) := by
      rw [map_mul, hΦ_eq, hgal_S σneg, hσneg_val, ← mul_pow, hprod_gs, map_pow]
    have hsub : ofR (Φ * (σneg • Φ) - (p : CycR l) ^ l) ∈ Ideal.map ofR (⊥ : Ideal (CycR l)) := by
      rw [map_sub, hS, sub_self]; exact Ideal.zero_mem _
    exact sub_eq_zero.mp (Ideal.mem_bot.mp ((of_mem_map_ideal_iff hgP_monic hgP_deg_pos ⊥ _).mp hsub))
  have hnorm_sq : ∀ φ : CycK l →+* ℂ, ‖φ (Φ : CycK l)‖ ^ 2 = (p : ℝ) ^ l := by
    intro φ
    have hmul : φ (Φ : CycK l) * star (φ (Φ : CycK l)) = ((p : ℂ) ^ l) := by
      rw [star_embedding_eq_smul_neg φ Φ, NumberField.RingOfIntegers.coe_eq_algebraMap,
        NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← map_mul, hΦ_conj_mul]
      simp
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hmul
    simpa [← Complex.ofReal_natCast, ← Complex.ofReal_pow] using congrArg Complex.re hmul
  -- Step 4: `Φ ≡ -1 (mod l R)`, hence `IsPrimary Φ`
  have hΦ_mod_l : (l : CycR l) ∣ (Φ + 1) := by
    let J : Ideal S := Ideal.map ofR (span {(l : CycR l)})
    have hl0 : (l : S ⧸ J) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
      rw [show (l : S) = ofR (l : CycR l) by simp]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton _))
    have hq_mem : ofR (Φ + 1) ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_one, hΦ_eq, map_add, map_one]
      dsimp [gs]
      rw [map_pow, map_sum, sum_pow_eq_of_natCast_eq_zero hl.out hl0]
      have hterm : ∀ a : (ZMod p)ˣ,
          (Ideal.Quotient.mk J (ofR (χ a ^ 1) * ξ ^ a.val.val)) ^ l =
            Ideal.Quotient.mk J (ξ ^ (l * a.val.val)) := fun a => by
        rw [← map_pow, mul_pow, pow_one, ← map_pow, hχ_pow_l, map_one, one_mul, ← pow_mul, mul_comm]
      rw [sum_congr rfl fun a _ => hterm a, ← map_sum]
      have hcop_l : (l : ZMod p) ≠ 0 := fun h0 =>
        hpl ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp ((ZMod.natCast_eq_zero_iff l p).mp h0))
      let ul : (ZMod p)ˣ := Units.mk0 (l : ZMod p) hcop_l
      have hbi : ∑ a : (ZMod p)ˣ, ξ ^ (l * a.val.val) = -1 := by
        have hrew : ∀ a : (ZMod p)ˣ, ξ ^ (l * a.val.val) = ξ ^ (ul * a).val.val := fun a => by
          rw [hξ_pow_mod]; congr 1
          rw [Units.val_mul, ZMod.val_mul, show ul.val = (l : ZMod p) from rfl, ZMod.val_natCast, Nat.mod_mul_mod]
        rw [sum_congr rfl fun a _ => hrew a,
          Fintype.sum_equiv (Equiv.mulLeft ul) (fun a => ξ ^ (ul * a).val.val) (fun a => ξ ^ a.val.val) (fun _ => rfl),
          hξ_units_sum]
      rw [hbi, map_neg, map_one, neg_add_cancel]
    exact Ideal.mem_span_singleton.mp ((of_mem_map_ideal_iff hgP_monic hgP_deg_pos _ _).mp hq_mem)
  have hΦ_primary : IsPrimary Φ := by
    have hlam2 : lamR l ^ 2 ∣ (Φ - ((-1 : ℤ) : CycR l)) := by
      rw [show Φ - ((-1 : ℤ) : CycR l) = Φ + 1 by push_cast; ring]
      exact (lamR_pow_two_dvd_l hl2).trans hΦ_mod_l
    refine ⟨fun hd => ?_, ⟨-1, hlam2⟩⟩
    have h1 : lamR l ∣ (Φ + 1) := by
      have := (pow_dvd_pow (lamR l) (by decide : 1 ≤ 2)).trans ((lamR_pow_two_dvd_l hl2).trans hΦ_mod_l)
      simpa using this
    have hunit : IsUnit (lamR l) :=
      isUnit_of_dvd_one (by rw [show (1 : CycR l) = (Φ + 1) - Φ by ring]; exact dvd_sub h1 hd)
    exact ((zetaK_spec l).zeta_sub_one_prime').not_isUnit hunit
  -- Step 5: Stickelberger factorization
  have hstick : span {Φ} = ∏ t : (ZMod l)ˣ,
      (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val) := by
    let π : S := ξ - 1
    have hπ_pow : π ^ (p - 1) ∈ Ideal.map ofR 𝔭 := by
      have hpoly : gP.comp (X + 1) = ∑ k ∈ range p, C ((Nat.choose p (k + 1) : ℕ) : CycR l) * X ^ k := by
        have h1 : X * (gP.comp (X + 1)) = X * ∑ k ∈ range p, C ((Nat.choose p (k + 1) : ℕ) : CycR l) * X ^ k := by
          have hc := congrArg (fun q : (CycR l)[X] => q.comp (X + 1)) (Polynomial.cyclotomic_prime_mul_X_sub_one (CycR l) p)
          simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp,
            Polynomial.one_comp, add_sub_cancel_right] at hc
          change gP.comp (X + 1) * X = (X + 1) ^ p - 1 at hc
          rw [mul_comm, hc, add_pow, sum_range_succ']
          simp only [Nat.choose_zero_right, pow_zero, one_pow, mul_one, Nat.cast_one, add_sub_cancel_right,
            mul_sum]
          refine sum_congr rfl fun k _ => by rw [pow_succ', map_natCast]; ring
        exact mul_left_cancel₀ Polynomial.X_ne_zero h1
      have heval : ∑ k ∈ range p, ofR ((Nat.choose p (k + 1) : ℕ) : CycR l) * π ^ k = 0 := by
        have h0 := congrArg (Polynomial.aeval π) hpoly
        have hlhs : Polynomial.aeval π (gP.comp (X + 1)) = 0 := by
          rw [Polynomial.aeval_comp, map_add, aeval_X, map_one, show π + 1 = ξ by simp [π]]; exact hξ_root
        rw [hlhs] at h0; simpa [map_sum, map_mul, map_pow, ofR] using h0.symm
      rw [show range p = insert (p - 1) (range (p - 1)) by
          rw [← Finset.range_add_one, Nat.sub_add_cancel hp.one_lt.le],
        sum_insert (by simp), Nat.sub_add_cancel hp.one_lt.le, Nat.choose_self, Nat.cast_one,
        map_one, one_mul] at heval
      rw [eq_neg_of_add_eq_zero_left heval]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun k hk => ?_)
      have hk_lt : k < p - 1 := mem_range.mp hk
      obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega : k + 1 ≠ 0) (by omega : k + 1 < p)
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by
        rw [hc, Nat.cast_mul]; exact 𝔭.mul_mem_right _ hp_in_𝔭))
    have hdiv_each : ∀ t : (ZMod l)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val) ∣ span {Φ} := by
      intro t
      let σ : Gal(CycK l / ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t
      have ht_val : (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) σ).val.val = t.val.val := by
        dsimp [σ]; rw [MulEquiv.apply_symm_apply]
      have ht_pos : 0 < t.val.val := Nat.pos_of_ne_zero fun h0 => t.ne_zero (by
        have := ZMod.natCast_zmod_val t.val; rw [h0, Nat.cast_zero] at this; exact this.symm)
      have ht_lt : t.val.val < l := ZMod.val_lt t.val
      set u : ℕ := l - t.val.val
      set m : ℕ := (p - 1) / l
      have hml : m * l = p - 1 := Nat.div_mul_cancel hl_dvd_p1
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_mul] at hml; have := hp.two_le; omega
      have hgs_decomp : ∃ a0 ∈ Ideal.map ofR 𝔭, ∃ y : S, gs t.val.val = a0 + π ^ (m * u) * y := by
        let S1 : S := ∑ a ∈ Ico 1 p, ofR (((a ^ (m * t.val.val) : ℕ) : CycR l)) * ξ ^ a
        have hdiff_mem : gs t.val.val - S1 ∈ Ideal.map ofR 𝔭 := by
          have hS1_units : S1 = ∑ a : (ZMod p)ˣ, ofR (((a.val.val ^ (m * t.val.val) : ℕ) : CycR l)) * ξ ^ a.val.val := by
            symm
            refine Finset.sum_bij (fun (a : (ZMod p)ˣ) _ => a.val.val)
              (fun a _ => mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => a.ne_zero (by
                have := ZMod.natCast_zmod_val a.val; rw [h0, Nat.cast_zero] at this; exact this.symm),
                ZMod.val_lt a.val⟩)
              (fun a _ b _ h => Units.ext (ZMod.val_injective p h))
              (fun n hn => ?_) (fun _ _ => rfl)
            obtain ⟨hn1, hnp⟩ := mem_Ico.mp hn
            have hne : (n : ZMod p) ≠ 0 := fun h0 =>
              absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff n p).mp h0)) (by omega)
            exact ⟨Units.mk0 (n : ZMod p) hne, mem_univ _, by simp [Units.mk0, ZMod.val_natCast_of_lt hnp]⟩
          change (∑ a : (ZMod p)ˣ, ofR (χ a ^ t.val.val) * ξ ^ a.val.val) - S1 ∈ Ideal.map ofR 𝔭
          rw [hS1_units, ← sum_sub_distrib]
          refine Ideal.sum_mem _ fun a _ => ?_
          rw [← sub_mul, ← map_sub]
          refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, (powResSymb_spec hbot hlam (ha_not_mem a)).2,
            hnorm, ← pow_mul, Nat.cast_pow, map_pow, sub_self]
        have hS1_exp : S1 = ∑ k ∈ range p,
            ofR (((∑ a ∈ Ico 1 p, a ^ (m * t.val.val) * Nat.choose a k : ℕ) : CycR l)) * π ^ k := by
          dsimp [S1]
          have hξ1 : ∀ a ∈ Ico 1 p, ξ ^ a = ∑ k ∈ range p, ofR ((Nat.choose a k : ℕ) : CycR l) * π ^ k := by
            intro a ha
            have hap : a < p := (mem_Ico.mp ha).2
            rw [show ξ = π + 1 by simp [π], add_pow]
            rw [← sum_subset (range_mono (Nat.succ_le_of_lt hap)) (fun k _ hk => by
              have : a < k := by simp only [mem_range] at hk; omega
              rw [Nat.choose_eq_zero_of_lt this, Nat.cast_zero, map_zero, zero_mul])]
            exact sum_congr rfl fun k _ => by rw [one_pow, mul_one, mul_comm, map_natCast]
          have hstep : ∑ a ∈ Ico 1 p, ofR (((a ^ (m * t.val.val) : ℕ) : CycR l)) * ξ ^ a =
              ∑ a ∈ Ico 1 p, ∑ k ∈ range p,
                ofR (((a ^ (m * t.val.val) * Nat.choose a k : ℕ) : CycR l)) * π ^ k := by
            refine sum_congr rfl fun a ha => ?_
            rw [hξ1 a ha, mul_sum]
            exact sum_congr rfl fun k _ => by rw [← mul_assoc, ← map_mul, Nat.cast_mul]
          rw [hstep, sum_comm]
          exact sum_congr rfl fun k _ => by rw [← sum_mul, ← map_sum, Nat.cast_sum]
        have hmu_lt : m * u < p := by
          have : m * u < m * l := Nat.mul_lt_mul_of_pos_left (by omega) hm_pos
          omega
        have hS1_split : S1 =
            (∑ k ∈ range (m * u), ofR (((∑ a ∈ Ico 1 p, a ^ (m * t.val.val) * Nat.choose a k : ℕ) : CycR l)) * π ^ k) +
            π ^ (m * u) * (∑ k ∈ Ico (m * u) p,
              ofR (((∑ a ∈ Ico 1 p, a ^ (m * t.val.val) * Nat.choose a k : ℕ) : CycR l)) * π ^ (k - m * u)) := by
          rw [hS1_exp, ← sum_range_add_sum_Ico _ hmu_lt.le, mul_sum]
          congr 1
          exact sum_congr rfl fun k hk => by
            rw [← mul_assoc, mul_comm (π ^ (m * u)), mul_assoc, ← pow_add, Nat.add_sub_of_le (mem_Ico.mp hk).1]
        have hlo_mem : ∑ k ∈ range (m * u),
            ofR (((∑ a ∈ Ico 1 p, a ^ (m * t.val.val) * Nat.choose a k : ℕ) : CycR l)) * π ^ k ∈
            Ideal.map ofR 𝔭 := by
          refine Ideal.sum_mem _ fun k hk => ?_
          have hsum_tu : m * t.val.val + m * u = p - 1 := by
            rw [← mul_add, show t.val.val + u = l by omega, hml]
          have hdk : m * t.val.val + k < p - 1 := by have := mem_range.mp hk; omega
          obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ p).mp
            (sum_pow_mul_choose_zmod_eq_zero (p := p) (d := m * t.val.val) (k := k) (Nat.mul_pos hm_pos ht_pos) hdk)
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by
            rw [hc, Nat.cast_mul]; exact 𝔭.mul_mem_right _ hp_in_𝔭))
        exact ⟨(gs t.val.val - S1) + _, Ideal.add_mem _ hdiff_mem hlo_mem, _, by
          rw [add_assoc, ← hS1_split, sub_add_cancel]⟩
      obtain ⟨a0, ha0, y, hgs_eq⟩ := hgs_decomp
      have hpow_mem : gs t.val.val ^ l ∈ Ideal.map ofR (𝔭 ^ u) := by
        rw [hgs_eq, add_pow]
        refine Ideal.sum_mem _ fun j hj => ?_
        have hjle : j ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hj)
        let qj : ℕ := (u * (l - j)) / l
        have hqj_ge : u ≤ j + qj := by
          have h1 : l * (j + qj) + (u * (l - j)) % l = l * j + u * (l - j) := by
            rw [mul_add, add_assoc, Nat.div_add_mod]
          have hu_le : u ≤ l := Nat.sub_le _ _
          have h2 : l * u ≤ l * j + u * (l - j) := by zify [hjle]; nlinarith
          have h3 : (u * (l - j)) % l < l := Nat.mod_lt _ hl.out.pos
          by_contra hlt; push Not at hlt
          have h4 : l * (j + qj) + (u * (l - j)) % l < l * u := by
            have : j + qj + 1 ≤ u := hlt
            have : l * (j + qj) + l ≤ l * u := by
              rw [show l * (j + qj) + l = l * (j + qj + 1) by ring]
              exact Nat.mul_le_mul_left l this
            omega
          omega
        have ha0_j : a0 ^ j ∈ Ideal.map ofR (𝔭 ^ j) := by rw [Ideal.map_pow]; exact Ideal.pow_mem_pow ha0 j
        have hpi_exp : qj * (p - 1) ≤ m * u * (l - j) := by
          rw [← hml, show qj * (m * l) = m * (qj * l) by ring, mul_assoc]
          exact Nat.mul_le_mul_left m (Nat.div_mul_le_self _ l)
        have hpi_qj : (π ^ (m * u) * y) ^ (l - j) ∈ Ideal.map ofR (𝔭 ^ qj) := by
          rw [mul_pow, ← pow_mul, Ideal.map_pow]
          have h1 : π ^ (m * u * (l - j)) = (π ^ (p - 1)) ^ qj * π ^ (m * u * (l - j) - qj * (p - 1)) := by
            rw [← pow_mul, mul_comm (p - 1), ← pow_add, Nat.add_sub_of_le hpi_exp]
          rw [h1]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπ_pow qj))
        have hmul_mem : a0 ^ j * (π ^ (m * u) * y) ^ (l - j) ∈ Ideal.map ofR (𝔭 ^ (j + qj)) := by
          rw [pow_add, Ideal.map_mul]; exact Ideal.mul_mem_mul ha0_j hpi_qj
        exact Ideal.mul_mem_right _ _ (Ideal.map_mono (Ideal.pow_le_pow_right hqj_ge) hmul_mem)
      rw [← ht_val, ← hgal_S σ] at hpow_mem
      have hσΦ_mem : σ • Φ ∈ 𝔭 ^ u := (of_mem_map_ideal_iff hgP_monic hgP_deg_pos (𝔭 ^ u) (σ • Φ)).mp hpow_mem
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← galois_smul_pow_ideal,
        Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      exact hσΦ_mem
    have h𝔭_lies : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (h𝔭.comap _).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]; exact hp_in_𝔭
    have hcop_pl : p.Coprime l := hp.coprime_iff_not_dvd.mpr fun hd =>
      hpl ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp hd)
    have hstab_triv : ∀ σ : Gal(CycK l / ℚ), σ • 𝔭 = 𝔭 → σ = 1 := by
      intro σ hσ
      have hmem := IsCyclotomicExtension.Rat.mem_zpowers_galEquivZMod_of_mem_stabilizer
        l (CycK l) p 𝔭 hcop_pl hσ
      have hp1 : ZMod.unitOfCoprime p hcop_pl = 1 := by
        apply Units.ext; rw [ZMod.coe_unitOfCoprime, Units.val_one]
        obtain ⟨k, hk⟩ := hl_dvd_p1
        have hp_eq : p = l * k + 1 := by have := hp.one_lt; omega
        have hmod : p ≡ 1 [MOD l] := by
          rw [Nat.ModEq, hp_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
        simpa using (ZMod.natCast_eq_natCast_iff p 1 l).mpr hmod
      rw [hp1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hmem
      exact (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).injective (by simpa using hmem)
    have hpair_cop : Pairwise fun t1 t2 : (ZMod l)ˣ =>
        IsCoprime ((((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t1)⁻¹ • 𝔭) ^ (l - t1.val.val))
          ((((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t2)⁻¹ • 𝔭) ^ (l - t2.val.val)) := by
      intro t1 t2 hne; apply IsCoprime.pow
      let σ1 := ((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t1)⁻¹
      let σ2 := ((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t2)⁻¹
      have hmax1 : (σ1 • 𝔭).IsMaximal := by
        rw [galois_smul_ideal_eq_map]; exact Ideal.map_isMaximal_of_equiv (galRestrict ℤ ℚ (CycK l) (CycR l) σ1).toRingEquiv
      have hmax2 : (σ2 • 𝔭).IsMaximal := by
        rw [galois_smul_ideal_eq_map]; exact Ideal.map_isMaximal_of_equiv (galRestrict ℤ ℚ (CycK l) (CycR l) σ2).toRingEquiv
      have hneq_id : σ1 • 𝔭 ≠ σ2 • 𝔭 := fun heq => by
        have h2 := hstab_triv (σ2⁻¹ * σ1) (by rw [mul_smul, heq, inv_smul_smul])
        have h3 : σ2 = σ1 := eq_of_inv_mul_eq_one h2
        exact hne ((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm.injective (inv_injective h3.symm))
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      exact hneq_id ((hmax1.eq_of_le hnt le_sup_left).trans (hmax2.eq_of_le hnt le_sup_right).symm)
    have hprod_dvd : (∏ t : (ZMod l)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val)) ∣ span {Φ} :=
      Finset.prod_dvd_of_coprime (fun t1 _ t2 _ hne => hpair_cop hne) (fun t _ => hdiv_each t)
    have hnorm_Φ : Ideal.absNorm (span {Φ}) = p ^ (l * (l - 1) / 2) := by
      have hconj_norm : Ideal.absNorm (span {σneg • Φ}) = Ideal.absNorm (span {Φ}) := by
        rw [← galois_smul_span_singleton, galois_smul_absNorm]
      have hsq : Ideal.absNorm (span {Φ}) ^ 2 = (p ^ (l * (l - 1) / 2)) ^ 2 := by
        calc Ideal.absNorm (span {Φ}) ^ 2
            = Ideal.absNorm (span {Φ}) * Ideal.absNorm (span {σneg • Φ}) := by rw [sq, hconj_norm]
          _ = Ideal.absNorm (span {Φ * (σneg • Φ)}) := by rw [← map_mul, Ideal.span_singleton_mul_span_singleton]
          _ = Ideal.absNorm (span {(p : CycR l)} ^ l) := by rw [hΦ_conj_mul, Ideal.span_singleton_pow]
          _ = (p ^ (l - 1)) ^ l := by
              rw [map_pow, Ideal.absNorm_span_natCast, (zetaK_spec l).integralPowerBasis.finrank,
                (zetaK_spec l).integralPowerBasis_dim, Nat.totient_prime hl.out]
          _ = (p ^ (l * (l - 1) / 2)) ^ 2 := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              have heven : 2 ∣ l * (l - 1) := by
                obtain ⟨k, hk⟩ := hl.out.odd_of_ne_two hl2
                refine ⟨l * k, ?_⟩
                have hl1 : l - 1 = 2 * k := by omega
                rw [hl1]; ring
              rw [Nat.div_mul_cancel heven, mul_comm]
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
    have hnorm_prod : Ideal.absNorm (∏ t : (ZMod l)ˣ,
        (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val)) =
        p ^ (l * (l - 1) / 2) := by
      rw [map_prod]
      have hfac : ∀ t : (ZMod l)ˣ,
          Ideal.absNorm ((((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val)) =
            p ^ (l - t.val.val) := fun t => by rw [map_pow, galois_smul_absNorm, hnorm]
      rw [prod_congr rfl fun t _ => hfac t, prod_pow_eq_pow_sum]
      congr 1
      have hsum : ∑ t : (ZMod l)ˣ, (l - t.val.val) = ∑ i ∈ Ico 1 l, i := by
        refine Finset.sum_bij (fun (t : (ZMod l)ˣ) _ => l - t.val.val)
          (fun t _ => by
            have ht0 : 0 < t.val.val := Nat.pos_of_ne_zero fun h0 => t.ne_zero (by
              have := ZMod.natCast_zmod_val t.val; rw [h0, Nat.cast_zero] at this; exact this.symm)
            have htl : t.val.val < l := ZMod.val_lt t.val
            exact mem_Ico.mpr ⟨by omega, by omega⟩)
          (fun t1 _ t2 _ h => by
            have h1 := ZMod.val_lt t1.val; have h2 := ZMod.val_lt t2.val
            exact Units.ext (ZMod.val_injective l (by omega)))
          (fun n hn => ?_) (fun _ _ => rfl)
        obtain ⟨hn1, hnl⟩ := mem_Ico.mp hn
        have hne : ((l - n : ℕ) : ZMod l) ≠ 0 := fun h0 =>
          absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ l).mp h0)) (by omega)
        refine ⟨Units.mk0 ((l - n : ℕ) : ZMod l) hne, mem_univ _, ?_⟩
        simp only [Units.mk0, ZMod.val_natCast_of_lt (by omega : l - n < l)]; omega
      rw [hsum]
      have htri : ∑ i ∈ Ico 1 l, i = ∑ i ∈ range l, i := by
        have hl_pos := hl.out.pos
        rw [show range l = insert 0 (Ico 1 l) by ext i; simp only [mem_range, mem_insert, mem_Ico]; omega,
          sum_insert (by simp), zero_add]
      rw [htri, Finset.sum_range_id]
    obtain ⟨J, hJ⟩ := hprod_dvd
    have hnormJ : Ideal.absNorm J = 1 := by
      have h := congrArg Ideal.absNorm hJ
      rw [map_mul, hnorm_Φ, hnorm_prod] at h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (by simpa using h.symm)
    have hJ1 : J = 1 := by rw [Ideal.one_eq_top]; exact Ideal.absNorm_eq_one_iff.mp hnormJ
    rw [hJ, hJ1, mul_one]
  -- Step 6: Frobenius evaluation `powResIdeal Φ (span {q}) = powResSymb q 𝔭`
  have hfrob : ∀ q : ℕ, q.Prime → q ≠ l → q ≠ p →
      powResIdeal Φ (span {(q : CycR l)}) = powResSymb (q : CycR l) 𝔭 := by
    intro q hq hql hqp
    have : Fact q.Prime := ⟨hq⟩
    have hq_ne : (span {(q : CycR l)}) ≠ ⊥ := by simp [hq.ne_zero]
    have hq_not_𝔭 : (q : CycR l) ∉ 𝔭 := by
      intro hm
      have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
      have hbez := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one] at hbez
      have h1 : (1 : CycR l) ∈ 𝔭 := by
        have hc : (1 : CycR l) = (p : CycR l) * (Nat.gcdA p q : CycR l) +
            (q : CycR l) * (Nat.gcdB p q : CycR l) := by
          have := congrArg (Int.cast (R := CycR l)) hbez; push_cast at this; exact this
        rw [hc]; exact 𝔭.add_mem (𝔭.mul_mem_right _ hp_in_𝔭) (𝔭.mul_mem_right _ hm)
      exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1 isUnit_one)
    have hper_𝔮 : ∀ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)}),
        powResSymb Φ 𝔮 = powResSymb (q : CycR l) 𝔭 ^ ((l - 1) * Ideal.inertiaDeg 𝔮 ℤ) := by
      intro 𝔮 h𝔮
      obtain ⟨h𝔮_pr, h𝔮_bot, h𝔮_le⟩ := mem_normalizedFactors_prime h𝔮
      have : 𝔮.IsPrime := h𝔮_pr
      have : 𝔮.IsMaximal := h𝔮_pr.isMaximal h𝔮_bot
      have hq_in_𝔮 : (q : CycR l) ∈ 𝔮 := h𝔮_le (Ideal.subset_span (Set.mem_singleton _))
      have : 𝔮.LiesOver (Ideal.span {(q : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        refine (Int.ideal_span_isMaximal_of_prime q).eq_of_le (h𝔮_pr.comap _).ne_top ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]; exact hq_in_𝔮
      set f : ℕ := Ideal.inertiaDeg 𝔮 ℤ
      have hN𝔮 : Ideal.absNorm 𝔮 = q ^ f := (Ideal.pow_inertiaDeg q 𝔮).symm
      have hf_pos : 0 < f := by
        by_contra h0; push Not at h0
        have : f = 0 := by omega
        rw [this, pow_zero] at hN𝔮
        exact h𝔮_pr.ne_top (Ideal.absNorm_eq_one_iff.mp hN𝔮)
      have hlam_𝔮 : lamR l ∉ 𝔮 := by
        intro hm
        have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
        rw [absNorm_span_lamR, hN𝔮] at hdvd
        exact hql ((Nat.prime_dvd_prime_iff_eq hq hl.out).mp ((dvd_pow_self q hf_pos.ne').trans hdvd))
      have hp_not_𝔮 : (p : CycR l) ∉ 𝔮 := by
        intro hm
        have hcop : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr fun hd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd).symm
        have hbez := Nat.gcd_eq_gcd_ab p q; rw [hcop.gcd_eq_one] at hbez
        have h1 : (1 : CycR l) ∈ 𝔮 := by
          have hc : (1 : CycR l) = (p : CycR l) * (Nat.gcdA p q : CycR l) +
              (q : CycR l) * (Nat.gcdB p q : CycR l) := by
            have := congrArg (Int.cast (R := CycR l)) hbez; push_cast at this; exact this
          rw [hc]; exact 𝔮.add_mem (𝔮.mul_mem_right _ hm) (𝔮.mul_mem_right _ hq_in_𝔮)
        exact h𝔮_pr.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 h1 isUnit_one)
      have hΦ_not_𝔮 : Φ ∉ 𝔮 := fun hm =>
        hp_not_𝔮 (h𝔮_pr.mem_of_pow_mem l (by rw [← hΦ_conj_mul]; exact 𝔮.mul_mem_right _ hm))
      have hdvd_qf : l ∣ (q ^ f - 1) := hN𝔮 ▸ dvd_absNorm_sub_one h𝔮_bot hlam_𝔮
      have hqf_mod : q ^ f ≡ 1 [MOD l] := by
        obtain ⟨k, hk⟩ := hdvd_qf
        have h1 : 1 ≤ q ^ f := Nat.one_le_pow f q hq.pos
        have hqf_eq : q ^ f = l * k + 1 := by omega
        rw [Nat.ModEq, hqf_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
      let J𝔮 : Ideal S := Ideal.map ofR 𝔮
      have hq0_J : (q : S ⧸ J𝔮) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk J𝔮), Ideal.Quotient.eq_zero_iff_mem,
          show (q : S) = ofR (q : CycR l) by simp]
        exact Ideal.mem_map_of_mem _ hq_in_𝔮
      have hcop_qp : ((q : ℕ) : ZMod p) ≠ 0 := fun h0 =>
        hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
      let uq : (ZMod p)ˣ := Units.mk0 ((q : ℕ) : ZMod p) hcop_qp
      have hχ_uq : χ uq = powResSymb (q : CycR l) 𝔭 := by
        change powResSymb ((uq.val.val : ℕ) : CycR l) 𝔭 = powResSymb (q : CycR l) 𝔭
        have hsub : ((uq.val.val : ℕ) : CycR l) - (q : CycR l) ∈ 𝔭 := by
          have hmod : (uq.val.val : ℤ) ≡ (q : ℤ) [ZMOD p] := by
            rw [← ZMod.intCast_eq_intCast_iff]; push_cast; simp [uq]
          obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod.symm
          have heq : ((uq.val.val : ℕ) : CycR l) - (q : CycR l) = (p : CycR l) * (k : CycR l) := by
            have := congrArg (Int.cast (R := CycR l)) hk; push_cast at this; exact this
          rw [heq]; exact 𝔭.mul_mem_right _ hp_in_𝔭
        exact powResSymb_congr hbot hlam (ha_not_mem uq) hsub
      have hfrob_gs : Ideal.Quotient.mk J𝔮 (gs 1 ^ (q ^ f)) =
          Ideal.Quotient.mk J𝔮 (ofR (χ (uq ^ f)⁻¹) * gs 1) := by
        have hsum_qf : ∀ (n : ℕ) (s : Finset (ZMod p)ˣ) (fn : (ZMod p)ˣ → S ⧸ J𝔮),
            (∑ a ∈ s, fn a) ^ (q ^ n) = ∑ a ∈ s, (fn a) ^ (q ^ n) := fun n s fn => by
          induction n with
          | zero => simp
          | succ r ih =>
            rw [pow_succ, pow_mul, ih, sum_pow_eq_of_natCast_eq_zero hq hq0_J]
            exact sum_congr rfl fun a _ => by rw [← pow_mul]
        dsimp [gs]; rw [map_pow, map_sum, hsum_qf]
        have hterm : ∀ a : (ZMod p)ˣ,
            (Ideal.Quotient.mk J𝔮 (ofR (χ a ^ 1) * ξ ^ a.val.val)) ^ (q ^ f) =
              Ideal.Quotient.mk J𝔮 (ofR (χ a) * ξ ^ (uq ^ f * a).val.val) := fun a => by
          rw [← map_pow, mul_pow, pow_one, ← map_pow, ← pow_mul]
          have hχqf : χ a ^ (q ^ f) = χ a := by
            obtain ⟨⟨k, _, hk⟩, _⟩ := powResSymb_spec hbot hlam (ha_not_mem a)
            change powResSymb ((a.val.val : ℕ) : CycR l) 𝔭 ^ (q ^ f) = powResSymb ((a.val.val : ℕ) : CycR l) 𝔭
            rw [hk, ← pow_mul]
            simpa [mul_one] using (primRoot_pow_eq_pow_iff_modEq (zetaR_spec l) hl.out.ne_zero).mpr
              (Nat.ModEq.mul_left k hqf_mod)
          rw [hχqf, hξ_pow_mod]; congr 3
          rw [Units.val_mul, ZMod.val_mul, Units.val_pow_eq_pow_val, show uq.val = (q : ZMod p) from rfl,
            ← Nat.cast_pow, ZMod.val_natCast, Nat.mul_comm, Nat.mod_mul_mod]
        rw [sum_congr rfl fun a _ => hterm a, ← map_sum, mul_sum]; congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft (uq ^ f)) _ _ fun a => ?_
        change ofR (χ a) * ξ ^ (uq ^ f * a).val.val =
          ofR (χ (uq ^ f)⁻¹) * (ofR (χ (uq ^ f * a) ^ 1) * ξ ^ (uq ^ f * a).val.val)
        rw [pow_one, ← mul_assoc, ← map_mul, ← hχ_mul, inv_mul_cancel_left]
      have hpow_split : gs 1 ^ (q ^ f) = ofR (Φ ^ ((q ^ f - 1) / l)) * gs 1 := by
        rw [map_pow, hΦ_eq, ← pow_mul, Nat.mul_div_cancel' hdvd_qf, ← pow_succ,
          Nat.sub_add_cancel (Nat.one_le_pow f q hq.pos)]
      have hmul_p : ofR ((p : CycR l) * (Φ ^ ((q ^ f - 1) / l) - χ (uq ^ f)⁻¹)) ∈ J𝔮 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h1 := congrArg (· * Ideal.Quotient.mk J𝔮 (gs (l - 1))) hfrob_gs
        rw [hpow_split, map_mul, mul_assoc, ← map_mul, hprod_gs, map_mul, mul_assoc,
          ← map_mul (Ideal.Quotient.mk J𝔮) (gs 1), hprod_gs] at h1
        have h2 : Ideal.Quotient.mk J𝔮 (ofR (Φ ^ ((q ^ f - 1) / l)) * ofR (p : CycR l)) -
            Ideal.Quotient.mk J𝔮 (ofR (χ (uq ^ f)⁻¹) * ofR (p : CycR l)) = 0 := sub_eq_zero.mpr h1
        simpa [map_mul, map_sub, mul_sub, mul_comm] using h2
      have hdiff_𝔮 : Φ ^ ((q ^ f - 1) / l) - χ (uq ^ f)⁻¹ ∈ 𝔮 :=
        (h𝔮_pr.mem_or_mem ((of_mem_map_ideal_iff hgP_monic hgP_deg_pos 𝔮 _).mp hmul_p)).resolve_left hp_not_𝔮
      have hχ_uqf : χ (uq ^ f)⁻¹ = powResSymb (q : CycR l) 𝔭 ^ ((l - 1) * f) := by
        have hpow_χ : ∀ n : ℕ, χ (uq ^ n) = χ uq ^ n := fun n => by
          induction n with | zero => simp [hχ_one] | succ n ih => rw [pow_succ, pow_succ, hχ_mul, ih]
        rw [hχ_inv, hpow_χ, hχ_uq, ← pow_mul, mul_comm]
      rw [hχ_uqf] at hdiff_𝔮
      obtain ⟨⟨k, _, hk⟩, _⟩ := powResSymb_spec hbot hlam hq_not_𝔭
      rw [hk, ← pow_mul, powResSymb_eq_pow_iff h𝔮_bot hlam_𝔮 hΦ_not_𝔮, hN𝔮, ← map_pow]
      symm; rw [Ideal.Quotient.eq]; simpa [hk, ← pow_mul] using hdiff_𝔮
    unfold powResIdeal
    rw [Multiset.map_congr rfl fun 𝔮 h𝔮 => hper_𝔮 𝔮 h𝔮]
    have hprod_pow : ∀ (m : Multiset (Ideal (CycR l))) (x : CycR l),
        (m.map (fun 𝔮 => x ^ ((l - 1) * Ideal.inertiaDeg 𝔮 ℤ))).prod =
          x ^ ((l - 1) * (m.map (fun 𝔮 => Ideal.inertiaDeg 𝔮 ℤ)).sum) := fun m x => by
      refine Multiset.induction_on m (by simp) fun a s ih => by simp [ih, mul_add, pow_add]
    rw [hprod_pow]
    have hsum_f : ((UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map
        (fun 𝔮 => Ideal.inertiaDeg 𝔮 ℤ)).sum = l - 1 := by
      have habs_q : Ideal.absNorm (span {(q : CycR l)}) = q ^ (l - 1) := by
        rw [Ideal.absNorm_span_natCast, (zetaK_spec l).integralPowerBasis.finrank,
          (zetaK_spec l).integralPowerBasis_dim, Nat.totient_prime hl.out]
      have habs_fac : Ideal.absNorm (span {(q : CycR l)}) =
          q ^ ((UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map
            (fun 𝔮 => Ideal.inertiaDeg 𝔮 ℤ)).sum := by
        conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self hq_ne]
        rw [map_multiset_prod]
        have hmap_n : (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map Ideal.absNorm =
            (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).map
              (fun 𝔮 => q ^ Ideal.inertiaDeg 𝔮 ℤ) := by
          refine Multiset.map_congr rfl fun 𝔮 h𝔮 => ?_
          obtain ⟨hpr, hbot', hle⟩ := mem_normalizedFactors_prime h𝔮
          have : 𝔮.IsPrime := hpr; have : 𝔮.IsMaximal := hpr.isMaximal hbot'
          have : 𝔮.LiesOver (Ideal.span {(q : ℤ)}) := by
            rw [Ideal.liesOver_iff]
            refine (Int.ideal_span_isMaximal_of_prime q).eq_of_le (hpr.comap _).ne_top ?_
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
            exact hle (Ideal.subset_span (Set.mem_singleton _))
          exact (Ideal.pow_inertiaDeg q 𝔮).symm
        rw [hmap_n]
        have hprod_p : ∀ m : Multiset (Ideal (CycR l)),
            (m.map (fun 𝔮 => q ^ Ideal.inertiaDeg 𝔮 ℤ)).prod =
              q ^ (m.map (fun 𝔮 => Ideal.inertiaDeg 𝔮 ℤ)).sum := fun m => by
          refine Multiset.induction_on m (by simp) fun a s ih => by simp [ih, pow_add]
        exact hprod_p _
      rw [habs_q] at habs_fac
      exact (Nat.pow_right_injective hq.one_lt habs_fac).symm
    rw [hsum_f]
    obtain ⟨⟨k, _, hk⟩, _⟩ := powResSymb_spec hbot hlam hq_not_𝔭
    rw [hk, ← pow_mul]
    have hmod1 : (l - 1) * (l - 1) ≡ 1 [MOD l] := by
      have h1 : (l - 1) * (l - 1) = l * (l - 2) + 1 := by
        have := hl.out.two_le; zify [show 1 ≤ l by omega, show 2 ≤ l by omega]; ring
      rw [Nat.ModEq, h1, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    simpa [mul_one] using (primRoot_pow_eq_pow_iff_modEq (zetaR_spec l) hl.out.ne_zero).mpr
      (Nat.ModEq.mul_left k hmod1)
  exact ⟨Φ, hΦ_primary, hnorm_sq, hstick, hfrob⟩

end GaussSumAndStickelberger

section EisensteinReciprocity

variable {l : ℕ} [hl : Fact l.Prime]

set_option maxHeartbeats 1200000 in
/-- Eisenstein Reciprocity for a primary element `α ∈ ℤ[ζ_l]` (`l` odd prime) whose ideal factors
    exclusively into degree-1 prime ideals coprime to `l * q` (`q` prime, `q ≠ l`). -/
theorem eisenstein_reciprocity_deg1 (hl2 : l ≠ 2) {q : ℕ} (hq : q.Prime) (hql : q ≠ l)
    {α : CycR l} (hα_prim : IsPrimary α)
    (hα_cop_q : IsCoprime (span {α}) (span {(q : CycR l)}))
    (hdeg1 : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors (span {α}),
      (Ideal.absNorm 𝔭).Prime ∧ Ideal.absNorm 𝔭 ≠ l) :
    powResIdeal (q : CycR l) (span {α}) = powResIdeal α (span {(q : CycR l)}) := by
  have hα_ne0 : α ≠ 0 := fun h0 => hα_prim.1 (by simp [h0])
  have hα_bot : span {α} ≠ ⊥ := by simp [hα_ne0]
  have hlam_cop_q := isCoprime_lamR_span_prime hq hql
  let fac := UniqueFactorizationMonoid.normalizedFactors (span {α})
  have hfac_spec : ∀ 𝔭 ∈ fac,
      ∃ Φ : CycR l,
        IsPrimary Φ ∧
        (∀ φ : CycK l →+* ℂ, ‖φ (Φ : CycK l)‖ ^ 2 = (Ideal.absNorm 𝔭 : ℝ) ^ l) ∧
        span {Φ} = ∏ t : (ZMod l)ˣ,
          (((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹ • 𝔭) ^ (l - t.val.val) ∧
        powResIdeal Φ (span {(q : CycR l)}) = powResSymb (q : CycR l) 𝔭 := by
    intro 𝔭 h𝔭
    obtain ⟨hpr, _, hle⟩ := mem_normalizedFactors_prime h𝔭
    have : 𝔭.IsPrime := hpr
    obtain ⟨hp_pr, hp_nel⟩ := hdeg1 𝔭 h𝔭
    have hp_neq : Ideal.absNorm 𝔭 ≠ q := fun heq =>
      hpr.ne_top (eq_top_iff.mpr <| by
        rw [← hα_cop_q.sup_eq]; exact sup_le hle ((Ideal.span_singleton_le_iff_mem _).mpr (heq ▸ Ideal.absNorm_mem 𝔭)))
    obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_stickelberger_element hl2 hp_pr hp_nel (rfl : Ideal.absNorm 𝔭 = _)
    exact ⟨Φ, h1, h2, h3, h4 q hq hql hp_neq.symm⟩
  let Φf : {𝔭 // 𝔭 ∈ fac} → CycR l := fun x => (hfac_spec x.1 x.2).choose
  let Φα : CycR l := (fac.attach.map Φf).prod
  have hΦα_prim : IsPrimary Φα := by
    have hprod_prim : ∀ (m : Multiset {𝔭 // 𝔭 ∈ fac}),
        (∀ x ∈ m, IsPrimary (Φf x)) → IsPrimary (m.map Φf).prod := by
      intro m
      refine Multiset.induction_on m (fun _ => ⟨fun hd => ((zetaK_spec l).zeta_sub_one_prime').not_isUnit
        (isUnit_of_dvd_one hd), ⟨1, by simp⟩⟩) fun a s ih hm => ?_
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact (hm a (Multiset.mem_cons_self a s)).mul (ih fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    exact hprod_prim fac.attach fun x _ => (hfac_spec x.1 x.2).choose_spec.1
  let σinv : (ZMod l)ˣ → Gal(CycK l / ℚ) := fun t =>
    ((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm t)⁻¹
  let β : CycR l := ∏ t : (ZMod l)ˣ, (σinv t • α) ^ (l - t.val.val)
  have hβ_prim : IsPrimary β := by
    refine IsPrimary.prod _ _ fun t _ => ?_
    have h1 := hα_prim.galois_smul (σinv t)
    induction (l - t.val.val) with
    | zero =>
      rw [pow_zero]
      exact ⟨fun hd => ((zetaK_spec l).zeta_sub_one_prime').not_isUnit (isUnit_of_dvd_one hd), ⟨1, by simp⟩⟩
    | succ n ih => rw [pow_succ]; exact ih.mul h1
  have hspan_eq : span {Φα} = span {β} := by
    have hΦ_span : span {Φα} = (fac.attach.map (fun x => span {Φf x})).prod := by
      dsimp [Φα]
      have h1 : ∀ m : Multiset {𝔭 // 𝔭 ∈ fac}, span {(m.map Φf).prod} = (m.map (fun x => span {Φf x})).prod := fun m => by
        refine Multiset.induction_on m (by simp [Ideal.one_eq_top]) fun a s ih => ?_
        rw [Multiset.map_cons, Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton, ih,
          Multiset.map_cons, Multiset.prod_cons]
      exact h1 fac.attach
    rw [hΦ_span]
    have hstep : (fac.attach.map (fun x => span {Φf x})).prod =
        (fac.attach.map (fun x => ∏ t : (ZMod l)ˣ, (σinv t • x.1) ^ (l - t.val.val))).prod :=
      congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => (hfac_spec x.1 x.2).choose_spec.2.2.1)
    rw [hstep]
    have hswap : ∀ (m : Multiset {𝔭 // 𝔭 ∈ fac}),
        (m.map (fun x => ∏ t : (ZMod l)ˣ, (σinv t • x.1) ^ (l - t.val.val))).prod =
          ∏ t : (ZMod l)ˣ, ((m.map (fun x => σinv t • x.1)).prod) ^ (l - t.val.val) := fun m => by
      refine Multiset.induction_on m (by rw [Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top]; simp [Ideal.top_pow]) fun a s ih => ?_
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Finset.prod_mul_distrib]
      exact prod_congr rfl fun t _ => by rw [Multiset.map_cons, Multiset.prod_cons, mul_pow]
    rw [hswap]
    have hβ_span : span {β} = ∏ t : (ZMod l)ˣ, span {σinv t • α} ^ (l - t.val.val) := by
      dsimp [β]; rw [← Ideal.prod_span_singleton]
      exact prod_congr rfl fun t _ => (Ideal.span_singleton_pow _ _).symm
    rw [hβ_span]
    refine prod_congr rfl fun t _ => congrArg (· ^ (l - t.val.val)) ?_
    have hattach : fac.attach.map (fun x => σinv t • x.1) = fac.map (fun 𝔭 => σinv t • 𝔭) := by
      simpa only [Multiset.map_map, Function.comp_def] using
        congrArg (Multiset.map (fun 𝔭 => σinv t • 𝔭)) (Multiset.attach_map_val fac)
    have hprod_smul : ∀ m : Multiset (Ideal (CycR l)), (m.map (fun 𝔭 => σinv t • 𝔭)).prod = σinv t • m.prod := fun m => by
      refine Multiset.induction_on m (by rw [Multiset.map_zero, Multiset.prod_zero,
        Ideal.one_eq_top, galois_smul_ideal_eq_map, Ideal.map_top]) fun a s ih => ?_
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, galois_smul_mul_ideal]
    rw [hattach, hprod_smul, Ideal.prod_normalizedFactors_eq_self hα_bot, galois_smul_span_singleton]
  have hnorm_eq : ∀ φ : CycK l →+* ℂ, ‖φ (Φα : CycK l)‖ = ‖φ (β : CycK l)‖ := by
    intro φ
    have hΦ_n : ‖φ (Φα : CycK l)‖ ^ 2 = (Ideal.absNorm (span {α}) : ℝ) ^ l := by
      have h1 : ∀ m : Multiset {𝔭 // 𝔭 ∈ fac},
          ‖φ (((m.map Φf).prod : CycR l) : CycK l)‖ ^ 2 =
            ((m.map (fun x => (Ideal.absNorm x.1 : ℝ) ^ l)).prod) := fun m => by
        refine Multiset.induction_on m (by simp) fun a s ih => ?_
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul, mul_pow,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
          ih, (hfac_spec a.1 a.2).choose_spec.2.1 φ]
      rw [h1 fac.attach]
      have hm : ∀ m : Multiset {𝔭 // 𝔭 ∈ fac},
          (m.map (fun x => (Ideal.absNorm x.1 : ℝ) ^ l)).prod =
            (((m.map (fun x => Ideal.absNorm x.1)).prod : ℕ) : ℝ) ^ l := fun m => by
        refine Multiset.induction_on m (by simp) fun a s ih => by simp [ih, mul_pow]
      rw [hm]
      have hattach : fac.attach.map (fun x => Ideal.absNorm x.1) = fac.map Ideal.absNorm := by
        simpa only [Multiset.map_map, Function.comp_def] using
          congrArg (Multiset.map Ideal.absNorm) (Multiset.attach_map_val fac)
      rw [hattach, ← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hα_bot]
    have hβ_n : ‖φ (β : CycK l)‖ ^ 2 = (Ideal.absNorm (span {α}) : ℝ) ^ l := by
      let σneg : Gal(CycK l / ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm (-1)
      have hnorm_neg : ∀ x : CycR l, ‖φ ((σneg • x : CycR l) : CycK l)‖ = ‖φ (x : CycK l)‖ := fun x => by
        rw [← star_embedding_eq_smul_neg φ x, norm_star]
      have h1 : ‖φ (β : CycK l)‖ = ∏ t : (ZMod l)ˣ, ‖φ ((σinv t • α : CycR l) : CycK l)‖ ^ (l - t.val.val) := by
        dsimp [β]
        rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_prod, map_prod, norm_prod]
        exact prod_congr rfl fun t _ => by
          rw [map_pow, map_pow, norm_pow, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
      have h2 : ‖φ (β : CycK l)‖ = ∏ t : (ZMod l)ˣ, ‖φ ((σinv t • α : CycR l) : CycK l)‖ ^ t.val.val := by
        rw [h1]
        refine Fintype.prod_equiv (Equiv.mulLeft (-1 : (ZMod l)ˣ)) _ _ fun t => ?_
        have hσ_eq : σinv (-1 * t) = σneg * σinv t := by
          have hinv_neg : (-1 : (ZMod l)ˣ)⁻¹ = -1 := by ext; simp
          dsimp [σinv, σneg]
          rw [← map_inv, ← map_inv, ← map_mul, mul_inv_rev, hinv_neg, mul_comm]
        have hneg : (-1 * t).val.val = l - t.val.val := by
          rw [neg_one_mul, Units.val_neg, zmod_val_neg_of_ne_zero t.ne_zero]
        change ‖φ ((σinv t • α : CycR l) : CycK l)‖ ^ (l - t.val.val) =
          ‖φ ((σinv (-1 * t) • α : CycR l) : CycK l)‖ ^ (-1 * t).val.val
        rw [hneg, hσ_eq, mul_smul, hnorm_neg]
      have hβ_sq : ‖φ (β : CycK l)‖ ^ 2 = (∏ t : (ZMod l)ˣ, ‖φ ((σinv t • α : CycR l) : CycK l)‖) ^ l := by
        rw [sq]
        conv_lhs => arg 1; rw [h1]
        conv_lhs => arg 2; rw [h2]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
        exact prod_congr rfl fun t _ => by
          rw [← pow_add, show l - t.val.val + t.val.val = l by have := ZMod.val_lt t.val; omega]
      rw [hβ_sq]; congr 1
      have : IsGalois ℚ (CycK l) := IsCyclotomicExtension.isGalois {l} ℚ (CycK l)
      have hprod_gal : ∏ t : (ZMod l)ˣ, ‖φ ((σinv t • α : CycR l) : CycK l)‖ =
          ‖φ (((Algebra.norm ℤ α : ℤ) : CycK l))‖ := by
        have hnorm_K : ((Algebra.norm ℤ α : ℤ) : CycK l) = ∏ σ : Gal(CycK l / ℚ), σ (α : CycK l) := by
          rw [show ((Algebra.norm ℤ α : ℤ) : CycK l) = algebraMap ℚ (CycK l) ((Algebra.norm ℤ α : ℤ) : ℚ) by simp,
            Algebra.coe_norm_int α, Algebra.norm_eq_prod_automorphisms]
        rw [hnorm_K, map_prod, norm_prod]
        refine Fintype.prod_equiv ((IsCyclotomicExtension.Rat.galEquivZMod l (CycK l)).symm.toEquiv.trans
          (Equiv.inv (Gal(CycK l / ℚ)))) _ _ fun t => rfl
      rw [hprod_gal, map_intCast, Complex.norm_intCast, Ideal.absNorm_span_singleton, Nat.cast_natAbs,
        ← Int.cast_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hΦ_n.trans hβ_n.symm)
  obtain ⟨u, hu_eq⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan_eq.symm
  have hu_norm : ∀ φ : CycK l →+* ℂ, ‖φ ((u : CycR l) : CycK l)‖ = 1 := by
    intro φ
    have h1 := hnorm_eq φ
    rw [← hu_eq, NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, norm_mul,
      ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← NumberField.RingOfIntegers.coe_eq_algebraMap] at h1
    have hβ_ne0 : ‖φ (β : CycK l)‖ ≠ 0 := by
      rw [norm_ne_zero_iff, map_ne_zero_iff φ φ.injective]
      exact fun h0 => hβ_prim.1 (by have hβ0 : β = 0 := RingOfIntegers.ext (by simpa using h0); simp [hβ0])
    exact mul_left_cancel₀ hβ_ne0 (by simpa [mul_comm] using h1)
  have hu_pm := isPrimary_unit_eq_pm_one hl2 hβ_prim hΦα_prim hu_norm (by rw [← hu_eq, mul_comm])
  have hσ_cop : ∀ t : (ZMod l)ˣ, IsCoprime (span {σinv t • α}) (span {(q : CycR l)}) := fun t => by
    let e := (galRestrict ℤ ℚ (CycK l) (CycR l) (σinv t)).toRingEquiv
    have h1 : span {σinv t • α} = Ideal.map (e : CycR l →+* CycR l) (span {α}) := by
      rw [← galois_smul_span_singleton, galois_smul_ideal_eq_map]
    have h2 : span {(q : CycR l)} = Ideal.map (e : CycR l →+* CycR l) (span {(q : CycR l)}) := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    rw [h1, h2]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by rw [← Ideal.map_sup, hα_cop_q.sup_eq, Ideal.map_top])
  have hβ_cop_q : IsCoprime (span {β}) (span {(q : CycR l)}) := by
    dsimp [β]; rw [← Ideal.prod_span_singleton]
    exact IsCoprime.prod_left fun t _ => by rw [← Ideal.span_singleton_pow]; exact (hσ_cop t).pow_left
  have hlhs : powResIdeal Φα (span {(q : CycR l)}) = powResIdeal (q : CycR l) (span {α}) := by
    have hcop_each : ∀ x : {𝔭 // 𝔭 ∈ fac}, IsCoprime (span {Φf x}) (span {(q : CycR l)}) := fun x => by
      obtain ⟨c, hc⟩ := Multiset.dvd_prod (Multiset.mem_map_of_mem Φf (Multiset.mem_attach _ x))
      have hJ : span {Φα} = span {Φf x} * span {c} := by
        dsimp [Φα]; rw [hc, Ideal.span_singleton_mul_span_singleton]
      have hcop_Φα : IsCoprime (span {Φα}) (span {(q : CycR l)}) := hspan_eq ▸ hβ_cop_q
      rw [hJ] at hcop_Φα; exact hcop_Φα.of_mul_left_left
    have hall_cop : ∀ m : Multiset {𝔭 // 𝔭 ∈ fac}, IsCoprime (span {(m.map Φf).prod}) (span {(q : CycR l)}) := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        rw [Multiset.map_zero, Multiset.prod_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top]
        exact isCoprime_one_left
      | cons b t iht =>
        rw [Multiset.map_cons, Multiset.prod_cons, ← Ideal.span_singleton_mul_span_singleton]
        exact (hcop_each b).mul_left iht
    have hprod_res : ∀ m : Multiset {𝔭 // 𝔭 ∈ fac},
        powResIdeal (m.map Φf).prod (span {(q : CycR l)}) =
          (m.map (fun x => powResIdeal (Φf x) (span {(q : CycR l)}))).prod := fun m => by
      refine Multiset.induction_on m (by simp [powResIdeal_one hlam_cop_q]) fun a s ih => ?_
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, ← ih]
      exact powResIdeal_mul_left hlam_cop_q (hcop_each a) (hall_cop s)
    change powResIdeal (fac.attach.map Φf).prod (span {(q : CycR l)}) = _
    rw [hprod_res fac.attach]
    have hcongr : fac.attach.map (fun x => powResIdeal (Φf x) (span {(q : CycR l)})) =
        fac.map (powResSymb (q : CycR l)) := by
      rw [Multiset.map_congr rfl fun x _ => (hfac_spec x.1 x.2).choose_spec.2.2.2]
      simpa only [Multiset.map_map, Function.comp_def] using
        congrArg (Multiset.map (powResSymb (q : CycR l))) (Multiset.attach_map_val fac)
    rw [hcongr]; rfl
  have hrhs : powResIdeal Φα (span {(q : CycR l)}) = powResIdeal α (span {(q : CycR l)}) := by
    have hu_cop : IsCoprime (span {(u : CycR l)}) (span {(q : CycR l)}) := by
      rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top]; exact isCoprime_one_left
    have h1 : powResIdeal Φα (span {(q : CycR l)}) = powResIdeal β (span {(q : CycR l)}) := by
      rw [← hu_eq, mul_comm, powResIdeal_mul_left hlam_cop_q hu_cop hβ_cop_q]
      rcases hu_pm with h | h
      · rw [h, powResIdeal_one hlam_cop_q, one_mul]
      · rw [h, powResIdeal_neg_one hl2 hlam_cop_q, one_mul]
    rw [h1]; dsimp [β]
    rw [powResIdeal_prod_left _ _ hlam_cop_q (fun t _ => by rw [← Ideal.span_singleton_pow]; exact (hσ_cop t).pow_left)]
    set w : CycR l := powResIdeal α (span {(q : CycR l)})
    have hw_l : w ^ l = 1 := powResIdeal_pow_l _ _
    have hw_pow : ∀ a b : ℕ, a ≡ b [MOD l] → w ^ a = w ^ b := fun a b hab => by
      rw [← Nat.div_add_mod a l, ← Nat.div_add_mod b l, pow_add, pow_add,
        pow_mul, pow_mul, hw_l, one_pow, one_pow, one_mul, one_mul, hab]
    have hterm : ∀ t : (ZMod l)ˣ,
        powResIdeal ((σinv t • α) ^ (l - t.val.val)) (span {(q : CycR l)}) = w ^ (l - 1) := fun t => by
      rw [powResIdeal_pow_left hlam_cop_q (hσ_cop t),
        powResIdeal_galois_span_natCast hq hql hα_cop_q (σinv t), ← pow_mul]
      have hval : (IsCyclotomicExtension.Rat.galEquivZMod l (CycK l) (σinv t)).val = t⁻¹.val := by
        dsimp [σinv]; rw [map_inv, MulEquiv.apply_symm_apply]
      rw [hval]
      refine hw_pow _ _ ?_
      rw [← ZMod.natCast_eq_natCast_iff]
      have ht_inv : t⁻¹.val * t.val = 1 := by exact_mod_cast Units.inv_mul t
      rw [Nat.cast_mul, Nat.cast_sub (ZMod.val_lt t.val).le, Nat.cast_sub hl.out.one_lt.le,
        ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        mul_neg, ht_inv, zero_sub, Nat.cast_one]
    rw [prod_congr rfl fun t _ => hterm t, prod_const, card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hl.out, ← pow_mul]
    have hmod1 : (l - 1) * (l - 1) ≡ 1 [MOD l] := by
      have h1' : (l - 1) * (l - 1) = l * (l - 2) + 1 := by
        have := hl.out.two_le; zify [show 1 ≤ l by omega, show 2 ≤ l by omega]; ring
      rw [Nat.ModEq, h1', Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
    simpa [pow_one] using hw_pow _ _ hmod1
  exact hlhs.symm.trans hrhs

end EisensteinReciprocity

end Erdos980Eisenstein

/-
# Ideal Class Representatives, Fundamental Cone Box Bounds, and Local Sieve Densities

For an odd prime `l` (`d = l - 1`, `K = CyclotomicField l ℚ`, `R = 𝓞 K`):
1. `exists_deg1_class_rep`: Every ideal class `C⁻¹ ∈ ClassGroup R` contains a nonzero integral
   ideal `𝔟` factoring exclusively into degree-1 prime ideals coprime to `(l)`.
2. `exists_deg1_prime_of_mod_eq_one`: Every rational prime `p ≡ 1 (mod l)` has a degree-1 prime
   ideal `𝔭` of norm `p` whose `l`-th power residue symbol tests `l`-th powers mod `p`.
3. `coordR` & `exists_primary_box_bound`: Every ideal `𝔭` of class `C` coprime to `(l)` yields a
   primary generator `α` of `𝔭 * 𝔟` whose `ℤ[ζ_l]` coordinates satisfy `|c_i| ≤ C_box * N(𝔭)^(1/d)`.
4. Local sieve densities:
   - `forbiddenPowRes l q w`: at most `q^d / l` residue classes mod `q` have `(α / (q))_l = w`.
   - `forbiddenSplit l r`: for `r ≡ 1 (mod l)`, exactly `(r - 1)^d` residue classes mod `r` are
     coprime to `(r)`.
-/

namespace Erdos980Box

open Ideal NumberField RingOfIntegers Polynomial Finset Filter Erdos980Eisenstein
open scoped BigOperators Classical nonZeroDivisors Topology

section CoordAndDegreeOnePrimes

variable (l : ℕ) [hl : Fact l.Prime]

lemma integralPowerBasis_dim_eq : (zetaK_spec l).integralPowerBasis.dim = l - 1 := by
  rw [(zetaK_spec l).integralPowerBasis_dim, Nat.totient_prime hl.out]

/-- `ℤ`-linear equivalence `𝓞 (CyclotomicField l ℚ) ≃ₗ[ℤ] (Fin (l - 1) → ℤ)` via `1, ζ, ..., ζ^(l-2)`. -/
noncomputable def coordR : CycR l ≃ₗ[ℤ] (Fin (l - 1) → ℤ) :=
  ((zetaK_spec l).integralPowerBasis.basis.equivFun).trans
    (LinearEquiv.funCongrLeft ℤ ℤ (finCongr (integralPowerBasis_dim_eq l).symm))

lemma coordR_symm_apply (v : Fin (l - 1) → ℤ) :
    (coordR l).symm v = ∑ i : Fin (l - 1), (v i : CycR l) * zetaR l ^ (i : ℕ) := by
  let pb := (zetaK_spec l).integralPowerBasis
  let e : Fin (l - 1) ≃ Fin pb.dim := finCongr (integralPowerBasis_dim_eq l).symm
  have h1 : (coordR l).symm v = pb.basis.equivFun.symm (v ∘ e.symm) := rfl
  rw [h1, Module.Basis.equivFun_symm_apply]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  rw [pb.basis_eq_pow, (zetaK_spec l).integralPowerBasis_gen, zsmul_eq_mul]
  simp [e, zetaR]

lemma coordR_sub_mem_span_natCast {q : ℕ} {α β : CycR l} :
    α - β ∈ span {(q : CycR l)} ↔ ∀ i : Fin (l - 1), (q : ℤ) ∣ (coordR l α i - coordR l β i) := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨γ, hγ⟩ i
    refine ⟨coordR l γ i, ?_⟩
    have h1 := congrArg (fun x => coordR l x i) hγ
    rw [map_sub, Pi.sub_apply, show (q : CycR l) * γ = (q : ℤ) • γ by simp [zsmul_eq_mul],
      map_zsmul, Pi.smul_apply, smul_eq_mul] at h1
    exact h1
  · intro h
    choose c hc using h
    refine ⟨(coordR l).symm c, ?_⟩
    apply (coordR l).injective
    ext i
    rw [map_sub, Pi.sub_apply, show (q : CycR l) * (coordR l).symm c = (q : ℤ) • (coordR l).symm c by
        simp [zsmul_eq_mul],
      map_zsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    exact hc i

/-- Bijection between `Fintype.piFinset (fun _ : Fin (l - 1) => range q)` and `CycR l ⧸ span {q}`. -/
lemma mod_box_bijective {q : ℕ} (hq : 0 < q) :
    Function.Bijective (fun v : {v : Fin (l - 1) → ℕ // v ∈ Fintype.piFinset (fun _ : Fin (l - 1) => range q)} =>
      Ideal.Quotient.mk (span {(q : CycR l)}) ((coordR l).symm (fun i => (v.1 i : ℤ)))) := by
  constructor
  · rintro ⟨v1, hv1⟩ ⟨v2, hv2⟩ heq
    apply Subtype.ext; funext i
    have hsub : (coordR l).symm (fun i => (v1 i : ℤ)) - (coordR l).symm (fun i => (v2 i : ℤ)) ∈
        span {(q : CycR l)} := Ideal.Quotient.eq.mp heq
    have hdvd := (coordR_sub_mem_span_natCast l).mp hsub i
    simp only [LinearEquiv.apply_symm_apply] at hdvd
    have h1 : v1 i < q := mem_range.mp ((Fintype.mem_piFinset.mp hv1) i)
    have h2 : v2 i < q := mem_range.mp ((Fintype.mem_piFinset.mp hv2) i)
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k = 0 := by nlinarith
    have hsub0 : (v1 i : ℤ) - (v2 i : ℤ) = 0 := by rw [hk, hk0, mul_zero]
    exact_mod_cast sub_eq_zero.mp hsub0
  · intro y
    obtain ⟨α, rfl⟩ := Ideal.Quotient.mk_surjective y
    let v : Fin (l - 1) → ℕ := fun i => (coordR l α i % (q : ℤ)).toNat
    have hv_mem : v ∈ Fintype.piFinset (fun _ : Fin (l - 1) => range q) := by
      rw [Fintype.mem_piFinset]; intro i
      rw [mem_range]
      have hnn : 0 ≤ coordR l α i % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
      have hlt : coordR l α i % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq)
      dsimp only [v]; omega
    refine ⟨⟨v, hv_mem⟩, Ideal.Quotient.eq.mpr ?_⟩
    rw [coordR_sub_mem_span_natCast]
    intro i
    simp only [LinearEquiv.apply_symm_apply, v]
    have hnn : 0 ≤ coordR l α i % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne')
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨-(coordR l α i / (q : ℤ)), by linarith [Int.emod_add_mul_ediv (coordR l α i) (q : ℤ)]⟩

/-- Every rational prime `p ≡ 1 (mod l)` has a degree-1 prime ideal `𝔭` of norm `p` whose
    `l`-th power residue symbol tests `l`-th powers mod `p`. -/
theorem exists_deg1_prime_of_mod_eq_one {p : ℕ} (hp : p.Prime) (hp_mod : p % l = 1) :
    ∃ 𝔭 : Ideal (CycR l),
      𝔭.IsPrime ∧
      Ideal.absNorm 𝔭 = p ∧
      (∀ q : ℕ, ¬ p ∣ q →
        ((∃ y : ZMod p, y ^ l = (q : ZMod p)) ↔ powResSymb (q : CycR l) 𝔭 = 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpl : p ≠ l := by
    intro h; rw [h, Nat.mod_self] at hp_mod; exact zero_ne_one hp_mod
  have hl_dvd : l ∣ (p - 1) := by
    have h1 : l * (p / l) + p % l = p := Nat.div_add_mod p l
    exact ⟨p / l, by omega⟩
  -- Pick primitive `l`-th root of unity `ω` in `ZMod p`
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_ord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp]
  let ωu : (ZMod p)ˣ := g ^ ((p - 1) / l)
  let ω : ZMod p := ωu.val
  have hω_pow : ω ^ l = 1 := by
    dsimp [ω]
    rw [← Units.val_pow_eq_pow_val, show ωu ^ l = g ^ ((p - 1) / l * l) from (pow_mul g _ l).symm,
      Nat.div_mul_cancel hl_dvd, ← hg_ord, pow_orderOf_eq_one, Units.val_one]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    have hu1 : ωu = 1 := Units.ext h1
    have hdvd : (p - 1) ∣ ((p - 1) / l) := by
      have := orderOf_dvd_of_pow_eq_one hu1
      rwa [hg_ord] at this
    have hlt : (p - 1) / l < p - 1 := Nat.div_lt_self (by have := hp.two_le; omega) hl.out.one_lt
    have hmul := Nat.div_mul_cancel hl_dvd
    have hpos : 0 < (p - 1) / l := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at hmul; have := hp.two_le; omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr hlt)
  -- `ω` is a root of `minpoly ℤ (zetaR l) = cyclotomic l ℤ`!
  have hminpoly : minpoly ℤ (zetaR l) = Polynomial.cyclotomic l ℤ := by
    have h1 : minpoly ℤ (zetaR l) = minpoly ℤ (zetaK l) := by
      rw [← (zetaK_spec l).coe_toInteger]
      exact (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (CycR l) (CycK l))
        (fun a b h => RingOfIntegers.ext h) (zetaR l)).symm
    rw [h1]
    exact (Polynomial.cyclotomic_eq_minpoly (zetaK_spec l) hl.out.pos).symm
  have hω_root : Polynomial.aeval ω (minpoly ℤ (zetaR l)) = 0 := by
    rw [hminpoly, Polynomial.cyclotomic_prime ℤ l]
    have hmul : (ω - 1) * Polynomial.aeval ω (∑ i ∈ range l, (X : ℤ[X]) ^ i) = 0 := by
      rw [map_sum]
      simp only [map_pow, aeval_X]
      rw [mul_comm, geom_sum_mul, hω_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne1)
  -- Build surjective `ℤ`-algebra hom `φ : CycR l →ₐ[ℤ] ZMod p` via `integralPowerBasis.lift`
  let pb := (zetaK_spec l).integralPowerBasis
  have hpb_root : Polynomial.aeval ω (minpoly ℤ pb.gen) = 0 := by
    rw [(zetaK_spec l).integralPowerBasis_gen]; exact hω_root
  let φ : CycR l →ₐ[ℤ] ZMod p := pb.lift ω hpb_root
  have hφ_surj : Function.Surjective (φ : CycR l →+* ZMod p) := by
    intro z
    refine ⟨(z.val : CycR l), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  let 𝔭 : Ideal (CycR l) := RingHom.ker (φ : CycR l →+* ZMod p)
  let qEquiv : (CycR l ⧸ 𝔭) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hφ_surj
  have h𝔭_max : 𝔭.IsMaximal := RingHom.ker_isMaximal_of_surjective (φ : CycR l →+* ZMod p) hφ_surj
  have h𝔭_pr : 𝔭.IsPrime := h𝔭_max.isPrime
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    rw [absNorm_eq_card_quotient, Nat.card_congr qEquiv.toEquiv, Nat.card_zmod]
  have h𝔭_bot : 𝔭 ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp (by rw [h𝔭_norm]; exact hp.ne_zero)
  have hlam : lamR l ∉ 𝔭 := by
    intro hm
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
    rw [absNorm_span_lamR, h𝔭_norm] at hdvd
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl.out).mp hdvd)
  refine ⟨𝔭, h𝔭_pr, h𝔭_norm, fun q hqp => ?_⟩
  have hq_not_mem : (q : CycR l) ∉ 𝔭 := by
    intro hm
    have h0 : ((q : CycR l) |> φ) = 0 := hm
    rw [map_natCast] at h0
    exact hqp ((ZMod.natCast_eq_zero_iff q p).mp h0)
  rw [powResSymb_eq_one_iff_isPow h𝔭_bot hlam hq_not_mem]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨qEquiv.symm y, ?_⟩
    apply qEquiv.injective
    rw [map_pow, qEquiv.apply_symm_apply, hy, RingHom.quotientKerEquivOfSurjective_apply_mk, map_natCast]
  · rintro ⟨y, hy⟩
    refine ⟨qEquiv y, ?_⟩
    rw [← map_pow, hy, RingHom.quotientKerEquivOfSurjective_apply_mk, map_natCast]

end CoordAndDegreeOnePrimes

section IdealClassRepresentative

variable {l : ℕ} [hl : Fact l.Prime]

/-- Upper bound `∑_{n ∈ Ioc R₀ N} 1 / n^2 ≤ 1 / R₀` for `R₀ ≥ 1`. -/
private lemma sum_Ioc_inv_sq_le (R₀ N : ℕ) (hR : 1 ≤ R₀) :
    ∑ n ∈ Ioc R₀ N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (R₀ : ℝ) := by
  by_cases hle : N ≤ R₀
  · have hemp : Ioc R₀ N = ∅ := by ext n; simp only [mem_Ioc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty]; positivity
  · push Not at hle
    have htel : ∀ n ∈ Ioc R₀ N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      obtain ⟨hn1, _⟩ := mem_Ioc.mp hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      rw [div_sub_div _ _ hn1_pos.ne' hn_pos.ne']
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast]
      have hnum : (1 : ℝ) * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      exact div_le_div_of_nonneg_left zero_le_one (by rw [← hcast]; positivity) (by nlinarith)
    have hsum_tel : ∀ M : ℕ, R₀ ≤ M →
        ∑ n ∈ Ioc R₀ M, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (R₀ : ℝ) - 1 / (M : ℝ) := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [show Ioc R₀ (k + 1) = insert (k + 1) (Ioc R₀ k) by
          ext m; simp only [mem_Ioc, mem_insert]; omega]
        rw [sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]; ring
    calc ∑ n ∈ Ioc R₀ N, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Ioc R₀ N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := sum_le_sum htel
      _ = 1 / (R₀ : ℝ) - 1 / (N : ℝ) := hsum_tel N hle.le
      _ ≤ 1 / (R₀ : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma ie_good_count_tendsto {l : ℕ} [Fact l.Prime]
    (C : ClassGroup (CycR l)) (BadSmall : Finset (Ideal (CycR l)))
    (hBadSmall_prop : ∀ 𝔮 ∈ BadSmall, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥) :
    let K := CycK l
    let R := CycR l
    let cK : ℝ := (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * NumberField.Units.regulator K) /
      (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)
    Tendsto (fun s : ℝ =>
      (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
        ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} : ℝ) / s) atTop
      (𝓝 (cK * ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)))) := by
  intro K R cK
  have hprod_ne : ∀ T ∈ BadSmall.powerset, (∏ 𝔮 ∈ T, 𝔮) ≠ ⊥ := fun T hT => by
    have hTsub := mem_powerset.mp hT
    clear hT
    induction T using Finset.induction_on with
    | empty => simp [Ideal.one_eq_top]
    | insert a s ha ih =>
      rw [prod_insert ha]
      exact mul_ne_zero (hBadSmall_prop a (hTsub (mem_insert_self a s))).2
        (ih fun b hb => hTsub (mem_insert_of_mem hb))
  let prodT : ∀ T ∈ BadSmall.powerset, (Ideal R)⁰ := fun T hT =>
    ⟨∏ 𝔮 ∈ T, 𝔮, mem_nonZeroDivisors_of_ne_zero (hprod_ne T hT)⟩
  have hterm_tendsto : ∀ T ∈ BadSmall.powerset,
      Tendsto (fun s : ℝ =>
        ((-1 : ℝ) ^ T.card) *
          ((Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
            (∏ 𝔮 ∈ T, 𝔮) ∣ I.1} : ℝ) / s)) atTop
        (𝓝 (((-1 : ℝ) ^ T.card) * (cK / (Ideal.absNorm (∏ 𝔮 ∈ T, 𝔮) : ℝ)))) := by
    intro T hT
    let J : (Ideal R)⁰ := prodT T hT
    have hJ_pos : (0 : ℝ) < (Ideal.absNorm J.1 : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hprod_ne T hT)))
    have hcard_eq : ∀ s : ℝ,
        Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧ J.1 ∣ I.1} =
        Nat.card {I' : (Ideal R)⁰ // (Ideal.absNorm I'.1 : ℝ) ≤ s / (Ideal.absNorm J.1 : ℝ) ∧
          ClassGroup.mk0 I' = C⁻¹ * (ClassGroup.mk0 J)⁻¹} := by
      intro s
      refine Nat.card_congr ?_
      refine (Equiv.ofBijective (fun x : {I' : (Ideal R)⁰ // (Ideal.absNorm I'.1 : ℝ) ≤ s / (Ideal.absNorm J.1 : ℝ) ∧
          ClassGroup.mk0 I' = C⁻¹ * (ClassGroup.mk0 J)⁻¹} =>
        (⟨J * x.1, ?_⟩ : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧ J.1 ∣ I.1})) ⟨?_, ?_⟩).symm
      · refine ⟨?_, ?_, dvd_mul_right J.1 x.1.1⟩
        · change (Ideal.absNorm (J.1 * x.1.1) : ℝ) ≤ s
          rw [map_mul, Nat.cast_mul]
          exact (le_div_iff₀' hJ_pos).mp x.2.1
        · rw [map_mul, x.2.2, mul_comm C⁻¹, mul_inv_cancel_left]
      · rintro ⟨I1, h1⟩ ⟨I2, h2⟩ heq
        apply Subtype.ext; apply Subtype.ext
        have hmul : J.1 * I1.1 = J.1 * I2.1 := congrArg (fun z => z.1.1) heq
        exact mul_left_cancel₀ (nonZeroDivisors.ne_zero J.2) hmul
      · rintro ⟨I, hle, hcls, hdvd⟩
        obtain ⟨I', hI'⟩ := hdvd
        have hI'_ne : I' ≠ ⊥ := fun h0 => nonZeroDivisors.ne_zero I.2 (by rw [hI', h0, Ideal.mul_bot]; rfl)
        let I'0 : (Ideal R)⁰ := ⟨I', mem_nonZeroDivisors_of_ne_zero hI'_ne⟩
        have hmul0 : J * I'0 = I := Subtype.ext hI'.symm
        refine ⟨⟨I'0, ?_, ?_⟩, Subtype.ext hmul0⟩
        · rw [le_div_iff₀' hJ_pos, ← Nat.cast_mul, ← map_mul, ← hI']; exact hle
        · rw [← hmul0, map_mul] at hcls
          rw [← hcls, mul_comm (ClassGroup.mk0 J), mul_inv_cancel_right]
    have ht := NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K (C⁻¹ * (ClassGroup.mk0 J)⁻¹)
    have hscale : Tendsto (fun s : ℝ => s / (Ideal.absNorm J.1 : ℝ)) atTop atTop :=
      Tendsto.atTop_div_const hJ_pos tendsto_id
    have hcomp := (ht.comp hscale).div_const (Ideal.absNorm J.1 : ℝ)
    have hlim := hcomp.const_mul ((-1 : ℝ) ^ T.card)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    dsimp only [Function.comp_def]
    rw [hcard_eq s, div_div, div_mul_cancel₀ s hJ_pos.ne']
  have hsum_tend := tendsto_finsetSum BadSmall.powerset hterm_tendsto
  have hlim_eq : ∑ T ∈ BadSmall.powerset, ((-1 : ℝ) ^ T.card) * (cK / (Ideal.absNorm (∏ 𝔮 ∈ T, 𝔮) : ℝ)) =
      cK * ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) := by
    have hprod_exp : ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) =
        ∑ T ∈ BadSmall.powerset, ∏ 𝔮 ∈ T, (-(1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) := by
      have h1 : ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) =
          ∏ 𝔮 ∈ BadSmall, ((-(1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) + 1) :=
        prod_congr rfl fun 𝔮 _ => by ring
      rw [h1, Finset.prod_add]
      exact sum_congr rfl fun T _ => by simp
    rw [hprod_exp, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    have hprod_neg : ∏ 𝔮 ∈ T, (-(1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) =
        (-1 : ℝ) ^ T.card / (Ideal.absNorm (∏ 𝔮 ∈ T, 𝔮) : ℝ) := by
      rw [map_prod, Nat.cast_prod,
        show ∏ 𝔮 ∈ T, (-(1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) =
          ∏ 𝔮 ∈ T, ((-1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) by exact prod_congr rfl fun _ _ => by ring,
        Finset.prod_div_distrib, prod_const]
    rw [hprod_neg]; ring
  rw [hlim_eq] at hsum_tend
  refine hsum_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  have hfin : Finite {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹} := by
    have : Finite {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s⌋₊} := Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊
    exact Finite.of_injective (fun x : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹} =>
        (⟨x.1, Nat.le_floor x.2.1⟩ : {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s⌋₊}))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  let : Fintype {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹} := Fintype.ofFinite _
  let U : Finset {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹} := Finset.univ
  have hdiv_prod : ∀ (I : (Ideal R)⁰) (T : Finset (Ideal R)), T ⊆ BadSmall →
      ((∏ 𝔮 ∈ T, 𝔮) ∣ I.1 ↔ ∀ 𝔮 ∈ T, 𝔮 ∣ I.1) := by
    intro I T hT
    constructor
    · intro h 𝔮 h𝔮; exact (Finset.dvd_prod_of_mem id h𝔮).trans h
    · intro h
      refine Finset.prod_dvd_of_coprime (fun 𝔮1 h1 𝔮2 h2 hne => ?_) h
      have hm1 : 𝔮1.IsMaximal := (hBadSmall_prop 𝔮1 (hT h1)).1.isMaximal (hBadSmall_prop 𝔮1 (hT h1)).2
      have hm2 : 𝔮2.IsMaximal := (hBadSmall_prop 𝔮2 (hT h2)).1.isMaximal (hBadSmall_prop 𝔮2 (hT h2)).2
      dsimp only [Function.onFun]
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      exact hne ((hm1.eq_of_le hnt le_sup_left).trans (hm2.eq_of_le hnt le_sup_right).symm)
  have hIE_int :
      ∑ T ∈ BadSmall.powerset, (-1 : ℝ) ^ T.card *
        ((Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
          (∏ 𝔮 ∈ T, 𝔮) ∣ I.1} : ℝ)) =
      (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
        ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} : ℝ) := by
    have hcard_T : ∀ T ∈ BadSmall.powerset,
        (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
          (∏ 𝔮 ∈ T, 𝔮) ∣ I.1} : ℝ) =
        ∑ x ∈ U, if (∏ 𝔮 ∈ T, 𝔮) ∣ x.1.1 then (1 : ℝ) else 0 := by
      intro T _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      exact
        { toFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, mem_filter.mpr ⟨mem_univ _, x.2.2.2⟩⟩
          invFun := fun y => ⟨y.1.1, y.1.2.1, y.1.2.2, (mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hcard_good :
        (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
          ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} : ℝ) =
        ∑ x ∈ U, if (∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ x.1.1) then (1 : ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      exact
        { toFun := fun x => ⟨⟨x.1, x.2.1, x.2.2.1⟩, mem_filter.mpr ⟨mem_univ _, x.2.2.2⟩⟩
          invFun := fun y => ⟨y.1.1, y.1.2.1, y.1.2.2, (mem_filter.mp y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [sum_congr rfl fun T hT => by rw [hcard_T T hT, mul_sum], sum_comm, hcard_good]
    refine sum_congr rfl fun x _ => ?_
    let D_x : Finset (Ideal R) := BadSmall.filter (fun 𝔮 => 𝔮 ∣ x.1.1)
    have hrew : ∑ T ∈ BadSmall.powerset, (-1 : ℝ) ^ T.card * (if (∏ 𝔮 ∈ T, 𝔮) ∣ x.1.1 then (1 : ℝ) else 0) =
        ∑ T ∈ D_x.powerset, (-1 : ℝ) ^ T.card := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      have hflt : BadSmall.powerset.filter (fun T => (∏ 𝔮 ∈ T, 𝔮) ∣ x.1.1) = D_x.powerset := by
        ext T
        simp only [mem_filter, mem_powerset, D_x, Finset.subset_iff]
        constructor
        · rintro ⟨hTsub, hdvd⟩ 𝔮 h𝔮
          exact ⟨hTsub h𝔮, (hdiv_prod x.1 T hTsub).mp hdvd 𝔮 h𝔮⟩
        · intro h
          have hTsub : T ⊆ BadSmall := fun 𝔮 h𝔮 => (h h𝔮).1
          exact ⟨hTsub, (hdiv_prod x.1 T hTsub).mpr fun 𝔮 h𝔮 => (h h𝔮).2⟩
      rw [hflt]
    rw [hrew]
    have hpow_sum : ∑ T ∈ D_x.powerset, (-1 : ℝ) ^ T.card = ∏ _𝔮 ∈ D_x, ((1 : ℝ) + (-1 : ℝ)) := by
      have h1 := Finset.prod_add (fun _ : Ideal R => (-1 : ℝ)) (fun _ => (1 : ℝ)) D_x
      rw [show (∏ _𝔮 ∈ D_x, ((1 : ℝ) + (-1 : ℝ))) = ∏ _𝔮 ∈ D_x, ((-1 : ℝ) + 1) by
        exact prod_congr rfl fun _ _ => add_comm _ _, h1]
      exact sum_congr rfl fun T _ => by simp
    rw [hpow_sum]
    by_cases hD : D_x = ∅
    · have hall : ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ x.1.1 := by
        intro 𝔮 h𝔮 hdvd
        have : 𝔮 ∈ D_x := mem_filter.mpr ⟨h𝔮, hdvd⟩
        rw [hD] at this; exact notMem_empty _ this
      rw [hD, prod_empty, if_pos hall]
    · have hnot : ¬ ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ x.1.1 := by
        obtain ⟨𝔮, h𝔮⟩ := Finset.nonempty_iff_ne_empty.mpr hD
        obtain ⟨h1, h2⟩ := mem_filter.mp h𝔮
        exact fun hall => hall 𝔮 h1 h2
      rw [if_neg hnot]
      obtain ⟨𝔮, h𝔮⟩ := Finset.nonempty_iff_ne_empty.mpr hD
      rw [← mul_prod_erase D_x _ h𝔮]; simp
  have hdiv : ∑ T ∈ BadSmall.powerset, (-1 : ℝ) ^ T.card *
      ((Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
        (∏ 𝔮 ∈ T, 𝔮) ∣ I.1} : ℝ) / s) =
      (∑ T ∈ BadSmall.powerset, (-1 : ℝ) ^ T.card *
        (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
          (∏ 𝔮 ∈ T, 𝔮) ∣ I.1} : ℝ)) / s := by
    rw [sum_div]; exact sum_congr rfl fun _ _ => (mul_div_assoc ..).symm
  rw [hdiv, hIE_int]

set_option maxHeartbeats 1600000 in
/-- Every ideal class `C⁻¹ ∈ ClassGroup (CycR l)` (`l` odd prime) contains a nonzero integral ideal
    factoring exclusively into degree-1 prime ideals coprime to `(l)`. -/
theorem exists_deg1_class_rep (hl2 : l ≠ 2) (C : ClassGroup (CycR l)) :
    ∃ 𝔟 : (Ideal (CycR l))⁰,
      ClassGroup.mk0 𝔟 = C⁻¹ ∧
      ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟.1,
        (Ideal.absNorm 𝔭).Prime ∧ Ideal.absNorm 𝔭 ≠ l := by
  let K := CycK l
  let R := CycR l
  let d : ℕ := l - 1
  have hd_pos : 0 < d := by have := hl.out.two_le; omega
  have hfinrank : Module.finrank ℤ R = d := by
    rw [(zetaK_spec l).integralPowerBasis.finrank, integralPowerBasis_dim_eq l]
  -- Asymptotic constant `cK > 0` from `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`
  let cK : ℝ := (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * NumberField.Units.regulator K) /
    (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)
  have hcK_pos : 0 < cK := by
    dsimp [cK]
    have hreg : 0 < NumberField.Units.regulator K := NumberField.Units.regulator_pos K
    have htors : 0 < (NumberField.Units.torsionOrder K : ℝ) :=
      Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos K)
    have hdisc : (NumberField.discr K : ℝ) ≠ 0 :=
      Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
    have hsqrt : 0 < Real.sqrt |(NumberField.discr K : ℝ)| :=
      Real.sqrt_pos.mpr (abs_pos.mpr hdisc)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  -- Global upper bound `Nat.card {I : (Ideal R)⁰ // absNorm I ≤ s} ≤ C_all * s` for all `s ≥ 1`
  have h_all_bound : ∃ C_all : ℝ, 0 < C_all ∧ ∀ s : ℝ, 1 ≤ s →
      (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} : ℝ) ≤ C_all * s := by
    have ht := NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
    set L := (2 ^ NumberField.InfinitePlace.nrRealPlaces K *
      (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * NumberField.Units.regulator K *
      NumberField.classNumber K) /
      (NumberField.Units.torsionOrder K * Real.sqrt |NumberField.discr K|)
    have hev : ∀ᶠ s : ℝ in atTop,
        (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} : ℝ) / s ≤ L + 1 :=
      (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp ht 1 zero_lt_one)).mono fun s hs => by
        rw [Real.dist_eq] at hs; linarith [(abs_lt.mp hs).2]
    obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hev
    let S1 : ℝ := max S₀ 1
    let N1 : ℕ := ⌈S1⌉₊
    let C_all : ℝ := max (L + 1) ((Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} : ℝ) + 1)
    have hC_pos : 0 < C_all := by
      dsimp [C_all]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨C_all, hC_pos, fun s hs1 => ?_⟩
    by_cases hs : S1 ≤ s
    · have hs_pos : 0 < s := by linarith
      have h1 := hS₀ s ((le_max_left S₀ 1).trans hs)
      have hle : (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} : ℝ) ≤ (L + 1) * s :=
        (div_le_iff₀ hs_pos).mp h1
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le)
    · push Not at hs
      have hmono : Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} ≤
          Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} := by
        have hfin : Finite {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} := by
          have : Finite {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊S1⌋₊} :=
            Ideal.finite_setOfPred_absNorm_le₀ ⌊S1⌋₊
          refine Finite.of_injective (fun x : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} =>
            (⟨x.1, Nat.le_floor x.2⟩ : {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊S1⌋₊})) ?_
          intro a b h; exact Subtype.ext (Subtype.mk.inj h)
        refine Nat.card_le_card_of_injective (fun x : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} =>
          (⟨x.1, x.2.trans hs.le⟩ : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1})) ?_
        intro a b h; exact Subtype.ext (Subtype.mk.inj h)
      have h1 : (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} : ℝ) ≤ C_all := by
        have hle_S1 : (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} : ℝ) ≤
            (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} : ℝ) := by exact_mod_cast hmono
        have hmax : (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ S1} : ℝ) + 1 ≤ C_all :=
          le_max_right _ _
        linarith
      have hC0 : 0 ≤ C_all := hC_pos.le
      nlinarith
  obtain ⟨C_all, hC_all_pos, hC_all⟩ := h_all_bound
  -- Lower bound constant `δ := exp(-4*d - 2) * cK / 2`
  let δ : ℝ := Real.exp (-(4 * (d : ℝ) + 2)) * cK
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  -- Choose cutoff `R₀ ≥ l + 10` so `C_all * d / R₀ < δ / 4`
  let R₀ : ℕ := max (l + 10) (⌈4 * C_all * (d : ℝ) / δ⌉₊ + 1)
  have hR₀_ge1 : 1 ≤ R₀ := by have := le_max_left (l + 10) (⌈4 * C_all * (d : ℝ) / δ⌉₊ + 1); omega
  have hR₀_tail : C_all * ((d : ℝ) / (R₀ : ℝ)) < δ / 4 := by
    have hR₀_gt : 4 * C_all * (d : ℝ) / δ < (R₀ : ℝ) := by
      have h1 : 4 * C_all * (d : ℝ) / δ ≤ (⌈4 * C_all * (d : ℝ) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 * C_all * (d : ℝ) / δ⌉₊ + 1 : ℕ) ≤ R₀ := le_max_right _ _
      have h3 : ((⌈4 * C_all * (d : ℝ) / δ⌉₊ : ℝ) + 1) ≤ (R₀ : ℝ) := by exact_mod_cast h2
      linarith
    have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
    have hmul : 4 * C_all * (d : ℝ) < δ * (R₀ : ℝ) := by
      have := (div_lt_iff₀ hδ_pos).mp hR₀_gt; linarith
    rw [show C_all * ((d : ℝ) / (R₀ : ℝ)) = (C_all * (d : ℝ)) / (R₀ : ℝ) by ring]
    rw [div_lt_iff₀ hR₀_pos]; linarith
  -- Helper: every nonzero prime ideal `𝔮` has a unique rational prime `r` with `𝔮 ∣ span {r}` and `absNorm 𝔮 = r^f`
  have hprime_over : ∀ 𝔮 : Ideal R, 𝔮.IsPrime → 𝔮 ≠ ⊥ →
      ∃ r : ℕ, r.Prime ∧ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {(r : R)}) ∧
        ∃ f : ℕ, 1 ≤ f ∧ Ideal.absNorm 𝔮 = r ^ f := by
    intro 𝔮 h𝔮 hbot
    have : 𝔮.IsMaximal := h𝔮.isMaximal hbot
    let : Field (R ⧸ 𝔮) := Ideal.Quotient.field 𝔮
    have : Finite (R ⧸ 𝔮) := Ring.HasFiniteQuotients.finiteQuotient hbot
    let : Fintype (R ⧸ 𝔮) := Fintype.ofFinite _
    have : CharP (R ⧸ 𝔮) (ringChar (R ⧸ 𝔮)) := ringChar.charP _
    let r : ℕ := ringChar (R ⧸ 𝔮)
    have hr_ne0 : r ≠ 0 := CharP.char_ne_zero_of_finite (R ⧸ 𝔮) r
    have hr_pr : r.Prime := (CharP.char_is_prime_or_zero (R ⧸ 𝔮) r).resolve_right hr_ne0
    obtain ⟨f, hf, hcard⟩ := FiniteField.card (R ⧸ 𝔮) r
    have hN : Ideal.absNorm 𝔮 = r ^ (f : ℕ) := by
      rw [absNorm_eq_card_quotient, Nat.card_eq_fintype_card, hcard]
    have hr_mem : (r : R) ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero (R ⧸ 𝔮) r
    have hdvd : 𝔮 ∣ span {(r : R)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hr_mem)
    have hr_bot : span {(r : R)} ≠ ⊥ := by simp [hr_pr.ne_zero]
    have h𝔮_mem : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {(r : R)}) := by
      have hpr := Ideal.prime_of_isPrime hbot h𝔮
      obtain ⟨𝔮', h𝔮'_mem, hassoc⟩ :=
        UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hr_bot hpr.irreducible hdvd
      rwa [associated_iff_eq.mp hassoc]
    exact ⟨r, hr_pr, h𝔮_mem, f, f.pos, hN⟩
  -- Helper: at most `d` prime ideals divide `span {r}` for any prime `r`
  have hcard_over_le : ∀ r : ℕ, r.Prime →
      (UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset.card ≤ d := by
    intro r hr
    have hr_bot : span {(r : R)} ≠ ⊥ := by simp [hr.ne_zero]
    have habs : Ideal.absNorm (span {(r : R)}) = r ^ d := by
      rw [Ideal.absNorm_span_natCast, hfinrank]
    have hle_card : (UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset.card ≤
        Multiset.card (UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})) :=
      Multiset.toFinset_card_le _
    have hpow_le : r ^ Multiset.card (UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})) ≤ r ^ d := by
      conv_rhs => rw [← habs, ← Ideal.prod_normalizedFactors_eq_self hr_bot, map_multiset_prod]
      have hge_r : ∀ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {(r : R)}), r ≤ Ideal.absNorm 𝔮 := by
        intro 𝔮 h𝔮
        obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔮
        obtain ⟨r', hr', _, f, hf, hN⟩ := hprime_over 𝔮 hpr hbot
        have hr_in : (r : R) ∈ 𝔮 := hle (Ideal.subset_span (Set.mem_singleton _))
        have hdvd_n : (Ideal.absNorm 𝔮 : ℤ) ∣ Algebra.norm ℤ (r : R) := Ideal.absNorm_dvd_norm_of_mem hr_in
        rw [Algebra.norm_natCast, hN] at hdvd_n
        have h1 : r' ^ f ∣ r ^ Module.finrank ℤ R := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_n)
        have h2 : r' = r := (Nat.prime_dvd_prime_iff_eq hr' hr).mp
          (hr'.dvd_of_dvd_pow ((dvd_pow_self r' (by omega)).trans h1))
        rw [hN, h2]; exact Nat.le_self_pow (by omega) r
      have hprod_ge : ∀ m : Multiset (Ideal R), (∀ 𝔮 ∈ m, r ≤ Ideal.absNorm 𝔮) →
          r ^ Multiset.card m ≤ (m.map Ideal.absNorm).prod := by
        intro m
        refine Multiset.induction_on m (by simp) fun a s ih hm => ?_
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
        exact Nat.mul_le_mul (hm a (Multiset.mem_cons_self a s)) (ih fun b hb => hm b (Multiset.mem_cons_of_mem hb))
      exact hprod_ge _ hge_r
    exact hle_card.trans ((Nat.pow_le_pow_iff_right hr.one_lt).mp hpow_le)
  -- Define finite set `BadSmall` of bad prime ideals lying over primes `r ≤ R₀`
  let BadSmall : Finset (Ideal R) :=
    ((Nat.primesBelow (R₀ + 1)).biUnion fun r =>
      (UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
        (fun 𝔮 => ¬ (Ideal.absNorm 𝔮).Prime ∨ Ideal.absNorm 𝔮 = l)
  -- Every `𝔮 ∈ BadSmall` is a nonzero prime ideal with `absNorm 𝔮 ≥ 3`
  have hBadSmall_prop : ∀ 𝔮 ∈ BadSmall, 𝔮.IsPrime ∧ 𝔮 ≠ ⊥ ∧ 3 ≤ Ideal.absNorm 𝔮 := by
    intro 𝔮 h𝔮
    obtain ⟨hmem_bi, hbad⟩ := mem_filter.mp h𝔮
    obtain ⟨r, hr_mem, h𝔮_fac⟩ := mem_biUnion.mp hmem_bi
    have h𝔮_in := Multiset.mem_toFinset.mp h𝔮_fac
    obtain ⟨hpr, hbot, _⟩ := mem_normalizedFactors_prime h𝔮_in
    refine ⟨hpr, hbot, ?_⟩
    rcases hbad with hnp | heql
    · obtain ⟨r', hr', _, f, hf, hN⟩ := hprime_over 𝔮 hpr hbot
      have hf2 : 2 ≤ f := by
        by_contra hlt; push Not at hlt
        have hf1 : f = 1 := by omega
        rw [hf1, pow_one] at hN; exact hnp (hN ▸ hr')
      have h4 : 4 ≤ r' ^ f := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ r' ^ 2 := Nat.pow_le_pow_left hr'.two_le 2
          _ ≤ r' ^ f := Nat.pow_le_pow_right hr'.pos hf2
      omega
    · have := hl.out.two_le; omega
  -- Lower bound `∏_{𝔮 ∈ BadSmall} (1 - 1 / absNorm 𝔮) ≥ exp(-(4*d + 2))`
  have hprod_lb : Real.exp (-(4 * (d : ℝ) + 2)) ≤
      ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) := by
    -- First `1 - u ≥ exp(-2 u)` for `0 ≤ u ≤ 1 / 3`
    have hone_sub : ∀ 𝔮 ∈ BadSmall,
        Real.exp (-2 / (Ideal.absNorm 𝔮 : ℝ)) ≤ 1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) := by
      intro 𝔮 h𝔮
      have h3 : (3 : ℝ) ≤ (Ideal.absNorm 𝔮 : ℝ) := by exact_mod_cast (hBadSmall_prop 𝔮 h𝔮).2.2
      set u : ℝ := 1 / (Ideal.absNorm 𝔮 : ℝ)
      have hu_pos : 0 < u := by positivity
      have hu_le : u ≤ 1 / 3 := by dsimp [u]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hexp : Real.exp (-2 * u) ≤ 1 - u := by
        rw [show -2 * u = -(2 * u) by ring, Real.exp_neg]
        have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
        have h4 : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ (by linarith) h1
        have h2' : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
        have h3'' : (1 + 2 * u)⁻¹ ≤ 1 - u := (inv_le_iff_one_le_mul₀' (by linarith)).mpr h2'
        exact h4.trans h3''
      rw [show -2 / (Ideal.absNorm 𝔮 : ℝ) = -2 * u by dsimp [u]; ring]
      exact hexp
    have hsum_inv : ∑ 𝔮 ∈ BadSmall, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) ≤ 2 * (d : ℝ) + 1 := by
      -- Split `BadSmall` into `{span {lamR l}}` (norm `l ≥ 3`, contrib `≤ 1`) and `f ≥ 2` (norm `≥ r^2`, contrib `≤ 2 * d`)
      let BS_l := BadSmall.filter (fun 𝔮 => Ideal.absNorm 𝔮 = l)
      let BS_f2 := BadSmall.filter (fun 𝔮 => Ideal.absNorm 𝔮 ≠ l)
      rw [← sum_filter_add_sum_filter_not BadSmall (fun 𝔮 => Ideal.absNorm 𝔮 = l),
        show 2 * (d : ℝ) + 1 = 1 + 2 * (d : ℝ) by ring]
      apply add_le_add
      · -- Only `span {lamR l}` has `absNorm 𝔮 = l`!
        have hcard_l : BS_l.card ≤ 1 := by
          rw [Finset.card_le_one]
          intro 𝔮1 h1 𝔮2 h2
          obtain ⟨h1B, h1n⟩ := mem_filter.mp h1
          obtain ⟨h2B, h2n⟩ := mem_filter.mp h2
          obtain ⟨hpr1, _, _⟩ := hBadSmall_prop 𝔮1 h1B
          obtain ⟨hpr2, _, _⟩ := hBadSmall_prop 𝔮2 h2B
          have : 𝔮1.LiesOver (Ideal.span {(l : ℤ)}) := by
            rw [Ideal.liesOver_iff]
            refine (Int.ideal_span_isMaximal_of_prime l).eq_of_le (hpr1.comap _).ne_top ?_
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
            have hm := Ideal.absNorm_mem 𝔮1; rwa [h1n] at hm
          have : 𝔮2.LiesOver (Ideal.span {(l : ℤ)}) := by
            rw [Ideal.liesOver_iff]
            refine (Int.ideal_span_isMaximal_of_prime l).eq_of_le (hpr2.comap _).ne_top ?_
            rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
            have hm := Ideal.absNorm_mem 𝔮2; rwa [h2n] at hm
          rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' l K (zetaK_spec l) 𝔮1,
            IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' l K (zetaK_spec l) 𝔮2]
        calc ∑ 𝔮 ∈ BS_l, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)
            ≤ ∑ _𝔮 ∈ BS_l, (1 : ℝ) := sum_le_sum fun 𝔮 h𝔮 => by
              have h1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔮 : ℝ) := by
                have := (hBadSmall_prop 𝔮 (mem_filter.mp h𝔮).1).2.2; exact_mod_cast (by omega : 1 ≤ Ideal.absNorm 𝔮)
              exact div_le_one_of_le₀ h1 (by positivity)
          _ = (BS_l.card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast hcard_l
      · -- Every `𝔮 ∈ BS_f2` lies over some prime `r ≤ R₀` with `absNorm 𝔮 ≥ r^2`!
        have hsub : BS_f2 ⊆ (Nat.primesBelow (R₀ + 1)).biUnion fun r =>
            ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
              (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮) := by
          intro 𝔮 h𝔮
          obtain ⟨h𝔮B, hnel⟩ := mem_filter.mp h𝔮
          obtain ⟨hbi, hbad⟩ := mem_filter.mp h𝔮B
          have hnp : ¬ (Ideal.absNorm 𝔮).Prime := hbad.resolve_right hnel
          obtain ⟨hpr, hbot, _⟩ := hBadSmall_prop 𝔮 h𝔮B
          obtain ⟨r, hr, hrfac, f, hf, hN⟩ := hprime_over 𝔮 hpr hbot
          have hf2 : 2 ≤ f := by
            by_contra hlt; push Not at hlt
            have hf1 : f = 1 := by omega
            rw [hf1, pow_one] at hN; exact hnp (hN ▸ hr)
          obtain ⟨r', hr'mem, h𝔮r'⟩ := mem_biUnion.mp hbi
          have hr'pr := Nat.prime_of_mem_primesBelow hr'mem
          obtain ⟨_, _, hle'⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp h𝔮r')
          have hdvd_n : (Ideal.absNorm 𝔮 : ℤ) ∣ Algebra.norm ℤ (r' : R) :=
            Ideal.absNorm_dvd_norm_of_mem (hle' (Ideal.subset_span (Set.mem_singleton _)))
          rw [Algebra.norm_natCast, hN] at hdvd_n
          have hr_dvd_pow : r ∣ r ^ f := dvd_pow_self r (show f ≠ 0 by omega)
          have hrf_dvd : r ^ f ∣ r' ^ Module.finrank ℤ R := Int.ofNat_dvd.mp (by exact_mod_cast hdvd_n)
          have hr_eq : r = r' := (Nat.prime_dvd_prime_iff_eq hr hr'pr).mp
            (hr.dvd_of_dvd_pow (hr_dvd_pow.trans hrf_dvd))
          subst hr_eq
          refine mem_biUnion.mpr ⟨r, hr'mem, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrfac, ?_⟩⟩
          rw [hN]; exact Nat.pow_le_pow_right hr.pos hf2
        calc ∑ 𝔮 ∈ BS_f2, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)
            ≤ ∑ 𝔮 ∈ (Nat.primesBelow (R₀ + 1)).biUnion (fun r =>
                ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                  (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮)), (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ ≤ ∑ r ∈ Nat.primesBelow (R₀ + 1),
                ∑ 𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                  (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) :=
              sum_biUnion_le_nonneg fun _ => by positivity
          _ ≤ ∑ r ∈ Nat.primesBelow (R₀ + 1), (d : ℝ) / (r : ℝ) ^ 2 := by
              refine sum_le_sum fun r hr => ?_
              have hpr := Nat.prime_of_mem_primesBelow hr
              have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hpr.pos
              calc ∑ 𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                      (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)
                  ≤ ∑ _𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                      (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (r : ℝ) ^ 2 :=
                    sum_le_sum fun 𝔮 h𝔮 => by
                      have hle : (r : ℝ) ^ 2 ≤ (Ideal.absNorm 𝔮 : ℝ) := by
                        exact_mod_cast (mem_filter.mp h𝔮).2
                      exact div_le_div_of_nonneg_left zero_le_one (by positivity) hle
                _ = ((((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                      (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮)).card : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) := by simp
                _ ≤ (d : ℝ) * ((1 : ℝ) / (r : ℝ) ^ 2) := by
                    have h1 : (((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                        (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮)).card ≤ d :=
                      (card_filter_le _ _).trans (hcard_over_le r hpr)
                    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
                _ = (d : ℝ) / (r : ℝ) ^ 2 := by ring
          _ ≤ ∑ n ∈ Ioc 1 (R₀ + 1), (d : ℝ) / (n : ℝ) ^ 2 := by
              refine sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun _ _ _ => by positivity)
              obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hr
              exact mem_Ioc.mpr ⟨hpr.one_lt, hlt.le⟩
          _ = (d : ℝ) * ∑ n ∈ Ioc 1 (R₀ + 1), (1 : ℝ) / (n : ℝ) ^ 2 := by
              rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
          _ ≤ (d : ℝ) * (1 / ((1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le 1 (R₀ + 1) le_rfl) (by positivity)
          _ ≤ 2 * (d : ℝ) := by norm_num; linarith [show (0 : ℝ) ≤ (d : ℝ) by positivity]
    calc Real.exp (-(4 * (d : ℝ) + 2))
        ≤ Real.exp (∑ 𝔮 ∈ BadSmall, (-2 / (Ideal.absNorm 𝔮 : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have heq : ∑ 𝔮 ∈ BadSmall, (-2 / (Ideal.absNorm 𝔮 : ℝ)) =
              -2 * ∑ 𝔮 ∈ BadSmall, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) := by
            rw [mul_sum]; exact sum_congr rfl fun 𝔮 _ => by ring
          rw [heq]; linarith
      _ = ∏ 𝔮 ∈ BadSmall, Real.exp (-2 / (Ideal.absNorm 𝔮 : ℝ)) := Real.exp_sum BadSmall _
      _ ≤ ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) :=
          prod_le_prod (fun _ _ => (Real.exp_pos _).le) hone_sub
  -- Inclusion-exclusion over `BadSmall`: for large `s`, count of `I` of class `C⁻¹` coprime to `BadSmall`
  -- divided by `s` tends to `cK * ∏_{𝔮 ∈ BadSmall} (1 - 1 / absNorm 𝔮) ≥ δ`!
  have hIE_tendsto := ie_good_count_tendsto C BadSmall (fun 𝔮 h𝔮 => ⟨(hBadSmall_prop 𝔮 h𝔮).1, (hBadSmall_prop 𝔮 h𝔮).2.1⟩)
  -- Pick `s ≥ 1` large enough that `IE_count(s) / s > δ / 2`!
  have hlim_ge : δ ≤ cK * ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) := by
    calc δ = cK * Real.exp (-(4 * (d : ℝ) + 2)) := mul_comm _ _
      _ ≤ cK * ∏ 𝔮 ∈ BadSmall, (1 - (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_lb hcK_pos.le
  have hev_large : ∀ᶠ s : ℝ in atTop,
      δ / 2 < (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
        ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} : ℝ) / s :=
    (Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hIE_tendsto (δ / 2) (by linarith))).mono fun s hs => by
      rw [Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1, hlim_ge]
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.mp hev_large
  let s : ℝ := max S₂ 10
  have hs_ge10 : 10 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := by linarith
  have hIE_gt : (δ / 2) * s <
      (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C⁻¹ ∧
        ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} : ℝ) :=
    (lt_div_iff₀ hs_pos).mp (hS₂ s (le_max_left _ _))
  -- Upper bound count of `I` of norm `≤ s` divisible by SOME bad prime `𝔮 ∉ BadSmall` by `≤ (δ / 4) * s`!
  have hfin_all : Finite {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} := by
    have : Finite {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s⌋₊} := Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊
    exact Finite.of_injective (fun x : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} =>
      (⟨x.1, Nat.le_floor x.2⟩ : {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s⌋₊}))
      (fun a b h => Subtype.ext (Subtype.mk.inj h))
  let : Fintype {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} := Fintype.ofFinite _
  let AllS : Finset {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} := Finset.univ
  let GoodIE : Finset {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} :=
    AllS.filter fun x => ClassGroup.mk0 x.1 = C⁻¹ ∧ ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ x.1.1
  let TailBad : Finset {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s} :=
    AllS.filter fun x => ∃ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors x.1.1,
      (¬ (Ideal.absNorm 𝔮).Prime ∨ Ideal.absNorm 𝔮 = l) ∧ 𝔮 ∉ BadSmall
  have hGoodIE_card : (δ / 2) * s < (GoodIE.card : ℝ) := by
    have heq : GoodIE.card = Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧
        ClassGroup.mk0 I = C⁻¹ ∧ ∀ 𝔮 ∈ BadSmall, ¬ 𝔮 ∣ I.1} := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      refine Nat.card_congr ?_
      exact
        { toFun := fun y => ⟨y.1.1, y.1.2, (mem_filter.mp y.2).2.1, (mem_filter.mp y.2).2.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, mem_filter.mpr ⟨mem_univ _, x.2.2.1, x.2.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [heq]
  -- Bound `TailBad.card ≤ C_all * s * (d / R₀) < (δ / 4) * s`!
  let M_s : ℕ := ⌊s⌋₊
  let BigBadPrimes : Finset (Ideal R) :=
    ((Ioc R₀ M_s).filter Nat.Prime).biUnion fun r =>
      ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
        (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮)
  have hTail_sub : TailBad ⊆ BigBadPrimes.biUnion fun 𝔮 => AllS.filter (fun x => 𝔮 ∣ x.1.1) := by
    intro x hx
    obtain ⟨_, 𝔮, h𝔮_fac, h𝔮_bad, h𝔮_not⟩ := mem_filter.mp hx
    obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔮_fac
    obtain ⟨r, hr, hrfac, f, hf, hN⟩ := hprime_over 𝔮 hpr hbot
    have hr_gt : R₀ < r := by
      by_contra hleR; push Not at hleR
      apply h𝔮_not
      refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨r, Nat.mem_primesBelow.mpr ⟨by omega, hr⟩,
        Multiset.mem_toFinset.mpr hrfac⟩, h𝔮_bad⟩
    have hrl : r ≠ l := by
      have : l + 10 ≤ R₀ := le_max_left _ _; omega
    have hnel : Ideal.absNorm 𝔮 ≠ l := by
      rw [hN]; intro heq
      have hrf : r ∣ r ^ f := dvd_pow_self r (show f ≠ 0 by omega)
      have : r = l := (Nat.prime_dvd_prime_iff_eq hr hl.out).mp (hrf.trans (heq ▸ dvd_refl l))
      exact hrl this
    have hnp : ¬ (Ideal.absNorm 𝔮).Prime := h𝔮_bad.resolve_right hnel
    have hf2 : 2 ≤ f := by
      by_contra hlt; push Not at hlt
      have hf1 : f = 1 := by omega
      rw [hf1, pow_one] at hN; exact hnp (hN ▸ hr)
    have h𝔮_le_s : Ideal.absNorm 𝔮 ≤ M_s := by
      have hdvd_x : 𝔮 ∣ x.1.1 := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_fac
      have hle_n : Ideal.absNorm 𝔮 ≤ Ideal.absNorm x.1.1 := by
        obtain ⟨J, hJ⟩ := hdvd_x
        have hJ_pos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
          fun h0 => nonZeroDivisors.ne_zero x.1.2 (by rw [hJ, h0, Ideal.mul_bot]; rfl))
        rw [hJ, map_mul]; exact Nat.le_mul_of_pos_right _ hJ_pos
      exact hle_n.trans (Nat.le_floor x.2)
    have hr_le_Ms : r ≤ M_s := (Nat.le_self_pow (by omega : f ≠ 0) r).trans (hN ▸ h𝔮_le_s)
    refine mem_biUnion.mpr ⟨𝔮, mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr_gt, hr_le_Ms⟩, hr⟩,
      mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hrfac, hN ▸ Nat.pow_le_pow_right hr.pos hf2⟩⟩,
      mem_filter.mpr ⟨mem_univ _, UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮_fac⟩⟩
  have hTail_card_le : (TailBad.card : ℝ) ≤ C_all * s * ((d : ℝ) / (R₀ : ℝ)) := by
    have h1 : TailBad.card ≤ ∑ 𝔮 ∈ BigBadPrimes, (AllS.filter (fun x => 𝔮 ∣ x.1.1)).card :=
      (card_le_card hTail_sub).trans card_biUnion_le
    have hper : ∀ 𝔮 ∈ BigBadPrimes,
        ((AllS.filter (fun x => 𝔮 ∣ x.1.1)).card : ℝ) ≤ C_all * s / (Ideal.absNorm 𝔮 : ℝ) := by
      intro 𝔮 h𝔮
      obtain ⟨r, hr, h𝔮f⟩ := mem_biUnion.mp h𝔮
      obtain ⟨h𝔮_in, _⟩ := mem_filter.mp h𝔮f
      obtain ⟨_, hbot, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp h𝔮_in)
      let 𝔮0 : (Ideal R)⁰ := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero hbot⟩
      have h𝔮_pos : (0 : ℝ) < (Ideal.absNorm 𝔮 : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hbot))
      by_cases hle1 : s / (Ideal.absNorm 𝔮 : ℝ) < 1
      · have hemp : AllS.filter (fun x => 𝔮 ∣ x.1.1) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro x hx
          obtain ⟨J, hJ⟩ := (mem_filter.mp hx).2
          have hJ_pos : 1 ≤ Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
            fun h0 => nonZeroDivisors.ne_zero x.1.2 (by rw [hJ, h0, Ideal.mul_bot]; rfl))
          have hle_x : (Ideal.absNorm 𝔮 : ℝ) ≤ s := by
            have : Ideal.absNorm 𝔮 ≤ Ideal.absNorm x.1.1 := by
              rw [hJ, map_mul]; exact Nat.le_mul_of_pos_right _ hJ_pos
            exact (Nat.cast_le.mpr this).trans x.2
          have : 1 ≤ s / (Ideal.absNorm 𝔮 : ℝ) := (one_le_div h𝔮_pos).mpr hle_x
          linarith
        rw [hemp, card_empty, Nat.cast_zero]; positivity
      · push Not at hle1
        have hcard_le : (AllS.filter (fun x => 𝔮 ∣ x.1.1)).card ≤
            Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s / (Ideal.absNorm 𝔮 : ℝ)} := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          have hfin' : Finite {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s / (Ideal.absNorm 𝔮 : ℝ)} := by
            have : Finite {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s / (Ideal.absNorm 𝔮 : ℝ)⌋₊} :=
              Ideal.finite_setOfPred_absNorm_le₀ ⌊s / (Ideal.absNorm 𝔮 : ℝ)⌋₊
            exact Finite.of_injective (fun y : {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s / (Ideal.absNorm 𝔮 : ℝ)} =>
              (⟨y.1, Nat.le_floor y.2⟩ : {I : (Ideal R)⁰ // Ideal.absNorm I.1 ≤ ⌊s / (Ideal.absNorm 𝔮 : ℝ)⌋₊}))
              (fun a b h => Subtype.ext (Subtype.mk.inj h))
          refine Nat.card_le_card_of_injective ?_ ?_
          · intro y
            let J := (mem_filter.mp y.2).2.choose
            have hJ : y.1.1.1 = 𝔮 * J := (mem_filter.mp y.2).2.choose_spec
            have hJ_ne : J ≠ ⊥ := fun h0 => nonZeroDivisors.ne_zero y.1.1.2 (by rw [hJ, h0, Ideal.mul_bot]; rfl)
            refine ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hJ_ne⟩, ?_⟩
            rw [le_div_iff₀' h𝔮_pos, ← Nat.cast_mul, ← map_mul, ← hJ]; exact y.1.2
          · intro y1 y2 heq
            have h1 := (mem_filter.mp y1.2).2.choose_spec
            have h2 := (mem_filter.mp y2.2).2.choose_spec
            have hJeq : (mem_filter.mp y1.2).2.choose = (mem_filter.mp y2.2).2.choose :=
              congrArg (fun z => z.1.1) heq
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
            rw [h1, h2, hJeq]
        calc ((AllS.filter (fun x => 𝔮 ∣ x.1.1)).card : ℝ)
            ≤ (Nat.card {I : (Ideal R)⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s / (Ideal.absNorm 𝔮 : ℝ)} : ℝ) := by
              exact_mod_cast hcard_le
          _ ≤ C_all * (s / (Ideal.absNorm 𝔮 : ℝ)) := hC_all _ hle1
          _ = C_all * s / (Ideal.absNorm 𝔮 : ℝ) := by ring
    have hsum_big : ∑ 𝔮 ∈ BigBadPrimes, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) ≤ (d : ℝ) / (R₀ : ℝ) := by
      calc ∑ 𝔮 ∈ BigBadPrimes, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)
          ≤ ∑ r ∈ (Ioc R₀ M_s).filter Nat.Prime,
              ∑ 𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) :=
            sum_biUnion_le_nonneg fun _ => by positivity
        _ ≤ ∑ r ∈ (Ioc R₀ M_s).filter Nat.Prime, (d : ℝ) / (r : ℝ) ^ 2 := by
            refine sum_le_sum fun r hr => ?_
            have hpr := (mem_filter.mp hr).2
            have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hpr.pos
            calc ∑ 𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                    (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ)
                ≤ ∑ _𝔮 ∈ ((UniqueFactorizationMonoid.normalizedFactors (span {(r : R)})).toFinset).filter
                    (fun 𝔮 => r ^ 2 ≤ Ideal.absNorm 𝔮), (1 : ℝ) / (r : ℝ) ^ 2 :=
                  sum_le_sum fun 𝔮 h𝔮 => div_le_div_of_nonneg_left zero_le_one (by positivity)
                    (by exact_mod_cast (mem_filter.mp h𝔮).2)
              _ ≤ (d : ℝ) / (r : ℝ) ^ 2 := by
                  rw [sum_const, nsmul_eq_mul, show (d : ℝ) / (r : ℝ) ^ 2 = (d : ℝ) * (1 / (r : ℝ) ^ 2) by ring]
                  exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (card_filter_le _ _).trans (hcard_over_le r hpr)) (by positivity)
        _ ≤ ∑ n ∈ Ioc R₀ M_s, (d : ℝ) / (n : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (d : ℝ) * ∑ n ∈ Ioc R₀ M_s, (1 : ℝ) / (n : ℝ) ^ 2 := by
            rw [mul_sum]; exact sum_congr rfl fun n _ => by ring
        _ ≤ (d : ℝ) * (1 / (R₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le R₀ M_s hR₀_ge1) (by positivity)
        _ = (d : ℝ) / (R₀ : ℝ) := by ring
    calc (TailBad.card : ℝ)
        ≤ ∑ 𝔮 ∈ BigBadPrimes, ((AllS.filter (fun x => 𝔮 ∣ x.1.1)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ 𝔮 ∈ BigBadPrimes, C_all * s / (Ideal.absNorm 𝔮 : ℝ) := sum_le_sum hper
      _ = C_all * s * ∑ 𝔮 ∈ BigBadPrimes, (1 : ℝ) / (Ideal.absNorm 𝔮 : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ ≤ C_all * s * ((d : ℝ) / (R₀ : ℝ)) := mul_le_mul_of_nonneg_left hsum_big (by positivity)
  have hTail_lt : (TailBad.card : ℝ) < (GoodIE.card : ℝ) := by
    have h1 : C_all * s * ((d : ℝ) / (R₀ : ℝ)) < (δ / 4) * s := by
      have := mul_lt_mul_of_pos_right hR₀_tail hs_pos
      linarith [show C_all * s * ((d : ℝ) / (R₀ : ℝ)) = C_all * ((d : ℝ) / (R₀ : ℝ)) * s by ring]
    linarith
  have hne : (GoodIE \ TailBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : GoodIE ⊆ TailBad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle : (GoodIE.card : ℝ) ≤ (TailBad.card : ℝ) := by exact_mod_cast card_le_card hsub
    linarith
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxG, hxT⟩ := mem_sdiff.mp hx
  obtain ⟨_, hcls, hno_small⟩ := mem_filter.mp hxG
  refine ⟨x.1, hcls, fun 𝔭 h𝔭 => ?_⟩
  by_contra hbad
  have hbad' : ¬ (Ideal.absNorm 𝔭).Prime ∨ Ideal.absNorm 𝔭 = l := by tauto
  by_cases hsm : 𝔭 ∈ BadSmall
  · exact hno_small 𝔭 hsm (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔭)
  · exact hxT (mem_filter.mpr ⟨mem_univ _, 𝔭, h𝔭, hbad', hsm⟩)

end IdealClassRepresentative

section PrimaryBoxBound

variable {l : ℕ} [hl : Fact l.Prime]

/-- Every ideal `𝔭` of class `C` coprime to `(l)` yields a primary generator `α` of `𝔭 * 𝔟`
    whose `coordR l` coordinates are bounded by `C_box * (absNorm 𝔭)^(1/(l-1))`. -/
theorem exists_primary_box_bound (hl2 : l ≠ 2) (C : ClassGroup (CycR l))
    (𝔟 : (Ideal (CycR l))⁰) (h𝔟_cls : ClassGroup.mk0 𝔟 = C⁻¹)
    (h𝔟_deg1 : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟.1,
      (Ideal.absNorm 𝔭).Prime ∧ Ideal.absNorm 𝔭 ≠ l) :
    ∃ C_box : ℝ, 0 < C_box ∧
      ∀ (𝔭 : (Ideal (CycR l))⁰), ClassGroup.mk0 𝔭 = C → ¬ (𝔭.1 ≤ span {lamR l}) →
        ∃ α : CycR l, IsPrimary α ∧ span {α} = 𝔭.1 * 𝔟.1 ∧
          ∀ i : Fin (l - 1), |(coordR l α i : ℝ)| ≤
            C_box * (Ideal.absNorm 𝔭.1 : ℝ) ^ (1 / ((l - 1 : ℕ) : ℝ)) := by
  let K := CycK l
  let R := CycR l
  let d : ℕ := l - 1
  have hd_pos : 0 < d := by have := hl.out.two_le; omega
  have hfin_K : Module.finrank ℚ K = d := by
    rw [IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat hl.out.pos),
      Nat.totient_prime hl.out]
  -- Bound on `normLeOne K`
  obtain ⟨M₁, hM₁⟩ := isBounded_iff_forall_norm_le.mp (NumberField.mixedEmbedding.fundamentalCone.isBounded_normLeOne K)
  let M : ℝ := max M₁ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Build injective `ℝ`-linear map `L : (Fin d → ℝ) →ₗ[ℝ] mixedSpace K` agreeing with `mixedEmbedding ∘ (coordR l).symm`
  let L : (Fin d → ℝ) →ₗ[ℝ] NumberField.mixedEmbedding.mixedSpace K :=
    { toFun := fun v => ∑ i : Fin d, v i • NumberField.mixedEmbedding K (((coordR l).symm (Pi.single i 1) : R) : K)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum, smul_smul] }
  have hL_coord : ∀ α : R, L (fun i => (coordR l α i : ℝ)) = NumberField.mixedEmbedding K (α : K) := by
    intro α
    dsimp [L]
    have hα_eq : α = ∑ i : Fin d, (coordR l α i) • (coordR l).symm (Pi.single i 1) := by
      apply (coordR l).injective
      ext j
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin d, coordR l ((coordR l α i) • (coordR l).symm (Pi.single i 1)) j =
          if i = j then coordR l α i else 0 := fun i => by
        rw [map_zsmul, LinearEquiv.apply_symm_apply, Pi.smul_apply, zsmul_eq_mul, Pi.single_apply]
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [sum_congr rfl fun i _ => hterm i]; simp
    conv_rhs => rw [hα_eq]
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, ← NumberField.RingOfIntegers.coe_eq_algebraMap, ← Int.cast_smul_eq_zsmul ℝ]
  have hL_inj : Function.Injective L := by
    let bLat := NumberField.mixedEmbedding.latticeBasis K
    have hsurj : Function.Surjective L := by
      have hspan_top : LinearMap.range L = ⊤ := by
        rw [eq_top_iff, ← bLat.span_eq, Submodule.span_le]
        rintro y ⟨idx, rfl⟩
        have hy_lat : bLat idx ∈ NumberField.mixedEmbedding.integerLattice K := by
          rw [← NumberField.mixedEmbedding.mem_span_latticeBasis]
          exact Submodule.subset_span ⟨idx, rfl⟩
        obtain ⟨α, hα⟩ := hy_lat
        exact ⟨fun i => (coordR l α i : ℝ), (hL_coord α).trans hα⟩
      exact LinearMap.range_eq_top.mp hspan_top
    have hfin_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace K) := by
      rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis bLat,
        ← Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := R),
        (zetaK_spec l).integralPowerBasis.finrank, integralPowerBasis_dim_eq l]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj
  let L_linEquiv : (Fin d → ℝ) ≃ₗ[ℝ] NumberField.mixedEmbedding.mixedSpace K :=
    LinearEquiv.ofBijective L ⟨hL_inj, by
      have hfin_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (NumberField.mixedEmbedding.mixedSpace K) := by
        let bLat := NumberField.mixedEmbedding.latticeBasis K
        rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis bLat,
          ← Module.finrank_eq_card_chooseBasisIndex (R := ℤ) (M := R),
          (zetaK_spec l).integralPowerBasis.finrank, integralPowerBasis_dim_eq l]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hL_inj⟩
  let L_inv : NumberField.mixedEmbedding.mixedSpace K →L[ℝ] (Fin d → ℝ) := L_linEquiv.symm.toContinuousLinearMap
  let K_L : ℝ := ‖L_inv‖ + 1
  have hKL_pos : 0 < K_L := by dsimp [K_L]; positivity
  have h𝔟_norm_pos : (0 : ℝ) < (Ideal.absNorm 𝔟.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero 𝔟.2)))
  let C_box : ℝ := K_L * M * (Ideal.absNorm 𝔟.1 : ℝ) ^ (1 / (d : ℝ))
  have hC_pos : 0 < C_box := by dsimp [C_box]; positivity
  refine ⟨C_box, hC_pos, fun 𝔭 h𝔭_cls hlam_𝔭 => ?_⟩
  -- `𝔭 * 𝔟` is principal since `ClassGroup.mk0 (𝔭 * 𝔟) = C * C⁻¹ = 1`
  have hprinc : Submodule.IsPrincipal (𝔭.1 * 𝔟.1) := by
    have hmk1 : ClassGroup.mk0 (𝔭 * 𝔟) = 1 := by rw [map_mul, h𝔭_cls, h𝔟_cls, mul_inv_cancel]
    have h1 := (ClassGroup.mk0_eq_one_iff (𝔭 * 𝔟).2).mp hmk1
    simpa using h1
  obtain ⟨α₀, hα₀⟩ := hprinc
  have hα₀_ne : α₀ ≠ 0 := fun h0 => by
    have hbot : 𝔭.1 * 𝔟.1 = ⊥ := by rw [hα₀, h0, Submodule.span_zero_singleton]
    exact mul_ne_zero (nonZeroDivisors.ne_zero 𝔭.2) (nonZeroDivisors.ne_zero 𝔟.2) hbot
  have hnorm_ne0 : NumberField.mixedEmbedding.norm (NumberField.mixedEmbedding K (α₀ : K)) ≠ 0 := by
    rw [NumberField.mixedEmbedding.norm_eq_norm, Rat.cast_abs, abs_ne_zero, Rat.cast_ne_zero]
    intro h0
    have h1 : (α₀ : K) = 0 := Algebra.norm_eq_zero_iff.mp h0
    exact hα₀_ne (RingOfIntegers.ext (by rw [h1]; rfl))
  -- Move `α₀` into `fundamentalCone K` via a unit `u`
  obtain ⟨u, hu_cone⟩ := NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem hnorm_ne0
  let α₁ : R := (u : R) * α₀
  have hspan_α₁ : span {α₁} = 𝔭.1 * 𝔟.1 := by
    rw [show span {α₁} = span {α₀} from
      (Ideal.span_singleton_eq_span_singleton.mpr ⟨u, mul_comm α₀ (u : R)⟩).symm]
    exact hα₀.symm
  -- Check `¬ lamR l ∣ α₁`
  have hndvd_lam : ¬ lamR l ∣ α₁ := by
    intro hdvd
    have hle : span {α₁} ≤ span {lamR l} := Ideal.span_singleton_le_span_singleton.mpr hdvd
    rw [hspan_α₁] at hle
    have hpr_lam : (span {lamR l}).IsPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' l (zetaK_spec l)
    rcases hpr_lam.mul_le.mp hle with h𝔭_le | h𝔟_le
    · exact absurd h𝔭_le hlam_𝔭
    · have hdvd_𝔟 : span {lamR l} ∣ 𝔟.1 := Ideal.dvd_iff_le.mpr h𝔟_le
      have hlam_bot : span {lamR l} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact Prime.ne_zero (zetaK_spec l).zeta_sub_one_prime'
      obtain ⟨𝔮, h𝔮_mem, hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
        (nonZeroDivisors.ne_zero 𝔟.2) (Ideal.prime_of_isPrime hlam_bot hpr_lam).irreducible hdvd_𝔟
      have h𝔮_eq : span {lamR l} = 𝔮 := associated_iff_eq.mp hassoc
      exact (h𝔟_deg1 𝔮 h𝔮_mem).2 (by rw [← h𝔮_eq, absNorm_span_lamR])
  -- Make `α = ζ^k * α₁` primary; it STILL stays in `fundamentalCone K`!
  obtain ⟨k, hk, hα_prim⟩ := exists_pow_zeta_mul_isPrimary hl2 hndvd_lam
  let α : R := zetaR l ^ k * α₁
  have huζ : IsUnit (zetaR l ^ k) := ((zetaR_spec l).isUnit hl.out.ne_zero).pow k
  have hspan_α : span {α} = 𝔭.1 * 𝔟.1 := by
    rw [show span {α} = span {α₁} from
      (Ideal.span_singleton_eq_span_singleton.mpr ⟨huζ.unit, mul_comm α₁ _⟩).symm, hspan_α₁]
  have hα_cone : NumberField.mixedEmbedding K (α : K) ∈ NumberField.mixedEmbedding.fundamentalCone K := by
    have hα₁_eq : NumberField.mixedEmbedding K (α₁ : K) = u • NumberField.mixedEmbedding K (α₀ : K) := by
      rw [NumberField.mixedEmbedding.unitSMul_smul, ← map_mul]; congr 1
    have hα₁_cone : NumberField.mixedEmbedding K (α₁ : K) ∈ NumberField.mixedEmbedding.fundamentalCone K := by
      rw [hα₁_eq]; exact hu_cone
    have htors_mem : huζ.unit ∈ NumberField.Units.torsion K := by
      rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
      refine ⟨l, hl.out.pos, Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, ← pow_mul, mul_comm k l,
        pow_mul, (zetaR_spec l).pow_eq_one, one_pow]
    have h2 := NumberField.mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem hα₁_cone htors_mem
    have hα_eq : NumberField.mixedEmbedding K (α : K) = huζ.unit • NumberField.mixedEmbedding K (α₁ : K) := by
      rw [NumberField.mixedEmbedding.unitSMul_smul, ← map_mul]; congr 1
    rw [hα_eq]; exact h2
  -- Compute `mixedEmbedding.norm (mixedEmbedding K α) = absNorm 𝔭 * absNorm 𝔟`
  have hα_norm : NumberField.mixedEmbedding.norm (NumberField.mixedEmbedding K (α : K)) =
      (Ideal.absNorm 𝔭.1 : ℝ) * (Ideal.absNorm 𝔟.1 : ℝ) := by
    rw [NumberField.mixedEmbedding.norm_eq_norm, ← Algebra.coe_norm_int α, Rat.cast_abs, Rat.cast_intCast,
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Ideal.absNorm_span_singleton, hspan_α,
      map_mul, Nat.cast_mul]
  have h𝔭_norm_pos : (0 : ℝ) < (Ideal.absNorm 𝔭.1 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero 𝔭.2)))
  let Nα : ℝ := (Ideal.absNorm 𝔭.1 : ℝ) * (Ideal.absNorm 𝔟.1 : ℝ)
  have hNα_pos : 0 < Nα := mul_pos h𝔭_norm_pos h𝔟_norm_pos
  let t : ℝ := Nα ^ (-(1 / (d : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hNα_pos _
  have hscaled_mem : t • NumberField.mixedEmbedding K (α : K) ∈ NumberField.mixedEmbedding.fundamentalCone.normLeOne K := by
    refine ⟨NumberField.mixedEmbedding.fundamentalCone.smul_mem_of_mem hα_cone ht_pos.ne', ?_⟩
    change NumberField.mixedEmbedding.norm (t • NumberField.mixedEmbedding K (α : K)) ≤ 1
    rw [NumberField.mixedEmbedding.norm_smul, abs_of_pos ht_pos, hfin_K, hα_norm]
    have ht_pow : t ^ d = Nα⁻¹ := by
      dsimp [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNα_pos.le,
        show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [(Nat.cast_pos.mpr hd_pos).ne'],
        Real.rpow_neg_one]
    rw [ht_pow, inv_mul_cancel₀ hNα_pos.ne']
  have hnorm_emb : ‖NumberField.mixedEmbedding K (α : K)‖ ≤ M * Nα ^ (1 / (d : ℝ)) := by
    have h1 : ‖t • NumberField.mixedEmbedding K (α : K)‖ ≤ M :=
      (hM₁ _ hscaled_mem).trans (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
    have ht_inv : t⁻¹ = Nα ^ (1 / (d : ℝ)) := by
      dsimp [t]; rw [Real.rpow_neg hNα_pos.le, inv_inv]
    calc ‖NumberField.mixedEmbedding K (α : K)‖
        = t⁻¹ * (t * ‖NumberField.mixedEmbedding K (α : K)‖) := by rw [inv_mul_cancel_left₀ ht_pos.ne']
      _ ≤ t⁻¹ * M := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht_pos.le)
      _ = M * Nα ^ (1 / (d : ℝ)) := by rw [ht_inv, mul_comm]
  refine ⟨α, hα_prim, hspan_α, fun i => ?_⟩
  have hv_eq : (fun j => (coordR l α j : ℝ)) = L_inv (NumberField.mixedEmbedding K (α : K)) := by
    rw [← hL_coord α]; exact (L_linEquiv.symm_apply_apply _).symm
  have hcoord_le : ‖(fun j => (coordR l α j : ℝ))‖ ≤ K_L * ‖NumberField.mixedEmbedding K (α : K)‖ := by
    rw [hv_eq]
    calc ‖L_inv (NumberField.mixedEmbedding K (α : K))‖
        ≤ ‖L_inv‖ * ‖NumberField.mixedEmbedding K (α : K)‖ := L_inv.le_opNorm _
      _ ≤ K_L * ‖NumberField.mixedEmbedding K (α : K)‖ :=
          mul_le_mul_of_nonneg_right (by dsimp [K_L]; linarith) (norm_nonneg _)
  have hi_le : |(coordR l α i : ℝ)| ≤ ‖(fun j => (coordR l α j : ℝ))‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j => (coordR l α j : ℝ)) i
  calc |(coordR l α i : ℝ)|
      ≤ K_L * (M * Nα ^ (1 / (d : ℝ))) := hi_le.trans (hcoord_le.trans (mul_le_mul_of_nonneg_left hnorm_emb hKL_pos.le))
    _ = C_box * (Ideal.absNorm 𝔭.1 : ℝ) ^ (1 / (d : ℝ)) := by
        dsimp [C_box, Nα]
        rw [Real.mul_rpow h𝔭_norm_pos.le h𝔟_norm_pos.le]; ring

end PrimaryBoxBound

section LocalSieveDensities

variable (l : ℕ) [hl : Fact l.Prime]

/-- Residue classes mod `q` in `[0, q)^(l - 1)` forbidden by the `l`-th power residue condition
    `(α / (q))_l = w`. -/
noncomputable def forbiddenPowRes (q : ℕ) (w : CycR l) : Finset (Fin (l - 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (l - 1) => range q)).filter fun v =>
    ¬ (IsCoprime (span {(coordR l).symm (fun i => (v i : ℤ))}) (span {(q : CycR l)}) ∧
       powResIdeal ((coordR l).symm (fun i => (v i : ℤ))) (span {(q : CycR l)}) = w)

/-- Residue classes mod `r` in `[0, r)^(l - 1)` NOT coprime to `(r)`. -/
noncomputable def forbiddenSplit (r : ℕ) : Finset (Fin (l - 1) → ℕ) :=
  (Fintype.piFinset (fun _ : Fin (l - 1) => range r)).filter fun v =>
    ¬ IsCoprime (span {(coordR l).symm (fun i => (v i : ℤ))}) (span {(r : CycR l)})

omit hl in
lemma isCoprime_span_iff_isUnit_mk {q : ℕ} {α : CycR l} :
    IsCoprime (span {α}) (span {(q : CycR l)}) ↔
      IsUnit (Ideal.Quotient.mk (span {(q : CycR l)}) α) := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk _ u, ?_⟩
    have hb0 : Ideal.Quotient.mk (span {(q : CycR l)}) b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    have h1 := congrArg (Ideal.Quotient.mk (span {(q : CycR l)})) hab
    rw [map_add, map_mul, map_one, hb0, add_zero] at h1
    exact h1
  · intro hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : 1 - α * u ∈ span {(q : CycR l)} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, map_mul, hy, sub_self]
    exact ⟨α * u, Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)),
      1 - α * u, hmem, by ring⟩

lemma not_mem_forbiddenPowRes_of_eq {q : ℕ} (hq : q.Prime) (hql : q ≠ l) {w α : CycR l}
    (hcop : IsCoprime (span {α}) (span {(q : CycR l)}))
    (heq : powResIdeal α (span {(q : CycR l)}) = w) :
    (fun i : Fin (l - 1) => (coordR l α i % (q : ℤ)).toNat) ∉ forbiddenPowRes l q w := by
  let v : Fin (l - 1) → ℕ := fun i => (coordR l α i % (q : ℤ)).toNat
  let α' : CycR l := (coordR l).symm (fun i => (v i : ℤ))
  have hsub : α - α' ∈ span {(q : CycR l)} := by
    rw [coordR_sub_mem_span_natCast]
    intro i
    simp only [α', LinearEquiv.apply_symm_apply, v]
    have hnn : 0 ≤ coordR l α i % (q : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hq.ne_zero)
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨coordR l α i / (q : ℤ), by linarith [Int.emod_add_mul_ediv (coordR l α i) (q : ℤ)]⟩
  have hmk_eq : Ideal.Quotient.mk (span {(q : CycR l)}) α' = Ideal.Quotient.mk (span {(q : CycR l)}) α :=
    (Ideal.Quotient.eq.mpr hsub).symm
  have hcop' : IsCoprime (span {α'}) (span {(q : CycR l)}) := by
    rw [isCoprime_span_iff_isUnit_mk, hmk_eq, ← isCoprime_span_iff_isUnit_mk]; exact hcop
  have hres' : powResIdeal α' (span {(q : CycR l)}) = w := by
    rw [← powResIdeal_congr (isCoprime_lamR_span_prime hq hql) hcop hsub, heq]
  intro hm
  exact (mem_filter.mp hm).2 ⟨hcop', hres'⟩

lemma not_mem_forbiddenSplit_of_coprime {r : ℕ} (hr : r.Prime) {α : CycR l}
    (hcop : IsCoprime (span {α}) (span {(r : CycR l)})) :
    (fun i : Fin (l - 1) => (coordR l α i % (r : ℤ)).toNat) ∉ forbiddenSplit l r := by
  let v : Fin (l - 1) → ℕ := fun i => (coordR l α i % (r : ℤ)).toNat
  let α' : CycR l := (coordR l).symm (fun i => (v i : ℤ))
  have hsub : α - α' ∈ span {(r : CycR l)} := by
    rw [coordR_sub_mem_span_natCast]
    intro i
    simp only [α', LinearEquiv.apply_symm_apply, v]
    have hnn : 0 ≤ coordR l α i % (r : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hr.ne_zero)
    rw [Int.toNat_of_nonneg hnn]
    exact ⟨coordR l α i / (r : ℤ), by linarith [Int.emod_add_mul_ediv (coordR l α i) (r : ℤ)]⟩
  have hcop' : IsCoprime (span {α'}) (span {(r : CycR l)}) := by
    rw [isCoprime_span_iff_isUnit_mk, (Ideal.Quotient.eq.mpr hsub).symm, ← isCoprime_span_iff_isUnit_mk]
    exact hcop
  intro hm
  exact (mem_filter.mp hm).2 hcop'

/-- For prime `q ≠ l` and any `l`-th root of unity `w = ζ^k`, the allowed residue classes mod `q`
    form a coset of an index-`l` subgroup of `(R / q R)ˣ`, so `0 < q^d - |Ω q|` and
    `l * (q^d - |Ω q|) ≤ q^d`. -/
theorem forbiddenPowRes_card_bounds {q : ℕ} (hq : q.Prime) (hql : q ≠ l) {w : CycR l}
    (hw : ∃ k : ℕ, w = zetaR l ^ k) :
    (forbiddenPowRes l q w).card < q ^ (l - 1) ∧
    l * (q ^ (l - 1) - (forbiddenPowRes l q w).card) ≤ q ^ (l - 1) := by
  have : Fact q.Prime := ⟨hq⟩
  let A := CycR l ⧸ span {(q : CycR l)}
  have hq_bot : span {(q : CycR l)} ≠ ⊥ := by simp [hq.ne_zero]
  have : Finite A := Ring.HasFiniteQuotients.finiteQuotient hq_bot
  let : Fintype A := Fintype.ofFinite A
  have hcard_A : Fintype.card A = q ^ (l - 1) := by
    rw [← Nat.card_eq_fintype_card, ← absNorm_eq_card_quotient, Ideal.absNorm_span_natCast,
      (zetaK_spec l).integralPowerBasis.finrank, integralPowerBasis_dim_eq l]
  have hlam_cop := isCoprime_lamR_span_prime (l := l) hq hql
  -- Define group homomorphism `ψ : Aˣ →* (CycR l)ˣ` induced by `powResIdeal · (span {q})`
  have hres_unit : ∀ α : CycR l, IsUnit (powResIdeal α (span {(q : CycR l)})) := fun α => by
    refine isUnit_iff_exists_inv.mpr ⟨powResIdeal α (span {(q : CycR l)}) ^ (l - 1), ?_⟩
    rw [← pow_succ', show l - 1 + 1 = l by have := hl.out.one_lt; omega, powResIdeal_pow_l]
  have hψ_well : ∀ α β : CycR l, Ideal.Quotient.mk (span {(q : CycR l)}) α = Ideal.Quotient.mk _ β →
      IsUnit (Ideal.Quotient.mk (span {(q : CycR l)}) α) →
      powResIdeal α (span {(q : CycR l)}) = powResIdeal β (span {(q : CycR l)}) := fun α β heq hu =>
    powResIdeal_congr hlam_cop ((isCoprime_span_iff_isUnit_mk l).mpr hu) (Ideal.Quotient.eq.mp heq)
  let ψ : Aˣ →* (CycR l)ˣ :=
    { toFun := fun u =>
        let α := (Ideal.Quotient.mk_surjective u.val).choose
        (hres_unit α).unit
      map_one' := by
        apply Units.ext
        dsimp only; rw [IsUnit.unit_spec, Units.val_one]
        let α := (Ideal.Quotient.mk_surjective (1 : A)).choose
        have hα : Ideal.Quotient.mk (span {(q : CycR l)}) α = 1 :=
          (Ideal.Quotient.mk_surjective (1 : A)).choose_spec
        rw [hψ_well α 1 (by rw [hα, map_one]) (by rw [hα]; exact isUnit_one), powResIdeal_one hlam_cop]; rfl
      map_mul' := fun u v => by
        apply Units.ext
        dsimp only [Units.val_mul]; rw [IsUnit.unit_spec, IsUnit.unit_spec, IsUnit.unit_spec]
        let α := (Ideal.Quotient.mk_surjective u.val).choose
        let β := (Ideal.Quotient.mk_surjective v.val).choose
        let γ := (Ideal.Quotient.mk_surjective (u * v).val).choose
        have hα : Ideal.Quotient.mk (span {(q : CycR l)}) α = u.val := (Ideal.Quotient.mk_surjective u.val).choose_spec
        have hβ : Ideal.Quotient.mk (span {(q : CycR l)}) β = v.val := (Ideal.Quotient.mk_surjective v.val).choose_spec
        have hγ : Ideal.Quotient.mk (span {(q : CycR l)}) γ = (u * v).val := (Ideal.Quotient.mk_surjective (u * v).val).choose_spec
        have hαβ : Ideal.Quotient.mk (span {(q : CycR l)}) γ = Ideal.Quotient.mk _ (α * β) := by
          rw [map_mul, hα, hβ, hγ]; rfl
        rw [hψ_well γ (α * β) hαβ (by rw [hγ]; exact (u * v).isUnit),
          powResIdeal_mul_left hlam_cop ((isCoprime_span_iff_isUnit_mk l).mpr (by rw [hα]; exact u.isUnit))
            ((isCoprime_span_iff_isUnit_mk l).mpr (by rw [hβ]; exact v.isUnit))] }
  have hψ_apply : ∀ (u : Aˣ) (α : CycR l), Ideal.Quotient.mk (span {(q : CycR l)}) α = u.val →
      (ψ u : CycR l) = powResIdeal α (span {(q : CycR l)}) := by
    intro u α hα
    let α' := (Ideal.Quotient.mk_surjective u.val).choose
    have hα' : Ideal.Quotient.mk (span {(q : CycR l)}) α' = u.val := (Ideal.Quotient.mk_surjective u.val).choose_spec
    exact hψ_well α' α (hα'.trans hα.symm) (by rw [hα']; exact u.isUnit)
  -- `ψ` is nontrivial (hence `Im ψ` has cardinality `l` and contains `w`)!
  have hψ_nontriv : ∃ u : Aˣ, (ψ u : CycR l) ≠ 1 := by
    -- Pick a prime factor `𝔮` of `span {q}`
    have hfac_ne : (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})) ≠ 0 := by
      intro h0
      have h1 := Ideal.prod_normalizedFactors_eq_self hq_bot
      rw [h0, Multiset.prod_zero, Ideal.one_eq_top] at h1
      have hnorm := congrArg Ideal.absNorm h1
      rw [Ideal.absNorm_top, Ideal.absNorm_span_natCast, (zetaK_spec l).integralPowerBasis.finrank,
        integralPowerBasis_dim_eq l] at hnorm
      have : 1 < q ^ (l - 1) := one_lt_pow₀ hq.one_lt (by have := hl.out.two_le; omega)
      omega
    obtain ⟨𝔮₀, h𝔮₀_mem⟩ := Multiset.exists_mem_of_ne_zero hfac_ne
    -- Every prime factor of `span {q}` has multiplicity 1 since `q ≠ l` is unramified!
    have hnodup : (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro 𝔮
      by_cases hm : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})
      · obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime hm
        have : 𝔮.IsPrime := hpr
        have : 𝔮.LiesOver (Ideal.span {(q : ℤ)}) := by
          rw [Ideal.liesOver_iff]
          refine (Int.ideal_span_isMaximal_of_prime q).eq_of_le (hpr.comap _).ne_top ?_
          rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
          exact hle (Ideal.subset_span (Set.mem_singleton _))
        have hram : Ideal.ramificationIdx 𝔮 ℤ = 1 :=
          IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q (CycK l) 𝔮
            (fun hd => hql ((Nat.prime_dvd_prime_iff_eq hq hl.out).mp hd))
        have hqZ_ne : (Ideal.span {(q : ℤ)}) ≠ ⊥ := by simp [hq.ne_zero]
        have hmap_q : Ideal.map (algebraMap ℤ (CycR l)) (Ideal.span {(q : ℤ)}) = span {(q : CycR l)} := by
          rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_natCast]
        have hmult := IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(q : ℤ)}) 𝔮 (by rwa [hmap_q])
        rw [hram, hmap_q] at hmult
        have hcnt_eq := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (Ideal.prime_of_isPrime hbot hpr).irreducible hq_bot
        have hnorm_𝔮 : normalize 𝔮 = 𝔮 := by simp
        rw [hnorm_𝔮, ← hmult] at hcnt_eq
        exact hcnt_eq.symm.le
      · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le 1
    -- Pick a non-`l`-th power `g` in `(R ⧸ 𝔮₀)ˣ` and lift via CRT `Ideal.exists_forall_sub_mem_ideal`!
    obtain ⟨hpr0, hbot0, hle0⟩ := mem_normalizedFactors_prime h𝔮₀_mem
    have : 𝔮₀.IsPrime := hpr0; have : 𝔮₀.IsMaximal := hpr0.isMaximal hbot0
    let : Field (CycR l ⧸ 𝔮₀) := Ideal.Quotient.field 𝔮₀
    have : Finite (CycR l ⧸ 𝔮₀) := Ring.HasFiniteQuotients.finiteQuotient hbot0
    let : Fintype (CycR l ⧸ 𝔮₀) := Fintype.ofFinite _
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (CycR l ⧸ 𝔮₀)ˣ)
    obtain ⟨α_g, hα_g⟩ := Ideal.Quotient.mk_surjective (g.val)
    let S_q := (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})).toFinset
    have hpair : Pairwise (Function.onFun IsCoprime (fun x : S_q => x.1)) := by
      intro x1 x2 hne
      obtain ⟨h1, hb1, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp x1.2)
      obtain ⟨h2, hb2, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp x2.2)
      have hm1 := h1.isMaximal hb1; have hm2 := h2.isMaximal hb2
      dsimp only [Function.onFun]
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      exact hne (Subtype.ext ((hm1.eq_of_le hnt le_sup_left).trans (hm2.eq_of_le hnt le_sup_right).symm))
    obtain ⟨α, hα_crt⟩ := Ideal.exists_forall_sub_mem_ideal hpair
      (fun x : S_q => if x.1 = 𝔮₀ then α_g else 1)
    have hα_cop : IsCoprime (span {α}) (span {(q : CycR l)}) := by
      have hprod_S : S_q.val.prod = ∏ 𝔮 ∈ S_q, 𝔮 := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [← Ideal.prod_normalizedFactors_eq_self hq_bot,
        show (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})) = S_q.val from
          (Multiset.toFinset_val (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})) ▸ hnodup.dedup).symm,
        hprod_S]
      refine IsCoprime.prod_right fun 𝔮 h𝔮 => ?_
      obtain ⟨hpr, hbot, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp h𝔮)
      have hm := hpr.isMaximal hbot
      have hnot_mem : α ∉ 𝔮 := by
        have hsub := hα_crt ⟨𝔮, h𝔮⟩
        by_cases h0 : 𝔮 = 𝔮₀
        · subst h0; simp only [↓reduceIte] at hsub
          intro hα0
          have h1 : Ideal.Quotient.mk 𝔮 α_g = 0 := by
            rw [← Ideal.Quotient.eq.mpr hsub, Ideal.Quotient.eq_zero_iff_mem.mpr hα0]
          rw [hα_g] at h1; exact g.ne_zero h1
        · simp only [h0, ↓reduceIte] at hsub
          intro hα0
          have h1 : (1 : CycR l) ∈ 𝔮 := by
            have : (1 : CycR l) = α - (α - 1) := by ring
            rw [this]; exact 𝔮.sub_mem hα0 hsub
          exact hpr.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 h1 isUnit_one)
      rw [Ideal.isCoprime_iff_sup_eq]
      by_contra hnt
      have heq := hm.eq_of_le hnt le_sup_right
      exact hnot_mem (heq ▸ Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton _)))
    have hα_u : IsUnit (Ideal.Quotient.mk (span {(q : CycR l)}) α) :=
      (isCoprime_span_iff_isUnit_mk l).mp hα_cop
    refine ⟨hα_u.unit, ?_⟩
    have hψ_val : (ψ hα_u.unit : CycR l) = powResIdeal α (span {(q : CycR l)}) :=
      hψ_apply hα_u.unit α (by simp)
    rw [hψ_val]
    -- Compute `powResIdeal α (span {q}) = powResSymb α 𝔮₀ ≠ 1`!
    have hprod_eq : powResIdeal α (span {(q : CycR l)}) = powResSymb α 𝔮₀ := by
      unfold powResIdeal
      have hfac_val : UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)}) = S_q.val :=
        (Multiset.toFinset_val (UniqueFactorizationMonoid.normalizedFactors (span {(q : CycR l)})) ▸ hnodup.dedup).symm
      rw [hfac_val]
      change ∏ 𝔮 ∈ S_q, powResSymb α 𝔮 = powResSymb α 𝔮₀
      refine Finset.prod_eq_single 𝔮₀ (fun 𝔮 h𝔮 hne => ?_) (fun hnot => absurd (Multiset.mem_toFinset.mpr h𝔮₀_mem) hnot)
      obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp h𝔮)
      have : 𝔮.IsPrime := hpr
      have hlam𝔮 : lamR l ∉ 𝔮 := fun hm =>
        hpr.ne_top (eq_top_iff.mpr <| by rw [← hlam_cop.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle)
      have hsub := hα_crt ⟨𝔮, h𝔮⟩
      simp only [hne, ↓reduceIte] at hsub
      have h1_not : (1 : CycR l) ∉ 𝔮 := fun hm => hpr.ne_top (Ideal.eq_top_of_isUnit_mem 𝔮 hm isUnit_one)
      have hα_not : α ∉ 𝔮 := fun hm => h1_not (by
        have : (1 : CycR l) = α - (α - 1) := by ring
        rw [this]; exact 𝔮.sub_mem hm hsub)
      rw [powResSymb_congr hbot hlam𝔮 hα_not hsub, powResSymb_one hbot hlam𝔮]
    rw [hprod_eq]
    have hlam0 : lamR l ∉ 𝔮₀ := fun hm =>
      hpr0.ne_top (eq_top_iff.mpr <| by rw [← hlam_cop.sup_eq]; exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hm) hle0)
    have hsub0 := hα_crt ⟨𝔮₀, Multiset.mem_toFinset.mpr h𝔮₀_mem⟩
    simp only [↓reduceIte] at hsub0
    have hα0_not : α ∉ 𝔮₀ := fun hm => g.ne_zero (by
      rw [← hα_g, ← Ideal.Quotient.eq.mpr hsub0, Ideal.Quotient.eq_zero_iff_mem.mpr hm])
    intro h1
    obtain ⟨y, hy⟩ := (powResSymb_eq_one_iff_isPow hbot0 hlam0 hα0_not).mp h1
    rw [Ideal.Quotient.eq.mpr hsub0, hα_g] at hy
    have hy0 : y ≠ 0 := fun h0 => by rw [h0, zero_pow hl.out.ne_zero] at hy; exact g.ne_zero hy.symm
    let uy : (CycR l ⧸ 𝔮₀)ˣ := Units.mk0 y hy0
    have huy_pow : uy ^ l = g := Units.ext (by simpa [uy] using hy)
    -- Contradicts `g` generating `(R ⧸ 𝔮₀)ˣ` whose order is divisible by `l`!
    obtain ⟨m, hm⟩ : ∃ m : ℕ, g ^ m = uy := by
      obtain ⟨z, hz⟩ := hg uy; dsimp only at hz
      have hpos : 0 < orderOf g := orderOf_pos g
      refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hpos.ne')),
        zpow_mod_orderOf, hz]
    have hgm : g ^ (m * l) = g := by rw [pow_mul, hm, huy_pow]
    have hord_g : orderOf g = Ideal.absNorm 𝔮₀ - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
        ← Nat.card_eq_fintype_card, absNorm_eq_card_quotient]
    have hdvd_ml : (Ideal.absNorm 𝔮₀ - 1) ∣ (m * l - 1) := by
      have hm1 : 1 ≤ m * l := by
        by_contra h0; push Not at h0
        have : m * l = 0 := by omega
        rw [this, pow_zero] at hgm
        have : orderOf g = 1 := by rw [← hgm]; simp
        rw [hord_g] at this
        have hld := dvd_absNorm_sub_one hbot0 hlam0
        rw [this] at hld
        exact absurd (Nat.le_of_dvd zero_lt_one hld) (by have := hl.out.one_lt; omega)
      have hpow1 : g ^ (m * l - 1) = 1 := by
        apply mul_right_cancel (b := g)
        rw [← pow_succ, Nat.sub_add_cancel hm1, one_mul, hgm]
      exact hord_g ▸ orderOf_dvd_of_pow_eq_one hpow1
    have hl_dvd_1 : l ∣ (m * l - 1) := (dvd_absNorm_sub_one hbot0 hlam0).trans hdvd_ml
    have h1 : l ∣ 1 := by
      have hm1 : 1 ≤ m * l := by
        by_contra h0; push Not at h0
        have : m * l = 0 := by omega
        rw [this, pow_zero] at hgm
        have hord1 : orderOf g = 1 := by rw [← hgm]; simp
        rw [hord_g] at hord1
        exact absurd (Nat.le_of_dvd zero_lt_one (hord1 ▸ dvd_absNorm_sub_one hbot0 hlam0))
          (by have := hl.out.one_lt; omega)
      have hsub := Nat.dvd_sub (dvd_mul_left l m) hl_dvd_1
      rwa [Nat.sub_sub_self hm1] at hsub
    exact hl.out.not_dvd_one h1
  -- The image `ψ.range` is a subgroup of `μ_l` (card `l`) containing a non-identity element, so `Nat.card ψ.range = l`!
  let uζ : (CycR l)ˣ := ((zetaR_spec l).isUnit hl.out.ne_zero).unit
  have hrange_sub : ψ.range ≤ Subgroup.zpowers uζ := by
    rintro _ ⟨u, rfl⟩
    have hpowl : (ψ u : CycR l) ^ l = 1 := powResIdeal_pow_l _ _
    have hpowK : (((ψ u : CycR l) : CycK l)) ^ l = 1 := by
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_pow, hpowl, map_one]
    obtain ⟨k, _, hkeq⟩ := (zetaK_spec l).eq_pow_of_pow_eq_one hpowK
    refine ⟨(k : ℤ), Units.ext ?_⟩
    dsimp only
    rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    apply RingOfIntegers.ext
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap,
      map_pow, show algebraMap (CycR l) (CycK l) (zetaR l) = zetaK l from (zetaK_spec l).coe_toInteger]
    exact hkeq
  have hord_uζ : orderOf uζ = l := by
    rw [← orderOf_units, IsUnit.unit_spec]; exact (zetaR_spec l).eq_orderOf.symm
  have hcard_zpow : Nat.card (Subgroup.zpowers uζ) = l := by
    rw [Nat.card_zpowers, hord_uζ]
  have hrange_eq : ψ.range = Subgroup.zpowers uζ := by
    have hdvd := Subgroup.card_dvd_of_le hrange_sub
    rw [hcard_zpow] at hdvd
    rcases hl.out.eq_one_or_self_of_dvd _ hdvd with h1 | hl_eq
    · exfalso
      obtain ⟨u, hu⟩ := hψ_nontriv
      have : ψ u = 1 := by
        have hsub_sing : Subsingleton ψ.range := (Nat.card_eq_one_iff_unique.mp h1).1
        have := hsub_sing.elim ⟨ψ u, ⟨u, rfl⟩⟩ ⟨1, ψ.range.one_mem⟩
        exact congrArg Subtype.val this
      exact hu (by rw [this, Units.val_one])
    · have : Finite (Subgroup.zpowers uζ) := Nat.finite_of_card_ne_zero (by rw [hcard_zpow]; exact hl.out.ne_zero)
      exact Subgroup.eq_of_le_of_card_ge hrange_sub (by rw [hl_eq, hcard_zpow])
  -- Hence `w` is in `ψ.range` and `Fintype.card {u : Aˣ // (ψ u : CycR l) = w} = Fintype.card Aˣ / l`!
  obtain ⟨k, rfl⟩ := hw
  let uw : (CycR l)ˣ := uζ ^ k
  have huw_val : (uw : CycR l) = zetaR l ^ k := by simp [uw, uζ]
  have huw_mem : uw ∈ ψ.range := by rw [hrange_eq]; exact ⟨(k : ℤ), by simp [uw]⟩
  obtain ⟨u₀, hu₀⟩ := huw_mem
  have hfiber_card : Fintype.card {u : Aˣ // ψ u = uw} = Fintype.card ψ.ker := by
    refine Fintype.card_congr ?_
    exact
      { toFun := fun x => ⟨u₀⁻¹ * x.1, by simp [MonoidHom.mem_ker, x.2, hu₀]⟩
        invFun := fun y => ⟨u₀ * y.1, by simp [hu₀, MonoidHom.mem_ker.mp y.2]⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
  have hlag : Fintype.card Aˣ = Fintype.card ψ.ker * l := by
    have h1 := Subgroup.card_mul_index ψ.ker
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hidx : ψ.ker.index = Nat.card ψ.range := by
      rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv]
    rw [hidx, hrange_eq, hcard_zpow] at h1
    exact h1.symm
  -- Connect `(Fintype.piFinset _ \ forbiddenPowRes l q w).card` to `Fintype.card {u : Aˣ // ψ u = uw}`!
  let Box := Fintype.piFinset (fun _ : Fin (l - 1) => range q)
  have hBox_card : Box.card = q ^ (l - 1) := by simp [Box]
  have hcompl_card : q ^ (l - 1) - (forbiddenPowRes l q (zetaR l ^ k)).card = Fintype.card {u : Aˣ // ψ u = uw} := by
    have hsub : forbiddenPowRes l q (zetaR l ^ k) ⊆ Box := filter_subset _ _
    rw [← hBox_card, ← Finset.card_sdiff_of_subset hsub]
    have hsdiff_eq : Box \ forbiddenPowRes l q (zetaR l ^ k) =
        Box.filter fun v => IsCoprime (span {(coordR l).symm (fun i => (v i : ℤ))}) (span {(q : CycR l)}) ∧
          powResIdeal ((coordR l).symm (fun i => (v i : ℤ))) (span {(q : CycR l)}) = zetaR l ^ k := by
      ext v; simp only [Finset.mem_sdiff, forbiddenPowRes, mem_filter, Box]; tauto
    rw [hsdiff_eq, ← Fintype.card_coe]
    let bij := Equiv.ofBijective _ (mod_box_bijective l hq.pos)
    refine Fintype.card_congr ?_
    refine
      { toFun := fun v =>
          let hv := mem_filter.mp v.2
          let hu : IsUnit (bij ⟨v.1, hv.1⟩) := (isCoprime_span_iff_isUnit_mk l).mp hv.2.1
          ⟨hu.unit, Units.ext ?_⟩
        invFun := fun u =>
          let v := bij.symm u.1.val
          ⟨v.1, mem_filter.mpr ⟨v.2, ?_, ?_⟩⟩
        left_inv := fun v => by
          apply Subtype.ext
          change (bij.symm (bij ⟨v.1, (mem_filter.mp v.2).1⟩)).1 = v.1
          exact congrArg Subtype.val (bij.symm_apply_apply ⟨v.1, (mem_filter.mp v.2).1⟩)
        right_inv := fun u => by
          apply Subtype.ext; apply Units.ext
          change bij (bij.symm u.1.val) = u.1.val
          exact bij.apply_symm_apply u.1.val }
    · rw [huw_val, hψ_apply hu.unit ((coordR l).symm (fun i => (v.1 i : ℤ))) (by simp [bij]), hv.2.2]
    · rw [isCoprime_span_iff_isUnit_mk]
      have hmk : Ideal.Quotient.mk (span {(q : CycR l)}) ((coordR l).symm (fun i => (v.1 i : ℤ))) = u.1.val :=
        bij.apply_symm_apply u.1.val
      rw [hmk]; exact u.1.isUnit
    · have hmk : Ideal.Quotient.mk (span {(q : CycR l)}) ((coordR l).symm (fun i => (v.1 i : ℤ))) = u.1.val :=
        bij.apply_symm_apply u.1.val
      have hu2 := congrArg Units.val u.2
      rw [huw_val] at hu2
      rw [← hu2, hψ_apply u.1 _ hmk]
  have hker_pos : 0 < Fintype.card ψ.ker := Fintype.card_pos
  have hA_ge : Fintype.card Aˣ ≤ q ^ (l - 1) := by
    rw [← hcard_A]; exact Fintype.card_le_of_injective Units.val (fun _ _ h => Units.ext h)
  constructor
  · omega
  · rw [hcompl_card, hfiber_card, mul_comm, ← hlag]; exact hA_ge

/-- For prime `r ≡ 1 (mod l)`, `(r^d - |forbiddenSplit l r|) = (r - 1)^d`. -/
theorem forbiddenSplit_card_compl {r : ℕ} (hr : r.Prime) (hr_mod : r % l = 1) :
    r ^ (l - 1) - (forbiddenSplit l r).card = (r - 1) ^ (l - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have hrl : r ≠ l := fun h => by rw [h, Nat.mod_self] at hr_mod; exact zero_ne_one hr_mod
  have hr_bot : span {(r : CycR l)} ≠ ⊥ := by simp [hr.ne_zero]
  let A := CycR l ⧸ span {(r : CycR l)}
  have : Finite A := Ring.HasFiniteQuotients.finiteQuotient hr_bot
  let : Fintype A := Fintype.ofFinite A
  -- Connect `r^d - |forbiddenSplit l r|` to `Fintype.card Aˣ`
  let Box := Fintype.piFinset (fun _ : Fin (l - 1) => range r)
  have hBox_card : Box.card = r ^ (l - 1) := by simp [Box]
  have hcompl_eq : r ^ (l - 1) - (forbiddenSplit l r).card = Fintype.card Aˣ := by
    have hsub : forbiddenSplit l r ⊆ Box := filter_subset _ _
    rw [← hBox_card, ← Finset.card_sdiff_of_subset hsub]
    have hsdiff : Box \ forbiddenSplit l r =
        Box.filter fun v => IsCoprime (span {(coordR l).symm (fun i => (v i : ℤ))}) (span {(r : CycR l)}) := by
      ext v; simp only [Finset.mem_sdiff, forbiddenSplit, mem_filter, Box]; tauto
    rw [hsdiff, ← Fintype.card_coe]
    let bij := Equiv.ofBijective _ (mod_box_bijective l hr.pos)
    refine Fintype.card_congr ?_
    exact
      { toFun := fun v => ((isCoprime_span_iff_isUnit_mk l).mp (mem_filter.mp v.2).2).unit
        invFun := fun u =>
          let v := bij.symm u.val
          ⟨v.1, mem_filter.mpr ⟨v.2, (isCoprime_span_iff_isUnit_mk l).mpr (by
            have h := bij.apply_symm_apply u.val; dsimp [bij] at h; rw [h]; exact u.isUnit)⟩⟩
        left_inv := fun v => by
          apply Subtype.ext
          change (bij.symm (bij ⟨v.1, (mem_filter.mp v.2).1⟩)).1 = v.1
          exact congrArg Subtype.val (bij.symm_apply_apply ⟨v.1, (mem_filter.mp v.2).1⟩)
        right_inv := fun u => by
          apply Units.ext
          change bij (bij.symm u.val) = u.val
          exact bij.apply_symm_apply u.val }
  rw [hcompl_eq]
  -- By CRT, `A ≃+* (∀ 𝔯 ∈ S_r, R ⧸ 𝔯)`, where each `𝔯` has `inertiaDeg = 1`, `ramificationIdx = 1`, `|S_r| = l - 1`!
  let fac := UniqueFactorizationMonoid.normalizedFactors (span {(r : CycR l)})
  have hper : ∀ 𝔯 ∈ fac, Ideal.absNorm 𝔯 = r ∧ Multiset.count 𝔯 fac = 1 := by
    intro 𝔯 h𝔯
    obtain ⟨hpr, hbot, hle⟩ := mem_normalizedFactors_prime h𝔯
    have : 𝔯.IsPrime := hpr; have : 𝔯.IsMaximal := hpr.isMaximal hbot
    have : 𝔯.LiesOver (Ideal.span {(r : ℤ)}) := by
      rw [Ideal.liesOver_iff]
      refine (Int.ideal_span_isMaximal_of_prime r).eq_of_le (hpr.comap _).ne_top ?_
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
      exact hle (Ideal.subset_span (Set.mem_singleton _))
    have hndvd : ¬ r ∣ l := fun hd => hrl ((Nat.prime_dvd_prime_iff_eq hr hl.out).mp hd)
    have hord1 : orderOf (r : ZMod l) = 1 := by
      rw [orderOf_eq_one_iff]
      have hmod : r ≡ 1 [MOD l] := by rw [Nat.ModEq, hr_mod, Nat.mod_eq_of_lt hl.out.one_lt]
      simpa using (ZMod.natCast_eq_natCast_iff r 1 l).mpr hmod
    have hdeg : Ideal.inertiaDeg 𝔯 ℤ = 1 := by
      rw [IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd r (CycK l) 𝔯 hndvd, hord1]
    have hram : Ideal.ramificationIdx 𝔯 ℤ = 1 :=
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd r (CycK l) 𝔯 hndvd
    have hN : Ideal.absNorm 𝔯 = r := by rw [← Ideal.pow_inertiaDeg r 𝔯, hdeg, pow_one]
    have hcnt : Multiset.count 𝔯 fac = 1 := by
      have hmap_r : Ideal.map (algebraMap ℤ (CycR l)) (Ideal.span {(r : ℤ)}) = span {(r : CycR l)} := by
        rw [Ideal.map_span, Set.image_singleton, algebraMap_int_eq, map_natCast]
      have hmult := IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(r : ℤ)}) 𝔯 (by rwa [hmap_r])
      rw [hram, hmap_r] at hmult
      have hcnt_eq := UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
        (Ideal.prime_of_isPrime hbot hpr).irreducible hr_bot
      have hnorm_𝔯 : normalize 𝔯 = 𝔯 := by simp
      rw [hnorm_𝔯, ← hmult] at hcnt_eq
      exact hcnt_eq.symm
    exact ⟨hN, hcnt⟩
  have hnodup : fac.Nodup := Multiset.nodup_iff_count_le_one.mpr fun 𝔯 => by
    by_cases hm : 𝔯 ∈ fac
    · rw [(hper 𝔯 hm).2]
    · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le 1
  let S_r := fac.toFinset
  have hSr_card : S_r.card = l - 1 := by
    have habs : Ideal.absNorm (span {(r : CycR l)}) = r ^ (l - 1) := by
      rw [Ideal.absNorm_span_natCast, (zetaK_spec l).integralPowerBasis.finrank, integralPowerBasis_dim_eq l]
    have habs2 : Ideal.absNorm (span {(r : CycR l)}) = r ^ S_r.card := by
      have hprod_S : S_r.val.prod = ∏ 𝔯 ∈ S_r, 𝔯 := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [← Ideal.prod_normalizedFactors_eq_self hr_bot]
      change Ideal.absNorm fac.prod = r ^ S_r.card
      rw [show fac = S_r.val from (Multiset.toFinset_val fac ▸ hnodup.dedup).symm, hprod_S,
        map_prod, prod_congr rfl fun 𝔯 h𝔯 => (hper 𝔯 (Multiset.mem_toFinset.mp h𝔯)).1, prod_const]
    rw [habs] at habs2
    exact (Nat.pow_right_injective hr.one_lt habs2).symm
  have hpair : Pairwise (Function.onFun IsCoprime (fun x : S_r => x.1)) := by
    intro x1 x2 hne
    obtain ⟨h1, hb1, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp x1.2)
    obtain ⟨h2, hb2, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp x2.2)
    have hm1 := h1.isMaximal hb1; have hm2 := h2.isMaximal hb2
    dsimp only [Function.onFun]
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    exact hne (Subtype.ext ((hm1.eq_of_le hnt le_sup_left).trans (hm2.eq_of_le hnt le_sup_right).symm))
  have hinf_eq : (⨅ x : S_r, x.1) = span {(r : CycR l)} := by
    have hprod_S : S_r.val.prod = ∏ 𝔯 ∈ S_r, 𝔯 := by
      rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
    rw [← Ideal.prod_normalizedFactors_eq_self hr_bot]
    change (⨅ x : S_r, x.1) = fac.prod
    rw [show fac = S_r.val from (Multiset.toFinset_val fac ▸ hnodup.dedup).symm, hprod_S,
      ← Finset.prod_attach S_r (fun 𝔯 => 𝔯)]
    have hinf_prod : (⨅ x ∈ (univ : Finset S_r), x.1) = ∏ x ∈ (univ : Finset S_r), x.1 :=
      (Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun x _ y _ hne => hpair hne)).symm
    simpa [iInf_subtype'] using hinf_prod
  let crt : A ≃+* (∀ x : S_r, CycR l ⧸ x.1) :=
    (Ideal.quotEquivOfEq hinf_eq.symm).trans (Ideal.quotientInfRingEquivPiQuotient (fun x : S_r => x.1) hpair)
  have hu_equiv : Aˣ ≃ (∀ x : S_r, (CycR l ⧸ x.1)ˣ) :=
    (Units.mapEquiv crt.toMulEquiv).toEquiv.trans MulEquiv.piUnits.toEquiv
  have hcard_each : ∀ x : S_r, Nat.card (CycR l ⧸ x.1)ˣ = r - 1 := fun x => by
    obtain ⟨hpr, hbot, _⟩ := mem_normalizedFactors_prime (Multiset.mem_toFinset.mp x.2)
    have : x.1.IsMaximal := hpr.isMaximal hbot
    let : Field (CycR l ⧸ x.1) := Ideal.Quotient.field x.1
    have : Finite (CycR l ⧸ x.1) := Ring.HasFiniteQuotients.finiteQuotient hbot
    let : Fintype (CycR l ⧸ x.1) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card,
      ← absNorm_eq_card_quotient, (hper x.1 (Multiset.mem_toFinset.mp x.2)).1]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr hu_equiv, Nat.card_pi,
    prod_congr rfl fun x _ => hcard_each x, prod_const, card_univ, Fintype.card_coe, hSr_card]

end LocalSieveDensities

end Erdos980Box

/-
# Proof of Elliott's Tail Estimate for Prime Exponents (`Erdos980.erdos_980.R1.H2`)

Combines:
- `M1`: reduction of `H2` to `SievePatternBound l`.
- `M2`: `d`-dimensional Montgomery arithmetic large sieve (`arith_large_sieve_nd`).
- `M3`: Rankin-truncated squarefree sieve-sum lower bound (`rankin_sieve_sum_lower`).
- `M4`: Cyclotomic arithmetic, Stickelberger elements, and Eisenstein reciprocity (`eisenstein_reciprocity_deg1`).
- `M5`: Degree-1 ideal class representatives, fundamental cone box bounds, and local sieve densities.
-/

namespace Erdos980Main

open Ideal NumberField RingOfIntegers Finset Filter Asymptotics
open Erdos980 Erdos980H2 Erdos980LS Erdos980Mertens Erdos980Eisenstein Erdos980Box
open scoped BigOperators Classical nonZeroDivisors Topology

section SharedSieveHelpers

/-- Product expansion `∏ q ∈ S, (1 + f q) = ∑ T ∈ S.powerset, ∏ q ∈ T, f q`. -/
private lemma prod_one_add_eq_powerset (S : Finset ℕ) (f : ℕ → ℝ) :
    ∏ q ∈ S, (1 + f q) = ∑ T ∈ S.powerset, ∏ q ∈ T, f q := by
  have h : ∏ q ∈ S, (1 + f q) = ∏ q ∈ S, (f q + 1) := prod_congr rfl fun _ _ => add_comm _ _
  rw [h, Finset.prod_add f (fun _ => (1 : ℝ)) S]
  refine sum_congr rfl fun T _ => by simp

/-- Splitting the squarefree large-sieve denominator into the product over `S`
    (prescribed primes) times the Rankin sum over squarefree `m ≤ Z` built from
    primes `r ≡ 1 (mod l)` outside `Bad` (with `S ⊆ Bad` and `(∏ S) * Z ≤ Q`). -/
lemma sieve_sum_split_of_prod {d l Q Z : ℕ} (_hZ : 1 ≤ Z)
    (Ω : ℕ → Finset (Fin d → ℕ))
    (hΩ : ∀ p, p.Prime → Ω p ⊆ Fintype.piFinset (fun _ : Fin d => range p))
    (S Bad : Finset ℕ) (hS_pr : ∀ q ∈ S, q.Prime) (hS_sub : S ⊆ Bad)
    (hMZ : (∏ q ∈ S, q) * Z ≤ Q)
    (hsplit_lb : ∀ r : ℕ, r.Prime → r % l = 1 → r ∉ Bad → r ≤ Z →
      (((l - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ hfacND d Ω r) :
    (∏ q ∈ S, (1 + hfacND d Ω q)) *
      (∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad),
        ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
    ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p := by
  let Sm := (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad)
  have hprod_S_pos : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS_pr q hq).pos
  have hstep1 :
      (∏ q ∈ S, (1 + hfacND d Ω q)) *
        (∑ m ∈ Sm, ∏ r ∈ m.primeFactors, (((l - 1 : ℕ) : ℝ) / (r : ℝ))) ≤
      (∏ q ∈ S, (1 + hfacND d Ω q)) *
        (∑ m ∈ Sm, ∏ r ∈ m.primeFactors, hfacND d Ω r) := by
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun q hq => by
      linarith [hfacND_nonneg Ω q (hΩ q (hS_pr q hq))])
    refine sum_le_sum fun m hm => prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
    obtain ⟨hmIcc, _, hmpf⟩ := mem_filter.mp hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hmIcc).1
    have hmZ : m ≤ Z := (mem_Icc.mp hmIcc).2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_le : r ≤ Z := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)).trans hmZ
    exact hsplit_lb r hr_pr (hmpf r hr).1 (hmpf r hr).2 hr_le
  refine hstep1.trans ?_
  rw [prod_one_add_eq_powerset, sum_mul_sum]
  let φ : Finset ℕ × ℕ → ℕ := fun x => (∏ q ∈ x.1, q) * x.2
  have hpf_T : ∀ T ∈ S.powerset, (∏ q ∈ T, q).primeFactors = T ∧ Squarefree (∏ q ∈ T, q) ∧ 0 < ∏ q ∈ T, q := by
    intro T hT
    have hTS : T ⊆ S := mem_powerset.mp hT
    have hTpr : ∀ q ∈ T, q.Prime := fun q hq => hS_pr q (hTS hq)
    have hpos : 0 < ∏ q ∈ T, q := prod_pos fun q hq => (hTpr q hq).pos
    have hpf : (∏ q ∈ T, q).primeFactors = T := by
      ext r
      rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
      constructor
      · rintro ⟨hr, hdvd⟩
        obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hdvd
        exact (Nat.prime_dvd_prime_iff_eq hr (hTpr q hqT)).mp hrq ▸ hqT
      · intro hrT; exact ⟨hTpr r hrT, dvd_prod_of_mem id hrT⟩
    have hsq : Squarefree (∏ q ∈ T, q) := by
      clear hT hTS hpos hpf
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [prod_insert ha]
        have hapr : a.Prime := hTpr a (mem_insert_self a s)
        have hcop : Nat.Coprime a (∏ q ∈ s, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hqpr := hTpr q (mem_insert_of_mem hq)
          exact (Nat.coprime_primes hapr hqpr).mpr (fun heq => ha (heq ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨hapr.squarefree,
          ih (fun b hb => hTpr b (mem_insert_of_mem hb))⟩
    exact ⟨hpf, hsq, hpos⟩
  have hcop_pair : ∀ x ∈ S.powerset ×ˢ Sm,
      Nat.Coprime (∏ q ∈ x.1, q) x.2 ∧ Disjoint x.1 x.2.primeFactors := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    have hTS : T ⊆ S := mem_powerset.mp hT
    have hdisj : Disjoint T m.primeFactors := by
      rw [Finset.disjoint_left]
      intro r hrT hrm
      exact ((mem_filter.mp hm).2.2 r hrm).2 (hS_sub (hTS hrT))
    have hcop : Nat.Coprime (∏ q ∈ T, q) m := by
      refine Nat.Coprime.prod_left fun q hqT => ?_
      have hqpr := hS_pr q (hTS hqT)
      rw [hqpr.coprime_iff_not_dvd]
      intro hdvd
      have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
      exact Finset.disjoint_left.mp hdisj hqT (Nat.mem_primeFactors.mpr ⟨hqpr, hdvd, hm0⟩)
    exact ⟨hcop, hdisj⟩
  have hmap : ∀ x ∈ S.powerset ×ˢ Sm, φ x ∈ (Icc 1 Q).filter Squarefree := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    obtain ⟨_, hsqT, hposT⟩ := hpf_T T hT
    obtain ⟨hmIcc, hsqm, _⟩ := mem_filter.mp hm
    obtain ⟨hcop, _⟩ := hcop_pair (T, m) hx
    have hT_le : ∏ q ∈ T, q ≤ ∏ q ∈ S, q := by
      have hTS : T ⊆ S := mem_powerset.mp hT
      rw [← Finset.prod_sdiff hTS]
      exact Nat.le_mul_of_pos_left _ (prod_pos fun q hq => (hS_pr q (mem_sdiff.mp hq).1).pos)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, (Nat.squarefree_mul hcop).mpr ⟨hsqT, hsqm⟩⟩
    · exact Nat.mul_pos hposT (by have := (mem_Icc.mp hmIcc).1; omega)
    · exact (Nat.mul_le_mul hT_le (mem_Icc.mp hmIcc).2).trans hMZ
  have hpf_phi : ∀ x ∈ S.powerset ×ˢ Sm, (φ x).primeFactors = x.1 ∪ x.2.primeFactors := by
    rintro ⟨T, m⟩ hx
    obtain ⟨hT, hm⟩ := mem_product.mp hx
    obtain ⟨hpfT, _, hposT⟩ := hpf_T T hT
    have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
    dsimp [φ]
    rw [Nat.primeFactors_mul hposT.ne' hm0, hpfT]
  have hinj : Set.InjOn φ ((S.powerset ×ˢ Sm : Finset _) : Set _) := by
    rintro ⟨T1, m1⟩ hx1 ⟨T2, m2⟩ hx2 heq
    have hx1' : (T1, m1) ∈ S.powerset ×ˢ Sm := hx1
    have hx2' : (T2, m2) ∈ S.powerset ×ˢ Sm := hx2
    have hT1_eq : (φ (T1, m1)).primeFactors ∩ S = T1 := by
      rw [hpf_phi _ hx1', Finset.union_inter_distrib_right]
      have h1 : T1 ∩ S = T1 := Finset.inter_eq_left.mpr (mem_powerset.mp (mem_product.mp hx1').1)
      have h2 : m1.primeFactors ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨hrm, hrS⟩ := mem_inter.mp hr
        exact ((mem_filter.mp (mem_product.mp hx1').2).2.2 r hrm).2 (hS_sub hrS)
      rw [h1, h2, union_empty]
    have hT2_eq : (φ (T2, m2)).primeFactors ∩ S = T2 := by
      rw [hpf_phi _ hx2', Finset.union_inter_distrib_right]
      have h1 : T2 ∩ S = T2 := Finset.inter_eq_left.mpr (mem_powerset.mp (mem_product.mp hx2').1)
      have h2 : m2.primeFactors ∩ S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro r hr
        obtain ⟨hrm, hrS⟩ := mem_inter.mp hr
        exact ((mem_filter.mp (mem_product.mp hx2').2).2.2 r hrm).2 (hS_sub hrS)
      rw [h1, h2, union_empty]
    have hTeq : T1 = T2 := by rw [← hT1_eq, ← hT2_eq, heq]
    subst hTeq
    have hposT := (hpf_T T1 (mem_product.mp hx1').1).2.2
    exact Prod.ext rfl (mul_left_cancel₀ hposT.ne' heq)
  have hval : ∀ x ∈ S.powerset ×ˢ Sm,
      (∏ q ∈ x.1, hfacND d Ω q) * (∏ r ∈ x.2.primeFactors, hfacND d Ω r) =
        ∏ p ∈ (φ x).primeFactors, hfacND d Ω p := fun x hx => by
    rw [hpf_phi x hx, Finset.prod_union (hcop_pair x hx).2]
  rw [← Finset.sum_product']
  calc ∑ x ∈ S.powerset ×ˢ Sm, (∏ q ∈ x.1, hfacND d Ω q) * (∏ r ∈ x.2.primeFactors, hfacND d Ω r)
      = ∑ x ∈ S.powerset ×ˢ Sm, ∏ p ∈ (φ x).primeFactors, hfacND d Ω p := sum_congr rfl hval
    _ = ∑ q ∈ (S.powerset ×ˢ Sm).image φ, ∏ p ∈ q.primeFactors, hfacND d Ω p :=
        (Finset.sum_image (f := fun q : ℕ => ∏ p ∈ q.primeFactors, hfacND d Ω p) hinj).symm
    _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmap) fun q _ _ =>
          prod_nonneg fun p hp => hfacND_nonneg Ω p (hΩ p (Nat.prime_of_mem_primeFactors hp))

/-- Asymptotic primorial and parameter bounds for `Q = ⌊x^(1/(2d))⌋` and `2^j ≤ (log x)^10`. -/
lemma primorial_params_eventually (d : ℕ) (hd : 1 ≤ d) :
    ∀ᶠ x : ℝ in atTop,
      100 ≤ x ∧
      1 ≤ ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ ∧
      (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x / x) ≤ 1 / (Real.log x) ^ 10 ∧
      ∀ (j : ℕ), (2 : ℝ) ^ j ≤ (Real.log x) ^ 10 →
        ∀ S : Finset ℕ, S ⊆ (range j).image (Nat.nth Nat.Prime) →
          let Q := ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊
          let M := ∏ q ∈ S, q
          let Z := Q / M
          10 ≤ Z ∧
          (1 / (5 * (d : ℝ))) * Real.log x ≤ Real.log (Z : ℝ) ∧
          (∀ q ∈ S, q < Q) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp nth_prime_le_sq_eventually
  let C₁ : ℕ := max (Nat.nth Nat.Prime J₁) 1
  have hnth_le : ∀ i : ℕ, Nat.nth Nat.Prime i ≤ C₁ * (i + 1) ^ 2 := fun i => by
    by_cases hi : J₁ ≤ i
    · calc Nat.nth Nat.Prime i ≤ i ^ 2 := hJ₁ i hi
        _ ≤ 1 * (i + 1) ^ 2 := by nlinarith
        _ ≤ C₁ * (i + 1) ^ 2 := Nat.mul_le_mul_right _ (le_max_right _ _)
    · push Not at hi
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hi.le
      calc Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime J₁ := hmono
        _ ≤ C₁ := le_max_left _ _
        _ = C₁ * 1 := (mul_one _).symm
        _ ≤ C₁ * (i + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  -- Key little-o limits as `x → ∞`
  have hlog11 : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ 11 ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 22)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hnn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hx
    calc (Real.log x) ^ 11 ≤ (x ^ ((1 : ℝ) / 22)) ^ 11 := pow_le_pow_left₀ hnn hx 11
      _ = x ^ ((1 : ℝ) / 22 * 11) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ = x ^ ((1 : ℝ) / 2) := by norm_num
  have hlog_small : ∀ᶠ x : ℝ in atTop,
      20 * Real.log (Real.log x) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ≤
        (1 / (4 * (d : ℝ))) * Real.log x := by
    let K_c : ℝ := 20 * ((C₁ : ℝ) * 441 + 2)
    have hKc_pos : 0 < K_c := by dsimp [K_c]; positivity
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (show 0 < 1 / Real.sqrt (4 * (d : ℝ) * K_c) by positivity)
    have hcomp := Real.tendsto_log_atTop.eventually h1
    have h2 := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 2))
    filter_upwards [hcomp, h2] with x hx1 hx2
    set L : ℝ := Real.log x
    have hL_ge : Real.exp 2 ≤ L := hx2
    have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 2) hL_ge
    have hLL_ge2 : 2 ≤ Real.log L := by
      have := Real.log_le_log (Real.exp_pos 2) hL_ge; rwa [Real.log_exp] at this
    have hLL_pos : 0 < Real.log L := by linarith
    have hLL_le : Real.log L ≤ (1 / Real.sqrt (4 * (d : ℝ) * K_c)) * L ^ ((1 : ℝ) / 2) := by
      simpa [L, Real.norm_of_nonneg hLL_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)] using hx1
    have hLL_sq : (Real.log L) ^ 2 ≤ (1 / (4 * (d : ℝ) * K_c)) * L := by
      have hsq := pow_le_pow_left₀ hLL_pos.le hLL_le 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)] at hsq
      have hL_sq : (L ^ ((1 : ℝ) / 2)) ^ 2 = L := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; norm_num
      rwa [hL_sq] at hsq
    have hC1_ge1 : (1 : ℝ) ≤ C₁ := by exact_mod_cast le_max_right (Nat.nth Nat.Prime J₁) 1
    have hlog_arg : Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2) ≤ ((C₁ : ℝ) * 441 + 2) * Real.log L := by
      have harg_le : (C₁ : ℝ) * (20 * Real.log L + 1) ^ 2 ≤ ((C₁ : ℝ) * 441) * (Real.log L) ^ 2 := by
        have h1' : 20 * Real.log L + 1 ≤ 21 * Real.log L := by linarith
        have h2' : (20 * Real.log L + 1) ^ 2 ≤ (21 * Real.log L) ^ 2 := pow_le_pow_left₀ (by linarith) h1' 2
        nlinarith
      calc Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2)
          ≤ Real.log (((C₁ : ℝ) * 441) * (Real.log L) ^ 2) := Real.log_le_log (by positivity) harg_le
        _ = Real.log ((C₁ : ℝ) * 441) + Real.log ((Real.log L) ^ 2) := Real.log_mul (by positivity) (by positivity)
        _ = Real.log ((C₁ : ℝ) * 441) + 2 * Real.log (Real.log L) := by rw [Real.log_pow]; norm_num
        _ ≤ (C₁ : ℝ) * 441 + 2 * Real.log L := by
            have ha := Real.log_le_sub_one_of_pos (show 0 < (C₁ : ℝ) * 441 by positivity)
            have hb := Real.log_le_sub_one_of_pos hLL_pos
            linarith
        _ ≤ ((C₁ : ℝ) * 441 + 2) * Real.log L := by nlinarith
    calc 20 * Real.log L * Real.log ((C₁ : ℝ) * (20 * Real.log L + 1) ^ 2)
        ≤ 20 * Real.log L * (((C₁ : ℝ) * 441 + 2) * Real.log L) :=
          mul_le_mul_of_nonneg_left hlog_arg (by positivity)
      _ = K_c * (Real.log L) ^ 2 := by dsimp [K_c]; ring
      _ ≤ K_c * ((1 / (4 * (d : ℝ) * K_c)) * L) := mul_le_mul_of_nonneg_left hLL_sq hKc_pos.le
      _ = (1 / (4 * (d : ℝ))) * L := by field_simp [hKc_pos.ne', hd_pos.ne']
  have hx_pow : ∀ᶠ x : ℝ in atTop,
      20 ≤ x ^ (1 / (4 * (d : ℝ))) ∧ 4 ≤ x ^ (1 / (20 * (d : ℝ))) := by
    have ht1 : Tendsto (fun x : ℝ => x ^ (1 / (4 * (d : ℝ)))) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    have ht2 : Tendsto (fun x : ℝ => x ^ (1 / (20 * (d : ℝ)))) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    exact (ht1.eventually_ge_atTop 20).and (ht2.eventually_ge_atTop 4)
  filter_upwards [eventually_ge_atTop (100 : ℝ), hlog11, hlog_small, hx_pow] with x hx100 h11 hsm ⟨hp4, hp20⟩
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos hx1
  have hQ_ge20 : (20 : ℝ) ≤ x ^ (1 / (2 * (d : ℝ))) := by
    calc (20 : ℝ) ≤ x ^ (1 / (4 * (d : ℝ))) := hp4
      _ ≤ x ^ (1 / (2 * (d : ℝ))) := Real.rpow_le_rpow_of_exponent_le hx1.le
          (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
  have hQ1 : 1 ≤ ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ := Nat.le_floor (by linarith)
  have hQ_small : (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x / x) ≤ 1 / (Real.log x) ^ 10 := by
    have hfl : (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      calc (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) ≤ x ^ (1 / (2 * (d : ℝ))) := Nat.floor_le (by positivity)
        _ ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1.le
            (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
              have : (1 : ℝ) ≤ d := by exact_mod_cast hd
              linarith))
    rw [← mul_div_assoc, div_le_div_iff₀ hx_pos (by positivity), one_mul]
    calc (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * Real.log x * (Real.log x) ^ 10
        = (⌊x ^ (1 / (2 * (d : ℝ)))⌋₊ : ℝ) * (Real.log x) ^ 11 := by ring
      _ ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := mul_le_mul hfl h11 (by positivity) (by positivity)
      _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
  refine ⟨hx100, hQ1, hQ_small, fun j hj S hS => ?_⟩
  let Q := ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊
  let M := ∏ q ∈ S, q
  let Z := Q / M
  have hS_pr : ∀ q ∈ S, q.Prime := fun q hq => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hS hq)
    exact Nat.prime_nth_prime i
  have hM_pos : 0 < M := prod_pos fun q hq => (hS_pr q hq).pos
  have hj_le : (j : ℝ) ≤ 20 * Real.log (Real.log x) := by
    have hlog_pow := Real.log_le_log (by positivity) hj
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hM_le_rpow : (M : ℝ) ≤ x ^ (1 / (4 * (d : ℝ))) := by
    have hcard_S : S.card ≤ j := (card_le_card hS).trans (card_image_le.trans (by simp))
    have hq_bound : ∀ q ∈ S, (q : ℝ) ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (hS hq)
      have hil : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (mem_range.mp hi)
      calc (Nat.nth Nat.Prime i : ℝ) ≤ (C₁ : ℝ) * ((i : ℝ) + 1) ^ 2 := by exact_mod_cast hnth_le i
        _ ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have harg_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2 := by
      have hC1 : (1 : ℝ) ≤ C₁ := by exact_mod_cast le_max_right (Nat.nth Nat.Prime J₁) 1
      have hLL_nn : 0 ≤ Real.log (Real.log x) := Real.log_nonneg (by
        have h1 : (1 : ℝ) ≤ Real.log 100 := by
          have : Real.exp 1 ≤ 100 := by linarith [Real.exp_one_lt_d9]
          have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
        exact h1.trans (Real.log_le_log (by norm_num) hx100))
      nlinarith
    have hM_pow : (M : ℝ) ≤ ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j := by
      calc (M : ℝ) = ∏ q ∈ S, (q : ℝ) := by dsimp [M]; rw [Nat.cast_prod]
        _ ≤ ∏ _q ∈ S, ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) :=
            prod_le_prod (fun _ _ => Nat.cast_nonneg _) hq_bound
        _ = ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ S.card := by rw [prod_const]
        _ ≤ ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j := pow_le_pow_right₀ harg_ge1 hcard_S
    have hlogM : Real.log (M : ℝ) ≤ (1 / (4 * (d : ℝ))) * Real.log x := by
      calc Real.log (M : ℝ)
          ≤ Real.log (((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) ^ j) :=
            Real.log_le_log (Nat.cast_pos.mpr hM_pos) hM_pow
        _ = (j : ℝ) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) := by rw [Real.log_pow]
        _ ≤ (20 * Real.log (Real.log x)) * Real.log ((C₁ : ℝ) * (20 * Real.log (Real.log x) + 1) ^ 2) :=
            mul_le_mul_of_nonneg_right hj_le (Real.log_nonneg harg_ge1)
        _ ≤ (1 / (4 * (d : ℝ))) * Real.log x := hsm
    have hexp := Real.exp_le_exp.mpr hlogM
    rw [Real.exp_log (Nat.cast_pos.mpr hM_pos), mul_comm (1 / (4 * (d : ℝ))) (Real.log x),
      ← Real.rpow_def_of_pos hx_pos] at hexp
    exact hexp
  have hQ_ge_half : (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ (1 / (2 * (d : ℝ))))
    linarith
  have hZ_real_ge : x ^ (1 / (5 * (d : ℝ))) ≤ (Z : ℝ) := by
    have hQM_ge : (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) ≤ (Q : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
      calc (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) * (M : ℝ)
          ≤ (1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ))) * x ^ (1 / (4 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hM_le_rpow (by positivity)
        _ = (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) := by
            rw [mul_assoc, ← Real.rpow_add hx_pos]
            congr 2; field_simp [hd_pos.ne']; ring
        _ ≤ (Q : ℝ) := hQ_ge_half
    have hdiv_fl : (Q : ℝ) / (M : ℝ) - 1 ≤ (Z : ℝ) := by
      have hrem : Q % M < M := Nat.mod_lt Q hM_pos
      have hdiv_eq : Q = M * Z + Q % M := (Nat.div_add_mod Q M).symm
      have hdiv_r : (Q : ℝ) = (M : ℝ) * (Z : ℝ) + ((Q % M : ℕ) : ℝ) := by exact_mod_cast hdiv_eq
      have hrem_r : ((Q % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hrem
      have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [sub_le_iff_le_add, div_le_iff₀ hMp]
      nlinarith
    have hpow_split : x ^ (1 / (4 * (d : ℝ))) = x ^ (1 / (5 * (d : ℝ))) * x ^ (1 / (20 * (d : ℝ))) := by
      rw [← Real.rpow_add hx_pos]
      congr 1; field_simp [hd_pos.ne']; ring
    have hx5_ge1 : (1 : ℝ) ≤ x ^ (1 / (5 * (d : ℝ))) := Real.one_le_rpow hx1.le (by positivity)
    nlinarith
  have hZ10 : 10 ≤ Z := by
    have h10M : 10 * M ≤ Q := by
      have h10M_r : ((10 * M : ℕ) : ℝ) ≤ (Q : ℝ) := by
        push_cast
        calc (10 : ℝ) * (M : ℝ)
            ≤ ((1 / 2 : ℝ) * x ^ (1 / (4 * (d : ℝ)))) * x ^ (1 / (4 * (d : ℝ))) :=
              mul_le_mul (by linarith) hM_le_rpow (Nat.cast_nonneg _) (by positivity)
          _ = (1 / 2 : ℝ) * x ^ (1 / (2 * (d : ℝ))) := by
              rw [mul_assoc, ← Real.rpow_add hx_pos]
              congr 2; field_simp [hd_pos.ne']; ring
          _ ≤ (Q : ℝ) := hQ_ge_half
      exact_mod_cast h10M_r
    exact (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
  have hlogZ : (1 / (5 * (d : ℝ))) * Real.log x ≤ Real.log (Z : ℝ) := by
    have := Real.log_le_log (by positivity) hZ_real_ge
    rwa [Real.log_rpow hx_pos] at this
  have hq_lt_Q : ∀ q ∈ S, q < Q := fun q hq => by
    have hq_le_M : q ≤ M := Nat.le_of_dvd hM_pos (dvd_prod_of_mem id hq)
    have hM_lt_Q : M < Q := by
      have h10M : 10 * M ≤ Q := (Nat.le_div_iff_mul_le hM_pos).mp hZ10
      omega
    omega
  exact ⟨hZ10, hlogZ, hq_lt_Q⟩

end SharedSieveHelpers

section CaseTwo

/-- For an odd prime `q` and `s ∈ {1, -1}`, the number of `a ∈ range q` with
    `legendreSym q a ≠ s` is `(q + 1) / 2`. -/
private lemma card_legendre_ne {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ((Fintype.piFinset (fun _ : Fin 1 => range q)).filter
      (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = (q + 1) / 2 := by
  have hq : q.Prime := Fact.out
  have hodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
  have hcard_pi : (Fintype.piFinset (fun _ : Fin 1 => range q)).card = q := by simp
  let Box := Fintype.piFinset (fun _ : Fin 1 => range q)
  have hcompl : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card = (q - 1) / 2 := by
    have hbij : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card =
        (univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s)).card := by
      refine Finset.card_bij (fun v _ => (v 0 : ZMod q)) ?_ ?_ ?_
      · intro v hv
        obtain ⟨hvB, hleg⟩ := mem_filter.mp hv
        have hvlt : v 0 < q := mem_range.mp (Fintype.mem_piFinset.mp hvB 0)
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rwa [ZMod.val_natCast_of_lt hvlt]
      · intro v1 hv1 v2 hv2 heq
        have h1 : v1 0 < q := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv1).1 0)
        have h2 : v2 0 < q := mem_range.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv2).1 0)
        have hv0 : v1 0 = v2 0 := by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
        funext i; fin_cases i; exact hv0
      · intro a ha
        refine ⟨fun _ => a.val, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_range.mpr a.val_lt,
          (mem_filter.mp ha).2⟩, by simp⟩
    rw [hbij]
    let U := (ZMod q)ˣ
    have hcard_U : Fintype.card U = q - 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hnz_eq : univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s) =
        (univ.filter (fun a : ZMod q => a ≠ 0)).filter (fun a => legendreSym q (a.val : ℤ) = s) := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun h0 => ?_, h⟩
        have hleg0 : legendreSym q (0 : ℤ) = 0 := (legendreSym.eq_zero_iff q 0).mpr (by simp)
        rw [h0, ZMod.val_zero, Nat.cast_zero, hleg0] at h
        rcases hs with rfl | rfl <;> omega
      · exact And.right
    have hcard_eq_U : (univ.filter (fun a : ZMod q => legendreSym q (a.val : ℤ) = s)).card =
        (univ.filter (fun u : U => legendreSym q (u.val.val : ℤ) = s)).card := by
      rw [hnz_eq]
      refine Finset.card_bij (fun a ha => Units.mk0 a (mem_filter.mp (mem_filter.mp ha).1).2) ?_ ?_ ?_
      · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
      · intro a1 _ a2 _ heq; exact congrArg Units.val heq
      · intro u hu
        refine ⟨u.val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, u.ne_zero⟩, (mem_filter.mp hu).2⟩,
          Units.ext rfl⟩
    rw [hcard_eq_U]
    have hsq_iff : ∀ u : U, legendreSym q (u.val.val : ℤ) = 1 ↔ ∃ v : U, v ^ 2 = u := fun u => by
      have hcast : ((u.val.val : ℤ) : ZMod q) = u.val := by simp
      rw [legendreSym.eq_one_iff q (by rw [hcast]; exact u.ne_zero), hcast]
      constructor
      · rintro ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => u.ne_zero (by rw [hr, h0, mul_zero])
        exact ⟨Units.mk0 r hr0, Units.ext (by rw [sq, Units.val_mul, Units.val_mk0, ← hr])⟩
      · rintro ⟨v, hv⟩
        exact ⟨v.val, by rw [← hv, Units.val_pow_eq_pow_val, sq]⟩
    have hnsq_iff : ∀ u : U, legendreSym q (u.val.val : ℤ) = -1 ↔ ¬ ∃ v : U, v ^ 2 = u := fun u => by
      have hcast : ((u.val.val : ℤ) : ZMod q) = u.val := by simp
      rw [legendreSym.eq_neg_one_iff, hcast]
      constructor
      · intro hnsq ⟨v, hv⟩; exact hnsq ⟨v.val, by rw [← hv, Units.val_pow_eq_pow_val, sq]⟩
      · intro hno ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h0 => u.ne_zero (by rw [hr, h0, mul_zero])
        exact hno ⟨Units.mk0 r hr0, Units.ext (by rw [sq, Units.val_mul, Units.val_mk0, ← hr])⟩
    let sqHom : U →* U := { toFun := fun v => v ^ 2, map_one' := by simp, map_mul' := fun a b => mul_pow a b 2 }
    have hker_card : Nat.card sqHom.ker = 2 := by
      have hne : (1 : ZMod q) ≠ -1 := by
        intro h
        have h2 : (2 : ZMod q) = 0 := by linear_combination h
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h2))
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have hbij_ker : (univ : Finset sqHom.ker).card = ({(1 : ZMod q), -1} : Finset (ZMod q)).card := by
        refine Finset.card_bij (fun x _ => (x.1 : ZMod q)) ?_ ?_ ?_
        · intro x _
          have hx : (x.1 : ZMod q) ^ 2 = 1 := by
            have h1 : x.1 ^ 2 = 1 := x.2
            have := congrArg Units.val h1
            rwa [Units.val_pow_eq_pow_val, Units.val_one] at this
          rcases sq_eq_one_iff.mp hx with h1 | h1 <;> simp [h1]
        · intro x1 _ x2 _ heq; exact Subtype.ext (Units.ext heq)
        · intro a ha
          have ha_sq : a ^ 2 = 1 := by
            rcases mem_insert.mp ha with rfl | h1
            · norm_num
            · rw [mem_singleton.mp h1]; norm_num
          have ha0 : a ≠ 0 := fun h0 => by rw [h0, zero_pow (by norm_num)] at ha_sq; exact zero_ne_one ha_sq
          refine ⟨⟨Units.mk0 a ha0, Units.ext (by
            change ((Units.mk0 a ha0 ^ 2 : U) : ZMod q) = (1 : ZMod q)
            rw [Units.val_pow_eq_pow_val, Units.val_mk0, ha_sq])⟩, mem_univ _, rfl⟩
      rw [hbij_ker, Finset.card_pair hne]
    have himg_card : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card = (q - 1) / 2 := by
      have h1 : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card = Nat.card sqHom.range := by
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
        refine Nat.card_congr ?_
        exact
          { toFun := fun x => ⟨x.1, (mem_filter.mp x.2).2⟩
            invFun := fun y => ⟨y.1, mem_filter.mpr ⟨mem_univ _, y.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1]
      have hlag := Subgroup.card_mul_index sqHom.ker
      have hind : sqHom.ker.index = Nat.card sqHom.range := by
        rw [Subgroup.index, ← Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv]
      rw [hind, hker_card, Nat.card_eq_fintype_card (α := U), hcard_U] at hlag
      omega
    rcases hs with rfl | rfl
    · simpa only [hsq_iff] using himg_card
    · have hunion : univ.filter (fun u : U => ∃ v : U, v ^ 2 = u) ∪
          univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u) = univ := by
        ext u; simp only [mem_union, mem_filter, mem_univ, true_and]; exact iff_true_intro (em _)
      have hdisj : Disjoint (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u))
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hpart : (univ.filter (fun u : U => ∃ v : U, v ^ 2 = u)).card +
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)).card = Fintype.card U := by
        rw [← card_union_of_disjoint hdisj, hunion, card_univ]
      rw [hcard_U, himg_card] at hpart
      have hrew : (univ.filter (fun u : U => legendreSym q (u.val.val : ℤ) = -1)).card =
          (univ.filter (fun u : U => ¬ ∃ v : U, v ^ 2 = u)).card := by
        congr 1; ext u; simp only [mem_filter, mem_univ, true_and, hnsq_iff]
      rw [hrew]; omega
  have hunion : Box.filter (fun v => legendreSym q (v 0 : ℤ) = s) ∪
      Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s) = Box := by
    ext v; simp only [mem_union, mem_filter]; tauto
  have hdisj : Disjoint (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s))
      (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)) := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hpart : (Box.filter (fun v => legendreSym q (v 0 : ℤ) = s)).card +
      (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = Box.card := by
    rw [← card_union_of_disjoint hdisj, hunion]
  rw [show Box.card = q from hcard_pi, hcompl] at hpart
  change (Box.filter (fun v => legendreSym q (v 0 : ℤ) ≠ s)).card = (q + 1) / 2
  omega

/-- Uniform sieve pattern bound for `l = 2` via 1D large sieve and quadratic reciprocity. -/
theorem sieve_pattern_bound_two : SievePatternBound 2 := by
  obtain ⟨c₂, hc₂, hRankin⟩ := rankin_sieve_sum_lower Nat.prime_two
  let C : ℝ := 1 + 2 * (1000 / c₂)
  refine ⟨C, by dsimp [C]; positivity, 2, ?_⟩
  filter_upwards [primorial_params_eventually 1 le_rfl] with x ⟨hx100, hQ1, hQ_small, hprim⟩ j hj2 hj_pow
  let Q := ⌊x ^ (1 / (2 * ((1 : ℕ) : ℝ)))⌋₊
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let P_all := (Nat.primesBelow ⌈x⌉₊).filter (fun p => p % 2 = 1 ∧
    ∀ i < j, ∃ y : ZMod p, y ^ 2 = (Nat.nth Nat.Prime i : ZMod p))
  -- Split `P_all` into `p ≤ Q`, `Q < p ∧ p % 4 = 1`, `Q < p ∧ p % 4 = 3`
  let P_lo := P_all.filter (fun p => p ≤ Q)
  let P_1 := P_all.filter (fun p => Q < p ∧ p % 4 = 1)
  let P_3 := P_all.filter (fun p => Q < p ∧ p % 4 = 3)
  have hsub_split : P_all ⊆ P_lo ∪ (P_1 ∪ P_3) := by
    intro p hp
    have hodd : p % 2 = 1 := (mem_filter.mp hp).2.1
    by_cases hle : p ≤ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hle⟩)
    · push Not at hle
      have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rcases h4 with h | h
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp, hle, h⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp, hle, h⟩))
  have hcard_split : (P_all.card : ℝ) ≤ (P_lo.card : ℝ) + (P_1.card : ℝ) + (P_3.card : ℝ) := by
    have h1 : P_all.card ≤ P_lo.card + (P_1.card + P_3.card) :=
      (card_le_card hsub_split).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    exact_mod_cast (show P_all.card ≤ P_lo.card + P_1.card + P_3.card by omega)
  have hlo_bound : (P_lo.card : ℝ) * (Real.log x / x) ≤ 1 / (2 : ℝ) ^ j := by
    have hleQ : P_lo.card ≤ Q := by
      have hsub : P_lo ⊆ Icc 1 Q := fun p hp =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesBelow (mem_filter.mp (mem_filter.mp hp).1).1).pos,
          (mem_filter.mp hp).2⟩
      exact (card_le_card hsub).trans (by simp)
    calc (P_lo.card : ℝ) * (Real.log x / x)
        ≤ (Q : ℝ) * (Real.log x / x) := mul_le_mul_of_nonneg_right (by exact_mod_cast hleQ) (by positivity)
      _ ≤ 1 / (Real.log x) ^ 10 := hQ_small
      _ ≤ 1 / (2 : ℝ) ^ j := div_le_div_of_nonneg_left zero_le_one (by positivity) hj_pow
  -- Bound both `P_1` and `P_3` with a single uniform lemma for `a ∈ {1, 3}`
  have hcls_bound : ∀ a : ℕ, a = 1 ∨ a = 3 →
      ((P_all.filter (fun p => Q < p ∧ p % 4 = a)).card : ℝ) * (Real.log x / x) ≤ (1000 / c₂) / (2 : ℝ) ^ j := by
    intro a ha
    let Pa := P_all.filter (fun p => Q < p ∧ p % 4 = a)
    let Sj := ((range j).image (Nat.nth Nat.Prime)).filter (fun q => q ≠ 2)
    have hSj_sub : Sj ⊆ (range j).image (Nat.nth Nat.Prime) := filter_subset _ _
    have hSj_pr : ∀ q ∈ Sj, q.Prime := fun q hq => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hSj_sub hq)
      exact Nat.prime_nth_prime i
    have hSj_card : j - 1 ≤ Sj.card := by
      have himg : ((range j).image (Nat.nth Nat.Prime)).card = j := by
        rw [card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, card_range]
      have hdiff : ((range j).image (Nat.nth Nat.Prime)) \ Sj ⊆ {2} := by
        intro q hq
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
        simp only [Sj, mem_filter, h1, true_and, not_not] at h2
        exact mem_singleton.mpr h2
      have h1 := card_sdiff_add_card_eq_card hSj_sub
      have h2 : (((range j).image (Nat.nth Nat.Prime)) \ Sj).card ≤ 1 := (card_le_card hdiff).trans (by simp)
      omega
    obtain ⟨hZ10, hlogZ, hq_lt_Q⟩ := hprim j hj_pow Sj hSj_sub
    let M := ∏ q ∈ Sj, q
    let Z := Q / M
    have hM_pos : 0 < M := prod_pos fun q hq => (hSj_pr q hq).pos
    have hMZ_le : M * Z ≤ Q := Nat.mul_div_le Q M
    let sgn : ℕ → ℤ := fun q => (-1 : ℤ) ^ ((a / 2) * (q / 2))
    let Ω : ℕ → Finset (Fin 1 → ℕ) := fun q =>
      if hq : q ∈ Sj then
        letI : Fact q.Prime := ⟨hSj_pr q hq⟩
        (Fintype.piFinset (fun _ : Fin 1 => range q)).filter (fun v => legendreSym q (v 0 : ℤ) ≠ sgn q)
      else if q.Prime ∧ q % 2 = 1 ∧ q ≤ Z then {fun _ => 0}
      else ∅
    have hΩ : ∀ q, q.Prime → Ω q ⊆ Fintype.piFinset (fun _ : Fin 1 => range q) := fun q hq => by
      dsimp [Ω]; split_ifs
      · exact filter_subset _ _
      · exact singleton_subset_iff.mpr (Fintype.mem_piFinset.mpr fun _ => mem_range.mpr hq.pos)
      · exact empty_subset _
    let fA : ℕ → (Fin 1 → ℤ) := fun p _ => (p : ℤ)
    let A : Finset (Fin 1 → ℤ) := Pa.image fA
    have hA_card : A.card = Pa.card := card_image_of_injective Pa fun p1 p2 h => by
      have h0 : (p1 : ℤ) = (p2 : ℤ) := congrFun h 0
      exact_mod_cast h0
    have hA_box : A ⊆ intBox 1 0 ⌈x⌉₊ := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      have hp_lt : p < ⌈x⌉₊ := (Nat.mem_primesBelow.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      rw [intBox, Fintype.mem_piFinset]; intro i; rw [mem_Ico]; dsimp [fA]; omega
    have havoid : ∀ q, q.Prime → q ≤ Q → ∀ v ∈ A, vecMod q v ∉ Ω q := by
      intro q hq hqQ v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      obtain ⟨hp_all, hp_gtQ, hp_mod4⟩ := mem_filter.mp hp
      obtain ⟨hp_bel, hp_odd, hp_res⟩ := mem_filter.mp hp_all
      have hp_pr : p.Prime := Nat.prime_of_mem_primesBelow hp_bel
      have hp_ne2 : p ≠ 2 := by omega
      have hvec0 : vecMod q (fA p) 0 = p % q := by
        dsimp [vecMod, fA]; unfold Int.natMod; rw [← Int.natCast_emod, Int.toNat_natCast]
      dsimp [Ω]; split_ifs with hqSj hqSp
      · intro hmem
        have hne := (mem_filter.mp hmem).2
        rw [hvec0] at hne
        have hq2 : q ≠ 2 := (mem_filter.mp hqSj).2
        have hq_lt_p : q < p := (hq_lt_Q q hqSj).trans hp_gtQ
        have hndvd_pq : ¬ p ∣ q := fun hd => absurd (Nat.le_of_dvd hq.pos hd) (by omega)
        have hndvd_qp : ¬ q ∣ p := fun hd => absurd (Nat.prime_dvd_prime_iff_eq hq hp_pr |>.mp hd) (by omega)
        obtain ⟨i, hi, hqi⟩ := mem_image.mp (hSj_sub hqSj)
        obtain ⟨y, hy⟩ := hp_res i (mem_range.mp hi)
        rw [hqi] at hy
        have : Fact p.Prime := ⟨hp_pr⟩
        have : Fact q.Prime := ⟨hq⟩
        have hleg_pq : legendreSym p (q : ℤ) = 1 := by
          rw [legendreSym.eq_one_iff p (by
            rw [Int.cast_natCast]; exact fun h0 => hndvd_pq ((ZMod.natCast_eq_zero_iff q p).mp h0))]
          exact ⟨y, by rw [Int.cast_natCast, ← hy, sq]⟩
        have hqr := legendreSym.quadratic_reciprocity hp_ne2 hq2 hq_lt_p.ne'
        rw [hleg_pq, mul_one] at hqr
        have hleg_mod : legendreSym q ((p % q : ℕ) : ℤ) = legendreSym q (p : ℤ) := by
          rw [legendreSym.mod q (p : ℤ), show (p : ℤ) % (q : ℤ) = ((p % q : ℕ) : ℤ) by simp]
        have hexp_eq : ((-1 : ℤ) ^ ((p / 2) * (q / 2))) = sgn q := by
          dsimp [sgn]
          have hpar : (p / 2) % 2 = (a / 2) % 2 := by omega
          have hmod2 : ((p / 2) * (q / 2)) % 2 = ((a / 2) * (q / 2)) % 2 := by
            rw [Nat.mul_mod, hpar, ← Nat.mul_mod]
          rw [neg_one_pow_eq_pow_mod_two, hmod2, ← neg_one_pow_eq_pow_mod_two]
        exact hne (by rw [hleg_mod, hqr, hexp_eq])
      · intro hmem
        have h0 := congrFun (mem_singleton.mp hmem) 0
        rw [hvec0] at h0
        have hq_lt_p : q < p := (hqSp.2.2.trans (Nat.le_mul_of_pos_left Z hM_pos)).trans_lt (hMZ_le.trans_lt hp_gtQ)
        have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hdvd) (by omega)
      · exact notMem_empty _
    have hls := arith_large_sieve_nd Q hQ1 0 ⌈x⌉₊ A hA_box Ω hΩ havoid
    rw [hA_card, pow_one] at hls
    have hnum_le : 2 * (⌈x⌉₊ : ℝ) + 6 * (Q : ℝ) ^ 2 ≤ 10 * x := by
      have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx_pos.le).le
      have hQsq : (Q : ℝ) ^ 2 ≤ x := by
        have hfl : (Q : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
          simpa [Q] using Nat.floor_le (show 0 ≤ x ^ (1 / (2 * ((1 : ℕ) : ℝ))) by positivity)
        calc (Q : ℝ) ^ 2 ≤ (x ^ ((1 : ℝ) / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
          _ = x := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      linarith
    -- Lower bound the sieve sum using `sieve_sum_split_of_prod` + `hRankin`
    have hsplit_lb : ∀ r : ℕ, r.Prime → r % 2 = 1 → r ∉ Sj → r ≤ Z →
        (((2 - 1 : ℕ) : ℝ) / (r : ℝ)) ≤ hfacND 1 Ω r := by
      intro r hr hr2 hrSj hrZ
      have hΩr : Ω r = {fun _ => 0} := by
        dsimp [Ω]; rw [dif_neg hrSj, if_pos ⟨hr, hr2, hrZ⟩]
      unfold hfacND
      rw [hΩr, card_singleton, Nat.cast_one, pow_one]
      have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast hr.one_lt
      simpa using div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith : (r : ℝ) - 1 ≤ (r : ℝ))
    have hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ10
    have hdenom_split := sieve_sum_split_of_prod hZ1 Ω hΩ Sj Sj hSj_pr subset_rfl hMZ_le hsplit_lb
    have hrank := hRankin Z hZ10 Sj
    have hSj_factor : ∀ q ∈ Sj, 2 * (1 + (((2 - 1 : ℕ) : ℝ) / (q : ℝ))) ≤ 1 + hfacND 1 Ω q := by
      intro q hqSj
      have hq := hSj_pr q hqSj
      have hq2 : q ≠ 2 := (mem_filter.mp hqSj).2
      have : Fact q.Prime := ⟨hq⟩
      have hΩq : Ω q = (Fintype.piFinset (fun _ : Fin 1 => range q)).filter
          (fun v => legendreSym q (v 0 : ℤ) ≠ sgn q) := by dsimp [Ω]; rw [dif_pos hqSj]
      have hsgn : sgn q = 1 ∨ sgn q = -1 := by
        dsimp [sgn]
        rcases Nat.even_or_odd ((a / 2) * (q / 2)) with hev | hodd
        · left; exact hev.neg_one_pow
        · right; exact hodd.neg_one_pow
      have hcard := card_legendre_ne (q := q) hq2 hsgn
      have hqodd : q % 2 = 1 := by have := hq.eq_two_or_odd; omega
      have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by have := hq.two_le; exact_mod_cast (by omega : 3 ≤ q)
      have hcard_r : ((Ω q).card : ℝ) = ((q : ℝ) + 1) / 2 := by
        rw [hΩq, hcard]
        have : 2 * ((q + 1) / 2) = q + 1 := by omega
        have h2r : (2 : ℝ) * (((q + 1) / 2 : ℕ) : ℝ) = (q : ℝ) + 1 := by exact_mod_cast this
        linarith
      unfold hfacND
      rw [pow_one, hcard_r]
      have hsub : (q : ℝ) - ((q : ℝ) + 1) / 2 = ((q : ℝ) - 1) / 2 := by ring
      rw [hsub]
      have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      have hlhs_eq : 1 + ((q : ℝ) + 1) / 2 / (((q : ℝ) - 1) / 2) = 2 * (q : ℝ) / ((q : ℝ) - 1) := by
        field_simp [hq1_pos.ne']; ring
      rw [hlhs_eq]
      norm_num
      rw [le_div_iff₀ hq1_pos]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have : 2 * (1 + (q : ℝ)⁻¹) * ((q : ℝ) - 1) = 2 * (q : ℝ) - 2 / (q : ℝ) := by
        field_simp [hq_pos.ne']; ring
      linarith [show (0 : ℝ) ≤ 2 / (q : ℝ) by positivity]
    let D := ∏ r ∈ Sj.filter (fun r => r.Prime ∧ r % 2 = 1), (1 + ((2 - 1 : ℕ) : ℝ) / (r : ℝ))
    have hD_pos : 0 < D := prod_pos fun r _ => by positivity
    have hSj_filter_eq : Sj.filter (fun r => r.Prime ∧ r % 2 = 1) = Sj := by
      ext r; simp only [mem_filter, and_iff_left_iff_imp]
      intro hr; have hpr := hSj_pr r hr; have hne2 := (mem_filter.mp hr).2
      exact ⟨hpr, by have := hpr.eq_two_or_odd; omega⟩
    have hprod_ge : (2 : ℝ) ^ Sj.card * D ≤ ∏ q ∈ Sj, (1 + hfacND 1 Ω q) := by
      dsimp [D]; rw [hSj_filter_eq, ← prod_const, ← Finset.prod_mul_distrib]
      exact prod_le_prod (fun _ _ => by positivity) hSj_factor
    have h2Sj : (1 / 2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ Sj.card := by
      have h1 : (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ Sj.card := pow_le_pow_right₀ (by norm_num) hSj_card
      have h2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      linarith
    have hdenom_lb : (c₂ / 100) * (2 : ℝ) ^ j * Real.log x ≤
        ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND 1 Ω p := by
      have hlogZ' : (1 / 5 : ℝ) * Real.log x ≤ Real.log (Z : ℝ) := by
        have h5 : (1 / (5 * ((1 : ℕ) : ℝ))) = (1 / 5 : ℝ) := by norm_num
        rw [← h5]; exact hlogZ
      calc (c₂ / 100) * (2 : ℝ) ^ j * Real.log x
          ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ j * (c₂ * ((1 / 5 : ℝ) * Real.log x)) := by
            have : (0 : ℝ) ≤ c₂ * (2 : ℝ) ^ j * Real.log x := by positivity
            nlinarith
        _ ≤ (2 : ℝ) ^ Sj.card * (c₂ * Real.log (Z : ℝ)) :=
            mul_le_mul h2Sj (mul_le_mul_of_nonneg_left hlogZ' hc₂.le) (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ Sj.card * D) * ((c₂ * Real.log (Z : ℝ)) / D) := by field_simp [hD_pos.ne']
        _ ≤ (∏ q ∈ Sj, (1 + hfacND 1 Ω q)) *
            (∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % 2 = 1 ∧ r ∉ Sj),
              ∏ r ∈ m.primeFactors, (((2 - 1 : ℕ) : ℝ) / (r : ℝ))) :=
            mul_le_mul hprod_ge hrank (by positivity) (prod_nonneg fun q hq => by
              linarith [hfacND_nonneg Ω q (hΩ q (hSj_pr q hq))])
        _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND 1 Ω p := hdenom_split
    have hcomb : (Pa.card : ℝ) * ((c₂ / 100) * (2 : ℝ) ^ j * Real.log x) ≤ 10 * x :=
      (mul_le_mul_of_nonneg_left hdenom_lb (Nat.cast_nonneg _)).trans (hls.trans hnum_le)
    rw [← mul_div_assoc, div_le_div_iff₀ hx_pos (by positivity)]
    have : (Pa.card : ℝ) * Real.log x * (2 : ℝ) ^ j ≤ (1000 / c₂) * x := by
      have hc2_pos : 0 < c₂ / 100 := by positivity
      have h1 : (Pa.card : ℝ) * Real.log x * (2 : ℝ) ^ j * (c₂ / 100) ≤ 10 * x := by linarith
      rw [show (1000 / c₂) * x = (10 * x) / (c₂ / 100) by field_simp [hc₂.ne']; ring]
      exact (le_div_iff₀ hc2_pos).mpr h1
    exact this
  have h1 := hcls_bound 1 (Or.inl rfl)
  have h3 := hcls_bound 3 (Or.inr rfl)
  calc (P_all.card : ℝ) * (Real.log x / x)
      ≤ ((P_lo.card : ℝ) + (P_1.card : ℝ) + (P_3.card : ℝ)) * (Real.log x / x) :=
        mul_le_mul_of_nonneg_right hcard_split (by positivity)
    _ = (P_lo.card : ℝ) * (Real.log x / x) + (P_1.card : ℝ) * (Real.log x / x) +
        (P_3.card : ℝ) * (Real.log x / x) := by ring
    _ ≤ 1 / (2 : ℝ) ^ j + (1000 / c₂) / (2 : ℝ) ^ j + (1000 / c₂) / (2 : ℝ) ^ j := by linarith
    _ = C / (2 : ℝ) ^ j := by dsimp [C]; ring

end CaseTwo

section CaseOddPrime

/-- For an odd prime `l` and `x ∈ CycR l` with `x^l = 1`, `x = zetaR l ^ k` for some `k : ℕ`. -/
private lemma eq_pow_zetaR_of_pow_l_eq_one {l : ℕ} [Fact l.Prime] {x : CycR l} (hx : x ^ l = 1) :
    ∃ k : ℕ, x = zetaR l ^ k := by
  have hxK : (x : CycK l) ^ l = 1 := by
    rw [NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_pow, hx, map_one]
  obtain ⟨k, _, hk⟩ := (zetaK_spec l).eq_pow_of_pow_eq_one hxK
  refine ⟨k, RingOfIntegers.ext ?_⟩
  rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.RingOfIntegers.coe_eq_algebraMap,
    map_pow, show algebraMap (CycR l) (CycK l) (zetaR l) = zetaK l from (zetaK_spec l).coe_toInteger]
  exact hk.symm

/-- If `I` is a nonzero ideal of `CycR l` and `r` is a prime not dividing `absNorm I`,
    then `IsCoprime I (span {r})`. -/
private lemma isCoprime_of_not_dvd_absNorm {l : ℕ} [Fact l.Prime] {I : Ideal (CycR l)}
    {r : ℕ} (hr : r.Prime) (hndvd : ¬ r ∣ Ideal.absNorm I) :
    IsCoprime I (span {(r : CycR l)}) := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hnt
  obtain ⟨𝔪, hm_max, hle⟩ := Ideal.exists_le_maximal _ hnt
  have hI_le : I ≤ 𝔪 := le_sup_left.trans hle
  have hr_le : span {(r : CycR l)} ≤ 𝔪 := le_sup_right.trans hle
  have h1 : Ideal.absNorm 𝔪 ∣ Ideal.absNorm I := Ideal.absNorm_dvd_absNorm_of_le hI_le
  have h2 : Ideal.absNorm 𝔪 ∣ Ideal.absNorm (span {(r : CycR l)}) := Ideal.absNorm_dvd_absNorm_of_le hr_le
  have hbot : 𝔪 ≠ ⊥ := fun h0 => by
    have : (r : CycR l) = 0 := Ideal.mem_bot.mp (h0 ▸ hr_le (Ideal.subset_span (Set.mem_singleton _)))
    exact hr.ne_zero (Nat.cast_eq_zero.mp this)
  have hN_gt1 : 1 < Ideal.absNorm 𝔪 := by
    rw [absNorm_eq_card_quotient]
    have : Finite (CycR l ⧸ 𝔪) := Ring.HasFiniteQuotients.finiteQuotient hbot
    let : Fintype (CycR l ⧸ 𝔪) := Fintype.ofFinite _
    let : Field (CycR l ⧸ 𝔪) := Ideal.Quotient.field 𝔪
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hN_gt1.ne'
  rw [Ideal.absNorm_span_natCast] at h2
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow (hqm.trans h2))
  exact hndvd (hqr ▸ hqm.trans h1)

set_option maxHeartbeats 1200000 in
/-- Uniform sieve pattern bound for every odd prime `l` via the `(l-1)`-dimensional large sieve,
    Eisenstein reciprocity, and Rankin-truncated Mertens in AP. -/
theorem sieve_pattern_bound_odd_l {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) : SievePatternBound l := by
  have : Fact l.Prime := ⟨hl⟩
  let d : ℕ := l - 1
  have hd_ge2 : 2 ≤ d := by have := hl.two_le; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨c_l, hc_l, hRankin⟩ := rankin_sieve_sum_lower hl
  -- For every ideal class `C`, fix a degree-1 representative `𝔟_C` of `C⁻¹` and a box constant `C_box_C`
  have hcls_data : ∀ C : ClassGroup (CycR l),
      ∃ (𝔟 : (Ideal (CycR l))⁰) (C_box : ℝ),
        ClassGroup.mk0 𝔟 = C⁻¹ ∧
        (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟.1,
          (Ideal.absNorm 𝔭).Prime ∧ Ideal.absNorm 𝔭 ≠ l) ∧
        0 < C_box ∧
        (∀ 𝔭 : (Ideal (CycR l))⁰, ClassGroup.mk0 𝔭 = C → ¬ (𝔭.1 ≤ span {lamR l}) →
          ∃ α : CycR l, IsPrimary α ∧ span {α} = 𝔭.1 * 𝔟.1 ∧
            ∀ i : Fin d, |(coordR l α i : ℝ)| ≤ C_box * (Ideal.absNorm 𝔭.1 : ℝ) ^ (1 / (d : ℝ))) := fun C => by
    obtain ⟨𝔟, h𝔟_cls, h𝔟_deg1⟩ := exists_deg1_class_rep (l := l) hl2 C
    obtain ⟨C_box, hC_box, hbox⟩ := exists_primary_box_bound (l := l) hl2 C 𝔟 h𝔟_cls h𝔟_deg1
    exact ⟨𝔟, C_box, h𝔟_cls, h𝔟_deg1, hC_box, hbox⟩
  choose 𝔟_of C_box_of h𝔟_cls h𝔟_deg1 hC_box_pos hbox_of using hcls_data
  -- Per-class constant `K_cls C`
  let D_const : ClassGroup (CycR l) → ℝ := fun C =>
    ∏ r ∈ ((l * Ideal.absNorm (𝔟_of C).1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1),
      (1 + (d : ℝ) / (r : ℝ))
  let E_cls : ClassGroup (CycR l) → ℕ := fun C => 1 + (Ideal.absNorm (𝔟_of C).1).primeFactors.card
  let K_cls : ClassGroup (CycR l) → ℝ := fun C =>
    (8 * C_box_of C + 16) ^ d * (5 * (d : ℝ) / c_l) * D_const C * (2 : ℝ) ^ (E_cls C)
  have hK_pos : ∀ C, 0 < K_cls C := fun C => by
    dsimp [K_cls, D_const]
    have hD : 0 < ∏ r ∈ ((l * Ideal.absNorm (𝔟_of C).1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1),
        (1 + (d : ℝ) / (r : ℝ)) := prod_pos fun _ _ => by positivity
    have hCb := hC_box_pos C
    positivity
  let C_tot : ℝ := 1 + ∑ C : ClassGroup (CycR l), K_cls C
  have hC_tot_pos : 0 < C_tot := by
    dsimp [C_tot]; linarith [sum_nonneg fun C (_ : C ∈ univ) => (hK_pos C).le]
  refine ⟨C_tot, hC_tot_pos, 1, ?_⟩
  filter_upwards [primorial_params_eventually d (by omega : 1 ≤ d)] with x ⟨hx100, hQ1, hQ_small, hprim⟩ j hj1 hj_pow
  let Q := ⌊x ^ (1 / (2 * (d : ℝ)))⌋₊
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let P_all := (Nat.primesBelow ⌈x⌉₊).filter (fun p => p % l = 1 ∧
    ∀ i < j, ∃ y : ZMod p, y ^ l = (Nat.nth Nat.Prime i : ZMod p))
  let P_lo := P_all.filter (fun p => p ≤ Q)
  let P_hi := P_all.filter (fun p => Q < p)
  have hlo_bound : (P_lo.card : ℝ) * (Real.log x / x) ≤ 1 / (2 : ℝ) ^ j := by
    have hleQ : P_lo.card ≤ Q := by
      have hsub : P_lo ⊆ Icc 1 Q := fun p hp =>
        mem_Icc.mpr ⟨(Nat.prime_of_mem_primesBelow (mem_filter.mp (mem_filter.mp hp).1).1).pos,
          (mem_filter.mp hp).2⟩
      exact (card_le_card hsub).trans (by simp)
    calc (P_lo.card : ℝ) * (Real.log x / x)
        ≤ (Q : ℝ) * (Real.log x / x) := mul_le_mul_of_nonneg_right (by exact_mod_cast hleQ) (by positivity)
      _ ≤ 1 / (Real.log x) ^ 10 := hQ_small
      _ ≤ 1 / (2 : ℝ) ^ j := div_le_div_of_nonneg_left zero_le_one (by positivity) hj_pow
  -- Choose for each `p ∈ P_hi` a degree-1 prime ideal `𝔭_of p` of norm `p`
  have hex_𝔭 : ∀ p : ℕ, p.Prime → p % l = 1 →
      ∃ 𝔭 : Ideal (CycR l), 𝔭.IsPrime ∧ Ideal.absNorm 𝔭 = p ∧
        (∀ q : ℕ, ¬ p ∣ q → ((∃ y : ZMod p, y ^ l = (q : ZMod p)) ↔ powResSymb (q : CycR l) 𝔭 = 1)) :=
    fun p hp hmod => exists_deg1_prime_of_mod_eq_one l hp hmod
  let 𝔭_of : ∀ p : ℕ, p ∈ P_hi → (Ideal (CycR l))⁰ := fun p hp =>
    let hp_all := (mem_filter.mp hp).1
    let hp_pr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp_all).1
    let hp_mod := (mem_filter.mp hp_all).2.1
    let 𝔭 := (hex_𝔭 p hp_pr hp_mod).choose
    ⟨𝔭, mem_nonZeroDivisors_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mp (by
      rw [(hex_𝔭 p hp_pr hp_mod).choose_spec.2.1]; exact hp_pr.ne_zero))⟩
  have h𝔭_spec : ∀ (p : ℕ) (hp : p ∈ P_hi),
      (𝔭_of p hp).1.IsPrime ∧ Ideal.absNorm (𝔭_of p hp).1 = p ∧
      (∀ q : ℕ, ¬ p ∣ q → ((∃ y : ZMod p, y ^ l = (q : ZMod p)) ↔ powResSymb (q : CycR l) (𝔭_of p hp).1 = 1)) :=
    fun p hp => (hex_𝔭 p (Nat.prime_of_mem_primesBelow (mem_filter.mp (mem_filter.mp hp).1).1)
      (mem_filter.mp (mem_filter.mp hp).1).2.1).choose_spec
  -- Partition `P_hi` by ideal class `C : ClassGroup (CycR l)`
  let clsOf : ℕ → ClassGroup (CycR l) := fun p =>
    if hp : p ∈ P_hi then ClassGroup.mk0 (𝔭_of p hp) else 1
  have hhi_sum : (P_hi.card : ℝ) = ∑ C : ClassGroup (CycR l), ((P_hi.filter (fun p => clsOf p = C)).card : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (f := clsOf) (s := P_hi) (t := univ)
      (fun _ _ => mem_univ _))
  -- Per-class sieve bound: `|(P_hi.filter (clsOf · = C))| * (log x / x) ≤ K_cls C / 2^j`
  have hper_cls : ∀ C : ClassGroup (CycR l),
      ((P_hi.filter (fun p => clsOf p = C)).card : ℝ) * (Real.log x / x) ≤ K_cls C / (2 : ℝ) ^ j := by
    intro C
    let PC := P_hi.filter (fun p => clsOf p = C)
    let 𝔟 := 𝔟_of C
    let C_box := C_box_of C
    have h𝔟_norm_pos : 0 < Ideal.absNorm 𝔟.1 :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero 𝔟.2))
    let B : ℕ := ⌈C_box * (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ))⌉₊ + 1
    -- For each `p ∈ PC`, extract primary `α_p` with `span {α_p} = 𝔭_p * 𝔟` and `coordR l α_p ∈ intBox d (-B) (2B + 1)`
    have hα_ex : ∀ p ∈ PC, ∃ α : CycR l, IsPrimary α ∧
        (∃ hp : p ∈ P_hi, span {α} = (𝔭_of p hp).1 * 𝔟.1) ∧
        coordR l α ∈ intBox d (-(B : ℤ)) (2 * B + 1) := by
      intro p hpC
      have hp_hi : p ∈ P_hi := (mem_filter.mp hpC).1
      have hcls_eq : ClassGroup.mk0 (𝔭_of p hp_hi) = C := by
        have h := (mem_filter.mp hpC).2; simp only [clsOf, hp_hi, ↓reduceDIte] at h; exact h
      have h𝔭_pr := (h𝔭_spec p hp_hi).1
      have h𝔭_norm := (h𝔭_spec p hp_hi).2.1
      have hp_mod : p % l = 1 := (mem_filter.mp (mem_filter.mp hp_hi).1).2.1
      have hpl : p ≠ l := fun h => by rw [h, Nat.mod_self] at hp_mod; exact zero_ne_one hp_mod
      have hnot_le : ¬ ((𝔭_of p hp_hi).1 ≤ span {lamR l}) := by
        intro hle
        have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
        rw [absNorm_span_lamR, h𝔭_norm] at hdvd
        exact hpl ((Nat.prime_dvd_prime_iff_eq hl
          (Nat.prime_of_mem_primesBelow (mem_filter.mp (mem_filter.mp hp_hi).1).1)).mp hdvd).symm
      obtain ⟨α, hα_prim, hα_span, hα_box⟩ := hbox_of C (𝔭_of p hp_hi) hcls_eq hnot_le
      refine ⟨α, hα_prim, ⟨hp_hi, hα_span⟩, ?_⟩
      rw [intBox, Fintype.mem_piFinset]; intro i; rw [mem_Ico]
      have hp_lt : p < ⌈x⌉₊ := (Nat.mem_primesBelow.mp (mem_filter.mp (mem_filter.mp hp_hi).1).1).1
      have hcoord_le : |(coordR l α i : ℝ)| < (B : ℝ) := by
        calc |(coordR l α i : ℝ)|
            ≤ C_box * (p : ℝ) ^ (1 / (d : ℝ)) := by simpa [h𝔭_norm] using hα_box i
          _ ≤ C_box * (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (hC_box_pos C).le
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hp_lt.le) (by positivity)
          _ < (B : ℝ) := by
              dsimp [B]; push_cast
              linarith [Nat.le_ceil (C_box * (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ)))]
      have hlo : -((B : ℤ) : ℝ) ≤ (coordR l α i : ℝ) := by
        push_cast; linarith [(abs_lt.mp hcoord_le).1]
      have hhi : (coordR l α i : ℝ) < (-(B : ℤ) + ((2 * B + 1 : ℕ) : ℤ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp hcoord_le).2]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    let α_of : ℕ → CycR l := fun p => if hp : p ∈ PC then (hα_ex p hp).choose else 0
    let A : Finset (Fin d → ℤ) := PC.image (fun p => coordR l (α_of p))
    have hA_card : A.card = PC.card := by
      refine card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
      have hα_eq : α_of p1 = α_of p2 := (coordR l).injective heq
      have h1 : α_of p1 = (hα_ex p1 hp1).choose := dif_pos hp1
      have h2 : α_of p2 = (hα_ex p2 hp2).choose := dif_pos hp2
      obtain ⟨hp1_hi, hspan1⟩ := (hα_ex p1 hp1).choose_spec.2.1
      obtain ⟨hp2_hi, hspan2⟩ := (hα_ex p2 hp2).choose_spec.2.1
      have hnorm_eq : Ideal.absNorm (span {α_of p1}) = Ideal.absNorm (span {α_of p2}) := by rw [hα_eq]
      rw [h1, hspan1, map_mul, (h𝔭_spec p1 hp1_hi).2.1, h2, hspan2, map_mul, (h𝔭_spec p2 hp2_hi).2.1] at hnorm_eq
      exact Nat.eq_of_mul_eq_mul_right h𝔟_norm_pos hnorm_eq
    have hA_box : A ⊆ intBox d (-(B : ℤ)) (2 * B + 1) := by
      intro v hv
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hv
      have h1 : α_of p = (hα_ex p hp).choose := dif_pos hp
      rw [h1]; exact (hα_ex p hp).choose_spec.2.2
    -- Define `Sj` (prescribed primes coprime to `l * absNorm 𝔟`) and `Bad`
    let Sj := ((range j).image (Nat.nth Nat.Prime)).filter (fun q => q ≠ l ∧ ¬ q ∣ Ideal.absNorm 𝔟.1)
    have hSj_sub : Sj ⊆ (range j).image (Nat.nth Nat.Prime) := filter_subset _ _
    have hSj_pr : ∀ q ∈ Sj, q.Prime := fun q hq => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp (hSj_sub hq)
      exact Nat.prime_nth_prime i
    have hSj_card : j ≤ Sj.card + E_cls C := by
      have himg : ((range j).image (Nat.nth Nat.Prime)).card = j := by
        rw [card_image_of_injective _ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective, card_range]
      have hdiff : ((range j).image (Nat.nth Nat.Prime)) \ Sj ⊆
          insert l (Ideal.absNorm 𝔟.1).primeFactors := by
        intro q hq
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
        obtain ⟨i, _, rfl⟩ := mem_image.mp h1
        have hqpr := Nat.prime_nth_prime i
        simp only [Sj, mem_filter, h1, true_and, not_and_or, not_not] at h2
        rcases h2 with rfl | hdvd
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hqpr, hdvd, h𝔟_norm_pos.ne'⟩)
      have h1 := card_sdiff_add_card_eq_card hSj_sub
      have hE : E_cls C = 1 + (Ideal.absNorm 𝔟.1).primeFactors.card := rfl
      have h2 : (((range j).image (Nat.nth Nat.Prime)) \ Sj).card ≤ E_cls C :=
        (card_le_card hdiff).trans ((card_insert_le _ _).trans (by omega))
      omega
    obtain ⟨hZ10, hlogZ, hq_lt_Q⟩ := hprim j hj_pow Sj hSj_sub
    let M := ∏ q ∈ Sj, q
    let Z := Q / M
    have hM_pos : 0 < M := prod_pos fun q hq => (hSj_pr q hq).pos
    have hMZ_le : M * Z ≤ Q := Nat.mul_div_le Q M
    let Bad : Finset ℕ := Sj ∪ (l * Ideal.absNorm 𝔟.1).primeFactors
    let Ω : ℕ → Finset (Fin d → ℕ) := fun q =>
      if q ∈ Sj then forbiddenPowRes l q (powResIdeal (q : CycR l) 𝔟.1)
      else if q.Prime ∧ q % l = 1 ∧ q ∉ Bad ∧ q ≤ Z then forbiddenSplit l q
      else ∅
    have hΩ : ∀ q, q.Prime → Ω q ⊆ Fintype.piFinset (fun _ : Fin d => range q) := fun q _ => by
      dsimp [Ω]; split_ifs
      · exact filter_subset _ _
      · exact filter_subset _ _
      · exact empty_subset _
    have havoid : ∀ q, q.Prime → q ≤ Q → ∀ v ∈ A, vecMod q v ∉ Ω q := by
      intro q hq hqQ v hv
      obtain ⟨p, hpC, rfl⟩ := mem_image.mp hv
      have hα_def : α_of p = (hα_ex p hpC).choose := dif_pos hpC
      have hα_prim : IsPrimary (α_of p) := hα_def ▸ (hα_ex p hpC).choose_spec.1
      obtain ⟨hp_hi, hα_span⟩ := (hα_ex p hpC).choose_spec.2.1
      rw [← hα_def] at hα_span
      have hp_gtQ : Q < p := (mem_filter.mp hp_hi).2
      have hp_all := (mem_filter.mp hp_hi).1
      have hp_pr := Nat.prime_of_mem_primesBelow (mem_filter.mp hp_all).1
      have hp_mod := (mem_filter.mp hp_all).2.1
      have hp_res := (mem_filter.mp hp_all).2.2
      have h𝔭_pr := (h𝔭_spec p hp_hi).1
      have h𝔭_norm := (h𝔭_spec p hp_hi).2.1
      have hvec_eq : vecMod q (coordR l (α_of p)) =
          fun i : Fin d => (coordR l (α_of p) i % (q : ℤ)).toNat := rfl
      rw [hvec_eq]
      dsimp [Ω]; split_ifs with hqSj hqSp
      · have hql : q ≠ l := (mem_filter.mp hqSj).2.1
        have hq_ndvd_𝔟 : ¬ q ∣ Ideal.absNorm 𝔟.1 := (mem_filter.mp hqSj).2.2
        have hq_lt_p : q < p := (hq_lt_Q q hqSj).trans hp_gtQ
        have hq_ndvd_p : ¬ q ∣ p := fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hd) (by omega)
        have hq_ndvd_α : ¬ q ∣ Ideal.absNorm (span {α_of p}) := by
          rw [hα_span, map_mul, h𝔭_norm]
          intro hd; rcases hq.dvd_mul.mp hd with h1 | h2
          · exact hq_ndvd_p h1
          · exact hq_ndvd_𝔟 h2
        have hcop_αq : IsCoprime (span {α_of p}) (span {(q : CycR l)}) :=
          isCoprime_of_not_dvd_absNorm hq hq_ndvd_α
        -- Every prime factor of `span {α_of p} = 𝔭_p * 𝔟` is degree-1 and `≠ (l)`!
        have hdeg1_α : ∀ 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors (span {α_of p}),
            (Ideal.absNorm 𝔮).Prime ∧ Ideal.absNorm 𝔮 ≠ l := by
          intro 𝔮 h𝔮
          rw [hα_span] at h𝔮
          have h𝔭_bot : (𝔭_of p hp_hi).1 ≠ ⊥ := nonZeroDivisors.ne_zero (𝔭_of p hp_hi).2
          have h𝔟_bot : 𝔟.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔟.2
          have hrel := UniqueFactorizationMonoid.normalizedFactors_mul h𝔭_bot h𝔟_bot
          rw [hrel, Multiset.mem_add] at h𝔮
          rcases h𝔮 with h1 | h2
          · have h𝔭_irr := (Ideal.prime_of_isPrime h𝔭_bot h𝔭_pr).irreducible
            have hfac1 : UniqueFactorizationMonoid.normalizedFactors (𝔭_of p hp_hi).1 = {(𝔭_of p hp_hi).1} := by
              rw [UniqueFactorizationMonoid.normalizedFactors_irreducible h𝔭_irr, normalize_eq]
            rw [hfac1, Multiset.mem_singleton] at h1
            rw [h1, h𝔭_norm]
            exact ⟨hp_pr, fun he => by rw [he, Nat.mod_self] at hp_mod; exact zero_ne_one hp_mod⟩
          · exact h𝔟_deg1 C 𝔮 h2
        -- Eisenstein reciprocity!
        have heis := eisenstein_reciprocity_deg1 hl2 hq hql hα_prim hcop_αq hdeg1_α
        -- Split `powResIdeal q (𝔭_p * 𝔟) = powResSymb q 𝔭_p * powResIdeal q 𝔟 = 1 * powResIdeal q 𝔟`!
        have h𝔭_bot : (𝔭_of p hp_hi).1 ≠ ⊥ := nonZeroDivisors.ne_zero (𝔭_of p hp_hi).2
        have h𝔟_bot : 𝔟.1 ≠ ⊥ := nonZeroDivisors.ne_zero 𝔟.2
        have hres_split : powResIdeal (q : CycR l) (span {α_of p}) =
            powResSymb (q : CycR l) (𝔭_of p hp_hi).1 * powResIdeal (q : CycR l) 𝔟.1 := by
          rw [hα_span, powResIdeal_mul h𝔭_bot h𝔟_bot,
            powResIdeal_prime (h𝔭_pr) h𝔭_bot]
        obtain ⟨i, hi, hqi⟩ := mem_image.mp (hSj_sub hqSj)
        have hres_p1 : powResSymb (q : CycR l) (𝔭_of p hp_hi).1 = 1 := by
          have hp_ndvd_q : ¬ p ∣ q := fun hd => absurd (Nat.le_of_dvd hq.pos hd) (by omega)
          exact ((h𝔭_spec p hp_hi).2.2 q hp_ndvd_q).mp (hqi ▸ hp_res i (mem_range.mp hi))
        have hres_eq : powResIdeal (α_of p) (span {(q : CycR l)}) = powResIdeal (q : CycR l) 𝔟.1 := by
          rw [← heis, hres_split, hres_p1, one_mul]
        exact not_mem_forbiddenPowRes_of_eq l hq hql hcop_αq hres_eq
      · have hq_not_Bad : q ∉ Bad := hqSp.2.2.1
        have hq_ndvd_𝔟 : ¬ q ∣ Ideal.absNorm 𝔟.1 := fun hd =>
          hq_not_Bad (mem_union_right _ (Nat.mem_primeFactors.mpr
            ⟨hq, dvd_mul_of_dvd_right hd l, (Nat.mul_pos hl.pos h𝔟_norm_pos).ne'⟩))
        have hq_lt_p : q < p := hqQ.trans_lt hp_gtQ
        have hq_ndvd_p : ¬ q ∣ p := fun hd => absurd ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hd) (by omega)
        have hq_ndvd_α : ¬ q ∣ Ideal.absNorm (span {α_of p}) := by
          rw [hα_span, map_mul, h𝔭_norm]
          intro hd; rcases hq.dvd_mul.mp hd with h1 | h2
          · exact hq_ndvd_p h1
          · exact hq_ndvd_𝔟 h2
        exact not_mem_forbiddenSplit_of_coprime l hq (isCoprime_of_not_dvd_absNorm hq hq_ndvd_α)
      · exact notMem_empty _
    -- Apply `arith_large_sieve_nd`
    have hls := arith_large_sieve_nd Q hQ1 (-(B : ℤ)) (2 * B + 1) A hA_box Ω hΩ havoid
    rw [hA_card] at hls
    -- Upper bound numerator `(2 * (2*B + 1) + 6 * Q^2)^d ≤ (8 * C_box + 16)^d * x`
    have hnum_le : (2 * ((2 * B + 1 : ℕ) : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d ≤ (8 * C_box + 16) ^ d * x := by
      have hx_d_ge1 : (1 : ℝ) ≤ x ^ (1 / (d : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
      have hceil_x : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
        have := (Nat.ceil_lt_add_one hx_pos.le).le; linarith
      have h2_d : (2 : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / (d : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity))
          _ = 2 := Real.rpow_one 2
      have hCb_pos : 0 < C_box := hC_box_pos C
      have hB_le : (B : ℝ) ≤ (2 * C_box + 2) * x ^ (1 / (d : ℝ)) := by
        dsimp [B]; push_cast
        have hcb := (Nat.ceil_lt_add_one (show 0 ≤ C_box * (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ)) by positivity)).le
        have hcx : (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * x ^ (1 / (d : ℝ)) := by
          calc (⌈x⌉₊ : ℝ) ^ (1 / (d : ℝ))
              ≤ (2 * x) ^ (1 / (d : ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hceil_x (by positivity)
            _ = (2 : ℝ) ^ (1 / (d : ℝ)) * x ^ (1 / (d : ℝ)) := Real.mul_rpow (by norm_num) hx_pos.le
            _ ≤ 2 * x ^ (1 / (d : ℝ)) := mul_le_mul_of_nonneg_right h2_d (by positivity)
        nlinarith
      have hQ_sq : (Q : ℝ) ^ 2 ≤ x ^ (1 / (d : ℝ)) := by
        have hfl : (Q : ℝ) ≤ x ^ (1 / (2 * (d : ℝ))) := Nat.floor_le (by positivity)
        calc (Q : ℝ) ^ 2 ≤ (x ^ (1 / (2 * (d : ℝ)))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2
          _ = x ^ (1 / (d : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
              congr 1; field_simp [hd_pos.ne']; ring
      have hbase_le : 2 * ((2 * B + 1 : ℕ) : ℝ) + 6 * (Q : ℝ) ^ 2 ≤
          (8 * C_box + 16) * x ^ (1 / (d : ℝ)) := by
        push_cast; nlinarith
      have hxd_pow : (x ^ (1 / (d : ℝ))) ^ d = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
          show 1 / (d : ℝ) * (d : ℝ) = 1 by field_simp [hd_pos.ne'], Real.rpow_one]
      calc (2 * ((2 * B + 1 : ℕ) : ℝ) + 6 * (Q : ℝ) ^ 2) ^ d
          ≤ ((8 * C_box + 16) * x ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase_le d
        _ = (8 * C_box + 16) ^ d * (x ^ (1 / (d : ℝ))) ^ d := mul_pow _ _ d
        _ = (8 * C_box + 16) ^ d * x := by rw [hxd_pow]
    -- Lower bound `hfacND d Ω r ≥ d / r` for `r ≡ 1 (mod l)`, `r ∉ Bad`, `r ≤ Z`
    have hsplit_lb : ∀ r : ℕ, r.Prime → r % l = 1 → r ∉ Bad → r ≤ Z →
        ((d : ℝ) / (r : ℝ)) ≤ hfacND d Ω r := by
      intro r hr hr_mod hrBad hrZ
      have hrSj : r ∉ Sj := fun h => hrBad (mem_union_left _ h)
      have hΩr : Ω r = forbiddenSplit l r := by
        dsimp [Ω]; rw [if_neg hrSj, if_pos ⟨hr, hr_mod, hrBad, hrZ⟩]
      have hcompl := forbiddenSplit_card_compl l hr hr_mod
      have hcard_le : (forbiddenSplit l r).card ≤ r ^ d := by
        have h1 : (forbiddenSplit l r).card ≤ (Fintype.piFinset (fun _ : Fin d => range r)).card :=
          card_le_card (filter_subset _ _)
        simpa using h1
      have hsub_r : (r : ℝ) ^ d - ((Ω r).card : ℝ) = ((r - 1 : ℕ) : ℝ) ^ d := by
        rw [hΩr]
        have : (r ^ d - (forbiddenSplit l r).card : ℕ) = (r - 1) ^ d := hcompl
        have h2 : (((r ^ d - (forbiddenSplit l r).card : ℕ) : ℝ)) = (((r - 1) ^ d : ℕ) : ℝ) := by
          exact_mod_cast this
        rw [Nat.cast_sub hcard_le, Nat.cast_pow, Nat.cast_pow] at h2
        exact h2
      have hcard_r : ((Ω r).card : ℝ) = (r : ℝ) ^ d - ((r - 1 : ℕ) : ℝ) ^ d := by linarith
      unfold hfacND
      rw [hsub_r, hcard_r]
      have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
        have := hr.two_le; exact_mod_cast (by omega : 0 < r - 1)
      have hbern : 1 + (d : ℝ) / ((r - 1 : ℕ) : ℝ) ≤ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ d := by
        have hr_eq : (r : ℝ) / ((r - 1 : ℕ) : ℝ) = 1 + 1 / ((r - 1 : ℕ) : ℝ) := by
          have : (r : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
            have := hr.two_le; exact_mod_cast (by omega : r = r - 1 + 1)
          rw [this]; field_simp [hr1_pos.ne']
        rw [hr_eq]
        have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) by
          linarith [show (0 : ℝ) ≤ 1 / ((r - 1 : ℕ) : ℝ) by positivity]) d
        rwa [mul_one_div] at h1
      have hrew : ((r : ℝ) ^ d - ((r - 1 : ℕ) : ℝ) ^ d) / ((r - 1 : ℕ) : ℝ) ^ d =
          ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ d - 1 := by
        rw [sub_div, div_self (pow_ne_zero d hr1_pos.ne'), div_pow]
      rw [hrew]
      have hle_r : (d : ℝ) / (r : ℝ) ≤ (d : ℝ) / ((r - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hd_pos.le hr1_pos (by
          have := hr.two_le; exact_mod_cast (by omega : r - 1 ≤ r))
      linarith
    have hZ1 : 1 ≤ Z := le_trans (by norm_num) hZ10
    have hdenom_split := sieve_sum_split_of_prod hZ1 Ω hΩ Sj Bad hSj_pr
      subset_union_left hMZ_le hsplit_lb
    have hrank := hRankin Z hZ10 Bad
    -- Lower bound `1 + hfacND d Ω q ≥ l` for every `q ∈ Sj`
    have hSj_ge_l : ∀ q ∈ Sj, (l : ℝ) ≤ 1 + hfacND d Ω q := fun q hqSj => by
      have hq := hSj_pr q hqSj
      have hql : q ≠ l := (mem_filter.mp hqSj).2.1
      have hΩq : Ω q = forbiddenPowRes l q (powResIdeal (q : CycR l) 𝔟.1) := by dsimp [Ω]; rw [if_pos hqSj]
      have hw : ∃ k : ℕ, powResIdeal (q : CycR l) 𝔟.1 = zetaR l ^ k :=
        eq_pow_zetaR_of_pow_l_eq_one (powResIdeal_pow_l _ _)
      obtain ⟨hlt, hl_le⟩ := forbiddenPowRes_card_bounds l hq hql hw
      have hrem_pos : (0 : ℝ) < (q : ℝ) ^ d - ((Ω q).card : ℝ) := by
        rw [hΩq]; exact sub_pos.mpr (by exact_mod_cast hlt)
      have hl_le_r : (l : ℝ) * ((q : ℝ) ^ d - ((Ω q).card : ℝ)) ≤ (q : ℝ) ^ d := by
        rw [hΩq]
        have h1 : ((l * (q ^ d - (forbiddenPowRes l q (powResIdeal (q : CycR l) 𝔟.1)).card) : ℕ) : ℝ) ≤
            ((q ^ d : ℕ) : ℝ) := by exact_mod_cast hl_le
        rw [Nat.cast_mul, Nat.cast_sub hlt.le, Nat.cast_pow] at h1
        exact h1
      unfold hfacND
      rw [show 1 + ((Ω q).card : ℝ) / ((q : ℝ) ^ d - ((Ω q).card : ℝ)) =
          (q : ℝ) ^ d / ((q : ℝ) ^ d - ((Ω q).card : ℝ)) by field_simp [hrem_pos.ne']; ring]
      exact (le_div_iff₀ hrem_pos).mpr hl_le_r
    -- Compare `∏_{q ∈ Sj} l` against `D_Bad = ∏_{r ∈ Bad, r ≡ 1 (mod l)} (1 + d / r)`
    let D_Bad := ∏ r ∈ Bad.filter (fun r => r.Prime ∧ r % l = 1), (1 + (d : ℝ) / (r : ℝ))
    have hD_Bad_pos : 0 < D_Bad := prod_pos fun _ _ => by positivity
    have hD_Bad_le : D_Bad ≤
        (∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))) * D_const C := by
      have hsub : Bad.filter (fun r => r.Prime ∧ r % l = 1) ⊆
          (Sj.filter (fun r => r % l = 1)) ∪
          (((l * Ideal.absNorm 𝔟.1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1)) := by
        intro r hr
        obtain ⟨hrBad, hrpr, hrmod⟩ := mem_filter.mp hr
        rcases mem_union.mp hrBad with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨h1, hrmod⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨h2, hrpr, hrmod⟩)
      have h1 : D_Bad ≤ ∏ r ∈ (Sj.filter (fun r => r % l = 1)) ∪
          (((l * Ideal.absNorm 𝔟.1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1)),
          (1 + (d : ℝ) / (r : ℝ)) := by
        dsimp [D_Bad]
        rw [← Finset.prod_sdiff hsub]
        have hge1 : (1 : ℝ) ≤ ∏ r ∈ (((Sj.filter (fun r => r % l = 1)) ∪
            (((l * Ideal.absNorm 𝔟.1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1))) \
            Bad.filter (fun r => r.Prime ∧ r % l = 1)), (1 + (d : ℝ) / (r : ℝ)) :=
          one_le_prod fun r _ => by linarith [show (0 : ℝ) ≤ (d : ℝ) / (r : ℝ) by positivity]
        nlinarith
      have hdisj : Disjoint (Sj.filter (fun r => r % l = 1))
          (((l * Ideal.absNorm 𝔟.1).primeFactors).filter (fun r => r.Prime ∧ r % l = 1)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        have hrSj := (mem_filter.mp hr1).1
        have hr_l := (mem_filter.mp hrSj).2.1
        have hr_𝔟 := (mem_filter.mp hrSj).2.2
        have hr_pr := (mem_filter.mp hr2).2.1
        have hr_dvd := Nat.dvd_of_mem_primeFactors (mem_filter.mp hr2).1
        rcases hr_pr.dvd_mul.mp hr_dvd with h1' | h2'
        · exact hr_l ((Nat.prime_dvd_prime_iff_eq hr_pr hl).mp h1')
        · exact hr_𝔟 h2'
      rw [Finset.prod_union hdisj] at h1
      exact h1
    have hratio_ge : (2 : ℝ) ^ Sj.card * (∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))) ≤
        ∏ q ∈ Sj, (1 + hfacND d Ω q) := by
      have hfactor_le : ∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ)) ≤
          ∏ r ∈ Sj, (3 / 2 : ℝ) := by
        have hsub : Sj.filter (fun r => r % l = 1) ⊆ Sj := filter_subset _ _
        calc ∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))
            ≤ ∏ _r ∈ Sj.filter (fun r => r % l = 1), (3 / 2 : ℝ) := by
              refine prod_le_prod (fun _ _ => by positivity) fun r hr => ?_
              have hrpr := hSj_pr r (mem_filter.mp hr).1
              have hrmod := (mem_filter.mp hr).2
              -- Since `l` is odd prime and `r` is prime with `r ≡ 1 (mod l)`, `r ≥ 2 * l + 1`!
              have hr_ge : 2 * l + 1 ≤ r := by
                set q_rl : ℕ := r / l
                have hdiv : r = l * q_rl + 1 := by
                  have h := Nat.div_add_mod r l
                  rw [hrmod] at h; exact h.symm
                have hq0 : q_rl ≠ 0 := fun h0 => by
                  rw [h0, mul_zero, zero_add] at hdiv; have := hrpr.two_le; omega
                have hq1 : q_rl ≠ 1 := fun h1 => by
                  have hr_eq : r = l + 1 := by rw [h1, mul_one] at hdiv; exact hdiv
                  have hl_odd : l % 2 = 1 := by have := hl.eq_two_or_odd; omega
                  have hr_even : 2 ∣ r := ⟨(l + 1) / 2, by omega⟩
                  have hr2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrpr).mp hr_even
                  omega
                have hq2 : 2 ≤ q_rl := Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hq0) (Ne.symm hq1)
                nlinarith
              have h1 : (2 * (d : ℝ)) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 * d ≤ r)
              have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpr.pos
              have hhalf : (d : ℝ) / (r : ℝ) ≤ 1 / 2 :=
                (div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
              linarith
          _ ≤ ∏ _r ∈ Sj, (3 / 2 : ℝ) := by
              rw [prod_const, prod_const]
              exact pow_le_pow_right₀ (by norm_num) (card_le_card hsub)
      have hl3 : (3 : ℝ) ≤ (l : ℝ) := by have := hl.two_le; exact_mod_cast (by omega : 3 ≤ l)
      calc (2 : ℝ) ^ Sj.card * (∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ)))
          ≤ (2 : ℝ) ^ Sj.card * (∏ _r ∈ Sj, (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hfactor_le (by positivity)
        _ = (3 : ℝ) ^ Sj.card := by rw [prod_const, ← mul_pow]; norm_num
        _ ≤ (l : ℝ) ^ Sj.card := pow_le_pow_left₀ (by norm_num) hl3 _
        _ = ∏ _q ∈ Sj, (l : ℝ) := (prod_const _).symm
        _ ≤ ∏ q ∈ Sj, (1 + hfacND d Ω q) := prod_le_prod (fun _ _ => by positivity) hSj_ge_l
    have h2Sj : (2 : ℝ) ^ j / (2 : ℝ) ^ (E_cls C) ≤ (2 : ℝ) ^ Sj.card := by
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hSj_card
    have hD_const_pos : 0 < D_const C := prod_pos fun _ _ => by positivity
    have hdenom_lb : (c_l / (5 * (d : ℝ))) * (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) * Real.log x ≤
        ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p := by
      have hfac_ratio : (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) ≤
          (∏ q ∈ Sj, (1 + hfacND d Ω q)) / D_Bad := by
        rw [le_div_iff₀ hD_Bad_pos]
        calc (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) * D_Bad
            ≤ (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) *
              ((∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))) * D_const C) :=
              mul_le_mul_of_nonneg_left hD_Bad_le (by positivity)
          _ = ((2 : ℝ) ^ j / (2 : ℝ) ^ (E_cls C)) *
              (∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))) := by
              field_simp [hD_const_pos.ne']
          _ ≤ (2 : ℝ) ^ Sj.card * (∏ r ∈ Sj.filter (fun r => r % l = 1), (1 + (d : ℝ) / (r : ℝ))) :=
              mul_le_mul_of_nonneg_right h2Sj (prod_nonneg fun _ _ => by positivity)
          _ ≤ ∏ q ∈ Sj, (1 + hfacND d Ω q) := hratio_ge
      calc (c_l / (5 * (d : ℝ))) * (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) * Real.log x
          = ((2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C))) * (c_l * ((1 / (5 * (d : ℝ))) * Real.log x)) := by ring
        _ ≤ ((∏ q ∈ Sj, (1 + hfacND d Ω q)) / D_Bad) * (c_l * Real.log (Z : ℝ)) :=
            mul_le_mul hfac_ratio (mul_le_mul_of_nonneg_left hlogZ hc_l.le)
              (by positivity) (div_nonneg (prod_nonneg fun q hq => by
                linarith [hfacND_nonneg Ω q (hΩ q (hSj_pr q hq))]) hD_Bad_pos.le)
        _ = (∏ q ∈ Sj, (1 + hfacND d Ω q)) * ((c_l * Real.log (Z : ℝ)) / D_Bad) := by ring
        _ ≤ (∏ q ∈ Sj, (1 + hfacND d Ω q)) *
            (∑ m ∈ (Icc 1 Z).filter (fun m => Squarefree m ∧ ∀ r ∈ m.primeFactors, r % l = 1 ∧ r ∉ Bad),
              ∏ r ∈ m.primeFactors, ((d : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hrank (prod_nonneg fun q hq => by
              linarith [hfacND_nonneg Ω q (hΩ q (hSj_pr q hq))])
        _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree, ∏ p ∈ q.primeFactors, hfacND d Ω p := hdenom_split
    have hcomb : (PC.card : ℝ) *
        ((c_l / (5 * (d : ℝ))) * (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) * Real.log x) ≤
        (8 * C_box + 16) ^ d * x :=
      (mul_le_mul_of_nonneg_left hdenom_lb (Nat.cast_nonneg _)).trans (hls.trans hnum_le)
    rw [← mul_div_assoc, div_le_div_iff₀ hx_pos (by positivity)]
    have hcoeff_pos : 0 < (c_l / (5 * (d : ℝ))) / (D_const C * (2 : ℝ) ^ (E_cls C)) := by positivity
    have hcomb' : ((PC.card : ℝ) * Real.log x * (2 : ℝ) ^ j) *
        ((c_l / (5 * (d : ℝ))) / (D_const C * (2 : ℝ) ^ (E_cls C))) ≤ (8 * C_box + 16) ^ d * x := by
      calc ((PC.card : ℝ) * Real.log x * (2 : ℝ) ^ j) *
            ((c_l / (5 * (d : ℝ))) / (D_const C * (2 : ℝ) ^ (E_cls C)))
          = (PC.card : ℝ) *
            ((c_l / (5 * (d : ℝ))) * (2 : ℝ) ^ j / (D_const C * (2 : ℝ) ^ (E_cls C)) * Real.log x) := by ring
        _ ≤ (8 * C_box + 16) ^ d * x := hcomb
    have hfinal := (le_div_iff₀ hcoeff_pos).mpr hcomb'
    have hrew_rhs : (8 * C_box + 16) ^ d * x /
        ((c_l / (5 * (d : ℝ))) / (D_const C * (2 : ℝ) ^ (E_cls C))) = K_cls C * x := by
      dsimp [K_cls, C_box]
      field_simp [hc_l.ne', hd_pos.ne', hD_const_pos.ne']
    linarith
  have hsub_all : P_all ⊆ P_lo ∪ P_hi := fun p hp => by
    by_cases hle : p ≤ Q
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, hle⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, by omega⟩)
  have hcard_all : (P_all.card : ℝ) ≤ (P_lo.card : ℝ) + (P_hi.card : ℝ) := by
    exact_mod_cast (card_le_card hsub_all).trans (card_union_le P_lo P_hi)
  calc (P_all.card : ℝ) * (Real.log x / x)
      ≤ ((P_lo.card : ℝ) + (P_hi.card : ℝ)) * (Real.log x / x) :=
        mul_le_mul_of_nonneg_right hcard_all (by positivity)
    _ = (P_lo.card : ℝ) * (Real.log x / x) +
        ∑ C : ClassGroup (CycR l), ((P_hi.filter (fun p => clsOf p = C)).card : ℝ) * (Real.log x / x) := by
        rw [add_mul, hhi_sum, sum_mul]
    _ ≤ 1 / (2 : ℝ) ^ j + ∑ C : ClassGroup (CycR l), K_cls C / (2 : ℝ) ^ j :=
        add_le_add hlo_bound (sum_le_sum fun C _ => hper_cls C)
    _ = C_tot / (2 : ℝ) ^ j := by dsimp [C_tot]; rw [← sum_div, add_div]

end CaseOddPrime

end Erdos980Main

/-- Elliott's 1967/68 tail estimate for prime exponents `l`:
    `OMA.R_Erdos980_erdos_980_R1.H2`. -/
theorem e980_sol_h2 : OMA.R_Erdos980_erdos_980_R1.H2 := by
  intro l hl
  by_cases hl2 : l = 2
  · subst hl2
    exact Erdos980H2.tail_of_sieve_pattern_bound Nat.prime_two Erdos980Main.sieve_pattern_bound_two
  · exact Erdos980H2.tail_of_sieve_pattern_bound hl (Erdos980Main.sieve_pattern_bound_odd_l hl hl2)
end OMAWrap_H2

-- === H1 (proofs/Erdos980.erdos_980.R1.H1.lean; 4 unclosed noncomputable sections closed) ===
section OMAWrap_H1
/-!
# Erdős 980: fixed-pattern natural densities

The density for an exact pattern is the difference of two consecutive
complete-splitting densities. For a monic integer polynomial the latter
density is the reciprocal of the degree of its rational splitting field.
We prove this using the prime-ideal Euler product and the prime ideal theorem.

## Attribution

The Wiener–Ikehara argument comes from Alex Kontorovich, Terence Tao, and
the PrimeNumberTheoremAnd contributors, used under the Apache License 2.0.
Upstream source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807

The source files are Mathlib/Algebra/Notation/Support.lean,
Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean,
Sobolev.lean, Fourier.lean, SmoothExistence.lean, and Wiener.lean.
The Lean 4.33.1 adaptation was taken from the Open Math Agents proof
Erdos980.erdos_980.variants.erdos_two.R1.H1.lean, credited to @marcusbuffett
and based on the merged Erdős 981 port. That port merged the imports, removed
blueprint annotations and attributes, made continuity and monotonicity arguments
explicit, and rewrote second_fourier and limiting_cor_aux for the pinned toolchain.
This proof uses the excerpt through vonMangoldt_cheby and the Trunc981.count_of_theta
counting argument from the same port.

The prime-ideal Euler product section is adapted from the AINTLIB Chebotarev
project by Chris Birkbeck and contributors, under the Apache License 2.0.
Source: https://github.com/CBirkbeck/AINTLIB/blob/3a12c285e396eab5098f83d7473f97bdd0e40060/projects/Chebotarev/CebotarevDensity/NumberFieldEulerProduct.lean
The Lean 4.33.1 port omits the rational-prime Euler product, auxiliary results
about symmetric powers, and the separate module imports.

The geometry-of-numbers sections adapt LatticePointCount, NormLeOneLipschitz, and
the effective-count portion of IdealCongruenceCount from the same project,
revision 704647c8c297b512f136708498f45ec5ceea0aaf (Apache License 2.0).

The logarithmic derivative section adapts the prime-power expansion in Chris Birkbeck’s
DedekindResidue.ExplicitFormula.PrimeSide, copyright 2026 Chris Birkbeck,
Apache License 2.0, AINTLIB revision c3bc9bfafaf32cf281da174a7ec287c1e56acc99.

The consecutive-pattern subtraction is adapted from @Ciphore's Open Math Agents
reduction `Erdos980.erdos_980.R1.H1.R1.lean` (Apache License 2.0,
https://www.apache.org/licenses/LICENSE-2.0). The ideal-count summation uses the proof in Mathlib.NumberTheory.NumberField.DedekindZeta
by Xavier Roblot (Apache License 2.0). The log Euler product and boundary nonvanishing arguments are
adapted from Mathlib.NumberTheory.LSeries.Nonvanishing, copyright 2024 Michael
Stoll, authors Michael Stoll and David Loeffler (Apache License 2.0). The degree comparison uses the
2-adic valuation of the field norm.
-/

-- Ported from PrimeNumberTheoremAnd: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean, Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp

theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

end PNTX_Wiener

noncomputable section

namespace Elliott

open Polynomial Filter
open scoped Topology Classical

def patternPoly (R : Type*) [CommRing R] (k i : ℕ) : R[X] :=
  cyclotomic k R * ∏ j ∈ Finset.range i, (X ^ k - C (Nat.nth Nat.Prime j : R))

theorem map_patternPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k i : ℕ) :
    (patternPoly R k i).map f = patternPoly S k i := by
  simp [patternPoly, map_cyclotomic, Polynomial.map_prod]

theorem patternPoly_monic {R : Type*} [CommRing R] (k i : ℕ) (hk : 0 < k) :
    (patternPoly R k i).Monic :=
  (cyclotomic.monic k R).mul (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_pow_sub_C _ hk.ne')

theorem splits_patternPoly {K : Type*} [Field K] (k i : ℕ) (hk : 0 < k) :
    (patternPoly K k i).Splits ↔ (cyclotomic k K).Splits ∧
      ∀ j < i, (X ^ k - C (Nat.nth Nat.Prime j : K)).Splits := by
  have hn (j : ℕ) := X_pow_sub_C_ne_zero hk (Nat.nth Nat.Prime j : K)
  simp only [patternPoly, splits_mul (cyclotomic_ne_zero k K)
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn j), splits_prod_iff (fun j _ ↦ hn j),
    Finset.mem_range]

theorem root_of_binomial_splits {K : Type*} [Field K] {a : K} {k : ℕ} (hk : 0 < k)
    (hs : (X ^ k - C a).Splits) : ∃ y : K, y ^ k = a := by
  obtain ⟨y, hy⟩ := hs.exists_eval_eq_zero (by rw [degree_X_pow_sub_C hk]; exact_mod_cast hk.ne')
  exact ⟨y, by simpa [sub_eq_zero] using hy⟩

/-- Taking the norm and applying the 2-adic valuation to both sides gives the divisibility. -/
theorem dvd_degree_of_root_two (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    {k : ℕ} {y : K} (hy : y ^ k = 2) : k ∣ Module.finrank ℚ K := by
  have he : Algebra.norm ℚ y ^ k = (2 : ℚ) ^ Module.finrank ℚ K := by
    rw [← map_pow, hy, ← Algebra.norm_algebraMap]
    norm_num
  have hv := congrArg (padicValRat 2) he
  have htwo : padicValRat 2 2 = 1 := padicValRat.self (by decide : 1 < 2)
  rw [padicValRat.pow, padicValRat.pow, htwo, mul_one] at hv
  exact Int.natCast_dvd_natCast.mp ⟨_, hv.symm⟩

def fieldDegree (k i : ℕ) := Module.finrank ℚ (patternPoly ℚ k i).SplittingField

def splittingDegree (f : ℚ[X]) := Module.finrank ℚ f.SplittingField

theorem degree_zero (k : ℕ) (hk : 0 < k) : fieldDegree k 0 = k.totient := by
  have : NeZero k := ⟨hk.ne'⟩
  have : NeZero (k : ℚ) := ⟨by exact_mod_cast hk.ne'⟩
  change splittingDegree (patternPoly ℚ k 0) = _
  rw [show patternPoly ℚ k 0 = cyclotomic k ℚ by simp [patternPoly]]
  have hc := CyclotomicField.isCyclotomicExtension k ℚ
  exact @IsCyclotomicExtension.finrank k _ ℚ (CyclotomicField k ℚ) _ _ _ _ hc
    (Polynomial.cyclotomic.irreducible_rat hk)

theorem dvd_degree_succ (k i : ℕ) (hk : 0 < k) : k ∣ fieldDegree k (i + 1) := by
  let K := (patternPoly ℚ k (i + 1)).SplittingField
  have hs : (patternPoly K k (i+1)).Splits := by
    rw [← map_patternPoly (algebraMap ℚ K)]
    exact SplittingField.splits _
  have hb := ((splits_patternPoly _ _ hk).mp hs).2 0 (Nat.zero_lt_succ _)
  obtain ⟨y, hy⟩ := root_of_binomial_splits hk hb
  exact dvd_degree_of_root_two K (y := y) (by simpa [Nat.nth_prime_zero_eq_two] using hy)

theorem degree_pos (k i : ℕ) : 0 < fieldDegree k i :=
  Module.finrank_pos

theorem degree_strict (k : ℕ) (hk : 2 ≤ k) : fieldDegree k 0 < fieldDegree k 1 := by
  rw [degree_zero k (by omega)]
  exact (Nat.totient_lt k (by omega)).trans_le
    (Nat.le_of_dvd (degree_pos k 1) (dvd_degree_succ k 0 (by omega)))


theorem splits_mod_prime_iff (k i p : ℕ) (hp : p.Prime) (hk : 2 ≤ k) (hpk : ¬ p ∣ k) :
    (patternPoly (ZMod p) k i).Splits ↔ p % k = 1 ∧
      ∀ j < i, ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime j : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (k : ZMod p) := ⟨(ZMod.natCast_eq_zero_iff k p).not.mpr hpk⟩
  have hk' : 0 < k := by omega
  have hmod : p % k = 1 ↔ k ∣ p - 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_le]
    change p % k = 1 ↔ 1 % k = p % k
    rw [Nat.mod_eq_of_lt (by omega : 1 < k)]
    exact eq_comm
  rw [splits_patternPoly k i hk', hmod]
  constructor
  · rintro ⟨hc, hb⟩
    obtain ⟨z, hz⟩ := hc.exists_eval_eq_zero (degree_cyclotomic_pos k _ hk').ne'
    have hprim := (isRoot_cyclotomic_iff.mp hz)
    have hu := hprim.isUnit_unit hk'.ne'
    refine ⟨hu.dvd_of_pow_eq_one _ ?_, fun j hj ↦ root_of_binomial_splits hk' (hb j hj)⟩
    rw [← ZMod.card_units p]
    exact pow_card_eq_one
  · rintro ⟨hd, hr⟩
    obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    have hd' : k ∣ orderOf g := hg ▸ hd
    have hu := IsPrimitiveRoot.iff_orderOf.mpr
      (orderOf_pow_orderOf_div (orderOf_pos g).ne' hd')
    have hprim := IsPrimitiveRoot.coe_units_iff.mpr hu
    refine ⟨?_, fun j hj ↦ (hr j hj).elim fun _ hy ↦ X_pow_sub_C_splits_of_isPrimitiveRoot hprim hy⟩
    exact (X_pow_sub_one_splits hprim).of_dvd (X_pow_sub_C_ne_zero hk' 1)
      (cyclotomic.dvd_X_pow_sub_one k _)

def primeCount (P : ℕ → Prop) (x : ℝ) : ℝ :=
  ((Nat.primesBelow ⌈x⌉₊).filter P).card

def upward (k i p : ℕ) : Prop :=
  p % k = 1 ∧ ∀ j < i, ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime j : ZMod p)

/-- A finite initial segment of primes contributes zero on the density scale. -/
theorem density_congr {P Q : ℕ → Prop} {B : ℕ}
    (h : ∀ p, p.Prime → B < p → (P p ↔ Q p)) {c : ℝ}
    (hQ : Tendsto (fun x ↦ primeCount Q x * (Real.log x / x)) atTop (𝓝 c)) :
    Tendsto (fun x ↦ primeCount P x * (Real.log x / x)) atTop (𝓝 c) := by
  let small (A : ℕ → Prop) := ((Nat.primesBelow (B+1)).filter A).card
  have counts (A : ℕ → Prop) (x : ℝ) (hx : (B+1 : ℕ) ≤ ⌈x⌉₊) :
      primeCount A x = (small A : ℝ) + primeCount (fun p ↦ A p ∧ B < p) x := by
    let S := (Nat.primesBelow ⌈x⌉₊).filter A
    have hs : S.filter (fun p ↦ p ≤ B) = (Nat.primesBelow (B+1)).filter A := by
      ext p
      simp only [S, Finset.mem_filter, Nat.mem_primesBelow]
      constructor
      · rintro ⟨⟨⟨_, hp⟩, ha⟩, hb⟩
        exact ⟨⟨by omega, hp⟩, ha⟩
      · rintro ⟨⟨hb, hp⟩, ha⟩
        exact ⟨⟨⟨by omega, hp⟩, ha⟩, by omega⟩
    have hl : S.filter (fun p ↦ ¬p ≤ B) = (Nat.primesBelow ⌈x⌉₊).filter
        (fun p ↦ A p ∧ B < p) := by
      ext p
      simp [S, and_assoc]
    have hh := Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p ≤ B)
    rw [hs, hl] at hh
    unfold primeCount
    norm_cast
    dsimp only [S] at hh
    dsimp only [small]
    convert! hh.symm using 2
    congr 1
    ext p
    simp
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hc := hQ.add (hlog.const_mul ((small P : ℝ) - small Q))
  simp only [mul_zero, add_zero] at hc
  apply hc.congr'
  filter_upwards [eventually_ge_atTop ((B+1 : ℕ) : ℝ)] with x hx
  have hceil := Nat.ceil_le_ceil hx
  rw [Nat.ceil_natCast] at hceil
  have he : primeCount (fun p ↦ P p ∧ B < p) x = primeCount (fun p ↦ Q p ∧ B < p) x := by
    unfold primeCount
    congr 2
    ext p
    by_cases hp : p ∈ Nat.primesBelow ⌈x⌉₊
    · by_cases hl : B < p
      · simp [hp, hl, h p (Nat.mem_primesBelow.mp hp).2 hl]
      · simp [hl]
    · simp [hp]
  rw [counts P x hceil, counts Q x hceil, he]
  ring


/-- The outstanding input: density of primes over which a monic integer polynomial
splits into linear factors. The degree is that of its rational splitting field. -/
def polynomialSplittingDensity : Prop := ∀ f : ℤ[X], f.Monic →
  Tendsto (fun x : ℝ ↦ primeCount (fun p ↦ (f.map (Int.castRingHom (ZMod p))).Splits) x *
    (Real.log x / x)) atTop (𝓝 (1 / (splittingDegree (f.map (Int.castRingHom ℚ)) : ℝ)))

theorem upward_density (hd : polynomialSplittingDensity) (k i : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun x : ℝ ↦ primeCount (upward k i) x * (Real.log x / x)) atTop
      (𝓝 (1 / (fieldDegree k i : ℝ))) := by
  have hh := hd (patternPoly ℤ k i) (patternPoly_monic k i (by omega))
  simp only [map_patternPoly] at hh
  exact density_congr (B := k) (fun p hp hkp ↦
    (splits_mod_prime_iff k i p hp hk (fun h ↦ hkp.not_ge (Nat.le_of_dvd (by omega) h))).symm) hh

theorem upward_succ (k i p : ℕ) : upward k (i+1) p ↔ upward k i p ∧
    ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime i : ZMod p) := by
  simp only [upward, Nat.forall_lt_succ_right, and_assoc]

theorem count_difference (k i : ℕ) (x : ℝ) :
    primeCount (fun p ↦ upward k i p ∧ ¬ ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime i : ZMod p)) x =
      primeCount (upward k i) x - primeCount (upward k (i+1)) x := by
  let r (p : ℕ) := ∃ y : ZMod p, y ^ k = (Nat.nth Nat.Prime i : ZMod p)
  have hh := Finset.card_filter_add_card_filter_not
    (s := (Nat.primesBelow ⌈x⌉₊).filter (upward k i)) r
  simp only [Finset.filter_filter] at hh
  have he : (Nat.primesBelow ⌈x⌉₊).filter (fun p ↦ upward k i p ∧ r p) =
      (Nat.primesBelow ⌈x⌉₊).filter (upward k (i+1)) := by
    ext p
    simp only [Finset.mem_filter, upward_succ, r]
  rw [he] at hh
  unfold primeCount
  apply eq_sub_of_add_eq'
  norm_cast
  simpa [r] using hh

theorem erdos980_of_polynomialSplittingDensity (hd : polynomialSplittingDensity) :
    OMA.R_Erdos980_erdos_980_R1.H1 := by
  intro k hk
  let c (i : ℕ) := 1 / (fieldDegree k i : ℝ)
  refine ⟨fun i ↦ c i - c (i+1), sub_pos.mpr ?_, fun i ↦ ?_⟩
  · exact one_div_lt_one_div_of_lt (by exact_mod_cast degree_pos k 0)
      (by exact_mod_cast degree_strict k hk)
  · apply ((upward_density hd k i hk).sub (upward_density hd k (i+1) hk)).congr
    intro x
    rw [← sub_mul, ← count_difference]
    simp [primeCount, upward, and_assoc]


section AnalyticContinuation

open Asymptotics MeasureTheory Complex

/-- Summatory function with the zero coefficient omitted, as in Mathlib's L-series. -/
def summatory (b : ℕ → ℂ) (t : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n

private theorem summatory_zero {t : ℝ} (ht : t < 1) (b : ℕ → ℂ) : summatory b t = 0 := by
  simp [summatory, Nat.floor_eq_zero.mpr ht]

/-- Mellin continuation of a Dirichlet series with a power bound on its signed partial sums. -/
theorem continuation_of_summatory_bound (b : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hB : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, b j) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | r < s.re} ∧
      ∀ s : ℂ, r < s.re → LSeriesSummable b s → G s = LSeries b s := by
  let B := summatory b
  have htop : B =O[atTop] (fun t : ℝ ↦ t ^ r) :=
    (hB.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    have hc : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Set.Ici 0) :=
      continuousOn_const.locallyIntegrableOn measurableSet_Ici
    change LocallyIntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 ⌊t⌋₊, b j) _
    simpa only [one_mul] using
      (locallyIntegrableOn_mul_sum_Icc b (m := 1) (le_refl (0 : ℝ)) hc).mono_set Set.Ioi_subset_Ici_self
  have hbot (u : ℝ) : B =O[𝓝[>] 0] fun t : ℝ ↦ t ^ u := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [(eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht
    change ‖summatory b t‖ ≤ 1 * ‖t ^ u‖
    rw [summatory_zero ht, norm_zero, one_mul]
    exact norm_nonneg _
  refine ⟨fun s ↦ s * mellin B (-s), ?_, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const continuous_re)
    intro s hs
    have hd : DifferentiableAt ℂ (mellin B) (-s) :=
      mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := (-s).re - 1) hloc
        (by simpa using htop) (by simpa using hs) (hbot _) (by linarith)
    exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt
  · intro s hs hsum
    rw [LSeries_eq_mul_integral b hr hs hsum hB]
    unfold mellin
    simp only [smul_eq_mul]
    rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
    have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) (f := fun t : ℝ ↦ (t : ℂ) ^ (-s-1) * B t)
      measurableSet_Ioi (show Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 from fun t ht ↦ lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (Set.mem_Ici.mp ht))
      (fun t ht ↦ by simp [B, summatory_zero (lt_of_not_ge ht.2)])
    rw [he]
    apply congrArg (s * ·)
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    rw [neg_add']
    exact mul_comm _ _

open NumberField Ideal

/-- Dedekind zeta converges absolutely in its classical right half-plane. -/
theorem dedekind_summable (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s := by
  let a (n : ℕ) : ℝ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  have hlim : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, a k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_le, a, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hh : LSeriesSummable (fun n ↦ (a n : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
      (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  simpa [a] using hh

/-- A power saving for the centered ideal count gives a holomorphic continuation
of Dedekind zeta after subtracting its simple pole. -/
theorem dedekind_continuation_of_power_saving (K : Type*) [Field K] [NumberField K]
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hB : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n,
      ((Nat.card {I : Ideal (𝓞 K) // absNorm I = j} : ℂ) - (dedekindZeta_residue K : ℂ))) =O[atTop]
      fun n ↦ (n : ℝ) ^ r) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | r < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s - 1) := by
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  let κ : ℂ := dedekindZeta_residue K
  let b : ℕ → ℂ := a - κ • (1 : ℕ → ℂ)
  have hb (n : ℕ) : b n = a n - κ := by simp [b]
  obtain ⟨G, hG, hEq⟩ := continuation_of_summatory_bound b hr (by simpa only [hb] using hB)
  refine ⟨fun s ↦ G s + κ * riemannZeta₀ s, fun s hs ↦
    (hG s hs).add (analyticAt_const.mul (differentiable_riemannZeta₀.analyticAt s)), fun s hs ↦ ?_⟩
  have ha := dedekind_summable K hs
  have hc := (LSeriesSummable_one_iff.mpr hs).smul κ
  change G s + κ * riemannZeta₀ s = _
  rw [hEq s (hr'.trans hs) (ha.sub hc)]
  change LSeries (a - κ • (1 : ℕ → ℂ)) s + κ * riemannZeta₀ s = LSeries a s - κ / (s-1)
  rw [LSeries_sub ha hc, LSeries_smul, LSeries_one_eq_riemannZeta hs,
    riemannZeta_eq_inv_sub_add (fun e ↦ by simp [e] at hs), div_eq_mul_inv]
  ring

/-- The three-four-one inequality for one Euler factor, from the Taylor series for the log. -/
private theorem euler_factor_log_nonneg {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ = 1) :
      0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
  have hac₀ : ‖(a : ℂ)‖ < 1 := by
    simpa only [Complex.norm_of_nonneg ha₀] using ha₁
  have hac₁ : ‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
  have hac₂ : ‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
    sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
    convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
    ring

/-- Three related absolutely converging log Euler products satisfy the
inequality used in the boundary nonvanishing argument. -/
theorem euler_product_norm_ge_one {ι : Type*} (a : ι → ℝ) (z : ι → ℂ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i < 1) (hz : ∀ i, ‖z i‖ = 1)
    (hs₀ : Summable (fun i ↦ -log (1 - (a i : ℂ))))
    (hs₁ : Summable (fun i ↦ -log (1 - (a i : ℂ) * z i)))
    (hs₂ : Summable (fun i ↦ -log (1 - (a i : ℂ) * z i ^ 2))) :
    1 ≤ ‖exp (∑' i, -log (1 - (a i : ℂ))) ^ 3 *
      exp (∑' i, -log (1 - (a i : ℂ) * z i)) ^ 4 *
      exp (∑' i, -log (1 - (a i : ℂ) * z i ^ 2))‖ := by
  have h₀ := (hasSum_re hs₀.hasSum).summable.mul_left 3
  have h₁ := (hasSum_re hs₁.hasSum).summable.mul_left 4
  have h₂ := (hasSum_re hs₂.hasSum).summable
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum hs₀, re_tsum hs₁, re_tsum hs₂, ← tsum_mul_left, ← tsum_mul_left,
    ← h₀.tsum_add h₁, ← (h₀.add h₁).tsum_add h₂]
  exact tsum_nonneg fun i ↦ euler_factor_log_nonneg (ha i) (ha' i) (hz i)

/-- De la Vallée Poussin's boundary argument, for use with a continued zeta function.
The three-factor inequality is the arithmetic input from the Euler product. -/
theorem boundary_nonvanishing (Z : ℂ → ℂ) (t : ℝ)
    (hpole : (fun x : ℝ ↦ Z (1+x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x)
    (hd : DifferentiableAt ℂ Z (1 + I*t)) (hc : ContinuousAt Z (1 + 2*I*t))
    (hprod : ∀ x : ℝ, 0 < x →
      1 ≤ ‖Z (1+x)^3 * Z (1+x+I*t)^4 * Z (1+x+2*I*t)‖) : Z (1+I*t) ≠ 0 := by
  intro hz
  have hzero : (fun x : ℝ ↦ Z (1+x+I*t)) =O[𝓝[>] 0] fun x ↦ (x : ℂ) := by
    simp_rw [add_comm (1 : ℂ), add_assoc]
    have h := hd.hasDerivAt
    rw [← zero_add (1 + _)] at h
    simpa only [zero_add, hz, sub_zero] using
      (Complex.isBigO_comp_ofReal_nhds
        (h.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
  have hreg : (fun x : ℝ ↦ Z (1+x+2*I*t)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
    apply IsBigO.mono _ nhdsWithin_le_nhds
    simp_rw [add_comm (1 : ℂ), add_assoc]
    rw [← zero_add (1 + _)] at hc
    exact (hc.comp (f := fun x : ℝ ↦ x + (1 + 2*I*t)) (x := 0) (by fun_prop)).tendsto.isBigO_one ℂ
  have hcancel (x : ℝ) : ((1/x)^3*x^4*1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num
    · have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
      field_simp
  have hlo : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0]
      fun x : ℝ ↦ Z (1+x)^3 * Z (1+x+I*t)^4 * Z (1+x+2*I*t) :=
    IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx ↦
      (norm_one (α := ℝ)).symm ▸ hprod x hx)
  have h := ((hpole.pow 3).mul (hzero.pow 4)).mul hreg
  simp only [hcancel] at h
  have hh := (hlo.trans h).norm_right
  simp only [norm_real] at hh
  exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero)
    (hh.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))

end AnalyticContinuation

end Elliott

/-
# Generic number-field Euler-product infrastructure

The analytic number-field machinery for `ζ_K(s) = Σ_𝔞 N𝔞^{-s} = ∏_𝔭
(1 - N𝔭^{-s})^{-1}` and the per-prime-power decomposition used by
the Chebotarev cyclotomic and abelian cases.

Originally developed in `flt-regular-bernoulli`; portable to this
project unchanged (depends only on mathlib).
-/



noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

/- ### Sub-lemmas for `dedekindZeta_eq_tprod_primeIdeal`: the finite Euler-factor identity

The proof multiplies finitely many geometric series, one per prime `𝔭 ∈ S`, accumulating the
exponent of each `𝔭` into a vector `e : ↥S → ℕ`. The next two private lemmas implement the
inductive step: `insertPiEquiv` re-indexes exponent vectors over `insert a s` as a pair
`(e a, e|_s)`, and `prodInsertAttach` splits the corresponding product accordingly. -/

/-- Re-index exponent vectors on `insert a s` as `(value at a, restriction to s)`. -/
private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

/-- `∏_{i ∈ insert a s} g i ^ e i` splits off the factor at `a`, the rest re-indexed via
`insertPiEquiv`. -/
private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

/- Sharifi, *Algebraic Number Theory*, Prop. 7.1.9 (p. 139), applied to ideals:

> "Let `S` be a finite set of prime numbers and `I_S` be the semigroup they generate. Then
> `∏_{p ∈ S} (1 − p^{-s})^{-1} = Σ_{n ∈ I_S} n^{-s}`."

For ideals, `I_S` is the multiplicative semigroup generated by the primes `𝔭 ∈ S`, i.e. the
ideals `∏_𝔭 𝔭^{e 𝔭}` indexed by exponent vectors `e : S →₀ ℕ`. The product of the geometric
Euler factors equals the sum over these exponent vectors; `absNorm_prod_pow_of_primeIdeal`
identifies the summand with the ideal norm `N(∏_𝔭 𝔭^{e 𝔭})^{-s}`.
-/

/-- Combinatorial heart of the finite Euler-factor identity: for `‖g i‖ < 1`,
`∏ i ∈ s, (1 - g i)⁻¹` is the norm-summable `tsum` over exponent vectors of `∏ i, g i ^ e i`. -/
private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

/-- `∏ i ∈ S, (m i : ℂ) ^ z = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z`. -/
private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

/-- For `1 < Re s`, the ratio `N𝔭^{-s}` of a nonzero prime ideal has norm `< 1` (since `N𝔭 ≥ 2`). -/
lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

/-- The norm of `∏_𝔭 𝔭^{e 𝔭}` factors as `∏_𝔭 (N𝔭)^{e 𝔭}`. -/
theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

/-- `∏_𝔭 N𝔭^{-(e 𝔭)·s} = (N(∏_𝔭 𝔭^{e 𝔭}))^{-s}`. -/
theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

/- ### Sub-lemmas for `dedekindZeta_eq_tprod_primeIdeal`: the `S ↑ ⊤` limit (Sharifi 7.1.12)

Following Sharifi 7.1.12 (p. 140), the prime-ideal Euler product is the limit, over an
increasing finite set `S` of prime ideals, of the finite Euler products
`∏_{𝔭 ∈ S} (1 - N𝔭^{-s})^{-1}`. By `prod_eulerFactor_eq_tsum_exponentVector` and
`prod_absNorm_cpow_eq_absNorm_prod_pow_cpow`, the finite product is the Dirichlet partial sum
`∑_𝔞 N𝔞^{-s}` over the ideals `𝔞 = ∏_𝔭 𝔭^{e 𝔭}` divisible only by primes in `S`. The exponent
map `e ↦ ∏_𝔭 𝔭^{e 𝔭}` is injective with range exactly those `S`-factored ideals
(`UniqueFactorizationMonoid.factorization` of ideals); as `S ↑ ⊤` every nonzero ideal is
eventually captured, so the partial sums tend to `∑_𝔞 N𝔞^{-s} = ζ_K(s)`. -/

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

/-- For `1 < Re s`, `∑_𝔞 N𝔞^{-s}` over nonzero ideals of `𝓞 L` has sum `ζ_K(s)`. -/
theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in the factorization of `𝔭 ^ n` is `n` if `𝔮 = 𝔭`, else `0`. -/
private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in `∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` is `∑_{𝔭 ∈ S} factorization (𝔭^{e 𝔭}) 𝔮`. -/
private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in
/-- The exponent of `𝔮` in `∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` is `e 𝔮` if `𝔮 ∈ S`, else `0`. -/
private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in
/-- The normalized prime factors of `𝔞` as a `Finset` of nonzero prime ideals. -/
private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in
/-- Every normalized prime factor `p` of `𝔞` is realised by an element of `primeFactorsOf 𝔞`. -/
private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

/- ### Weighted prime-ideal Euler product

A completely-multiplicative weight `w : Ideal (𝓞 L) → ℂ` with `‖w 𝔞‖ ≤ 1` twists the
prime-ideal Euler product into the weighted Dirichlet series
`Σ_𝔞 w(𝔞) N𝔞^{-s} = ∏_𝔭 (1 - w(𝔭) N𝔭^{-s})^{-1}`. With `w = 1` this is
`dedekindZeta_eq_tprod_primeIdeal`; the χ-twist `w = galoisCharacterOnIdeal K L χ` powers the
abelian Euler product (Sharifi 7.1.18). The proof mirrors the `w = 1` case verbatim, carrying
the multiplicative weight through the finite-`S` partial product and the `S ↑ ⊤` limit. -/

omit [NumberField L] in
/-- A completely-multiplicative weight `w` is multiplicative on prime-power products:
`w(∏_𝔭 𝔭^{e 𝔭}) = ∏_𝔭 w(𝔭)^{e 𝔭}`. The exponent is indexed over the subtype `S` to match
`prod_absNorm_cpow_eq_absNorm_prod_pow_cpow`. -/
private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

/-- The weighted finite Euler-factor identity: for the ratio `g 𝔭 = w(𝔭) N𝔭^{-s}`, the finite
product `∏_{𝔭 ∈ S} (1 - g 𝔭)⁻¹` is the Dirichlet partial sum `∑_𝔞 w(𝔞) N𝔞^{-s}` over the
`S`-factored ideals `𝔞 = ∏_𝔭 𝔭^{e 𝔭}`. -/
private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in
/-- **Weighted prime-ideal Euler product**: for a completely-multiplicative weight `w` with
`‖w 𝔞‖ ≤ 1` and `1 < Re s`,
`∑_𝔞 w(𝔞) N𝔞^{-s} = ∏_𝔭 (1 - w(𝔭) N𝔭^{-s})^{-1}` over the nonzero prime ideals. This is the
`w`-twisted analogue of `dedekindZeta_eq_tprod_primeIdeal` (Sharifi 7.1.18). -/
theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in
/-- **Prime-ideal Euler product** (Sharifi, *Algebraic Number Theory*, Theorem 7.1.12,
p. 140): for `1 < Re s`, `ζ_K(s) = ∏_𝔭 (1 - N𝔭^{-s})^{-1}` over the nonzero prime ideals. -/
theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev

namespace Elliott

open NumberField Complex
open scoped Topology

abbrev PrimeIdeal (K : Type*) [Field K] [NumberField K] :=
  {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}

private theorem summable_primeIdeal_log (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) : Summable (fun P : PrimeIdeal K ↦
      -log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) := by
  let inc (P : PrimeIdeal K) : Chebotarev.NonzeroIdeal K := ⟨P.val, P.property.2⟩
  have hi : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun J : Chebotarev.NonzeroIdeal K ↦ J.val) h)
  exact ((Chebotarev.hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.comp_injective hi).clog_one_sub.neg

theorem dedekind_eq_exp_primeIdeal_log (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s =
      exp (∑' P : PrimeIdeal K, -log (1 - (Ideal.absNorm P.1 : ℂ) ^ (-s))) := by
  have hn (P : PrimeIdeal K) : 1 - (Ideal.absNorm P.1 : ℂ) ^ (-s) ≠ 0 := by
    intro h
    have hh := Chebotarev.norm_absNorm_cpow_neg_lt_one K hs P
    rw [← sub_eq_zero.mp h, norm_one] at hh
    exact hh.false
  have H := (summable_primeIdeal_log K hs).hasSum.cexp.tprod_eq
  simpa only [Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hs,
    Function.comp_apply, exp_neg, exp_log (hn _)] using H

theorem dedekind_ne_zero (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  rw [dedekind_eq_exp_primeIdeal_log K hs]
  exact exp_ne_zero _

theorem dedekind_product_bound (K : Type*) [Field K] [NumberField K] (σ t : ℝ) (hσ : 1 < σ) :
    1 ≤ ‖dedekindZeta K σ ^ 3 * dedekindZeta K (σ + I*t) ^ 4 *
      dedekindZeta K (σ + 2*I*t)‖ := by
  let n (P : PrimeIdeal K) := Ideal.absNorm P.val
  let a (P : PrimeIdeal K) := (n P : ℝ) ^ (-σ)
  let z (P : PrimeIdeal K) := (n P : ℂ) ^ (-(I*t))
  have hn (P : PrimeIdeal K) : n P ≠ 0 := fun h ↦ P.property.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have ha₀ (P : PrimeIdeal K) : 0 ≤ a P := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA (P : PrimeIdeal K) : (a P : ℂ) = (n P : ℂ) ^ (-(σ : ℂ)) := by
    simp only [a, ofReal_cpow (Nat.cast_nonneg _), ofReal_neg, ofReal_natCast]
  have hB (P : PrimeIdeal K) : (a P : ℂ)*z P = (n P : ℂ) ^ (-(σ + I*t)) := by
    rw [hA, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P))]
  have hC (P : PrimeIdeal K) : (a P : ℂ)*z P^2 = (n P : ℂ) ^ (-(σ + 2*I*t)) := by
    rw [hA, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P)),
      show -(2 * I * t) = (2 : ℕ) * -(I*t) by ring, cpow_nat_mul]
  have ha₁ (P : PrimeIdeal K) : a P < 1 := by
    rw [← Complex.norm_of_nonneg (ha₀ P), hA]
    exact Chebotarev.norm_absNorm_cpow_neg_lt_one K hσ P
  have hz (P : PrimeIdeal K) : ‖z P‖ = 1 := by
    change ‖(n P : ℂ) ^ (-(I*t))‖ = 1
    rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hn P))]
    simp
  have hs₁ : 1 < ((σ : ℂ) + I*t).re := by simpa using hσ
  have hs₂ : 1 < ((σ : ℂ) + 2*I*t).re := by simpa [mul_re] using hσ
  rw [dedekind_eq_exp_primeIdeal_log K hσ, dedekind_eq_exp_primeIdeal_log K hs₁,
    dedekind_eq_exp_primeIdeal_log K hs₂]
  have hh := euler_product_norm_ge_one a z ha₀ ha₁ hz
    (by simpa only [hA, n] using summable_primeIdeal_log K (s := (σ : ℂ)) hσ)
    (by simpa only [hB, n] using summable_primeIdeal_log K hs₁)
    (by simpa only [hC, n] using summable_primeIdeal_log K hs₂)
  simp only [hB, hC] at hh
  simpa only [hA, n] using hh

end Elliott




/-
# Effective lattice-point count with a Lipschitz-boundary error term

The effective (with explicit `O(tᵈ⁻¹)` rate) strengthening of
`tendsto_card_div_pow_atTop_volume`: for a bounded measurable region whose boundary is
covered by finitely many Lipschitz images of the unit cube, the number of points of the
scaled integer lattice inside the region equals the volume times `nᵈ` up to `O(nᵈ⁻¹)`.

This is the single deepest analytic input to the class-field-theory-free formalisation of
Chebotarev's density theorem: it upgrades the leading-term ideal count to an effective count
with a power-saving error, hence the analytic continuation of the abelian `L`-functions past
`Re s = 1`. It is stated here for a future mathlib contribution.

## Strategy

Following the boundary-cell argument of Lang, GTM 110 Ch. VI §3 Theorem 3 (p. 129) and
Widmer / Gun–Ramaré–Sivaraman: the number of points of the scaled lattice `n⁻¹·ℤ^ι` in `s`
differs from `vol(s)·nᵈ` by at most the number of grid cells of the `n⁻¹ℤ^ι` grid that meet
the frontier `∂s` (`abs_card_inter_sub_volume_mul_pow_le`); that count is `O(nᵈ⁻¹)` because
`∂s` is a finite union of Lipschitz images of the unit cube `[0,1]ᵈ⁻¹`
(`ncard_index_image_frontier_le`, via the single-chart bound `ncard_index_image_chart_le`).

## Main results

* `Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le`: the terminal export.
* `Chebotarev.abs_card_inter_sub_volume_mul_pow_le`,
  `Chebotarev.ncard_index_image_le_of_diam_le`,
  `Chebotarev.setFinite_index_image_of_isBounded`: building blocks reused by the unit-grid
  ideal-congruence count.

## References

* Serge Lang, *Algebraic Number Theory*, 2nd ed., GTM 110, Springer 1994, Ch. V §2 and
  Ch. VI §3 (Theorem 3), p. 129 (the boundary-cell estimate).
* S. Gun, O. Ramaré, J. Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243
  (2023) 13–37, §3.3 (Lipschitz class of the boundary) and §3.5 (counting points), after
  K. Debaene.
-/

open Submodule Pointwise MeasureTheory Set BoxIntegral.unitPartition

open scoped NNReal

namespace Chebotarev


section Sublemmas

variable {ι : Type*} [Fintype ι]

private lemma ceil_natCast_mul_le_ceil_natCast_mul_add (n : ℕ) {a b r : ℝ} (h : a ≤ b + r) :
    (⌈(n : ℝ) * a⌉ : ℤ) ≤ ⌈(n : ℝ) * b⌉ + ⌈(n : ℝ) * r⌉ :=
  calc (⌈(n : ℝ) * a⌉ : ℤ)
      ≤ ⌈(n : ℝ) * b + (n : ℝ) * r⌉ :=
        Int.ceil_le_ceil (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    _ ≤ ⌈(n : ℝ) * b⌉ + ⌈(n : ℝ) * r⌉ := Int.ceil_add_le _ _

private lemma abs_sub_le_one_div_of_ceil_natCast_mul_eq {n : ℕ} (hn : 0 < (n : ℝ)) {a b : ℝ}
    (h : ⌈(n : ℝ) * a⌉ = ⌈(n : ℝ) * b⌉) : |a - b| ≤ 1 / n := by
  have hr : (⌈(n : ℝ) * a⌉ : ℝ) = ⌈(n : ℝ) * b⌉ := by exact_mod_cast h
  rw [show a - b = ((n : ℝ) * a - (n : ℝ) * b) / n by field_simp, abs_div, abs_of_pos hn,
    div_le_div_iff_of_pos_right hn, abs_le]
  constructor <;>
    nlinarith [Int.le_ceil ((n : ℝ) * a), Int.le_ceil ((n : ℝ) * b),
      Int.ceil_lt_add_one ((n : ℝ) * a), Int.ceil_lt_add_one ((n : ℝ) * b), hr]

-- The `Fintype ι` instance is needed for the `sup`-metric on `ι → ℝ`, so the
-- `unusedFintypeInType` linter (which only inspects the conclusion) is a false positive here.
/-- The `index n`-image of a bounded set is finite: only finitely many cells of the `n⁻¹ℤ^ι`
grid meet a bounded set. -/
theorem setFinite_index_image_of_isBounded (n : ℕ) {T : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded T) : (index n '' T).Finite := by
  classical
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ι → ℝ)
  set F : Finset (ι → ℤ) :=
    Fintype.piFinset fun _ : ι ↦ Finset.Icc (⌈-((n : ℝ) * R)⌉ - 1) (⌈(n : ℝ) * R⌉ - 1) with hF
  refine Set.Finite.subset (Finset.finite_toSet F) ?_
  rintro _ ⟨x, hx, rfl⟩
  simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, index_apply]
  intro i
  have hxi : |x i| ≤ R := by
    have hd : dist (x i) ((0 : ι → ℝ) i) ≤ dist x 0 := dist_le_pi_dist x 0 i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero] at hd
    exact hd.trans (by simpa [Real.dist_eq] using hR hx)
  rcases abs_le.mp hxi with ⟨hlo, hhi⟩
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1,
    sub_le_sub_right (Int.ceil_le_ceil (by nlinarith)) 1⟩

/-- **Bounded-diameter cell incidence.** A set `T ⊆ ι → ℝ` of diameter `≤ r` meets at most
`(2⌈n·r⌉₊ + 1)ᵈ` cells of the `n⁻¹ℤ^ι` grid, i.e. its `index n`-image has at most that many
points. (Here `ι → ℝ` carries the sup metric, so a cube of side `1/n` has diameter `1/n`.) -/
theorem ncard_index_image_le_of_diam_le (n : ℕ) [NeZero n] {T : Set (ι → ℝ)} {r : ℝ}
    (hr : 0 ≤ r) (hdiam : Metric.diam T ≤ r) (hbdd : Bornology.IsBounded T) :
    (index n '' T).ncard ≤ (2 * ⌈(n : ℝ) * r⌉₊ + 1) ^ Fintype.card ι := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [image_empty, ncard_empty, zero_le]
  set K : ℕ := ⌈(n : ℝ) * r⌉₊ with hK
  set c : ι → ℤ := index n x₀ with hc
  set F : Finset (ι → ℤ) := Fintype.piFinset fun i ↦ Finset.Icc (c i - K) (c i + K) with hF
  have hsub : index n '' T ⊆ ↑F := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [hF, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have hdx : |x i - x₀ i| ≤ r := by
      have h1 : dist (x i) (x₀ i) ≤ dist x x₀ := dist_le_pi_dist x x₀ i
      rw [Real.dist_eq] at h1
      exact h1.trans ((Metric.dist_le_diam_of_mem hbdd hx hx₀).trans hdiam)
    rcases abs_le.mp hdx with ⟨hlo, hhi⟩
    have hKeq : (K : ℤ) = ⌈(n : ℝ) * r⌉ := hK ▸ Int.natCast_ceil_eq_ceil (by positivity)
    have hub :=
      ceil_natCast_mul_le_ceil_natCast_mul_add n (a := x i) (b := x₀ i) (r := r) (by linarith)
    have hlb :=
      ceil_natCast_mul_le_ceil_natCast_mul_add n (a := x₀ i) (b := x i) (r := r) (by linarith)
    simp only [index_apply, hc]
    constructor <;> lia
  refine (Set.ncard_le_ncard hsub F.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, hF, Fintype.card_piFinset]
  have hcard : ∀ i, (Finset.Icc (c i - K) (c i + K)).card = 2 * K + 1 := by
    intro i
    rw [Int.card_Icc]
    lia
  rw [Finset.prod_congr rfl fun i _ ↦ hcard i, Finset.prod_const, Finset.card_univ]

/-- **Single-chart cell count.** For one `M`-Lipschitz map `φ : (Fin (d-1) → ℝ) → (ι → ℝ)`,
the number of grid cells of the `n⁻¹ℤ^ι` grid meeting the image `φ '' [0,1]ᵈ⁻¹` is at most
`(2⌈M⌉₊ + 1)ᵈ · (n+1)ᵈ⁻¹ = O(nᵈ⁻¹)`. -/
theorem ncard_index_image_chart_le {κ : Type*} [Fintype κ] {M : ℝ≥0} {φ : (κ → ℝ) → (ι → ℝ)}
    (hφ : LipschitzWith M φ) {n : ℕ} (hn : 1 ≤ n) :
    (index n '' (φ '' Set.Icc 0 1)).ncard
      ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * (n + 1) ^ (Fintype.card κ) := by
  classical
  have hne : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne.out
  set q : (κ → ℝ) → (κ → ℤ) :=
    fun y k ↦ ⌈(n : ℝ) * y k⌉ with hq
  set T : Finset (κ → ℤ) :=
    Finset.Icc (0 : κ → ℤ) (fun _ ↦ (n : ℤ)) with hT
  have hdiam : ∀ v : κ → ℤ,
      Metric.diam (Set.Icc 0 1 ∩ q ⁻¹' {v}) ≤ 1 / n := by
    intro v
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy y' hy' ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro k
    have hce : ⌈(n : ℝ) * y k⌉ = ⌈(n : ℝ) * y' k⌉ :=
      (congrFun hy.2 k).trans (congrFun hy'.2 k).symm
    rw [Real.dist_eq]
    exact abs_sub_le_one_div_of_ceil_natCast_mul_eq hn0 hce
  have hcover : index n '' (φ '' Set.Icc 0 1) ⊆
      ⋃ v ∈ T, index n '' (φ '' (Set.Icc 0 1 ∩ q ⁻¹' {v})) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyT : q y ∈ T := by
      rw [hT, Finset.mem_Icc]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simp only [hq, Pi.zero_apply]
        rw [Int.le_ceil_iff]
        push_cast
        linarith [mul_nonneg hn0.le (hy.1 k)]
      · simp only [hq]
        rw [Int.ceil_le]
        have hyk : y k ≤ 1 := hy.2 k
        push_cast
        nlinarith [hn0]
    exact Set.mem_biUnion hyT ⟨φ y, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
  have hpiece : ∀ v : κ → ℤ,
      (index n '' (φ '' (Set.Icc 0 1 ∩ q ⁻¹' {v}))).ncard
        ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι := by
    intro v
    have hbddφ : Bornology.IsBounded (φ '' (Set.Icc 0 1 ∩ q ⁻¹' {v})) :=
      hφ.isBounded_image ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left)
    have hdimg : Metric.diam (φ '' (Set.Icc 0 1 ∩ q ⁻¹' {v})) ≤ (M : ℝ) * (1 / n) :=
      (hφ.diam_image_le _ ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left)).trans
        (mul_le_mul_of_nonneg_left (hdiam v) (by positivity))
    refine (ncard_index_image_le_of_diam_le n (by positivity) hdimg hbddφ).trans ?_
    rw [show (n : ℝ) * ((M : ℝ) * (1 / n)) = (M : ℝ) by field_simp]
  have hfin : ∀ v : κ → ℤ,
      (index n '' (φ '' (Set.Icc 0 1 ∩ q ⁻¹' {v}))).Finite :=
    fun v ↦ setFinite_index_image_of_isBounded n
      (hφ.isBounded_image ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left))
  refine (Set.ncard_le_ncard hcover (T.finite_toSet.biUnion fun v _ ↦ hfin v)).trans ?_
  refine (Finset.set_ncard_biUnion_le T _).trans ?_
  refine (Finset.sum_le_sum fun v _ ↦ hpiece v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardT : T.card = (n + 1) ^ (Fintype.card κ) := by
    rw [hT, Pi.card_Icc]
    simp only [Pi.zero_apply, Int.card_Icc, sub_zero, Int.toNat_natCast_add_one, Finset.prod_const,
      Finset.card_univ]
  rw [hcardT, Nat.cast_id]

/-- **Boundary-cell count.** If a set `t` is covered by `m` images `φⱼ '' [0,1]ᵈ⁻¹` of
`M`-Lipschitz maps, the number of grid cells meeting `t` is `O(nᵈ⁻¹)`, with constant
`m · (2⌈M⌉₊+1)ᵈ · 2ᵈ⁻¹`. (The boundary-cell estimate is the case `t = ∂s`.) -/
theorem ncard_index_image_frontier_le {t : Set (ι → ℝ)} {m : ℕ} {M : ℝ≥0}
    {φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)}
    (hφ : ∀ j, LipschitzWith M (φ j)) (hcov : t ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (index n '' t).ncard
      ≤ (m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1))
          * n ^ (Fintype.card ι - 1) := by
  classical
  have hne : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hbddφ : ∀ j, Bornology.IsBounded (φ j '' Set.Icc 0 1) := fun j ↦
    (hφ j).isBounded_image (Metric.isBounded_Icc 0 1)
  have hfin : ∀ j : Fin m, (index n '' (φ j '' Set.Icc 0 1)).Finite := fun j ↦
    setFinite_index_image_of_isBounded n (hbddφ j)
  have hsub : index n '' t ⊆ ⋃ j, index n '' (φ j '' Set.Icc 0 1) := by
    rw [← Set.image_iUnion]
    exact Set.image_mono hcov
  refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hfin)).trans ?_
  refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
  refine (Finset.sum_le_sum fun j _ ↦ ncard_index_image_chart_le (hφ j) hn).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : (n + 1) ^ (Fintype.card ι - 1) ≤
      2 ^ (Fintype.card ι - 1) * n ^ (Fintype.card ι - 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by lia) _
  calc
    (m : ℕ) * ((2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * (n + 1) ^ (Fintype.card ι - 1))
      ≤ m * ((2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι
          * (2 ^ (Fintype.card ι - 1) * n ^ (Fintype.card ι - 1))) := by gcongr
    _ = m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1)
          * n ^ (Fintype.card ι - 1) := by ring

omit [Fintype ι] in
private lemma index_mem_image_frontier_of_box_meet_not_subset {n : ℕ} [NeZero n]
    {s : Set (ι → ℝ)} {ν : ι → ℤ} (hmeet : ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty)
    (hnsub : ¬ (box n ν : Set (ι → ℝ)) ⊆ s) : ν ∈ index n '' frontier s := by
  have hconn : IsPreconnected (box n ν : Set (ι → ℝ)) := by
    rw [BoxIntegral.Box.coe_eq_pi]
    exact (convex_pi fun _ _ ↦ convex_Ioc _ _).isPreconnected
  obtain ⟨xc, hxcb, hxcs⟩ : ((box n ν : Set (ι → ℝ)) ∩ sᶜ).Nonempty := by
    rw [Set.not_subset] at hnsub
    exact hnsub.imp fun _ ⟨hx, hxs⟩ ↦ ⟨hx, hxs⟩
  by_contra hcon
  have hcon' : (box n ν : Set (ι → ℝ)) ∩ frontier s = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxb, hxf⟩
    exact hcon ⟨x, hxf, mem_box_iff_index.mp hxb⟩
  have hsplit : (box n ν : Set (ι → ℝ)) ⊆ interior s ∪ (closure s)ᶜ := by
    intro x hx
    by_contra hxc
    rw [Set.mem_union, not_or, Set.notMem_compl_iff] at hxc
    exact (Set.eq_empty_iff_forall_notMem.mp hcon' x) ⟨hx, hxc.2, hxc.1⟩
  rcases hconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right_iff_subset.mpr (interior_subset.trans subset_closure)) hsplit
    with hsub | hsub
  · exact hxcs (interior_subset (hsub hxcb))
  · obtain ⟨x, hxb, hxs⟩ := hmeet
    exact (hsub hxb) (subset_closure hxs)

private lemma measureReal_biUnion_box (n : ℕ) [NeZero n] (t : Finset (ι → ℤ)) :
    volume.real (⋃ ν ∈ t, (box n ν : Set (ι → ℝ))) = t.card / (n : ℝ) ^ Fintype.card ι := by
  have hvol_box : ∀ ν : ι → ℤ,
      volume.real (box n ν : Set (ι → ℝ)) = 1 / (n : ℝ) ^ Fintype.card ι := by
    intro ν
    rw [measureReal_def, volume_box]
    simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]
  rw [measureReal_biUnion_finset (fun ν _ ν' _ h ↦ disjoint.mp h)
    (fun ν _ ↦ (box n ν).measurableSet_coe) (fun ν _ ↦ (box n ν).isBounded.measure_lt_top.ne)]
  simp_rw [hvol_box]
  rw [Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Count ↔ volume bridge.** The number of points of `n⁻¹ℤ^ι` in a bounded measurable `s`
differs from `vol(s)·nᵈ` by at most the number of grid cells meeting `∂s`. This is the
effective form of the sandwich behind `tendsto_card_div_pow_atTop_volume`. -/
theorem abs_card_inter_sub_volume_mul_pow_le {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s) {n : ℕ} (hn : 1 ≤ n) :
    |(Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) : ℝ)
        - volume.real s * (n : ℝ) ^ Fintype.card ι|
      ≤ (index n '' frontier s).ncard := by
  classical
  have hne : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne.out
  have hvs : volume s ≠ ⊤ := hbdd.measure_lt_top.ne
  set Inside : Set (ι → ℤ) := {ν | (box n ν : Set (ι → ℝ)) ⊆ s}
  set Meet : Set (ι → ℤ) := {ν | ((box n ν : Set (ι → ℝ)) ∩ s).Nonempty}
  set Bd : Set (ι → ℤ) := index n '' frontier s
  have hInsideFin : Inside.Finite := setFinite_index n hmeas.nullMeasurableSet hvs
  have hBdFin : Bd.Finite :=
    setFinite_index_image_of_isBounded n (hbdd.closure.subset frontier_subset_closure)
  have hMeetSub : Meet ⊆ index n '' s := by
    rintro ν ⟨x, hxb, hxs⟩
    exact ⟨x, hxs, mem_box_iff_index.mp hxb⟩
  have hMeetFin : Meet.Finite :=
    (setFinite_index_image_of_isBounded n hbdd).subset hMeetSub
  set Tag : Set (ι → ℤ) := {ν | tag n ν ∈ s} with hTag
  have himg : index n '' (s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag := by
    ext ν
    simp only [hTag, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxs, hxL⟩, rfl⟩
      rwa [tag_index_eq_self_of_mem_smul_span n hxL]
    · intro hν
      exact ⟨tag n ν, ⟨hν, tag_mem_smul_span n ν⟩, index_tag n ν⟩
  have hNeq : Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) = Tag.ncard := by
    rw [Nat.card_coe_set_eq, ← himg]
    refine (Set.InjOn.ncard_image ?_).symm
    intro x hx y hy h
    exact eq_of_mem_smul_span_of_index_eq_index n hx.2 hy.2 h
  have hIT : Inside ⊆ Tag := fun ν hν ↦ hν (tag_mem n ν)
  have hTM : Tag ⊆ Meet := fun ν hν ↦ ⟨tag n ν, tag_mem n ν, hν⟩
  have hMIB : Meet ⊆ Inside ∪ Bd := by
    intro ν hν
    by_cases hsub : (box n ν : Set (ι → ℝ)) ⊆ s
    · exact Or.inl hsub
    · exact Or.inr (index_mem_image_frontier_of_box_meet_not_subset hν hsub)
  have hcard_IT : Inside.ncard ≤ Tag.ncard :=
    Set.ncard_le_ncard hIT (hMeetFin.subset hTM)
  have hcard_TM : Tag.ncard ≤ Meet.ncard := Set.ncard_le_ncard hTM hMeetFin
  have hcard_MIB : Meet.ncard ≤ Inside.ncard + Bd.ncard :=
    (Set.ncard_le_ncard hMIB (hInsideFin.union hBdFin)).trans (Set.ncard_union_le _ _)
  set V : ℝ := volume.real s * (n : ℝ) ^ Fintype.card ι with hV
  have hnpow : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := by positivity
  have hcardI : (hInsideFin.toFinset).card = Inside.ncard :=
    (Set.ncard_eq_toFinset_card _ hInsideFin).symm
  have hcardM : (hMeetFin.toFinset).card = Meet.ncard :=
    (Set.ncard_eq_toFinset_card _ hMeetFin).symm
  have hvol_lower : (Inside.ncard : ℝ) ≤ V := by
    have hsub : (⋃ ν ∈ hInsideFin.toFinset, (box n ν : Set (ι → ℝ))) ⊆ s :=
      Set.iUnion₂_subset fun ν hν ↦ hInsideFin.mem_toFinset.mp hν
    have hle := measureReal_mono hsub hvs
    rw [measureReal_biUnion_box n hInsideFin.toFinset, hcardI, div_le_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hvol_upper : V ≤ (Meet.ncard : ℝ) := by
    have hsub : s ⊆ ⋃ ν ∈ hMeetFin.toFinset, (box n ν : Set (ι → ℝ)) := by
      intro x hxs
      refine Set.mem_iUnion₂.mpr ⟨index n x, hMeetFin.mem_toFinset.mpr ?_,
        mem_box_iff_index.mpr rfl⟩
      exact ⟨x, mem_box_iff_index.mpr rfl, hxs⟩
    have hfinU : volume (⋃ ν ∈ hMeetFin.toFinset, (box n ν : Set (ι → ℝ))) ≠ ⊤ :=
      (measure_biUnion_finset_le _ _).trans_lt (by
        simp only [volume_box]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by finiteness) |>.ne
    have hle := measureReal_mono hsub hfinU
    rw [measureReal_biUnion_box n hMeetFin.toFinset, hcardM, le_div_iff₀ hnpow] at hle
    rw [hV]
    linarith
  have hITr : (Inside.ncard : ℝ) ≤ (Tag.ncard : ℝ) := by exact_mod_cast hcard_IT
  have hMIBr : (Meet.ncard : ℝ) ≤ (Inside.ncard : ℝ) + (Bd.ncard : ℝ) := by
    exact_mod_cast hcard_MIB
  have hTMr : (Tag.ncard : ℝ) ≤ (Meet.ncard : ℝ) := by exact_mod_cast hcard_TM
  rw [hNeq, abs_le]
  exact ⟨by linarith, by linarith⟩

end Sublemmas

/-- **Effective lattice-point count (Lang GTM 110 Ch. V §2 / p. 129; Gun–Ramaré–Sivaraman,
*Counting ideals in ray classes*, J. Number Theory 243 (2023) §3.3–3.5, after Debaene).**
For a bounded measurable set `s ⊆ ι → ℝ` whose frontier is covered by finitely many
Lipschitz images of the unit cube `[0,1]^{d-1}` (`d = #ι`), the number of points of the
scaled integer lattice `n⁻¹·ℤ^ι` lying in `s` equals `vol(s)·nᵈ` up to an error `O(nᵈ⁻¹)`.
This is the effective form of `tendsto_card_div_pow_atTop_volume` (whose conclusion is the
rate-free limit `card / nᵈ → vol s`). -/
theorem exists_card_inter_smul_lattice_sub_volume_mul_pow_le
    {ι : Type*} [Fintype ι] (s : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier s ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card ↑(s ∩ (n : ℝ)⁻¹ • span ℤ (Set.range (Pi.basisFun ℝ ι))) : ℝ)
          - volume.real s * (n : ℝ) ^ Fintype.card ι|
        ≤ C * (n : ℝ) ^ (Fintype.card ι - 1) := by
  obtain ⟨m, M, φ, hφ, hcov⟩ := hlip
  refine ⟨(m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1) : ℕ),
    fun n hn ↦ ?_⟩
  refine (abs_card_inter_sub_volume_mul_pow_le hbdd hmeas hn).trans ?_
  refine (Nat.cast_le.mpr (ncard_index_image_frontier_le hφ hcov hn)).trans ?_
  exact le_of_eq (by push_cast; ring)

end Chebotarev



/-
# Lipschitz parametrization of the frontier of `normLeOne K`

Mathlib proves that the frontier of the norm-`≤ 1` part of the fundamental cone has measure
zero (`volume_frontier_normLeOne`). For the *effective* lattice-point count
(`Chebotarev.exists_card_inter_smul_lattice_sub_volume_mul_pow_le`) one needs the stronger,
quantitative regularity: the frontier of the `realSpace` image
`normAtAllPlaces '' (normLeOne K)` is covered by **finitely many Lipschitz images of the unit
cube** `[0,1]^{r-1}`, `r = #InfinitePlace K`. This is the Lipschitz-boundary input of
Gun–Ramaré–Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243 (2023), §3.3
(after Debaene); it feeds the boundary-cell estimate of Widmer / Lang (GTM 110, Ch. V §2).

## Main definitions

* `Chebotarev.clampUnit`: the coordinatewise retraction of `ι → ℝ` onto the unit cube `Icc 0 1`.
* `Chebotarev.faceMapZero`, `Chebotarev.faceMapSide`: cube parametrizations of the `w₀`-face and
  side faces of the box boundary, transported through `expMapBasis`.
* `Chebotarev.frontierCoverFamily`: the finite family covering the `realSpace` frontier.
* `Chebotarev.liftToMixed`: the lift of a `realSpace`-valued cover map to a `mixedSpace`-valued
  one along the fibres of `normAtAllPlaces`.

## Main results

* `Chebotarev.normLeOne_frontier_lipschitz_cover`: the frontier of `normAtAllPlaces '' normLeOne K`
  in `realSpace K` is covered by finitely many `M`-Lipschitz images of `[0,1]^{r-1}`.
* `Chebotarev.normLeOne_frontier_lipschitz_cover_mixedSpace`: the corresponding cover of
  `frontier (normLeOne K)` in `mixedSpace K`, of dimension `d-1 = finrank ℚ K - 1`.
* `Chebotarev.normLeOne_frontier_lipschitz_cover_index`: the cover transported to the standard
  Euclidean coordinate space `index K → ℝ`, the exact `hlip` hypothesis of the lattice-point count.

## Implementation notes

The proof rests entirely on mathlib's parametrization
`normAtAllPlaces '' (normLeOne K) = expMapBasis '' (paramSet K)` where
`paramSet K = Iic 0 × [0,1)^{r-1}` (in the `completeBasis` coordinates), in three layers.

The `realSpace` cover:
1. `expMapBasis` is an open injective map (`OpenPartialHomeomorph` with source `univ`), so
   `frontier (expMapBasis '' paramSet K) ⊆ expMapBasis '' (∂ paramSet K) ∪ {0}`, the `{0}`
   accounting for the closure points escaping to norm `0` as the `w₀`-coordinate `→ -∞`
   (`frontier_image_paramSet_subset`).
2. The box boundary `∂ paramSet K` consists of the face `{x w₀ = 0}` and the side faces
   `{x i = a}`, `a ∈ {0,1}`, `i ≠ w₀`.
3. On the `w₀`-face, `expMapBasis` itself restricted to the compact cube parametrizes the
   image (`faceMapZero`). On a side face the `w₀`-direction is unbounded, but
   `expMapBasis x = exp (x w₀) • expMapBasis (x [w₀ => 0])` (`expMapBasis_apply''`), so the
   substitution `t = exp (x w₀) ∈ (0,1]` linearizes it: the face image is parametrized by the
   compact cube via `faceMapSide`, with `t` taking the cube slot freed by pinning `x i = a`.
4. All parametrizations are restrictions of globally `C¹` maps to the compact convex cube,
   hence Lipschitz there (`ContDiff.locallyLipschitz` +
   `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`); composing with the `1`-Lipschitz
   cube clamp `clampUnit` makes them globally Lipschitz without changing the cube image.

The lift to `mixedSpace K` parametrizes the fibres of `normAtAllPlaces`: a fibre over a
nonnegative `y : realSpace K` is fixed by the signs of the real coordinates (a finite choice
folded into the index) and the phases of the complex coordinates (the extra `r₂` cube
coordinates, via the polar form `z = ‖z‖ · exp((2π θ − π) i)`, `θ ∈ [0,1]`). This turns the
`r − 1` cube coordinates into `(r − 1) + r₂ = d − 1` coordinates, `d = finrank ℚ K`.

Finally the cover is transported to the standard coordinate space `index K → ℝ` (sup metric,
lattice `ℤ^ι`) via the continuous linear chart `(stdBasis K).equivFunL`, inflating the Lipschitz
constants by `‖·‖₊` and relabelling the cube dimension along
`Fintype.card (index K) - 1 = finrank ℚ K - 1`.

## References

* Gun, Ramaré, Sivaraman, *Counting ideals in ray classes*, J. Number Theory 243 (2023), §3.3.
* Lang, *Algebraic Number Theory*, GTM 110, Ch. V §2 (Widmer's boundary-cell estimate).
-/


noncomputable section

namespace Chebotarev

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem Set

open scoped NNReal

/-- The coordinatewise retraction of `ι → ℝ` onto the unit cube `Set.Icc 0 1`, given by
`Set.projIcc` in each coordinate. -/
def clampUnit (ι : Type*) (c : ι → ℝ) : ι → ℝ := fun i ↦ (Set.projIcc 0 1 zero_le_one (c i) : ℝ)

theorem clampUnit_mem_Icc (ι : Type*) (c : ι → ℝ) : clampUnit ι c ∈ Icc (0 : ι → ℝ) 1 :=
  ⟨fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.1,
    fun i ↦ (Set.projIcc 0 1 zero_le_one (c i)).2.2⟩

theorem clampUnit_eq_self {ι : Type*} {c : ι → ℝ} (hc : c ∈ Icc (0 : ι → ℝ) 1) :
    clampUnit ι c = c :=
  funext fun i ↦ congrArg _ (Set.projIcc_of_mem _ ⟨hc.1 i, hc.2 i⟩)

/-- A map into a finite pi type is `1`-Lipschitz once each output coordinate's `edist` is
bounded by the input `edist`. The pi-codomain companion of `LipschitzWith.eval`. -/
private theorem lipschitzWith_one_of_edist_apply_le {α κ : Type*} {β : κ → Type*}
    [PseudoEMetricSpace α] [∀ j, PseudoEMetricSpace (β j)] [Fintype κ] {F : α → ∀ j, β j}
    (h : ∀ c d j, edist (F c j) (F d j) ≤ edist c d) : LipschitzWith 1 F :=
  LipschitzWith.of_edist_le fun c d ↦ by
    rw [edist_pi_def]
    exact Finset.sup_le fun j _ ↦ h c d j

theorem lipschitzWith_clampUnit (ι : Type*) [Fintype ι] : LipschitzWith 1 (clampUnit ι) :=
  lipschitzWith_one_of_edist_apply_le fun c d i ↦ (Subtype.edist_eq _ _).symm.trans_le <|
    (((LipschitzWith.projIcc zero_le_one).edist_le_mul (c i) (d i)).trans_eq
      (one_mul _)).trans (edist_le_pi_edist c d i)

/-- A globally `C¹` map into `κ → ℝ`, pre-composed with the cube clamp, is globally Lipschitz;
its image of the unit cube is unchanged. The Lipschitz constant comes from compactness of the
cube (`LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`). -/
theorem exists_lipschitzWith_comp_clampUnit {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : (ι → ℝ) → κ → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ M : ℝ≥0, LipschitzWith M (f ∘ clampUnit ι) := by
  have hl := hf.locallyLipschitz.locallyLipschitzOn (s := Icc (0 : ι → ℝ) 1)
  obtain ⟨M, hM⟩ := hl.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨M, fun c d ↦ (hM (clampUnit_mem_Icc ι c) (clampUnit_mem_Icc ι d)).trans ?_⟩
  gcongr
  simpa using (lipschitzWith_clampUnit ι).edist_le_mul c d

variable (K : Type*) [Field K] [NumberField K]

theorem contDiff_expMapBasis {n : WithTop ℕ∞} : ContDiff ℝ n (⇑(expMapBasis (K := K))) := by
  classical
  rw [show ⇑(expMapBasis (K := K)) = fun x : realSpace K ↦
      Real.exp (x w₀) • fun w : InfinitePlace K ↦
        ∏ i : {w // w ≠ w₀}, w (fundSystem K (equivFinRank.symm i)) ^ x i from
    funext expMapBasis_apply']
  fun_prop (disch := exact fun x ↦ (InfinitePlace.pos_iff.mpr (by simp)).ne')

open scoped Classical in
/-- Parametrization of the `expMapBasis`-image of the `w₀`-face `{x | x w₀ = 0}` of
`paramSet K`: plug `0` in the `w₀`-slot and the cube coordinates in the remaining slots. -/
def faceMapZero (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  expMapBasis fun w ↦ if hw : w = w₀ then 0 else c ⟨w, hw⟩

open scoped Classical in
/-- Parametrization of the `expMapBasis`-image of a side face `{x | x i = a}` (`i ≠ w₀`,
`a ∈ {0,1}`) of `paramSet K`. The `w₀`-direction of the face is the unbounded `Iic 0`; the
substitution `t = exp (x w₀) ∈ (0,1]` (`expMapBasis_apply''`) turns it into the cube coordinate
`c i` — the slot freed by pinning `x i = a`:
`faceMapSide i a c = (c i) • expMapBasis (x [w₀ => 0, i => a, w => c w])`. -/
def faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ)
    (c : {w : InfinitePlace K // w ≠ w₀} → ℝ) : realSpace K :=
  c i • expMapBasis fun w ↦ if hw : w = w₀ then 0 else if (⟨w, hw⟩ : {w // w ≠ w₀}) = i then a
    else c ⟨w, hw⟩

open scoped Classical in
theorem contDiff_faceMapZero : ContDiff ℝ 1 (faceMapZero K) := by
  refine (contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_)
  by_cases hw : w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simpa only [dif_neg hw] using contDiff_apply ℝ ℝ _

open scoped Classical in
theorem contDiff_faceMapSide (i : {w : InfinitePlace K // w ≠ w₀}) (a : ℝ) :
    ContDiff ℝ 1 (faceMapSide K i a) := by
  refine (contDiff_apply ℝ ℝ i).smul ((contDiff_expMapBasis K).comp (contDiff_pi.mpr fun w ↦ ?_))
  by_cases hw : w = w₀
  · simpa only [dif_pos hw] using contDiff_const
  · simp only [dif_neg hw]
    by_cases hi : (⟨w, hw⟩ : {w // w ≠ w₀}) = i
    · simpa only [if_pos hi] using contDiff_const
    · simpa only [if_neg hi] using contDiff_apply ℝ ℝ _

/-- **Abstract topological core.** For an open injective map `f` and a set `s`, if the closure of
`f '' s` is contained in `f '' closure s` together with one extra point `p`, then the frontier of
`f '' s` is contained in the image of the boundary `closure s \ interior s` together with `p`:
`frontier (f '' s) = closure (f '' s) \ interior (f '' s)` shrinks under `closure (f '' s) ⊆
f '' closure s ∪ {p}` (numerator) and `f '' interior s ⊆ interior (f '' s)`
(`IsOpenMap.image_interior_subset`, denominator), then `f '' closure s \ f '' interior s =
f '' (closure s \ interior s)` by injectivity (`Set.image_sdiff`).

The number-field instance `frontier_image_paramSet_subset` is the special case
`f = expMapBasis`, `s = paramSet K`, `p = 0`, the `{0}` accounting for the closure points
escaping to norm `0` as the `w₀`-coordinate `→ -∞`. -/
theorem frontier_image_subset_of_closure_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsOpenMap f) (hfi : Function.Injective f) {s : Set X}
    {p : Y} (hcl : closure (f '' s) ⊆ f '' closure s ∪ {p}) :
    frontier (f '' s) ⊆ f '' (closure s \ interior s) ∪ {p} := by
  refine (Set.sdiff_subset_sdiff hcl (hf.image_interior_subset s)).trans ?_
  rw [Set.union_sdiff_distrib, ← Set.image_sdiff hfi]
  exact Set.union_subset_union_right _ Set.sdiff_subset

/-- **Topological reduction.** Since `expMapBasis` is open and injective with source `univ`,
the frontier of `expMapBasis '' paramSet K` is contained in the image of the box boundary
`closure (paramSet K) \ interior (paramSet K)`, together with `{0}` (the escape to norm `0`):
`closure (expMapBasis '' paramSet K) ⊆ compactSet K = expMapBasis '' closure (paramSet K) ∪ {0}`.
The abstract content is `frontier_image_subset_of_closure_subset`. -/
theorem frontier_image_paramSet_subset :
    frontier (expMapBasis '' paramSet K) ⊆
      expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ∪ {0} :=
  frontier_image_subset_of_closure_subset
    (fun _ hU ↦ expMapBasis.isOpen_image_of_subset_source hU (by simp [expMapBasis_source]))
    (injective_expMapBasis K)
    (compactSet_eq_union K ▸ (isCompact_compactSet K).isClosed.closure_subset_iff.mpr
      ((Set.image_mono subset_closure).trans (expMapBasis_closure_subset_compactSet K)))

open scoped Classical in
private theorem expMapBasis_mem_iUnion_faceMapSide
    {y : realSpace K} {w : InfinitePlace K} (hwe : w ≠ w₀) (hw₀ : y w₀ ≤ 0)
    (hIcc : ∀ v : InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0 : ℝ) 1) (ha : y w = 0 ∨ y w = 1) :
    (expMapBasis y : realSpace K) ∈
      ⋃ i : {w : InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1} : Set ℝ),
        faceMapSide K i a '' Icc 0 1 := by
  set i : {w : InfinitePlace K // w ≠ w₀} := ⟨w, hwe⟩ with hi
  set c : {w : InfinitePlace K // w ≠ w₀} → ℝ :=
    fun j ↦ if j = i then Real.exp (y w₀) else y j.1 with hc
  have hcmem : c ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> simp only [hc] <;> split_ifs
    · exact Real.exp_nonneg _
    · exact (hIcc j.1 j.2).1
    · exact Real.exp_le_one_iff.mpr hw₀
    · exact (hIcc j.1 j.2).2
  have hkey : faceMapSide K i (y w) c = expMapBasis y := by
    have hci : c i = Real.exp (y w₀) := by simp [hc]
    have hfun : (fun w' ↦ if hw' : w' = w₀ then (0 : ℝ) else
        if (⟨w', hw'⟩ : {w // w ≠ w₀}) = i then y w else c ⟨w', hw'⟩) =
        fun w' ↦ if w' = w₀ then 0 else y w' := by
      funext w'
      by_cases hw'₀ : w' = w₀
      · simp only [dif_pos hw'₀, if_pos hw'₀]
      · simp only [dif_neg hw'₀, if_neg hw'₀]
        by_cases hw'w : (⟨w', hw'₀⟩ : {w // w ≠ w₀}) = i
        · obtain rfl : w' = w := by rw [hi, Subtype.mk_eq_mk] at hw'w; exact hw'w
          simp only [if_pos hw'w]
        · simp only [hc, if_neg hw'w]
    rw [faceMapSide, expMapBasis_apply'' y, hci, hfun]
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨y w, ?_, ⟨c, hcmem, hkey⟩⟩⟩
  rcases ha with h | h <;> simp [h]

/-- **Face covering.** Every point of the image of the box boundary, together with `0`, lies in
a face-parametrization image of the unit cube: a boundary point has `x w₀ = 0` (the `w₀`-face,
covered by `faceMapZero`) or `x i ∈ {0,1}` for some `i ≠ w₀` (a side face, covered by
`faceMapSide i a` via `t = exp (x w₀)`); `0` itself is the `t = 0` slice of any side face, or
the value of the (degenerate, `r = 1`) zero map handled in the final assembly. -/
theorem image_boundary_subset_faces :
    expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ⊆
      faceMapZero K '' Icc 0 1 ∪
        ⋃ i : {w : InfinitePlace K // w ≠ w₀}, ⋃ a ∈ ({0, 1} : Set ℝ),
          faceMapSide K i a '' Icc 0 1 := by
  classical
  rintro _ ⟨y, ⟨hyc, hyni⟩, rfl⟩
  rw [closure_paramSet, Set.mem_univ_pi] at hyc
  rw [interior_paramSet, Set.mem_univ_pi] at hyni
  push Not at hyni
  obtain ⟨w, hw⟩ := hyni
  have hw₀ : y w₀ ≤ 0 := by simpa using hyc w₀
  have hIcc : ∀ v : InfinitePlace K, v ≠ w₀ → y v ∈ Icc (0 : ℝ) 1 := fun v hv ↦ by
    simpa [hv] using hyc v
  by_cases hwe : w = w₀
  · rw [if_pos hwe, Set.mem_Iio, not_lt, hwe] at hw
    have hy0 : y w₀ = 0 := le_antisymm hw₀ hw
    refine Or.inl ⟨fun i ↦ y i.1, ⟨fun i ↦ (hIcc i.1 i.2).1, fun i ↦ (hIcc i.1 i.2).2⟩, ?_⟩
    rw [faceMapZero]
    congr 1
    funext v
    by_cases hv : v = w₀
    · rw [dif_pos hv, hv, hy0]
    · simp only [dif_neg hv]
  · rw [if_neg hwe] at hw
    have h1 := hIcc w hwe
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hw
    refine Or.inr (expMapBasis_mem_iUnion_faceMapSide K hwe hw₀ hIcc ?_)
    rcases hw with h | h
    · exact Or.inl (le_antisymm h h1.1)
    · exact Or.inr (le_antisymm h1.2 h)

/-- Relabel cube coordinates `Fin (#InfinitePlace K - 1) → ℝ` by the non-distinguished places
`{w ≠ w₀}` via `equivFinRank`. -/
def cubeRelabel (c : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) :
    {w : InfinitePlace K // w ≠ w₀} → ℝ :=
  fun j ↦ c (equivFinRank.symm j)

open scoped Classical in
theorem lipschitzWith_cubeRelabel : LipschitzWith 1 (cubeRelabel K) :=
  lipschitzWith_one_of_edist_apply_le (F := cubeRelabel K)
    fun c d j ↦ edist_le_pi_edist c d (equivFinRank.symm j)

theorem cubeRelabel_mem_Icc {c : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ}
    (hc : c ∈ Icc (0 : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1) :
    cubeRelabel K c ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1 :=
  ⟨fun _ ↦ hc.1 _, fun _ ↦ hc.2 _⟩

theorem exists_cubeRelabel_eq {c' : {w : InfinitePlace K // w ≠ w₀} → ℝ}
    (hc' : c' ∈ Icc (0 : {w : InfinitePlace K // w ≠ w₀} → ℝ) 1) :
    ∃ c ∈ Icc (0 : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) 1, cubeRelabel K c = c' :=
  ⟨fun j ↦ c' (equivFinRank j), ⟨fun j ↦ hc'.1 _, fun j ↦ hc'.2 _⟩,
    funext fun j ↦ by simp [cubeRelabel]⟩

/-- The finite family covering the frontier: the zero map (index `inl ()`), the `w₀`-face map
(`inr (inl ())`), and the side-face maps `faceMapSide i a` for `i ≠ w₀`, `a ∈ {0,1}`
(`inr (inr (i, b))`, `a = if b then 1 else 0`), each post-clamped to the unit cube and relabelled
through `cubeRelabel`. -/
def frontierCoverFamily :
    (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) →
      (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K :=
  Sum.elim (fun _ _ ↦ 0)
    (Sum.elim (fun _ ↦ faceMapZero K ∘ clampUnit _ ∘ cubeRelabel K)
      fun p ↦ faceMapSide K p.1 (if p.2 then 1 else 0) ∘ clampUnit _ ∘ cubeRelabel K)

/-- Every member of `frontierCoverFamily` is `M`-Lipschitz for a common constant `M`: each face
map is `C¹` on the compact cube hence Lipschitz there (`exists_lipschitzWith_comp_clampUnit`), and
pre-composing with the `1`-Lipschitz `cubeRelabel` preserves the constant; take `M` to be the
supremum over the finitely many faces. -/
theorem exists_lipschitzWith_frontierCoverFamily :
    ∃ M : ℝ≥0, ∀ s, LipschitzWith M (frontierCoverFamily K s) := by
  classical
  obtain ⟨M₀, hM₀⟩ := exists_lipschitzWith_comp_clampUnit (contDiff_faceMapZero K)
  choose Ms hMs using fun p : {w : InfinitePlace K // w ≠ w₀} × Bool ↦
    exists_lipschitzWith_comp_clampUnit (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0))
  refine ⟨M₀ ⊔ Finset.univ.sup Ms, fun s ↦ ?_⟩
  rcases s with _ | _ | p
  · exact (LipschitzWith.const _).weaken zero_le
  · exact (hM₀.comp (lipschitzWith_cubeRelabel K)).weaken (by rw [mul_one]; exact le_sup_left)
  · exact ((hMs p).comp (lipschitzWith_cubeRelabel K)).weaken
      (by rw [mul_one]; exact le_sup_of_le_right (Finset.le_sup (Finset.mem_univ p)))

/-- The frontier of `normAtAllPlaces '' normLeOne K` is covered by the cube images of
`frontierCoverFamily`. The chain is: frontier → box-boundary image `∪ {0}`
(`frontier_image_paramSet_subset`) → the face images (`image_boundary_subset_faces`), then each
face image is the corresponding family member after undoing the relabelling
(`exists_cubeRelabel_eq`) and the clamp (`clampUnit_eq_self`), with `{0}` the value of the zero
map. -/
theorem frontier_subset_frontierCoverFamily :
    frontier (normAtAllPlaces '' normLeOne K) ⊆
      ⋃ s, frontierCoverFamily K s '' Icc 0 1 := by
  classical
  rw [normAtAllPlaces_normLeOne_eq_image]
  refine (frontier_image_paramSet_subset K).trans
    (Set.union_subset ((image_boundary_subset_faces K).trans (Set.union_subset ?_ ?_)) ?_)
  · rintro x ⟨c', hc', rfl⟩
    obtain ⟨c, hc, rfl⟩ := exists_cubeRelabel_eq K hc'
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), c, hc, ?_⟩
    change faceMapZero K (clampUnit _ (cubeRelabel K c)) = faceMapZero K (cubeRelabel K c)
    rw [clampUnit_eq_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, a, ha, c', hc', rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := exists_cubeRelabel_eq K hc'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    obtain ⟨b, rfl⟩ : ∃ b : Bool, (if b then (1 : ℝ) else 0) = a := by
      rcases ha with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    refine Set.mem_iUnion.mpr ⟨Sum.inr (Sum.inr (i, b)), c, hc, ?_⟩
    change faceMapSide K i (if b then (1 : ℝ) else 0) (clampUnit _ (cubeRelabel K c)) = _
    rw [clampUnit_eq_self (cubeRelabel_mem_Icc K hc)]
  · rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Set.mem_iUnion.mpr ⟨Sum.inl (), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩

/-- **The Lipschitz cover of the frontier of `normAtAllPlaces '' (normLeOne K)`**
(Gun–Ramaré–Sivaraman §3.3, after Debaene). This is the exact `hlip` regularity hypothesis of
the effective lattice-point count `exists_card_inter_smul_lattice_sub_volume_mul_pow_le`,
specialized to the ideal-counting region: finitely many `M`-Lipschitz maps from
`[0,1]^{r-1}`, `r = #InfinitePlace K`, whose cube images cover the frontier. -/
theorem normLeOne_frontier_lipschitz_cover :
    ∃ (m : ℕ) (M : ℝ≥0)
      (φ : Fin m → (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (normAtAllPlaces '' normLeOne K) ⊆ ⋃ j, φ j '' Icc 0 1 := by
  classical
  obtain ⟨M, hM⟩ := exists_lipschitzWith_frontierCoverFamily K
  set e := Fintype.equivFin (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool))
  refine ⟨_, M, fun j ↦ frontierCoverFamily K (e.symm j), fun j ↦ hM _, ?_⟩
  rw [e.symm.surjective.iUnion_comp fun s ↦ frontierCoverFamily K s '' Icc 0 1]
  exact frontier_subset_frontierCoverFamily K

/-- The product distance estimate `dist (a u) (b v) ≤ ‖a‖ · dist u v + ‖v‖ · dist a b` in a
normed field, splitting `a u − b v = a (u − v) + (a − b) v`. -/
theorem dist_mul_le_norm_mul_dist {α : Type*} [NormedField α] (a b u v : α) :
    dist (a * u) (b * v) ≤ ‖a‖ * dist u v + ‖v‖ * dist a b := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show a * u - b * v = a * (u - v) + (a - b) * v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_comm ‖a - b‖ ‖v‖]

/-- The unit-circle exponential `t ↦ exp(t i)` is globally `1`-Lipschitz: it is `circleMap 0 1`,
which is `|R| = 1`-Lipschitz by `lipschitzWith_circleMap`. -/
theorem lipschitzWith_exp_ofReal_mul_I :
    LipschitzWith 1 (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) := by
  rw [show (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) = circleMap 0 1 from
    funext fun t ↦ by simp [circleMap]]
  simpa using lipschitzWith_circleMap 0 1

/-- The phase reparametrization `θ ↦ exp((2π θ − π) i)` is `2π`-Lipschitz: it is the
unit-circle exponential (`1`-Lipschitz) composed with the `2π`-Lipschitz affine map
`θ ↦ 2π θ − π`. -/
theorem lipschitzWith_phase :
    LipschitzWith (2 * Real.pi).toNNReal
      (fun t : ℝ ↦
        Complex.exp ((2 * (Real.pi : ℂ) * (t : ℂ) - (Real.pi : ℂ)) * Complex.I)) := by
  have haff : LipschitzWith (2 * Real.pi).toNNReal (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
      show 2 * Real.pi * x - Real.pi - (2 * Real.pi * y - Real.pi) = 2 * Real.pi * (x - y) by
        ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcomp : (fun t : ℝ ↦
        Complex.exp ((2 * (Real.pi : ℂ) * (t : ℂ) - (Real.pi : ℂ)) * Complex.I))
      = (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I))
        ∘ (fun t : ℝ ↦ 2 * Real.pi * t - Real.pi) := by
    funext t
    simp only [Function.comp_apply]
    push_cast
    ring_nf
  rw [hcomp, ← one_mul (2 * Real.pi).toNNReal]
  exact lipschitzWith_exp_ofReal_mul_I.comp haff

/-- The per-place phase-modulus distance bound: with `uθ = exp((2π θ − π) i)`,
`dist (a uθc) (b uθd) ≤ ‖a‖ · (2π · dist θc θd) + dist a b`, using `‖uθd‖ = 1` and the
`2π`-Lipschitz phase. -/
theorem dist_mul_exp_phase_le (a b θc θd : ℝ) :
    dist ((a : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) * (θc : ℂ) - (Real.pi : ℂ)) * Complex.I))
        ((b : ℂ) * Complex.exp ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) * Complex.I))
      ≤ ‖(a : ℂ)‖ * (2 * Real.pi * dist θc θd) + dist (a : ℂ) (b : ℂ) := by
  set ud := Complex.exp ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) * Complex.I) with hud
  refine (dist_mul_le_norm_mul_dist _ _ _ _).trans ?_
  have hav : ‖ud‖ = 1 := by
    rw [hud, Complex.norm_exp, show ((2 * (Real.pi : ℂ) * (θd : ℂ) - (Real.pi : ℂ)) *
      Complex.I).re = 0 by simp, Real.exp_zero]
  have hphase : dist (Complex.exp ((2 * (Real.pi : ℂ) * (θc : ℂ) - (Real.pi : ℂ)) * Complex.I)) ud
      ≤ 2 * Real.pi * dist θc θd := by
    have h := lipschitzWith_phase.dist_le_mul θc θd
    rwa [Real.coe_toNNReal _ (by positivity)] at h
  rw [hav, one_mul]
  gcongr

/-- Polar parametrization of a complex coordinate by a phase in the unit interval: every
`z : ℂ` equals `‖z‖ · exp((2π θ − π) i)` for some `θ ∈ [0,1]` (`θ = (arg z + π)/(2π)`, lying in
`(0,1]` since `arg z ∈ (−π, π]`). -/
theorem exists_phase_mem_Icc_mul_exp (z : ℂ) :
    ∃ θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧
      (‖z‖ : ℂ) * Complex.exp ((2 * Real.pi * θ - Real.pi) * Complex.I) = z := by
  refine ⟨(z.arg + Real.pi) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg z]) (by positivity)
  · rw [div_le_one (by positivity)]
    linarith [Complex.arg_le_pi z]
  · have hreal : (2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi : ℝ) = z.arg := by
      field_simp
      ring
    rw [show ((2 : ℂ) * (Real.pi : ℂ) * (((z.arg + Real.pi) / (2 * Real.pi) : ℝ) : ℂ)
          - (Real.pi : ℂ))
        = ((2 * Real.pi * ((z.arg + Real.pi) / (2 * Real.pi)) - Real.pi : ℝ) : ℂ) by
          push_cast; ring, hreal]
    exact Complex.norm_mul_exp_arg_mul_I z

open scoped Classical in
/-- The lift splits the `d − 1` cube coordinates into the `r − 1 = #InfinitePlace K − 1`
"modulus" coordinates (fed to a `realSpace`-valued cover map) and the `r₂` "phase" coordinates
(one per complex place). The cardinalities match: `(d − 1) = (r − 1) + r₂` follows from
`r₁ + 2 r₂ = d` (`card_add_two_mul_card_eq_rank`) and `r = r₁ + r₂`
(`card_eq_nrRealPlaces_add_nrComplexPlaces`), with `r ≥ 1` (`Fintype.card_pos`). -/
noncomputable def mixedCubeEquiv : Fin (Module.finrank ℚ K - 1)
    ≃ Fin (Fintype.card (InfinitePlace K) - 1) ⊕ {w : InfinitePlace K // IsComplex w} := by
  apply Fintype.equivOfCardEq
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card (InfinitePlace K) = nrRealPlaces K + nrComplexPlaces K :=
    card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h2 : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    card_add_two_mul_card_eq_rank K
  have hpos : 1 ≤ Fintype.card (InfinitePlace K) := Fintype.card_pos
  have h3 : nrComplexPlaces K = Fintype.card {w : InfinitePlace K // IsComplex w} := rfl
  lia

/-- Lift a `realSpace`-valued cover map `ψ` to a `mixedSpace`-valued map, using the first
`r − 1` cube coordinates as the modulus input to `ψ` and the last `r₂` coordinates as the phases
of the complex places, with the real places carrying the sign pattern `ε`.

At a real place `w` the coordinate is `± (ψ ·) w`; at a complex place `w` it is
`(ψ ·) w · exp((2π θ_w − π) i)`. By construction `normAtAllPlaces (liftToMixed ψ ε c) = ψ (…)`
whenever the modulus values `(ψ ·) w` are nonnegative. -/
noncomputable def liftToMixed (ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K)
    (ε : {w : InfinitePlace K // IsReal w} → Bool)
    (c : Fin (Module.finrank ℚ K - 1) → ℝ) : mixedSpace K :=
  (fun w : {w : InfinitePlace K // IsReal w} ↦
      (if ε w then (1 : ℝ) else -1) * ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1,
    fun w : {w : InfinitePlace K // IsComplex w} ↦
      (ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) w.1 : ℂ) *
        Complex.exp ((2 * Real.pi * c ((mixedCubeEquiv K).symm (Sum.inr w)) - Real.pi) *
          Complex.I))

open scoped Classical in
/-- If the cover map `ψ` is `M₀`-Lipschitz and uniformly bounded by `B` on the cube image, then
its lift `liftToMixed K ψ ε` is globally Lipschitz. The real coordinates are isometric copies of
`ψ`-coordinates (`M₀`); a complex coordinate `(ψ ·) w · exp((2π θ − π) i)` is bounded by the
product estimate `dist (a u) (b v) ≤ ‖a‖ · dist u v + ‖v‖ · dist a b`, contributing
`B · 2π` from the phase (`lipschitzWith_exp_ofReal_mul_I`) and `M₀` from the modulus. -/
theorem lipschitzWith_liftToMixed {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {M₀ : ℝ≥0} {B : ℝ} (hψ : LipschitzWith M₀ ψ) (hB : ∀ c, ‖ψ c‖ ≤ B)
    (ε : {w : InfinitePlace K // IsReal w} → Bool) :
    LipschitzWith (M₀ + (B * (2 * Real.pi)).toNNReal) (liftToMixed K ψ ε) := by
  have hBnn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  set N : ℝ≥0 := M₀ + (B * (2 * Real.pi)).toNNReal with hN
  refine LipschitzWith.of_dist_le_mul fun c d ↦ ?_
  set yc : realSpace K := ψ (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) with hyc
  set yd : realSpace K := ψ (fun i ↦ d ((mixedCubeEquiv K).symm (Sum.inl i))) with hyd
  have hmod : dist yc yd ≤ M₀ * dist c d := by
    rw [hyc, hyd]
    refine (hψ.dist_le_mul _ _).trans ?_
    gcongr
    exact (dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist c d _
  have hmodc : ∀ w : InfinitePlace K, dist (yc w) (yd w) ≤ M₀ * dist c d :=
    fun w ↦ (dist_le_pi_dist yc yd w).trans hmod
  have hyB : ∀ w : InfinitePlace K, ‖(yc w : ℂ)‖ ≤ B := fun w ↦ by
    rw [Complex.norm_real]
    exact (norm_le_pi_norm yc w).trans (hB _)
  rw [liftToMixed, liftToMixed, Prod.dist_eq]
  refine max_le ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
    ((dist_pi_le_iff (by positivity)).mpr fun w ↦ ?_)
  · have hsign : dist ((if ε w then (1 : ℝ) else -1) * yc w.1)
        ((if ε w then (1 : ℝ) else -1) * yd w.1) = dist (yc w.1) (yd w.1) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      split_ifs <;> simp
    rw [hsign]
    refine (hmodc w.1).trans ?_
    gcongr
    rw [hN]
    exact_mod_cast le_self_add
  · refine (dist_mul_exp_phase_le (yc w.1) (yd w.1) _ _).trans ?_
    have hmodcw : dist (yc w.1 : ℂ) (yd w.1 : ℂ) ≤ M₀ * dist c d := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        ← Real.dist_eq]
      exact hmodc w.1
    calc ‖(yc w.1 : ℂ)‖ * (2 * Real.pi * dist (c ((mixedCubeEquiv K).symm (Sum.inr w)))
            (d ((mixedCubeEquiv K).symm (Sum.inr w)))) + dist (yc w.1 : ℂ) (yd w.1 : ℂ)
        ≤ B * (2 * Real.pi * dist c d) + M₀ * dist c d := by
          gcongr
          · exact hyB w.1
          · exact dist_le_pi_dist c d _
      _ = (↑M₀ + ↑(B * (2 * Real.pi)).toNNReal) * dist c d := by
          rw [Real.coe_toNNReal _ (by positivity)]
          ring
      _ = ↑N * dist c d := by rw [hN, NNReal.coe_add]

/-- Every member of `frontierCoverFamily` is **globally bounded** by a single constant `B`:
each face map is continuous and is only ever evaluated on the compact cube (the clamp
`clampUnit` lands in `Icc 0 1`), so its range is bounded; take the supremum over the finitely
many faces. This is the boundedness hypothesis feeding `lipschitzWith_liftToMixed`. -/
theorem exists_bound_frontierCoverFamily :
    ∃ B : ℝ, ∀ s c, ‖frontierCoverFamily K s c‖ ≤ B := by
  classical
  have hbd : ∀ (g : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → realSpace K),
      Continuous g → ∃ B : ℝ, ∀ c, ‖g (clampUnit _ (cubeRelabel K c))‖ ≤ B := by
    intro g hg
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hg).isBounded.subset_closedBall 0
    refine ⟨B, fun c ↦ ?_⟩
    have := hB (mem_image_of_mem g (clampUnit_mem_Icc _ (cubeRelabel K c)))
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  obtain ⟨B₀, hB₀⟩ := hbd _ (contDiff_faceMapZero K).continuous
  choose Bs hBs using fun p : {w : InfinitePlace K // w ≠ w₀} × Bool ↦
    hbd _ (contDiff_faceMapSide K p.1 (if p.2 then 1 else 0)).continuous
  refine ⟨↑(B₀.toNNReal ⊔ Finset.univ.sup fun p ↦ (Bs p).toNNReal), fun s c ↦ ?_⟩
  rcases s with _ | _ | p
  · simp only [frontierCoverFamily, Sum.elim_inl, norm_zero]
    positivity
  · refine (hB₀ c).trans <| (Real.le_coe_toNNReal B₀).trans ?_
    exact_mod_cast le_sup_left
  · refine (hBs p c).trans <| (Real.le_coe_toNNReal (Bs p)).trans ?_
    exact_mod_cast le_sup_of_le_right (Finset.le_sup (f := fun q ↦ (Bs q).toNNReal)
      (Finset.mem_univ p))

/-- **Fibre covering.** If a point `y` of the `realSpace` frontier cover is `normAtAllPlaces x`,
then `x` lies in the cube image of `liftToMixed K ψ ε` for the sign pattern `ε` reading off the
signs of the real coordinates of `x`: the modulus coordinates `(ψ ·) w = normAtPlace w x` are the
absolute values / norms of the coordinates of `x`, and the phases come from the polar form of the
complex coordinates (`exists_phase_mem_Icc_mul_exp`). -/
theorem mem_iUnion_image_liftToMixed_of_eq
    {ψ : (Fin (Fintype.card (InfinitePlace K) - 1) → ℝ) → realSpace K}
    {c' : Fin (Fintype.card (InfinitePlace K) - 1) → ℝ} (hc' : c' ∈ Icc (0 : _) 1)
    {x : mixedSpace K} (hx : normAtAllPlaces x = ψ c') :
    x ∈ ⋃ ε : {w : InfinitePlace K // IsReal w} → Bool, liftToMixed K ψ ε '' Icc 0 1 := by
  choose θ hθmem hθeq using fun w : {w : InfinitePlace K // IsComplex w} ↦
    exists_phase_mem_Icc_mul_exp (x.2 w)
  set ε : {w : InfinitePlace K // IsReal w} → Bool := fun w ↦ decide (0 ≤ x.1 w) with hε
  set c : Fin (Module.finrank ℚ K - 1) → ℝ :=
    fun k ↦ Sum.elim c' θ (mixedCubeEquiv K k) with hc
  have hproj : (fun i ↦ c ((mixedCubeEquiv K).symm (Sum.inl i))) = c' := by
    funext i
    simp [hc]
  have hck : ∀ k, c k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    change Sum.elim c' θ (mixedCubeEquiv K k) ∈ Icc (0 : ℝ) 1
    rcases mixedCubeEquiv K k with i | w
    · exact ⟨hc'.1 i, hc'.2 i⟩
    · exact hθmem w
  refine Set.mem_iUnion.mpr ⟨ε, c, ⟨fun k ↦ (hck k).1, fun k ↦ (hck k).2⟩, ?_⟩
  rw [liftToMixed, hproj]
  have hcph : ∀ w : {w : InfinitePlace K // IsComplex w},
      c ((mixedCubeEquiv K).symm (Sum.inr w)) = θ w := fun w ↦ by rw [hc]; simp
  have hmodreal : ∀ w : {w : InfinitePlace K // IsReal w}, ψ c' w.1 = |x.1 w| := fun w ↦ by
    rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, ← Real.norm_eq_abs]
  have hmodcplx : ∀ w : {w : InfinitePlace K // IsComplex w}, ψ c' w.1 = ‖x.2 w‖ :=
    fun w ↦ by rw [← hx, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2]
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · simp only [hε, hmodreal w]
    by_cases hpos : 0 ≤ x.1 w
    · rw [decide_eq_true hpos, if_pos rfl, one_mul, abs_of_nonneg hpos]
    · rw [decide_eq_false hpos, if_neg (by simp), abs_of_neg (not_le.mp hpos)]
      ring
  · simp only [hcph w, hmodcplx w]
    exact hθeq w

/-- The frontier of `normLeOne K` in `mixedSpace K` is contained in the `normAtAllPlaces`-preimage
of the frontier of its `realSpace` image: `normLeOne K` is the preimage of its image
(`normLeOne_eq_preimage_image`), and `normAtAllPlaces` is continuous, so
`frontier (f ⁻¹' s) ⊆ f ⁻¹' (frontier s)` (`Continuous.frontier_preimage_subset`). -/
theorem frontier_normLeOne_subset_preimage :
    frontier (normLeOne K) ⊆
      normAtAllPlaces ⁻¹' frontier (normAtAllPlaces '' normLeOne K) := by
  conv_lhs => rw [normLeOne_eq_preimage_image K]
  exact (continuous_normAtAllPlaces K).frontier_preimage_subset _

open scoped Classical in
private theorem frontier_normLeOne_subset_iUnion_image_liftToMixed_aux :
    frontier (normLeOne K) ⊆
      ⋃ p : (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) ×
        ({w : InfinitePlace K // IsReal w} → Bool),
        liftToMixed K (frontierCoverFamily K p.1) p.2 '' Icc 0 1 := by
  refine (frontier_normLeOne_subset_preimage K).trans ?_
  refine (Set.preimage_mono (frontier_subset_frontierCoverFamily K)).trans ?_
  rw [Set.preimage_iUnion]
  refine Set.iUnion_subset fun s ↦ ?_
  rintro x ⟨c', hc', hxeq⟩
  obtain ⟨ε, hε⟩ := Set.mem_iUnion.mp
    (mem_iUnion_image_liftToMixed_of_eq (ψ := frontierCoverFamily K s) (c' := c')
      (hc' := hc') (x := x) (hx := hxeq.symm))
  exact Set.mem_iUnion.mpr ⟨(s, ε), hε⟩

open scoped Classical in
/-- **The Lipschitz cover of the frontier of `normLeOne K` in `mixedSpace K`.** Lifting the
`realSpace` frontier cover (`normLeOne_frontier_lipschitz_cover`) along the fibres of
`normAtAllPlaces`: the real-place signs are folded into a finite index together with the existing
faces, and the complex-place phases supply the extra `r₂` cube coordinates, giving
`(r − 1) + r₂ = d − 1` coordinates (`d = finrank ℚ K`). This is the `mixedSpace`-level boundary
regularity needed for the lattice-point count in the mixed embedding. -/
theorem normLeOne_frontier_lipschitz_cover_mixedSpace :
    ∃ (m : ℕ) (M : ℝ≥0)
      (φ : Fin m → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (normLeOne K) ⊆ ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨M₀, hM₀⟩ := exists_lipschitzWith_frontierCoverFamily K
  obtain ⟨B, hB⟩ := exists_bound_frontierCoverFamily K
  set S := (Unit ⊕ Unit ⊕ ({w : InfinitePlace K // w ≠ w₀} × Bool)) ×
    ({w : InfinitePlace K // IsReal w} → Bool)
  set Φ : S → (Fin (Module.finrank ℚ K - 1) → ℝ) → mixedSpace K :=
    fun p ↦ liftToMixed K (frontierCoverFamily K p.1) p.2
  set e := Fintype.equivFin S
  refine ⟨_, M₀ + (B * (2 * Real.pi)).toNNReal, fun j ↦ Φ (e.symm j),
    fun j ↦ lipschitzWith_liftToMixed (hψ := hM₀ _) (hB := hB _) (ε := _), ?_⟩
  rw [e.symm.surjective.iUnion_comp fun p ↦ Φ p '' Icc 0 1]
  exact frontier_normLeOne_subset_iUnion_image_liftToMixed_aux K

open scoped Classical in
/-- **The Lipschitz frontier cover of `normLeOne K`, transported to `index K → ℝ`.** The frontier
of the `stdBasis`-coordinate image `Φ '' normLeOne K` (with `Φ = (stdBasis K).equivFunL`) is
covered by finitely many Lipschitz images of the unit cube `[0,1]^{#(index K) − 1}`. This is the
exact `hlip` regularity hypothesis of `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` with
`ι = index K`, obtained from `normLeOne_frontier_lipschitz_cover_mixedSpace` by post-composing the
charts with the continuous-linear `Φ` (Lipschitz, frontier-preserving as a homeomorphism) and
relabelling the cube dimension via `Fintype.card (index K) − 1 = finrank ℚ K − 1`. -/
theorem normLeOne_frontier_lipschitz_cover_index :
    ∃ (m : ℕ) (M : ℝ≥0)
      (φ : Fin m → (Fin (Fintype.card (index K) - 1) → ℝ) → (index K → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆
          ⋃ j, φ j '' Icc 0 1 := by
  obtain ⟨m, M, φ, hφ, hcov⟩ := normLeOne_frontier_lipschitz_cover_mixedSpace K
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set g : Fin (Fintype.card (index K) - 1) ≃ Fin (Module.finrank ℚ K - 1) := finCongr (by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank])
  refine ⟨m, ‖(Φ : mixedSpace K →L[ℝ] (index K → ℝ))‖₊ * (M * 1),
    fun j c ↦ Φ (φ j (fun a ↦ c (g.symm a))),
    fun j ↦ Φ.lipschitz.comp ((hφ j).comp
      (IsometryEquiv.piCongrLeft' (Y := fun _ ↦ ℝ) g).isometry.lipschitz), ?_⟩
  rw [← Φ.coe_toHomeomorph, ← Φ.toHomeomorph.image_frontier]
  refine (Set.image_mono hcov).trans ?_
  rw [Set.image_iUnion]
  refine Set.iUnion_subset fun j ↦ ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
  exact Set.mem_iUnion.mpr ⟨j, ⟨fun a ↦ c (g a), ⟨fun a ↦ hc.1 _, fun a ↦ hc.2 _⟩, by
    simp⟩⟩

end Chebotarev



/-
# Effective counting of ideals by class and norm residue

The effective (`O(N^{1-1/d})`-error) refinement of mathlib's ideal-counting asymptotics
(`NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`), additionally split by the residue of
the ideal norm modulo a fixed modulus `c`. This is the arithmetic engine of the
Frobenius-fibre equidistribution (Gap B / L2): for `L = K(μ_m)` the Frobenius of an ideal is cut
out by its norm residue, so the fibre count reduces to the counts provided here.

Sources: Gun–Ramaré–Sivaraman, *Counting ideals in ray classes*, JNT 243 (2023) (Thm 1, §3),
specialised; Lang, *Algebraic Number Theory* GTM 110, Ch. VI §3 Thm 3 (the classical
fundamental-domain count); Widmer (Trans. AMS 362 (2010)) for the lattice-point input, already
formalised as `exists_card_inter_smul_lattice_sub_volume_mul_pow_le` (L1) with the Lipschitz
frontier input `normLeOne_frontier_lipschitz_cover` (Gap A).

## Architecture

* `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` — the workhorse: for a full lattice
  `Λ = T '' ℤ^ι` (`T` a linear automorphism), a bounded measurable region `D` with
  Lipschitz-covered frontier, and **any coset translate `ξ` and real dilation `t ≥ 1`**:
  `#((ξ + Λ) ∩ t • D) = vol D / covol Λ · t^d + O(t^{d-1})`, the constant uniform in `ξ`
  (it depends only on the frontier-cover data, as in L1). Proof: linear transport of L1
  (`T⁻¹` carries `Λ` to `ℤ^ι`, scales the volume by `|det T|⁻¹` and composes the Lipschitz
  cover), a translation reduction (translate the region; the cover data is
  translation-invariant), and the floor sandwich `⌊t⌋ • D ⊆ t • D ⊆ ⌈t⌉ • D` to pass from the
  natural dilations of L1 to real `t`.

* sign-orthant refinement: on the region cut out by a fixed sign pattern of the real
  coordinates, the **algebraic** norm of a lattice point has constant sign, so the condition
  `|Norm x| ≡ b (mod c)` becomes `Norm x ≡ ±b`, which is constant on cosets of `c • Λ`
  (`Norm (x + c y) ≡ Norm x (mod c)`). The orthant-cut regions keep Lipschitz-covered
  frontiers (`frontier (A ∩ orthant) ⊆ frontier A ∪ (closure A ∩ coordinate hyperplanes)`,
  and bounded hyperplane pieces are Lipschitz images of the cube).

* `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le` — the per-residue effective ideal
  count: `#{I : N(I) ≤ N, N(I) ≡ a (mod c)} = κ_a N + O(N^{1-1/d})`. Proof: split by ideal
  class; per class, mathlib's principalization dictionary (the `tendsto_norm_le_and_mk_eq_*`
  reduction: ideals of class `C` and norm `≤ s` ↔ cone points of the ideal lattice of a
  representative `J` of norm `≤ s·N(J)`, up to torsion); refine by the norm-residue condition,
  which on the lattice side is a union of cosets of `(c·N(J)) • Λ_J` per sign-orthant; count
  each coset by the workhorse with the Gap-A frontier cover.

* `tendsto_sum_char_mul_cardNormLeResidue_div_of_realized` — the κ-transfer in Fourier form:
  over a subgroup `S ≤ (ℤ/c)ˣ` all of whose residues are *realized* as ideal norms, the leading
  density `κ_a` is constant in `a ∈ S` (Lang VI §3 Thm 3, via the per-class densities), so for
  every nontrivial character `χ : S →* ℂˣ` the twisted average `∑_{s ∈ S} χ(s)·#{N(I) ≤ N,
  N(I) ≡ s}/N` tends to `0` (row orthogonality). This is the `g`-independence of the
  Frobenius-fibre density over the image subgroup of ideal norms.

* `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le_uniform` — the uniform refinement of the
  per-residue count: given the Fourier-decay hypothesis produced by the previous theorem, a
  **single** leading constant `κ` and error constant `C'` serve for every `a ∈ S` simultaneously,
  `#{N(I) ≤ N, N(I) ≡ a} = κ N + O(N^{1-1/d})` uniformly over the realized subgroup.
-/


noncomputable section

namespace Chebotarev

open NumberField Set Submodule

open scoped NNReal nonZeroDivisors Pointwise

section RealScale

open MeasureTheory BoxIntegral BoxIntegral.unitPartition

variable {ι : Type*} [Fintype ι]

/-- The image of `ι → ℤ` inside `ι → ℝ`, abbreviated as in `LatticePointCount`. -/

private theorem isBounded_image_smul_add {δ : Type*} [Fintype δ] {M : ℝ≥0}
    {φ : (δ → ℝ) → (ι → ℝ)} (hφ : LipschitzWith M φ) (c : ℝ) (v : ι → ℝ)
    {A : Set (δ → ℝ)} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded ((fun y ↦ v + c • φ y) '' A) := by
  have hb : Bornology.IsBounded (φ '' A) := hφ.isBounded_image hA
  have heq : (fun y ↦ v + c • φ y) '' A = v +ᵥ (c • (φ '' A)) := by
    ext z
    simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨c • φ y, ⟨φ y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨u, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [heq]
  exact (hb.smul₀ c).vadd v

private theorem diam_ceil_fibre_le {d : ℕ} (N : ℕ) (hN0 : (0 : ℝ) < N) (w : Fin d → ℤ) :
    Metric.diam (Set.Icc (0 : Fin d → ℝ) 1 ∩ (fun y k ↦ ⌈(N : ℝ) * y k⌉) ⁻¹' {w}) ≤ 1 / N := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun y hy y' hy' ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro k
  have hyv : (⌈(N : ℝ) * y k⌉ : ℤ) = w k := congrFun hy.2 k
  have hyv' : (⌈(N : ℝ) * y' k⌉ : ℤ) = w k := congrFun hy'.2 k
  have hce : ⌈(N : ℝ) * y k⌉ = ⌈(N : ℝ) * y' k⌉ := hyv.trans hyv'.symm
  have h1 : (⌈(N : ℝ) * y k⌉ : ℝ) - 1 < (N : ℝ) * y k ∧ (N : ℝ) * y k ≤ ⌈(N : ℝ) * y k⌉ :=
    Int.ceil_eq_iff.mp rfl
  have h2 : (⌈(N : ℝ) * y' k⌉ : ℝ) - 1 < (N : ℝ) * y' k ∧ (N : ℝ) * y' k ≤ ⌈(N : ℝ) * y' k⌉ :=
    Int.ceil_eq_iff.mp rfl
  rw [hce] at h1
  have habs : |(N : ℝ) * y k - (N : ℝ) * y' k| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [Real.dist_eq, show y k - y' k = ((N : ℝ) * y k - (N : ℝ) * y' k) / N by
      field_simp, abs_div, abs_of_pos hN0]
  rw [div_le_div_iff_of_pos_right hN0]
  exact habs

/-- **Real-scale scaled-translated chart count.** For an `M`-Lipschitz map `φ` and a real scale
`c ≥ 1`, the number of unit grid cells (`index 1`) meeting the scaled-and-translated chart image
`{v + c • φ y : y ∈ [0,1]ᵈ⁻¹}` is at most `(2⌈M⌉₊ + 1)ᵈ · (⌈c⌉₊ + 1)ᵈ⁻¹ = O(cᵈ⁻¹)`. This is the
chart core of `LatticePointCount`'s `ncard_index_image_chart_le` adapted to count the *unit* grid
against the *region scaled by `c`*: subdivide `[0,1]ᵈ⁻¹` into the `(⌈c⌉₊+1)ᵈ⁻¹` fibres of
`y ↦ ⌈⌈c⌉₊ yₖ⌉`; each fibre has diameter `≤ 1/⌈c⌉₊`, so the `(v + c • φ ·)`-image has diameter
`≤ c·M/⌈c⌉₊ ≤ M` (as `c ≤ ⌈c⌉₊`), hence meets `≤ (2⌈M⌉₊+1)ᵈ` unit cells. -/
private theorem ncard_index1_image_smul_chart_le {M : ℝ≥0}
    {φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ : LipschitzWith M φ)
    {c : ℝ} (hc : 1 ≤ c) (v : ι → ℝ) :
    (index 1 '' ((fun y ↦ v + c • φ y) '' Set.Icc 0 1)).ncard
      ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
  classical
  set N : ℕ := ⌈c⌉₊ with hN
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have hN1 : 1 ≤ N := Nat.one_le_ceil_iff.mpr hcpos
  have hNne : NeZero N := ⟨Nat.one_le_iff_ne_zero.mp hN1⟩
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hNne.out
  have hcN : c ≤ (N : ℝ) := Nat.le_ceil c
  set ψ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun y ↦ v + c • φ y with hψ
  have hψbdd : ∀ A : Set (Fin (Fintype.card ι - 1) → ℝ), Bornology.IsBounded A →
      Bornology.IsBounded (ψ '' A) := fun A hA ↦ isBounded_image_smul_add hφ c v hA
  set q : (Fin (Fintype.card ι - 1) → ℝ) → (Fin (Fintype.card ι - 1) → ℤ) :=
    fun y k ↦ ⌈(N : ℝ) * y k⌉ with hq
  set T : Finset (Fin (Fintype.card ι - 1) → ℤ) :=
    Finset.Icc (0 : Fin (Fintype.card ι - 1) → ℤ) (fun _ ↦ (N : ℤ)) with hT
  have hdiam : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      Metric.diam (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}) ≤ 1 / N :=
    fun w ↦ diam_ceil_fibre_le N hN0 w
  have hcover : index 1 '' (ψ '' Set.Icc 0 1) ⊆
      ⋃ w ∈ T, index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w})) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hyT : q y ∈ T := by
      rw [hT, Finset.mem_Icc]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simp only [hq, Pi.zero_apply]
        rw [Int.le_ceil_iff]
        have h0 : (0 : ℝ) ≤ (N : ℝ) * y k := mul_nonneg hN0.le (hy.1 k)
        push_cast
        linarith
      · simp only [hq]
        rw [Int.ceil_le]
        have hyk : y k ≤ 1 := (hy.2 k)
        push_cast
        nlinarith [hN0]
    exact Set.mem_biUnion hyT ⟨ψ y, ⟨y, ⟨hy, rfl⟩, rfl⟩, rfl⟩
  have hpiece : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).ncard
        ≤ (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι := by
    intro w
    set S : Set (Fin (Fintype.card ι - 1) → ℝ) :=
      Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w} with hS
    have hSbdd : Bornology.IsBounded S :=
      (Metric.isBounded_Icc 0 1).subset Set.inter_subset_left
    have hbddφ : Bornology.IsBounded (ψ '' S) := hψbdd S hSbdd
    have hdimg : Metric.diam (ψ '' S) ≤ (M : ℝ) := by
      refine Metric.diam_le_of_forall_dist_le M.coe_nonneg ?_
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      have hdd : dist (ψ y) (ψ y') = |c| * dist (φ y) (φ y') := by
        simp only [hψ, dist_add_left, dist_smul₀, Real.norm_eq_abs]
      have hφd : dist (φ y) (φ y') ≤ (M : ℝ) * (1 / N) := by
        refine (hφ.dist_le_mul y y').trans ?_
        refine mul_le_mul_of_nonneg_left ?_ M.coe_nonneg
        exact (Metric.dist_le_diam_of_mem hSbdd hy hy').trans (hdiam w)
      rw [hdd, abs_of_pos hcpos]
      have hfin : c * ((M : ℝ) * (1 / N)) ≤ (M : ℝ) := by
        rw [mul_one_div, mul_div_assoc', div_le_iff₀ hN0]
        nlinarith [hcN, M.coe_nonneg]
      exact le_trans (mul_le_mul_of_nonneg_left hφd hcpos.le) hfin
    refine (ncard_index_image_le_of_diam_le 1 M.coe_nonneg ?_ hbddφ).trans ?_
    · simpa using hdimg
    · simp
  have hfin : ∀ w : Fin (Fintype.card ι - 1) → ℤ,
      (index 1 '' (ψ '' (Set.Icc (0 : Fin (Fintype.card ι - 1) → ℝ) 1 ∩ q ⁻¹' {w}))).Finite :=
    fun w ↦ setFinite_index_image_of_isBounded 1
      (hψbdd _ ((Metric.isBounded_Icc 0 1).subset Set.inter_subset_left))
  refine (Set.ncard_le_ncard hcover (T.finite_toSet.biUnion fun w _ ↦ hfin w)).trans ?_
  refine (Finset.set_ncard_biUnion_le T _).trans ?_
  refine (Finset.sum_le_sum fun w _ ↦ hpiece w).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardT : T.card = (N + 1) ^ (Fintype.card ι - 1) := by
    rw [hT, Pi.card_Icc]
    simp only [Pi.zero_apply]
    have hk : ∀ k : Fin (Fintype.card ι - 1),
        (Finset.Icc (0 : ℤ) (N : ℤ)).card = N + 1 := by
      intro k
      rw [Int.card_Icc]
      simp
    rw [Finset.prod_congr rfl fun k _ ↦ hk k, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hcardT, Nat.cast_id]

/-- **Translate-uniform, real-scale lattice-point count (explicit constant).** For a bounded
measurable `s` whose frontier is covered by `m` images of `M`-Lipschitz maps, *any* coset
translate `w` of the standard lattice, and *any* real dilation `c ≥ 1`, the number of points of
`c⁻¹ • (w +ᵥ ℤ^ι)` in `s` differs from `vol(s)·cᵈ` by at most
`(m·(2⌈M⌉₊+1)ᵈ·3ᵈ⁻¹)·cᵈ⁻¹`. The constant depends only on the cover data and the dimension —
crucially **not** on `w`, `c`, or `vol s` — so it survives the translation reduction in the main
proof, where the translate `w/c` varies. The proof reduces, via a scaling bijection (`x ↦ c•x`)
and a translation bijection (`x ↦ x - w`), to the unit-grid count of `LatticePointCount`'s
`abs_card_inter_sub_volume_mul_pow_le` applied to the region `R = -w +ᵥ c•s`, whose boundary
cells are counted by `ncard_index1_image_smul_chart_le`. -/
private theorem abs_cardR_translate_sub_volume_le {s : Set (ι → ℝ)}
    (hbdd : Bornology.IsBounded s) (hmeas : MeasurableSet s) {m : ℕ} {M : ℝ≥0}
    {φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)} (hφ : ∀ j, LipschitzWith M (φ j))
    (hcov : frontier s ⊆ ⋃ j, φ j '' Set.Icc 0 1) (w : ι → ℝ) {c : ℝ} (hc : 1 ≤ c) :
    |(Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)))) : ℝ) - volume.real s * c ^ Fintype.card ι|
      ≤ (m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1) : ℕ)
          * c ^ (Fintype.card ι - 1) := by
  classical
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le one_pos hc
  have hc0 : c ≠ 0 := hcpos.ne'
  set R : Set (ι → ℝ) := (-w) +ᵥ (c • s) with hR
  have hcount : Nat.card ↑(s ∩ c⁻¹ • (w +ᵥ ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)))) = Nat.card ↑(R ∩ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))) := by
    have hbij1 : ↑(s ∩ c⁻¹ • (w +ᵥ ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)))) ≃ ↑(c • s ∩ (w +ᵥ ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight hc0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hc0,
          ← Set.mem_inv_smul_set_iff₀ hc0])
    rw [Nat.card_congr hbij1]
    have heq : (-w) +ᵥ ((c • s) ∩ (w +ᵥ ((Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) : Set (ι → ℝ)))) = R ∩ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) := by
      rw [Set.vadd_set_inter, hR]
      congr 1
      rw [vadd_vadd]
      simp
    rw [← heq]
    exact (Nat.card_image_of_injective (fun a b h ↦ by simpa using h) _).symm
  rw [hcount]
  have hRbdd : Bornology.IsBounded R := (hbdd.smul₀ c).vadd (-w)
  have hRmeas : MeasurableSet R := (hmeas.const_smul_of_ne_zero hc0).const_vadd (-w)
  have hbridge := abs_card_inter_sub_volume_mul_pow_le hRbdd hRmeas (n := 1) le_rfl
  rw [Nat.cast_one, inv_one, one_smul, one_pow, mul_one] at hbridge
  have hvolR : volume.real R = c ^ Fintype.card ι * volume.real s := by
    rw [hR, Measure.real, measure_vadd, ← Measure.real,
      show volume.real (c • s) = |c| ^ (Fintype.card ι) * volume.real s by
        rw [Measure.real, Measure.real, MeasureTheory.Measure.addHaar_smul,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), abs_pow, Module.finrank_pi],
      abs_of_pos hcpos]
  rw [hvolR] at hbridge
  have hchart_eq : ∀ j, (-w) +ᵥ (c • (φ j '' Set.Icc 0 1))
      = (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    intro j
    ext z
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨u, ⟨v, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [vadd_eq_add]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨c • φ j y, ⟨φ j y, ⟨y, hy, rfl⟩, rfl⟩, by simp [vadd_eq_add]⟩
  have hfrontR : frontier R ⊆ ⋃ j, (fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1 := by
    have hcfr : c • frontier s = frontier (c • s) := by
      have := (Homeomorph.smulOfNeZero c hc0).image_frontier s
      simpa using this
    have hfr : frontier R = (-w) +ᵥ (c • frontier s) := by
      have h1 : frontier R = (Homeomorph.addLeft (-w)) '' frontier (c • s) :=
        ((Homeomorph.addLeft (-w)).image_frontier (c • s)).symm
      rw [h1, ← hcfr]
      rfl
    rw [hfr]
    refine (Set.vadd_set_mono (Set.smul_set_mono hcov)).trans ?_
    rw [Set.smul_set_iUnion, Set.vadd_set_iUnion]
    exact Set.iUnion_mono fun j ↦ (hchart_eq j).le
  have hbdcell : (index 1 '' frontier R).ncard ≤
      (m * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι) * (⌈c⌉₊ + 1) ^ (Fintype.card ι - 1) := by
    have hfin : ∀ j : Fin m, (index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1)).Finite :=
      fun j ↦ setFinite_index_image_of_isBounded 1
        (isBounded_image_smul_add (hφ j) c (-w) (Metric.isBounded_Icc 0 1))
    have hsub : index 1 '' frontier R ⊆
        ⋃ j, index 1 '' ((fun y ↦ (-w) + c • φ j y) '' Set.Icc 0 1) := by
      rw [← Set.image_iUnion]
      exact Set.image_mono hfrontR
    refine (Set.ncard_le_ncard hsub (Set.finite_iUnion hfin)).trans ?_
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ncard_index1_image_smul_chart_le (hφ j) hc (-w)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
    rfl
  rw [mul_comm (c ^ Fintype.card ι) (volume.real s)] at hbridge
  refine hbridge.trans ((Nat.cast_le.mpr hbdcell).trans ?_)
  push_cast
  have hpow : ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1) ≤
      3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : (⌈c⌉₊ : ℝ) < c + 1 := Nat.ceil_lt_add_one hcpos.le
    nlinarith [hc]
  calc (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * ((⌈c⌉₊ : ℝ) + 1) ^ (Fintype.card ι - 1)
      ≤ (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι
          * (3 ^ (Fintype.card ι - 1) * c ^ (Fintype.card ι - 1)) := by
        gcongr
    _ = (m : ℝ) * (2 * ⌈(M : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1)
          * c ^ (Fintype.card ι - 1) := by ring

end RealScale

/-- **Effective coset lattice-point count** (Widmer / GRS Theorem 3 as used; the
translate-and-transport closure of L1). For a full lattice `T '' ℤ^ι` (`T` a linear
automorphism of `ι → ℝ`) and a bounded measurable region `D` whose frontier is covered by
finitely many Lipschitz images of the unit cube, the number of points of **any** coset
`ξ + T '' ℤ^ι` in the real dilation `t • D` is `vol D / |det T| · t ^ d + O(t ^ (d-1))`,
with the implied constant **uniform in the translate `ξ`** (it depends only on the cover
data and `T`, as the L1 constant depends only on the cover data). -/
theorem exists_card_coset_inter_smul_sub_volume_mul_rpow_le
    {ι : Type*} [Fintype ι] (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (D : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded D) (hmeas : MeasurableSet D)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ C : ℝ, ∀ ξ : ι → ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ∩ t • D) : ℝ)
          - MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|
            * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1 : ℕ) := by
  classical
  obtain ⟨m, M, φ, hφ, hcov⟩ := hlip
  set D' : Set (ι → ℝ) := T.symm '' D with hD'
  set Ts : (ι → ℝ) →L[ℝ] (ι → ℝ) := (T.symm.toContinuousLinearEquiv : (ι → ℝ) →L[ℝ] (ι → ℝ))
    with hTs
  have hTslip : LipschitzWith ‖Ts‖₊ (T.symm : (ι → ℝ) → (ι → ℝ)) := by
    simpa [hTs] using Ts.lipschitz
  have hD'bdd : Bornology.IsBounded D' := hTslip.isBounded_image hbdd
  have hD'meas : MeasurableSet D' :=
    (T.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr hmeas
  set M' : ℝ≥0 := ‖Ts‖₊ * M
  set φ' : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) := fun j ↦ T.symm ∘ φ j with hφ'
  have hφ'lip : ∀ j, LipschitzWith M' (φ' j) := fun j ↦ hTslip.comp (hφ j)
  have hcov' : frontier D' ⊆ ⋃ j, φ' j '' Set.Icc 0 1 := by
    have hfr : frontier D' = T.symm '' frontier D := by
      have h := (T.symm.toContinuousLinearEquiv.toHomeomorph).image_frontier D
      simpa [hD'] using h.symm
    rw [hfr]
    refine (Set.image_mono hcov).trans ?_
    rw [Set.image_iUnion]
    refine Set.iUnion_mono fun j ↦ ?_
    rw [Set.image_image]
    exact le_rfl
  have hvolD' : MeasureTheory.volume.real D' =
      MeasureTheory.volume.real D / |LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| := by
    have hcoe : (⇑T.symm : (ι → ℝ) → (ι → ℝ)) = ⇑(T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) := rfl
    rw [hD', MeasureTheory.Measure.real, MeasureTheory.Measure.real, hcoe,
      MeasureTheory.Measure.addHaar_image_linearMap,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
    have hdet : LinearMap.det (T.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) =
        (LinearMap.det (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))⁻¹ := by
      rw [← LinearEquiv.coe_det, ← LinearEquiv.coe_det, LinearEquiv.det_symm]
      simp [Units.val_inv_eq_inv_val]
    rw [hdet, abs_inv, div_eq_mul_inv]
    ring
  refine ⟨(m * (2 * ⌈(M' : ℝ)⌉₊ + 1) ^ Fintype.card ι * 3 ^ (Fintype.card ι - 1) : ℕ), ?_⟩
  intro ξ t ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have hcount : Nat.card ↑((ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))))
        ∩ t • D)
      = Nat.card ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) := by
    have hinj : Function.Injective (T.symm : (ι → ℝ) → (ι → ℝ)) := T.symm.injective
    rw [← Nat.card_image_of_injective hinj, Set.image_inter hinj]
    have h1 : T.symm '' (ξ +ᵥ (T '' (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))))
        = (T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)) := by
      rw [← Set.image_vadd, ← Set.image_vadd, Set.image_image, Set.image_image]
      exact Set.image_congr' (fun z ↦ by simp [vadd_eq_add, map_add])
    have h2 : T.symm '' (t • D) = t • D' := by rw [hD', image_smul_set]
    rw [h1, h2, Set.inter_comm]
    have hbij : ↑(D' ∩ t⁻¹ • ((T.symm ξ) +ᵥ
          (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ≃
        ↑(t • D' ∩ ((T.symm ξ) +ᵥ (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) :=
      Equiv.subtypeEquiv (Equiv.smulRight ht0) (fun x ↦ by
        simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ ht0,
          ← Set.mem_inv_smul_set_iff₀ ht0])
    rw [Nat.card_congr hbij]
  rw [hcount, ← hvolD']
  exact abs_cardR_translate_sub_volume_le hD'bdd hD'meas hφ'lip hcov' (T.symm ξ) ht

/-- **Norm is coset-constant modulo `M`.** For `x y : 𝓞 K` and `M : ℕ`, the algebraic norm
satisfies `Algebra.norm ℤ (x + M·y) ≡ Algebra.norm ℤ x (mod M)`. Proof: the norm is the
determinant of the left-multiplication matrix in a fixed `ℤ`-basis; reducing the matrix entries
mod `M` kills the `M·(leftMulMatrix y)` summand (the determinant commutes with the reduction ring
hom), so the two determinants agree in `ZMod M`. -/
private theorem natCast_algebraNorm_add_nsmul_mul {K : Type*} [Field K] [NumberField K]
    (M : ℕ) (x y : 𝓞 K) :
    ((Algebra.norm ℤ (x + (M : 𝓞 K) * y) : ℤ) : ZMod M) = ((Algebra.norm ℤ x : ℤ) : ZMod M) := by
  classical
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, Int.cast_det, Int.cast_det]
  congr 1
  rw [show (M : 𝓞 K) * y = M • y from (nsmul_eq_mul _ _).symm, map_add, map_nsmul]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Int.cast_add]
  rw [show (((M • (Algebra.leftMulMatrix b) y i j) : ℤ) : ZMod M) = 0 by
    rw [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul], add_zero]

open Classical NumberField.InfinitePlace in
/-- **Signed product formula for the rational norm.** For `y : K`,
`Algebra.norm ℚ y = (∏_{w real} σ_w y) · (∏_{w complex} ‖σ_w y‖²)`, where `σ_w` is the embedding
attached to the place `w` (real-valued for a real place). The complex factor is nonnegative, so
the **sign** of the norm is the product of the signs of the real embeddings — the input to the
sign-orthant decomposition. Proof: group `Algebra.norm_eq_prod_embeddings` over the fibres of
`InfinitePlace.mk`; a real place contributes its single real embedding, a complex place its
conjugate pair `σ · conj σ = ‖σ‖²`. -/
private theorem norm_eq_prod_real_emb_mul_prod_complex {K : Type*} [Field K] [NumberField K]
    (y : K) :
    ((Algebra.norm ℚ y : ℝ)) =
      (∏ w : {w : InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y) *
        (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2) := by
  classical
  have hcc : ((Algebra.norm ℚ y : ℝ) : ℂ) =
      ((∏ w : {w : InfinitePlace K // IsReal w}, embedding_of_isReal w.2 y : ℝ) : ℂ) *
        ((∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) y‖ ^ 2 : ℝ) : ℂ) := by
    have hperplace : ∀ w : InfinitePlace K,
        ∏ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ ↦ mk ψ = w), ψ y =
          if hw : IsReal w then ((embedding_of_isReal hw y : ℝ) : ℂ)
          else (‖(embedding w) y‖ ^ 2 : ℝ) := by
      intro w
      have hfilter : Finset.univ.filter (fun ψ : K →+* ℂ ↦ mk ψ = w)
          = {embedding w, ComplexEmbedding.conjugate (embedding w)} := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        conv_lhs => rw [← mk_embedding w, mk_eq_iff, ComplexEmbedding.conjugate,
          star_involutive.eq_iff]
      rw [hfilter]
      by_cases hw : IsReal w
      · rw [dif_pos hw, ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw),
          Finset.insert_eq_self.mpr (Finset.mem_singleton_self _), Finset.prod_singleton,
          embedding_of_isReal_apply hw]
      · rw [dif_neg hw, Finset.prod_pair]
        · rw [ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]
          norm_cast
          rw [Complex.normSq_eq_norm_sq]
        · rw [Ne, eq_comm, ← ComplexEmbedding.isReal_iff, ← isReal_iff]; exact hw
    have hemb : (algebraMap ℚ ℂ) (Algebra.norm ℚ y) = ∏ ψ : K →+* ℂ, ψ y := by
      rw [Algebra.norm_eq_prod_embeddings ℚ ℂ y]
      exact (Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun ψ : K →+* ℂ ↦ ψ y)
        (fun σ : K →ₐ[ℚ] ℂ ↦ σ y) (fun ψ ↦ by simp [RingHom.equivRatAlgHom_apply])).symm
    rw [show ((Algebra.norm ℚ y : ℝ) : ℂ) = (algebraMap ℚ ℂ) (Algebra.norm ℚ y) by
        rw [eq_ratCast (algebraMap ℚ ℂ), Complex.ofReal_ratCast], hemb,
      ← Finset.prod_fiberwise (g := fun ψ : K →+* ℂ ↦ mk ψ) (f := fun ψ ↦ ψ y) Finset.univ]
    simp_rw [hperplace]
    rw [prod_eq_prod_mul_prod]
    congr 1
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_pos w.2]), Complex.ofReal_prod]
    · rw [Finset.prod_congr rfl (fun w _ ↦ by rw [dif_neg (not_isReal_iff_isComplex.mpr w.2)]),
        Complex.ofReal_prod]
  exact_mod_cast hcc

/-- **Sign of a product of reals from a sign pattern.** If `f w < 0` exactly for `w ∈ s` and
`f w > 0` otherwise, then `∏ w, f w = (-1)^{#s} · ∏ w, |f w|`. -/
private theorem prod_eq_neg_one_pow_card_mul_prod_abs {ι : Type*} [Fintype ι]
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] (s : Finset ι)
    (f : ι → R) (hpos : ∀ w ∉ s, 0 < f w) (hneg : ∀ w ∈ s, f w < 0) :
    (∏ w, f w) = (-1) ^ (s.card) * (∏ w, |f w|) := by
  classical
  rw [← Finset.prod_mul_prod_compl s f, ← Finset.prod_mul_prod_compl s (fun w ↦ |f w|),
    show ((-1 : R)) ^ s.card = ∏ w ∈ s, (-1 : R) by rw [Finset.prod_const],
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · exact Finset.prod_congr rfl (fun w hw ↦ by rw [neg_one_mul, abs_of_neg (hneg w hw), neg_neg])
  · exact Finset.prod_congr rfl (fun w hw ↦ (abs_of_pos (hpos w (Finset.mem_compl.mp hw))).symm)

open Classical NumberField.InfinitePlace NumberField.mixedEmbedding in
/-- **Sign of the integer norm on a sign-orthant.** If the real coordinates of
`mixedEmbedding K y` are negative exactly on `s` (and positive off `s`), then
`(Algebra.norm ℤ y).natAbs = (-1)^{#s} · Algebra.norm ℤ y` in `ℤ`. This makes the *absolute*
norm residue equal to a coset-constant (signed) residue on each orthant. -/
private theorem natAbs_norm_eq_neg_one_pow_mul_norm {K : Type*} [Field K] [NumberField K]
    (y : 𝓞 K) (s : Finset {w : InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (mixedEmbedding K (y : K)).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (mixedEmbedding K (y : K)).1 w) :
    ((Algebra.norm ℤ y).natAbs : ℤ) = (-1) ^ (s.card) * (Algebra.norm ℤ y : ℤ) := by
  classical
  have hcoe : ((Algebra.norm ℤ y : ℤ) : ℝ) = Algebra.norm ℚ (y : K) := by
    rw [← Algebra.coe_norm_int]; push_cast; ring
  have hcpx : 0 ≤
      (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y : K)‖ ^ 2) :=
    Finset.prod_nonneg (fun w _ ↦ sq_nonneg _)
  have hmix : ∀ w : {w : InfinitePlace K // IsReal w},
      embedding_of_isReal w.2 (y : K) = (mixedEmbedding K (y : K)).1 w := fun w ↦ by
    rw [mixedEmbedding_apply_isReal]
  have hneg' : ∀ w ∈ s, embedding_of_isReal w.2 (y : K) < 0 := fun w hw ↦ by
    rw [hmix]; exact hneg w hw
  have hpos' : ∀ w ∉ s, 0 < embedding_of_isReal w.2 (y : K) := fun w hw ↦ by
    rw [hmix]; exact hpos w hw
  have hsign := prod_eq_neg_one_pow_card_mul_prod_abs s
    (fun w : {w : InfinitePlace K // IsReal w} ↦ embedding_of_isReal w.2 (y : K)) hpos' hneg'
  have hnf := norm_eq_prod_real_emb_mul_prod_complex (K := K) (y : K)
  have habs : |((Algebra.norm ℚ (y : K) : ℝ))|
      = (∏ w : {w : InfinitePlace K // IsReal w}, |embedding_of_isReal w.2 (y : K)|) *
        (∏ w : {w : InfinitePlace K // IsComplex w}, ‖(w.1.embedding) (y : K)‖ ^ 2) := by
    rw [hnf, abs_mul, abs_of_nonneg hcpx, Finset.abs_prod]
  have hkeyR : ((Algebra.norm ℚ (y : K) : ℝ))
      = (-1) ^ (s.card) * |((Algebra.norm ℚ (y : K) : ℝ))| := by
    rw [habs]
    conv_lhs => rw [hnf, hsign]
    ring
  have hZ' : (Algebra.norm ℤ y : ℤ) = (-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs : ℤ) := by
    have hZ : ((Algebra.norm ℤ y : ℤ) : ℝ)
        = ((-1) ^ (s.card) * ((Algebra.norm ℤ y).natAbs : ℤ) : ℤ) := by
      push_cast
      rw [hcoe]
      exact hkeyR
    exact_mod_cast hZ
  conv_rhs => rw [hZ']
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

open Ideal in
/-- **Class split of the residue count.** The number of nonzero integral ideals of norm `≤ N`
with norm residue `a (mod c)` is the sum over the (finite) class group of the per-class counts.
The class group is a `Fintype`; finiteness of each fibre follows from
`Ideal.finite_setOfPred_absNorm_le₀`. -/
private theorem card_norm_le_residue_eq_sum_class {K : Type*} [Field K] [NumberField K]
    (c : ℕ) [NeZero c] (a : ZMod c) (N : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a}
    = ∑ C : ClassGroup (𝓞 K),
        Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := by
  classical
  have hbase : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N} :=
    Ideal.finite_setOfPred_absNorm_le₀ N
  have hfin : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} :=
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hfinC : ∀ C : ClassGroup (𝓞 K), Finite {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} := fun C ↦
    Finite.of_injective (fun I ↦ (⟨I.1, I.2.1.1⟩ :
      {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  have hF : Fintype {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} := Fintype.ofFinite _
  have hFC : ∀ C, Fintype {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} :=
    fun C ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,
    Finset.sum_congr rfl (fun C _ ↦ Nat.card_eq_fintype_card (α := {I : (Ideal (𝓞 K))⁰ //
      (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C})),
    ← Fintype.card_sigma]
  refine Fintype.card_congr ((Equiv.sigmaFiberEquiv (fun I :
    {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
      ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} ↦ ClassGroup.mk0 I.1)).symm.trans ?_)
  refine Equiv.sigmaCongrRight (fun C ↦ ?_)
  exact {
    toFun := fun I ↦ ⟨I.1.1, I.1.2, I.2⟩
    invFun := fun I ↦ ⟨⟨I.1, I.2.1⟩, I.2.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

/-- **Modular cancellation.** `m ≡ a (mod c)` iff `m·NJ ≡ a·NJ (mod c·NJ)` (for `NJ > 0`).
This transports the norm residue through the principalization map `I ↦ J · I`, under which the
norm is multiplied by `N(J)`. -/
private theorem natCast_eq_iff_mul_natCast_eq (cc NJ m a : ℕ) (hNJ : 0 < NJ) :
    ((m : ZMod cc) = (a : ZMod cc)) ↔
      (((m * NJ : ℕ) : ZMod (cc * NJ)) = ((a * NJ : ℕ) : ZMod (cc * NJ))) := by
  rw [ZMod.natCast_eq_natCast_iff, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.ModEq,
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right]
  exact ⟨fun h ↦ by rw [h], fun h ↦ Nat.eq_of_mul_eq_mul_right hNJ h⟩

open Ideal Submodule in
/-- **Principalization correspondence (per ideal).** Under `I ↦ J · I` (`Equiv.dvd J`, with
`ClassGroup.mk0 J = C⁻¹`), the predicate "`I` has norm `≤ N`, residue `a (mod c)`, and class `C`"
corresponds to "`J · I` is principal, has norm `≤ N·N(J)`, and residue `a·N(J) (mod c·N(J))`":
`mk0 I = C ↔ IsPrincipal (J·I)` (since `mk0 (J·I) = C⁻¹·mk0 I`), the norm scales by `N(J)`, and
the residue transports by `natCast_eq_iff_mul_natCast_eq`. -/
private theorem principalize_iff {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c]
    (a : ZMod c) (N : ℕ) (C : ClassGroup (𝓞 K)) (J I : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K))) :
    ((Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C) ↔
      (IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∧
        Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ≤
          N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))))) := by
  classical
  have hnorm : absNorm (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
      = absNorm (I : Ideal (𝓞 K)) * absNorm (J : Ideal (𝓞 K)) := by
    simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, _root_.map_mul]; ring
  have hprin : IsPrincipal (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ↔
      ClassGroup.mk0 I = C := by
    have hmem : (((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ :=
      SetLike.coe_mem _
    rw [← ClassGroup.mk0_eq_one_iff hmem]
    have hmk : ClassGroup.mk0 (⟨(((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)), hmem⟩ :
        (Ideal (𝓞 K))⁰) = ClassGroup.mk0 ((Equiv.dvd J) I : (Ideal (𝓞 K))⁰) := by congr 1
    rw [hmk, Equiv.dvd_apply, map_mul, hJ, inv_mul_eq_one, eq_comm]
  rw [hprin, hnorm]
  have hres : (((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ↔
      (((Ideal.absNorm (I : Ideal (𝓞 K)) * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
          ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
        ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
          ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))) := by
    rw [show ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a ↔
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = ((a.val : ℕ) : ZMod c) by
      rw [ZMod.natCast_val, ZMod.cast_id]]
    exact natCast_eq_iff_mul_natCast_eq c (absNorm (J : Ideal (𝓞 K)))
      (absNorm (I : Ideal (𝓞 K))) a.val hNJ
  have hnle : (absNorm (I : Ideal (𝓞 K)) * absNorm (J : Ideal (𝓞 K)) ≤
      N * absNorm (J : Ideal (𝓞 K))) ↔ (absNorm (I : Ideal (𝓞 K)) ≤ N) :=
    Nat.mul_le_mul_right_iff hNJ
  rw [hnle, ← hres]
  tauto

open Ideal Submodule in
/-- **Principalization (`Nat.card` level).** With `ClassGroup.mk0 J = C⁻¹`, the count of class-`C`
ideals of norm `≤ N` and residue `a (mod c)` equals the count of `J`-divisible principal ideals
of norm `≤ N·N(J)` and residue `a·N(J) (mod c·N(J))`. The bijection is `I ↦ J · I`
(`Equiv.dvd J`); the predicate correspondence is `principalize_iff`. -/
private theorem card_principalize {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c]
    (a : ZMod c) (N : ℕ) (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K))) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C}
    = Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
        (IsPrincipal (I : Ideal (𝓞 K)) ∧
        Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K)))) =
          ((a.val * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) :
            ZMod (c * Ideal.absNorm (J : Ideal (𝓞 K))))))} := by
  classical
  simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
  exact Nat.card_congr
    (((Equiv.dvd J).subtypeEquiv (fun I ↦ principalize_iff c a N C J I hJ hNJ)).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : (Ideal (𝓞 K))⁰ ↦ J ∣ I) _))

/-- **`ℤ`-span transport along an `ℝ`-linear equivalence.** For an `ℝ`-linear equivalence `f` and a
set `S`, the image of the `ℤ`-span of `S` is the `ℤ`-span of the image (as sets). -/
private theorem map_span_int_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E ≃ₗ[ℝ] F) (S : Set E) :
    f '' (span ℤ S : Set E) = (span ℤ (f '' S) : Set F) := by
  simpa using congrArg SetLike.coe (Submodule.map_span (f.restrictScalars ℤ).toLinearMap S)

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Homogeneity of the norm-bounded cone region.** For `t ≥ 1`, the slice of the fundamental
cone of mixed norm `≤ t ^ d` (`d = [K:ℚ]`) is the real dilation `t • normLeOne K`: scaling by `t`
preserves the cone (`smul_mem_iff_mem`) and multiplies the norm by `t ^ d`
(`mixedEmbedding.norm_smul`, `|t| = t`). -/
private theorem cone_normLe_eq_smul_normLeOne {K : Type*} [Field K] [NumberField K] {t : ℝ}
    (ht : 1 ≤ t) :
    {x : mixedSpace K | x ∈ fundamentalCone K ∧
        mixedEmbedding.norm x ≤ t ^ (Module.finrank ℚ K)} = t • normLeOne K := by
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht
  have htne : t ≠ 0 := ht0.ne'
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set, normLeOne, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hcone, hnorm⟩
    refine ⟨t⁻¹ • x, ⟨(smul_mem_iff_mem (inv_ne_zero htne)).mpr hcone, ?_⟩, ?_⟩
    · rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht0), inv_pow,
        inv_mul_le_one₀ (by positivity)]
      exact hnorm
    · rw [smul_smul, mul_inv_cancel₀ htne, one_smul]
  · rintro ⟨y, ⟨hcone, hnorm⟩, rfl⟩
    refine ⟨(smul_mem_iff_mem htne).mpr hcone, ?_⟩
    rw [mixedEmbedding.norm_smul, abs_of_pos ht0]
    calc t ^ (Module.finrank ℚ K) * mixedEmbedding.norm y
        ≤ t ^ (Module.finrank ℚ K) * 1 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = t ^ (Module.finrank ℚ K) := mul_one _

open NumberField.mixedEmbedding in
/-- **The ideal lattice is a full lattice in the standard chart.** Transporting
`idealLattice K (mk0 K J)` along the chart `Φ = (stdBasis K).equivFunL : mixedSpace K ≃ index K → ℝ`
turns it into `T '' ℤ^(index K)` for an explicit `ℝ`-linear automorphism `T`: take the basis `c`
formed by `Φ` applied to the `ℝ`-basis `fractionalIdealLatticeBasis` (reindexed to `index K`, whose
cardinality matches by `fractionalIdeal_rank`/`finrank`), and let `T` send the standard basis to
`c` (`Basis.equiv`). Then `T '' ℤ^ι = span ℤ (range c) = Φ '' (span ℤ idealLatticeBasis)`
(`map_span_int_linearEquiv`, `span_idealLatticeBasis`). -/
private theorem exists_latticeEquiv_image_idealLattice {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) :
    ∃ T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ),
      T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set I := FractionalIdeal.mk0 K J
  have e : Module.Free.ChooseBasisIndex ℤ I ≃ index K := by
    apply Fintype.equivOfCardEq
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.fractionalIdeal_rank,
      RingOfIntegers.rank, ← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K),
      mixedEmbedding.finrank]
  set c : Module.Basis (index K) ℝ (index K → ℝ) :=
    ((mixedEmbedding.fractionalIdealLatticeBasis K I).map Φ.toLinearEquiv).reindex e with hc
  refine ⟨(Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)), ?_⟩
  have hcrange : Set.range c
      = Φ '' (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I)) := by
    rw [hc, Module.Basis.range_reindex, ← Set.range_comp]; rfl
  rw [map_span_int_linearEquiv]
  have hrange : ((Pi.basisFun ℝ (index K)).equiv c (Equiv.refl (index K)))
      '' (Set.range (Pi.basisFun ℝ (index K))) = Set.range c := by
    rw [← Set.range_comp]
    congr 1; ext i
    simp only [Function.comp_apply, Module.Basis.equiv_apply, Equiv.refl_apply]
  rw [hrange, hcrange, ← mixedEmbedding.span_idealLatticeBasis K I]
  exact (map_span_int_linearEquiv Φ.toLinearEquiv _).symm

/-- **Bounded coordinate-hyperplane pieces are Lipschitz cube-coverable.** For a coordinate `j` and
radius `R ≥ 0`, the slab `{x : x j = 0, ∀ i, |x i| ≤ R}` of the hyperplane `{x j = 0}` in `ι → ℝ`
is contained in a single Lipschitz image of the unit cube `[0,1]^(card ι - 1)` (constant `2R`):
parametrise the `card ι - 1` free coordinates affinely by `c ↦ 2R·c - R` (a bijection
`Fin (card ι - 1) ≃ {i // i ≠ j}` supplies the indices) and set coordinate `j` to `0`. This is the
boundary contribution of an orthant cut, feeding the workhorse's frontier-cover hypothesis. -/
private theorem exists_lipschitz_cube_cover_hyperplane_slab {ι : Type*} [Fintype ι]
    (j : ι) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (M : ℝ≥0) (φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      LipschitzWith M φ ∧
        {x : ι → ℝ | x j = 0 ∧ ∀ i, |x i| ≤ R} ⊆ φ '' Set.Icc 0 1 := by
  classical
  have hcard : Fintype.card {i : ι // i ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  set σ : Fin (Fintype.card ι - 1) ≃ {i : ι // i ≠ j} :=
    (Fintype.equivFinOfCardEq hcard).symm
  set φ : (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun c i ↦ if h : i = j then 0 else (2 * R) * c (σ.symm ⟨i, h⟩) - R with hφ
  refine ⟨(2 * R).toNNReal, φ, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun c c' ↦ ?_
    rw [dist_pi_le_iff (by positivity)]
    intro i
    by_cases hij : i = j
    · simp only [hφ, dif_pos hij, dist_self]; positivity
    · simp only [hφ, dif_neg hij]
      have hreorg : (2 * R) * c (σ.symm ⟨i, hij⟩) - R - ((2 * R) * c' (σ.symm ⟨i, hij⟩) - R)
          = (2 * R) * (c (σ.symm ⟨i, hij⟩) - c' (σ.symm ⟨i, hij⟩)) := by ring
      rw [Real.dist_eq, hreorg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R),
        Real.coe_toNNReal _ (by positivity)]
      gcongr
      rw [← Real.dist_eq]
      exact dist_le_pi_dist c c' (σ.symm ⟨i, hij⟩)
  · rintro x ⟨hxj, hxbd⟩
    rcases eq_or_lt_of_le hR with hR0 | hR0
    · have hx0 : x = 0 := by
        ext i; have := hxbd i; rw [← hR0] at this; exact abs_nonpos_iff.mp this
      refine ⟨0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      ext i; simp only [hφ]
      by_cases hij : i = j
      · rw [dif_pos hij, hx0]; rfl
      · rw [dif_neg hij, hx0]; simp [← hR0]
    · refine ⟨fun k ↦ (x (σ k) + R) / (2 * R), ⟨?_, ?_⟩, ?_⟩
      · intro k; simp only [Pi.zero_apply]
        rw [le_div_iff₀ (by positivity)]; have := (abs_le.mp (hxbd (σ k))).1; linarith
      · intro k; simp only [Pi.one_apply]
        rw [div_le_one (by positivity)]; have := (abs_le.mp (hxbd (σ k))).2; linarith
      · ext i
        by_cases hij : i = j
        · rw [hφ]; simp only; rw [dif_pos hij, hij]; exact hxj.symm
        · rw [hφ]; simp only [dif_neg hij, Equiv.apply_symm_apply]; field_simp; ring

/-- **Union of two Lipschitz cube covers.** If `A` and `B` are each covered by finitely many
`Lipschitz`-images of `[0,1]^(card ι - 1)`, so is `A ∪ B` (concatenate the families, take the max
constant). -/
private theorem exists_lipschitz_cover_union {ι : Type*} [Fintype ι] (A B : Set (ι → ℝ))
    (h1 : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (h2 : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ B ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (A ∪ B : Set (ι → ℝ)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  obtain ⟨m1, M1, φ1, hL1, hc1⟩ := h1
  obtain ⟨m2, M2, φ2, hL2, hc2⟩ := h2
  refine ⟨m1 + m2, max M1 M2, fun j ↦ Sum.elim φ1 φ2 (finSumFinEquiv.symm j), ?_, ?_⟩
  · intro j
    simp only
    rcases h : finSumFinEquiv.symm j with k | k
    · rw [Sum.elim_inl]; exact (hL1 k).weaken (le_max_left _ _)
    · rw [Sum.elim_inr]; exact (hL2 k).weaken (le_max_right _ _)
  · refine Set.union_subset ?_ ?_
    · refine hc1.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inl k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inl, subset_refl]
    · refine hc2.trans (Set.iUnion_subset fun k ↦ ?_)
      refine Set.subset_iUnion_of_subset (finSumFinEquiv (Sum.inr k)) ?_
      simp only [Equiv.symm_apply_apply, Sum.elim_inr, subset_refl]

/-- **Finite union of Lipschitz cube covers.** A `Fintype`-indexed union of sets, each Lipschitz
cube-covered, is itself Lipschitz cube-covered (concatenate over `Σ g, Fin (mf g)`, take the
`Finset.sup` of the constants). -/
private theorem exists_lipschitz_cover_iUnion {ι : Type*} [Fintype ι] {γ : Type*} [Finite γ]
    (A : γ → Set (ι → ℝ))
    (h : ∀ g, ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ A g ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ (⋃ g, A g) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  have : Fintype γ := Fintype.ofFinite γ
  choose mf Mf φf hLf hcf using h
  set e := Fintype.equivFin (Σ g, Fin (mf g))
  set Ψ : (Σ g, Fin (mf g)) → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ) :=
    fun p ↦ φf p.1 p.2 with hΨ
  refine ⟨Fintype.card (Σ g, Fin (mf g)), Finset.univ.sup Mf, fun j ↦ Ψ (e.symm j), ?_, ?_⟩
  · intro j
    exact (hLf (e.symm j).1 (e.symm j).2).weaken (Finset.le_sup (Finset.mem_univ _))
  · refine Set.iUnion_subset fun g ↦ (hcf g).trans (Set.iUnion_subset fun k ↦ ?_)
    refine Set.subset_iUnion_of_subset (e ⟨g, k⟩) ?_
    simp only [hΨ, Equiv.symm_apply_apply, subset_refl]

/-- **Frontier of a closed sign-orthant cut.** The closed orthant in `ι → ℝ` cutting the coordinates
`g k` (`k ∈ s` forces `≤ 0`, `k ∉ s` forces `≥ 0`) has frontier inside the union of the coordinate
hyperplanes `{y (g k) = 0}`. Proof: the orthant is closed, its strict version is open and contained
in it, so a boundary point lies in the orthant but not its interior, forcing some `y (g k) = 0`. -/
private theorem frontier_signOrthant_subset {ι κ : Type*} [Finite κ] (g : κ → ι) (s : Finset κ) :
    frontier ({y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
      ⊆ ⋃ k : κ, {y : ι → ℝ | y (g k) = 0} := by
  set O : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} with hO
  set Os : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) < 0) ∧ (∀ k ∉ s, 0 < y (g k))} with hOs
  have hOclosed : IsClosed O := by
    simp only [hO, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply (g k)) continuous_const).inter
      (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply (g k)))
  have hOsopen : IsOpen Os := by
    simp only [hOs, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt (continuous_apply (g k)) continuous_const).inter
      (isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_apply (g k)))
  have hsub : Os ⊆ O := fun y hy ↦ ⟨fun k hk ↦ (hy.1 k hk).le, fun k hk ↦ (hy.2 k hk).le⟩
  intro y hy
  have hyO : y ∈ O := hOclosed.closure_eq ▸ frontier_subset_closure hy
  have hyni : y ∉ interior O := by
    rw [frontier_eq_closure_inter_closure] at hy
    rw [interior_eq_compl_closure_compl]; exact fun hh ↦ hh hy.2
  by_contra hcon
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hcon
  exact hyni (mem_interior.mpr ⟨Os, hsub, hOsopen,
    ⟨fun k hk ↦ lt_of_le_of_ne (hyO.1 k hk) (hcon k),
     fun k hk ↦ lt_of_le_of_ne (hyO.2 k hk) (Ne.symm (hcon k))⟩⟩)

/-- **Lipschitz frontier cover of an orthant-cut region.** If `D₀` is bounded with a Lipschitz cube
cover of its frontier, then `D₀ ∩ orthant` (orthant cutting the coordinates `g k`) also has a
Lipschitz cube-covered frontier: `frontier (D₀ ∩ O) ⊆ frontier D₀ ∪ (closure D₀ ∩ frontier O)`
(`frontier_inter_subset`), the orthant boundary lands in finitely many coordinate hyperplanes
(`frontier_signOrthant_subset`), and each bounded hyperplane slice is cube-covered
(`exists_lipschitz_cube_cover_hyperplane_slab`); combine via the cover combinators. -/
private theorem exists_frontier_cover_inter_orthant {ι : Type*} [Fintype ι] {κ : Type*} [Finite κ]
    (g : κ → ι) (s : Finset κ) (D₀ : Set (ι → ℝ)) (hbdd : Bornology.IsBounded D₀)
    (hcov : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1) :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧
        frontier (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
          ⊆ ⋃ j, φ j '' Set.Icc 0 1 := by
  classical
  obtain ⟨R, hR0, hRbd⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ closure D₀, ∀ i, |x i| ≤ R := by
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd.closure
    refine ⟨max R 0, le_max_right _ _, fun x hx i ↦ ?_⟩
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := norm_le_pi_norm x i
      _ ≤ max R 0 := le_max_of_le_left (hR x hx)
  set O : Set (ι → ℝ) := {y | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hsub : frontier (D₀ ∩ O)
      ⊆ frontier D₀ ∪ ⋃ k : κ, {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R} := by
    refine (frontier_inter_subset D₀ O).trans (Set.union_subset ?_ ?_)
    · exact Set.inter_subset_left.trans Set.subset_union_left
    · refine fun x hx ↦ Or.inr ?_
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (frontier_signOrthant_subset g s hx.2)
      exact Set.mem_iUnion.mpr ⟨k, hxk, hRbd x hx.1⟩
  obtain ⟨m, M, φ, hL, hc⟩ := exists_lipschitz_cover_union (frontier D₀)
    (⋃ k : κ, {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R}) hcov
    (exists_lipschitz_cover_iUnion (fun k ↦ {x : ι → ℝ | x (g k) = 0 ∧ ∀ i, |x i| ≤ R})
      (fun k ↦ by
        obtain ⟨M, φ, hL, hc⟩ := exists_lipschitz_cube_cover_hyperplane_slab (g k) hR0
        exact ⟨1, M, fun _ ↦ φ, fun _ ↦ hL, hc.trans (Set.subset_iUnion_of_subset 0 subset_rfl)⟩))
  exact ⟨m, M, φ, hL, hsub.trans hc⟩

/-- **Membership in the standard integer lattice ⟺ integer coordinates.** A point of `ι → ℝ` lies in
`span ℤ (range (Pi.basisFun ℝ ι))` iff every coordinate is an integer. -/
private theorem mem_span_int_basisFun_iff {ι : Type*} [Finite ι] (v : ι → ℝ) :
    v ∈ span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ ∀ i, ∃ n : ℤ, v i = (n : ℝ) := by
  have : Fintype ι := Fintype.ofFinite ι
  simp only [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ v, Pi.basisFun_repr,
    Set.mem_range, eq_intCast, eq_comm]

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
open Classical in
/-- **Residue-decorated torsion bridge.** Mathlib's `card_isPrincipal_dvd_norm_le` refined by a
norm-residue condition: the number of `J`-divisible principal ideals of norm `≤ s` whose norm is
`≡ b (mod m)`, times the torsion order, equals the number of cone points `a ∈ idealSet K J` of
norm `≤ s` whose integer norm `intNorm (idealSetEquiv K J a)` is `≡ b (mod m)`. The residue is a
function of the norm value, so it rides along the per-norm fibre equivalence `idealSetEquivNorm`
(fibres where `(i : ZMod m) ≠ b` are empty on both sides). -/
private theorem card_isPrincipal_dvd_norm_le_residue {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (m b : ℕ) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} * torsionOrder K =
        Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} := by
  obtain hs | hs := le_or_gt 0 s
  · rw [torsionOrder, ← Nat.card_prod]
    refine Nat.card_congr <| @Equiv.ofFiberEquiv _ (γ := Finset.Iic ⌊s⌋₊) _
      (fun I ↦ ⟨Ideal.absNorm I.1.val.1, Finset.mem_Iic.mpr (Nat.le_floor I.1.prop.2.2.1)⟩)
      (fun a ↦ ⟨intNorm (idealSetEquiv K J a.1).1, Finset.mem_Iic.mpr
        (Nat.le_floor (by rw [intNorm_idealSetEquiv_apply]; exact a.prop.1))⟩) fun ⟨i, hi⟩ ↦ ?_
    simp_rw [Subtype.mk.injEq]
    have hile : (i : ℝ) ≤ s := (Nat.le_floor_iff hs).mp (Finset.mem_Iic.mp hi)
    by_cases hib : (i : ZMod m) = (b : ZMod m)
    · calc _ ≃ {I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} //
                Ideal.absNorm I.1.1 = i} × torsion K := Equiv.prodSubtypeFstEquivSubtypeProd
          _ ≃ {I : (Ideal (𝓞 K))⁰ // ((J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))) ∧
                Ideal.absNorm I.1 = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeSubtypeEquivSubtypeInter
                (p := fun I : (Ideal (𝓞 K))⁰ ↦ (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                  (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
                  ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))
                (q := fun I ↦ Ideal.absNorm (I : Ideal (𝓞 K)) = i)
          _ ≃ {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
                (I : Ideal (𝓞 K)) ∧ Ideal.absNorm (I : Ideal (𝓞 K)) = i} × torsion K :=
              Equiv.prodCongrLeft fun _ ↦ Equiv.subtypeEquivRight fun I ↦ by
                constructor
                · rintro ⟨⟨h1, h2, _, _⟩, h5⟩; exact ⟨h1, h2, h5⟩
                · rintro ⟨h1, h2, h3⟩
                  exact ⟨⟨h1, h2, by rw [h3]; exact hile, by rw [h3]; exact hib⟩, h3⟩
          _ ≃ {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = i} :=
                (idealSetEquivNorm K J i).symm
          _ ≃ {a : idealSet K J // intNorm (idealSetEquiv K J a).1 = i} := by
                simp_rw [← intNorm_idealSetEquiv_apply, Nat.cast_inj]; rfl
          _ ≃ _ := (Equiv.subtypeSubtypeEquivSubtype (p := fun a : idealSet K J ↦
                mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
                  ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
                (q := fun a ↦ intNorm (idealSetEquiv K J a).1 = i) fun {a} h ↦ by
                rw [← intNorm_idealSetEquiv_apply, h]
                exact ⟨by exact_mod_cast hile, by rw [h] at *; exact hib⟩).symm
    · have : IsEmpty {a : {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} //
          intNorm (idealSetEquiv K J a.1).1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.2.2)⟩
      have : IsEmpty {a : ({I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
          (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
          ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} × torsion K) //
          Ideal.absNorm a.1.1.1 = i} := ⟨fun a ↦ hib (by rw [← a.2]; exact a.1.1.2.2.2.2)⟩
      exact Equiv.equivOfIsEmpty _ _
  · have : IsEmpty {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal
        (I : Ideal (𝓞 K)) ∧ (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ s ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m))} :=
      ⟨fun I ↦ absurd I.2.2.2.1 (not_le.mpr (lt_of_lt_of_le hs (Nat.cast_nonneg _)))⟩
    have : IsEmpty {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s ∧
        ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} :=
      ⟨fun a ↦ absurd a.2.1 (not_le.mpr (lt_of_lt_of_le hs (mixedEmbedding.norm_nonneg _)))⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty, zero_mul]

/- ### The per-(orthant, coset) workhorse wrapper -/

/-- **Per-cell effective count with explicit constant.** Specialisation of the workhorse
`exists_card_coset_inter_smul_sub_volume_mul_rpow_le` to the `m`-sublattice `m • (T '' ℤ^ι)`
(realised as `T' '' ℤ^ι` with `T' = (m • ·) ∘ T`) and the orthant-cut region `D₀ ∩ orthant`, with
the leading constant stated as the explicit term `vol(Ds)/|det ((m·)∘T)|`. -/
private theorem exists_card_cell_sub_mul_rpow_le_explicit {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ℕ) (hm : (m : ℝ) ≠ 0) (D₀ : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded D₀) (hmeas : MeasurableSet D₀)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    {κ : Type*} [Finite κ] (g : κ → ι) (s : Finset κ) :
    ∃ C : ℝ, ∀ ξ : ι → ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ∩
            t • (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})) : ℝ)
          - (MeasureTheory.volume.real
              (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T
                : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|)
              * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1 : ℕ) := by
  classical
  let : Fintype κ := Fintype.ofFinite κ
  set T' : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := (LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T
  set Ds : Set (ι → ℝ) :=
    D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))}
  have hDsbdd : Bornology.IsBounded Ds := hbdd.subset Set.inter_subset_left
  have hOclosed : IsClosed {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))} := by
    classical
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ ?_
    · have h : {y : ι → ℝ | ∀ k ∈ s, y (g k) ≤ 0} = ⋂ k ∈ s, {y : ι → ℝ | y (g k) ≤ 0} := by
        ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le (continuous_apply (g k)) continuous_const)
    · have h : {y : ι → ℝ | ∀ k ∉ s, 0 ≤ y (g k)}
          = ⋂ k ∈ (sᶜ : Finset κ), {y : ι → ℝ | 0 ≤ y (g k)} := by ext y; simp
      rw [h]
      exact isClosed_biInter (fun k _ ↦ isClosed_le continuous_const (continuous_apply (g k)))
  have hDsmeas : MeasurableSet Ds := hmeas.inter hOclosed.measurableSet
  exact exists_card_coset_inter_smul_sub_volume_mul_rpow_le T' Ds hDsbdd hDsmeas
    (exists_frontier_cover_inter_orthant g s D₀ hbdd hlip)

/-- **Per-cell effective count.** The implicit-constant form of
`exists_card_cell_sub_mul_rpow_le_explicit`: for any coset translate `ξ` and any real dilation
`t ≥ 1`, the cell count is `κ · t^d + O(t^{d-1})`, with the constant uniform in `ξ`. -/
private theorem exists_card_cell_sub_mul_rpow_le {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (m : ℕ) (hm : (m : ℝ) ≠ 0) (D₀ : Set (ι → ℝ))
    (hbdd : Bornology.IsBounded D₀) (hmeas : MeasurableSet D₀)
    (hlip : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (Fintype.card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzWith M (φ j)) ∧ frontier D₀ ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    {κ : Type*} [Finite κ] (g : κ → ι) (s : Finset κ) :
    ∃ leadC C : ℝ, ∀ ξ : ι → ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card ↑((ξ +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ)))) ∩
            t • (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})) : ℝ)
          - leadC * t ^ (Fintype.card ι)|
        ≤ C * t ^ (Fintype.card ι - 1 : ℕ) := by
  obtain ⟨C, hC⟩ := exists_card_cell_sub_mul_rpow_le_explicit T m hm D₀ hbdd hmeas hlip g s
  exact ⟨MeasureTheory.volume.real
    (D₀ ∩ {y : ι → ℝ | (∀ k ∈ s, y (g k) ≤ 0) ∧ (∀ k ∉ s, 0 ≤ y (g k))})
    / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (ι → ℝ) (m : ℝ) hm).trans T
      : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))|, C, hC⟩

/- ### The coset class and constancy of the residue on cells -/

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- The integer coordinates of a lattice point in the chart `T`. Since
`Φ x ∈ Φ '' idealLattice = T '' ℤ^ι`, the vector `T.symm (Φ x)` has integer entries
(`mem_span_int_basisFun_iff`). -/
private theorem exists_int_coord_of_mem {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    {x : mixedSpace K} (hx : x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (i : index K) :
    ∃ n : ℤ, (T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i = (n : ℝ) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have hmem : Φ x ∈ T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K)))) := by
    rw [hT]; exact ⟨x, hx, rfl⟩
  obtain ⟨v, hv, hveq⟩ := hmem
  have hsymm : T.symm (Φ x) = v := by rw [← hveq, LinearEquiv.symm_apply_apply]
  rw [hsymm]
  exact (mem_span_int_basisFun_iff v).mp hv i

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Coset class collapses to a lattice translation.** If two lattice points have the same
reduced integer coordinates mod `m` (in the chart `T`), then their difference lies in the
`m`-sublattice `(m : ℝ) • idealLattice`. -/
private theorem sub_mem_nsmul_of_coord_eq {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (J : (Ideal (𝓞 K))⁰) (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    {x₁ x₂ : mixedSpace K}
    (hx₁ : x₁ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hx₂ : x₂ ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J))
    (hcos : ∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₁)) i) : ZMod m)) =
      ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x₂)) i) : ZMod m))) :
    x₁ - x₂ ∈
      (m : ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n₁ hn₁ using exists_int_coord_of_mem J T hT hx₁
  choose n₂ hn₂ using exists_int_coord_of_mem J T hT hx₂
  rw [← hΦ] at hn₁ hn₂
  have hround : ∀ (x : mixedSpace K) (n : index K → ℤ),
      (∀ i, (T.symm (Φ x)) i = (n i : ℝ)) →
        ∀ i, round ((T.symm (Φ x)) i) = n i := fun x n h i ↦ by
    rw [h i, round_intCast]
  have hdvd : ∀ i, (m : ℤ) ∣ (n₁ i - n₂ i) := fun i ↦ by
    have h := hcos i
    rw [hround x₁ n₁ hn₁ i, hround x₂ n₂ hn₂ i] at h
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h
  choose p hp using hdvd
  have hdiff : T.symm (Φ x₁) - T.symm (Φ x₂) = (m : ℝ) • (fun i ↦ (p i : ℝ)) := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, hn₁ i, hn₂ i, smul_eq_mul]
    have hZ : (n₁ i - n₂ i : ℤ) = (m : ℤ) * p i := hp i
    have : (n₁ i : ℝ) - (n₂ i : ℝ) = (m : ℝ) * (p i : ℝ) := by exact_mod_cast hZ
    linarith
  have hpmem : (fun i ↦ (p i : ℝ)) ∈ span ℤ (Set.range (Pi.basisFun ℝ (index K))) :=
    (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩)
  have hTp : T (fun i ↦ (p i : ℝ)) ∈ Φ '' (mixedEmbedding.idealLattice K
      (FractionalIdeal.mk0 K J) : Set (mixedSpace K)) := by
    rw [← hT]; exact ⟨_, hpmem, rfl⟩
  obtain ⟨z, hzmem, hzeq⟩ := hTp
  refine ⟨z, hzmem, ?_⟩
  have hkey : Φ (x₁ - x₂) = Φ ((m : ℝ) • z) := by
    rw [map_sub, map_smul]
    have h1 : Φ x₁ - Φ x₂ = T (T.symm (Φ x₁) - T.symm (Φ x₂)) := by
      rw [map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [h1, hdiff, map_smul, hzeq]
  exact (Φ.injective hkey).symm

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Signed norm class is coset-constant.** If the mixed embeddings of two algebraic integers
`x, y` differ by a vector of the `m`-sublattice, then `x = y + m·w` for some `w : 𝓞 K`
(`mixedEmbedding` injective), so the algebraic norm is constant mod `m`
(`natCast_algebraNorm_add_nsmul_mul`). -/
private theorem norm_zmod_eq_of_emb_sub_mem {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (J : (Ideal (𝓞 K))⁰) (x y : 𝓞 K)
    (hsub : mixedEmbedding K (x : K) - mixedEmbedding K (y : K) ∈
      (m : ℝ) • (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J) : Set (mixedSpace K))) :
    ((Algebra.norm ℤ x : ℤ) : ZMod m) = ((Algebra.norm ℤ y : ℤ) : ZMod m) := by
  obtain ⟨v, hv, hveq⟩ := hsub
  simp only at hveq
  rw [SetLike.mem_coe, mem_idealLattice] at hv
  obtain ⟨yK, hyK, hyeq⟩ := hv
  simp only [FractionalIdeal.coe_mk0] at hyK
  obtain ⟨w, _, hweq⟩ := hyK
  rw [Algebra.linearMap_apply] at hweq
  have hkey : mixedEmbedding K ((x - y : 𝓞 K) : K)
      = mixedEmbedding K (((m : 𝓞 K) * w : 𝓞 K) : K) := by
    push_cast
    rw [map_sub, ← hveq, ← hyeq, ← hweq, Nat.cast_smul_eq_nsmul, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul]
  have hxy : x - y = (m : 𝓞 K) * w :=
    RingOfIntegers.coe_injective (K := K) ((mixedEmbedding_injective K) hkey)
  have hx : x = y + (m : 𝓞 K) * w := by linear_combination hxy
  rw [hx]
  exact natCast_algebraNorm_add_nsmul_mul m y w

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
private theorem mixedEmbedding_preimageOfMemIntegerSet_idealSetMap {K : Type*} [Field K]
    [NumberField K] (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    mixedEmbedding K ((preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : K) =
      (a : mixedSpace K) := by
  rw [mixedEmbedding_preimageOfMemIntegerSet, idealSetMap_apply]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
/-- **Residue ⟺ signed residue on an orthant.** On the orthant where the real coordinates of `a`
are negative exactly on `s`, the absolute norm residue `intNorm a ≡ b (mod m)` becomes the signed
residue `(-1)^{#s} · Norm gen_a ≡ b (mod m)` (`natAbs_norm_eq_neg_one_pow_mul_norm`). -/
private theorem residue_iff_signed_on_orthant {K : Type*} [Field K] [NumberField K]
    (m b : ℕ) (J : (Ideal (𝓞 K))⁰) (a : idealSet K J)
    (s : Finset {w : InfinitePlace K // IsReal w})
    (hneg : ∀ w ∈ s, (a : mixedSpace K).1 w < 0)
    (hpos : ∀ w ∉ s, 0 < (a : mixedSpace K).1 w) :
    ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
      (((-1) ^ s.card * (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : ℤ) :
        ℤ) : ZMod m) = (b : ZMod m) := by
  set gen : 𝓞 K := (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K)
  have hema : mixedEmbedding K (gen : K) = (a : mixedSpace K) :=
    mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a
  have hsign := natAbs_norm_eq_neg_one_pow_mul_norm gen s
    (fun w hw ↦ by rw [hema]; exact hneg w hw) (fun w hw ↦ by rw [hema]; exact hpos w hw)
  have hRes : intNorm (idealSetEquiv K J a).val = (Algebra.norm ℤ gen).natAbs := rfl
  have hcast : ((intNorm (idealSetEquiv K J a).val : ℕ) : ZMod m) =
      (((-1) ^ s.card * (Algebra.norm ℤ gen : ℤ) : ℤ) : ZMod m) := by
    rw [hRes, ← hsign, Int.cast_natCast]
  rw [hcast]

/- ### The geometric per-cell bijection -/

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone in
/-- **Coset membership ⟺ coset class.** For a lattice point `x`, the chart image `Φ x` lies in the
coset `T(k') + (m·T)(ℤ^ι)` (`k'` the canonical lift of `k`) iff the reduced integer coordinates
of `x` are `k` mod `m`. -/
private theorem mem_coset_iff_cos_eq {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (k : index K → ZMod m) {x : mixedSpace K}
    (hx : x ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈
        ((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
          (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
            (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ↔
      (∀ i, ((round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL x)) i) : ZMod m)) = k i) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  choose n hn using exists_int_coord_of_mem J T hT hx
  rw [← hΦ] at hn
  have hround : ∀ i, round ((T.symm (Φ x)) i) = n i := fun i ↦ by rw [hn i, round_intCast]
  simp only [hround, Set.mem_vadd_set, Set.mem_image, SetLike.mem_coe]
  have hgoal : (∀ i, ((n i : ZMod m)) = k i) ↔ (∀ i, (m : ℤ) ∣ (n i - (k i).val)) := by
    refine forall_congr' fun i ↦ ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  rw [hgoal]
  have hkey : ∀ p : index K → ℤ,
      (T ((fun i ↦ ((k i).val : ℝ)) + (m : ℝ) • (fun i ↦ (p i : ℝ))) = Φ x) ↔
        (∀ i, n i = (k i).val + (m : ℤ) * p i) := fun p ↦ by
    rw [← (LinearEquiv.eq_symm_apply T)]
    constructor
    · intro heq i
      have hc := congrFun heq i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i] at hc
      have : (n i : ℝ) = ((k i).val + (m : ℤ) * p i : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · intro h
      funext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hn i]
      have := h i; push_cast [this]; ring
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hweq⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add] at hweq
    rw [mem_span_int_basisFun_iff] at hv
    choose p hp using hv
    have hpp : v = (fun i ↦ (p i : ℝ)) := funext hp
    rw [hpp] at hweq
    exact fun i ↦ ⟨p i, by rw [(hkey p).mp hweq i]; ring⟩
  · intro h
    choose p hp using h
    refine ⟨(LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T (fun i ↦ (p i : ℝ)),
      ⟨_, (mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨p i, rfl⟩), rfl⟩, ?_⟩
    rw [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add, ← map_add]
    exact (hkey p).mpr fun i ↦ by have := hp i; lia

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
private theorem realComponent_ne_zero_of_mem_fundamentalCone {K : Type*} [Field K] [NumberField K]
    {x : mixedSpace K} (hx : x ∈ fundamentalCone K) (w : {w : InfinitePlace K // IsReal w}) :
    x.1 w ≠ 0 := fun h ↦ by
  have hp := fundamentalCone.normAtPlace_pos_of_mem hx w.1
  rw [mixedEmbedding.normAtPlace_apply_of_isReal w.2] at hp
  simp [h] at hp

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone-cell membership ⟺ norm bound and sign pattern.** For a cone point `x ∈ idealSet K J`
and `t ≥ 1`, the chart image `Φ x` lies in the dilated orthant cell
`t • (Φ '' normLeOne K ∩ orthant_s)` iff `mixedEmbedding.norm x ≤ t^d` and the negative real
coordinates of `x` are exactly `s`. Shared region-membership step of `card_fibre_eq_card_cell`
and `exists_card_fibre_dvd_eq_card_cell`. -/
private theorem mem_smul_cell_iff_norm_le_and_filter_eq {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : Finset {w : InfinitePlace K // IsReal w}) {t : ℝ} (ht : 1 ≤ t)
    {x : mixedSpace K} (hx : x ∈ idealSet K J) :
    (mixedEmbedding.stdBasis K).equivFunL x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL ''
        (normLeOne K) ∩ {y : index K → ℝ |
          (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))}) ↔
      (mixedEmbedding.norm x ≤ t ^ Module.finrank ℚ K ∧
        Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K
  have hΦreal : ∀ (x : mixedSpace K) (w : {w : InfinitePlace K // IsReal w}),
      Φ x (Sum.inl w) = x.1 w := fun x w ↦ by
    rw [hΦ, Module.Basis.equivFunL_apply, mixedEmbedding.stdBasis_apply_isReal]
  have hcone : {x : mixedSpace K | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d}
      = t • normLeOne K := cone_normLe_eq_smul_normLeOne ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  have htinv : (0 : ℝ) < t⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos ht)
  have himg : Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  have hnz : ∀ x ∈ t • normLeOne K, ∀ w : {w : InfinitePlace K // IsReal w}, x.1 w ≠ 0 := by
    rintro _ ⟨z, hz, rfl⟩ w
    exact realComponent_ne_zero_of_mem_fundamentalCone (smul_mem_of_mem hz.1 ht0) w
  rw [Set.smul_set_inter₀ ht0, Set.mem_inter_iff, ← himg]
  constructor
  · rintro ⟨hmem, horth⟩
    rw [Set.mem_image] at hmem
    obtain ⟨z, hz, hzeq⟩ := hmem
    have hxcone : x ∈ t • normLeOne K := by rwa [Φ.injective hzeq] at hz
    have hnorm : x ∈ {x | x ∈ fundamentalCone K ∧ mixedEmbedding.norm x ≤ t ^ d} := by
      rw [hcone]; exact hxcone
    refine ⟨hnorm.2, ?_⟩
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0] at horth
    obtain ⟨hneg, hpos⟩ := horth
    refine ⟨fun hlt ↦ ?_, fun hw ↦ ?_⟩
    · by_contra hws
      have h2 := hpos w hws
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      nlinarith [h2, htinv, hlt]
    · have h2 := hneg w hw
      rw [Pi.smul_apply, smul_eq_mul, hΦreal] at h2
      rcases lt_or_gt_of_ne (hnz x hxcone w) with h | h
      · exact h
      · nlinarith [h2, htinv, h]
  · rintro ⟨hnorm, horth⟩
    have hxcone : x ∈ t • normLeOne K := by rw [← hcone]; exact ⟨hx.1, hnorm⟩
    refine ⟨⟨x, hxcone, rfl⟩, ?_⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht0]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hlt : x.1 w < 0 := by
        have : w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := horth ▸ hw
        simpa using this
      nlinarith [hlt, htinv]
    · rw [Pi.smul_apply, smul_eq_mul, hΦreal]
      have hxw : ¬ x.1 w < 0 := fun hlt ↦ hw (by
        have : w ∈ Finset.univ.filter (fun w ↦ x.1 w < 0) := by simpa using hlt
        rwa [horth] at this)
      nlinarith [not_lt.mp hxw, htinv]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Classical in
/-- **Cone-membership backward step** shared by `card_fibre_eq_card_cell` and
`exists_card_fibre_dvd_eq_card_cell`. If the chart `Φ z = y` of an `I`-lattice point `z` lies in the
dilated cell `t • (Φ '' normLeOne K ∩ Os)`, then `z` is a cone point of `idealSet K I`: it lies in
`t • normLeOne K`, hence (homogeneity of the cone) in the fundamental cone. -/
private theorem mem_idealSet_of_chart_mem_smul_cell {K : Type*} [Field K] [NumberField K]
    (I : (Ideal (𝓞 K))⁰) {t : ℝ} (ht0 : t ≠ 0) {Os : Set (index K → ℝ)}
    {y : index K → ℝ} {z : mixedSpace K}
    (hzlat : z ∈ mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K I))
    (hzeq : (mixedEmbedding.stdBasis K).equivFunL z = y)
    (hregion : y ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) :
    z ∈ idealSet K I := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  have himg : Φ '' (t • normLeOne K) = t • (Φ '' normLeOne K) :=
    Set.image_smul_comm Φ t _ (fun b ↦ map_smul Φ t b)
  obtain ⟨hmem, _⟩ := (by rwa [Set.smul_set_inter₀ ht0, Set.mem_inter_iff] at hregion :
    y ∈ t • (Φ '' normLeOne K) ∧ y ∈ t • Os)
  rw [← himg, Set.mem_image] at hmem
  obtain ⟨z', hz', hz'eq⟩ := hmem
  have hzn : z ∈ t • normLeOne K := by
    rw [show z = z' from Φ.injective (by rw [hz'eq, hzeq])]; exact hz'
  exact ⟨(by obtain ⟨z'', hz'', rfl⟩ := hzn; exact smul_mem_of_mem hz''.1 ht0), hzlat⟩

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone points in a cell ⟷ lattice points in the dilated orthant cell.** Transport by the chart
`Φ` identifies the cone points of `idealSet K J` of norm `≤ t^d` in sign-orthant `s` and `m`-coset
`k` with the points of the coset `ξ_k + m·(T '' ℤ^ι)` inside the dilation `t • (D₀ ∩ orthant_s)`
(`D₀ = Φ '' normLeOne K`). Uses the cone-region homogeneity `cone_normLe_eq_smul_normLeOne`,
`Φ`-linearity, and `stdBasis_apply_isReal` (the real coordinates of `Φ x` are the real coordinates
of `x`). -/
private theorem card_fibre_eq_card_cell {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m)
    {t : ℝ} (ht : 1 ≤ t) :
    Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
          (a : mixedSpace K))) i) : ZMod m)) = k}
    = Nat.card ↑(((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
          {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL
  set d := Module.finrank ℚ K
  set f : {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ d ∧
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} → (index K → ℝ) :=
    fun a ↦ Φ (a.1 : mixedSpace K) with hf
  have hfinj : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.ext (Φ.injective h))
  have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
  set Os : Set (index K → ℝ) :=
    {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))} with hOs
  have hreg : ∀ x : mixedSpace K, x ∈ idealSet K J →
      (Φ x ∈ t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os) ↔
        (mixedEmbedding.norm x ≤ t ^ d ∧
          Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ x.1 w < 0) = s)) :=
    fun x hx ↦ mem_smul_cell_iff_norm_le_and_filter_eq J s ht hx
  have hsub : ((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
      (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
        (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))))
      ⊆ (Φ '' (mixedEmbedding.idealLattice K (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)) := by
    rw [← hT]
    rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, vadd_eq_add]
    rw [← map_add]
    refine ⟨_, ?_, rfl⟩
    refine add_mem ((mem_span_int_basisFun_iff _).mpr (fun i ↦ ⟨(k i).val, rfl⟩)) ?_
    rw [Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hv _
  have hset : Set.range f =
      (((T (fun i ↦ ((k i).val : ℝ)) : index K → ℝ) +ᵥ
        (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T) ''
          (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ)))) ∩
        t • ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩ Os)) := by
    ext y
    simp only [hf, Set.mem_range, Subtype.exists, Set.mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hP, rfl⟩
      refine ⟨(mem_coset_iff_cos_eq m hm J T hT k ha.2).mpr (fun i ↦ congrFun hP.2.2 i), ?_⟩
      exact hreg a ha |>.mpr ⟨hP.1, hP.2.1⟩
    · rintro ⟨hcoset, hregion⟩
      obtain ⟨z, hzlat, hzeq⟩ := hsub hcoset
      have hzcone : z ∈ idealSet K J :=
        mem_idealSet_of_chart_mem_smul_cell J ht0 hzlat hzeq hregion
      refine ⟨z, hzcone, ⟨?_, ?_, ?_⟩, hzeq⟩
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).1
      · exact (hreg z hzcone |>.mp (by rw [hzeq]; exact hregion)).2
      · funext i
        exact (mem_coset_iff_cos_eq m hm J T hT k hzcone.2).mp (by rw [hzeq]; exact hcoset) i
  rw [← Nat.card_range_of_injective hfinj, hset]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Residue is constant on an (orthant, coset) cell** (the constancy step of
`exists_card_residue_fibre_sub_mul_rpow_le`, extracted): two cone points of `idealSet K J` sharing
sign-orthant `s` and `m`-coset `k` carry the same norm residue. -/
private theorem residue_fibre_const_aux {K : Type*} [Field K] [NumberField K]
    (m : ℕ) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m)
    (a a' : idealSet K J)
    (horth : Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
      (a : mixedSpace K).1 w < 0) = s)
    (hcos : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a : mixedSpace K))) i) : ZMod m)) = k)
    (horth' : Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
      (a' : mixedSpace K).1 w < 0) = s)
    (hcos' : (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
      (a' : mixedSpace K))) i) : ZMod m)) = k) :
    (((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
      ((intNorm (idealSetEquiv K J a').val : ZMod m) = (b : ZMod m))) := by
  classical
  have hsign : ∀ c : idealSet K J,
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (c : mixedSpace K).1 w < 0) = s →
      (((intNorm (idealSetEquiv K J c).val : ZMod m) = (b : ZMod m)) ↔
        (((-1) ^ s.card *
          (Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J c) : 𝓞 K) : ℤ) : ℤ) :
          ZMod m) = (b : ZMod m)) := by
    intro c hc
    refine residue_iff_signed_on_orthant m b J c s (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have : w ∈ Finset.univ.filter (fun w ↦ (c : mixedSpace K).1 w < 0) := hc ▸ hw
      simpa using this
    · have hcw : (c : mixedSpace K).1 w ≠ 0 :=
        realComponent_ne_zero_of_mem_fundamentalCone c.2.1 w
      have hge : ¬ (c : mixedSpace K).1 w < 0 := fun hlt ↦ hw (by
        have : w ∈ Finset.univ.filter (fun w ↦ (c : mixedSpace K).1 w < 0) := by simpa using hlt
        rwa [hc] at this)
      exact lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hcw)
  rw [hsign a horth, hsign a' horth']
  have hnormeq : ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K) : ℤ) :
        ZMod m) =
      ((Algebra.norm ℤ (preimageOfMemIntegerSet (idealSetMap K J a') : 𝓞 K) : ℤ) : ZMod m) := by
    refine norm_zmod_eq_of_emb_sub_mem m J _ _ ?_
    rw [mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a,
      mixedEmbedding_preimageOfMemIntegerSet_idealSetMap J a']
    exact sub_mem_nsmul_of_coord_eq m J T hT a.2.2 a'.2.2 (fun i ↦ by
      rw [congrFun hcos i, congrFun hcos' i])
  push_cast
  rw [hnormeq]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **(STAGE A, fibre level) Per-(orthant, coset) effective residue count with explicit constant.**
Identical to `exists_card_residue_fibre_sub_mul_rpow_le` but with the leading constant explicit:
`if the cell carries residue b then vol((Φ''normLeOne)∩orthant)/|det ((m·)∘T)| else 0`. -/
private theorem exists_card_residue_fibre_sub_mul_rpow_le_explicit {K : Type*} [Field K]
    [NumberField K] (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {a : idealSet K J //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = k} : ℝ)
          - (if (∃ a : idealSet K J,
              (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
                (a : mixedSpace K).1 w < 0) = s) ∧
              ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
                (a : mixedSpace K))) i) : ZMod m)) = k) ∧
              ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
            then MeasureTheory.volume.real
              ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
                {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
              / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
                : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
            else 0) * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1 : ℕ) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  have hcard : Fintype.card (index K) = Module.finrank ℚ K := by
    rw [← Module.finrank_eq_card_basis (mixedEmbedding.stdBasis K), mixedEmbedding.finrank]
  have hconst : ∀ a a' : idealSet K J,
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ (a : mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k →
      Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦ (a' : mixedSpace K).1 w < 0)
        = s →
      (fun i ↦ (round ((T.symm (Φ (a' : mixedSpace K))) i) : ZMod m)) = k →
      (((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)) ↔
        ((intNorm (idealSetEquiv K J a').val : ZMod m) = (b : ZMod m))) :=
    fun a a' h1 h2 h3 h4 ↦ residue_fibre_const_aux m b J T hT s k a a' h1 h2 h3 h4
  by_cases hQ : ∃ a : idealSet K J,
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))
  · obtain ⟨a₀, horth₀, hcos₀, hres₀⟩ := hQ
    obtain ⟨cellC, hcell⟩ := exists_card_cell_sub_mul_rpow_le_explicit T m hm
      (Φ '' (normLeOne K)) (Φ.lipschitz.isBounded_image (isBounded_normLeOne K))
      ((Φ.toHomeomorph.toMeasurableEquiv).measurableSet_image.mpr (measurableSet_normLeOne K))
      hcov (Sum.inl : {w : InfinitePlace K // IsReal w} → index K) s
    refine ⟨cellC, fun t ht ↦ ?_⟩
    rw [if_pos ⟨a₀, horth₀, hcos₀, hres₀⟩]
    have hfibre : Nat.card {a : idealSet K J //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k}
        = Nat.card {a : idealSet K J //
          mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ ?_)
      constructor
      · rintro ⟨⟨hn, _⟩, ho, hc⟩; exact ⟨hn, ho, hc⟩
      · rintro ⟨hn, ho, hc⟩
        exact ⟨⟨hn, (hconst a a₀ ho hc horth₀ hcos₀).mpr hres₀⟩, ho, hc⟩
    rw [hfibre, card_fibre_eq_card_cell m hm J T hT s k ht]
    have hpow1 : t ^ Module.finrank ℚ K = t ^ Fintype.card (index K) := by rw [hcard]
    have hpow2 : t ^ (Module.finrank ℚ K - 1 : ℕ) = t ^ (Fintype.card (index K) - 1 : ℕ) := by
      rw [hcard]
    rw [hpow1, hpow2]
    exact hcell (T (fun i ↦ ((k i).val : ℝ))) t ht
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [if_neg hQ]
    have hempty : IsEmpty {a : idealSet K J //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
          (a : mixedSpace K).1 w < 0) = s) ∧
        (fun i ↦ (round ((T.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = k} :=
      ⟨fun a ↦ hQ ⟨a.1, a.2.2.1, a.2.2.2, a.2.1.2⟩⟩
    simp [Nat.card_of_isEmpty]

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Per-(orthant, coset) effective residue count.** For a fixed sign-orthant `s` and `m`-coset
`k`, the number of cone points of `idealSet K J` of norm `≤ t^d` in orthant `s`, coset `k`, **and**
carrying the residue `b` is `L·t^d + O(t^{d-1})`. The implicit-constant form of
`exists_card_residue_fibre_sub_mul_rpow_le_explicit`. -/
private theorem exists_card_residue_fibre_sub_mul_rpow_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (hm : (m : ℝ) ≠ 0) (b : ℕ) (J : (Ideal (𝓞 K))⁰)
    (T : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ))
    (hT : T '' (span ℤ (Set.range (Pi.basisFun ℝ (index K))) : Set (index K → ℝ))
        = ((mixedEmbedding.stdBasis K).equivFunL '' (mixedEmbedding.idealLattice K
            (FractionalIdeal.mk0 K J)) : Set (index K → ℝ)))
    (hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
        (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1)
    (s : Finset {w : InfinitePlace K // IsReal w}) (k : index K → ZMod m) :
    ∃ L C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {a : idealSet K J //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ t ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = s) ∧
          (fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = k} : ℝ) - L * t ^ Module.finrank ℚ K|
        ≤ C * t ^ (Module.finrank ℚ K - 1 : ℕ) := by
  obtain ⟨C, hC⟩ := exists_card_residue_fibre_sub_mul_rpow_le_explicit m hm b J T hT hcov s k
  exact ⟨if (∃ a : idealSet K J,
      (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
        (a : mixedSpace K).1 w < 0) = s) ∧
      ((fun i ↦ (round ((T.symm ((mixedEmbedding.stdBasis K).equivFunL
        (a : mixedSpace K))) i) : ZMod m)) = k) ∧
      ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m)))
    then MeasureTheory.volume.real
      ((mixedEmbedding.stdBasis K).equivFunL '' (normLeOne K) ∩
        {y : index K → ℝ | (∀ w ∈ s, y (Sum.inl w) ≤ 0) ∧ (∀ w ∉ s, 0 ≤ y (Sum.inl w))})
      / |LinearMap.det (((LinearEquiv.smulOfNeZero ℝ (index K → ℝ) (m : ℝ) hm).trans T
        : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) : (index K → ℝ) →ₗ[ℝ] (index K → ℝ))|
    else 0, C, hC⟩

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
/-- **Finiteness of bounded-norm cone points.** The cone points of `idealSet K J` of norm `≤ s`
form a finite set: they inject (via `integerSetEquiv ∘ idealSetMap`) into the product of the
finite set of integral ideals of norm `≤ ⌊s⌋` (`Ideal.finite_setOfPred_absNorm_le₀`) with the finite
torsion group. -/
private theorem finite_idealSet_norm_le {K : Type*} [Field K] [NumberField K]
    (J : (Ideal (𝓞 K))⁰) (s : ℝ) :
    Finite {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤ s} := by
  classical
  have : Finite {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ⌊s⌋₊} :=
    (Ideal.finite_setOfPred_absNorm_le₀ ⌊s⌋₊).to_subtype
  refine Finite.of_injective (β := {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ ⌊s⌋₊} ×
      torsion K) (fun a ↦ ⟨⟨(integerSetEquiv K (idealSetMap K J a.1)).1.1, ?_⟩,
    (integerSetEquiv K (idealSetMap K J a.1)).2⟩) ?_
  · have hnorm : Ideal.absNorm ((integerSetEquiv K (idealSetMap K J a.1)).1.1 : Ideal (𝓞 K))
        = intNorm (idealSetMap K J a.1) := by
      rw [integerSetEquiv_apply_fst, intNorm, absNorm_span_singleton]
    rw [hnorm]
    refine Nat.le_floor ?_
    rw [intNorm_coe, idealSetMap_apply]
    exact a.2
  · intro a a' h
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
    have : integerSetEquiv K (idealSetMap K J a.1) = integerSetEquiv K (idealSetMap K J a'.1) :=
      Prod.ext (Subtype.ext h.1) h.2
    have h2 : idealSetMap K J a.1 = idealSetMap K J a'.1 := (integerSetEquiv K).injective this
    exact Subtype.ext (Subtype.ext (by
      have := congrArg (Subtype.val) h2; simpa [idealSetMap_apply] using this))

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Cone-point residue count partitions over `(orthant, coset)` cells** (the partition step
feeding the geometric cone-count estimates, for a general ideal `I₀` and chart `Tc`). -/
private theorem card_idealSet_residue_eq_sum_cell {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S : ℝ) :
    Nat.card {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))}
      = ∑ p : Finset {w : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
          (index K → ZMod m),
        Nat.card {a : idealSet K I₀ //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
            ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : NumberField.InfinitePlace K //
            NumberField.InfinitePlace.IsReal w} ↦ (a : mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = p.2} := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  let cls : {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
      ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))} →
      Finset {w : NumberField.InfinitePlace K // NumberField.InfinitePlace.IsReal w} ×
        (index K → ZMod m) :=
    fun a ↦ (Finset.univ.filter (fun w ↦ (a.1 : mixedSpace K).1 w < 0),
      fun i ↦ (round ((Tc.symm (Φ (a.1 : mixedSpace K))) i) : ZMod m))
  have hfinbase : Finite {a : idealSet K I₀ //
      mixedEmbedding.norm (a : mixedSpace K) ≤ S} :=
    finite_idealSet_norm_le I₀ _
  have : ∀ p : Finset {w : NumberField.InfinitePlace K //
      NumberField.InfinitePlace.IsReal w} × (index K → ZMod m),
      Finite {a : idealSet K I₀ //
        (mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
          ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
        (Finset.univ.filter (fun w : {w : NumberField.InfinitePlace K //
          NumberField.InfinitePlace.IsReal w} ↦ (a : mixedSpace K).1 w < 0) = p.1) ∧
        (fun i ↦ (round ((Tc.symm (Φ (a : mixedSpace K))) i) : ZMod m)) = p.2} := fun p ↦
    Finite.of_injective (fun a ↦ (⟨a.1, a.2.1.1⟩ : {a : idealSet K I₀ //
      mixedEmbedding.norm (a : mixedSpace K) ≤ S}))
      (fun x y h ↦ Subtype.ext (by simpa using h))
  rw [← Nat.card_sigma]
  refine Nat.card_congr ((Equiv.sigmaFiberEquiv cls).symm.trans (Equiv.sigmaCongrRight fun p ↦
    ?_))
  exact {
    toFun := fun a ↦ ⟨a.1.1, ⟨a.1.2, by
        have := a.2; simp only [cls, Prod.ext_iff] at this; exact ⟨this.1, this.2⟩⟩⟩
    invFun := fun a ↦ ⟨⟨a.1, a.2.1⟩, by simp only [cls, Prod.ext_iff]; exact ⟨a.2.2.1, a.2.2.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace Classical in
/-- **Summed cell estimate → global cone-count estimate** (the summing step feeding the geometric
cone-count estimates). Given per-cell effective estimates at dilation `tN = S^{1/d}`, the global
cone-residue count obeys `|count(S) - (∑ L)·S| ≤ (∑ C)·S^{1-1/d}`. -/
private theorem card_residue_sum_bound_aux {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (I₀ : (Ideal (𝓞 K))⁰)
    (Tc : (index K → ℝ) ≃ₗ[ℝ] (index K → ℝ)) (S : ℝ) (hS : 1 ≤ S)
    (Lc Cc : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) → ℝ)
    (hcell : ∀ (p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m)) (tN : ℝ),
      1 ≤ tN →
      |(Nat.card {a : idealSet K I₀ //
          (mixedEmbedding.norm (a : mixedSpace K) ≤ tN ^ Module.finrank ℚ K ∧
            ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))) ∧
          (Finset.univ.filter (fun w : {w : InfinitePlace K // IsReal w} ↦
            (a : mixedSpace K).1 w < 0) = p.1) ∧
          (fun i ↦ (round ((Tc.symm ((mixedEmbedding.stdBasis K).equivFunL
            (a : mixedSpace K))) i) : ZMod m)) = p.2} : ℝ) - Lc p * tN ^ Module.finrank ℚ K|
        ≤ Cc p * tN ^ (Module.finrank ℚ K - 1 : ℕ)) :
    |(Nat.card {a : idealSet K I₀ // mixedEmbedding.norm (a : mixedSpace K) ≤ S ∧
        ((intNorm (idealSetEquiv K I₀ a).val : ZMod m) = (b : ZMod m))} : ℝ)
        - (∑ p, Lc p) * S|
      ≤ (∑ p, Cc p) * S ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
  set tN : ℝ := S ^ ((d : ℝ)⁻¹) with htN
  have hs0 : (0 : ℝ) < S := lt_of_lt_of_le one_pos hS
  have htN1 : 1 ≤ tN := Real.one_le_rpow hS (by positivity)
  have htNd : tN ^ d = S := by
    rw [htN, ← Real.rpow_natCast (S ^ ((d : ℝ)⁻¹)) d, ← Real.rpow_mul hs0.le,
      inv_mul_cancel₀ hdne, Real.rpow_one]
  have htNd1 : tN ^ (d - 1 : ℕ) = S ^ (1 - (d : ℝ)⁻¹) := by
    have hdcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hdpos]; simp
    rw [htN, ← Real.rpow_natCast (S ^ ((d : ℝ)⁻¹)) (d - 1), ← Real.rpow_mul hs0.le, hdcast]
    congr 1
    rw [inv_mul_eq_div, sub_div, div_self hdne, one_div]
  rw [card_idealSet_residue_eq_sum_cell m b I₀ Tc S, Nat.cast_sum]
  have hlead : (∑ p, Lc p) * S = ∑ p, Lc p * tN ^ d := by rw [← Finset.sum_mul, htNd]
  rw [hlead, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hbound : (∑ p, Cc p) * S ^ (1 - (d : ℝ)⁻¹) = ∑ p, Cc p * tN ^ (d - 1 : ℕ) := by
    simp_rw [htNd1, Finset.sum_mul]
  rw [hbound]
  refine Finset.sum_le_sum (fun p _ ↦ ?_)
  rw [← htNd]
  exact hcell p tN htN1

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  NumberField.InfinitePlace in
/-- **Effective count of cone points of `idealSet K J` with a norm residue** (the Widmer / GRS
geometric core). For a fixed nonzero ideal `J`, a modulus `m` and a residue `b`, the number of
cone points `a ∈ idealSet K J` of `mixedEmbedding.norm ≤ N·N(J)` whose integer norm
`intNorm (idealSetEquiv K J a)` is `≡ b (mod m)` is `κ·N + O(N^{1-1/d})`, `d = [K:ℚ]`.

This is the substantive analytic input. Proof (Gun–Ramaré–Sivaraman, *Counting ideals in ray
classes*, JNT 243 (2023), §3, after Widmer, Trans. AMS 362 (2010)): transport the count to the
standard coordinate space `index K → ℝ` along the chart `Φ = (stdBasis K).equivFunL`
(`map_span_int_linearEquiv` carries `idealLattice K J` to a full lattice `Λ_J = T '' ℤ^ι`); the
norm-region `fundamentalCone ∩ {norm ≤ N·N(J)}` is the real dilation `t • normLeOne K` at
`t = (N·N(J))^{1/d}` (norm-homogeneity `mixedEmbedding.norm_smul` + cone `smul`-stability
`smul_mem_iff_mem`), so the count is the number of points of `Λ_J ∩ (t • Φ '' normLeOne K)`
carrying the residue. Partition by the sign pattern `s` of the real coordinates (the orthant
decomposition `plusPart`/`negAt`); on each orthant `natAbs_norm_eq_neg_one_pow_mul_norm` turns the
absolute residue `|Norm| ≡ b` into the signed residue `Norm ≡ ±b`, which is constant on cosets of
`m • Λ_J` (`natCast_algebraNorm_add_nsmul_mul`). Count each qualifying (orthant, coset) by the
workhorse `exists_card_coset_inter_smul_sub_volume_mul_rpow_le` (the frontier cover from
`normLeOne_frontier_lipschitz_cover_index` together with the bounded coordinate-hyperplane pieces
cut by the orthant), and sum the finitely many estimates: the leading terms give `κ·N` (with
`t^d = N·N(J)`) and the error terms `O(t^{d-1}) = O((N·N(J))^{1-1/d}) = O(N^{1-1/d})`
(`Real.rpow` algebra, `N(J) ≥ 1`). -/
private theorem exists_card_idealSet_residue_le {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] (b : ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
            ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ∧
          ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} : ℝ) - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (mixedEmbedding.stdBasis K).equivFunL with hΦ
  set d := Module.finrank ℚ K with hd
  have hdpos : 0 < d := Module.finrank_pos
  set NJ := Ideal.absNorm (J : Ideal (𝓞 K)) with hNJdef
  have hNJ : 0 < NJ := absNorm_pos_of_nonZeroDivisors J
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨T, hT⟩ := exists_latticeEquiv_image_idealLattice J
  obtain ⟨mc, M, φ, hφ, hcovraw⟩ := normLeOne_frontier_lipschitz_cover_index K
  have hcov : ∃ (mc : ℕ) (M : ℝ≥0) (φ : Fin mc → (Fin (Fintype.card (index K) - 1) → ℝ) →
      (index K → ℝ)), (∀ j, LipschitzWith M (φ j)) ∧
      frontier (Φ '' (normLeOne K)) ⊆ ⋃ j, φ j '' Set.Icc 0 1 := ⟨mc, M, φ, hφ, hcovraw⟩
  choose L C hLC using fun p : Finset {w : InfinitePlace K // IsReal w} × (index K → ZMod m) ↦
    exists_card_residue_fibre_sub_mul_rpow_le m hm b J T hT hcov p.1 p.2
  refine ⟨(∑ p, L p) * NJ, (∑ p, |C p|) * (NJ : ℝ) ^ (1 - (d : ℝ)⁻¹), fun N hN ↦ ?_⟩
  have hNN1 : 1 ≤ ((N * NJ : ℕ) : ℝ) := by
    rw [Nat.one_le_cast]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.one_le_iff_ne_zero.mp hN) hNJ.ne')
  have hbase := card_residue_sum_bound_aux m b J T ((N * NJ : ℕ) : ℝ) hNN1 L (fun p ↦ |C p|)
    (fun p tN htN ↦ (hLC p tN htN).trans (by gcongr; exact le_abs_self _))
  rw [show (∑ p, L p) * NJ * (N : ℝ) = (∑ p, L p) * ((N * NJ : ℕ) : ℝ) by push_cast; ring]
  refine hbase.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg N) (Nat.cast_nonneg NJ),
    mul_comm ((N : ℝ) ^ _) ((NJ : ℝ) ^ _), ← mul_assoc]

open Ideal NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Units in
/-- **Effective count of `J`-divisible principal ideals with a norm residue** (the geometric core
of the per-class count). For a fixed nonzero ideal `J` and a residue `b (mod m)`, the number of
`J`-divisible principal ideals of norm `≤ N·N(J)` with norm residue `b (mod m)` is
`κ·N + O(N^{1-1/d})`.

Reduction to the cone-point count `exists_card_idealSet_residue_le`: the residue-decorated torsion
bridge `card_isPrincipal_dvd_norm_le_residue` (at `s = N·N(J)`) equates the ideal count times
`torsionOrder K` with the cone-point count carrying the same residue; dividing the effective
cone-point estimate by the (nonzero) torsion order gives the bound, with `κ` and `C'` scaled by
`1/torsionOrder K`. -/
private theorem exists_card_dvd_principal_residue_eq_sub_mul_rpow_le
    {K : Type*} [Field K] [NumberField K] (m : ℕ) [NeZero m] (b : ℕ) (J : (Ideal (𝓞 K))⁰) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
            (IsPrincipal (I : Ideal (𝓞 K)) ∧
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨κ, C', hcore⟩ := exists_card_idealSet_residue_le m b J
  have htors : (0 : ℝ) < torsionOrder K :=
    mod_cast (torsionOrder K).pos_of_ne_zero (torsionOrder_ne_zero K)
  refine ⟨κ / torsionOrder K, C' / torsionOrder K, fun N hN ↦ ?_⟩
  set cnt : ℝ := (Nat.card {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
    (IsPrincipal (I : Ideal (𝓞 K)) ∧
    Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N * Ideal.absNorm (J : Ideal (𝓞 K)) ∧
    ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m) = (b : ZMod m)))} : ℝ) with hcnt
  set cone : ℝ := (Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) ≤
    ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ) ∧
    ((intNorm (idealSetEquiv K J a).val : ZMod m) = (b : ZMod m))} : ℝ) with hcone
  have hcount : cnt * torsionOrder K = cone := by
    rw [hcnt, hcone, ← Nat.cast_mul]
    congr 1
    rw [← card_isPrincipal_dvd_norm_le_residue J m b
      ((N * Ideal.absNorm (J : Ideal (𝓞 K)) : ℕ) : ℝ)]
    congr 1
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I ↦ by simp only [Nat.cast_le])
  have he : |cnt - κ / torsionOrder K * N| = |cone - κ * N| / torsionOrder K := by
    rw [eq_div_iff htors.ne', ← hcount,
      show cnt * torsionOrder K - κ * N
        = torsionOrder K * (cnt - κ / torsionOrder K * N) by field_simp,
      abs_mul, abs_of_pos htors, mul_comm]
  rw [he, div_le_iff₀ htors]
  calc |cone - κ * N| ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := hcore N hN
    _ = C' / torsionOrder K * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) * torsionOrder K := by
        field_simp

open Ideal in
/-- **Per-class effective residue count.** For a fixed ideal class `C`, the number of nonzero
integral ideals of norm `≤ N`, norm residue `a (mod c)`, **and class `C`** equals
`κ_C · N + O(N^{1-1/d})`. Summed over the finite class group by
`card_norm_le_residue_eq_sum_class`, this is the full effective count
`exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le`. Proof: principalize to `J`-divisible
principal ideals (`card_principalize`, with `ClassGroup.mk0 J = C⁻¹`), then invoke the geometric
core `exists_card_dvd_principal_residue_eq_sub_mul_rpow_le` at modulus `c·N(J)` and residue
`a·N(J)`. -/
private theorem exists_card_norm_le_residue_class_eq_sub_mul_rpow_le
    {K : Type*} [Field K] [NumberField K] (c : ℕ) [NeZero c] (a : ZMod c) (C : ClassGroup (𝓞 K)) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // (Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a) ∧ ClassGroup.mk0 I = C} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hNJ : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) := absNorm_pos_of_nonZeroDivisors J
  have : NeZero (c * Ideal.absNorm (J : Ideal (𝓞 K))) :=
    ⟨Nat.mul_ne_zero (NeZero.ne c) hNJ.ne'⟩
  obtain ⟨κ, C', hκ⟩ := exists_card_dvd_principal_residue_eq_sub_mul_rpow_le
    (c * Ideal.absNorm (J : Ideal (𝓞 K))) (a.val * Ideal.absNorm (J : Ideal (𝓞 K))) J
  refine ⟨κ, C', fun N hN ↦ ?_⟩
  rw [card_principalize c a N C J hJ hNJ]
  exact hκ N hN

/-- **The leading constant is the limit of `count / N`.** An effective estimate
`|f N - κ·N| ≤ C'·N^{1-1/d}` (with `d ≥ 1`) pins `κ` as the limit of `f N / N`: the relative
error is `|f N / N - κ| ≤ |C'|·N^{-1/d} → 0`. In particular two leading constants for the same
counting function `f` must coincide (`Filter.Tendsto.unique`). This makes the per-residue
density of `exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le` a well-defined invariant of the
residue, independent of the `∃`-witness. -/
private theorem tendsto_div_atTop_of_sub_mul_rpow_le {f : ℕ → ℝ} {κ C' : ℝ} {d : ℕ}
    (hd : 0 < d) (hbound : ∀ N : ℕ, 1 ≤ N → |f N - κ * N| ≤ C' * (N : ℝ) ^ (1 - (d : ℝ)⁻¹)) :
    Filter.Tendsto (fun N : ℕ ↦ f N / (N : ℝ)) Filter.atTop (nhds κ) := by
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : ℝ) < (d : ℝ)⁻¹ := by positivity
  have hzero : Filter.Tendsto (fun N : ℕ ↦ |C'| * (N : ℝ) ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop hdpos
    have h2 : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(d : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
      h1.comp tendsto_natCast_atTop_atTop
    simpa using h2.const_mul |C'|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun N ↦ norm_nonneg _) ?_ hzero
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  rw [Real.norm_eq_abs, div_sub' hNne, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos,
    mul_comm (N : ℝ) κ]
  refine (hbound N hN).trans ?_
  have hsplit : (N : ℝ) ^ (1 - (d : ℝ)⁻¹) = (N : ℝ) ^ (-(d : ℝ)⁻¹) * (N : ℝ) := by
    rw [show (1 : ℝ) - (d : ℝ)⁻¹ = -(d : ℝ)⁻¹ + 1 by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit, ← mul_assoc]
  gcongr
  exact le_abs_self C'

/-- **Effective ideal count by norm residue.** For a number field `K` and a modulus `c`, the
number of nonzero integral ideals of norm `≤ N` with norm residue `a (mod c)` is
`κ_a · N + O(N^{1-1/d})`, `d = [K:ℚ]`. Proof: split by ideal class (finitely many)
(`card_norm_le_residue_eq_sum_class`); sum the per-class effective counts
(`exists_card_norm_le_residue_class_eq_sub_mul_rpow_le`) and bound the total error by the
triangle inequality over the (finite) class group. -/
theorem exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le
    (K : Type*) [Field K] [NumberField K] (c : ℕ) [NeZero c] (a : ZMod c) :
    ∃ κ C' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c)) = a} : ℝ)
          - κ * N|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  choose κf C'f hκf using fun C : ClassGroup (𝓞 K) ↦
    exists_card_norm_le_residue_class_eq_sub_mul_rpow_le (K := K) c a C
  refine ⟨∑ C : ClassGroup (𝓞 K), κf C, ∑ C : ClassGroup (𝓞 K), |C'f C|, fun N hN ↦ ?_⟩
  rw [card_norm_le_residue_eq_sum_class c a N, Nat.cast_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  exact (hκf C N hN).trans (by gcongr; exact le_abs_self _)


end Chebotarev


namespace Chebotarev

open Filter Ideal NumberField Asymptotics
open scoped Topology nonZeroDivisors

/-- Weber's bound for the total ideal count, obtained by taking modulus one. -/
theorem weber_ideal_count (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ)
        - dedekindZeta_residue K * n| ≤ C * (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨κ, C, h⟩ := exists_card_norm_le_norm_residue_eq_sub_mul_rpow_le K 1 0
  have hh (n : ℕ) (hn : 1 ≤ n) :
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} : ℝ)
        - κ * n| ≤ C * (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
    simpa only [Subsingleton.elim (_ : ZMod 1) 0, and_true] using h n hn
  have h₁ := tendsto_div_atTop_of_sub_mul_rpow_le (Module.finrank_pos (R := ℚ) (M := K)) hh
  have h₂ := (Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop
  have he : κ = dedekindZeta_residue K := tendsto_nhds_unique h₁ (by simpa only [Function.comp_def, Nat.cast_le, dedekindZeta_residue] using h₂)
  exact ⟨C, he ▸ hh⟩

end Chebotarev

namespace Elliott

open Filter Asymptotics Complex NumberField Ideal
open scoped Topology nonZeroDivisors

/-- The regular part of Dedekind zeta is holomorphic on the open Weber half-plane. -/
theorem dedekind_regular_part (K : Type*) [Field K] [NumberField K] :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s - 1) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  obtain ⟨C, hC⟩ := Chebotarev.weber_ideal_count K
  apply dedekind_continuation_of_power_saving K
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hd)) (sub_lt_self _ (inv_pos.mpr (by linarith)))
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hcount : Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) ≤ n} =
      ∑ j ∈ Finset.Icc 1 n, Nat.card {I : Ideal (𝓞 K) // absNorm I = j} := by
    rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum, ← hcount]
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _), mul_comm (n : ℝ)]
  exact hC n hn

end Elliott

namespace DedekindResidue

open MeasureTheory Complex NumberField
open scoped ENNReal NNReal

variable (K : Type*) [Field K] [NumberField K]

/-- The absolute norm of a nonzero prime ideal is nonzero (`absNorm I = 0 ↔ I = ⊥`, and the
ideal is nonzero). -/
theorem absNorm_ne_zero_of_prime {𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
    Ideal.absNorm 𝔭.1 ≠ 0 :=
  fun h => 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)

/-- The absolute norm of a nonzero prime ideal is not `1` (`absNorm I = 1 ↔ I = ⊤`, and a
prime ideal is proper). -/
theorem absNorm_ne_one_of_prime {𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
    Ideal.absNorm 𝔭.1 ≠ 1 :=
  fun h => 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)

/-- A nonzero prime ideal has absolute norm at least `2` (it is neither `0` nor `1`). This is
the arithmetic fact underlying every prime-power Dirichlet estimate in this file. -/
theorem two_le_absNorm_of_prime {𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
    2 ≤ Ideal.absNorm 𝔭.1 := by
  have h0 : Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
  have h1 : Ideal.absNorm 𝔭.1 ≠ 1 := absNorm_ne_one_of_prime K
  omega

/-- Real-cast form of `two_le_absNorm_of_prime`: `(2 : ℝ) ≤ N𝔭`. -/
theorem two_le_absNorm_of_prime_real {𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by
  exact_mod_cast two_le_absNorm_of_prime (K := K) (𝔭 := 𝔭)

/-- For a nonzero prime ideal and real exponent `σ > 1`, `2·N𝔭^{-σ} < 1`: the Euler-factor
smallness estimate that forces non-vanishing and the uniform inverse bound. -/
theorem two_mul_rpow_neg_lt_one {𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} {σ : ℝ}
    (hσ : 1 < σ) : 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) < 1 := by
  have hN2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := two_le_absNorm_of_prime_real K
  have hmono : 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) ≤ 2 * (2 : ℝ) ^ (-σ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (by norm_num) _)).mpr
        (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
  have h2s : (2 : ℝ) * (2 : ℝ) ^ (-σ) < 1 := by
    have hs2 : (2 : ℝ) ^ (-σ) < (2 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at hs2
    norm_num at hs2
    linarith
  linarith

/-- Prime-ideal norm sums converge for real exponent `σ > 1` (comparison with the full
ideal Dirichlet series). -/
theorem summable_primeIdeal_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) := by
  have hσsum : Summable (fun I : Chebotarev.NonzeroIdeal K =>
      (Ideal.absNorm I.1 : ℝ) ^ (-σ)) := by
    have h1 := (Chebotarev.hasSum_nonzeroIdeal_absNorm_cpow K
      (s := ((σ : ℝ) : ℂ)) (by simpa using hσ)).summable
    have h1' : Summable (fun I : Chebotarev.NonzeroIdeal K =>
        (((Ideal.absNorm I.1 : ℝ) ^ (-σ) : ℝ) : ℂ)) := by
      refine h1.congr (fun I => ?_)
      rw [show ((Ideal.absNorm I.1 : ℕ) : ℂ) = (((Ideal.absNorm I.1 : ℝ)) : ℂ) by
          push_cast; ring,
        show -(((σ : ℝ)) : ℂ) = (((-σ : ℝ)) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
    exact Complex.summable_ofReal.mp h1'
  have hinj : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
        (⟨𝔭.1, 𝔭.2.2⟩ : Chebotarev.NonzeroIdeal K)) := by
    intro 𝔭 𝔮 h
    have h' : (⟨𝔭.1, 𝔭.2.2⟩ : Chebotarev.NonzeroIdeal K) = ⟨𝔮.1, 𝔮.2.2⟩ := h
    exact Subtype.ext (Subtype.mk_eq_mk.mp h')
  exact (hσsum.comp_injective hinj).congr (fun 𝔭 => rfl)

/-- Log-weighted prime-ideal norm sums converge for `σ > 1`: absorb the logarithm
into a slightly smaller exponent. -/
theorem summable_primeIdeal_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
      Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) := by
  set δ : ℝ := (σ - 1)/2 with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hexp : 1 < σ - δ := by rw [hδ]; linarith
  refine Summable.of_nonneg_of_le (fun 𝔭 => ?_) (fun 𝔭 => ?_)
    ((summable_primeIdeal_rpow K hexp).mul_left (1/δ))
  · have hN : (1:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero_of_prime K)
    have := Real.log_nonneg hN
    positivity
  · have hN : (1:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero_of_prime K)
    have hNpos : (0:ℝ) < (Ideal.absNorm 𝔭.1 : ℝ) := by linarith
    -- log N ≤ N^δ/δ
    have hlog : Real.log (Ideal.absNorm 𝔭.1) ≤ (Ideal.absNorm 𝔭.1 : ℝ)^δ / δ := by
      have h1 : Real.log ((Ideal.absNorm 𝔭.1 : ℝ)^δ)
          ≤ (Ideal.absNorm 𝔭.1 : ℝ)^δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
      rw [Real.log_rpow hNpos] at h1
      refine (le_div_iff₀ hδpos).mpr ?_
      have h3 : (0:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ)^δ := (Real.rpow_pos_of_pos hNpos δ).le
      nlinarith
    calc Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)
        ≤ ((Ideal.absNorm 𝔭.1 : ℝ)^δ / δ) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNpos.le _)
      _ = (1/δ) * ((Ideal.absNorm 𝔭.1 : ℝ)^δ * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) := by
          ring
      _ = (1/δ) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(σ - δ)) := by
          rw [← Real.rpow_add hNpos, show δ + -σ = -(σ - δ) by ring]

/-- Logarithmic derivative of a single Euler factor:
`(d/dz) log (1 - c^{-z})⁻¹ = -(log c)·c^{-z}/(1 - c^{-z})`. -/
theorem logDeriv_euler_factor {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    logDeriv (fun w => (1 - c ^ (-w))⁻¹) z
      = -(Complex.log c * c ^ (-z) / (1 - c ^ (-z))) := by
  have hinner_deriv : HasDerivAt (fun w : ℂ => 1 - c ^ (-w))
      (Complex.log c * c ^ (-z)) z := by
    have h1 : HasDerivAt (fun w : ℂ => -w) (-1 : ℂ) z := (hasDerivAt_id z).neg
    have h2 := h1.const_cpow (c := c) (Or.inl hc)
    have h3 := h2.const_sub 1
    rw [show -(c ^ (-z) * Complex.log c * (-1)) = Complex.log c * c ^ (-z) by ring] at h3
    exact h3
  have hinner_diff : DifferentiableAt ℂ (fun w : ℂ => 1 - c ^ (-w)) z :=
    hinner_deriv.differentiableAt
  have hfun : (fun w : ℂ => (1 - c ^ (-w))⁻¹)
      = fun w : ℂ => (fun v : ℂ => 1 - c ^ (-v)) w ^ (-1 : ℤ) := by
    funext w
    rw [zpow_neg_one]
  rw [hfun, logDeriv_fun_zpow hinner_diff]
  have hld : logDeriv (fun w : ℂ => 1 - c ^ (-w)) z
      = Complex.log c * c ^ (-z) / (1 - c ^ (-z)) := by
    rw [logDeriv_apply, hinner_deriv.deriv]
  rw [hld]
  push_cast
  ring

/-- On a compact subset of the half-plane `Re > 1`, the real part attains a minimum
`σ₀ > 1`. -/
theorem exists_min_re_of_isCompact {S : Set ℂ} (hS : IsCompact S) (hne : S.Nonempty)
    (hsub : S ⊆ {z : ℂ | 1 < z.re}) :
    ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ x ∈ S, σ₀ ≤ x.re := by
  obtain ⟨z₀, hz₀S, hz₀min⟩ := hS.exists_isMinOn hne
    (Complex.continuous_re.continuousOn)
  exact ⟨z₀.re, hsub hz₀S, fun x hx => hz₀min hx⟩

/-- Norm bound for the Euler-factor correction on `Re ≥ σ₀ > 1`. -/
theorem euler_g_bound (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x : ℂ} {σ₀ : ℝ}
    (h1 : 1 < σ₀) (h2 : σ₀ ≤ x.re) :
    ‖(1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x))⁻¹ - 1‖
      ≤ 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
  have hN2 : (2:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := two_le_absNorm_of_prime_real K
  have hnorm : ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-x)‖ = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-x.re) := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
  have hle : ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-x)‖ ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) := by
    rw [hnorm]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hhalf : ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-x)‖ ≤ 1/2 := by
    refine le_trans hle ?_
    have hstep1 : (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-σ₀) := by
      rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
      refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
      exact Real.rpow_le_rpow (by norm_num) hN2 (by linarith)
    have hstep2 : (2:ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-(1:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hstep3 : (2:ℝ) ^ (-(1:ℝ)) = 1/2 := by
      rw [Real.rpow_neg_one]
      norm_num
    calc (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-σ₀) := hstep1
      _ ≤ (2:ℝ) ^ (-(1:ℝ)) := hstep2
      _ = 1/2 := hstep3
  set w : ℂ := (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x) with hwdef
  have hfac_ne : (1 : ℂ) - w ≠ 0 := by
    intro h0
    have h1' : w = 1 := by linear_combination -h0
    rw [h1'] at hhalf
    norm_num at hhalf
  have hid : (1 - w)⁻¹ - 1 = w * (1 - w)⁻¹ := by
    field_simp
    ring
  rw [hid, norm_mul]
  have hlow : (1:ℝ)/2 ≤ ‖1 - w‖ := by
    have h1' : ‖(1:ℂ)‖ - ‖w‖ ≤ ‖1 - w‖ := norm_sub_norm_le _ _
    rw [norm_one] at h1'
    linarith
  have hinv : ‖(1 - w)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
    refine (inv_le_inv₀ ?_ (by norm_num)).mpr hlow
    linarith
  calc ‖w‖ * ‖(1 - w)⁻¹‖ ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) * 2 :=
        mul_le_mul hle hinv (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
    _ = 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀) := by ring

/-- The Euler product over prime ideals is locally uniformly multipliable on the
half-plane `Re > 1`. -/
theorem multipliableLocallyUniformlyOn_eulerFactors :
    MultipliableLocallyUniformlyOn
      (fun (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (z : ℂ) =>
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹)
      {z : ℂ | 1 < z.re} := by
  have hfun : (fun (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (z : ℂ) =>
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹)
      = fun 𝔭 z => 1 + ((1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹ - 1) := by
    funext 𝔭 z
    ring
  rw [hfun]
  refine ⟨fun z => ∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (1 + ((1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹ - 1)), ?_⟩
  refine hasProdLocallyUniformlyOn_of_forall_compact
    (isOpen_lt continuous_const Complex.continuous_re) ?_
  intro S hsub hcS
  rcases S.eq_empty_or_nonempty with hN | hN
  · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
  obtain ⟨σ₀, hσ₀, hσ₀min⟩ := exists_min_re_of_isCompact hcS hN hsub
  have hnonvan : ∀ (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}), ∀ x ∈ S,
      (1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x) ≠ 0 := by
    intro 𝔭 x hx h0
    have hb := euler_g_bound K 𝔭 hσ₀ (hσ₀min x hx)
    rw [h0] at hb
    simp only [inv_zero, zero_sub, norm_neg, norm_one] at hb
    linarith [two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hσ₀]
  have hsum_u : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ₀)) :=
    (summable_primeIdeal_rpow K hσ₀).mul_left 2
  refine hsum_u.hasProdUniformlyOn_one_add hcS ?_ ?_
  · refine Filter.Eventually.of_forall (fun 𝔭 x hx => ?_)
    exact euler_g_bound K 𝔭 hσ₀ (hσ₀min x hx)
  · intro 𝔭
    refine ContinuousOn.sub ?_ continuousOn_const
    refine ContinuousOn.inv₀ ?_ (fun x hx => hnonvan 𝔭 x hx)
    refine ContinuousOn.sub continuousOn_const ?_
    refine Continuous.continuousOn ?_
    refine Continuous.const_cpow continuous_neg ?_
    left
    intro h0
    have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
    rw [show ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) = 0 ↔ Ideal.absNorm 𝔭.1 = 0 from
      Nat.cast_eq_zero] at h0
    exact hne0 h0

/-- Euler factors do not vanish on `Re > 1`. -/
theorem euler_factor_ne_zero (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x : ℂ}
    (hx : 1 < x.re) :
    (1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x) ≠ 0 := by
  intro h0
  have hb := euler_g_bound K 𝔭 hx (le_refl x.re)
  rw [h0] at hb
  simp only [inv_zero, zero_sub, norm_neg, norm_one] at hb
  linarith [two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hx]

/-- The inverse Euler factor has norm at most `2` on `Re > 1`. -/
theorem euler_inv_norm_le_two (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x : ℂ}
    (hx : 1 < x.re) :
    ‖((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x))⁻¹‖ ≤ 2 := by
  have hb := euler_g_bound K 𝔭 hx (le_refl x.re)
  have hsmall : 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-x.re) ≤ 1 :=
    (two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hx).le
  calc ‖((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x))⁻¹‖
      ≤ ‖((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-x))⁻¹ - 1‖ + ‖(1:ℂ)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ 2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-x.re) + 1 := by
        rw [norm_one]
        linarith [hb]
    _ ≤ 2 := by linarith

/-- **SP2-vM: the prime-side series** (Poitou p. 6-02): for `Re s > 1`,
`−ζ_K'/ζ_K(s) = ∑_𝔭 log(N𝔭)·N𝔭^{-s}/(1 − N𝔭^{-s})`, differentiating the Euler
product through the locally uniform convergence. -/
theorem neg_logDeriv_dedekindZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (NumberField.dedekindZeta K) s)
      = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
            / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) := by
  have hUo : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsU : s ∈ {z : ℂ | 1 < z.re} := hs
  have hNcast : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) ≠ 0 := by
    intro 𝔭 h0
    have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
    exact hne0 (Nat.cast_eq_zero.mp h0)
  have hf_ne : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ ≠ 0 :=
    fun 𝔭 => inv_ne_zero (euler_factor_ne_zero K 𝔭 hs)
  have hd : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      DifferentiableOn ℂ (fun z => ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹)
        {z : ℂ | 1 < z.re} := by
    intro 𝔭 z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.inv ?_ (euler_factor_ne_zero K 𝔭 hz)
    refine DifferentiableAt.const_sub ?_ 1
    exact (differentiable_neg.differentiableAt).const_cpow (Or.inl (hNcast 𝔭))
  -- summability of the factor log-derivatives at s
  have hclosed_bound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖-(Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
        / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)))‖
      ≤ 2 * (Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re)) := by
    intro 𝔭
    have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
    have hN1 : (1:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
    have hlogeq : ‖Complex.log (Ideal.absNorm 𝔭.1 : ℂ)‖ = Real.log (Ideal.absNorm 𝔭.1) := by
      rw [show ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) = (((Ideal.absNorm 𝔭.1 : ℝ)) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hN1)]
    have hweq : ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    rw [norm_neg, norm_div, norm_mul, hlogeq, hweq]
    rw [div_eq_mul_inv, ← norm_inv]
    calc Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re)
        * ‖((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹‖
        ≤ Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re) * 2 := by
          refine mul_le_mul_of_nonneg_left (euler_inv_norm_le_two K 𝔭 hs) ?_
          have := Real.log_nonneg hN1
          positivity
      _ = 2 * (Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re)) := by
          ring
  have hclosed_sum : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
      -(Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
        / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)))) := by
    refine Summable.of_norm_bounded ?_ hclosed_bound
    exact (summable_primeIdeal_log_rpow K hs).mul_left 2
  have hld_eq : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      logDeriv (fun z => ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) s
        = -(Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
            / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))) :=
    fun 𝔭 => logDeriv_euler_factor (hNcast 𝔭) s
  have hm : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
      logDeriv (fun z => ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) s) :=
    hclosed_sum.congr (fun 𝔭 => (hld_eq 𝔭).symm)
  have hnez : (∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) ≠ 0 := by
    rw [← Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hs]
    exact Elliott.dedekind_ne_zero K hs
  have hkey := logDeriv_tprod_eq_tsum hUo hsU hf_ne hd hm
    (multipliableLocallyUniformlyOn_eulerFactors K) hnez
  have hev : NumberField.dedekindZeta K =ᶠ[nhds s]
      (fun z => ∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) := by
    filter_upwards [hUo.mem_nhds hsU] with z hz
    exact Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hz
  have hζld : logDeriv (NumberField.dedekindZeta K) s
      = logDeriv (fun z => ∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) s := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  calc -(logDeriv (NumberField.dedekindZeta K) s)
      = -(∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          logDeriv (fun z => ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) s) := by
        rw [hζld, hkey]
    _ = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          -(logDeriv (fun z => ((1 : ℂ) - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-z))⁻¹) s) :=
        tsum_neg.symm
    _ = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
          Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
            / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) := by
        refine tsum_congr (fun 𝔭 => ?_)
        rw [hld_eq 𝔭, neg_neg]

/-- Summability of the prime-power family `log(N𝔭)·N𝔭^{-(k+1)σ}` for `σ > 1`. -/
theorem summable_primeIdeal_pow_log_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun pk : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
      Real.log (Ideal.absNorm pk.1.1)
        * (Ideal.absNorm pk.1.1 : ℝ) ^ (-(((pk.2+1 : ℕ)) : ℝ) * σ)) := by
  have hfacts : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (2:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := fun 𝔭 => two_le_absNorm_of_prime_real K
  have hr : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) ∧ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) < 1 := by
    intro 𝔭
    constructor
    · positivity
    · rw [Real.rpow_neg (by linarith [hfacts 𝔭]), inv_lt_one_iff₀]
      right
      exact Real.one_lt_rpow_iff_of_pos (by linarith [hfacts 𝔭]) |>.mpr
        (Or.inl ⟨by linarith [hfacts 𝔭], by linarith⟩)
  have hnn : ∀ pk : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ,
      0 ≤ Real.log (Ideal.absNorm pk.1.1)
        * (Ideal.absNorm pk.1.1 : ℝ) ^ (-(((pk.2+1 : ℕ)) : ℝ) * σ) := by
    intro pk
    have h1 : (1:ℝ) ≤ (Ideal.absNorm pk.1.1 : ℝ) := by linarith [hfacts pk.1]
    have := Real.log_nonneg h1
    positivity
  -- the exponent identity N^{-(k+1)σ} = (N^{-σ})^{k+1}
  have hexp : ∀ (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (k : ℕ),
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(((k+1 : ℕ)) : ℝ) * σ)
        = ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) ^ (k+1) := by
    intro 𝔭 k
    rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) (k+1),
      ← Real.rpow_mul (by linarith [hfacts 𝔭])]
    congr 1
    push_cast
    ring
  refine (summable_prod_of_nonneg hnn).mpr ⟨?_, ?_⟩
  · intro 𝔭
    exact (((summable_geometric_of_lt_one (hr 𝔭).1 (hr 𝔭).2).mul_left
        ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ))).mul_left (Real.log (Ideal.absNorm 𝔭.1))).congr
      (fun k => by rw [hexp 𝔭 k, pow_succ'])
  · -- the 𝔭-sums are dominated by a constant multiple of log(N𝔭)·N𝔭^{-σ}
    have hval : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (∑' k : ℕ, Real.log (Ideal.absNorm 𝔭.1)
          * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(((k+1 : ℕ)) : ℝ) * σ))
        ≤ (1 - (2:ℝ) ^ (-σ))⁻¹ * (Real.log (Ideal.absNorm 𝔭.1)
            * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) := by
      intro 𝔭
      have h2σ : (2:ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
        right
        exact Real.one_lt_rpow_iff_of_pos (by norm_num) |>.mpr
          (Or.inl ⟨by norm_num, by linarith⟩)
      have hmono : (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ) ≤ (2:ℝ) ^ (-σ) := by
        rw [Real.rpow_neg (by linarith [hfacts 𝔭]), Real.rpow_neg (by norm_num)]
        refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [hfacts 𝔭]) _)
          (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
        exact Real.rpow_le_rpow (by norm_num) (hfacts 𝔭) (by linarith)
      have hsum : (∑' k : ℕ, Real.log (Ideal.absNorm 𝔭.1)
          * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(((k+1 : ℕ)) : ℝ) * σ))
          = Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)
            * (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ))⁻¹) := by
        rw [show (fun k : ℕ => Real.log (Ideal.absNorm 𝔭.1)
            * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(((k+1 : ℕ)) : ℝ) * σ))
            = fun k : ℕ => Real.log (Ideal.absNorm 𝔭.1)
              * ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)
                * ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) ^ k) from
          funext (fun k => by rw [hexp 𝔭 k, pow_succ'])]
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (hr 𝔭).1 (hr 𝔭).2]
      rw [hsum]
      have hlognn : 0 ≤ Real.log (Ideal.absNorm 𝔭.1) :=
        Real.log_nonneg (by linarith [hfacts 𝔭])
      have hinv : (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ))⁻¹ ≤ (1 - (2:ℝ) ^ (-σ))⁻¹ := by
        refine (inv_le_inv₀ (by linarith [(hr 𝔭).2]) (by linarith [h2σ, hmono])).mpr ?_
        linarith
      calc Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)
            * (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ))⁻¹)
          ≤ Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)
            * (1 - (2:ℝ) ^ (-σ))⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ hlognn
            refine mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = (1 - (2:ℝ) ^ (-σ))⁻¹ * (Real.log (Ideal.absNorm 𝔭.1)
            * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-σ)) := by ring
    refine Summable.of_nonneg_of_le (fun 𝔭 => ?_) hval
      ((summable_primeIdeal_log_rpow K hσ).mul_left _)
    exact tsum_nonneg (fun k => hnn (𝔭, k))

/-- **The prime-power expansion of `−ζ_K'/ζ_K`** (Poitou p. 6-02): for `Re s > 1`,
`−ζ_K'/ζ_K(s) = ∑_{𝔭,m≥1} log(N𝔭)·N𝔭^{-ms}`, expanding each Euler factor
geometrically. -/
theorem summable_primeIdeal_complex_log (s : ℂ) (hs : 1 < s.re) :
    Summable (fun pk : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
      Complex.log (Ideal.absNorm pk.1.1 : ℂ)
        * (Ideal.absNorm pk.1.1 : ℂ) ^ (-(((pk.2+1 : ℕ)) : ℂ) * s)) := by
  have hfacts : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      2 ≤ Ideal.absNorm 𝔭.1 := fun 𝔭 => two_le_absNorm_of_prime K
  -- norm identities
  have hnorm : ∀ (𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (k : ℕ),
      ‖Complex.log (Ideal.absNorm 𝔭.1 : ℂ)
        * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(((k+1 : ℕ)) : ℂ) * s)‖
      = Real.log (Ideal.absNorm 𝔭.1)
        * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(((k+1 : ℕ)) : ℝ) * s.re) := by
    intro 𝔭 k
    have h2 := hfacts 𝔭
    have hN1 : (1:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ Ideal.absNorm 𝔭.1)
    have hlogeq : ‖Complex.log (Ideal.absNorm 𝔭.1 : ℂ)‖ = Real.log (Ideal.absNorm 𝔭.1) := by
      rw [show ((Ideal.absNorm 𝔭.1 : ℕ) : ℂ) = (((Ideal.absNorm 𝔭.1 : ℝ)) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hN1)]
    rw [norm_mul, hlogeq, Complex.norm_natCast_cpow_of_pos (by omega)]
    congr 2
    rw [show (-(((k+1 : ℕ)) : ℂ) * s) = -((((k+1 : ℕ)) : ℝ) : ℂ) * s by push_cast; ring]
    rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  -- summability of the double family
  have hsummable : Summable (fun pk : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
      Complex.log (Ideal.absNorm pk.1.1 : ℂ)
        * (Ideal.absNorm pk.1.1 : ℂ) ^ (-(((pk.2+1 : ℕ)) : ℂ) * s)) := by
    refine Summable.of_norm ?_
    refine (summable_primeIdeal_pow_log_rpow K hs).congr (fun pk => ?_)
    exact (hnorm pk.1 pk.2).symm
  exact hsummable

theorem neg_logDeriv_dedekindZeta_eq_tsum_prod {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (NumberField.dedekindZeta K) s)
      = ∑' pk : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ,
          Complex.log (Ideal.absNorm pk.1.1 : ℂ)
            * (Ideal.absNorm pk.1.1 : ℂ) ^ (-(((pk.2+1 : ℕ)) : ℂ) * s) := by
  have hfacts : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      2 ≤ Ideal.absNorm 𝔭.1 := fun 𝔭 => two_le_absNorm_of_prime K
  have hsummable := summable_primeIdeal_complex_log K s hs
  have hslice := fun P ↦ hsummable.prod_factor P
  rw [neg_logDeriv_dedekindZeta_eq_tsum K hs, hsummable.tsum_prod' hslice]
  refine tsum_congr (fun 𝔭 => ?_)
  -- per-prime geometric expansion
  set w : ℂ := (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s) with hw
  have hwlt : ‖w‖ < 1 := by
    rw [hw, Complex.norm_natCast_cpow_of_pos (by have := hfacts 𝔭; omega), Complex.neg_re]
    have hN2 : (2:ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by exact_mod_cast hfacts 𝔭
    rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow_iff_of_pos (by linarith) |>.mpr
      (Or.inl ⟨by linarith, by linarith⟩)
  have hgeom : (∑' k : ℕ, w ^ (k+1)) = w / (1 - w) := by
    rw [show (fun k : ℕ => w ^ (k+1)) = fun k : ℕ => w * w ^ k from
      funext (fun k => pow_succ' w k), tsum_mul_left,
      tsum_geometric_of_norm_lt_one hwlt, div_eq_mul_inv]
  have hcpow : ∀ k : ℕ, (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(((k+1 : ℕ)) : ℂ) * s) = w ^ (k+1) := by
    intro k
    rw [hw, show (-(((k+1 : ℕ)) : ℂ) * s) = (((k+1 : ℕ)) : ℂ) * (-s) by ring,
      Complex.cpow_nat_mul]
  calc Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)
        / (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))
      = Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * (w / (1 - w)) := by
        rw [hw, mul_div_assoc]
    _ = Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * ∑' k : ℕ, w ^ (k+1) := by rw [hgeom]
    _ = ∑' k : ℕ, Complex.log (Ideal.absNorm 𝔭.1 : ℂ) * w ^ (k+1) := tsum_mul_left.symm
    _ = ∑' k : ℕ, Complex.log (Ideal.absNorm 𝔭.1 : ℂ)
          * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(((k+1 : ℕ)) : ℂ) * s) := by
        refine tsum_congr (fun k => ?_)
        rw [hcpow k]


end DedekindResidue

namespace Elliott

open Complex Filter NumberField Asymptotics
open scoped Topology

theorem dedekind_logDeriv_extension_of_regularPart (K : Type*) [Field K] [NumberField K]
    (r : ℝ) (hr : r < 1) (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G {s | r < s.re})
    (hagree : ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s-1)) :
    ∃ F : ℂ → ℂ, ContinuousOn F {s | 1 ≤ s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s = -logDeriv (dedekindZeta K) s - 1/(s-1) := by
  let κ : ℂ := dedekindZeta_residue K
  let Z (s : ℂ) := G s + κ / (s-1)
  let V (s : ℂ) := κ + (s-1)*G s
  have hdV (s : ℂ) (hs : r < s.re) : AnalyticAt ℂ V s :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul (hG s hs))
  have he (s : ℂ) (hs : 1 < s.re) : Z s = dedekindZeta K s := by
    simp only [Z, κ, hagree s hs, sub_add_cancel]
  have hmul (s : ℂ) (hs : s ≠ 1) : V s = (s-1)*Z s := by
    dsimp [V, Z]
    field_simp [sub_ne_zero.mpr hs]
    ring
  have hdZ (s : ℂ) (hs : r < s.re) (hs' : s ≠ 1) : DifferentiableAt ℂ Z s :=
    (hG s hs).differentiableAt.add
      ((differentiableAt_const κ).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hs'))
  have hpole : (fun x : ℝ ↦ Z (1+x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ)/x := by
    have ht : Tendsto (fun x : ℝ ↦ V (1+x)) (𝓝[>] 0) (𝓝 (V 1)) := by
      apply (hdV 1 hr).continuousAt.tendsto.comp
      exact (by simpa [Pi.add_def] using ((continuous_const.add Complex.continuous_ofReal).tendsto (0 : ℝ)) :
        Tendsto (fun x : ℝ ↦ (1 : ℂ)+x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
    have hxne : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ≠ 0 :=
      eventually_nhdsWithin_of_forall fun x hx ↦ ofReal_ne_zero.mpr (Set.mem_Ioi.mp hx).ne'
    apply (isBigO_mul_iff_isBigO_div hxne).mp
    apply (ht.isBigO_one ℂ).congr' _ EventuallyEq.rfl
    filter_upwards [hxne] with x hx
    rw [hmul _ (by simpa using hx)]
    simp
  have hnv (s : ℂ) (hs : 1 ≤ s.re) : V s ≠ 0 := by
    by_cases e : s = 1
    · subst s
      simpa [V, κ] using dedekindZeta_residue_ne_zero K
    rw [hmul s e]
    refine mul_ne_zero (sub_ne_zero.mpr e) ?_
    rcases hs.eq_or_lt with hb | hh
    · have es : s = 1 + I*s.im := by
        conv_lhs => rw [← re_add_im s, ← hb, ofReal_one, mul_comm]
      have ht : s.im ≠ 0 := by intro h; exact e (by simpa [h] using es)
      rw [es]
      apply boundary_nonvanishing Z s.im hpole
      · apply hdZ <;> simp [ht, hr]
      · exact (hdZ _ (by simpa [mul_re] using hr) (by simp [ht])).continuousAt
      · intro x hx
        have hh := dedekind_product_bound K (1+x) s.im (by linarith)
        push_cast at hh
        simpa only [he _ (by simp [hx] : 1 < (1 + (x : ℂ)).re),
          he _ (by simpa using hx : 1 < (1+(x : ℂ)+I*s.im).re),
          he _ (by simpa [mul_re] using hx : 1 < (1+(x : ℂ)+2*I*s.im).re)] using hh
    · rw [he s hh]
      exact dedekind_ne_zero K hh
  refine ⟨fun s ↦ -logDeriv V s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact (((hdV s (hr.trans_le hs)).deriv.continuousAt.div
      (hdV s (hr.trans_le hs)).continuousAt (hnv s hs)).neg).continuousWithinAt
  · have hn : s ≠ 1 := fun h ↦ by simp [h] at hs
    have hEq : V =ᶠ[𝓝 s] (fun w ↦ (w-1) * dedekindZeta K w) := by
      filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds hs)] with w hw
      rw [hmul w (fun e ↦ by simp [e] at hw), he w hw]
    have hDEq : Z =ᶠ[𝓝 s] dedekindZeta K := by
      filter_upwards [continuous_re.continuousAt.eventually (Ioi_mem_nhds hs)] with w hw using he w hw
    have hdiff := (hdZ s (hr.trans hs) hn).congr_of_eventuallyEq hDEq.symm
    have hl : logDeriv V s = logDeriv (fun w : ℂ ↦ (w-1) * dedekindZeta K w) s := by
      simp only [logDeriv_apply]
      exact congrArg₂ (· / ·) hEq.deriv_eq hEq.eq_of_nhds
    change -logDeriv V s = _
    rw [hl, logDeriv_mul (f := fun w : ℂ ↦ w-1) (g := dedekindZeta K) s
      (sub_ne_zero.mpr hn) (dedekind_ne_zero K hs) (differentiableAt_id.sub_const 1) hdiff]
    have hlin : logDeriv (fun w : ℂ ↦ w-1) s = 1/(s-1) := by
      exact congrArg (fun v : ℂ ↦ v / (s-1)) ((hasDerivAt_id s).sub_const 1).deriv
    rw [hlin]
    ring

end Elliott

namespace Elliott

open Ideal NumberField Filter
open scoped ArithmeticFunction.vonMangoldt Topology

def primePowerNorm (K : Type*) [Field K] [NumberField K] (u : PrimeIdeal K × ℕ) : ℕ :=
  absNorm u.1.val ^ (u.2+1)

def idealMangoldt (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑' u : {u : PrimeIdeal K × ℕ // primePowerNorm K u = n}, Real.log (absNorm u.val.1.val)

theorem idealMangoldt_nonneg (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    0 ≤ idealMangoldt K n := tsum_nonneg fun u ↦
  Real.log_nonneg (by exact_mod_cast (DedekindResidue.two_le_absNorm_of_prime (K := K)
    (𝔭 := u.val.1)).trans' (by decide : 1 ≤ 2))

private theorem primePowerNorm_minFac (K : Type*) [Field K] [NumberField K] (u : PrimeIdeal K × ℕ) :
    (primePowerNorm K u).minFac = absNorm (under ℤ u.1.val) := by
  have : u.1.val.IsPrime := u.1.property.1
  have : NeZero u.1.val := ⟨u.1.property.2⟩
  have hp := Nat.absNorm_under_prime u.1.val
  rw [primePowerNorm, Nat.pow_minFac (by omega),
    ← Ideal.pow_inertiaDeg (absNorm (under ℤ u.1.val)) u.1.val,
    hp.pow_minFac (u.1.val.inertiaDeg_pos ℤ).ne']

/-- Each prime-power coefficient for a degree-`d` field is at most
`d` times the ordinary von Mangoldt coefficient. -/
theorem idealMangoldt_le (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    idealMangoldt K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  classical
  let T := {u : PrimeIdeal K × ℕ // primePowerNorm K u = n}
  by_cases ht : Nonempty T
  swap
  · have : IsEmpty {u : PrimeIdeal K × ℕ // primePowerNorm K u = n} := not_nonempty_iff.mp ht
    rw [idealMangoldt, tsum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  let u₀ : T := Classical.choice ht
  let p := n.minFac
  let 𝔭 := Ideal.span {(p : ℤ)}
  have hp (u : T) : p = absNorm (under ℤ u.val.1.val) := by
    simpa only [u.property] using primePowerNorm_minFac K u.val
  have hp' : p.Prime := by
    have : u₀.val.1.val.IsPrime := u₀.val.1.property.1
    have : NeZero u₀.val.1.val := ⟨u₀.val.1.property.2⟩
    rw [hp u₀]
    exact Nat.absNorm_under_prime _
  have : Fact p.Prime := ⟨hp'⟩
  have : 𝔭.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let inc (u : T) : 𝔭.primesOver (𝓞 K) :=
    ⟨u.val.1.val, u.val.1.property.1, by
      change u.val.1.val.LiesOver (Ideal.span {(p : ℤ)})
      rw [hp u]
      infer_instance⟩
  have hi : Function.Injective inc := by
    rintro ⟨⟨P, i⟩, hi⟩ ⟨⟨Q,j⟩, hj⟩ e
    obtain rfl : P = Q := Subtype.ext (congrArg (fun J : 𝔭.primesOver (𝓞 K) ↦ J.val) e)
    have hpow : absNorm P.val ^ (i+1) = absNorm P.val ^ (j+1) := hi.trans hj.symm
    have := Nat.pow_right_injective (DedekindResidue.two_le_absNorm_of_prime (K := K) (𝔭 := P)) hpow
    congr 2
    omega
  have : Finite T := Finite.of_injective inc hi
  have hpw (u : T) : p ^ u.val.1.val.inertiaDeg ℤ = absNorm u.val.1.val := by
    have : u.val.1.val.IsPrime := u.val.1.property.1
    rw [hp u]
    exact Ideal.pow_inertiaDeg _ _
  have hv : ArithmeticFunction.vonMangoldt n = Real.log p := by
    have : u₀.val.1.val.IsPrime := u₀.val.1.property.1
    rw [← u₀.property, primePowerNorm, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ← hpw u₀, ArithmeticFunction.vonMangoldt_apply_pow (u₀.val.1.val.inertiaDeg_pos ℤ).ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp']
  let W (q : 𝔭.primesOver (𝓞 K)) : ℝ := ((q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
  have hsum : ∑' q, W q = (Module.finrank ℚ K : ℝ) * Real.log p := by
    rw [tsum_fintype]
    simp only [W, ← Finset.sum_mul, ← Nat.cast_sum, sum_ramification_inertia_eq_finrank,
      RingOfIntegers.rank]
  rw [hv, ← hsum]
  apply Summable.tsum_le_tsum_of_inj (ι := T) inc hi _ _ Summable.of_finite Summable.of_finite
  · intro q _
    dsimp [W]
    positivity
  · intro u
    change Real.log (absNorm u.val.1.val : ℝ) ≤
      ((u.val.1.val.ramificationIdx ℤ * u.val.1.val.inertiaDeg ℤ : ℕ) : ℝ) * Real.log p
    rw [← hpw u, Nat.cast_pow, Real.log_pow]
    have : u.val.1.val.IsPrime := u.val.1.property.1
    apply mul_le_mul_of_nonneg_right _ hlog
    exact_mod_cast Nat.le_mul_of_pos_left _ (u.val.1.val.ramificationIdx_pos ℤ)

end Elliott

namespace Elliott

open Complex Ideal NumberField

/-- Regrouping prime ideal powers by their integer norms gives the Dirichlet
series of the logarithmic derivative. -/
theorem idealMangoldt_series (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (idealMangoldt K n : ℂ)) s = -logDeriv (dedekindZeta K) s := by
  let weight (u : PrimeIdeal K × ℕ) : ℂ := log (absNorm u.1.val : ℂ) *
    (absNorm u.1.val : ℂ) ^ (-((u.2 + 1 : ℕ) : ℂ) * s)
  have hsum : HasSum weight (-logDeriv (dedekindZeta K) s) := by
    rw [DedekindResidue.neg_logDeriv_dedekindZeta_eq_tsum_prod K hs]
    exact (DedekindResidue.summable_primeIdeal_complex_log K s hs).hasSum
  have group := hsum.tsum_fiberwise (primePowerNorm K)
  rw [← group.tsum_eq]
  apply tsum_congr
  intro n
  have hterm : ∀ u : {u : PrimeIdeal K × ℕ // primePowerNorm K u = n},
      weight u.val = (Real.log (absNorm u.val.1.val) : ℂ) * (n : ℂ)^(-s) := by
    rintro ⟨u, hu⟩
    subst n
    dsimp only [weight, primePowerNorm]
    rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
    congr 2
    ring
  change LSeries.term _ s n = ∑' u : {u : PrimeIdeal K × ℕ // primePowerNorm K u = n}, weight u.val
  rw [show (fun u : {u : PrimeIdeal K × ℕ // primePowerNorm K u = n} ↦ weight u.val) =
      fun u ↦ (Real.log (absNorm u.val.1.val) : ℂ) * (n : ℂ)^(-s) from funext hterm,
    tsum_mul_right, ← ofReal_tsum]
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term, zero_cpow (neg_ne_zero.mpr (ne_zero_of_one_lt_re hs))]
  · simp [LSeries.term, hn, idealMangoldt, cpow_neg, div_eq_mul_inv]

end Elliott


namespace Elliott

open Filter NumberField
open scoped Topology

/-- The prime ideal theorem in its Chebyshev form. -/
theorem prime_ideal_chebyshev_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, idealMangoldt K j) / (n : ℝ))
      atTop (𝓝 1) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨G, hG, hg⟩ := dedekind_regular_part K
  obtain ⟨F, hF, hf⟩ := dedekind_logDeriv_extension_of_regularPart K (1-d⁻¹)
    (sub_lt_self _ (inv_pos.mpr hd)) G hG hg
  apply WienerIkeharaTheorem' (G := F) (f := idealMangoldt K) (idealMangoldt_nonneg K)
  · intro σ hσ
    have hb : Summable (nterm (fun j ↦ (ArithmeticFunction.vonMangoldt j : ℂ)) σ) := by
      simpa only [← nterm_eq_norm_term] using
        (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ hσ).norm
    apply (hb.mul_left d).of_nonneg_of_le
    · intro j
      simp only [nterm]
      split <;> positivity
    · intro j
      by_cases e : j = 0
      · simp [nterm, e]
      · simp only [nterm, if_neg e, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (idealMangoldt_nonneg K j), abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (idealMangoldt_le K j) (by positivity)
  · obtain ⟨C, hC⟩ := vonMangoldt_cheby
    refine ⟨d * C, fun n ↦ ?_⟩
    have hC' := hC n
    simp only [cumsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at hC'
    change (∑ j ∈ Finset.range n, ‖((idealMangoldt K j : ℝ) : ℂ)‖) ≤ d*C*n
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (idealMangoldt_nonneg K _)]
    calc
      _ ≤ ∑ j ∈ Finset.range n, d * ArithmeticFunction.vonMangoldt j := Finset.sum_le_sum fun j _ ↦ idealMangoldt_le K j
      _ = d * ∑ j ∈ Finset.range n, ArithmeticFunction.vonMangoldt j := (Finset.mul_sum ..).symm
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hC' hd.le
  · exact hF
  · intro s hs
    simpa only [idealMangoldt_series K hs, Complex.ofReal_one] using hf s hs

end Elliott

namespace Trunc981
open Filter Real Finset Asymptotics
open scoped Topology Chebyshev

theorem littleLog : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
  simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem count_of_theta (S : ℕ → Prop) [DecidablePred S] (c : ℝ)
    (ht : Tendsto (fun x : ℝ => (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter S, log p) / x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ => (((Nat.primesBelow ⌈x⌉₊).filter S).card:ℝ) * log x / x) atTop (𝓝 c) := by
  obtain ⟨K,hK⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  have hh := hK.2.bound
  have hk : Tendsto (fun x : ℝ => K / log x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_log_atTop
  have low := ht.sub littleLog
  have high := ht.add hk
  rw [sub_zero] at low
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    let U := (Nat.primesLE ⌊x⌋₊).filter S
    let V := (Nat.primesBelow ⌈x⌉₊).filter S
    have hsub : U ⊆ insert ⌊x⌋₊ V := by
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp h1
      rcases hle.eq_or_lt with rfl|hlt
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt.trans_le (Nat.floor_le_ceil x),hp'⟩,h2⟩)
    have hcard : (U.card:ℝ) ≤ (V.card:ℝ)+1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans (card_insert_le ..)
    have hsum : (∑ p ∈ U, log (p:ℝ)) ≤ U.card * log x := by
      calc
        _ ≤ ∑ _p ∈ U, log x := sum_le_sum fun p hp => by
          obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
          exact log_le_log (Nat.cast_pos.mpr hp'.pos) ((Nat.le_floor_iff (by linarith)).mp hle)
        _ = _ := by simp
    change (∑ p ∈ U, log (p:ℝ))/x - log x/x ≤ (V.card:ℝ)*log x/x
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hcard (log_nonneg hx.le)]) (by linarith)
  · filter_upwards [eventually_gt_atTop (1:ℝ),hh] with x hx hKx
    let P := Nat.primesLE ⌊x⌋₊
    let U := P.filter S
    let V := (Nat.primesBelow ⌈x⌉₊).filter S
    have hsub : V ⊆ U := by
      intro p hp
      obtain ⟨h,hS⟩ := mem_filter.mp hp
      obtain ⟨hlt,pp⟩ := Nat.mem_primesBelow.mp h
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by have := Nat.ceil_le_floor_add_one x;omega,pp⟩,hS⟩
    have gap : (U.card:ℝ)*log x - ∑ p ∈ U, log (p:ℝ) ≤
        (⌊x⌋₊.primeCounting:ℝ)*log x - Chebyshev.theta x := by
      have hs : (∑ p ∈ U, (log x - log (p:ℝ))) ≤ ∑ p ∈ P, (log x - log (p:ℝ)) := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
        intro p hp _
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
        exact sub_nonneg.mpr (log_le_log (Nat.cast_pos.mpr hp'.pos) ((Nat.le_floor_iff (by linarith)).mp hle))
      simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,P,Nat.primesLE_card_eq_primeCounting] at hs
      simpa [Chebyshev.theta_eq_sum_primesLE] using hs
    have lx := log_pos hx
    have xx : 0 < x := by linarith
    have hbig : (⌊x⌋₊.primeCounting:ℝ) - Chebyshev.theta x / log x ≤ K * (x / log x^2) := by
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_pos xx, abs_of_pos (div_pos xx (sq_pos_of_pos lx))] using hKx)
    have hd := mul_le_mul_of_nonneg_right hbig lx.le
    have eq1 : ((⌊x⌋₊.primeCounting:ℝ) - Chebyshev.theta x / log x)*log x =
        (⌊x⌋₊.primeCounting:ℝ)*log x - Chebyshev.theta x := by field_simp
    have eq2 : K * (x/log x^2)*log x = K/log x*x := by field_simp
    rw [eq1,eq2] at hd
    have hcard : (V.card:ℝ) ≤ U.card := by exact_mod_cast Finset.card_le_card hsub
    change (V.card:ℝ)*log x/x ≤ (∑ p ∈ U, log (p:ℝ))/x + K/log x
    apply (div_le_iff₀ xx).mpr
    rw [add_mul,div_mul_cancel₀ _ xx.ne']
    linarith [mul_le_mul_of_nonneg_right hcard lx.le]

end Trunc981

namespace Elliott

open Real Filter Finset Asymptotics NumberField
open scoped Topology

private theorem mean_real_of_nat (a : ℕ → ℝ) {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, a j) / n) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊+1), a j) / x) atTop (𝓝 c) := by
  have ht : Tendsto (fun x : ℝ ↦ ⌊x⌋₊+1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop
  have he : (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)+1) ~[atTop] id :=
    (isEquivalent_nat_floor (R := ℝ)).add_isLittleO (isLittleO_const_id_atTop 1)
  have hh := (isEquivalent_iff_tendsto_one (eventually_ne_atTop (0 : ℝ))).mp he
  have hm := (h.comp ht).mul hh
  rw [mul_one] at hm
  apply hm.congr fun x ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Pi.div_apply]
  field_simp

/-- Higher rational prime powers contribute zero in the normalized ideal count. -/
theorem prime_ideal_theta_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Nat.primesLE ⌊x⌋₊, idealMangoldt K p) / x) atTop (𝓝 1) := by
  let a := idealMangoldt K
  let d : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h := mean_real_of_nat a (prime_ideal_chebyshev_limit K)
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hs : Tendsto (fun x : ℝ ↦ d*C*(√x / x)) atTop (𝓝 0) := by
    have hr := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
    have he : (fun x : ℝ ↦ √x / x) =ᶠ[atTop] fun x ↦ x ^ (-(1/2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [sqrt_eq_rpow, show -(1/2 : ℝ) = 1/2 - 1 by ring, rpow_sub hx, rpow_one]
    simpa using (hr.congr' he.symm).const_mul (d*C)
  have low := h.sub hs
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low h
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    let n := ⌊x⌋₊
    have hsum := sum_filter_add_sum_filter_not (range (n+1)) Nat.Prime a
    have hbound : ∑ j ∈ (range (n+1)).filter (¬Nat.Prime ·), a j ≤ d * (Chebyshev.psi x - Chebyshev.theta x) := by
      have heg : ∑ j ∈ (range (n+1)).filter (¬Nat.Prime ·), ArithmeticFunction.vonMangoldt j =
          Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
        have ht := sum_filter_add_sum_filter_not (range (n+1)) Nat.Prime ArithmeticFunction.vonMangoldt
        have heq : ∑ p ∈ (range (n+1)).filter Nat.Prime, ArithmeticFunction.vonMangoldt p =
            ∑ p ∈ (range (n+1)).filter Nat.Prime, Real.log p :=
          sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2
        change _ = (∑ j ∈ range (n+1), ArithmeticFunction.vonMangoldt j) - _
        linarith only [ht, heq]
      rw [← heg, mul_sum]
      exact sum_le_sum fun j _ ↦ idealMangoldt_le K j
    have hb := hbound.trans (mul_le_mul_of_nonneg_left (hC x) hd)
    change (∑ j ∈ range (n+1), a j)/x - d*C*(√x/x) ≤ (∑ p ∈ Nat.primesLE n, a p)/x
    rw [Nat.primesLE_eq_filter_range]
    apply (le_div_iff₀ (by linarith : 0 < x)).mpr
    field_simp
    linarith only [hb, hsum]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    apply div_le_div_of_nonneg_right _ hx.le
    rw [Nat.primesLE_eq_filter_range]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun j _ _ ↦ idealMangoldt_nonneg K j

end Elliott

namespace Elliott

open Filter Finset Real NumberField
open scoped Classical Topology

/-- On the prime-number-theorem scale, the asymptotic count is determined by
the prime coefficients of the logarithmic derivative, up to finitely many exceptions. -/
theorem prime_density_of_coefficients (K : Type*) [Field K] [NumberField K]
    (S : ℕ → Prop)
    (hS : ∀ᶠ n in atTop, n.Prime → idealMangoldt K n =
      if S n then (Module.finrank ℚ K : ℝ) * log n else 0) :
    Tendsto (fun x ↦ primeCount S x * (log x / x)) atTop (𝓝 (1 / (Module.finrank ℚ K : ℝ))) := by
  let d : ℝ := Module.finrank ℚ K
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let b (n : ℕ) : ℝ := if n.Prime then idealMangoldt K n else 0
  let a (n : ℕ) : ℝ := if n.Prime ∧ S n then log n else 0
  have he : (fun n ↦ b n - d * a n) =ᶠ[atTop] 0 := by
    filter_upwards [hS] with n hn
    by_cases hp : n.Prime
    · by_cases h : S n <;> simp [a, b, hp, h, hn hp, d]
    · simp [a, b, hp]
  have ht0 : Tendsto (fun n ↦ b n - d * a n) atTop (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' he.symm
  have hce := ht0.cesaro
  have hmean := mean_real_of_nat (fun n ↦ b n - d * a n) (c := 0)
    (by simpa [div_eq_inv_mul] using hce)
  have ht := prime_ideal_theta_limit K
  have h₁ : Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊+1), b j) / x) atTop (𝓝 1) := by
    simpa only [b, ← sum_filter, Nat.primesLE_eq_filter_range] using ht
  have h₂ := (h₁.sub hmean).div_const d
  rw [sub_zero] at h₂
  have hθ : Tendsto (fun x : ℝ ↦ (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter S, log p) / x)
      atTop (𝓝 (1/d)) := by
    apply h₂.congr
    intro x
    simp only [sum_sub_distrib, ← mul_sum, Nat.primesLE_eq_filter_range, filter_filter, sum_filter, a]
    field_simp
    ring
  have hh := Trunc981.count_of_theta S (1/d) hθ
  simpa only [primeCount, mul_div_assoc] using hh

end Elliott

namespace Elliott

open Polynomial NumberField Finset

/-- The integral order generated by all the roots of the polynomial. -/
def rootOrder (K : Type*) [Field K] [NumberField K] (f : ℤ[X]) : Subalgebra ℤ (𝓞 K) :=
  Algebra.adjoin ℤ {y : 𝓞 K | aeval y f = 0}

theorem exists_mul_mem_rootOrder (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))] (x : K) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ y : 𝓞 K, y ∈ rootOrder K f ∧ (d : K)*x = y := by
  let g := f.map (Int.castRingHom ℚ)
  have htop : x ∈ Algebra.adjoin ℚ (g.rootSet K) := by
    rw [IsSplittingField.adjoin_rootSet K g]
    exact Algebra.mem_top
  induction htop using Algebra.adjoin_induction with
  | mem x hx =>
    have he : aeval x f = 0 := by
      simpa only [g, ← algebraMap_int_eq, aeval_map_algebraMap] using (mem_rootSet'.mp hx).2
    let y : 𝓞 K := ⟨x, f, hm, he⟩
    have hy : aeval y f = 0 := (aeval_algebraMap_eq_zero_iff K y f).mp he
    exact ⟨1, one_ne_zero, y, Algebra.subset_adjoin hy, by rw [Int.cast_one, one_mul]; rfl⟩
  | algebraMap q =>
    refine ⟨q.den, by exact_mod_cast q.den_nz, q.num, (rootOrder K f).intCast_mem q.num, ?_⟩
    simp only [Int.cast_natCast, map_intCast]
    rw [← map_natCast (algebraMap ℚ K) q.den, ← map_mul, ← map_intCast (algebraMap ℚ K)]
    congr 1
    have h := Rat.num_div_den q
    field_simp at h
    linarith
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, a, ha, hda⟩ := hx
    obtain ⟨e, he, b, hb, heb⟩ := hy
    refine ⟨d*e, mul_ne_zero hd he, e*a + d*b,
      add_mem (mul_mem ((rootOrder K f).intCast_mem _) ha)
        (mul_mem ((rootOrder K f).intCast_mem _) hb), ?_⟩
    change ((d*e : ℤ) : K) * _ = algebraMap (𝓞 K) K _
    simp only [Int.cast_mul, map_add, map_mul, map_intCast]
    simp only [RingOfIntegers.coe_eq_algebraMap] at hda heb
    rw [← hda, ← heb]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨d, hd, a, ha, hda⟩ := hx
    obtain ⟨e, he, b, hb, heb⟩ := hy
    refine ⟨d*e, mul_ne_zero hd he, a*b, mul_mem ha hb, ?_⟩
    change ((d*e : ℤ) : K) * _ = algebraMap (𝓞 K) K _
    simp only [Int.cast_mul, map_mul]
    simp only [RingOfIntegers.coe_eq_algebraMap] at hda heb
    rw [← hda, ← heb]
    ring

theorem rootOrder_denominator (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))] :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ y : 𝓞 K, D*y ∈ rootOrder K f := by
  classical
  let b := RingOfIntegers.basis K
  choose d hd a ha he using fun i ↦ exists_mul_mem_rootOrder K f hm (b i : K)
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hd i), fun y ↦ ?_⟩
  have hb (i) : ((∏ j, d j : ℤ) : 𝓞 K)*b i ∈ rootOrder K f := by
    obtain ⟨e, he'⟩ := dvd_prod_of_mem d (mem_univ i)
    rw [he', Int.cast_mul, mul_right_comm]
    have hbi : (d i : 𝓞 K)*b i = a i := RingOfIntegers.ext (by simpa using he i)
    rw [hbi]
    exact mul_mem (ha i) ((rootOrder K f).intCast_mem _)
  rw [← b.sum_repr y, Finset.mul_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def, mul_left_comm]
  exact mul_mem ((rootOrder K f).algebraMap_mem _) (hb i)

/-- In characteristic zero all roots in the splitting field are algebraic integers. -/
theorem splits_integers (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))] :
    (f.map (Int.castRingHom (𝓞 K))).Splits := by
  let i := algebraMap (𝓞 K) K
  have he : (f.map (Int.castRingHom (𝓞 K))).map i = f.map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    exact congrArg (fun h ↦ f.map h) (Subsingleton.elim _ _)
  have hq : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K) = f.map (Int.castRingHom K) := by
    rw [Polynomial.map_map]
    exact congrArg (fun h ↦ f.map h) (Subsingleton.elim _ _)
  apply Splits.of_splits_map_of_injective (i := i) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  · rw [he, ← hq]
    exact IsSplittingField.splits K _
  · rw [he]
    intro x hx
    have heval : aeval x f = 0 := by
      simpa only [aeval_def, algebraMap_int_eq, ← eval_map] using (isRoot_of_mem_roots hx).eq_zero
    exact ⟨⟨x, f, hm, heval⟩, rfl⟩

end Elliott

namespace Elliott

open Polynomial NumberField Ideal

private theorem map_int_map {R S : Type*} [Ring R] [Ring S] (f : ℤ[X]) (i : R →+* S) :
    (f.map (Int.castRingHom R)).map i = f.map (Int.castRingHom S) := by
  rw [Polynomial.map_map]
  congr 1
  exact Subsingleton.elim _ _

theorem splits_mod_iff_surjective (K F : Type*) [Field K] [NumberField K] [Field F]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    (p : ℕ) [Fact p.Prime] (i : ZMod p →+* F) (φ : 𝓞 K →+* F) (hφ : Function.Surjective φ)
    (D : ℤ) (hD : (D : ZMod p) ≠ 0) (hc : ∀ y : 𝓞 K, D*y ∈ rootOrder K f) :
    (f.map (Int.castRingHom (ZMod p))).Splits ↔ Function.Surjective i := by
  constructor
  · intro hs
    have hA (y : 𝓞 K) (hy : y ∈ rootOrder K f) : φ y ∈ i.range := by
      induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        have hy' : (f.map (Int.castRingHom (𝓞 K))).IsRoot y := by
          change aeval y f = 0 at hy
          simpa only [Polynomial.IsRoot.def, eval_map, aeval_def, algebraMap_int_eq] using hy
        apply hs.mem_range_of_isRoot (hm.map _).ne_zero
        rw [map_int_map]
        simpa only [map_int_map] using hy'.map (f := φ)
      | algebraMap z => exact ⟨(z : ZMod p), by simp⟩
      | add x y _ _ hx hy => rw [map_add]; exact i.range.add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact i.range.mul_mem hx hy
    intro w
    obtain ⟨y, rfl⟩ := hφ w
    obtain ⟨v, hv⟩ := hA _ (hc y)
    have he : i v = (D : F) * φ y := by simpa using hv
    have hn : (D : F) ≠ 0 := by simpa using ((_root_.map_ne_zero i).mpr hD)
    refine ⟨v / (D : ZMod p), ?_⟩
    rw [map_div₀, map_intCast, he, mul_div_cancel_left₀ _ hn]
  · intro hs
    apply Splits.of_splits_map_of_injective i.injective _ (fun x _ ↦ hs x)
    rw [map_int_map, ← map_int_map f φ]
    exact (splits_integers K f hm).map φ

/-- A complete splitting test in terms of prime ideal norms. The excluded primes
are precisely those for which this choice of denominator may vanish. -/
theorem splits_mod_iff_absNorm (K : Type*) [Field K] [NumberField K]
    (f : ℤ[X]) (hm : f.Monic) [IsSplittingField ℚ K (f.map (Int.castRingHom ℚ))]
    (p : ℕ) [hp : Fact p.Prime] (P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K))
    (D : ℤ) (hD : (D : ZMod p) ≠ 0) (hc : ∀ y : 𝓞 K, D*y ∈ rootOrder K f) :
    (f.map (Int.castRingHom (ZMod p))).Splits ↔ P.val.absNorm = p := by
  have hP : P.val ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp
    ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.out.ne_zero)
  have : P.val.IsMaximal := P.property.1.isMaximal hP
  let F := (𝓞 K) ⧸ P.val
  let : Field F := Ideal.Quotient.field P.val
  have : CharP F p := ringChar.of_eq (by
    rw [Ideal.ringChar_quot, ← P.property.2.over]
    simp)
  let i : ZMod p →+* F := ZMod.castHom (by simp) F
  rw [splits_mod_iff_surjective K F f hm p i (Ideal.Quotient.mk P.val)
    Ideal.Quotient.mk_surjective D hD hc]
  have he : Nat.card F = P.val.absNorm := rfl
  have : Finite F := Nat.finite_of_card_ne_zero (he ▸ (Ideal.absNorm_eq_zero_iff.not.mpr hP))
  let : Fintype F := Fintype.ofFinite F
  rw [← he, Nat.card_eq_fintype_card]
  constructor
  · intro hi
    simpa only [ZMod.card] using (Fintype.card_of_bijective (f := i) ⟨i.injective, hi⟩).symm
  · intro heq
    exact ((Fintype.bijective_iff_injective_and_card i).mpr ⟨i.injective, (ZMod.card p).trans heq.symm⟩).2

end Elliott

namespace Elliott

open NumberField Ideal Filter Polynomial
open scoped Topology Classical

private theorem idealMangoldt_prime_of_splitting (K : Type*) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) (S : Prop)
    (hS : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), S ↔ absNorm P.val = p)
    (hu : ∀ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1) :
    idealMangoldt K p = if S then (Module.finrank ℚ K : ℝ)*Real.log p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let B := (Ideal.span {(p : ℤ)}).primesOver (𝓞 K)
  let T := {u : PrimeIdeal K × ℕ // primePowerNorm K u = p}
  have hN (u : T) : absNorm u.val.1.val = p ∧ u.val.2+1 = 1 := hp.pow_eq_iff.mp u.property
  let inc (u : T) : B :=
    ⟨u.val.1.val, u.val.1.property.1, by
      have h := primePowerNorm_minFac K u.val
      rw [u.property, hp.minFac_eq] at h
      exact (congrArg (fun m : ℕ ↦ u.val.1.val.LiesOver (Ideal.span {(m : ℤ)})) h).mpr
        (Int.liesOver_span_absNorm u.val.1.val)⟩
  have hn (P : B) : P.val ≠ ⊥ :=
    Ideal.absNorm_eq_zero_iff.not.mp ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
  by_cases hs : S
  · let e : T ≃ B := {
      toFun := inc
      invFun := fun P ↦ ⟨(⟨P.val, P.property.1, hn P⟩, 0), by
        change absNorm P.val ^ (0+1) = p
        simpa using (hS P).mp hs⟩
      left_inv := fun u ↦ by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · exact (Nat.add_right_cancel ((hN u).2 : u.val.2+1 = 0+1)).symm
      right_inv := fun _ ↦ rfl }
    have hcard : Nat.card B = Module.finrank ℚ K := by
      let : Fintype B := inferInstanceAs (Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)))
      have h := sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 K)
      have hf (P : B) : P.val.inertiaDeg ℤ = 1 :=
        (hp.pow_eq_iff.mp ((Ideal.pow_inertiaDeg p P.val).trans ((hS P).mp hs))).2
      simpa only [hu, hf, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        RingOfIntegers.rank, Nat.card_eq_fintype_card] using h
    rw [if_pos hs, idealMangoldt]
    change (∑' u : T, Real.log (absNorm u.val.1.val)) = _
    simp only [(hN _).1, tsum_const, nsmul_eq_mul, Nat.card_congr e, hcard]
  · have : IsEmpty T := ⟨fun u ↦ hs ((hS (inc u)).mpr (hN u).1)⟩
    rw [if_neg hs]
    exact tsum_empty (f := fun u : T ↦ Real.log (absNorm u.val.1.val))

/-- Natural density of primes at which a monic integral polynomial splits completely. -/
theorem polynomialSplittingDensity_proved : polynomialSplittingDensity := by
  intro f hm
  let g := f.map (Int.castRingHom ℚ)
  let K := g.SplittingField
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have transfer {a b : Algebra ℚ K} (h : @IsSplittingField ℚ K _ _ a g) :
      @IsSplittingField ℚ K _ _ b g := (Subsingleton.elim a b) ▸ h
  have hspl : @IsSplittingField ℚ K _ _ (DivisionRing.toRatAlgebra) g :=
    transfer (IsSplittingField.splittingField g)
  obtain ⟨D, hD, hc⟩ := rootOrder_denominator K f hm
  apply prime_density_of_coefficients K
  filter_upwards [eventually_gt_atTop (max D.natAbs (discr K).natAbs)] with p hb
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  have hnd (z : ℤ) (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := by
    intro hdiv
    exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv))
  have hDp : (D : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hnd D hD (lt_of_le_of_lt (le_max_left ..) hb)
  have hdisc := hnd _ (discr_ne_zero K) (lt_of_le_of_lt (le_max_right ..) hb)
  apply idealMangoldt_prime_of_splitting K p hp
  · exact fun P ↦ splits_mod_iff_absNorm K f hm p P D hDp hc
  · intro P
    have hn : P.val ≠ ⊥ :=
      Ideal.absNorm_eq_zero_iff.not.mp ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
    have : Algebra.IsUnramifiedAt ℤ P.val :=
      (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp hdisc
        P.val (P.property.1.isMaximal hn) P.property.2
    exact Ideal.ramificationIdx_eq_one _ _

end Elliott

theorem e980_sol_h1 : OMA.R_Erdos980_erdos_980_R1.H1 :=
  Elliott.erdos980_of_polynomialSplittingDensity Elliott.polynomialSplittingDensity_proved
end
end
end
end
end OMAWrap_H1

theorem OMA.solution : type_of% @Erdos980.erdos_980 :=
  OMA.R_Erdos980_erdos_980_R1.main e980_sol_h1 e980_sol_h2
