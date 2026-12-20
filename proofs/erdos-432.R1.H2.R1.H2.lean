import OMAReductions.R_erdos_432_R1_H2_R1

-- Step erdos-432.R1.H2.R1.H2: hypothesis H2 of reduction erdos-432.R1.H2.R1
-- Credit: @poyih

namespace Erdos432R1H2R1H2

open Filter Finset

private lemma card_filter_dvd_le
    {C : Finset ℕ} {d y k p : ℕ}
    (hd : 4 ≤ d) (hy : 2 ≤ y) (hp : y ^ 3 < p)
    (hbound : ∀ z ∈ C, 0 < z + k ∧ z + k ≤ y ^ d) :
    (C.filter (fun z => p ∣ z + k)).card ≤ y ^ (d - 3) := by
  have hy3_pos : 0 < y ^ 3 := Nat.one_le_pow 3 y (by omega)
  have hmaps : Set.MapsTo (fun z => (z + k) / p)
      ((C.filter (fun z => p ∣ z + k) : Finset ℕ) : Set ℕ)
      ((Finset.Icc 1 (y ^ (d - 3)) : Finset ℕ) : Set ℕ) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter] at hz
    rcases hz with ⟨hzC, hdiv⟩
    obtain ⟨hpos, hle⟩ := hbound z hzC
    have hp_pos : 0 < p := lt_trans hy3_pos hp
    have hmul_eq : p * ((z + k) / p) = z + k := Nat.mul_div_cancel' hdiv
    have hq_pos : 0 < (z + k) / p := Nat.div_pos (Nat.le_of_dvd hpos hdiv) hp_pos
    have hq_le : (z + k) / p ≤ y ^ (d - 3) := by
      apply Nat.le_of_mul_le_mul_left _ hy3_pos
      calc
        y ^ 3 * ((z + k) / p) ≤ p * ((z + k) / p) := Nat.mul_le_mul hp.le (Nat.le_refl _)
        _ = z + k := hmul_eq
        _ ≤ y ^ d := hle
        _ = y ^ (3 + (d - 3)) := by congr 1; omega
        _ = y ^ 3 * y ^ (d - 3) := Nat.pow_add y 3 (d - 3)
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨hq_pos, hq_le⟩
  have hinj : ((C.filter (fun z => p ∣ z + k) : Finset ℕ) : Set ℕ).InjOn
      (fun z => (z + k) / p) := by
    intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter] at hz₁ hz₂
    have h1 : z₁ + k = p * ((z₁ + k) / p) := (Nat.mul_div_cancel' hz₁.2).symm
    have h2 : z₂ + k = p * ((z₂ + k) / p) := (Nat.mul_div_cancel' hz₂.2).symm
    have heq' : (z₁ + k) / p = (z₂ + k) / p := heq
    rw [heq', ← h2] at h1
    omega
  calc
    (C.filter (fun z => p ∣ z + k)).card ≤ (Finset.Icc 1 (y ^ (d - 3))).card :=
      Finset.card_le_card_of_injOn _ hmaps hinj
    _ = y ^ (d - 3) := by
      rw [Nat.card_Icc]
      omega

private lemma card_primeFactors_le
    {n d y : ℕ}
    (hy : 2 ≤ y) (hpos : 0 < n) (hle : n ≤ y ^ d)
    (hbig : ∀ p : ℕ, p.Prime → p ∣ n → y ^ 3 < p) :
    n.primeFactors.card ≤ d := by
  have h1 : y ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact le_trans (Nat.le_self_pow (by decide : 3 ≠ 0) y) (hbig p hp.1 hp.2.1).le
  have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd n)
  have hpow : y ^ n.primeFactors.card ≤ y ^ d := le_trans h1 (le_trans h2 hle)
  by_contra h
  exact Nat.not_lt_of_ge hpow (Nat.pow_lt_pow_right (by omega : 1 < y) (Nat.lt_of_not_ge h))

private theorem h2_proof : OMA.R_erdos_432_R1_H2_R1.H2 := by
  unfold OMA.R_erdos_432_R1_H2_R1.H2
  intro H _hH d hd
  rw [Filter.eventually_atTop]
  refine ⟨max 2 (max (H.sup id + 1) (1 + H.card * H.card * d)), ?_⟩
  intro y hy C hC hrough
  have hy2 : 2 ≤ y := by omega
  have hM_lt : H.sup id < y := by omega
  have hy_bound : 1 + H.card * H.card * d ≤ y := by omega
  have hC_card : y ^ (d - 1) ≤ C.card := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < y)
    calc
      y ^ (d - 1) * y = y ^ (d - 1 + 1) := (Nat.pow_succ y (d - 1)).symm
      _ = y ^ d := by congr 1; omega
      _ ≤ C.card * y := hC
  have hwithin : ∀ x ∈ C, ∀ h ∈ H, ∀ k ∈ H, h ≠ k → Nat.Coprime (x + h) (x + k) := by
    intro x hx h hh k hk hne
    apply Nat.coprime_of_dvd
    intro p hp hph hpk
    have hp_gt : y ^ 3 < p := ((hrough x hx).2 h hh).2 p hp hph
    have hy_le : y ≤ y ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) y
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ∣ k - h := by
        have : k - h = (x + k) - (x + h) := by omega
        rw [this]
        exact Nat.dvd_sub hpk hph
      have hle : p ≤ k - h := Nat.le_of_dvd (by omega) hdvd
      have hk_le : k ≤ H.sup id := Finset.le_sup (f := id) hk
      omega
    · have hdvd : p ∣ h - k := by
        have : h - k = (x + h) - (x + k) := by omega
        rw [this]
        exact Nat.dvd_sub hph hpk
      have hle : p ≤ h - k := Nat.le_of_dvd (by omega) hdvd
      have hh_le : h ≤ H.sup id := Finset.le_sup (f := id) hh
      omega
  let badOf (x : ℕ) : Finset ℕ :=
    H.biUnion fun h =>
      (x + h).primeFactors.biUnion fun p =>
        H.biUnion fun k => C.filter (fun z => p ∣ z + k)
  let badRow (x : ℕ) : Finset ℕ := insert x (badOf x)
  have hcross : ∀ x ∈ C, ∀ z ∈ C, z ∉ badRow x → ∀ h ∈ H, ∀ k ∈ H,
      Nat.Coprime (x + h) (z + k) := by
    intro x hx z hz hnot h hh k hk
    apply Nat.coprime_of_dvd
    intro p hp hpx hpz
    apply hnot
    refine Finset.mem_insert_of_mem ?_
    refine Finset.mem_biUnion.mpr ⟨h, hh, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨p, ?_, ?_⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpx, by have := (hrough x hx).1; omega⟩
    · refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
      exact Finset.mem_filter.mpr ⟨hz, hpz⟩
  have hbad_card : ∀ x ∈ C, (badRow x).card ≤ 1 + H.card * H.card * d * y ^ (d - 3) := by
    intro x hx
    have hinner : ∀ h ∈ H,
        ((x + h).primeFactors.biUnion fun p =>
          H.biUnion fun k => C.filter (fun z => p ∣ z + k)).card ≤
        d * (H.card * y ^ (d - 3)) := by
      intro h hh
      obtain ⟨hx_gt, hxh_all⟩ := hrough x hx
      obtain ⟨hxh_le, hxh_big⟩ := hxh_all h hh
      have hpf_le : (x + h).primeFactors.card ≤ d :=
        card_primeFactors_le hy2 (by omega) hxh_le hxh_big
      have hper_p : ∀ p ∈ (x + h).primeFactors,
          (H.biUnion fun k => C.filter (fun z => p ∣ z + k)).card ≤ H.card * y ^ (d - 3) := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hp_gt : y ^ 3 < p := hxh_big p hp.1 hp.2.1
        apply Finset.card_biUnion_le_card_mul
        intro k hk
        exact card_filter_dvd_le hd hy2 hp_gt fun z hz => by
          obtain ⟨hz_gt, hzk_all⟩ := hrough z hz
          exact ⟨by omega, (hzk_all k hk).1⟩
      calc
        ((x + h).primeFactors.biUnion fun p =>
          H.biUnion fun k => C.filter (fun z => p ∣ z + k)).card
            ≤ (x + h).primeFactors.card * (H.card * y ^ (d - 3)) :=
              Finset.card_biUnion_le_card_mul _ _ _ hper_p
        _ ≤ d * (H.card * y ^ (d - 3)) := Nat.mul_le_mul hpf_le (Nat.le_refl _)
    have hbadOf_le : (badOf x).card ≤ H.card * (d * (H.card * y ^ (d - 3))) :=
      Finset.card_biUnion_le_card_mul H _ _ hinner
    calc
      (badRow x).card ≤ (badOf x).card + 1 := Finset.card_insert_le x (badOf x)
      _ ≤ H.card * (d * (H.card * y ^ (d - 3))) + 1 := Nat.add_le_add hbadOf_le (Nat.le_refl 1)
      _ = 1 + H.card * H.card * d * y ^ (d - 3) := by ring
  have hbuild : ∀ t : ℕ, t ≤ y →
      ∃ U : Finset ℕ, U ⊆ C ∧ U.card = t ∧
        ∀ x ∈ U, ∀ h ∈ H, ∀ z ∈ U, ∀ k ∈ H,
          x ≠ z ∨ h ≠ k → Nat.Coprime (x + h) (z + k) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset C, rfl, by simp⟩
    | succ t ih =>
      intro ht
      obtain ⟨U, hUC, hUcard, hUpair⟩ := ih (by omega)
      let F : Finset ℕ := U.biUnion badRow
      have hstep : 1 + H.card * H.card * d * y ^ (d - 3) ≤ y * y ^ (d - 3) := by
        have hy3 : 1 ≤ y ^ (d - 3) := Nat.one_le_pow (d - 3) y (by omega)
        calc
          1 + H.card * H.card * d * y ^ (d - 3)
              ≤ y ^ (d - 3) + H.card * H.card * d * y ^ (d - 3) :=
                Nat.add_le_add hy3 (Nat.le_refl _)
          _ = (1 + H.card * H.card * d) * y ^ (d - 3) := by
                rw [Nat.add_mul, Nat.one_mul]
          _ ≤ y * y ^ (d - 3) := Nat.mul_le_mul hy_bound (Nat.le_refl _)
      have hpow_eq : y * (y * y ^ (d - 3)) = y ^ (d - 1) := by
        rw [← Nat.pow_succ', ← Nat.pow_succ']
        congr 1
        omega
      have hF_lt : F.card < C.card := by
        have h1 : F.card ≤ U.card * (1 + H.card * H.card * d * y ^ (d - 3)) :=
          Finset.card_biUnion_le_card_mul U badRow _ (fun x hx => hbad_card x (hUC hx))
        have h2 : U.card * (1 + H.card * H.card * d * y ^ (d - 3)) ≤
            U.card * (y * y ^ (d - 3)) := Nat.mul_le_mul (Nat.le_refl _) hstep
        have h3 : U.card * (y * y ^ (d - 3)) < y * (y * y ^ (d - 3)) :=
          Nat.mul_lt_mul_of_pos_right (by omega : U.card < y)
            (Nat.mul_pos (by omega : 0 < y) (Nat.one_le_pow (d - 3) y (by omega)))
        omega
      obtain ⟨z, hzC, hzF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
      have hzU : z ∉ U := fun hmem =>
        hzF (Finset.mem_biUnion.mpr ⟨z, hmem, Finset.mem_insert_self z _⟩)
      refine ⟨insert z U, Finset.insert_subset_iff.mpr ⟨hzC, hUC⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hzU, hUcard]
      · intro a ha h hh b hb k hk diff
        rcases Finset.mem_insert.mp ha with haz | haU <;>
          rcases Finset.mem_insert.mp hb with hbz | hbU
        · rw [haz, hbz] at diff ⊢
          exact hwithin z hzC h hh k hk (diff.resolve_left (fun hzz => hzz rfl))
        · rw [haz]
          exact (hcross b (hUC hbU) z hzC
            (fun hbad => hzF (Finset.mem_biUnion.mpr ⟨b, hbU, hbad⟩)) k hk h hh).symm
        · rw [hbz]
          exact hcross a (hUC haU) z hzC
            (fun hbad => hzF (Finset.mem_biUnion.mpr ⟨a, haU, hbad⟩)) h hh k hk
        · exact hUpair a haU h hh b hbU k hk diff
  obtain ⟨U, hUC, hUcard, hUpair⟩ := hbuild y (Nat.le_refl y)
  exact ⟨U, hUC, hUcard.ge, hUpair⟩

end Erdos432R1H2R1H2

theorem OMA.solution : OMA.R_erdos_432_R1_H2_R1.H2 :=
  Erdos432R1H2R1H2.h2_proof
