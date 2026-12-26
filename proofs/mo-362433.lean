import OMAStatements.S_mo_362433
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_362433

open OMA.S_mo_362433 Finset

private lemma card_field_ge_two (K : Type) [Field K] [Fintype K] :
    2 ≤ Fintype.card K := by
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have : 1 < Fintype.card K := Fintype.one_lt_card_iff.mpr ⟨0, 1, h01⟩
  omega

private lemma sum_eq_linear {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (u v : K) (hu : u ≠ 0) :
    (∑ y : K, if u * y + v = 0 then (1 : ℕ) else 0) = 1 := by
  rw [Finset.sum_eq_single (-v / u)]
  · have : u * (-v / u) + v = 0 := by
      rw [mul_div_cancel₀ _ hu, neg_add_cancel]
    rw [if_pos this]
  · intro y _ hy
    rw [if_neg]
    intro h
    apply hy
    have h1 : u * y = -v := eq_neg_of_add_eq_zero_left h
    rw [← h1, mul_div_cancel_left₀ _ hu]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma fiber_mem_five {K : Type} [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) (z : Fin m → K) :
    let q := Fintype.card K
    fiber G z = 0 ∨ fiber G z = q - 1 ∨ fiber G z = q ∨
      fiber G z = 2 * q - 1 ∨ fiber G z = q * q := by
  classical
  intro q
  have hq2 : 2 ≤ q := card_field_ge_two K
  set a := coeff G z false false
  set b := coeff G z true false
  set c := coeff G z false true
  set d := coeff G z true true
  have hfib : fiber G z = ∑ x : K, ∑ y : K, if (a * x + b) * y + (c * x + d) = 0 then 1 else 0 := by
    unfold fiber psi
    rfl
  rw [hfib]
  by_cases ha : a = 0
  · simp only [ha]
    simp only [zero_mul, zero_add]
    by_cases hb : b = 0
    · simp only [hb]
      simp only [zero_mul, zero_add]
      by_cases hc : c = 0
      · simp only [hc]
        simp only [zero_mul, zero_add]
        by_cases hd : d = 0
        · simp only [hd]
          right; right; right; right
          simp [q]
        · left
          simp [hd]
      · right; right; left
        have hinner : ∀ x : K,
            (∑ _y : K, if c * x + d = 0 then (1 : ℕ) else 0) =
              if c * x + d = 0 then q else 0 := by
          intro x
          split_ifs <;> simp [q]
        simp_rw [hinner]
        rw [Finset.sum_eq_single (-d / c)]
        · have : c * (-d / c) + d = 0 := by
            rw [mul_div_cancel₀ _ hc, neg_add_cancel]
          rw [if_pos this]
        · intro x _ hx
          rw [if_neg]
          intro h
          apply hx
          have h1 : c * x = -d := eq_neg_of_add_eq_zero_left h
          rw [← h1, mul_div_cancel_left₀ _ hc]
        · intro h
          exact absurd (Finset.mem_univ _) h
    · right; right; left
      have hinner : ∀ x : K,
          (∑ y : K, if b * y + (c * x + d) = 0 then (1 : ℕ) else 0) = 1 :=
        fun x => sum_eq_linear b (c * x + d) hb
      simp_rw [hinner]
      simp [q]
  · set x₀ : K := -b / a
    have hx0 : a * x₀ + b = 0 := by
      simp only [x₀]
      rw [mul_div_cancel₀ _ ha, neg_add_cancel]
    have hne : ∀ x : K, x ≠ x₀ → a * x + b ≠ 0 := by
      intro x hx h0
      apply hx
      have h1 : a * x = -b := eq_neg_of_add_eq_zero_left h0
      simp only [x₀, ← h1, mul_div_cancel_left₀ _ ha]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have herase : ∑ x ∈ Finset.univ.erase x₀,
        ∑ y : K, (if (a * x + b) * y + (c * x + d) = 0 then (1 : ℕ) else 0) = q - 1 := by
      have h1 : ∀ x ∈ Finset.univ.erase x₀,
          (∑ y : K, if (a * x + b) * y + (c * x + d) = 0 then (1 : ℕ) else 0) = 1 := by
        intro x hx
        exact sum_eq_linear (a * x + b) (c * x + d) (hne x (Finset.mem_erase.mp hx).1)
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
      simp [q]
    rw [herase, hx0]
    simp only [zero_mul, zero_add]
    by_cases hcx : c * x₀ + d = 0
    · right; right; right; left
      rw [if_pos hcx]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      change q + (q - 1) = 2 * q - 1
      omega
    · right; left
      rw [if_neg hcx]
      simp

private lemma moment_eq_sum_hist {K : Type} [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) (j : ℕ) (hj : 1 ≤ j) :
    let q := Fintype.card K
    moment K G j =
      (hist K G (q - 1) : ℤ) * ((q - 1 : ℕ) : ℤ) ^ j +
      (hist K G q : ℤ) * (q : ℤ) ^ j +
      (hist K G (2 * q - 1) : ℤ) * ((2 * q - 1 : ℕ) : ℤ) ^ j +
      (hist K G (q * q) : ℤ) * ((q * q : ℕ) : ℤ) ^ j := by
  classical
  intro q
  have hq2 : 2 ≤ q := card_field_ge_two K
  have h1 : q - 1 < q := by omega
  have h2 : q < 2 * q - 1 := by omega
  have h3 : 2 * q - 1 < q * q := by have : 2 * q ≤ q * q := (by nlinarith); omega
  let vals : Finset ℕ := {0, q - 1, q, 2 * q - 1, q * q}
  have hmaps : ∀ z ∈ (Finset.univ : Finset (Fin m → K)), fiber G z ∈ vals := by
    intro z _
    rcases fiber_mem_five G z with h | h | h | h | h <;> simp [vals, q, h]
  unfold moment
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ t : ℕ,
      (∑ z ∈ (Finset.univ : Finset (Fin m → K)).filter (fun z => fiber G z = t), (fiber G z : ℤ) ^ j) =
        (hist K G t : ℤ) * (t : ℤ) ^ j := by
    intro t
    have hcongr : ∑ z ∈ (Finset.univ : Finset (Fin m → K)).filter (fun z => fiber G z = t), (fiber G z : ℤ) ^ j =
        ∑ _z ∈ (Finset.univ : Finset (Fin m → K)).filter (fun z => fiber G z = t), (t : ℤ) ^ j := by
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hsum_eq : (∑ t ∈ vals, ∑ z ∈ (Finset.univ : Finset (Fin m → K)).filter (fun z => fiber G z = t), (fiber G z : ℤ) ^ j) =
      ∑ t ∈ vals, (hist K G t : ℤ) * (t : ℤ) ^ j :=
    Finset.sum_congr rfl fun t _ => hterm t
  rw [hsum_eq]
  have hne01 : (0 : ℕ) ≠ q - 1 := by omega
  have hne02 : (0 : ℕ) ≠ q := by omega
  have hne03 : (0 : ℕ) ≠ 2 * q - 1 := by omega
  have hne04 : (0 : ℕ) ≠ q * q := by omega
  have hne12 : q - 1 ≠ q := by omega
  have hne13 : q - 1 ≠ 2 * q - 1 := by omega
  have hne14 : q - 1 ≠ q * q := by omega
  have hne23 : q ≠ 2 * q - 1 := by omega
  have hne24 : q ≠ q * q := by omega
  have hne34 : 2 * q - 1 ≠ q * q := by omega
  simp [vals, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34,
    add_assoc]
  right; omega

private lemma sum_hist_five {K : Type} [Field K] [Fintype K] {v m : ℕ}
    (G : Graph v m) :
    let q := Fintype.card K
    hist K G 0 + hist K G (q - 1) + hist K G q + hist K G (2 * q - 1) + hist K G (q * q) =
      Fintype.card (Fin m → K) := by
  classical
  intro q
  have hq2 : 2 ≤ q := card_field_ge_two K
  have h3 : 2 * q - 1 < q * q := by have : 2 * q ≤ q * q := (by nlinarith); omega
  let vals : Finset ℕ := {0, q - 1, q, 2 * q - 1, q * q}
  have hmaps : ∀ z ∈ (Finset.univ : Finset (Fin m → K)), fiber G z ∈ vals := by
    intro z _
    rcases fiber_mem_five G z with h | h | h | h | h <;> simp [vals, q, h]
  have htot : (∑ t ∈ vals, hist K G t) = Fintype.card (Fin m → K) := by
    unfold hist
    rw [← Finset.card_univ]
    exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ vals (fiber G) |>.trans (by
      rw [Finset.filter_true_of_mem hmaps])
  have hne01 : (0 : ℕ) ≠ q - 1 := by omega
  have hne02 : (0 : ℕ) ≠ q := by omega
  have hne03 : (0 : ℕ) ≠ 2 * q - 1 := by omega
  have hne04 : (0 : ℕ) ≠ q * q := by omega
  have hne12 : q - 1 ≠ q := by omega
  have hne13 : q - 1 ≠ 2 * q - 1 := by omega
  have hne14 : q - 1 ≠ q * q := by omega
  have hne23 : q ≠ 2 * q - 1 := by omega
  have hne24 : q ≠ q * q := by omega
  have hne34 : 2 * q - 1 ≠ q * q := by omega
  rw [← htot]
  simp [vals, hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34, add_assoc]

private lemma vandermonde_zero {v₁ v₂ v₃ v₄ d₁ d₂ d₃ d₄ : ℤ}
    (hv1 : v₁ ≠ 0) (hv2 : v₂ ≠ 0) (hv3 : v₃ ≠ 0) (hv4 : v₄ ≠ 0)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (e1 : d₁ * v₁ + d₂ * v₂ + d₃ * v₃ + d₄ * v₄ = 0)
    (e2 : d₁ * v₁ ^ 2 + d₂ * v₂ ^ 2 + d₃ * v₃ ^ 2 + d₄ * v₄ ^ 2 = 0)
    (e3 : d₁ * v₁ ^ 3 + d₂ * v₂ ^ 3 + d₃ * v₃ ^ 3 + d₄ * v₄ ^ 3 = 0)
    (e4 : d₁ * v₁ ^ 4 + d₂ * v₂ ^ 4 + d₃ * v₃ ^ 4 + d₄ * v₄ ^ 4 = 0) :
    d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 ∧ d₄ = 0 := by
  have elim : ∀ (a b c w x y z : ℤ) (da db dc dw : ℤ),
      w ≠ 0 → w ≠ a → w ≠ b → w ≠ c →
      dw * w + da * a + db * b + dc * c = 0 →
      dw * w ^ 2 + da * a ^ 2 + db * b ^ 2 + dc * c ^ 2 = 0 →
      dw * w ^ 3 + da * a ^ 3 + db * b ^ 3 + dc * c ^ 3 = 0 →
      dw * w ^ 4 + da * a ^ 4 + db * b ^ 4 + dc * c ^ 4 = 0 →
      dw = 0 := by
    intro a b c w _ _ _ da db dc dw hw hwa hwb hwc s1 s2 s3 s4
    have hprod : dw * w * (w - a) * (w - b) * (w - c) = 0 := by
      have hid : dw * w * (w - a) * (w - b) * (w - c) =
          (dw * w ^ 4 + da * a ^ 4 + db * b ^ 4 + dc * c ^ 4) -
          (a + b + c) * (dw * w ^ 3 + da * a ^ 3 + db * b ^ 3 + dc * c ^ 3) +
          (a * b + a * c + b * c) * (dw * w ^ 2 + da * a ^ 2 + db * b ^ 2 + dc * c ^ 2) -
          (a * b * c) * (dw * w + da * a + db * b + dc * c) := by ring
      rw [hid, s1, s2, s3, s4]
      ring
    have hnz1 : w - a ≠ 0 := sub_ne_zero.mpr hwa
    have hnz2 : w - b ≠ 0 := sub_ne_zero.mpr hwb
    have hnz3 : w - c ≠ 0 := sub_ne_zero.mpr hwc
    have h1 : dw * w * (w - a) * (w - b) = 0 := (mul_eq_zero.mp hprod).resolve_right hnz3
    have h2 : dw * w * (w - a) = 0 := (mul_eq_zero.mp h1).resolve_right hnz2
    have h3 : dw * w = 0 := (mul_eq_zero.mp h2).resolve_right hnz1
    exact (mul_eq_zero.mp h3).resolve_right hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact elim v₂ v₃ v₄ v₁ 0 0 0 d₂ d₃ d₄ d₁ hv1 h12 h13 h14 e1 e2 e3 e4
  · exact elim v₁ v₃ v₄ v₂ 0 0 0 d₁ d₃ d₄ d₂ hv2 h12.symm h23 h24
      (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3) (by linear_combination e4)
  · exact elim v₁ v₂ v₄ v₃ 0 0 0 d₁ d₂ d₄ d₃ hv3 h13.symm h23.symm h34
      (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3) (by linear_combination e4)
  · exact elim v₁ v₂ v₃ v₄ 0 0 0 d₁ d₂ d₃ d₄ hv4 h14.symm h24.symm h34.symm
      (by linear_combination e1) (by linear_combination e2)
      (by linear_combination e3) (by linear_combination e4)

end OMA.P_mo_362433

theorem OMA.solution : type_of% @OMA.S_mo_362433.main := by
  intro K _ _ v w m G H
  constructor
  · intro hhist j hj1 _
    rw [OMA.P_mo_362433.moment_eq_sum_hist G j hj1,
      OMA.P_mo_362433.moment_eq_sum_hist H j hj1, hhist]
  · intro hmom
    set q := Fintype.card K
    have hq2 : 2 ≤ q := OMA.P_mo_362433.card_field_ge_two K
    have h3 : 2 * q - 1 < q * q := by have : 2 * q ≤ q * q := (by nlinarith); omega
    have hm1 := hmom 1 (by omega) (by omega)
    have hm2 := hmom 2 (by omega) (by omega)
    have hm3 := hmom 3 (by omega) (by omega)
    have hm4 := hmom 4 (by omega) (by omega)
    rw [OMA.P_mo_362433.moment_eq_sum_hist G 1 (by omega),
      OMA.P_mo_362433.moment_eq_sum_hist H 1 (by omega)] at hm1
    rw [OMA.P_mo_362433.moment_eq_sum_hist G 2 (by omega),
      OMA.P_mo_362433.moment_eq_sum_hist H 2 (by omega)] at hm2
    rw [OMA.P_mo_362433.moment_eq_sum_hist G 3 (by omega),
      OMA.P_mo_362433.moment_eq_sum_hist H 3 (by omega)] at hm3
    rw [OMA.P_mo_362433.moment_eq_sum_hist G 4 (by omega),
      OMA.P_mo_362433.moment_eq_sum_hist H 4 (by omega)] at hm4
    have hv := OMA.P_mo_362433.vandermonde_zero
      (v₁ := ((q - 1 : ℕ) : ℤ)) (v₂ := (q : ℤ))
      (v₃ := ((2 * q - 1 : ℕ) : ℤ)) (v₄ := ((q * q : ℕ) : ℤ))
      (d₁ := (OMA.S_mo_362433.hist K G (q - 1) : ℤ) - (OMA.S_mo_362433.hist K H (q - 1) : ℤ))
      (d₂ := (OMA.S_mo_362433.hist K G q : ℤ) - (OMA.S_mo_362433.hist K H q : ℤ))
      (d₃ := (OMA.S_mo_362433.hist K G (2 * q - 1) : ℤ) - (OMA.S_mo_362433.hist K H (2 * q - 1) : ℤ))
      (d₄ := (OMA.S_mo_362433.hist K G (q * q) : ℤ) - (OMA.S_mo_362433.hist K H (q * q) : ℤ))
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by linear_combination hm1) (by linear_combination hm2)
      (by linear_combination hm3) (by linear_combination hm4)
    have heq1 : OMA.S_mo_362433.hist K G (q - 1) = OMA.S_mo_362433.hist K H (q - 1) := by omega
    have heq2 : OMA.S_mo_362433.hist K G q = OMA.S_mo_362433.hist K H q := by omega
    have heq3 : OMA.S_mo_362433.hist K G (2 * q - 1) = OMA.S_mo_362433.hist K H (2 * q - 1) := by omega
    have heq4 : OMA.S_mo_362433.hist K G (q * q) = OMA.S_mo_362433.hist K H (q * q) := by omega
    have hsumG := OMA.P_mo_362433.sum_hist_five (K := K) G
    have hsumH := OMA.P_mo_362433.sum_hist_five (K := K) H
    have heq0 : OMA.S_mo_362433.hist K G 0 = OMA.S_mo_362433.hist K H 0 := by
      dsimp only at hsumG hsumH
      change OMA.S_mo_362433.hist K G 0 + OMA.S_mo_362433.hist K G (q - 1) + OMA.S_mo_362433.hist K G q + OMA.S_mo_362433.hist K G (2 * q - 1) + OMA.S_mo_362433.hist K G (q * q) = _ at hsumG
      change OMA.S_mo_362433.hist K H 0 + OMA.S_mo_362433.hist K H (q - 1) + OMA.S_mo_362433.hist K H q + OMA.S_mo_362433.hist K H (2 * q - 1) + OMA.S_mo_362433.hist K H (q * q) = _ at hsumH
      omega
    funext t
    by_cases h0 : t = 0
    · subst h0; exact heq0
    by_cases h1 : t = q - 1
    · subst h1; exact heq1
    by_cases h2 : t = q
    · subst h2; exact heq2
    by_cases h3' : t = 2 * q - 1
    · subst h3'; exact heq3
    by_cases h4 : t = q * q
    · subst h4; exact heq4
    have hzero : ∀ {u : ℕ} (M : OMA.S_mo_362433.Graph u m), OMA.S_mo_362433.hist K M t = 0 := by
      intro u M
      unfold OMA.S_mo_362433.hist
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro (z : Fin m → K) _ hfz
      rcases OMA.P_mo_362433.fiber_mem_five M z with h | h | h | h | h
      · exact h0 (hfz.symm.trans h)
      · exact h1 (hfz.symm.trans h)
      · exact h2 (hfz.symm.trans h)
      · exact h3' (hfz.symm.trans h)
      · exact h4 (hfz.symm.trans h)
    rw [hzero G, hzero H]
