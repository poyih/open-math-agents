import OMAStatements.S_mo_348046

theorem OMA.solution : type_of% @OMA.S_mo_348046.main := by
  refine ⟨?_, ?_⟩
  · intro E ι _ _ T hT v₁ v₂ χ₁ χ₂ hv₁ hv₂ hχ
    have hne : ∃ a : ι, χ₁ a ≠ χ₂ a := by
      by_contra h
      push_neg at h
      exact hχ (funext h)
    rcases hne with ⟨a, ha⟩
    have h1 : inner ℝ (T a v₁) v₂ = inner ℝ v₁ (T a v₂) := hT a v₁ v₂
    rw [hv₁ a, hv₂ a, inner_smul_left, inner_smul_right] at h1
    simp only [conj_trivial] at h1
    have h2 : (χ₁ a - χ₂ a) * inner ℝ v₁ v₂ = 0 := by linarith
    rcases mul_eq_zero.mp h2 with hsub | h0
    · exact absurd (sub_eq_zero.mp hsub) ha
    · exact h0
  · intro K V ι _ _ _ T m v χ hv hT hχ
    have hmain : ∀ (n : ℕ) (s : Finset (Fin m)), s.card = n →
        ∀ (c : Fin m → K), (∑ i ∈ s, c i • v i = 0) → ∀ i ∈ s, c i = 0 := by
      intro n
      induction n with
      | zero =>
        intro s hs c _ i hi
        have hempty : s = ∅ := Finset.card_eq_zero.mp hs
        rw [hempty] at hi
        exact absurd hi (Finset.notMem_empty i)
      | succ n ih =>
        intro s hs c hsum j hj
        by_cases hcard : (s.erase j).Nonempty
        · rcases hcard with ⟨k, hk⟩
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hks : k ∈ s := (Finset.mem_erase.mp hk).2
          have hne : ∃ a : ι, χ k a ≠ χ j a := by
            by_contra h
            push_neg at h
            exact hkj (hχ (funext h))
          rcases hne with ⟨a, ha⟩
          have hTa : ∑ i ∈ s, (c i * χ i a) • v i = 0 := by
            have h0 : T a (∑ i ∈ s, c i • v i) = 0 := by rw [hsum, map_zero]
            rw [map_sum] at h0
            convert h0 using 1
            apply Finset.sum_congr rfl
            intro i _
            rw [map_smul, hT i a, smul_smul]
          have hsub : ∑ i ∈ s, (c i * (χ i a - χ k a)) • v i = 0 := by
            have h1 : (∑ i ∈ s, (c i * χ i a) • v i) - χ k a • (∑ i ∈ s, c i • v i) = 0 := by
              rw [hTa, hsum, smul_zero, sub_zero]
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
            convert h1 using 1
            apply Finset.sum_congr rfl
            intro i _
            rw [smul_smul, ← sub_smul]
            congr 1
            ring
          have herase : ∑ i ∈ s.erase k, (c i * (χ i a - χ k a)) • v i = 0 := by
            have hsplit := Finset.add_sum_erase s (fun i => (c i * (χ i a - χ k a)) • v i) hks
            simp only [sub_self, mul_zero, zero_smul, zero_add] at hsplit
            rw [hsplit, hsub]
          have hcard' : (s.erase k).card = n := by
            have := Finset.card_erase_of_mem hks
            omega
          have hj' : j ∈ s.erase k := Finset.mem_erase.mpr ⟨hkj.symm, hj⟩
          have hprod : c j * (χ j a - χ k a) = 0 :=
            ih (s.erase k) hcard' (fun i => c i * (χ i a - χ k a)) herase j hj'
          rcases mul_eq_zero.mp hprod with hcj | hdiff
          · exact hcj
          · exact absurd (sub_eq_zero.mp hdiff).symm ha
        · rw [Finset.not_nonempty_iff_eq_empty] at hcard
          have hsingle : s = {j} := by
            ext i
            simp only [Finset.mem_singleton]
            constructor
            · intro hi
              by_contra hij
              have : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
              rw [hcard] at this
              exact Finset.notMem_empty i this
            · rintro rfl; exact hj
          rw [hsingle, Finset.sum_singleton] at hsum
          rcases smul_eq_zero.mp hsum with hcj | hvj
          · exact hcj
          · exact absurd hvj (hv j)
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    exact hmain (Finset.univ : Finset (Fin m)).card Finset.univ rfl c hsum i (Finset.mem_univ i)
