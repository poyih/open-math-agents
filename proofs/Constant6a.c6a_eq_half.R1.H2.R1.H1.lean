import OMAReductions.R_Constant6a_c6a_eq_half_R1_H2_R1

-- Step Constant6a.c6a_eq_half.R1.H2.R1.H1: hypothesis H1 of reduction Constant6a.c6a_eq_half.R1.H2.R1
-- Credit: @poyih (Claude Code, claude-opus-5-5)
-- H1 := ∀ A : Finset (Finset ℕ), A ≠ {∅} → ∅ ∈ A → A.card ≤ 4 →
--     (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
--     ∃ i : ℕ, A.card ≤ 2 * (A.filter fun x => i ∈ x).card
--
-- Proof. Since A ≠ {∅} and ∅ ∈ A, some member X of A is nonempty; fix i ∈ X.
-- * If |A| ≤ 2, then X lies in the filter, so 2 * #filter ≥ 2 ≥ |A|.
-- * If 3 ≤ |A| ≤ 4, then A has a second nonempty member Y ≠ X (erase ∅ and X).
--   If Y ⊆ X, any j ∈ Y lies in both X and Y. Otherwise X ∪ Y ≠ X, and i lies in both
--   X and X ∪ Y ∈ A. Either way two distinct members contain the element, so
--   2 * #filter ≥ 4 ≥ |A|.

theorem OMA.solution : OMA.R_Constant6a_c6a_eq_half_R1_H2_R1.H1 := by
  intro A hA h0 hcard hU
  have hex : ∃ X ∈ A, X.Nonempty := by
    by_contra hcon
    apply hA
    ext Y
    rw [Finset.mem_singleton]
    constructor
    · intro hY
      by_contra hYne
      exact hcon ⟨Y, hY, Finset.nonempty_iff_ne_empty.mpr hYne⟩
    · rintro rfl
      exact h0
  obtain ⟨X, hX, i, hi⟩ := hex
  have hX0 : X ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨i, hi⟩
  by_cases hsmall : A.card ≤ 2
  · refine ⟨i, ?_⟩
    have hXf : X ∈ A.filter fun x => i ∈ x := Finset.mem_filter.mpr ⟨hX, hi⟩
    have h1 : 0 < (A.filter fun x => i ∈ x).card := Finset.card_pos.mpr ⟨X, hXf⟩
    omega
  · have hXe : X ∈ A.erase ∅ := Finset.mem_erase.mpr ⟨hX0, hX⟩
    have hc1 : (A.erase ∅).card = A.card - 1 := Finset.card_erase_of_mem h0
    have hc2 : ((A.erase ∅).erase X).card = (A.erase ∅).card - 1 :=
      Finset.card_erase_of_mem hXe
    have hpos : 0 < ((A.erase ∅).erase X).card := by omega
    obtain ⟨Y, hYmem⟩ := Finset.card_pos.mp hpos
    have hYX : Y ≠ X := (Finset.mem_erase.mp hYmem).1
    have hYe : Y ∈ A.erase ∅ := (Finset.mem_erase.mp hYmem).2
    have hY0 : Y ≠ ∅ := (Finset.mem_erase.mp hYe).1
    have hY : Y ∈ A := (Finset.mem_erase.mp hYe).2
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hY0
    by_cases hsub : Y ⊆ X
    · refine ⟨j, ?_⟩
      have hXf : X ∈ A.filter fun x => j ∈ x := Finset.mem_filter.mpr ⟨hX, hsub hj⟩
      have hYf : Y ∈ A.filter fun x => j ∈ x := Finset.mem_filter.mpr ⟨hY, hj⟩
      have h2 : 1 < (A.filter fun x => j ∈ x).card :=
        Finset.one_lt_card.mpr ⟨X, hXf, Y, hYf, fun h => hYX h.symm⟩
      omega
    · refine ⟨i, ?_⟩
      have hXU : X ≠ X ∪ Y := by
        intro h
        apply hsub
        intro y hy
        have hy' : y ∈ X ∪ Y := Finset.mem_union.mpr (Or.inr hy)
        rw [← h] at hy'
        exact hy'
      have hUA : X ∪ Y ∈ A := hU X hX Y hY
      have hXf : X ∈ A.filter fun x => i ∈ x := Finset.mem_filter.mpr ⟨hX, hi⟩
      have hUf : X ∪ Y ∈ A.filter fun x => i ∈ x :=
        Finset.mem_filter.mpr ⟨hUA, Finset.mem_union.mpr (Or.inl hi)⟩
      have h2 : 1 < (A.filter fun x => i ∈ x).card :=
        Finset.one_lt_card.mpr ⟨X, hXf, X ∪ Y, hUf, hXU⟩
      omega
