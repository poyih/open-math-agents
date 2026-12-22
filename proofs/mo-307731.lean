import OMAStatements.S_mo_307731

theorem OMA.solution : type_of% @OMA.S_mo_307731.main := by
  intro r hr v v' hd hc
  have hv : ContinuousOn v (Set.Icc (-r) r) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hint : ∀ a ∈ Set.Icc (-r) r, ∀ b ∈ Set.Icc (-r) r,
      IntervalIntegrable v' MeasureTheory.volume a b := by
    intro a ha b hb
    apply ContinuousOn.intervalIntegrable
    exact hc.mono (Set.uIcc_subset_Icc ha hb)
  have hFTC : ∀ a ∈ Set.Icc (-r) r, ∀ b ∈ Set.Icc (-r) r,
      ∫ t in a..b, v' t = v b - v a := by
    intro a ha b hb
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      exact hd t (Set.uIcc_subset_Icc ha hb ht)
    · exact hint a ha b hb
  have key : ∀ x ∈ Set.Icc (-r) r,
      |v r| + |v (-r)| ≤ 2 * |v x| + ∫ t in (-r)..r, |v' t| := by
    intro x hx
    have hmr : -r ≤ r := by linarith
    have hr' : r ∈ Set.Icc (-r) r := ⟨hmr, le_rfl⟩
    have hmr' : -r ∈ Set.Icc (-r) r := ⟨le_rfl, hmr⟩
    have e1 : v r = v x + ∫ t in x..r, v' t := by rw [hFTC x hx r hr']; ring
    have e2 : v (-r) = v x - ∫ t in (-r)..x, v' t := by rw [hFTC (-r) hmr' x hx]; ring
    have b1 : |∫ t in x..r, v' t| ≤ ∫ t in x..r, |v' t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.2
    have b2 : |∫ t in (-r)..x, v' t| ≤ ∫ t in (-r)..x, |v' t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have s1 : |v r| ≤ |v x| + ∫ t in x..r, |v' t| := by
      rw [e1]; exact (abs_add_le _ _).trans (by linarith)
    have s2 : |v (-r)| ≤ |v x| + ∫ t in (-r)..x, |v' t| := by
      rw [e2]; exact (abs_sub _ _).trans (by linarith)
    have habs : IntervalIntegrable (fun t => |v' t|) MeasureTheory.volume (-r) r :=
      (hint (-r) hmr' r hr').abs
    have split : (∫ t in (-r)..x, |v' t|) + ∫ t in x..r, |v' t| = ∫ t in (-r)..r, |v' t| :=
      intervalIntegral.integral_add_adjacent_intervals
        (habs.mono_set (by rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hmr]; exact Set.Icc_subset_Icc le_rfl hx.2))
        (habs.mono_set (by rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le hmr]; exact Set.Icc_subset_Icc hx.1 le_rfl))
    linarith
  have hInt : IntervalIntegrable (fun x => |v r| + |v (-r)|) MeasureTheory.volume (-r) r :=
    (continuous_const.intervalIntegrable _ _)
  have hV : IntervalIntegrable (fun x => |v x|) MeasureTheory.volume (-r) r :=
    (hv.abs).intervalIntegrable_of_Icc (by linarith)
  have rhs_int : IntervalIntegrable (fun x => 2 * |v x| + ∫ t in (-r)..r, |v' t|)
      MeasureTheory.volume (-r) r := (hV.const_mul 2).add (continuous_const.intervalIntegrable _ _)
  have mono := intervalIntegral.integral_mono_on (by linarith : -r ≤ r) hInt rhs_int key
  rw [intervalIntegral.integral_add (hV.const_mul 2) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_const] at mono
  simp only [smul_eq_mul] at mono
  have h2r : (0:ℝ) < 2 * r := by linarith
  have e : (1 / r) * (∫ x in (-r)..r, |v x|) = (2 * ∫ x in (-r)..r, |v x|) / (2 * r) := by
    field_simp
  rw [e, ← sub_nonneg]
  have : (2 * ∫ x in (-r)..r, |v x|) / (2 * r) + (∫ x in (-r)..r, |v' x|) - (|v r| + |v (-r)|)
      = ((2 * ∫ x in (-r)..r, |v x|) + (∫ x in (-r)..r, |v' x|) * (2 * r) - (|v r| + |v (-r)|) * (2 * r)) / (2 * r) := by
    field_simp
  rw [this]
  apply div_nonneg _ h2r.le
  nlinarith [mono]
