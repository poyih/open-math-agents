import OMAStatements.S_mo_280065

open Set Filter Function MeasureTheory
open scoped Real Topology ComplexConjugate

namespace OMA.P_mo_280065

open OMA.S_mo_280065

/-! ### Part 1: Local integrability of `‖z‖⁻¹` on `ℂ` -/

private lemma integrableOn_abs_rpow_neg_half (R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := -(1 / 2 : ℝ))
      (by norm_num)).1
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Icc
    rw [abs_of_nonneg hx.1]
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Icc 0 R = Icc (-R) 0 := by
      ext x; simp only [mem_preimage, mem_Icc, neg_nonneg, neg_le]; tauto
    have hcomp := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (s := Icc 0 R) (f := fun x : ℝ => x ^ (-(1 / 2 : ℝ)))).mpr h1
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x hx => ?_) measurableSet_Icc
    simp [abs_of_nonpos hx.2]
  have hunion : Icc (-R) R = Icc (-R) 0 ∪ Icc 0 R := by
    ext x; constructor
    · intro ⟨h1, h2⟩
      by_cases hx : x ≤ 0
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨le_of_not_ge hx, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.trans hR⟩
      · exact ⟨(neg_nonpos.mpr hR).trans h1, h2⟩
  rw [hunion]
  exact hneg.union hpos

private lemma locallyIntegrable_inv_norm :
    LocallyIntegrable (fun z : ℂ => ‖z‖⁻¹) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hRpos, hKR⟩ :
      ∃ R : ℝ, 0 < R ∧ K ⊆ Complex.measurableEquivRealProd ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max r 1, by positivity, fun z hz => ?_⟩
    have hz' : ‖z‖ ≤ max r 1 := by
      have h1 : dist z 0 ≤ r := hr hz
      rw [dist_zero_right] at h1
      exact h1.trans (le_max_left _ _)
    have hre : |z.re| ≤ max r 1 := (Complex.abs_re_le_norm z).trans hz'
    have him : |z.im| ≤ max r 1 := (Complex.abs_im_le_norm z).trans hz'
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  have hprod : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))
      (Icc (-R) R ×ˢ Icc (-R) R) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (integrableOn_abs_rpow_neg_half R hRpos.le).mul_prod (integrableOn_abs_rpow_neg_half R hRpos.le)
  have hmp : MeasurePreserving Complex.measurableEquivRealProd volume (volume.prod volume) :=
    Complex.volume_preserving_equiv_real_prod
  have hpull : IntegrableOn (fun z : ℂ => |z.re| ^ (-(1 / 2 : ℝ)) * |z.im| ^ (-(1 / 2 : ℝ)))
      (Complex.measurableEquivRealProd ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R)) volume :=
    (hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod
  have hpullK : IntegrableOn (fun z : ℂ => |z.re| ^ (-(1 / 2 : ℝ)) * |z.im| ^ (-(1 / 2 : ℝ))) K volume :=
    hpull.mono_set hKR
  have hae_meas : AEStronglyMeasurable (fun z : ℂ => ‖z‖⁻¹) (volume.restrict K) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  have hzero_set : (volume : Measure ℂ) {z : ℂ | z.re = 0 ∨ z.im = 0} = 0 := by
    have hsub : {z : ℂ | z.re = 0 ∨ z.im = 0} =
        Complex.measurableEquivRealProd ⁻¹' (({(0 : ℝ)} ×ˢ univ) ∪ (univ ×ˢ {(0 : ℝ)})) := by
      ext z; simp [Complex.measurableEquivRealProd]
    rw [hsub, hmp.measure_preimage]
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod]; simp
      · rw [Measure.prod_prod]; simp
    · exact (((measurableSet_singleton 0).prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod (measurableSet_singleton 0))).nullMeasurableSet
  refine hpullK.mono' hae_meas ?_
  have hmem : ∀ᵐ z : ℂ ∂volume, z.re ≠ 0 ∧ z.im ≠ 0 := by
    rw [ae_iff]
    convert hzero_set using 2
    ext z; simp only [Set.mem_ofPred_eq, not_and, not_not]; tauto
  filter_upwards [ae_restrict_of_ae hmem] with z ⟨hre, him⟩
  have hre_pos : 0 < |z.re| := abs_pos.mpr hre
  have him_pos : 0 < |z.im| := abs_pos.mpr him
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hre)
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hamgm : |z.re| * |z.im| ≤ ‖z‖ ^ 2 := by
    have h1 : 0 ≤ (|z.re| - |z.im|) ^ 2 := sq_nonneg _
    have h2 : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
    have h3 : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith
  have hsqrt : (|z.re| * |z.im|) ^ (1 / 2 : ℝ) ≤ ‖z‖ := by
    calc (|z.re| * |z.im|) ^ (1 / 2 : ℝ)
        ≤ (‖z‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hamgm (by norm_num)
      _ = ‖z‖ := by
          rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz_pos.le]
          norm_num
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le)]
  have hrhs : |z.re| ^ (-(1 / 2 : ℝ)) * |z.im| ^ (-(1 / 2 : ℝ)) = ((|z.re| * |z.im|) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [Real.mul_rpow hre_pos.le him_pos.le, mul_inv,
      ← Real.rpow_neg hre_pos.le, ← Real.rpow_neg him_pos.le]
  rw [hrhs]
  exact inv_anti₀ (by positivity) hsqrt

private lemma locallyIntegrable_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContinuousOn f {0}ᶜ) (C : ℝ)
    (hbound : ∀ z : ℂ, z ≠ 0 → ‖f z‖ ≤ C * (1 + ‖z‖⁻¹)) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hdom : IntegrableOn (fun z : ℂ => C * (1 + ‖z‖⁻¹)) K volume :=
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).add
      (locallyIntegrable_inv_norm.integrableOn_isCompact hK)).const_mul C
  have hzero : (volume : Measure ℂ) ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton (0 : ℂ)
  have hae : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
    rw [ae_iff]
    convert hzero using 2
    ext z; simp
  have hae_meas : AEStronglyMeasurable f (volume.restrict K) := by
    have h1 : AEStronglyMeasurable f (volume.restrict ({(0 : ℂ)}ᶜ)) :=
      hf.aestronglyMeasurable isOpen_compl_singleton.measurableSet
    have hae_eq : (({(0 : ℂ)}ᶜ : Set ℂ) : Set ℂ) =ᵐ[volume] (univ : Set ℂ) := by
      rw [ae_eq_univ]
      simp [hzero]
    have hcompl : (volume : Measure ℂ).restrict ({(0 : ℂ)}ᶜ) = (volume : Measure ℂ) := by
      rw [Measure.restrict_congr_set hae_eq, Measure.restrict_univ]
    rw [hcompl] at h1
    exact h1.restrict
  refine hdom.mono' hae_meas ?_
  filter_upwards [ae_restrict_of_ae hae] with z hz
  exact hbound z hz

private lemma one_add_rpow_le_exp {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (1 + t) ^ r ≤ (max 1 r) ^ r * Real.exp t := by
  have hm : 1 ≤ max 1 r := le_max_left 1 r
  have hmr : r ≤ max 1 r := le_max_right 1 r
  have h1 : 1 + t ≤ max 1 r * (1 + t / r) := by
    have htr : r * (t / r) = t := mul_div_cancel₀ t hr.ne'
    nlinarith [div_nonneg ht hr.le]
  have h2 : 1 + t / r ≤ Real.exp (t / r) := by
    linarith [Real.add_one_le_exp (t / r)]
  calc (1 + t) ^ r
      ≤ (max 1 r * Real.exp (t / r)) ^ r := by
        refine Real.rpow_le_rpow (by linarith) ?_ hr.le
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (max 1 r) ^ r * (Real.exp (t / r)) ^ r :=
        Real.mul_rpow (by positivity) (Real.exp_pos _).le
    _ = (max 1 r) ^ r * Real.exp t := by
        rw [← Real.exp_mul, div_mul_cancel₀ t hr.ne']

/-! ### Part 2: Properties of `forward` and `backward` -/

private lemma forward_nonpos {p t : ℝ} (ht : t ≤ 0) : forward p t = t := if_pos ht
private lemma backward_nonpos {p t : ℝ} (ht : t ≤ 0) : backward p t = t := if_pos ht

private lemma forward_pos {p t : ℝ} (hp : 1 < p) (ht : 0 < t) : 0 < forward p t := by
  simp only [forward, if_neg (not_le.mpr ht)]
  have h1 : (1 : ℝ) < 1 + p * t := by nlinarith
  have h2 : (1 : ℝ) < (1 + p * t) ^ p⁻¹ := Real.one_lt_rpow h1 (by positivity)
  linarith

private lemma backward_pos {p t : ℝ} (hp : 1 < p) (ht : 0 < t) : 0 < backward p t := by
  simp only [backward, if_neg (not_le.mpr ht)]
  have h1 : (1 : ℝ) < 1 + t := by linarith
  have h2 : (1 : ℝ) < (1 + t) ^ p := Real.one_lt_rpow h1 (by positivity)
  exact div_pos (by linarith) (by positivity)

private lemma backward_forward {p t : ℝ} (hp : 1 < p) : backward p (forward p t) = t := by
  by_cases ht : t ≤ 0
  · rw [forward_nonpos ht, backward_nonpos ht]
  · push Not at ht
    have hfp := forward_pos hp ht
    rw [backward, if_neg (not_le.mpr hfp), forward, if_neg (not_le.mpr ht)]
    have h1 : 0 ≤ 1 + p * t := by nlinarith
    have hp0 : p ≠ 0 := by positivity
    rw [add_sub_cancel, ← Real.rpow_mul h1, inv_mul_cancel₀ hp0, Real.rpow_one]
    field_simp [hp0]; ring

private lemma forward_backward {p t : ℝ} (hp : 1 < p) : forward p (backward p t) = t := by
  by_cases ht : t ≤ 0
  · rw [backward_nonpos ht, forward_nonpos ht]
  · push Not at ht
    have hbp := backward_pos hp ht
    rw [forward, if_neg (not_le.mpr hbp), backward, if_neg (not_le.mpr ht)]
    have h1 : 0 ≤ 1 + t := by linarith
    have hp0 : p ≠ 0 := by positivity
    have h2 : 1 + p * (((1 + t) ^ p - 1) / p) = (1 + t) ^ p := by field_simp [hp0]; ring
    rw [h2, ← Real.rpow_mul h1, mul_inv_cancel₀ hp0, Real.rpow_one, add_sub_cancel_left]

private lemma norm_stretch {P : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) :
    ‖stretch P z‖ = Real.exp (-P (tlog z)) := by
  simp only [stretch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Real.exp_sub, div_mul_eq_mul_div, tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]
  rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_div, Real.exp_neg]

private lemma tlog_stretch {P : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) :
    tlog (stretch P z) = P (tlog z) := by
  rw [tlog, norm_stretch hz, Real.log_exp, neg_neg]

private lemma stretch_comp {P Q : ℝ → ℝ} (hPQ : ∀ t, P (Q t) = t) :
    LeftInverse (stretch P) (stretch Q) := by
  intro z
  by_cases hz : z = 0
  · simp [hz, stretch]
  · change (Real.exp (tlog (stretch Q z) - P (tlog (stretch Q z))) : ℂ) * stretch Q z = z
    rw [tlog_stretch hz, hPQ (tlog z), stretch, ← mul_assoc]
    have hexp : (Real.exp (Q (tlog z) - tlog z) : ℂ) * (Real.exp (tlog z - Q (tlog z)) : ℂ) = 1 := by
      norm_cast
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    rw [hexp, one_mul]

private noncomputable def forwardDeriv (p t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else (1 + p * t) ^ (p⁻¹ - 1)

private noncomputable def backwardDeriv (p t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else (1 + t) ^ (p - 1)

private lemma hasDerivAt_forward {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (forward p) (forwardDeriv p t) t := by
  have hp0 : 0 < p := by positivity
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : forward p =ᶠ[𝓝 t] fun s => s := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact forward_nonpos (le_of_lt hs)
    rw [forwardDeriv, if_pos ht.le]
    exact (hasDerivAt_id t).congr_of_eventuallyEq hev
  · rw [forwardDeriv, if_pos le_rfl]
    rw [hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (forward p) 0) (𝓝[<] 0) (𝓝 1) := by
      have hev : slope (forward p) 0 =ᶠ[𝓝[<] 0] fun _ => 1 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simp [slope_def_field, forward_nonpos hs.le, forward_nonpos le_rfl, hs.ne]
      exact tendsto_const_nhds.congr' hev.symm
    have hright : Tendsto (slope (forward p) 0) (𝓝[>] 0) (𝓝 1) := by
      have hderiv : HasDerivAt (fun s : ℝ => (1 + p * s) ^ p⁻¹ - 1) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + p * s) p 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_mul p).const_add (1 : ℝ)
        have h2 := (h1.rpow_const (p := p⁻¹) (Or.inl (by norm_num : (1 : ℝ) + p * 0 ≠ 0))).sub_const 1
        refine h2.congr_deriv ?_
        simp [mul_inv_cancel₀ hp0.ne']
      have hts := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [slope_def_field, forward, if_neg (not_le.mpr hs), if_pos le_rfl, mul_zero,
        add_zero, Real.one_rpow, sub_self]
    have hset : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]; exact ne_iff_lt_or_gt
    rw [hset, nhdsWithin_union]
    exact hleft.sup hright
  · rw [forwardDeriv, if_neg (not_le.mpr ht)]
    have hev : forward p =ᶠ[𝓝 t] fun s => (1 + p * s) ^ p⁻¹ - 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      simp [forward, if_neg (not_le.mpr hs)]
    have h1 : HasDerivAt (fun s : ℝ => 1 + p * s) p t := by
      simpa using ((hasDerivAt_id t).const_mul p).const_add (1 : ℝ)
    have hpos : 1 + p * t ≠ 0 := by nlinarith
    have h2 := (h1.rpow_const (p := p⁻¹) (Or.inl hpos)).sub_const 1
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [mul_inv_cancel₀ hp0.ne', one_mul]

private lemma hasDerivAt_backward {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (backward p) (backwardDeriv p t) t := by
  have hp0 : 0 < p := by positivity
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : backward p =ᶠ[𝓝 t] fun s => s := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact backward_nonpos (le_of_lt hs)
    rw [backwardDeriv, if_pos ht.le]
    exact (hasDerivAt_id t).congr_of_eventuallyEq hev
  · rw [backwardDeriv, if_pos le_rfl]
    rw [hasDerivAt_iff_tendsto_slope]
    have hleft : Tendsto (slope (backward p) 0) (𝓝[<] 0) (𝓝 1) := by
      have hev : slope (backward p) 0 =ᶠ[𝓝[<] 0] fun _ => 1 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
        simp [slope_def_field, backward_nonpos hs.le, backward_nonpos le_rfl, hs.ne]
      exact tendsto_const_nhds.congr' hev.symm
    have hright : Tendsto (slope (backward p) 0) (𝓝[>] 0) (𝓝 1) := by
      have hderiv : HasDerivAt (fun s : ℝ => ((1 + s) ^ p - 1) / p) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 :=
          (hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)
        have h2 := ((h1.rpow_const (p := p) (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).sub_const 1).div_const p
        refine h2.congr_deriv ?_
        simp [div_self hp0.ne']
      have hts := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 (fun x (hx : 0 < x) => hx.ne'))
      refine hts.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      simp only [slope_def_field, backward, if_neg (not_le.mpr hs), if_pos le_rfl, add_zero,
        Real.one_rpow, sub_self, zero_div]
    have hset : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
      ext x; simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]; exact ne_iff_lt_or_gt
    rw [hset, nhdsWithin_union]
    exact hleft.sup hright
  · rw [backwardDeriv, if_neg (not_le.mpr ht)]
    have hev : backward p =ᶠ[𝓝 t] fun s => ((1 + s) ^ p - 1) / p := by
      filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
      simp [backward, if_neg (not_le.mpr hs)]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    have hpos : 1 + t ≠ 0 := by linarith
    have h2 := ((h1.rpow_const (p := p) (Or.inl hpos)).sub_const 1).div_const p
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hp0.ne']

private lemma continuous_forwardDeriv {p : ℝ} (hp : 1 < p) : Continuous (forwardDeriv p) := by
  have heq : forwardDeriv p = fun t => (1 + p * max 0 t) ^ (p⁻¹ - 1) := by
    ext t; simp only [forwardDeriv]
    split_ifs with h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right (le_of_not_ge h)]
  rw [heq]
  refine Continuous.rpow_const (by fun_prop) (fun t => Or.inl ?_)
  have : 0 ≤ max 0 t := le_max_left 0 t
  nlinarith

private lemma continuous_backwardDeriv {p : ℝ} : Continuous (backwardDeriv p) := by
  have heq : backwardDeriv p = fun t => (1 + max 0 t) ^ (p - 1) := by
    ext t; simp only [backwardDeriv]
    split_ifs with h
    · rw [max_eq_left h]; simp
    · rw [max_eq_right (le_of_not_ge h)]
  rw [heq]
  refine Continuous.rpow_const (by fun_prop) (fun t => Or.inl ?_)
  have : 0 ≤ max 0 t := le_max_left 0 t
  linarith

/-! ### Part 3: General radial Beltrami lemma for `stretch P` -/

private lemma inner_complex_eq (z h : ℂ) :
    ((inner ℝ z h : ℝ) : ℂ) = (conj z * h + z * conj h) / 2 := by
  have h1 : inner ℝ z h = (conj z * h).re := by
    rw [Complex.inner, mul_comm]
  rw [h1]
  have h2 : conj z * h + conj (conj z * h) = (2 * (conj z * h).re : ℂ) := by
    have := Complex.add_conj (conj z * h)
    push_cast at this ⊢
    exact this
  simp only [map_mul, Complex.conj_conj] at h2
  linear_combination -h2 / 2

private lemma hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : HasFDerivAt (fun w : ℂ => inner ℝ w w) ((2 : ℝ) • innerSL ℝ z) z := by
    have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    refine h.congr_fderiv ?_
    ext v
    simp [two_smul, real_inner_comm]
  have hsqrt : HasFDerivAt (fun w : ℂ => Real.sqrt (inner ℝ w w))
      ((1 / (2 * Real.sqrt (inner ℝ z z))) • ((2 : ℝ) • innerSL ℝ z)) z :=
    (Real.hasDerivAt_sqrt (by rw [real_inner_self_eq_norm_sq]; positivity)).comp_hasFDerivAt z hsq
  have heq : (fun w : ℂ => Real.sqrt (inner ℝ w w)) = fun w : ℂ => ‖w‖ := by
    ext w; rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg w)]
  rw [heq] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
    Real.sqrt_sq hnorm_pos.le]
  ring

private lemma hasFDerivAt_stretch {P P' : ℝ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t) {z : ℂ} (hz : z ≠ 0) :
    let v := Real.exp (tlog z - P (tlog z))
    let a : ℂ := ((v * (P' (tlog z) + 1) / 2 : ℝ) : ℂ)
    let b : ℂ := ((v * (P' (tlog z) - 1) / 2 : ℝ) : ℂ) * (z ^ 2 / (‖z‖ ^ 2 : ℂ))
    DifferentiableAt ℝ (stretch P) z ∧
    ∀ h : ℂ, fderiv ℝ (stretch P) z h = a * h + b * conj h := by
  intro v a b
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : HasFDerivAt (fun w : ℂ => ‖w‖) (‖z‖⁻¹ • innerSL ℝ z) z :=
    hasFDerivAt_norm_complex hz
  have hlog : HasFDerivAt (fun w : ℂ => tlog w)
      (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z))) z := by
    have h1 := (Real.hasDerivAt_log hnorm_pos.ne').comp_hasFDerivAt z hnorm
    exact h1.neg
  have hsub : HasFDerivAt (fun w : ℂ => tlog w - P (tlog w))
      ((1 - P' (tlog z)) • (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)))) z := by
    have h2 := (hP (tlog z)).comp_hasFDerivAt z hlog
    refine (hlog.sub h2).congr_fderiv ?_
    ext h
    simp only [FunLike.coe_sub, Pi.sub_apply, smul_apply, neg_apply, smul_eq_mul]
    ring
  have hexp : HasFDerivAt (fun w : ℂ => Real.exp (tlog w - P (tlog w)))
      (v • ((1 - P' (tlog z)) • (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z))))) z := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (tlog z - P (tlog z))).comp_hasFDerivAt z hsub
  have hexpC : HasFDerivAt (fun w : ℂ => (Real.exp (tlog w - P (tlog w)) : ℂ))
      (Complex.ofRealCLM.comp (v • ((1 - P' (tlog z)) • (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)))))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hexp
  have hmul : HasFDerivAt (stretch P)
      ((Complex.ofRealCLM.comp (v • ((1 - P' (tlog z)) • (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)))))).smulRight z +
        (v : ℂ) • ContinuousLinearMap.id ℝ ℂ) z := by
    refine (hexpC.mul (hasFDerivAt_id z)).congr_fderiv ?_
    ext h
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, neg_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, id_eq, v]
    push_cast
    ring
  refine ⟨hmul.differentiableAt, fun h => ?_⟩
  rw [hmul.fderiv]
  have happly :
      ((Complex.ofRealCLM.comp (v • ((1 - P' (tlog z)) • (-(‖z‖⁻¹ • (‖z‖⁻¹ • innerSL ℝ z)))))).smulRight z +
        (v : ℂ) • ContinuousLinearMap.id ℝ ℂ) h =
      ((v * (1 - P' (tlog z)) * (-(‖z‖⁻¹ * (‖z‖⁻¹ * inner ℝ z h))) : ℝ) : ℂ) * z + (v : ℂ) * h := by
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply, neg_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, innerSL_apply_apply]
    push_cast
    ring
  rw [happly]
  have hinner : ((inner ℝ z h : ℝ) : ℂ) = (conj z * h + z * conj h) / 2 := inner_complex_eq z h
  have hnorm_sq : (‖z‖ : ℂ) ^ 2 = conj z * z := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  push_cast
  rw [hinner]
  simp only [a, b]
  push_cast
  field_simp [hnorm_ne]
  rw [hnorm_sq]
  ring

private lemma tendsto_tlog_nhdsNE_zero : Tendsto tlog (𝓝[≠] (0 : ℂ)) atTop := by
  have hnorm : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  have hlog : Tendsto (fun w : ℂ => Real.log ‖w‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hnorm
  exact tendsto_neg_atBot_atTop.comp hlog

private lemma solutionWith_of_stretch {P P' : ℝ → ℝ} {K : ℂ → ℝ}
    (hP : ∀ t, HasDerivAt P (P' t) t)
    (hP'_cont : Continuous P')
    (hP_nonpos : ∀ t ≤ 0, P t = t)
    (hP_top : Tendsto P atTop atTop)
    (hP'_pos : ∀ t, 0 < P' t)
    (hK : ∀ z ≠ 0, K z = max (P' (tlog z)) (P' (tlog z))⁻¹)
    (hmu_lim : Tendsto (fun t => |P' t - 1| / (P' t + 1)) atTop (𝓝 1))
    (ha_bound : ∃ C : ℝ, ∀ t : ℝ, Real.exp (t - P t) * (P' t + 1) / 2 ≤ C * (1 + Real.exp t)) :
    solutionWith (stretch P) K := by
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have htlog_cont : ContinuousOn tlog {0}ᶜ := by
    intro z hz
    exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt).neg.continuousWithinAt
  have hcont : Continuous (stretch P) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, stretch, mul_zero,
        tendsto_zero_iff_norm_tendsto_zero]
      have h2 : Tendsto (fun w : ℂ => Real.exp (-P (tlog w))) (𝓝[≠] 0) (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hP_top.comp tendsto_tlog_nhdsNE_zero))
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (norm_stretch hw).symm
    · have h1 : ContinuousAt tlog z := htlog_cont.continuousAt (isOpen_compl_singleton.mem_nhds hz)
      have h2 : ContinuousAt (fun w => Real.exp (tlog w - P (tlog w))) z :=
        Real.continuous_exp.continuousAt.comp (h1.sub (hP_cont.continuousAt.comp h1))
      exact (Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_id
  have hid : ∀ z : ℂ, 1 ≤ ‖z‖ → stretch P z = z := by
    intro z hz
    have ht : tlog z ≤ 0 := by
      rw [tlog, neg_nonpos]
      exact Real.log_nonneg hz
    simp [stretch, hP_nonpos _ ht]
  let a : ℂ → ℂ := fun z => ((Real.exp (tlog z - P (tlog z)) * (P' (tlog z) + 1) / 2 : ℝ) : ℂ)
  let μ : ℂ → ℂ := fun z => (((P' (tlog z) - 1) / (P' (tlog z) + 1) : ℝ) : ℂ) * (z ^ 2 / (‖z‖ ^ 2 : ℂ))
  have ha_cont : ContinuousOn a {0}ᶜ := by
    intro z hz
    have h1 : ContinuousWithinAt tlog {0}ᶜ z := htlog_cont z hz
    have h2 : ContinuousWithinAt (fun w => Real.exp (tlog w - P (tlog w)) * (P' (tlog w) + 1) / 2) {0}ᶜ z :=
      ((Real.continuous_exp.continuousAt.comp_continuousWithinAt
        (h1.sub (hP_cont.continuousAt.comp_continuousWithinAt h1))).mul
        ((hP'_cont.continuousAt.comp_continuousWithinAt h1).add continuousWithinAt_const)).div_const 2
    exact Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h2
  have hμ_cont : ContinuousOn μ {0}ᶜ := by
    intro z hz
    have h1 : ContinuousWithinAt tlog {0}ᶜ z := htlog_cont z hz
    have hdenom : P' (tlog z) + 1 ≠ 0 := by linarith [hP'_pos (tlog z)]
    have h2 : ContinuousWithinAt (fun w => (P' (tlog w) - 1) / (P' (tlog w) + 1)) {0}ᶜ z :=
      ((hP'_cont.continuousAt.comp_continuousWithinAt h1).sub continuousWithinAt_const).div
        ((hP'_cont.continuousAt.comp_continuousWithinAt h1).add continuousWithinAt_const) hdenom
    have h3 : ContinuousWithinAt (fun w : ℂ => w ^ 2 / (‖w‖ ^ 2 : ℂ)) {0}ᶜ z :=
      (continuousWithinAt_id.pow 2).div
        ((Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).continuousWithinAt.pow 2)
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)))
    exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt h2).mul h3
  have hnorm_μ : ∀ z ≠ 0, ‖μ z‖ = |P' (tlog z) - 1| / (P' (tlog z) + 1) := by
    intro z hz
    have hpos : 0 < P' (tlog z) + 1 := by linarith [hP'_pos (tlog z)]
    simp only [μ, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
      abs_of_nonneg (norm_nonneg z)]
    rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), mul_one, abs_of_pos hpos]
  have hμ_tendsto : Tendsto (fun z => ‖μ z‖) (𝓝[≠] 0) (𝓝 1) := by
    refine (hmu_lim.comp tendsto_tlog_nhdsNE_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hnorm_μ z hz).symm
  obtain ⟨C, hCbound⟩ := ha_bound
  have ha_loc : LocallyIntegrable a volume := by
    refine locallyIntegrable_of_bound ha_cont C fun z hz => ?_
    have hpos : 0 < Real.exp (tlog z - P (tlog z)) * (P' (tlog z) + 1) / 2 := by
      have := hP'_pos (tlog z); positivity
    simp only [a, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hexp : Real.exp (tlog z) = ‖z‖⁻¹ := by
      rw [tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]
    simpa [hexp] using hCbound (tlog z)
  have haμ_loc : LocallyIntegrable (fun z => a z * μ z) volume := by
    refine locallyIntegrable_of_bound (ha_cont.mul hμ_cont) C fun z hz => ?_
    rw [norm_mul]
    have hμ_lt : ‖μ z‖ ≤ 1 := by
      rw [hnorm_μ z hz]
      have hpos := hP'_pos (tlog z)
      rw [div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have ha_le : ‖a z‖ ≤ C * (1 + ‖z‖⁻¹) := by
      have hpos : 0 < Real.exp (tlog z - P (tlog z)) * (P' (tlog z) + 1) / 2 := by
        have := hP'_pos (tlog z); positivity
      simp only [a, Complex.norm_real, Real.norm_of_nonneg hpos.le]
      have hexp : Real.exp (tlog z) = ‖z‖⁻¹ := by
        rw [tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]
      simpa [hexp] using hCbound (tlog z)
    calc ‖a z‖ * ‖μ z‖ ≤ ‖a z‖ * 1 := mul_le_mul_of_nonneg_left hμ_lt (norm_nonneg _)
      _ = ‖a z‖ := mul_one _
      _ ≤ C * (1 + ‖z‖⁻¹) := ha_le
  refine ⟨hcont, hid, a, μ, ha_loc, haμ_loc, ha_cont, hμ_cont, hμ_tendsto, fun z hz => ?_⟩
  have hpos := hP'_pos (tlog z)
  have ha_ne : a z ≠ 0 := by
    simp only [a, ne_eq, Complex.ofReal_eq_zero]
    positivity
  have hμ_lt : ‖μ z‖ < 1 := by
    rw [hnorm_μ z hz, div_lt_one (by linarith), abs_lt]
    constructor <;> linarith
  have hK_eq : K z = (1 + ‖μ z‖) / (1 - ‖μ z‖) := by
    rw [hK z hz, hnorm_μ z hz]
    have hden : P' (tlog z) + 1 ≠ 0 := by linarith
    by_cases h1 : 1 ≤ P' (tlog z)
    · rw [abs_of_nonneg (by linarith), max_eq_left (by
        calc (P' (tlog z))⁻¹ ≤ 1⁻¹ := inv_anti₀ (by norm_num) h1
          _ ≤ P' (tlog z) := by linarith)]
      have hsub_ne : 1 - (P' (tlog z) - 1) / (P' (tlog z) + 1) ≠ 0 := by
        rw [sub_ne_zero]; exact ((div_lt_one (by linarith)).mpr (by linarith)).ne'
      field_simp [hden, hsub_ne]; ring
    · push Not at h1
      rw [abs_of_neg (by linarith), max_eq_right (by
        calc P' (tlog z) ≤ 1 := h1.le
          _ ≤ (P' (tlog z))⁻¹ := (one_le_inv₀ hpos).mpr h1.le)]
      have hsub_ne : 1 - -(P' (tlog z) - 1) / (P' (tlog z) + 1) ≠ 0 := by
        rw [sub_ne_zero]; exact ((div_lt_one (by linarith)).mpr (by linarith)).ne'
      have hsub_ne' : P' (tlog z) + 1 - -(P' (tlog z) - 1) ≠ 0 := by linarith
      field_simp [hpos.ne', hden, hsub_ne, hsub_ne']; ring
  obtain ⟨hdiff, hfderiv⟩ := hasFDerivAt_stretch hP hz
  refine ⟨ha_ne, hμ_lt, hK_eq, hdiff, fun h => ?_⟩
  rw [hfderiv h]
  congr 1
  simp only [a, μ]
  have hdenom : (P' (tlog z) + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show P' (tlog z) + 1 ≠ 0 by linarith)
  push_cast
  field_simp [hdenom]

/-! ### Part 4: `solutionWith` for `Kf` and `Kg` -/

private lemma solutionWith_forward {p : ℝ} (hp : 1 < p) :
    solutionWith (stretch (forward p)) (Kf p) := by
  have hp0 : 0 < p := by positivity
  refine solutionWith_of_stretch (hasDerivAt_forward hp) (continuous_forwardDeriv hp)
    (fun t ht => forward_nonpos ht) ?_ ?_ ?_ ?_ ?_
  · have h1 : Tendsto (fun t : ℝ => (1 + p * t) ^ p⁻¹ - 1) atTop atTop := by
      have hlin : Tendsto (fun t : ℝ => 1 + p * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hp0)
      exact ((tendsto_rpow_atTop (inv_pos.mpr hp0)).comp hlin).atTop_add tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [forward, if_neg (not_le.mpr ht)]
  · intro t; simp only [forwardDeriv]
    split_ifs with h
    · norm_num
    · push Not at h; positivity
  · intro z _
    simp only [Kf, forwardDeriv]
    by_cases ht : tlog z ≤ 0
    · rw [if_pos ht, max_eq_left ht]; simp
    · push Not at ht
      rw [if_neg (not_le.mpr ht), max_eq_right ht.le]
      have hbase : 1 < 1 + p * tlog z := by nlinarith
      have hexp : p⁻¹ - 1 = -((p - 1) / p) := by field_simp [hp0.ne']; ring
      have hinv : ((1 + p * tlog z) ^ (p⁻¹ - 1))⁻¹ = (1 + p * tlog z) ^ ((p - 1) / p) := by
        rw [hexp, Real.rpow_neg (by linarith), inv_inv]
      have hle : (1 + p * tlog z) ^ (p⁻¹ - 1) ≤ 1 := by
        rw [hexp, Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow hbase.le (by positivity))
      rw [hinv, max_eq_right (hle.trans (Real.one_le_rpow hbase.le (by positivity)))]
  · have hP'_zero : Tendsto (forwardDeriv p) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ => 1 + p * t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hp0)
      have hexp : 0 < (p - 1) / p := by positivity
      have h1 : Tendsto (fun t : ℝ => (1 + p * t) ^ (-((p - 1) / p))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hexp).comp hlin
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [forwardDeriv, if_neg (not_le.mpr ht)]
      congr 1; field_simp [hp0.ne']; ring
    have hnum : Tendsto (fun t => |forwardDeriv p t - 1|) atTop (𝓝 |(0 : ℝ) - 1|) :=
      (hP'_zero.sub tendsto_const_nhds).abs
    have hden : Tendsto (fun t => forwardDeriv p t + 1) atTop (𝓝 ((0 : ℝ) + 1)) :=
      hP'_zero.add tendsto_const_nhds
    have hdiv : Tendsto (fun t => |forwardDeriv p t - 1| / (forwardDeriv p t + 1)) atTop
        (𝓝 (|(0 : ℝ) - 1| / ((0 : ℝ) + 1))) := hnum.div hden (by norm_num)
    simpa using hdiv
  · refine ⟨1, fun t => ?_⟩
    by_cases ht : t ≤ 0
    · rw [forward_nonpos ht, forwardDeriv, if_pos ht]
      simp; linarith [Real.exp_pos t]
    · push Not at ht
      have hfp : 0 < forward p t := forward_pos hp ht
      have h1 : Real.exp (t - forward p t) ≤ Real.exp t :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : forwardDeriv p t ≤ 1 := by
        rw [forwardDeriv, if_neg (not_le.mpr ht)]
        have hbase : 1 ≤ 1 + p * t := by nlinarith
        have hexp : p⁻¹ - 1 ≤ 0 := by
          rw [sub_nonpos, inv_le_one_iff₀]; exact Or.inr hp.le
        exact Real.rpow_le_one_of_one_le_of_nonpos hbase hexp
      nlinarith [Real.exp_pos t, Real.exp_pos (t - forward p t)]

private lemma solutionWith_backward {p : ℝ} (hp : 1 < p) :
    solutionWith (stretch (backward p)) (Kg p) := by
  have hp0 : 0 < p := by positivity
  refine solutionWith_of_stretch (hasDerivAt_backward hp) continuous_backwardDeriv
    (fun t ht => backward_nonpos ht) ?_ ?_ ?_ ?_ ?_
  · have h1 : Tendsto (fun t : ℝ => ((1 + t) ^ p - 1) / p) atTop atTop := by
      have hlin : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      exact (((tendsto_rpow_atTop hp0).comp hlin).atTop_add tendsto_const_nhds).atTop_div_const hp0
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [backward, if_neg (not_le.mpr ht)]
  · intro t; simp only [backwardDeriv]
    split_ifs with h
    · norm_num
    · push Not at h; positivity
  · intro z _
    simp only [Kg, backwardDeriv]
    by_cases ht : tlog z ≤ 0
    · rw [if_pos ht, max_eq_left ht]; simp
    · push Not at ht
      rw [if_neg (not_le.mpr ht), max_eq_right ht.le]
      have hge : 1 ≤ (1 + tlog z) ^ (p - 1) :=
        Real.one_le_rpow (by linarith) (by linarith)
      rw [max_eq_left ((inv_le_one_of_one_le₀ hge).trans hge)]
  · have hP'_top : Tendsto (backwardDeriv p) atTop atTop := by
      have hlin : Tendsto (fun t : ℝ => 1 + t) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id
      have h1 : Tendsto (fun t : ℝ => (1 + t) ^ (p - 1)) atTop atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < p - 1)).comp hlin
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp [backwardDeriv, if_neg (not_le.mpr ht)]
    have h1 : Tendsto (fun t => 1 - 2 / (backwardDeriv p t + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop (hP'_top.atTop_add tendsto_const_nhds)
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hP'_top.eventually_ge_atTop 1] with t ht
    rw [abs_of_nonneg (by linarith)]
    field_simp [show backwardDeriv p t + 1 ≠ 0 by linarith]; ring
  · refine ⟨max 1 ((max 1 (p - 1)) ^ (p - 1)), fun t => ?_⟩
    by_cases ht : t ≤ 0
    · rw [backward_nonpos ht, backwardDeriv, if_pos ht]
      have hle : 1 ≤ max 1 ((max 1 (p - 1)) ^ (p - 1)) := le_max_left _ _
      simp; nlinarith [Real.exp_pos t]
    · push Not at ht
      have hbt : t ≤ backward p t := by
        simp only [backward, if_neg (not_le.mpr ht)]
        rw [le_div_iff₀ hp0]
        have hbern : 1 + p * t ≤ (1 + t) ^ p := by
          have hderiv_at : ∀ s : ℝ, 0 ≤ s →
              HasDerivAt (fun x : ℝ => (1 + x) ^ p - (1 + p * x)) (p * (1 + s) ^ (p - 1) - p) s := by
            intro s hs
            have hd1 : HasDerivAt (fun x : ℝ => 1 + x) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
            have hd2 := hd1.rpow_const (p := p) (Or.inl (by linarith : 1 + s ≠ 0))
            have hd3 : HasDerivAt (fun x : ℝ => 1 + p * x) p s := by
              simpa using ((hasDerivAt_id s).const_mul p).const_add (1 : ℝ)
            exact (hd2.sub hd3).congr_deriv (by ring)
          have hmono : MonotoneOn (fun s : ℝ => (1 + s) ^ p - (1 + p * s)) (Icc 0 t) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
            · refine ContinuousOn.sub ?_ (by fun_prop)
              exact (continuousOn_const.add continuousOn_id).rpow_const fun s hs =>
                Or.inl (by change 1 + s ≠ 0; linarith [hs.1])
            · intro s hs
              rw [interior_Icc] at hs
              exact (hderiv_at s hs.1.le).differentiableAt.differentiableWithinAt
            · intro s hs
              rw [interior_Icc] at hs
              rw [(hderiv_at s hs.1.le).deriv]
              have hge : 1 ≤ (1 + s) ^ (p - 1) := Real.one_le_rpow (by linarith [hs.1]) (by linarith)
              nlinarith
          have h0 := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
          simp at h0; linarith
        linarith
      have hexp_le : Real.exp (t - backward p t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hderiv_le : backwardDeriv p t ≤ (max 1 (p - 1)) ^ (p - 1) * Real.exp t := by
        rw [backwardDeriv, if_neg (not_le.mpr ht)]
        exact one_add_rpow_le_exp (by linarith) ht.le
      have hC1 : 1 ≤ max 1 ((max 1 (p - 1)) ^ (p - 1)) := le_max_left _ _
      have hC2 : (max 1 (p - 1)) ^ (p - 1) ≤ max 1 ((max 1 (p - 1)) ^ (p - 1)) := le_max_right _ _
      have hbd : (backwardDeriv p t + 1) / 2 ≤ max 1 ((max 1 (p - 1)) ^ (p - 1)) * (1 + Real.exp t) := by
        nlinarith [Real.exp_pos t]
      calc Real.exp (t - backward p t) * (backwardDeriv p t + 1) / 2
          = Real.exp (t - backward p t) * ((backwardDeriv p t + 1) / 2) := by ring
        _ ≤ 1 * ((backwardDeriv p t + 1) / 2) := by
            refine mul_le_mul_of_nonneg_right hexp_le ?_
            have : 0 < backwardDeriv p t := by rw [backwardDeriv, if_neg (not_le.mpr ht)]; positivity
            linarith
        _ ≤ max 1 ((max 1 (p - 1)) ^ (p - 1)) * (1 + Real.exp t) := by linarith

/-! ### Part 5: Distortion composition, `expMoment`, and `LocallyIntegrable` -/

private lemma Kg_eq_Kf_comp_g {p : ℝ} (hp : 1 < p) (z : ℂ) :
    Kg p z = Kf p (stretch (backward p) z) := by
  by_cases hz : z = 0
  · simp [hz, stretch, Kg, Kf, tlog]
  · rw [Kf, tlog_stretch hz, Kg]
    by_cases ht : tlog z ≤ 0
    · rw [backward_nonpos ht, max_eq_left ht]; simp
    · push Not at ht
      have hbp := backward_pos hp ht
      rw [max_eq_right ht.le, max_eq_right hbp.le]
      simp only [backward, if_neg (not_le.mpr ht)]
      have hp0 : p ≠ 0 := by positivity
      have h1 : 1 + p * (((1 + tlog z) ^ p - 1) / p) = (1 + tlog z) ^ p := by field_simp [hp0]; ring
      rw [h1, ← Real.rpow_mul (by linarith)]
      congr 1; field_simp [hp0]

private lemma continuousOn_Kf {p : ℝ} (hp : 1 < p) : ContinuousOn (Kf p) {0}ᶜ := by
  intro z hz
  have ht : ContinuousWithinAt tlog {0}ᶜ z :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt).neg.continuousWithinAt
  have hbase : ContinuousWithinAt (fun w => 1 + p * max 0 (tlog w)) {0}ᶜ z :=
    continuousWithinAt_const.add (continuousWithinAt_const.mul (continuousWithinAt_const.max ht))
  exact hbase.rpow_const (Or.inl (by have := le_max_left 0 (tlog z); nlinarith))

private lemma continuousOn_Kg {p : ℝ} : ContinuousOn (Kg p) {0}ᶜ := by
  intro z hz
  have ht : ContinuousWithinAt tlog {0}ᶜ z :=
    ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt).neg.continuousWithinAt
  have hbase : ContinuousWithinAt (fun w => 1 + max 0 (tlog w)) {0}ᶜ z :=
    continuousWithinAt_const.add (continuousWithinAt_const.max ht)
  exact hbase.rpow_const (Or.inl (by have := le_max_left 0 (tlog z); linarith))

private lemma expMoment_Kf {p : ℝ} (hp : 1 < p) : expMoment (Kf p) (p / (p - 1)) := by
  have hp0 : 0 < p := by positivity
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨1 / p, by positivity, ?_⟩
  have hcont : ContinuousOn (fun z => Real.exp (1 / p * (Kf p z) ^ (p / (p - 1)))) {0}ᶜ :=
    Real.continuous_exp.comp_continuousOn (((continuousOn_Kf hp).rpow_const fun z _ =>
      Or.inl (by
        simp only [Kf]
        exact (Real.rpow_pos_of_pos (by have := le_max_left 0 (tlog z); nlinarith) _).ne')).const_mul _)
  refine locallyIntegrable_of_bound hcont (Real.exp (1 / p)) fun z hz => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hKf : (Kf p z) ^ (p / (p - 1)) = 1 + p * max 0 (tlog z) := by
    rw [Kf, ← Real.rpow_mul (by have := le_max_left 0 (tlog z); nlinarith)]
    have : (p - 1) / p * (p / (p - 1)) = 1 := by field_simp [hp0.ne', hp1.ne']
    rw [this, Real.rpow_one]
  rw [hKf]
  have hexp : 1 / p * (1 + p * max 0 (tlog z)) = 1 / p + max 0 (tlog z) := by field_simp [hp0.ne']
  rw [hexp, Real.exp_add]
  have hmax : Real.exp (max 0 (tlog z)) ≤ 1 + ‖z‖⁻¹ := by
    rcases le_total 0 (tlog z) with h | h
    · rw [max_eq_right h, tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]; linarith
    · rw [max_eq_left h, Real.exp_zero]; linarith [inv_nonneg.mpr (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le

private lemma expMoment_Kg {p : ℝ} (hp : 1 < p) : expMoment (Kg p) (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨1, zero_lt_one, ?_⟩
  have hcont : ContinuousOn (fun z => Real.exp (1 * (Kg p z) ^ (1 / (p - 1)))) {0}ᶜ :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_Kg.rpow_const fun z _ =>
      Or.inl (by
        simp only [Kg]
        exact (Real.rpow_pos_of_pos (by have := le_max_left 0 (tlog z); linarith) _).ne')).const_mul _)
  refine locallyIntegrable_of_bound hcont (Real.exp 1) fun z hz => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hKg : (Kg p z) ^ (1 / (p - 1)) = 1 + max 0 (tlog z) := by
    rw [Kg, ← Real.rpow_mul (by have := le_max_left 0 (tlog z); linarith)]
    have : (p - 1) * (1 / (p - 1)) = 1 := by field_simp [hp1.ne']
    rw [this, Real.rpow_one]
  rw [hKg, one_mul, Real.exp_add]
  have hmax : Real.exp (max 0 (tlog z)) ≤ 1 + ‖z‖⁻¹ := by
    rcases le_total 0 (tlog z) with h | h
    · rw [max_eq_right h, tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]; linarith
    · rw [max_eq_left h, Real.exp_zero]; linarith [inv_nonneg.mpr (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le

private lemma locallyIntegrable_Kf {p : ℝ} (hp : 1 < p) : LocallyIntegrable (Kf p) volume := by
  refine locallyIntegrable_of_bound (continuousOn_Kf hp) p fun z hz => ?_
  have hbase : 1 ≤ 1 + p * max 0 (tlog z) := by have := le_max_left 0 (tlog z); nlinarith
  have hpos : 0 ≤ Kf p z := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hpos, Kf]
  have hle1 : (1 + p * max 0 (tlog z)) ^ ((p - 1) / p) ≤ 1 + p * max 0 (tlog z) := by
    calc (1 + p * max 0 (tlog z)) ^ ((p - 1) / p)
        ≤ (1 + p * max 0 (tlog z)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase (by rw [div_le_one (by positivity)]; linarith)
      _ = 1 + p * max 0 (tlog z) := Real.rpow_one _
  have hle2 : max 0 (tlog z) ≤ ‖z‖⁻¹ := by
    rcases le_total 0 (tlog z) with h | h
    · rw [max_eq_right h]
      have h1 : tlog z ≤ Real.exp (tlog z) := by linarith [Real.add_one_le_exp (tlog z)]
      rw [tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)] at h1
      exact h1
    · rw [max_eq_left h]; exact inv_nonneg.mpr (norm_nonneg z)
  nlinarith

private lemma locallyIntegrable_Kg {p : ℝ} (hp : 1 < p) : LocallyIntegrable (Kg p) volume := by
  refine locallyIntegrable_of_bound continuousOn_Kg ((max 1 (p - 1)) ^ (p - 1)) fun z hz => ?_
  have hmax0 : 0 ≤ max 0 (tlog z) := le_max_left 0 _
  have hpos : 0 ≤ Kg p z := Real.rpow_nonneg (by linarith) _
  rw [Real.norm_of_nonneg hpos, Kg]
  have h1 := one_add_rpow_le_exp (r := p - 1) (t := max 0 (tlog z)) (by linarith) hmax0
  have hmax : Real.exp (max 0 (tlog z)) ≤ 1 + ‖z‖⁻¹ := by
    rcases le_total 0 (tlog z) with h | h
    · rw [max_eq_right h, tlog, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hz)]; linarith
    · rw [max_eq_left h, Real.exp_zero]; linarith [inv_nonneg.mpr (norm_nonneg z)]
  exact h1.trans (mul_le_mul_of_nonneg_left hmax (by positivity))

/-! ### Part 6: Lehto condition at `z ≠ 0` and `z = 0` -/

private lemma not_integrableOn_Ioi_of_lower_bound {f : ℝ → ℝ} {A B c : ℝ}
    (hAB : A ≤ B) (hc : 0 < c) (hbound : ∀ t ∈ Ioi B, c ≤ f t) :
    ¬ IntegrableOn f (Ioi A) volume := by
  intro hint
  have hintB : IntegrableOn f (Ioi B) volume := hint.mono_set (Ioi_subset_Ioi hAB)
  have hconst : IntegrableOn (fun _ : ℝ => c) (Ioi B) volume := by
    refine hintB.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg hc.le]
    exact hbound t ht
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · exact hc.ne' (enorm_eq_zero.mp h0)
  · rw [Real.volume_Ioi] at hfin
    exact lt_irrefl _ hfin

private lemma lehtoAt_of_nonzero {K : ℂ → ℝ} (hK_cont : ContinuousOn K {0}ᶜ)
    (hK_pos : ∀ w, 0 < K w)
    (hK_rad : ∀ w₁ w₂ : ℂ, 0 < ‖w₁‖ → ‖w₁‖ ≤ ‖w₂‖ → K w₂ ≤ K w₁)
    {z : ℂ} (hz : z ≠ 0) : lehtoAt K z := by
  intro A _
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let r₀ : ℝ := ‖z‖ / 2
  have hr₀_pos : 0 < r₀ := half_pos hz_pos
  let B : ℝ := max A (-Real.log r₀)
  let M : ℝ := K (r₀ : ℂ)
  have hM_pos : 0 < M := hK_pos _
  refine not_integrableOn_Ioi_of_lower_bound (B := B) (le_max_left A _)
    (inv_pos.mpr (mul_pos Real.two_pi_pos hM_pos)) fun t ht => ?_
  have ht_log : -Real.log r₀ < t := (le_max_right A _).trans_lt ht
  have hexp_lt : Real.exp (-t) < r₀ := by
    rw [← Real.exp_log hr₀_pos]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hring : ∀ θ : ℝ, r₀ ≤ ‖z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)‖ := by
    intro θ
    have h1 : ‖(Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)‖ = Real.exp (-t) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : ‖z‖ - ‖(Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)‖ ≤
        ‖z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)‖ := by
      have := norm_sub_norm_le z (-((Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)))
      simpa using this
    rw [h1] at h2
    linarith [show r₀ = ‖z‖ / 2 from rfl]
  have hK_le : ∀ θ : ℝ, K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)) ≤ M := by
    intro θ
    refine hK_rad (r₀ : ℂ) _ ?_ ?_
    · simp [Real.norm_of_nonneg hr₀_pos.le, hr₀_pos]
    · simp only [Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      exact hring θ
  have hcont_circle : Continuous (fun θ : ℝ => K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I))) := by
    refine hK_cont.comp_continuous (by fun_prop) fun θ => ?_
    have h := hring θ
    intro h0; rw [h0, norm_zero] at h; linarith
  have hint_circle : IntegrableOn (fun θ : ℝ => K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)))
      (Icc 0 (2 * π)) volume := hcont_circle.integrableOn_Icc
  have hang_pos : 0 < angular K z t := by
    rw [angular, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun θ => (hK_pos _).le) hint_circle]
    have hsupp : Function.support (fun θ : ℝ => K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I))) = univ := by
      ext θ; simp [(hK_pos _).ne']
    rw [hsupp, univ_inter, Real.volume_Icc]
    simp [Real.pi_pos]
  have hang_le : angular K z t ≤ 2 * π * M := by
    rw [angular]
    calc ∫ θ in Icc (0 : ℝ) (2 * π), K (z + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I))
        ≤ ∫ _ in Icc (0 : ℝ) (2 * π), M :=
          setIntegral_mono_on hint_circle (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
            measurableSet_Icc fun θ _ => hK_le θ
      _ = 2 * π * M := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
          simp [Real.two_pi_pos.le]
  exact inv_anti₀ hang_pos hang_le

private lemma angular_Kf_zero {p t : ℝ} (ht : 0 ≤ t) :
    angular (Kf p) 0 t = 2 * π * (1 + p * t) ^ ((p - 1) / p) := by
  have hconst : ∀ θ : ℝ, Kf p (0 + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)) =
      (1 + p * t) ^ ((p - 1) / p) := by
    intro θ
    simp only [zero_add, Kf, tlog, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.log_exp, neg_neg, max_eq_right ht]
  simp only [angular, hconst, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  simp [Real.two_pi_pos.le]

private lemma angular_Kg_zero {p t : ℝ} (ht : 0 ≤ t) :
    angular (Kg p) 0 t = 2 * π * (1 + t) ^ (p - 1) := by
  have hconst : ∀ θ : ℝ, Kg p (0 + (Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)) =
      (1 + t) ^ (p - 1) := by
    intro θ
    simp only [zero_add, Kg, tlog, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.log_exp, neg_neg, max_eq_right ht]
  simp only [angular, hconst, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
  simp [Real.two_pi_pos.le]

private lemma lehtoAt_Kf_zero {p : ℝ} (hp : 1 < p) : lehtoAt (Kf p) 0 := by
  intro A _ hint
  let B : ℝ := max A 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hintB : IntegrableOn (fun t => (angular (Kf p) 0 t)⁻¹) (Ioi B) volume :=
    hint.mono_set (Ioi_subset_Ioi (le_max_left A 1))
  have halpha : 0 < (p - 1) / p := by positivity
  have hnot : ¬ IntegrableOn (fun t : ℝ => t ^ (-((p - 1) / p))) (Ioi B) volume := by
    rw [integrableOn_Ioi_rpow_iff hB_pos]
    push Not
    have : (p - 1) / p < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  apply hnot
  let c : ℝ := (2 * π)⁻¹ * (1 + p) ^ (-((p - 1) / p))
  have hc_pos : 0 < c := by positivity
  have hint_scaled : IntegrableOn (fun t : ℝ => c * t ^ (-((p - 1) / p))) (Ioi B) volume := by
    refine hintB.mono' ((measurable_id.pow_const _).const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := (le_max_right A 1).trans_lt ht
    have ht0 : 0 ≤ t := by linarith
    rw [angular_Kf_zero ht0]
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : 1 + p * t ≤ (1 + p) * t := by nlinarith
    have hpow : ((1 + p) * t) ^ (-((p - 1) / p)) ≤ (1 + p * t) ^ (-((p - 1) / p)) :=
      Real.rpow_le_rpow_of_nonpos (by nlinarith) hle (by linarith)
    rw [Real.mul_rpow (by positivity) ht0] at hpow
    have hrhs : (2 * π * (1 + p * t) ^ ((p - 1) / p))⁻¹ =
        (2 * π)⁻¹ * (1 + p * t) ^ (-((p - 1) / p)) := by
      rw [mul_inv, ← Real.rpow_neg (by nlinarith)]
    rw [hrhs, show c * t ^ (-((p - 1) / p)) = (2 * π)⁻¹ * ((1 + p) ^ (-((p - 1) / p)) * t ^ (-((p - 1) / p))) by
      simp only [c]; ring]
    exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr Real.two_pi_pos.le)
  have hres : IntegrableOn (fun t : ℝ => c⁻¹ * (c * t ^ (-((p - 1) / p)))) (Ioi B) volume :=
    hint_scaled.const_mul c⁻¹
  refine hres.congr_fun (fun t _ => ?_) measurableSet_Ioi
  exact inv_mul_cancel_left₀ hc_pos.ne' _

private lemma lehtoAt_Kg_zero_iff {p : ℝ} (hp : 1 < p) :
    lehtoAt (Kg p) 0 ↔ p ≤ 2 := by
  constructor
  · intro hlehto
    by_contra hgt
    push Not at hgt
    apply hlehto 0 le_rfl
    have heq : EqOn (fun t => (angular (Kg p) 0 t)⁻¹)
        (fun t => (2 * π)⁻¹ * (1 + t) ^ (-(p - 1))) (Ioi 0) := by
      intro t ht
      have ht0 : 0 < t := ht
      dsimp only
      rw [angular_Kg_zero ht0.le, mul_inv, ← Real.rpow_neg (by linarith)]
    rw [integrableOn_congr_fun heq measurableSet_Ioi]
    have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]; constructor
      · intro h; by_cases h1 : t ≤ 1; exact Or.inl ⟨h, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨h, _⟩ | h); exact h; linarith
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ => (2 * π)⁻¹ * (1 + t) ^ (-(p - 1))) (Icc 0 1) := by
        refine ContinuousOn.mul continuousOn_const ?_
        exact (continuousOn_const.add continuousOn_id).rpow_const fun t ht =>
          Or.inl (by change 1 + t ≠ 0; linarith [ht.1])
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have hrpow : IntegrableOn (fun t : ℝ => (2 * π)⁻¹ * t ^ (-(p - 1))) (Ioi 1) volume :=
        ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)).const_mul _
      refine hrpow.mono' (((measurable_const.add measurable_id).pow_const _).const_mul _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
      exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
  · intro hp2 A _ hint
    let B : ℝ := max A 1
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
    have hintB : IntegrableOn (fun t => (angular (Kg p) 0 t)⁻¹) (Ioi B) volume :=
      hint.mono_set (Ioi_subset_Ioi (le_max_left A 1))
    have hnot : ¬ IntegrableOn (fun t : ℝ => t ^ (-(p - 1))) (Ioi B) volume := by
      rw [integrableOn_Ioi_rpow_iff hB_pos]; linarith
    apply hnot
    let c : ℝ := (2 * π)⁻¹ * (2 : ℝ) ^ (-(p - 1))
    have hc_pos : 0 < c := by positivity
    have hint_scaled : IntegrableOn (fun t : ℝ => c * t ^ (-(p - 1))) (Ioi B) volume := by
      refine hintB.mono' ((measurable_id.pow_const _).const_mul _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := (le_max_right A 1).trans_lt ht
      have ht0 : 0 ≤ t := by linarith
      rw [angular_Kg_zero ht0]
      rw [Real.norm_of_nonneg (by positivity)]
      have hle : 1 + t ≤ 2 * t := by linarith
      have hpow : (2 * t) ^ (-(p - 1)) ≤ (1 + t) ^ (-(p - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hle (by linarith)
      rw [Real.mul_rpow (by norm_num) ht0] at hpow
      have hrhs : (2 * π * (1 + t) ^ (p - 1))⁻¹ = (2 * π)⁻¹ * (1 + t) ^ (-(p - 1)) := by
        rw [mul_inv, ← Real.rpow_neg (by linarith)]
      rw [hrhs, show c * t ^ (-(p - 1)) = (2 * π)⁻¹ * ((2 : ℝ) ^ (-(p - 1)) * t ^ (-(p - 1))) by
        simp only [c]; ring]
      exact mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr Real.two_pi_pos.le)
    have hres : IntegrableOn (fun t : ℝ => c⁻¹ * (c * t ^ (-(p - 1)))) (Ioi B) volume :=
      hint_scaled.const_mul c⁻¹
    refine hres.congr_fun (fun t _ => ?_) measurableSet_Ioi
    exact inv_mul_cancel_left₀ hc_pos.ne' _

private lemma main_proof :
    ∀ p : ℝ, 1 < p →
      let f := stretch (forward p)
      let g := stretch (backward p)
      LeftInverse g f ∧ RightInverse g f ∧
      solutionWith f (Kf p) ∧ solutionWith g (Kg p) ∧
      (∀ z, Kg p z = Kf p (g z)) ∧
      expMoment (Kf p) (p / (p - 1)) ∧ expMoment (Kg p) (1 / (p - 1)) ∧
      lehto (Kf p) ∧ LocallyIntegrable (Kg p) volume ∧
      (∀ z, z ≠ 0 → lehtoAt (Kg p) z) ∧
      (lehtoAt (Kg p) 0 ↔ p ≤ 2) ∧ (lehto (Kg p) ↔ p ≤ 2) := by
  intro p hp
  have hlehto_Kf_nz : ∀ z ≠ 0, lehtoAt (Kf p) z := fun z hz =>
    lehtoAt_of_nonzero (continuousOn_Kf hp)
      (fun w => Real.rpow_pos_of_pos (by have := le_max_left 0 (tlog w); nlinarith) _)
      (fun w₁ w₂ hw₁ hle => by
        simp only [Kf]
        refine Real.rpow_le_rpow (by have := le_max_left 0 (tlog w₂); nlinarith) ?_ (by positivity)
        have ht : tlog w₂ ≤ tlog w₁ := neg_le_neg (Real.log_le_log hw₁ hle)
        have hm : max 0 (tlog w₂) ≤ max 0 (tlog w₁) := max_le_max_left 0 ht
        nlinarith) hz
  have hlehto_Kg_nz : ∀ z ≠ 0, lehtoAt (Kg p) z := fun z hz =>
    lehtoAt_of_nonzero continuousOn_Kg
      (fun w => Real.rpow_pos_of_pos (by have := le_max_left 0 (tlog w); linarith) _)
      (fun w₁ w₂ hw₁ hle => by
        simp only [Kg]
        refine Real.rpow_le_rpow (by have := le_max_left 0 (tlog w₂); linarith) ?_ (by linarith)
        have ht : tlog w₂ ≤ tlog w₁ := neg_le_neg (Real.log_le_log hw₁ hle)
        have hm : max 0 (tlog w₂) ≤ max 0 (tlog w₁) := max_le_max_left 0 ht
        linarith) hz
  have hlehto_Kf : lehto (Kf p) :=
    ⟨locallyIntegrable_Kf hp, fun z => by
      by_cases hz : z = 0
      · subst hz; exact lehtoAt_Kf_zero hp
      · exact hlehto_Kf_nz z hz⟩
  have hloc_Kg : LocallyIntegrable (Kg p) volume := locallyIntegrable_Kg hp
  have hiff0 : lehtoAt (Kg p) 0 ↔ p ≤ 2 := lehtoAt_Kg_zero_iff hp
  have hiff : lehto (Kg p) ↔ p ≤ 2 := by
    constructor
    · intro h; exact hiff0.mp (h.2 0)
    · intro hp2
      refine ⟨hloc_Kg, fun z => ?_⟩
      by_cases hz : z = 0
      · subst hz; exact hiff0.mpr hp2
      · exact hlehto_Kg_nz z hz
  exact ⟨stretch_comp (fun _ => backward_forward hp),
    stretch_comp (fun _ => forward_backward hp),
    solutionWith_forward hp,
    solutionWith_backward hp,
    Kg_eq_Kf_comp_g hp,
    expMoment_Kf hp,
    expMoment_Kg hp,
    hlehto_Kf,
    hloc_Kg,
    hlehto_Kg_nz,
    hiff0,
    hiff⟩

end OMA.P_mo_280065

theorem OMA.solution : type_of% @OMA.S_mo_280065.main :=
  OMA.P_mo_280065.main_proof
