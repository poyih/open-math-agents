import OMAStatements.S_mo_268081

open Filter Topology Polynomial MeasureTheory Laplacian InnerProductSpace
open scoped ContDiff

namespace OMA.S_mo_268081

private lemma part1 (m : ℕ) (hm : 2 ≤ m) (x y : ℂ) :
    y ^ m = x ^ (m + 1) ↔ ∃ t : ℂ, x = t ^ m ∧ y = t ^ (m + 1) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        have : y ^ m = 0 := by simpa [zero_pow (by omega : m + 1 ≠ 0)] using h
        exact eq_zero_of_pow_eq_zero this
      subst hy
      exact ⟨0, by simp [zero_pow (by omega : m ≠ 0)], by simp [zero_pow (by omega : m + 1 ≠ 0)]⟩
    · refine ⟨y / x, ?_, ?_⟩
      · rw [div_pow, h, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero m hx)]
      · rw [pow_succ, div_pow, h, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero m hx),
            mul_div_cancel₀ _ hx]
  · rintro ⟨t, rfl, rfl⟩
    rw [← pow_mul, ← pow_mul, mul_comm]

private lemma part2 (m : ℕ) (hm : 2 ≤ m) :
    ¬ IsIntegrallyClosed (Algebra.adjoin ℂ ({X ^ m, X ^ (m + 1)} : Set ℂ[X])) := by
  set A : Subalgebra ℂ ℂ[X] := Algebra.adjoin ℂ ({X ^ m, X ^ (m + 1)} : Set ℂ[X])
  intro hIC
  have hXm : (X : ℂ[X]) ^ m ∈ A := Algebra.subset_adjoin (by simp)
  have hXm1 : (X : ℂ[X]) ^ (m + 1) ∈ A := Algebra.subset_adjoin (by simp)
  set a : A := ⟨X ^ m, hXm⟩
  set b : A := ⟨X ^ (m + 1), hXm1⟩
  have ha_ne : a ≠ 0 := by
    intro h
    have : (X : ℂ[X]) ^ m = 0 := congrArg Subtype.val h
    exact pow_ne_zero m X_ne_zero this
  set q : FractionRing A := algebraMap A (FractionRing A) b / algebraMap A (FractionRing A) a
  have ha_nz : algebraMap A (FractionRing A) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))).mpr ha_ne
  have hqm : q ^ m = algebraMap A (FractionRing A) a := by
    have hpow : b ^ m = a ^ (m + 1) := by
      ext
      simp only [a, b, SubmonoidClass.coe_pow]
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [div_pow, ← map_pow, ← map_pow, hpow, pow_succ, map_mul, map_pow,
        mul_div_cancel_left₀ _ (pow_ne_zero m ha_nz)]
  have hq_int : IsIntegral A q := by
    refine ⟨Polynomial.X ^ m - Polynomial.C a, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C a (by omega)
    · simp [hqm]
  obtain ⟨r, hr⟩ := hIC.isIntegral_iff.mp hq_int
  have hba : r * a = b := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_mul, hr]
    exact div_mul_cancel₀ _ ha_nz
  have hrval : r.1 = (X : ℂ[X]) := by
    have hmul : r.1 * (X : ℂ[X]) ^ m = (X : ℂ[X]) ^ (m + 1) := by
      have := congrArg Subtype.val hba
      simpa [a, b] using this
    rw [pow_succ, mul_comm ((X : ℂ[X]) ^ m)] at hmul
    exact mul_right_cancel₀ (pow_ne_zero m X_ne_zero) hmul
  let S : Subalgebra ℂ ℂ[X] :=
    { carrier := {p : ℂ[X] | p.coeff 1 = 0}
      mul_mem' := by
        intro p q hp hq
        change (p * q).coeff 1 = 0
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
        have hp' : p.coeff 1 = 0 := hp
        have hq' : q.coeff 1 = 0 := hq
        simp [hp', hq']
      one_mem' := by change (1 : ℂ[X]).coeff 1 = 0; simp [Polynomial.coeff_one]
      add_mem' := by
        intro p q hp hq
        change (p + q).coeff 1 = 0
        have hp' : p.coeff 1 = 0 := hp
        have hq' : q.coeff 1 = 0 := hq
        simp [hp', hq']
      zero_mem' := by change (0 : ℂ[X]).coeff 1 = 0; simp
      algebraMap_mem' := fun c => by change (Polynomial.C c).coeff 1 = 0; simp }
  have hAS : A ≤ S := Algebra.adjoin_le (by
    rintro p (rfl | rfl)
    · change ((X : ℂ[X]) ^ m).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
      omega
    · change ((X : ℂ[X]) ^ (m + 1)).coeff 1 = 0
      simp [Polynomial.coeff_X_pow]
      omega)
  have hrS : r.1.coeff 1 = 0 := hAS r.2
  rw [hrval] at hrS
  simp at hrS

private lemma part3 (m : ℕ) (hm : 2 ≤ m) (x y z : ℂ) (h : y ^ m * z = x ^ (m + 1)) :
    regular m x y z ↔ y ≠ 0 := by
  constructor
  · rintro ⟨_, hgrad⟩ hy
    subst hy
    have hxm1 : x ^ (m + 1) = 0 := by
      simpa [zero_pow (by omega : m ≠ 0)] using h.symm
    have hx : x = 0 := eq_zero_of_pow_eq_zero hxm1
    subst hx
    simp [zero_pow (by omega : m ≠ 0), zero_pow (by omega : m - 1 ≠ 0)] at hgrad
  · intro hy
    exact ⟨h, Or.inr (Or.inr (pow_ne_zero m hy))⟩

private lemma part4 (a x y z v : ℂ) (ha : a ≠ 0) :
    sqNorm (a * x) (a * y) (a * z) (a ^ 2 * v) = sqNorm x y z v := by
  unfold sqNorm fsSum
  have ha0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  simp only [norm_mul, norm_pow, mul_pow]
  have hfs : ‖a‖ ^ 2 * ‖x‖ ^ 2 + ‖a‖ ^ 2 * ‖y‖ ^ 2 + ‖a‖ ^ 2 * ‖z‖ ^ 2 =
      ‖a‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by ring
  rw [hfs]
  have hnum : (‖a‖ ^ 2) ^ 2 * ‖v‖ ^ 2 = (‖a‖ ^ 2 * ‖a‖ ^ 2) * ‖v‖ ^ 2 := by ring
  have hden : ‖a‖ ^ 2 * ‖y‖ ^ 2 * (‖a‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2)) =
      (‖a‖ ^ 2 * ‖a‖ ^ 2) * (‖y‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 ha0) (pow_ne_zero 2 ha0))]

private lemma contDiffAt_norm_sq {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    ContDiffAt ℝ ∞ (fun t => ‖f t‖ ^ 2) p := by
  have hfR : ContDiffAt ℝ ∞ f p := hf.contDiffAt.restrict_scalars ℝ
  have : (fun t => ‖f t‖ ^ 2) = (fun t => (f t).re ^ 2 + (f t).im ^ 2) := by
    ext t
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [this]
  have hre : ContDiffAt ℝ ∞ (fun t => (f t).re) p := Complex.reCLM.contDiff.contDiffAt.comp p hfR
  have him : ContDiffAt ℝ ∞ (fun t => (f t).im) p := Complex.imCLM.contDiff.contDiffAt.comp p hfR
  exact (hre.pow 2).add (him.pow 2)

private lemma laplacian_add_at {f g : ℂ → ℝ} {p : ℂ}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    Δ (fun t => f t + g t) p = Δ f p + Δ g p := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have hadd : iteratedFDeriv ℝ 2 (f + g) p = iteratedFDeriv ℝ 2 f p + iteratedFDeriv ℝ 2 g p :=
    iteratedFDeriv_add_apply hf hg
  change (iteratedFDeriv ℝ 2 (f + g) p ![1, 1] + iteratedFDeriv ℝ 2 (f + g) p ![Complex.I, Complex.I]) = _
  rw [hadd]
  simp only [add_apply]
  ring

private lemma part5 (m : ℕ) (hm : 2 ≤ m) (x y z v : ℂ → ℂ) (p : ℂ)
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) (hz : AnalyticAt ℂ z p) (hv : AnalyticAt ℂ v p)
    (hreg : regular m (x p) (y p) (z p)) (hvp : v p ≠ 0) :
    0 < sqNorm (x p) (y p) (z p) (v p) ∧
    ContDiffAt ℝ ∞ (fun t => sqNorm (x t) (y t) (z t) (v t)) p ∧
    Δ (fun t => -Real.log (sqNorm (x t) (y t) (z t) (v t))) p =
      Δ (fun t => Real.log (fsSum (x t) (y t) (z t))) p := by
  have hyp : y p ≠ 0 := (part3 m hm (x p) (y p) (z p) hreg.1).mp hreg
  have hypos : 0 < ‖y p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hyp)
  have hvpos : 0 < ‖v p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvp)
  have hfspos : 0 < fsSum (x p) (y p) (z p) := by
    unfold fsSum
    positivity
  have hsqpos : 0 < sqNorm (x p) (y p) (z p) (v p) := div_pos hvpos (mul_pos hypos hfspos)
  have hfsCD : ContDiffAt ℝ ∞ (fun t => fsSum (x t) (y t) (z t)) p :=
    ((contDiffAt_norm_sq hx).add (contDiffAt_norm_sq hy)).add (contDiffAt_norm_sq hz)
  have hdenCD : ContDiffAt ℝ ∞ (fun t => ‖y t‖ ^ 2 * fsSum (x t) (y t) (z t)) p :=
    (contDiffAt_norm_sq hy).mul hfsCD
  have hsqCD : ContDiffAt ℝ ∞ (fun t => sqNorm (x t) (y t) (z t) (v t)) p :=
    (contDiffAt_norm_sq hv).div hdenCD (mul_pos hypos hfspos).ne'
  refine ⟨hsqpos, hsqCD, ?_⟩
  have hy_ev : ∀ᶠ t in 𝓝 p, y t ≠ 0 := hy.continuousAt.eventually_ne hyp
  have hv_ev : ∀ᶠ t in 𝓝 p, v t ≠ 0 := hv.continuousAt.eventually_ne hvp
  have heq : (fun t => -Real.log (sqNorm (x t) (y t) (z t) (v t))) =ᶠ[𝓝 p]
      (fun t => Real.log (fsSum (x t) (y t) (z t)) +
        ((2 : ℝ) * Real.log ‖y t‖ - (2 : ℝ) * Real.log ‖v t‖)) := by
    filter_upwards [hy_ev, hv_ev] with t hyt hvt
    have hyn : 0 < ‖y t‖ := norm_pos_iff.mpr hyt
    have hvn : 0 < ‖v t‖ := norm_pos_iff.mpr hvt
    have hfsn : 0 < fsSum (x t) (y t) (z t) := by unfold fsSum; positivity
    unfold sqNorm
    rw [Real.log_div (pow_pos hvn 2).ne' (mul_pos (pow_pos hyn 2) hfsn).ne',
        Real.log_mul (pow_pos hyn 2).ne' hfsn.ne',
        Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [(InnerProductSpace.laplacian_congr_nhds heq).self_of_nhds]
  have hlogfsCD : ContDiffAt ℝ 2 (fun t => Real.log (fsSum (x t) (y t) (z t))) p :=
    ((Real.contDiffAt_log.mpr hfspos.ne').comp p hfsCD).of_le (WithTop.coe_le_coe.mpr le_top)
  have hHy : HarmonicAt (fun t => Real.log ‖y t‖) p := hy.harmonicAt_log_norm hyp
  have hHv : HarmonicAt (fun t => Real.log ‖v t‖) p := hv.harmonicAt_log_norm hvp
  have hHdiff : HarmonicAt (fun t => (2 : ℝ) * Real.log ‖y t‖ - (2 : ℝ) * Real.log ‖v t‖) p := by
    have h1 : HarmonicAt (fun t => (2 : ℝ) • Real.log ‖y t‖) p := hHy.const_smul
    have h2 : HarmonicAt (fun t => (2 : ℝ) • Real.log ‖v t‖) p := hHv.const_smul
    change HarmonicAt ((fun t => (2 : ℝ) • Real.log ‖y t‖) - (fun t => (2 : ℝ) • Real.log ‖v t‖)) p
    exact h1.sub h2
  rw [laplacian_add_at hlogfsCD hHdiff.1]
  have h0 : Δ (fun t => (2 : ℝ) * Real.log ‖y t‖ - (2 : ℝ) * Real.log ‖v t‖) p = 0 :=
    hHdiff.2.self_of_nhds
  rw [h0, add_zero]

private lemma fsSum_one_pos (a b : ℂ) : 0 < fsSum a b 1 := by
  unfold fsSum
  simp only [norm_one, one_pow]
  positivity

private lemma part6 (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun t : ℂ => sqNorm (t ^ m) (t ^ (m + 1)) 1 1) (𝓝[≠] 0) atTop := by
  have hden_tend : Tendsto (fun t : ℂ => ‖t ^ (m + 1)‖ ^ 2 * fsSum (t ^ m) (t ^ (m + 1)) 1)
      (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Continuous (fun t : ℂ => ‖t ^ (m + 1)‖ ^ 2 * fsSum (t ^ m) (t ^ (m + 1)) 1) := by
        unfold fsSum
        fun_prop
      have h0 : ‖(0 : ℂ) ^ (m + 1)‖ ^ 2 * fsSum ((0 : ℂ) ^ m) ((0 : ℂ) ^ (m + 1)) 1 = 0 := by
        simp [zero_pow (by omega : m + 1 ≠ 0)]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht
      exact mul_pos (pow_pos (by simp [htn]) 2) (fsSum_one_pos _ _)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hden_tend
  refine hinv.congr' (Eventually.of_forall fun t => ?_)
  unfold sqNorm
  simp [one_div]

private lemma integrableOn_log_norm_ball :
    IntegrableOn (fun t : ℂ => Real.log ‖t‖) (Metric.ball (0 : ℂ) 1) volume := by
  have hIoo_pos : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have hIoo_abs : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 1) volume := by
    have h1 : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume := by
      refine hIoo_pos.congr_fun (fun x hx => ?_) measurableSet_Ioo
      rw [abs_of_pos hx.1]
    have h2 : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 0) volume := by
      have hneg := h1.comp_neg
      have hpre : -(Set.Ioo (0 : ℝ) 1) = Set.Ioo (-1 : ℝ) 0 := by
        rw [Set.neg_Ioo]; norm_num
      rw [hpre] at hneg
      simpa [abs_neg] using hneg
    have h3 : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ))) (Set.Ioo (-1) 0 ∪ Set.Ioo 0 1) volume :=
      h2.union h1
    have hae : (Set.Ioo (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1 : Set ℝ) := by
      have hdiff : Set.Ioo (-1 : ℝ) 1 \ (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) ⊆ ({0} : Set ℝ) := by
        intro x hx
        simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, not_or] at hx
        simp only [Set.mem_singleton_iff]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hx.2.1 ⟨hx.1.1, hlt⟩
        · exact hx.2.2 ⟨hgt, hx.1.2⟩
      have hsub : (Set.Ioo (-1 : ℝ) 0 ∪ Set.Ioo 0 1) \ Set.Ioo (-1 : ℝ) 1 = ∅ := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩
        · exact hnot ⟨h1, by linarith⟩
        · exact hnot ⟨by linarith, h2⟩
      exact MeasureTheory.ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton 0), by simp [hsub]⟩
    exact h3.congr_set_ae hae
  have hprod : IntegrableOn (fun p : ℝ × ℝ => |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))
      (Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hIoo_abs.mul_prod hIoo_abs
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hdom : IntegrableOn (fun t : ℂ => |t.re| ^ (-(1 / 2 : ℝ)) * |t.im| ^ (-(1 / 2 : ℝ)))
      (Metric.ball (0 : ℂ) 1) volume := by
    have hpre : IntegrableOn (fun t : ℂ => |t.re| ^ (-(1 / 2 : ℝ)) * |t.im| ^ (-(1 / 2 : ℝ)))
        (Complex.measurableEquivRealProd ⁻¹' (Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1)) volume := by
      have := hmp.integrableOn_comp_preimage (Complex.measurableEquivRealProd.measurableEmbedding)
        (f := fun p : ℝ × ℝ => |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (-(1 / 2 : ℝ)))
        (s := Set.Ioo (-1) 1 ×ˢ Set.Ioo (-1) 1)
      exact this.mpr hprod
    refine hpre.mono_set ?_
    intro t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Complex.measurableEquivRealProd_apply]
    have hre : |t.re| < 1 := (Complex.abs_re_le_norm t).trans_lt ht
    have him : |t.im| < 1 := (Complex.abs_im_le_norm t).trans_lt ht
    exact ⟨abs_lt.mp hre, abs_lt.mp him⟩
  have hmeas : AEStronglyMeasurable (fun t : ℂ => Real.log ‖t‖) (volume.restrict (Metric.ball 0 1)) :=
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable
  have haxes_zero : volume ({t : ℂ | t.re = 0} ∪ {t : ℂ | t.im = 0}) = 0 := by
    have h1 : volume {t : ℂ | t.re = 0} = 0 := by
      have : {t : ℂ | t.re = 0} = Complex.measurableEquivRealProd ⁻¹' ({0} ×ˢ Set.univ) := by
        ext t; simp [Complex.measurableEquivRealProd_apply]
      rw [this, hmp.measure_preimage (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet]
      simp [Measure.volume_eq_prod, Measure.prod_prod]
    have h2 : volume {t : ℂ | t.im = 0} = 0 := by
      have : {t : ℂ | t.im = 0} = Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ {0}) := by
        ext t; simp [Complex.measurableEquivRealProd_apply]
      rw [this, hmp.measure_preimage (MeasurableSet.prod MeasurableSet.univ (measurableSet_singleton 0)).nullMeasurableSet]
      simp [Measure.volume_eq_prod, Measure.prod_prod]
    exact measure_union_null h1 h2
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr haxes_zero)] with t ht hnotax
  rw [Metric.mem_ball, dist_zero_right] at ht
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnotax
  have hre_pos : 0 < |t.re| := abs_pos.mpr hnotax.1
  have him_pos : 0 < |t.im| := abs_pos.mpr hnotax.2
  have ht_pos : 0 < ‖t‖ := lt_of_lt_of_le hre_pos (Complex.abs_re_le_norm t)
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos ht_pos.le ht.le)]
  have hlog_le : -Real.log ‖t‖ ≤ ‖t‖⁻¹ := by
    rw [← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)]
  have hamgm : |t.re| * |t.im| ≤ ‖t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have : 0 ≤ (|t.re| - |t.im|) ^ 2 := sq_nonneg _
    have h1 : |t.re| ^ 2 = t.re * t.re := by rw [sq_abs, sq]
    have h2 : |t.im| ^ 2 = t.im * t.im := by rw [sq_abs, sq]
    nlinarith
  have hsqrt : (|t.re| * |t.im|) ^ (1 / 2 : ℝ) ≤ ‖t‖ := by
    have h1 : ((|t.re| * |t.im|) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = |t.re| * |t.im| := by
      rw [← Real.rpow_mul (mul_pos hre_pos him_pos).le]; norm_num
    have h2 : ‖t‖ ^ (2 : ℝ) = ‖t‖ ^ 2 := by norm_cast
    rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg (mul_pos hre_pos him_pos).le _) ht_pos.le
        (by norm_num : (0 : ℝ) < 2), h1, h2]
    exact hamgm
  have hinv_le : ‖t‖⁻¹ ≤ |t.re| ^ (-(1 / 2 : ℝ)) * |t.im| ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hre_pos.le him_pos.le, Real.rpow_neg (mul_pos hre_pos him_pos).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hre_pos him_pos) _) hsqrt
  exact hlog_le.trans hinv_le

private lemma part7 (m : ℕ) (_hm : 2 ≤ m) :
    IntegrableOn (fun t : ℂ => Real.log (sqNorm (t ^ m) (t ^ (m + 1)) 1 1))
      (Metric.ball 0 1) volume := by
  have h1 : IntegrableOn (fun t : ℂ => -((2 * (m + 1) : ℕ) : ℝ) * Real.log ‖t‖)
      (Metric.ball 0 1) volume :=
    integrableOn_log_norm_ball.const_mul _
  have h2 : IntegrableOn (fun t : ℂ => -Real.log (fsSum (t ^ m) (t ^ (m + 1)) 1))
      (Metric.ball 0 1) volume := by
    have hcont : Continuous (fun t : ℂ => -Real.log (fsSum (t ^ m) (t ^ (m + 1)) 1)) := by
      refine Continuous.neg (Continuous.log ?_ ?_)
      · unfold fsSum; fun_prop
      · intro t; exact (fsSum_one_pos _ _).ne'
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hsum := h1.add h2
  refine hsum.congr_fun_ae ?_
  have hzero : volume ({(0 : ℂ)} : Set ℂ) = 0 := measure_singleton 0
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr hzero)] with t ht
  simp only [Set.mem_singleton_iff] at ht
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have hfs : 0 < fsSum (t ^ m) (t ^ (m + 1)) 1 := fsSum_one_pos _ _
  unfold sqNorm
  simp only [Pi.add_apply, norm_one, one_pow, norm_pow]
  rw [← pow_mul, mul_comm (m + 1) 2, Real.log_div one_ne_zero (mul_pos (pow_pos htn _) hfs).ne',
      Real.log_one, zero_sub, Real.log_mul (pow_pos htn _).ne' hfs.ne', Real.log_pow]
  ring

end OMA.S_mo_268081

theorem OMA.solution : type_of% @OMA.S_mo_268081.main := fun m hm =>
  ⟨OMA.S_mo_268081.part1 m hm,
   OMA.S_mo_268081.part2 m hm,
   OMA.S_mo_268081.part3 m hm,
   OMA.S_mo_268081.part4,
   OMA.S_mo_268081.part5 m hm,
   OMA.S_mo_268081.part6 m hm,
   OMA.S_mo_268081.part7 m hm⟩
