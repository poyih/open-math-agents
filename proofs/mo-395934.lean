import OMAStatements.S_mo_395934
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter MeasureTheory Set Real
open scoped Topology

namespace Proof_mo_395934

open OMA.S_mo_395934

private lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt r : ℂ) := by
  have h1 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [h1, ← Complex.ofReal_cpow hr, Real.sqrt_eq_rpow]

private lemma integrable_quad_real {c : ℝ} (hc : 0 < c) (r : ℝ) :
    Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2 + r * x)) := by
  have h : (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2 + r * x)) =
      fun x : ℝ => Real.exp (r ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (x - r / c) ^ 2) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    field_simp [hc.ne']
    ring
  rw [h]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < c / 2)).comp_sub_right (r / c)).const_mul _

private lemma integrand_split (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) (ε a b x : ℝ) :
    integrand q lam α β ζ ε a b x =
      Complex.exp (-(((ε * b ^ 2 / 2 : ℝ) : ℂ)) + Complex.I * ((β * b : ℝ) : ℂ)) *
      Complex.exp ((-(ε / 2 : ℝ) : ℂ) * (a : ℂ) ^ 2 +
        (Complex.I * ((lam * b + α : ℝ) : ℂ)) * (a : ℂ) + 0) *
      Complex.exp ((-(q b / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + ζ * (x : ℂ) + 0) := by
  unfold integrand
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_integrand_le (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) {c : ℝ} (ε : ℝ)
    (hq : ∀ b, c ≤ q b) (a b x : ℝ) :
    ‖integrand q lam α β ζ ε a b x‖ ≤
      Real.exp (-(ε / 2) * a ^ 2) * Real.exp (-(ε / 2) * b ^ 2) *
        Real.exp (-(c / 2) * x ^ 2 + ζ.re * x) := by
  unfold integrand
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre :
      (-(((ε * (a ^ 2 + b ^ 2) + q b * x ^ 2) / 2 : ℝ) : ℂ) +
        Complex.I * ((a * (lam * b + α) + β * b : ℝ) : ℂ) + ζ * (x : ℂ)).re =
      -((ε * (a ^ 2 + b ^ 2) + q b * x ^ 2) / 2) + ζ.re * x := by
    rw [Complex.add_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  nlinarith [hq b, sq_nonneg x]

private lemma part1_fubini (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ)
    (hq_cont : Continuous q) {c : ℝ} (hc : 0 < c) (hq_lb : ∀ b, c ≤ q b)
    {ε : ℝ} (hε : 0 < ε) :
    integratePhaseFirst q lam α β ζ ε = integrateQuadraticFirst q lam α β ζ ε := by
  unfold integratePhaseFirst integrateQuadraticFirst
  have h_int_a : Integrable (fun a : ℝ => Real.exp (-(ε / 2) * a ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h_int_b : Integrable (fun b : ℝ => Real.exp (-(ε / 2) * b ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  have h_int_x : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2 + ζ.re * x)) :=
    integrable_quad_real hc ζ.re
  have hswap_ax : ∀ b : ℝ,
      (∫ a : ℝ, ∫ x : ℝ, integrand q lam α β ζ ε a b x) =
      ∫ x : ℝ, ∫ a : ℝ, integrand q lam α β ζ ε a b x := by
    intro b
    have hcont_ax : Continuous (fun p : ℝ × ℝ => integrand q lam α β ζ ε p.1 b p.2) := by
      unfold integrand
      fun_prop
    have hdom_ax : Integrable
        (fun p : ℝ × ℝ => (Real.exp (-(ε / 2) * b ^ 2) * Real.exp (-(ε / 2) * p.1 ^ 2)) *
          Real.exp (-(c / 2) * p.2 ^ 2 + ζ.re * p.2)) :=
      (h_int_a.const_mul (Real.exp (-(ε / 2) * b ^ 2))).mul_prod h_int_x
    have hint_ax : Integrable (fun p : ℝ × ℝ => integrand q lam α β ζ ε p.1 b p.2) := by
      refine hdom_ax.mono' hcont_ax.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      have h := norm_integrand_le q lam α β ζ ε hq_lb p.1 b p.2
      linarith [mul_comm (Real.exp (-(ε / 2) * p.1 ^ 2)) (Real.exp (-(ε / 2) * b ^ 2))]
    exact MeasureTheory.integral_integral_swap hint_ax
  simp_rw [hswap_ax]
  have hcont_all : Continuous (fun p : (ℝ × ℝ) × ℝ => integrand q lam α β ζ ε p.2 p.1.1 p.1.2) := by
    unfold integrand
    fun_prop
  have hmeas_bx : AEStronglyMeasurable
      (fun p : ℝ × ℝ => ∫ a : ℝ, integrand q lam α β ζ ε a p.1 p.2) :=
    hcont_all.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  set Ia := ∫ a : ℝ, Real.exp (-(ε / 2) * a ^ 2)
  have hdom_bx : Integrable
      (fun p : ℝ × ℝ => (Ia * Real.exp (-(ε / 2) * p.1 ^ 2)) *
        Real.exp (-(c / 2) * p.2 ^ 2 + ζ.re * p.2)) :=
    (h_int_b.const_mul Ia).mul_prod h_int_x
  have hint_bx : Integrable (fun p : ℝ × ℝ => ∫ a : ℝ, integrand q lam α β ζ ε a p.1 p.2) := by
    refine hdom_bx.mono' hmeas_bx (ae_of_all _ fun p => ?_)
    calc ‖∫ a : ℝ, integrand q lam α β ζ ε a p.1 p.2‖
        ≤ ∫ a : ℝ, ‖integrand q lam α β ζ ε a p.1 p.2‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ a : ℝ, Real.exp (-(ε / 2) * a ^ 2) * Real.exp (-(ε / 2) * p.1 ^ 2) *
            Real.exp (-(c / 2) * p.2 ^ 2 + ζ.re * p.2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ?_
            (ae_of_all _ fun a => norm_integrand_le q lam α β ζ ε hq_lb a p.1 p.2)
          exact (h_int_a.mul_const _).mul_const _
      _ = (Ia * Real.exp (-(ε / 2) * p.1 ^ 2)) * Real.exp (-(c / 2) * p.2 ^ 2 + ζ.re * p.2) := by
          simp_rw [mul_assoc, integral_mul_const]
          rfl
  exact (MeasureTheory.integral_integral_swap hint_bx).symm

private lemma eval_inner_x (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) {c : ℝ}
    (hc : 0 < c) (hq_lb : ∀ b, c ≤ q b) (ε a b : ℝ) :
    (∫ x : ℝ, integrand q lam α β ζ ε a b x) =
      Complex.exp (-(((ε * b ^ 2 / 2 : ℝ) : ℂ)) + Complex.I * ((β * b : ℝ) : ℂ)) *
      Complex.exp ((-(ε / 2 : ℝ) : ℂ) * (a : ℂ) ^ 2 +
        (Complex.I * ((lam * b + α : ℝ) : ℂ)) * (a : ℂ) + 0) *
      ((Real.sqrt (2 * Real.pi / q b) : ℂ) * Complex.exp (ζ ^ 2 / (2 * (q b : ℂ)))) := by
  simp_rw [integrand_split, integral_const_mul]
  congr 1
  have hqb : 0 < q b := lt_of_lt_of_le hc (hq_lb b)
  have hre : ((-(q b / 2 : ℝ) : ℂ)).re < 0 := by simp; linarith
  rw [integral_cexp_quadratic hre ζ 0]
  have h1 : (Real.pi : ℂ) / -((-(q b / 2 : ℝ) : ℂ)) = ((2 * Real.pi / q b : ℝ) : ℂ) := by
    push_cast
    field_simp [hqb.ne']
  have h2 : (0 : ℂ) - ζ ^ 2 / (4 * (-(q b / 2 : ℝ) : ℂ)) = ζ ^ 2 / (2 * (q b : ℂ)) := by
    push_cast
    field_simp [hqb.ne']
    ring
  rw [h1, h2, ofReal_cpow_half (by positivity)]

private lemma eval_inner_ax (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) {c ε : ℝ}
    (hc : 0 < c) (hq_lb : ∀ b, c ≤ q b) (hε : 0 < ε) (b : ℝ) :
    (∫ a : ℝ, ∫ x : ℝ, integrand q lam α β ζ ε a b x) =
      (Real.sqrt (2 * Real.pi / ε) : ℂ) *
      Complex.exp (-(((lam * b + α) ^ 2 / (2 * ε) : ℝ) : ℂ)) *
      Complex.exp (-(((ε * b ^ 2 / 2 : ℝ) : ℂ))) *
      ((Real.sqrt (2 * Real.pi / q b) : ℂ) *
        Complex.exp (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ)))) := by
  simp_rw [eval_inner_x q lam α β ζ hc hq_lb ε _ b, integral_mul_const, integral_const_mul]
  have hre : ((-(ε / 2 : ℝ) : ℂ)).re < 0 := by simp; linarith
  rw [integral_cexp_quadratic hre (Complex.I * ((lam * b + α : ℝ) : ℂ)) 0]
  have h1 : (Real.pi : ℂ) / -((-(ε / 2 : ℝ) : ℂ)) = ((2 * Real.pi / ε : ℝ) : ℂ) := by
    push_cast
    field_simp [hε.ne']
  have h2 : (0 : ℂ) - (Complex.I * ((lam * b + α : ℝ) : ℂ)) ^ 2 / (4 * (-(ε / 2 : ℝ) : ℂ)) =
      -((((lam * b + α) ^ 2 / (2 * ε) : ℝ) : ℂ)) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hε.ne']
    rw [hI]
    ring
  rw [h1, h2, ofReal_cpow_half (by positivity)]
  rw [Complex.exp_add, Complex.exp_add]
  ring

private lemma eval_quadraticFirst_sub (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ) {c ε : ℝ}
    (hc : 0 < c) (hq_lb : ∀ b, c ≤ q b) (hlam : lam ≠ 0) (hε : 0 < ε) :
    integrateQuadraticFirst q lam α β ζ ε =
      ((Real.sqrt (2 * Real.pi) / |lam| : ℝ) : ℂ) *
      ∫ u : ℝ, ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-(ε / 2) * (-α / lam + Real.sqrt ε / |lam| * u) ^ 2) : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi / q (-α / lam + Real.sqrt ε / |lam| * u)) : ℂ) *
          Complex.exp (Complex.I * ((β * (-α / lam + Real.sqrt ε / |lam| * u) : ℝ) : ℂ) +
            ζ ^ 2 / (2 * (q (-α / lam + Real.sqrt ε / |lam| * u) : ℂ)))) := by
  unfold integrateQuadraticFirst
  simp_rw [eval_inner_ax q lam α β ζ hc hq_lb hε]
  set b₀ : ℝ := -α / lam
  set s : ℝ := Real.sqrt ε / |lam|
  have hs_pos : 0 < s := div_pos (Real.sqrt_pos.mpr hε) (abs_pos.mpr hlam)
  set F : ℝ → ℂ := fun b =>
    (Real.sqrt (2 * Real.pi / ε) : ℂ) *
      Complex.exp (-(((lam * b + α) ^ 2 / (2 * ε) : ℝ) : ℂ)) *
      Complex.exp (-(((ε * b ^ 2 / 2 : ℝ) : ℂ))) *
      ((Real.sqrt (2 * Real.pi / q b) : ℂ) *
        Complex.exp (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ))))
  have hsub : (∫ b : ℝ, F b) = s • ∫ u : ℝ, F (s * u + b₀) := by
    have h1 : (∫ u : ℝ, F (s * u + b₀)) = |s⁻¹| • ∫ y : ℝ, F (y + b₀) :=
      MeasureTheory.Measure.integral_comp_mul_left (fun y => F (y + b₀)) s
    have h2 : (∫ y : ℝ, F (y + b₀)) = ∫ b : ℝ, F b :=
      MeasureTheory.integral_add_right_eq_self F b₀
    rw [h1, h2, abs_inv, abs_of_pos hs_pos, ← smul_assoc, smul_eq_mul,
      mul_inv_cancel₀ hs_pos.ne', one_smul]
  change (∫ b : ℝ, F b) = _
  rw [hsub, Complex.real_smul, ← integral_const_mul]
  rw [← integral_const_mul]
  congr 1
  ext u
  have hcoeff : (s : ℂ) * (Real.sqrt (2 * Real.pi / ε) : ℂ) =
      ((Real.sqrt (2 * Real.pi) / |lam| : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    dsimp only [s]
    rw [Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    field_simp [(Real.sqrt_pos.mpr hε).ne', (abs_pos.mpr hlam).ne']
  have hquad : (lam * (s * u + b₀) + α) ^ 2 / (2 * ε) = (1 / 2 : ℝ) * u ^ 2 := by
    have hlin : lam * (s * u + b₀) + α = lam * (s * u) := by
      dsimp only [b₀]
      field_simp [hlam]
      ring
    rw [hlin]
    dsimp only [s]
    have hsq : (lam * (Real.sqrt ε / |lam| * u)) ^ 2 = ε * u ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hε.le, sq_abs]
      field_simp [hlam]
    rw [hsq]
    field_simp [hε.ne']
  have harg : s * u + b₀ = b₀ + s * u := add_comm _ _
  dsimp only [F]
  rw [hquad, harg]
  have hexp1 : Complex.exp (-(((1 / 2 : ℝ) * u ^ 2 : ℝ) : ℂ)) =
      ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (-(((ε * (b₀ + s * u) ^ 2 / 2 : ℝ) : ℂ))) =
      ((Real.exp (-(ε / 2) * (b₀ + s * u) ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp1, hexp2]
  calc (s : ℂ) * ((Real.sqrt (2 * Real.pi / ε) : ℂ) *
        ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
        ((Real.exp (-(ε / 2) * (b₀ + s * u) ^ 2) : ℝ) : ℂ) *
        ((Real.sqrt (2 * Real.pi / q (b₀ + s * u)) : ℂ) *
          Complex.exp (Complex.I * ((β * (b₀ + s * u) : ℝ) : ℂ) +
            ζ ^ 2 / (2 * (q (b₀ + s * u) : ℂ)))))
      = ((s : ℂ) * (Real.sqrt (2 * Real.pi / ε) : ℂ)) *
        (((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
          ((Real.exp (-(ε / 2) * (b₀ + s * u) ^ 2) : ℝ) : ℂ) *
          ((Real.sqrt (2 * Real.pi / q (b₀ + s * u)) : ℂ) *
            Complex.exp (Complex.I * ((β * (b₀ + s * u) : ℝ) : ℂ) +
              ζ ^ 2 / (2 * (q (b₀ + s * u) : ℂ))))) := by ring
    _ = _ := by rw [hcoeff]

private lemma part2_tendsto (q : ℝ → ℝ) (lam α β : ℝ) (ζ : ℂ)
    (hq_cont : Continuous q) {c : ℝ} (hc : 0 < c) (hq_lb : ∀ b, c ≤ q b)
    (hlam : lam ≠ 0) :
    let b₀ := -α / lam
    Tendsto (integratePhaseFirst q lam α β ζ) (𝓝[Ioi 0] (0 : ℝ))
      (𝓝 (((2 * Real.pi / |lam| * Real.sqrt (2 * Real.pi / q b₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * b₀ : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b₀ : ℂ))))) := by
  intro b₀
  set g : ℝ → ℂ := fun b =>
    (Real.sqrt (2 * Real.pi / q b) : ℂ) *
      Complex.exp (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ)))
  set F : ℝ → ℝ → ℂ := fun ε u =>
    ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) *
      ((Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2) : ℝ) : ℂ) *
      g (b₀ + Real.sqrt ε / |lam| * u)
  set F0 : ℝ → ℂ := fun u =>
    ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) * g b₀
  have hev : (fun ε => integratePhaseFirst q lam α β ζ ε) =ᶠ[𝓝[Ioi 0] 0]
      (fun ε => ((Real.sqrt (2 * Real.pi) / |lam| : ℝ) : ℂ) * ∫ u : ℝ, F ε u) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [part1_fubini q lam α β ζ hq_cont hc hq_lb hε,
      eval_quadraticFirst_sub q lam α β ζ hc hq_lb hlam hε]
  rw [tendsto_congr' hev]
  set C0 : ℝ := Real.sqrt (2 * Real.pi / c) * Real.exp (|(ζ ^ 2).re| / (2 * c))
  set bound : ℝ → ℝ := fun u => C0 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)
  have hbound_int : Integrable bound :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C0
  have hg_cont : Continuous g := by
    have hq_ne : ∀ b, (q b : ℂ) ≠ 0 := fun b =>
      Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hc (hq_lb b)).ne'
    have h2q_ne : ∀ b, 2 * (q b : ℂ) ≠ 0 := fun b => mul_ne_zero two_ne_zero (hq_ne b)
    have h1 : Continuous (fun b : ℝ => (Real.sqrt (2 * Real.pi / q b) : ℂ)) := by
      refine Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
      exact continuous_const.div hq_cont (fun b => (lt_of_lt_of_le hc (hq_lb b)).ne')
    have h2 : Continuous (fun b : ℝ =>
        Complex.exp (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ)))) := by
      refine Complex.continuous_exp.comp (Continuous.add ?_ ?_)
      · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
      · exact continuous_const.div (continuous_const.mul (Complex.continuous_ofReal.comp hq_cont)) h2q_ne
    exact h1.mul h2
  have hg_bound : ∀ b : ℝ, ‖g b‖ ≤ C0 := by
    intro b
    have hqb : 0 < q b := lt_of_lt_of_le hc (hq_lb b)
    dsimp only [g, C0]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
    have hsq_le : Real.sqrt (2 * Real.pi / q b) ≤ Real.sqrt (2 * Real.pi / c) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by positivity) hc (hq_lb b))
    have hre_eq : (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ))).re =
        (ζ ^ 2).re / (2 * q b) := by
      have hdiv : ζ ^ 2 / (2 * (q b : ℂ)) = ζ ^ 2 / (((2 * q b : ℝ) : ℂ)) := by push_cast; rfl
      rw [Complex.add_re, hdiv, Complex.div_ofReal_re]
      simp [Complex.mul_re]
    have hexp_le : Real.exp (Complex.I * ((β * b : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b : ℂ))).re ≤
        Real.exp (|(ζ ^ 2).re| / (2 * c)) := by
      rw [hre_eq]
      apply Real.exp_le_exp.mpr
      calc (ζ ^ 2).re / (2 * q b)
          ≤ |(ζ ^ 2).re| / (2 * q b) := div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |(ζ ^ 2).re| / (2 * c) :=
            div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith [hq_lb b])
    exact mul_le_mul hsq_le hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have htend_int : Tendsto (fun ε => ∫ u : ℝ, F ε u) (𝓝[Ioi 0] 0) (𝓝 (∫ u : ℝ, F0 u)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun ε => ?_
      have hcont_u : Continuous (F ε) := by
        dsimp only [F]
        refine (Continuous.mul ?_ ?_).mul ?_
        · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
        · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
        · exact hg_cont.comp (by fun_prop)
      exact hcont_u.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine ae_of_all _ fun u => ?_
      dsimp only [F, bound]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_le1 : Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith [sq_nonneg (b₀ + Real.sqrt ε / |lam| * u)]
      have h1 : Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
          Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2) ≤
          Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
        nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * u ^ 2)]
      calc Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
            Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2) *
            ‖g (b₀ + Real.sqrt ε / |lam| * u)‖
          ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) * C0 :=
            mul_le_mul h1 (hg_bound _) (norm_nonneg _) (Real.exp_pos _).le
        _ = C0 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := mul_comm _ _
    · refine ae_of_all _ fun u => ?_
      dsimp only [F, F0]
      have hsqrt0 : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[Ioi 0] 0) (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa only [Real.sqrt_zero] using h
      have harg : Tendsto (fun ε : ℝ => b₀ + Real.sqrt ε / |lam| * u) (𝓝[Ioi 0] 0) (𝓝 b₀) := by
        have h := (tendsto_const_nhds (x := b₀)).add ((hsqrt0.div_const |lam|).mul_const u)
        simpa only [zero_div, zero_mul, add_zero] using h
      have hexp1 : Tendsto
          (fun ε : ℝ => ((Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2) : ℝ) : ℂ))
          (𝓝[Ioi 0] 0) (𝓝 (1 : ℂ)) := by
        have h0 : Tendsto (fun ε : ℝ => -(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2)
            (𝓝[Ioi 0] 0) (𝓝 0) := by
          have hid : Tendsto (fun ε : ℝ => ε) (𝓝[Ioi 0] 0) (𝓝 0) :=
            tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          have h := (hid.div_const 2).neg.mul (harg.pow 2)
          simpa only [zero_div, neg_zero, zero_mul] using h
        have h1 : Tendsto (fun ε : ℝ => Real.exp (-(ε / 2) * (b₀ + Real.sqrt ε / |lam| * u) ^ 2))
            (𝓝[Ioi 0] 0) (𝓝 1) := by
          have h1' := (Real.continuous_exp.tendsto 0).comp h0
          rw [Real.exp_zero] at h1'
          exact h1'
        have h2 := (Complex.continuous_ofReal.tendsto 1).comp h1
        rw [Complex.ofReal_one] at h2
        exact h2
      have hg_lim : Tendsto (fun ε : ℝ => g (b₀ + Real.sqrt ε / |lam| * u))
          (𝓝[Ioi 0] 0) (𝓝 (g b₀)) :=
        (hg_cont.tendsto b₀).comp harg
      have hmul := ((tendsto_const_nhds (x := ((Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ))).mul
        hexp1).mul hg_lim
      simpa only [mul_one] using hmul
  have hF0 : (∫ u : ℝ, F0 u) = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ) * g b₀ := by
    dsimp only [F0]
    rw [integral_mul_const]
    congr 1
    have hclm := Complex.ofRealCLM.integral_comp_comm
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))
    change (∫ u : ℝ, Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * u ^ 2))) = _
    rw [hclm]
    change ((∫ u : ℝ, Real.exp (-(1 / 2 : ℝ) * u ^ 2) : ℝ) : ℂ) = _
    congr 1
    have hgauss := integral_gaussian (1 / 2 : ℝ)
    have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    simpa only [hpi] using hgauss
  have hlim_eq : ((Real.sqrt (2 * Real.pi) / |lam| : ℝ) : ℂ) * (∫ u : ℝ, F0 u) =
      ((2 * Real.pi / |lam| * Real.sqrt (2 * Real.pi / q b₀) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((β * b₀ : ℝ) : ℂ) + ζ ^ 2 / (2 * (q b₀ : ℂ))) := by
    rw [hF0]
    dsimp only [g]
    rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [← hlim_eq]
  exact htend_int.const_mul _

end Proof_mo_395934

theorem OMA.solution : type_of% @OMA.S_mo_395934.main := by
  intro q lam α β ζ hq_cont ⟨c, hc, hq_lb⟩ hlam
  exact ⟨fun ε hε => Proof_mo_395934.part1_fubini q lam α β ζ hq_cont hc hq_lb hε,
    Proof_mo_395934.part2_tendsto q lam α β ζ hq_cont hc hq_lb hlam⟩
