import OMAStatements.S_mo_120435

open scoped BigOperators Matrix

namespace OMA.P_mo_120435

open OMA.S_mo_120435

private lemma dotProduct_mulVec_transpose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (θ : Fin n → ℝ) :
    θ ⬝ᵥ (Bᵀ *ᵥ u) = u ⬝ᵥ (B *ᵥ θ) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma galerkin_derivs {m n : ℕ} (side : Heating) (pr ra : ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (u fu : ℝ → Fin m → ℝ) (θ fθ : ℝ → Fin n → ℝ)
    (hG : GalerkinEvolution side pr ra A D B u fu θ fθ) (t : ℝ) :
    HasDerivAt (fun s => normSquared (u s))
      (2 * pr * (-diffusion A (u t) + ra * coupling B (u t) (θ t))) t ∧
    HasDerivAt (fun s => normSquared (θ s))
      (2 * (-diffusion D (θ t) + side.sign * coupling B (u t) (θ t))) t := by
  rcases hG with ⟨hfu, hfθ, hdu, hdθ⟩
  constructor
  · have h1 : HasDerivAt (fun s => ∑ i : Fin m, (u s i) ^ 2)
        (∑ i : Fin m, ((2 : ℕ) : ℝ) * (u t i) ^ (2 - 1) *
          (pr * (-(A *ᵥ u t) i + ra * (B *ᵥ θ t) i) + fu t i)) t :=
      HasDerivAt.fun_sum fun i _ => (hdu t i).pow 2
    refine h1.congr_deriv ?_
    have hu0 : ∑ i : Fin m, u t i * fu t i = 0 := hfu t
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, diffusion, coupling, dotProduct]
    have hsum :
        ∑ i : Fin m, 2 * u t i * (pr * (-(A *ᵥ u t) i + ra * (B *ᵥ θ t) i) + fu t i) =
        2 * pr * (-(∑ i : Fin m, u t i * (A *ᵥ u t) i) +
          ra * (∑ i : Fin m, u t i * (B *ᵥ θ t) i)) +
        2 * (∑ i : Fin m, u t i * fu t i) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, hu0]
    ring
  · have h2 : HasDerivAt (fun s => ∑ j : Fin n, (θ s j) ^ 2)
        (∑ j : Fin n, ((2 : ℕ) : ℝ) * (θ t j) ^ (2 - 1) *
          (-(D *ᵥ θ t) j + side.sign * (Bᵀ *ᵥ u t) j + fθ t j)) t :=
      HasDerivAt.fun_sum fun j _ => (hdθ t j).pow 2
    refine h2.congr_deriv ?_
    have hθ0 : ∑ j : Fin n, θ t j * fθ t j = 0 := hfθ t
    have hBt : ∑ j : Fin n, θ t j * (Bᵀ *ᵥ u t) j = ∑ i : Fin m, u t i * (B *ᵥ θ t) i :=
      dotProduct_mulVec_transpose B (u t) (θ t)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, diffusion, coupling, dotProduct]
    have hsum :
        ∑ j : Fin n, 2 * θ t j * (-(D *ᵥ θ t) j + side.sign * (Bᵀ *ᵥ u t) j + fθ t j) =
        2 * (-(∑ j : Fin n, θ t j * (D *ᵥ θ t) j) +
          side.sign * (∑ j : Fin n, θ t j * (Bᵀ *ᵥ u t) j)) +
        2 * (∑ j : Fin n, θ t j * fθ t j) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum, hθ0, hBt]
    ring

private lemma margin_pos (side : Heating) (ra corr : ℝ) (hstab : stable side ra corr) :
    0 < margin side ra corr := by
  cases side with
  | top => simp [margin]
  | bottom =>
    simp only [margin, stable] at hstab ⊢
    have hsqrt : Real.sqrt (ra * corr) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      simpa using hstab
    linarith

private lemma energy_nonneg {side pr ra lu lt corr}
    (b : EnergyBalance side pr ra lu lt corr)
    (hpr : 0 < pr) (hra : 0 < ra) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ b.energy t := by
  unfold EnergyBalance.energy
  have hk := b.kinetic_nonneg t ht
  have hth := b.thermal_nonneg t ht
  positivity

private lemma energy_deriv_le {side pr ra lu lt corr}
    (b : EnergyBalance side pr ra lu lt corr)
    (hpr : 0 < pr) (hra : 0 < ra) (hlu : 0 < lu) (hlt : 0 < lt) (hcorr : 0 ≤ corr)
    (hstab : stable side ra corr) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt b.energy
      (-b.kineticLoss t - ra * b.thermalLoss t + ra * (1 + side.sign) * b.transport t) t ∧
    -b.kineticLoss t - ra * b.thermalLoss t + ra * (1 + side.sign) * b.transport t ≤
      -(2 * margin side ra corr * min (pr * lu) lt) * b.energy t := by
  have hd : HasDerivAt b.energy
      (-b.kineticLoss t - ra * b.thermalLoss t + ra * (1 + side.sign) * b.transport t) t := by
    unfold EnergyBalance.energy
    have hk := (b.kinetic_balance t ht).div_const (2 * pr)
    have hth := ((b.thermal_balance t ht).const_mul ra).div_const 2
    refine (hk.fun_add hth).congr_deriv ?_
    field_simp [hpr.ne']
    ring
  refine ⟨hd, ?_⟩
  have hK : 0 ≤ b.kinetic t := b.kinetic_nonneg t ht
  have hT : 0 ≤ b.thermal t := b.thermal_nonneg t ht
  have hKL : lu * b.kinetic t ≤ b.kineticLoss t := b.kinetic_coercive t ht
  have hTL : lt * b.thermal t ≤ b.thermalLoss t := b.thermal_coercive t ht
  have hKL0 : 0 ≤ b.kineticLoss t := le_trans (mul_nonneg hlu.le hK) hKL
  have hTL0 : 0 ≤ b.thermalLoss t := le_trans (mul_nonneg hlt.le hT) hTL
  have hcoerc : 2 * min (pr * lu) lt * b.energy t ≤ b.kineticLoss t + ra * b.thermalLoss t := by
    unfold EnergyBalance.energy
    have h1 : 2 * min (pr * lu) lt * (b.kinetic t / (2 * pr)) ≤ lu * b.kinetic t := by
      have hmin : min (pr * lu) lt ≤ pr * lu := min_le_left _ _
      have hmul : min (pr * lu) lt * b.kinetic t ≤ (pr * lu) * b.kinetic t :=
        mul_le_mul_of_nonneg_right hmin hK
      have : 2 * min (pr * lu) lt * (b.kinetic t / (2 * pr)) =
          min (pr * lu) lt * b.kinetic t / pr := by field_simp [hpr.ne']
      rw [this, div_le_iff₀ hpr]
      linarith
    have h2 : 2 * min (pr * lu) lt * (ra * b.thermal t / 2) ≤ ra * (lt * b.thermal t) := by
      have hmin : min (pr * lu) lt ≤ lt := min_le_right _ _
      have hmul : min (pr * lu) lt * (ra * b.thermal t) ≤ lt * (ra * b.thermal t) :=
        mul_le_mul_of_nonneg_right hmin (mul_nonneg hra.le hT)
      linarith
    have hTL' : ra * (lt * b.thermal t) ≤ ra * b.thermalLoss t :=
      mul_le_mul_of_nonneg_left hTL hra.le
    linarith
  have hmpos : 0 < margin side ra corr := margin_pos side ra corr hstab
  cases side with
  | top =>
    simp only [Heating.sign, margin] at *
    linarith
  | bottom =>
    simp only [Heating.sign, margin] at *
    have htb := b.transport_loss_bound t ht
    have hsq : (b.transport t) ^ 2 ≤ corr * (b.kineticLoss t * b.thermalLoss t) := htb
    have habs : |b.transport t| ≤ Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    have htr : b.transport t ≤ Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t)) :=
      le_trans (le_abs_self _) habs
    have hprod : 2 * ra * Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t)) ≤
        Real.sqrt (ra * corr) * (b.kineticLoss t + ra * b.thermalLoss t) := by
      have hre : 2 * ra * Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t)) =
          Real.sqrt (ra * corr) * (2 * Real.sqrt (b.kineticLoss t) * Real.sqrt (ra * b.thermalLoss t)) := by
        have h1 : Real.sqrt (ra * corr) * Real.sqrt (b.kineticLoss t) * Real.sqrt (ra * b.thermalLoss t) =
            Real.sqrt ((ra * corr) * b.kineticLoss t * (ra * b.thermalLoss t)) := by
          rw [← Real.sqrt_mul (mul_nonneg hra.le hcorr),
              ← Real.sqrt_mul (mul_nonneg (mul_nonneg hra.le hcorr) hKL0)]
        have h2 : (ra * corr) * b.kineticLoss t * (ra * b.thermalLoss t) =
            ra ^ 2 * (corr * (b.kineticLoss t * b.thermalLoss t)) := by ring
        have h3 : Real.sqrt (ra ^ 2 * (corr * (b.kineticLoss t * b.thermalLoss t))) =
            ra * Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t)) := by
          rw [Real.sqrt_mul (sq_nonneg ra), Real.sqrt_sq hra.le]
        calc
          2 * ra * Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t))
              = 2 * (ra * Real.sqrt (corr * (b.kineticLoss t * b.thermalLoss t))) := by ring
          _ = 2 * Real.sqrt (ra ^ 2 * (corr * (b.kineticLoss t * b.thermalLoss t))) := by rw [h3]
          _ = 2 * Real.sqrt ((ra * corr) * b.kineticLoss t * (ra * b.thermalLoss t)) := by rw [h2]
          _ = 2 * (Real.sqrt (ra * corr) * Real.sqrt (b.kineticLoss t) * Real.sqrt (ra * b.thermalLoss t)) := by rw [h1]
          _ = Real.sqrt (ra * corr) * (2 * Real.sqrt (b.kineticLoss t) * Real.sqrt (ra * b.thermalLoss t)) := by ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have ham : 0 ≤ (Real.sqrt (b.kineticLoss t) - Real.sqrt (ra * b.thermalLoss t)) ^ 2 := sq_nonneg _
      have hsq1 : (Real.sqrt (b.kineticLoss t)) ^ 2 = b.kineticLoss t := Real.sq_sqrt hKL0
      have hsq2 : (Real.sqrt (ra * b.thermalLoss t)) ^ 2 = ra * b.thermalLoss t :=
        Real.sq_sqrt (mul_nonneg hra.le hTL0)
      nlinarith
    have htr2 : 2 * ra * b.transport t ≤
        Real.sqrt (ra * corr) * (b.kineticLoss t + ra * b.thermalLoss t) :=
      le_trans (mul_le_mul_of_nonneg_left htr (by positivity)) hprod
    have hstep1 : -b.kineticLoss t - ra * b.thermalLoss t + ra * (1 + 1) * b.transport t ≤
        -(1 - Real.sqrt (ra * corr)) * (b.kineticLoss t + ra * b.thermalLoss t) := by
      linarith
    have hstep2 : (1 - Real.sqrt (ra * corr)) * (2 * min (pr * lu) lt * b.energy t) ≤
        (1 - Real.sqrt (ra * corr)) * (b.kineticLoss t + ra * b.thermalLoss t) :=
      mul_le_mul_of_nonneg_left hcoerc hmpos.le
    linarith

lemma energy_section (side : Heating) (pr ra lu lt corr : ℝ)
    (b : EnergyBalance side pr ra lu lt corr)
    (hpr : 0 < pr) (hra : 0 < ra) (hlu : 0 < lu) (hlt : 0 < lt) (hcorr : 0 ≤ corr)
    (hstab : stable side ra corr) :
    let rate := 2 * margin side ra corr * min (pr * lu) lt
    0 < rate ∧
    (∀ t, 0 ≤ t → b.energy t ≤ b.energy 0 * Real.exp (-rate * t)) ∧
    (∀ t, 0 ≤ t → |b.nu t - 1| ≤ 2 * Real.sqrt (pr / ra) * b.energy 0 * Real.exp (-rate * t)) ∧
    (∀ t, 0 ≤ t → HasDerivAt b.kinetic 0 t → HasDerivAt b.thermal 0 t →
      b.kinetic t = 0 ∧ b.thermal t = 0 ∧ b.nu t = 1) := by
  intro rate
  have hmpos : 0 < margin side ra corr := margin_pos side ra corr hstab
  have hminpos : 0 < min (pr * lu) lt := lt_min (mul_pos hpr hlu) hlt
  have hrate : 0 < rate := by
    dsimp [rate]
    positivity
  have hdecay : ∀ t, 0 ≤ t → b.energy t ≤ b.energy 0 * Real.exp (-rate * t) := by
    intro t ht
    let f : ℝ → ℝ := fun s => b.energy s * Real.exp (rate * s)
    have hfd : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivAt f
          (((-b.kineticLoss s - ra * b.thermalLoss s + ra * (1 + side.sign) * b.transport s) +
            rate * b.energy s) * Real.exp (rate * s)) s := by
      intro s hs
      have h1 := (energy_deriv_le b hpr hra hlu hlt hcorr hstab hs).1
      have h2 : HasDerivAt (fun x => Real.exp (rate * x)) (Real.exp (rate * s) * rate) s := by
        simpa [mul_comm] using ((hasDerivAt_id s).const_mul rate).exp
      refine (h1.fun_mul h2).congr_deriv ?_
      ring
    have hfcont : ContinuousOn f (Set.Ici 0) :=
      fun s hs => (hfd s hs).continuousAt.continuousWithinAt
    have hfderiv : ∀ s ∈ interior (Set.Ici (0 : ℝ)), deriv f s ≤ 0 := by
      intro s hs
      have hs0 : (0 : ℝ) ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
      rw [(hfd s hs0).deriv]
      have hineq := (energy_deriv_le b hpr hra hlu hlt hcorr hstab hs0).2
      exact mul_nonpos_of_nonpos_of_nonneg (by dsimp [rate]; linarith) (Real.exp_pos _).le
    have hanti : AntitoneOn f (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) hfcont
        (fun s hs => (hfd s (le_of_lt (by simpa [interior_Ici] using hs))).differentiableAt.differentiableWithinAt)
        hfderiv
    have hle : f t ≤ f 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp [f] at hle
    simp only [mul_zero, Real.exp_zero, mul_one] at hle
    have hexp : 0 < Real.exp (-rate * t) := Real.exp_pos _
    calc
      b.energy t = (b.energy t * Real.exp (rate * t)) * Real.exp (-rate * t) := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      _ ≤ b.energy 0 * Real.exp (-rate * t) :=
        mul_le_mul_of_nonneg_right hle hexp.le
  refine ⟨hrate, hdecay, ?_, ?_⟩
  · intro t ht
    have hnu : |b.nu t - 1| = |b.transport t| := by
      unfold EnergyBalance.nu
      cases side <;> simp [Heating.sign]
    rw [hnu]
    have hte := b.transport_energy_bound t ht
    have ham : (ra / pr) * (b.kinetic t * b.thermal t) ≤ (b.energy t) ^ 2 := by
      unfold EnergyBalance.energy
      have hsq : 0 ≤ (b.kinetic t / (2 * pr) - ra * b.thermal t / 2) ^ 2 := sq_nonneg _
      have hid : (b.kinetic t / (2 * pr) + ra * b.thermal t / 2) ^ 2 -
          (b.kinetic t / (2 * pr) - ra * b.thermal t / 2) ^ 2 =
          (ra / pr) * (b.kinetic t * b.thermal t) := by
        field_simp [hpr.ne']
        ring
      linarith
    have hkt : b.kinetic t * b.thermal t ≤ (pr / ra) * (b.energy t) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left ham (show (0 : ℝ) ≤ pr / ra by positivity)
      have hcancel : (pr / ra) * ((ra / pr) * (b.kinetic t * b.thermal t)) =
          b.kinetic t * b.thermal t := by
        field_simp [hpr.ne', hra.ne']
      linarith
    have htr_sq : (b.transport t) ^ 2 ≤ (pr / ra) * (b.energy t) ^ 2 := le_trans hte hkt
    have hE0 : 0 ≤ b.energy t := energy_nonneg b hpr hra ht
    have htr_abs : |b.transport t| ≤ Real.sqrt (pr / ra) * b.energy t := by
      rw [← Real.sqrt_sq_eq_abs]
      calc
        Real.sqrt ((b.transport t) ^ 2)
            ≤ Real.sqrt ((pr / ra) * (b.energy t) ^ 2) := Real.sqrt_le_sqrt htr_sq
        _ = Real.sqrt (pr / ra) * Real.sqrt ((b.energy t) ^ 2) :=
            Real.sqrt_mul (by positivity) _
        _ = Real.sqrt (pr / ra) * b.energy t := by rw [Real.sqrt_sq hE0]
    have hdec := hdecay t ht
    have h1 : Real.sqrt (pr / ra) * b.energy t ≤
        Real.sqrt (pr / ra) * (b.energy 0 * Real.exp (-rate * t)) :=
      mul_le_mul_of_nonneg_left hdec (Real.sqrt_nonneg _)
    have h2 : 0 ≤ Real.sqrt (pr / ra) * (b.energy 0 * Real.exp (-rate * t)) :=
      le_trans (mul_nonneg (Real.sqrt_nonneg _) hE0) h1
    linarith
  · intro t ht hdk hdt
    have h0 : HasDerivAt b.energy 0 t := by
      unfold EnergyBalance.energy
      have h1 := hdk.div_const (2 * pr)
      have h2 := (hdt.const_mul ra).div_const 2
      simpa using h1.fun_add h2
    have ⟨hd, hineq⟩ := energy_deriv_le b hpr hra hlu hlt hcorr hstab ht
    have hzero : -b.kineticLoss t - ra * b.thermalLoss t + ra * (1 + side.sign) * b.transport t = 0 :=
      hd.unique h0
    rw [hzero] at hineq
    have hE0 : 0 ≤ b.energy t := energy_nonneg b hpr hra ht
    have hEle : b.energy t ≤ 0 := by nlinarith
    have hEeq : b.energy t = 0 := le_antisymm hEle hE0
    unfold EnergyBalance.energy at hEeq
    have hK0 : 0 ≤ b.kinetic t := b.kinetic_nonneg t ht
    have hT0 : 0 ≤ b.thermal t := b.thermal_nonneg t ht
    have hKeq : b.kinetic t = 0 := by
      have : b.kinetic t / (2 * pr) = 0 := by
        have h1 : 0 ≤ b.kinetic t / (2 * pr) := by positivity
        have h2 : 0 ≤ ra * b.thermal t / 2 := by positivity
        linarith
      exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
    have hTeq : b.thermal t = 0 := by
      have : ra * b.thermal t / 2 = 0 := by
        rw [hKeq] at hEeq
        simpa using hEeq
      nlinarith
    have htr0 : b.transport t = 0 := by
      have htb := b.transport_energy_bound t ht
      rw [hKeq, hTeq, mul_zero] at htb
      exact sq_eq_zero_iff.mp (le_antisymm htb (sq_nonneg _))
    refine ⟨hKeq, hTeq, ?_⟩
    unfold EnergyBalance.nu
    rw [htr0]
    ring

lemma contact_unique (height conductivity rBottom rTop resBottom resTop : ℝ)
    (hh : 0 < height) (hc : 0 < conductivity) (hrB : 0 ≤ rBottom) (hrT : 0 ≤ rTop) :
    ∃ fluidBottom fluidTop flux : ℝ,
      ContactModel height conductivity rBottom rTop resBottom resTop fluidBottom fluidTop flux ∧
      ∀ x y q, ContactModel height conductivity rBottom rTop resBottom resTop x y q →
        q = (resBottom - resTop) / (height / conductivity + rBottom + rTop) := by
  have hD : 0 < height / conductivity + rBottom + rTop := by positivity
  let q0 := (resBottom - resTop) / (height / conductivity + rBottom + rTop)
  refine ⟨resBottom - rBottom * q0, resTop + rTop * q0, q0, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_⟩
    dsimp [q0]
    field_simp [hh.ne', hc.ne', hD.ne']
    ring
  · intro x y q ⟨hx, hy, hq⟩
    rw [hx, hy] at hq
    have hmul : q * (height / conductivity + rBottom + rTop) = resBottom - resTop := by
      have h1 : q * height = conductivity * (resBottom - rBottom * q - (resTop + rTop * q)) := by
        calc
          q * height = (conductivity / height * (resBottom - rBottom * q - (resTop + rTop * q))) * height :=
            congrArg (· * height) hq
          _ = conductivity * (resBottom - rBottom * q - (resTop + rTop * q)) := by
            field_simp [hh.ne']
      have h2 : q * (height + conductivity * rBottom + conductivity * rTop) =
          conductivity * (resBottom - resTop) := by linarith
      field_simp [hc.ne']
      linarith
    exact eq_div_of_mul_eq hD.ne' hmul

lemma contact_compare (height conductivity resBottom resTop : ℝ)
    (hh : 0 < height) (hc : 0 < conductivity) (hres : resBottom < resTop) :
    ∃ fluidB₁ fluidT₁ flux₁ fluidB₂ fluidT₂ flux₂ : ℝ,
      ContactModel height conductivity 0 0 resBottom resTop fluidB₁ fluidT₁ flux₁ ∧
      ContactModel height conductivity (height / conductivity) 0 resBottom resTop fluidB₂ fluidT₂ flux₂ ∧
      flux₁ / (resBottom - resTop) = conductivity / height ∧
      flux₂ / (resBottom - resTop) = conductivity / (2 * height) ∧
      flux₂ / (resBottom - resTop) < flux₁ / (resBottom - resTop) := by
  have hdiff : resBottom - resTop ≠ 0 := sub_ne_zero.mpr hres.ne
  let q1 := (resBottom - resTop) * (conductivity / height)
  let q2 := (resBottom - resTop) * (conductivity / (2 * height))
  refine ⟨resBottom, resTop, q1, resBottom - (height / conductivity) * q2, resTop, q2,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by ring, by ring, ?_⟩
    dsimp [q1]
    field_simp [hh.ne']
  · refine ⟨rfl, by ring, ?_⟩
    dsimp [q2]
    field_simp [hh.ne', hc.ne']
    ring
  · dsimp [q1]
    field_simp [hdiff, hh.ne']
  · dsimp [q2]
    field_simp [hdiff, hh.ne']
  · dsimp [q1, q2]
    rw [mul_div_cancel_left₀ _ hdiff, mul_div_cancel_left₀ _ hdiff]
    have : conductivity / (2 * height) = (conductivity / height) / 2 := by ring
    rw [this]
    have hpos : 0 < conductivity / height := div_pos hc hh
    linarith

lemma numerical_bound (pr : ℝ) (hpr : 1 / 100 ≤ pr) :
    cylinderThreshold (7 / 100) < heightRayleigh 417200 pr (7 / 100) := by
  unfold cylinderThreshold heightRayleigh
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
  have hbase : Real.pi ^ 2 * (1 + 1 / (7 / 100 : ℝ) ^ 2) < 16 * (1 + 1 / (7 / 100 : ℝ) ^ 2) := by
    nlinarith
  have hbase0 : 0 ≤ Real.pi ^ 2 * (1 + 1 / (7 / 100 : ℝ) ^ 2) := by positivity
  have hsq : (Real.pi ^ 2 * (1 + 1 / (7 / 100 : ℝ) ^ 2)) ^ 2 <
      (16 * (1 + 1 / (7 / 100 : ℝ) ^ 2)) ^ 2 := by nlinarith
  have hnum : (16 * (1 + 1 / (7 / 100 : ℝ) ^ 2)) ^ 2 < 417200 * (1 / 100) / (7 / 100) ^ 3 := by
    norm_num
  have hrhs : 417200 * (1 / 100 : ℝ) / (7 / 100) ^ 3 ≤ 417200 * pr / (7 / 100) ^ 3 := by
    gcongr
  linarith

end OMA.P_mo_120435

theorem OMA.solution : type_of% @OMA.S_mo_120435.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n side pr ra A D B u fu θ fθ hG t
    exact OMA.P_mo_120435.galerkin_derivs side pr ra A D B u fu θ fθ hG t
  · intro side pr ra lu lt corr b hpr hra hlu hlt hcorr hstab
    exact OMA.P_mo_120435.energy_section side pr ra lu lt corr b hpr hra hlu hlt hcorr hstab
  · intro height conductivity rBottom rTop resBottom resTop hh hc hrB hrT
    exact OMA.P_mo_120435.contact_unique height conductivity rBottom rTop resBottom resTop hh hc hrB hrT
  · intro height conductivity resBottom resTop hh hc hres
    exact OMA.P_mo_120435.contact_compare height conductivity resBottom resTop hh hc hres
  · intro pr hpr
    exact OMA.P_mo_120435.numerical_bound pr hpr
