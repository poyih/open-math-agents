import OMAStatements.S_mo_259966
import Mathlib

section -- mo-259966.R1.lean (verbatim; 0 declarations already emitted)
open Bundle Complex Filter Topology Set Metric Finset Matrix
open scoped Manifold ContDiff

namespace OMA.R_mo_259966_R1

noncomputable section

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) {U : Set ℂ}
    {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun w => ∏ i ∈ s, f i w) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | insert a t ha ih =>
    have h1 : (fun w => ∏ i ∈ insert a t, f i w) = fun w => f a w * ∏ i ∈ t, f i w := by
      ext w; exact Finset.prod_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableOn_det {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U) :
    DifferentiableOn ℂ (fun w => (M w).det) U := by
  have heq : (fun w => (M w).det) = fun w => ∑ σ : Equiv.Perm (Fin r),
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin r, M w (σ k) k) := by
    ext w; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (differentiableOn_finset_prod Finset.univ fun k _ => hM (σ k) k)

private lemma differentiableOn_adjugate {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U) (a b : Fin r) :
    DifferentiableOn ℂ (fun w => (M w).adjugate a b) U := by
  have heq : (fun w => (M w).adjugate a b) = fun w => ((M w).updateRow b (Pi.single a 1)).det := by
    ext w; exact Matrix.adjugate_apply (M w) a b
  rw [heq]
  refine differentiableOn_det fun c d => ?_
  by_cases hcb : c = b
  · subst hcb
    have h1 : (fun w => (M w).updateRow c (Pi.single a 1) c d) =
        fun _ => Pi.single (M := fun _ => ℂ) a (1 : ℂ) d := by
      ext w; simp [Matrix.updateRow_apply]
    rw [h1]; exact differentiableOn_const _
  · have h1 : (fun w => (M w).updateRow b (Pi.single a 1) c d) = fun w => M w c d := by
      ext w; simp [Matrix.updateRow_apply, hcb]
    rw [h1]; exact hM c d

private lemma differentiableOn_matrix_inv {r : ℕ} {U : Set ℂ} {M : ℂ → Matrix (Fin r) (Fin r) ℂ}
    (hM : ∀ a b, DifferentiableOn ℂ (fun w => M w a b) U)
    (hU : ∀ w ∈ U, IsUnit (M w)) (a b : Fin r) :
    DifferentiableOn ℂ (fun w => (M w)⁻¹ a b) U := by
  have hdet_ne : ∀ w ∈ U, (M w).det ≠ 0 := fun w hw =>
    ((Matrix.isUnit_iff_isUnit_det (M w)).mp (hU w hw)).ne_zero
  have h1 : DifferentiableOn ℂ (fun w => ((M w).det)⁻¹ * (M w).adjugate a b) U :=
    ((differentiableOn_det hM).inv hdet_ne).mul (differentiableOn_adjugate hM a b)
  refine h1.congr fun w hw => ?_
  have hd : IsUnit (M w).det := (Matrix.isUnit_iff_isUnit_det (M w)).mp (hU w hw)
  rw [Matrix.nonsing_inv_apply (M w) hd]
  simp only [Matrix.smul_apply, smul_eq_mul]
  congr 1
  exact Units.val_inv_eq_inv_val hd.unit

private lemma disc_toFun_mem_ball {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : X} (hx : x ∈ b.source ∩ b ⁻¹' ball c ρ) :
    (b x - c) / (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_lt_one hρ]
  simpa [mem_ball, dist_eq_norm] using hx.2

private lemma disc_left_inv {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : X} (hx : x ∈ b.source ∩ b ⁻¹' ball c ρ) :
    b.symm (c + (ρ : ℂ) * ((b x - c) / (ρ : ℂ))) = x := by
  have hr : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have h1 : c + (ρ : ℂ) * ((b x - c) / (ρ : ℂ)) = b x := by field_simp [hr]; ring
  rw [h1]; exact b.left_inv hx.1

private lemma disc_mem_source_of_invFun {X : Type} [TopologicalSpace X]
    {b : OpenPartialHomeomorph X ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall c ρ ⊆ b.target) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    b.symm (c + (ρ : ℂ) * w) ∈ b.source ∩ b ⁻¹' ball c ρ := by
  have hmem_ball : c + (ρ : ℂ) * w ∈ ball c ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    nlinarith
  have hmem_tgt : c + (ρ : ℂ) * w ∈ b.target := hball (ball_subset_closedBall hmem_ball)
  refine ⟨b.map_target hmem_tgt, ?_⟩
  simp only [Set.mem_preimage, b.right_inv hmem_tgt]
  exact hmem_ball

private lemma exists_disc_subset {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : X} {O : Set X} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ (b : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ),
      b ∈ atlas ℂ X ∧ 0 < ρ ∧ closedBall c ρ ⊆ b.target ∧
      x ∈ b.source ∩ b ⁻¹' ball c ρ ∧ b.source ∩ b ⁻¹' ball c ρ ⊆ O := by
  let e := chartAt ℂ x
  have he_src : x ∈ e.source := mem_chart_source ℂ x
  have he_mem : e ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have hO_im : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hOo
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source he_src, by simp [Set.mem_preimage, e.left_inv he_src, hxO]⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hO_im (e x) hex_mem
  have hcb_sub : closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' O :=
    (closedBall_subset_ball (by linarith)).trans hrsub
  refine ⟨e, e x, r / 2, he_mem, by positivity, hcb_sub.trans inter_subset_left,
    ⟨he_src, mem_ball_self (by positivity)⟩, ?_⟩
  intro y ⟨hys, hyb⟩
  have hye : e y ∈ e.target ∩ e.symm ⁻¹' O := hcb_sub (ball_subset_closedBall hyb)
  have := hye.2
  simpa [Set.mem_preimage, e.left_inv hys] using this

private lemma disc_toFun_contMDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {b : OpenPartialHomeomorph X ℂ} (hb : b ∈ atlas ℂ X)
    (c : ℂ) (ρ : ℝ) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (b x - c) / (ρ : ℂ)) (b.source ∩ b ⁻¹' ball c ρ) := by
  have hbase_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b : X → ℂ) b.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hb)
  have haff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => (z - c) / (ρ : ℂ)) univ :=
    ((contDiff_id.sub contDiff_const).div_const (ρ : ℂ)).contDiffOn.contMDiffOn
  exact haff.comp (hbase_md.mono inter_subset_left) (fun _ _ => mem_univ _)

private lemma disc_invFun_contMDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] {b : OpenPartialHomeomorph X ℂ} (hb : b ∈ atlas ℂ X)
    (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hball : closedBall c ρ ⊆ b.target) :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => b.symm (c + (ρ : ℂ) * w)) (ball (0 : ℂ) 1) := by
  have hsymm_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b.symm : ℂ → X) b.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hb)
  have haff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w : ℂ => c + (ρ : ℂ) * w) (ball (0 : ℂ) 1) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn.contMDiffOn
  have hmaps : MapsTo (fun w : ℂ => c + (ρ : ℂ) * w) (ball (0 : ℂ) 1) b.target := by
    intro w hw; apply hball
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]
    have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
    nlinarith
  exact hsymm_md.comp haff hmaps

def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X], ¬ IsCompact (univ : Set X) →
   let S {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i :=
    (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
   let φ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i x :=
    (b i x - c i) / (ρ i : ℂ)
   let ψ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i w :=
    (b i).symm (c i + (ρ i : ℂ) * w)
   let P (ι : Type) [Countable ι] (r : ℕ) b c ρ (g : ι → ι → X → Matrix (Fin r) (Fin r) ℂ) :=
    (∀ i, b i ∈ atlas ℂ X) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, closedBall (c i) (ρ i) ⊆ (b i).target) ∧
    (∀ x, ∃ i, x ∈ S b c ρ i) ∧
    (∀ i j a d, DifferentiableOn ℂ (fun z => g i j (ψ b c ρ i z) a d) (φ b c ρ i '' (S b c ρ j ∩ S b c ρ i))) ∧
    (∀ i x, x ∈ S b c ρ i → g i i x = 1) ∧
    (∀ i j k x, x ∈ S b c ρ i → x ∈ S b c ρ j → x ∈ S b c ρ k → g i j x * g j k x = g i k x)
   ∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∀ α : ι → X → Fin r → ℂ,
     (∀ i a, ContDiffOn ℝ ∞ (fun z => α i (ψ b c ρ i z) a) (ball 0 1)) →
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j →
      α i x = star (deriv (fun z => φ b c ρ j (ψ b c ρ i z)) (φ b c ρ i x)) • (g i j x *ᵥ α j x)) →
     ∃ u : ι → X → Fin r → ℂ,
      (∀ i a, ContDiffOn ℝ ∞ (fun z => u i (ψ b c ρ i z) a) (ball 0 1)) ∧
      (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → u i x = g i j x *ᵥ u j x) ∧
      (∀ i x a, x ∈ S b c ρ i →
       (1/2 : ℂ) * (fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) 1 +
        I * fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) I) = α i x a)

def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
   [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X], ¬ IsCompact (univ : Set X) →
   let S {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i :=
    (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
   let φ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i x :=
    (b i x - c i) / (ρ i : ℂ)
   let ψ {ι : Type} (b : ι → OpenPartialHomeomorph X ℂ) (c : ι → ℂ) (ρ : ι → ℝ) i w :=
    (b i).symm (c i + (ρ i : ℂ) * w)
   let P (ι : Type) [Countable ι] (r : ℕ) b c ρ (g : ι → ι → X → Matrix (Fin r) (Fin r) ℂ) :=
    (∀ i, b i ∈ atlas ℂ X) ∧ (∀ i, 0 < ρ i) ∧ (∀ i, closedBall (c i) (ρ i) ⊆ (b i).target) ∧
    (∀ x, ∃ i, x ∈ S b c ρ i) ∧
    (∀ i j a d, DifferentiableOn ℂ (fun z => g i j (ψ b c ρ i z) a d) (φ b c ρ i '' (S b c ρ j ∩ S b c ρ i))) ∧
    (∀ i x, x ∈ S b c ρ i → g i i x = 1) ∧
    (∀ i j k x, x ∈ S b c ρ i → x ∈ S b c ρ j → x ∈ S b c ρ k → g i j x * g j k x = g i k x)
   (∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∀ α : ι → X → Fin r → ℂ,
     (∀ i a, ContDiffOn ℝ ∞ (fun z => α i (ψ b c ρ i z) a) (ball 0 1)) →
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j →
      α i x = star (deriv (fun z => φ b c ρ j (ψ b c ρ i z)) (φ b c ρ i x)) • (g i j x *ᵥ α j x)) →
     ∃ u : ι → X → Fin r → ℂ,
      (∀ i a, ContDiffOn ℝ ∞ (fun z => u i (ψ b c ρ i z) a) (ball 0 1)) ∧
      (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → u i x = g i j x *ᵥ u j x) ∧
      (∀ i x a, x ∈ S b c ρ i →
       (1/2 : ℂ) * (fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) 1 +
        I * fderiv ℝ (fun z => u i (ψ b c ρ i z) a) (φ b c ρ i x) I) = α i x a)) →
   ∀ (ι : Type) [Countable ι] (r : ℕ) b c ρ g, P ι r b c ρ g →
    ∃ H : ι → X → Matrix (Fin r) (Fin r) ℂ,
     (∀ i a d, DifferentiableOn ℂ (fun z => H i (ψ b c ρ i z) a d) (ball 0 1)) ∧
     (∀ i x, x ∈ S b c ρ i → IsUnit (H i x)) ∧
     (∀ i j x, x ∈ S b c ρ i → x ∈ S b c ρ j → H i x = g i j x * H j x)

theorem main : H1 → H2 → type_of% @OMA.S_mo_259966.main := fun h1 h2 => by
  intro X _ _ _ _ _ _ hnc F _ _ _ V _ _ _ _ _ _ _
  classical
  let r : ℕ := Module.finrank ℂ F
  let B := Module.finBasis ℂ F
  let Φ : F ≃L[ℂ] (Fin r → ℂ) := B.equivFun.toContinuousLinearEquiv
  let E_op : Fin r → Fin r → (F →L[ℂ] F) := fun a b =>
    ((ContinuousLinearMap.proj (R := ℂ) b).comp Φ.toContinuousLinearMap).smulRight (Φ.symm (Pi.single a 1))
  let matToCLM : Matrix (Fin r) (Fin r) ℂ → (F →L[ℂ] F) := fun M =>
    ∑ a : Fin r, ∑ b : Fin r, M a b • E_op a b
  have hmatToCLM_apply : ∀ (M : Matrix (Fin r) (Fin r) ℂ) (v : F),
      matToCLM M v = Φ.symm (M *ᵥ Φ v) := fun M v => by
    dsimp only [matToCLM, E_op]
    simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe]
    have hsum : ∑ a : Fin r, ∑ b : Fin r, M a b • Φ v b • Φ.symm (Pi.single a (1 : ℂ)) =
        Φ.symm (∑ a : Fin r, (∑ b : Fin r, M a b * Φ v b) • Pi.single a (1 : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_smul]
    rw [hsum]; congr 1; ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  have hmatToCLM_mul : ∀ M N : Matrix (Fin r) (Fin r) ℂ,
      matToCLM (M * N) = (matToCLM M).comp (matToCLM N) := fun M N => by
    ext v; simp [hmatToCLM_apply, Matrix.mulVec_mulVec]
  have hmatToCLM_one : matToCLM 1 = ContinuousLinearMap.id ℂ F := by
    ext v; simp [hmatToCLM_apply]
  have hdisc : ∀ x : X, ∃ (b : OpenPartialHomeomorph X ℂ) (c : ℂ) (ρ : ℝ),
      b ∈ atlas ℂ X ∧ 0 < ρ ∧ closedBall c ρ ⊆ b.target ∧
      x ∈ b.source ∩ b ⁻¹' ball c ρ ∧ b.source ∩ b ⁻¹' ball c ρ ⊆ (trivializationAt F V x).baseSet := fun x =>
    exists_disc_subset (trivializationAt F V x).open_baseSet (mem_baseSet_trivializationAt F V x)
  choose bOf cOf ρOf hb_at hρ_pos hcb_tgt hx_src hsrc_sub using hdisc
  have hsrc_open : ∀ x : X, IsOpen ((bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x)) := fun x =>
    (bOf x).continuousOn_toFun.isOpen_inter_preimage (bOf x).open_source isOpen_ball
  obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : X => (bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x)) hsrc_open
  have : Countable S := hSc.to_subtype
  let b : S → OpenPartialHomeomorph X ℂ := fun i => bOf i.1
  let c : S → ℂ := fun i => cOf i.1
  let ρ : S → ℝ := fun i => ρOf i.1
  let src : S → Set X := fun i => (b i).source ∩ b i ⁻¹' ball (c i) (ρ i)
  let φ : S → X → ℂ := fun i x => (b i x - c i) / (ρ i : ℂ)
  let ψ : S → ℂ → X := fun i w => (b i).symm (c i + (ρ i : ℂ) * w)
  have hsrc_o : ∀ i : S, IsOpen (src i) := fun i => hsrc_open i.1
  have hcov : ∀ p : X, ∃ i : S, p ∈ src i := fun p => by
    have hp : p ∈ ⋃ x ∈ S, (bOf x).source ∩ bOf x ⁻¹' ball (cOf x) (ρOf x) :=
      hScov ▸ mem_iUnion.mpr ⟨p, hx_src p⟩
    rcases mem_iUnion₂.mp hp with ⟨x, hxS, hpx⟩
    exact ⟨⟨x, hxS⟩, hpx⟩
  let tr : S → Trivialization F (TotalSpace.proj : TotalSpace F V → X) := fun i => trivializationAt F V i.1
  have htr_sub : ∀ i : S, src i ⊆ (tr i).baseSet := fun i => hsrc_sub i.1
  have hcc_mat : ∀ (i j : S) (x : X) (v : F),
      (Matrix.of fun a d => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a) *ᵥ Φ v =
      Φ (((tr j).coordChangeL ℂ (tr i) x) v) := fun i j x v => by
    have hv : v = ∑ d : Fin r, Φ v d • Φ.symm (Pi.single d (1 : ℂ)) := by
      apply Φ.injective; rw [map_sum]; ext a
      simp only [Finset.sum_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_rhs => rw [hv]
    rw [map_sum, map_sum]; ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun d _ => mul_comm _ _
  let g : S → S → X → Matrix (Fin r) (Fin r) ℂ := fun i j x =>
    Matrix.of fun a d => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a
  have hg_holo : ∀ i j (a d : Fin r),
      DifferentiableOn ℂ (fun z => g i j (ψ i z) a d) (φ i '' (src j ∩ src i)) := by
    intro i j a d
    have hcc_md : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr j).coordChangeL ℂ (tr i) x : F →L[ℂ] F)) ((tr j).baseSet ∩ (tr i).baseSet) :=
      contMDiffOn_coordChangeL (tr j) (tr i)
    let evalL : (F →L[ℂ] F) →L[ℂ] ℂ :=
      ((ContinuousLinearMap.proj (R := ℂ) a).comp Φ.toContinuousLinearMap).comp
        (ContinuousLinearMap.apply ℂ F (Φ.symm (Pi.single d 1)))
    have heval_md : ContMDiffOn 𝓘(ℂ, F →L[ℂ] F) 𝓘(ℂ, ℂ) ω evalL Set.univ :=
      evalL.contDiff.contDiffOn.contMDiffOn
    have hcomp1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => Φ (((tr j).coordChangeL ℂ (tr i) x) (Φ.symm (Pi.single d 1))) a)
        ((tr j).baseSet ∩ (tr i).baseSet) :=
      heval_md.comp hcc_md (fun _ _ => Set.mem_univ _)
    have hdom_ball : φ i '' (src j ∩ src i) ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨q, ⟨_, hqi⟩, rfl⟩; exact disc_toFun_mem_ball (hρ_pos i.1) hqi
    have hmaps : MapsTo (ψ i) (φ i '' (src j ∩ src i)) ((tr j).baseSet ∩ (tr i).baseSet) := by
      rintro _ ⟨q, ⟨hqj, hqi⟩, rfl⟩
      dsimp only [ψ, φ]
      rw [disc_left_inv (hρ_pos i.1) hqi]
      exact ⟨htr_sub j hqj, htr_sub i hqi⟩
    have hcomp2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun w => Φ (((tr j).coordChangeL ℂ (tr i) (ψ i w)) (Φ.symm (Pi.single d 1))) a)
        (φ i '' (src j ∩ src i)) :=
      hcomp1.comp ((disc_invFun_contMDiffOn (hb_at i.1) (c i) (hρ_pos i.1) (hcb_tgt i.1)).mono hdom_ball) hmaps
    exact hcomp2.contDiffOn.differentiableOn (by simp)
  have hg_diag : ∀ i x, x ∈ src i → g i i x = 1 := fun i x hxi => by
    ext a d; simp only [g, Matrix.of_apply, Matrix.one_apply]
    have hxb : x ∈ (tr i).baseSet := htr_sub i hxi
    rw [Trivialization.coordChangeL_apply (tr i) (tr i) ⟨hxb, hxb⟩,
      Trivialization.apply_mk_symm (tr i) hxb, ContinuousLinearEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  have hg_coc : ∀ i j k x, x ∈ src i → x ∈ src j → x ∈ src k → g i j x * g j k x = g i k x :=
    fun i j k x hxi hxj hxk => by
      ext a d
      have h1 : (g i j x * g j k x) *ᵥ Pi.single d 1 = g i k x *ᵥ Pi.single d 1 := by
        have hps : Φ (Φ.symm (Pi.single d (1 : ℂ))) = Pi.single d 1 := Φ.apply_symm_apply _
        rw [← Matrix.mulVec_mulVec, ← hps, hcc_mat j k x, hcc_mat i j x, hcc_mat i k x]
        congr 1
        have hbi := htr_sub i hxi; have hbj := htr_sub j hxj; have hbk := htr_sub k hxk
        rw [Trivialization.coordChangeL_apply (tr j) (tr i) ⟨hbj, hbi⟩,
          Trivialization.coordChangeL_apply (tr k) (tr j) ⟨hbk, hbj⟩,
          Trivialization.coordChangeL_apply (tr k) (tr i) ⟨hbk, hbi⟩,
          Trivialization.symm_apply_apply_mk (tr j) hbj]
      have h2 := congrFun h1 a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  dsimp only [H1] at h1; dsimp only [H2] at h2
  obtain ⟨H, hH_hol, hH_unit, hH_compat⟩ := h2 X hnc (h1 X hnc) S r b c ρ g
    ⟨fun i => hb_at i.1, fun i => hρ_pos i.1, fun i => hcb_tgt i.1, hcov, hg_holo, hg_diag, hg_coc⟩
  let Hinv : S → X → Matrix (Fin r) (Fin r) ℂ := fun i x => (H i x)⁻¹
  have hHinv_hol : ∀ (i : S) (a d : Fin r),
      DifferentiableOn ℂ (fun w => Hinv i (ψ i w) a d) (ball (0 : ℂ) 1) := fun i a d =>
    differentiableOn_matrix_inv (fun p q => hH_hol i p q)
      (fun w hw => hH_unit i _ (disc_mem_source_of_invFun (hρ_pos i.1) (hcb_tgt i.1) hw)) a d
  have hH_mul_inv : ∀ (i : S) (x : X), x ∈ src i → H i x * Hinv i x = 1 := fun i x hxi =>
    Matrix.mul_nonsing_inv (H i x) ((Matrix.isUnit_iff_isUnit_det _).mp (hH_unit i x hxi))
  have hH_inv_mul : ∀ (i : S) (x : X), x ∈ src i → Hinv i x * H i x = 1 := fun i x hxi =>
    Matrix.nonsing_inv_mul (H i x) ((Matrix.isUnit_iff_isUnit_det _).mp (hH_unit i x hxi))
  have hHinv_compat : ∀ (i j : S) (x : X), x ∈ src i → x ∈ src j →
      Hinv i x * g i j x = Hinv j x := fun i j x hxi hxj => by
    calc Hinv i x * g i j x
        = Hinv i x * g i j x * (H j x * Hinv j x) := by rw [hH_mul_inv j x hxj, Matrix.mul_one]
      _ = Hinv i x * (g i j x * H j x) * Hinv j x := by simp only [Matrix.mul_assoc]
      _ = (Hinv i x * H i x) * Hinv j x := by rw [← hH_compat i j x hxi hxj]
      _ = Hinv j x := by rw [hH_inv_mul i x hxi, Matrix.one_mul]
  have hmat_md : ∀ (i : S) (M : X → Matrix (Fin r) (Fin r) ℂ),
      (∀ a d, DifferentiableOn ℂ (fun w => M (ψ i w) a d) (ball (0 : ℂ) 1)) →
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (M x)) (src i) := by
    intro i M hM
    have hent : ∀ a d, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => M x a d) (src i) := fun a d => by
      have hcd : ContDiffOn ℂ ω (fun w => M (ψ i w) a d) (ball (0 : ℂ) 1) :=
        ((hM a d).analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
      have hcomp := hcd.contMDiffOn.comp (disc_toFun_contMDiffOn (hb_at i.1) (c i) (ρ i))
        (fun x hx => disc_toFun_mem_ball (hρ_pos i.1) hx)
      exact hcomp.congr fun x hx => by dsimp only [Function.comp_apply, ψ]; rw [disc_left_inv (hρ_pos i.1) hx]
    intro x hx
    have hsum_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun y => matToCLM (M y)) x := by
      dsimp only [matToCLM]
      refine ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun d _ => ?_
      exact ((hent a d).contMDiffAt ((hsrc_o i).mem_nhds hx)).smul contMDiffAt_const
    exact hsum_at.contMDiffWithinAt
  have hH_md : ∀ i : S, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (H i x)) (src i) :=
    fun i => hmat_md i (H i) (hH_hol i)
  have hHinv_md : ∀ i : S, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (Hinv i x)) (src i) :=
    fun i => hmat_md i (Hinv i) (hHinv_hol i)
  let iOf : X → S := fun x => (hcov x).choose
  have hiOf : ∀ x : X, x ∈ src (iOf x) := fun x => (hcov x).choose_spec
  let toF : TotalSpace F V → X × F := fun p =>
    (p.proj, matToCLM (Hinv (iOf p.proj) p.proj) ((tr (iOf p.proj) p).2))
  let invF : X × F → TotalSpace F V := fun q =>
    (tr (iOf q.1)).toOpenPartialHomeomorph.symm (q.1, matToCLM (H (iOf q.1) q.1) q.2)
  have htoF_eq : ∀ (i : S) (p : TotalSpace F V), p.proj ∈ src i →
      toF p = (p.proj, matToCLM (Hinv i p.proj) ((tr i p).2)) := fun i p hpi => by
    rcases p with ⟨x, v⟩
    dsimp only [toF]
    congr 1
    have hbi := htr_sub i hpi
    have hbi0 := htr_sub (iOf x) (hiOf x)
    have hcc : (tr (iOf x) ⟨x, v⟩).2 = ((tr i).coordChangeL ℂ (tr (iOf x)) x) ((tr i ⟨x, v⟩).2) := by
      rw [Trivialization.coordChangeL_apply (tr i) (tr (iOf x)) ⟨hbi, hbi0⟩,
        Trivialization.symm_apply_apply_mk (tr i) hbi]
    have hEg : ((tr i).coordChangeL ℂ (tr (iOf x)) x) ((tr i ⟨x, v⟩).2) =
        matToCLM (g (iOf x) i x) ((tr i ⟨x, v⟩).2) := by
      rw [hmatToCLM_apply]; dsimp only [g]; rw [hcc_mat (iOf x) i x, Φ.symm_apply_apply]
    rw [hcc, hEg, ← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hHinv_compat (iOf x) i x (hiOf x) hpi]
  have hinvF_eq : ∀ (i : S) (q : X × F), q.1 ∈ src i →
      invF q = (tr i).toOpenPartialHomeomorph.symm (q.1, matToCLM (H i q.1) q.2) := by
    rintro i ⟨x, v⟩ hxi
    dsimp only [invF]
    have hbi := htr_sub i hxi
    have hbi0 := htr_sub (iOf x) (hiOf x)
    have htarget : (x, matToCLM (H i x) v) ∈ (tr i).target := (tr i).mem_target.mpr hbi
    have hsrc : (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) ∈ (tr (iOf x)).source := by
      rw [(tr (iOf x)).mem_source, (tr i).proj_symm_apply htarget]; exact hbi0
    rw [← (tr (iOf x)).symm_apply_apply hsrc]
    congr 1
    apply Prod.ext
    · dsimp only; rw [(tr (iOf x)).coe_fst hsrc, (tr i).proj_symm_apply htarget]
    · dsimp only
      have hcc_eq := Trivialization.coordChangeL_apply (R := ℂ) (tr i) (tr (iOf x)) ⟨hbi, hbi0⟩ (matToCLM (H i x) v)
      rw [← Trivialization.mk_symm (tr i) hbi, ← hcc_eq]
      have hEg : ((tr i).coordChangeL ℂ (tr (iOf x)) x) (matToCLM (H i x) v) =
          matToCLM (g (iOf x) i x) (matToCLM (H i x) v) := by
        rw [hmatToCLM_apply (g (iOf x) i x)]; dsimp only [g]; rw [hcc_mat (iOf x) i x, Φ.symm_apply_apply]
      rw [hEg, ← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, ← hH_compat (iOf x) i x (hiOf x) hxi]
  have hleft : ∀ p : TotalSpace F V, invF (toF p) = p := fun p => by
    let i := iOf p.proj
    have hpi := hiOf p.proj
    have hbi := htr_sub i hpi
    dsimp only [invF, toF]
    rw [← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hH_mul_inv i p.proj hpi, hmatToCLM_one,
      ContinuousLinearMap.id_apply]
    have hpsrc : p ∈ (tr i).source := (tr i).mem_source.mpr hbi
    have hp1 : (p.proj, (tr i p).2) = tr i p := Prod.ext ((tr i).proj_toFun p hpsrc).symm rfl
    rw [hp1, (tr i).symm_apply_apply hpsrc]
  have hright : ∀ q : X × F, toF (invF q) = q := by
    rintro ⟨x, v⟩
    let i := iOf x
    have hxi := hiOf x
    have hbi := htr_sub i hxi
    have htarget : (x, matToCLM (H i x) v) ∈ (tr i).target := (tr i).mem_target.mpr hbi
    have hproj : ((tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v)).proj = x := (tr i).proj_symm_apply htarget
    dsimp only [invF]
    rw [htoF_eq i _ (hproj.symm ▸ hxi), hproj, (tr i).apply_symm_apply htarget]
    dsimp only
    rw [← ContinuousLinearMap.comp_apply, ← hmatToCLM_mul, hH_inv_mul i x hxi, hmatToCLM_one,
      ContinuousLinearMap.id_apply]
  have htoF_cont : Continuous toF := by
    rw [continuous_iff_continuousAt]; intro p
    let i := iOf p.proj
    have hpi := hiOf p.proj
    let U : Set (TotalSpace F V) := TotalSpace.proj ⁻¹' src i
    have hUo : IsOpen U := (hsrc_o i).preimage (FiberBundle.continuous_proj F V)
    have hev : toF =ᶠ[𝓝 p] fun q => (q.proj, matToCLM (Hinv i q.proj) ((tr i q).2)) := by
      filter_upwards [hUo.mem_nhds hpi] with q hq; exact htoF_eq i q hq
    have hc1 : ContinuousAt (fun q : TotalSpace F V => q.proj) p := (FiberBundle.continuous_proj F V).continuousAt
    have hcH : ContinuousAt (fun q : TotalSpace F V => matToCLM (Hinv i q.proj)) p :=
      ContinuousAt.comp (g := fun y => matToCLM (Hinv i y)) (f := TotalSpace.proj)
        ((hHinv_md i).continuousOn.continuousAt ((hsrc_o i).mem_nhds hpi)) hc1
    have hctr : ContinuousAt (fun q : TotalSpace F V => (tr i q).2) p :=
      continuous_snd.continuousAt.comp ((tr i).continuousOn.continuousAt
        ((tr i).open_source.mem_nhds ((tr i).mem_source.mpr (htr_sub i hpi))))
    have hc2 : ContinuousAt (fun q : TotalSpace F V => matToCLM (Hinv i q.proj) ((tr i q).2)) p :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hcH.prodMk hctr)
    exact (hc1.prodMk hc2).congr hev.symm
  have hinvF_cont : Continuous invF := by
    rw [continuous_iff_continuousAt]; rintro ⟨x, v⟩
    let i := iOf x
    have hxi := hiOf x
    let U : Set (X × F) := src i ×ˢ Set.univ
    have hUo : IsOpen U := (hsrc_o i).prod isOpen_univ
    have hev : invF =ᶠ[𝓝 (x, v)] fun q => (tr i).toOpenPartialHomeomorph.symm (q.1, matToCLM (H i q.1) q.2) := by
      filter_upwards [hUo.mem_nhds ⟨hxi, Set.mem_univ v⟩] with q hq; exact hinvF_eq i q hq.1
    have hcH : ContinuousAt (fun q : X × F => matToCLM (H i q.1)) (x, v) :=
      ContinuousAt.comp (g := fun y => matToCLM (H i y)) (f := Prod.fst)
        ((hH_md i).continuousOn.continuousAt ((hsrc_o i).mem_nhds hxi)) continuous_fst.continuousAt
    have hc2 : ContinuousAt (fun q : X × F => matToCLM (H i q.1) q.2) (x, v) :=
      (isBoundedBilinearMap_apply.continuous.continuousAt).comp (hcH.prodMk continuous_snd.continuousAt)
    have hcp : ContinuousAt (fun q : X × F => (q.1, matToCLM (H i q.1) q.2)) (x, v) :=
      continuous_fst.continuousAt.prodMk hc2
    have htr_inv : ContinuousAt (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) :=
      (tr i).toOpenPartialHomeomorph.symm.continuousOn.continuousAt
        ((tr i).open_target.mem_nhds ((tr i).mem_target.mpr (htr_sub i hxi)))
    exact (ContinuousAt.comp (g := (tr i).toOpenPartialHomeomorph.symm)
      (f := fun q : X × F => (q.1, matToCLM (H i q.1) q.2)) htr_inv hcp).congr hev.symm
  let e : Trivialization F (TotalSpace.proj : TotalSpace F V → X) :=
    { toFun := toF
      invFun := invF
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun p _ => hleft p
      right_inv' := fun q _ => hright q
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := htoF_cont.continuousOn
      continuousOn_invFun := hinvF_cont.continuousOn
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := by simp
      target_eq := by simp
      proj_toFun := fun _ _ => rfl }
  have he_lin : e.IsLinear ℂ :=
    { linear := fun b0 _ => by
        let i := iOf b0
        have hbi : b0 ∈ (tr i).baseSet := htr_sub i (hiOf b0)
        have hlin_tr : IsLinearMap ℂ (fun y : V b0 => (tr i ⟨b0, y⟩).2) := (tr i).linear ℂ hbi
        exact
          { map_add := fun u w => by
              change matToCLM (Hinv i b0) ((tr i ⟨b0, u + w⟩).2) =
                matToCLM (Hinv i b0) ((tr i ⟨b0, u⟩).2) + matToCLM (Hinv i b0) ((tr i ⟨b0, w⟩).2)
              rw [hlin_tr.map_add, map_add]
            map_smul := fun z0 u => by
              change matToCLM (Hinv i b0) ((tr i ⟨b0, z0 • u⟩).2) =
                z0 • matToCLM (Hinv i b0) ((tr i ⟨b0, u⟩).2)
              rw [hlin_tr.map_smul, map_smul] } }
  refine ⟨e, rfl, he_lin, fun e' _ => ⟨?_, ?_⟩⟩
  · intro x₀ hx₀
    let i := iOf x₀
    have hxi := hiOf x₀
    have hU : IsOpen (e'.baseSet ∩ src i) := e'.open_baseSet.inter (hsrc_o i)
    have hcc1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F)) x₀ :=
      (contMDiffOn_coordChangeL e' (tr i)).contMDiffAt
        ((e'.open_baseSet.inter (tr i).open_baseSet).mem_nhds ⟨hx₀, htr_sub i hxi⟩)
    have hHinv_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (Hinv i x)) x₀ :=
      (hHinv_md i).contMDiffAt ((hsrc_o i).mem_nhds hxi)
    have hcomp_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => (matToCLM (Hinv i x)).comp (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F)) x₀ :=
      hHinv_at.clm_comp hcc1
    have hev : (fun x => ((@Trivialization.coordChangeL ℂ X F V _ _ _ _ _ _ _ _ e' e _ he_lin x) : F →L[ℂ] F)) =ᶠ[𝓝 x₀]
        fun x => (matToCLM (Hinv i x)).comp (e'.coordChangeL ℂ (tr i) x : F →L[ℂ] F) := by
      filter_upwards [hU.mem_nhds ⟨hx₀, hxi⟩] with x ⟨hbe', hbi⟩
      ext v
      have h1 := @Trivialization.coordChangeL_apply ℂ X F V _ _ _ _ _ _ _ _ e' e _ he_lin x ⟨hbe', mem_univ x⟩ v
      have h2 := Trivialization.coordChangeL_apply (R := ℂ) e' (tr i) ⟨hbe', htr_sub i hbi⟩ v
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
      rw [h1, h2]
      exact congrArg Prod.snd (htoF_eq i ⟨x, e'.symm x v⟩ hbi)
    exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  · intro x₀ hx₀
    let i := iOf x₀
    have hxi := hiOf x₀
    have hU : IsOpen (e'.baseSet ∩ src i) := e'.open_baseSet.inter (hsrc_o i)
    have hcc1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F)) x₀ :=
      (contMDiffOn_coordChangeL (tr i) e').contMDiffAt
        (((tr i).open_baseSet.inter e'.open_baseSet).mem_nhds ⟨htr_sub i hxi, hx₀⟩)
    have hH_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω (fun x => matToCLM (H i x)) x₀ :=
      (hH_md i).contMDiffAt ((hsrc_o i).mem_nhds hxi)
    have hcomp_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, F →L[ℂ] F) ω
        (fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F).comp (matToCLM (H i x))) x₀ :=
      hcc1.clm_comp hH_at
    have hev : (fun x => ((@Trivialization.coordChangeL ℂ X F V _ _ _ _ _ _ _ _ e e' he_lin _ x) : F →L[ℂ] F)) =ᶠ[𝓝 x₀]
        fun x => ((tr i).coordChangeL ℂ e' x : F →L[ℂ] F).comp (matToCLM (H i x)) := by
      filter_upwards [hU.mem_nhds ⟨hx₀, hxi⟩] with x ⟨hbe', hbi⟩
      ext v
      have h1 := @Trivialization.coordChangeL_apply ℂ X F V _ _ _ _ _ _ _ _ e e' he_lin _ x ⟨mem_univ x, hbe'⟩ v
      have h2 := Trivialization.coordChangeL_apply (R := ℂ) (tr i) e' ⟨htr_sub i hbi, hbe'⟩ (matToCLM (H i x) v)
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h1 h2 ⊢
      rw [h1, h2]
      have hmk1 : (⟨x, e.symm x v⟩ : TotalSpace F V) = e.toOpenPartialHomeomorph.symm (x, v) :=
        Trivialization.mk_symm e (mem_univ x) v
      have hmk2 : (⟨x, (tr i).symm x (matToCLM (H i x) v)⟩ : TotalSpace F V) =
          (tr i).toOpenPartialHomeomorph.symm (x, matToCLM (H i x) v) :=
        Trivialization.mk_symm (tr i) (htr_sub i hbi) (matToCLM (H i x) v)
      rw [hmk1, hmk2]
      exact congrArg (fun p => (e' p).2) (hinvF_eq i (x, v) hbi)
    exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt

end

end OMA.R_mo_259966_R1

end

section -- mo-259966.R1.H1.lean (verbatim; 0 declarations already emitted)
private abbrev Y := ℂ
private abbrev R0 := ℝ
open Metric renaming ball→K0,closedBall→K1,mem_ball→K2,mem_closedBall→K3,ball_subset_closedBall→K4,closedBall_subset_ball→K5,isOpen_ball→K6,ball_subset_ball→K7,closedBall_subset_closedBall→K8,mem_ball_self→K9,tendstoUniformlyOn_iff→Lz
open Filter.Eventually renaming of_forall→L0
open Complex renaming I→L1,norm_real→L3,exp→L4,continuous_ofReal→L5,norm_exp_ofReal_mul_I→L6,ofReal_mul→Lt,real_smul→Lu,star_def→Lv
open Real renaming pi→L7,norm_of_nonneg→L8,sqrt→L9,sq_sqrt→Z0,sqrt_mul→Z1,pi_pos→Z2,dist_eq→Lw,sqrt_sq→Lx,sqrt_nonneg→Ly
open Finset renaming sum_nonneg→Z3,sum_le_sum→Z4,sum_congr→Z5,mul_sum→Z6,sum_mul→Z7,single_le_sum→Z8,mem_univ→Z9,univ→W0,sum_eq_zero→W1,sum_apply→Ls
open Set renaming mem_preimage→W2,inter_subset_left→W3,inter_subset_right→W4,indicator_of_mem→W5,indicator_of_notMem→W6,image_mono→W7,univ→W8,Ioo→W9,Icc→T0,inter_subset_inter_left→Kl,mem_compl_iff→Lo,subset_univ→Lq,mem_univ→Lr
open Matrix renaming mulVec→T1,mulVec_add→T2,mulVec_smul→T3,mulVec_mulVec→T4,one_mulVec→T5
open ContinuousLinearMap renaming apply→T6
open Classical renaming propDecidable→T7,choose→T8,choose_spec→T9
open Pi renaming smul_apply→U0,add_apply→U1,sub_apply→U2,single→U3
open WithLp renaming toLp→U4
open intervalIntegral renaming integral_of_le→U5
open MeasureTheory renaming volume→U6,IntegrableOn→U7,Integrable→U8,AEStronglyMeasurable→U9,MemLp→V0,setIntegral_congr_fun→V1,setIntegral_mono_on→V2,integral_congr_ae→V3,ae_restrict_of_ae_restrict_of_subset→V4,ae_restrict_mem→V5,integral_add→V6,integral_sub→V7,integral_const_mul→V8,integral_mono→V9,integral_nonneg→M1,setIntegral_nonneg→M2,norm_integral_le_integral_norm→M3,integrable_indicator_iff→M4,integral_eq_zero_iff_of_nonneg→M5,memLp_two_iff_integrable_sq_norm→M6,setIntegral_mono_set→Zb,integral_zero→Zc
open _root_ renaming EuclideanSpace→M7,ContinuousOn→M8,Continuous→M9,continuousOn_finsetSum→N0,continuous_const→N1,continuous_id→N2,DifferentiableAt→N3,DifferentiableOn→N4,differentiableAt_const→N5,ContDiffOn→N6,ContDiffAt→N7,ContDiff→N8,contDiffOn_const→N9,HasCompactSupport→G0,TopologicalSpace→G1,ChartedSpace→G2,SecondCountableTopology→G3,ConnectedSpace→G4,IsManifold→G5,mul_le_mul_of_nonneg_left→G6,mul_le_mul_of_nonneg_right→G7,sq_nonneg→G8,circleMap→G9,isCompact_closedBall→D0,MeasurableSet→D1,measurableSet_ball→D2,IsCompact→D3,IsOpen→D4,isOpen_interior→D5,isOpen_univ→D6,IsClosed→D7,connectedComponentIn→D8,dist_zero_right→D9,dist_eq_norm→B0,norm_mul→B1,norm_div→B2,norm_nonneg→B3,mul_nonneg→B4,div_pos→B5,smul_eq_mul→B6,image_eq_zero_of_notMem_tsupport→B7,tsupport→B8,closure→B9,inner→Ka,norm_add_le→Kb,norm_sum_le→Kd,dotProduct→Ke,abs_of_nonneg→Kf,subset_closure→Kg,isClosed_closure→Kh,isClosed_tsupport→Ki,le_max_left→Km,le_max_right→Ko,dif_pos→Kp,dif_neg→Kq,fderiv→Kr,mul_comm→Ks,mul_assoc→Kt,norm_sub_le→Ku,congrFun→Kv,congrArg→Kw,zero_add→Kz,add_zero→La,one_mul→Lb,mul_one→Lc,mul_zero→Ld,zero_mul→Le,sub_self→Lf,sub_zero→Lg,le_antisymm→Lh,norm_neg→Li,norm_zero→Lj,mul_pow→Lk,div_le_iff₀→Ll,div_lt_iff₀→Lm,isOpen_iUnion→Zd,pow_ne_zero→Ze,le_rfl→Zf,lt_of_le_of_lt→Zg,sq_pos_of_pos→Zh,inv_mul_cancel₀→Zi,map_add→Zj,map_smul→Zk,map_zero→Zl
open Function renaming comp_apply→Ky
open HasCompactSupport renaming of_support_subset_isCompact→Ln
open Filter renaming eventually_ge_atTop→Za,Tendsto→Zm,atTop→Zn
section S1
noncomputable section
open Complex Real Set Filter Topology MeasureTheory
namespace MO259966.DbarCalc
def dbar (f:Y→ Y) (z:Y) : Y :=
 (1 / 2:Y)*(Kr R0 f z 1+L1*Kr R0 f z L1)
lemma qg {f g:Y→ Y} {z:Y} (h:f =ᶠ[𝓝 z] g) :
  dbar f z=dbar g z:=by
 simp only [dbar,h.fderiv_eq]
lemma Qn (c z:Y) : dbar (fun _=>c) z=0:=by simp [dbar]
lemma q44 {f g:Y→ Y} {z:Y}
  (hf:N3 R0 f z) (hg:N3 R0 g z) :
  dbar (fun w=>f w+g w) z=dbar f z+dbar g z:=by
 simp only [dbar,fderiv_fun_add hf hg,FunLike.coe_add,U1];ring
lemma q4h {f g:Y→ Y} {z:Y}
  (hf:N3 R0 f z) (hg:N3 R0 g z) :
  dbar (fun w=>f w - g w) z=dbar f z - dbar g z:=by
 simp only [dbar,fderiv_fun_sub hf hg,FunLike.coe_sub,U2];ring
lemma q3j (c:Y) {f:Y→ Y} {z:Y} (hf:N3 R0 f z) :
  dbar (fun w=>c*f w) z=c*dbar f z:=by
 have h1:Kr R0 (fun w=>c*f w) z =
   (ContinuousLinearMap.mulLeftRight R0 Y c 1).comp (Kr R0 f z):=by
  have h0:(fun w=>c*f w)=fun w=>(ContinuousLinearMap.mulLeftRight R0 Y c 1) (f w):=by ext w;simp
  rw [h0];exact ((ContinuousLinearMap.mulLeftRight R0 Y c 1).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
 simp only [dbar,h1,ContinuousLinearMap.comp_apply,ContinuousLinearMap.mulLeftRight_apply,
  Lc]
 ring
lemma q1q {f g:Y→ Y} {z:Y}
  (hf:N3 R0 f z) (hg:N3 R0 g z) :
  dbar (fun w=>f w*g w) z=dbar f z*g z+f z*dbar g z:=by
 have h:Kr R0 (fun w=>f w*g w) z=f z•Kr R0 g z+g z•Kr R0 f z :=
  (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
 simp only [dbar,h,FunLike.coe_add,FunLike.coe_smul,U1,U0,B6];ring
lemma qy {f:Y→ Y} {z:Y} (hf:N3 Y f z) :
  dbar f z=0:=by
 have hr:Kr R0 f z=(Kr Y f z).restrictScalars R0 :=
  (hf.hasFDerivAt.restrictScalars R0).fderiv
 have h1:Kr R0 f z 1=Kr Y f z 1:=by rw [hr];rfl
 have h2:Kr R0 f z L1=Kr Y f z L1:=by rw [hr];rfl
 have hI:Kr Y f z L1=L1*Kr Y f z 1:=by
  have:=(Kr Y f z).map_smul L1 (1:Y)
  simp only [B6,Lc] at this;exact this
 simp only [dbar,h1,h2,hI];ring_nf;simp [Complex.I_sq]
lemma q04 {f:Y→ Y} {z:Y} :
  N3 Y f z↔N3 R0 f z∧dbar f z=0:=by
 constructor
 · intro hf
   exact ⟨hf.restrictScalars R0,qy hf⟩
 · rintro ⟨h5,hd⟩
   set a:Y:=Kr R0 f z 1
   have hI:Kr R0 f z L1=L1*a:=by
    have h0:a+L1*Kr R0 f z L1=0:=by
     have:=hd
     simp only [dbar] at this
     have h2:(1 / 2:Y)≠0:=by norm_num
     exact (mul_eq_zero.mp this).resolve_left h2
    have:=Kw (fun u=>(-L1)*u) h0
    simp only [Ld,mul_add,← Kt] at this
    have h4 : -L1*L1=1:=by simp
    rw [h4,Lb] at this
    linear_combination this
   let L:Y →L[Y] Y:=ContinuousLinearMap.smulRight (ContinuousLinearMap.id Y Y) a
   have h1:Kr R0 f z=L.restrictScalars R0:=by
    ext w
    have hw:w=w.re•(1:Y)+w.im•L1:=by simp [Lu,Complex.re_add_im]
    conv_lhs=>rw [hw]
    change Kr R0 f z (w.re•(1:Y)+w.im•L1)=L w
    simp only [Zj,Zk,L,ContinuousLinearMap.smulRight_apply,
     ContinuousLinearMap.id_apply,B6,hI,a]
    conv_rhs=>rw [hw]
    simp only [Lu];ring
   have h3:HasFDerivAt f L z:=by rw [hasFDerivAt_iff_isLittleO_nhds_zero];have h0:=h5.hasFDerivAt;rw [h1,hasFDerivAt_iff_isLittleO_nhds_zero] at h0;exact h0
   exact h3.differentiableAt
lemma q0n {f φ:Y→ Y} {z:Y}
  (hf:N3 R0 f (φ z)) (h0:N3 Y φ z) :
  dbar (f ∘ φ) z=star (deriv φ z)*dbar f (φ z):=by
 have h4:Kr R0 φ z=(Kr Y φ z).restrictScalars R0 :=
  (h0.hasFDerivAt.restrictScalars R0).fderiv
 have h3:Kr R0 (f ∘ φ) z=(Kr R0 f (φ z)).comp (Kr R0 φ z) :=
  (hf.hasFDerivAt.comp z (h0.restrictScalars R0).hasFDerivAt).fderiv
 set a:Y:=deriv φ z
 have h1:Kr R0 φ z 1=a:=by rw [h4];change Kr Y φ z 1=a;rw [h0.hasDerivAt.hasFDerivAt.fderiv];simp [a]
 have h2:Kr R0 φ z L1=L1*a:=by rw [h4];change Kr Y φ z L1=L1*a;have hm:=(Kr Y φ z).map_smul L1 (1:Y);simp only [B6,Lc] at hm;rw [hm,h0.hasDerivAt.hasFDerivAt.fderiv];simp [a]
 have h6:a=a.re•(1:Y)+a.im•L1:=by simp [Lu,Complex.re_add_im]
 have h9:L1*a=(-a.im)•(1:Y)+a.re•L1:=by apply Complex.ext <;> simp [Lu]
 have h7:Kr R0 (f ∘ φ) z 1=(a.re:Y)*Kr R0 f (φ z) 1 +
   (a.im:Y)*Kr R0 f (φ z) L1:=by
  rw [h3,ContinuousLinearMap.comp_apply,h1,h6,Zj,Zk,Zk];simp [Lu]
 have h8:Kr R0 (f ∘ φ) z L1=(-a.im:Y)*Kr R0 f (φ z) 1 +
   (a.re:Y)*Kr R0 f (φ z) L1:=by
  rw [h3,ContinuousLinearMap.comp_apply,h2,h9,Zj,Zk,Zk];simp [Lu]
 have h5:star a=(a.re:Y) - (a.im:Y)*L1:=by apply Complex.ext <;> simp
 simp only [dbar,h7,h8,h5];ring_nf;simp [Complex.I_sq];ring
lemma q09 {φ:Y→ Y} {z:Y} (h1:N3 Y φ z) :
  |(Kr R0 φ z).det| = ‖deriv φ z‖ ^ 2:=by
 set a:Y:=deriv φ z
 have h4:Kr R0 φ z=(Kr Y φ z).restrictScalars R0 :=
  (h1.hasFDerivAt.restrictScalars R0).fderiv
 have h0:∀ w:Y,Kr R0 φ z w=a*w:=by intro w;rw [h4];change Kr Y φ z w=a*w;rw [h1.hasDerivAt.hasFDerivAt.fderiv];simp [a,Ks]
 have h2:(Kr R0 φ z).det=‖a‖ ^ 2:=by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI]
  have h3:LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
    (Kr R0 φ z).toLinearMap=Matrix.of ![![a.re,-a.im],![a.im,a.re]]:=by
   ext i j
   fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply,Complex.basisOneI,h0]
  rw [h3,Matrix.det_fin_two_of];rw [Complex.sq_norm,Complex.normSq_apply];ring
 rw [h2,Kf (G8 _)]
lemma q16 {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  (f:Y→ E) :
  ∫ z:Y,f z=∫ p:R0 × R0,f (p.1+p.2*L1):=by
 have h0:=Complex.volume_preserving_equiv_real_prod.symm;rw [← h0.integral_comp'];congr 1;ext ⟨x,y⟩;change f (Complex.equivRealProd.symm (x,y))=f ((x:Y)+(y:Y)*L1);congr 1;apply Complex.ext <;> simp
lemma q2n {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  {f:Y→ E} (hf:U8 f U6) :
  ∫ z:Y,f z=∫ x:R0,∫ y:R0,f (x+y*L1):=by
 rw [q16]
 have h2:U8 (fun p:R0 × R0=>f (p.1+p.2*L1)) U6:=by
  have h0:=Complex.volume_preserving_equiv_real_prod.symm;have h1:=(h0.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hf
  refine h1.congr (L0 fun ⟨x,y⟩ => ?_)
  change f (Complex.equivRealProd.symm (x,y))=f ((x:Y)+(y:Y)*L1);congr 1;apply Complex.ext <;> simp
 exact integral_prod _ h2
lemma q1z {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  {f:Y→ E} (hf:U8 f U6) :
  ∫ z:Y,f z=∫ y:R0,∫ x:R0,f (x+y*L1):=by
 rw [q16]
 have h2:U8 (fun p:R0 × R0=>f (p.1+p.2*L1)) U6:=by
  have h0:=Complex.volume_preserving_equiv_real_prod.symm;have h1:=(h0.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).2 hf
  refine h1.congr (L0 fun ⟨x,y⟩ => ?_)
  change f (Complex.equivRealProd.symm (x,y))=f ((x:Y)+(y:Y)*L1);congr 1;apply Complex.ext <;> simp
 exact integral_prod_symm _ h2
lemma q3d {h:Y→ Y} {x y:R0}
  (hd:N3 R0 h ((x:Y)+(y:Y)*L1)) :
  HasDerivAt (fun t:R0=>h ((t:Y)+(y:Y)*L1))
   (Kr R0 h ((x:Y)+(y:Y)*L1) 1) x:=by
 have h0:HasDerivAt (fun t:R0=>(t:Y)+(y:Y)*L1) (1:Y) x:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=x)).add_const ((y:Y)*L1)
 exact hd.hasFDerivAt.comp_hasDerivAt x h0
lemma q3e {h:Y→ Y} {x y:R0}
  (hd:N3 R0 h ((x:Y)+(y:Y)*L1)) :
  HasDerivAt (fun t:R0=>h ((x:Y)+(t:Y)*L1))
   (Kr R0 h ((x:Y)+(y:Y)*L1) L1) y:=by
 have h0:HasDerivAt (fun t:R0=>(x:Y)+(t:Y)*L1) L1 y:=by
  have h1:HasDerivAt (fun t:R0=>(t:Y)*L1) L1 y:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=y)).mul_const L1
  simpa using h1.const_add (x:Y)
 exact hd.hasFDerivAt.comp_hasDerivAt y h0
lemma q1k {h:Y→ Y}
  (hc:N8 R0 1 h) (h8:G0 h) :
  ∫ z:Y,dbar h z=0:=by
 obtain ⟨R,hm,hR⟩ : ∃ R:R0,0 < R∧∀ z:Y,R≤ ‖z‖→ h z=0:=by
  obtain ⟨R,hR⟩:=(h8.isCompact.isBounded.subset_closedBall (0:Y))
  refine ⟨max R 0+1,by linarith [Ko R 0],fun z hz => ?_⟩
  by_contra hne
  have hj:z∈K1 (0:Y) R:=hR (subset_tsupport h hne);rw [K3,D9] at hj;linarith [Km R 0]
 have h1:M9 (fun z=>Kr R0 h z):=hc.continuous_fderiv one_ne_zero
 have h0:M9 (fun z=>Kr R0 h z 1) :=
  (T6 R0 Y (1:Y)).continuous.comp h1
 have h2:M9 (fun z=>Kr R0 h z L1) :=
  (T6 R0 Y L1).continuous.comp h1
 have hg:G0 (fun z=>Kr R0 h z 1):=by
  refine Ln h8.isCompact fun z hz => ?_
  by_contra hnot
  have h3:h =ᶠ[𝓝 z] fun _=>0:=by
   filter_upwards [(Ki h).isOpen_compl.mem_nhds hnot] with w hw
   exact B7 hw
  have:Kr R0 h z 1=0:=by rw [h3.fderiv_eq];simp
  exact hz this
 have ha:G0 (fun z=>Kr R0 h z L1):=by
  refine Ln h8.isCompact fun z hz => ?_
  by_contra hnot
  have h3:h =ᶠ[𝓝 z] fun _=>0:=by
   filter_upwards [(Ki h).isOpen_compl.mem_nhds hnot] with w hw
   exact B7 hw
  have:Kr R0 h z L1=0:=by rw [h3.fderiv_eq];simp
  exact hz this
 have h5:U8 (fun z=>Kr R0 h z 1) U6 :=
  h0.integrable_of_hasCompactSupport hg
 have h4:U8 (fun z=>Kr R0 h z L1) U6 :=
  h2.integrable_of_hasCompactSupport ha
 have hh : ∫ z:Y,Kr R0 h z 1=0:=by
  rw [q1z h5]
  refine integral_eq_zero_of_ae (L0 fun y => ?_)
  have h9:∀ x:R0,x∉Set.Ioc (-(R+1)) (R+1) →
    Kr R0 h ((x:Y)+(y:Y)*L1) 1=0:=by
   intro x hx
   have h7:R < ‖(x:Y)+(y:Y)*L1‖ := by
    have hn : |x|≤ ‖(x:Y)+(y:Y)*L1‖ := by simpa using Complex.abs_re_le_norm ((x:Y)+(y:Y)*L1)
    simp only [Set.mem_Ioc,not_and_or,not_lt,not_le] at hx
    rcases hx with hl | hk
    · linarith [neg_le_abs x]
    · linarith [le_abs_self x]
   have h6:D4 {w:Y | R < ‖w‖}:=isOpen_lt N1 continuous_norm
   have h3:h =ᶠ[𝓝 ((x:Y)+(y:Y)*L1)] fun _=>0:=by
    filter_upwards [h6.mem_nhds h7] with w hw
    exact hR w (le_of_lt hw)
   rw [h3.fderiv_eq];simp
  have hb:(∫ x:R0,Kr R0 h ((x:Y)+(y:Y)*L1) 1) =
    ∫ x in (-(R+1))..(R+1),Kr R0 h ((x:Y)+(y:Y)*L1) 1:=by
   rw [U5 (by linarith)]
   symm
   exact setIntegral_eq_integral_of_forall_compl_eq_zero h9
  change (∫ x:R0,Kr R0 h ((x:Y)+(y:Y)*L1) 1)=0;rw [hb]
  have hd:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f:=fun t:R0=>h ((t:Y)+(y:Y)*L1))
   (f':=fun t:R0=>Kr R0 h ((t:Y)+(y:Y)*L1) 1)
   (a := -(R+1)) (b:=R+1)
   (fun t _=>q3d (hc.differentiable one_ne_zero _))
   ((h0.comp (Complex.continuous_ofReal.add N1)).intervalIntegrable _ _)
  rw [hd]
  have he:h (((R+1:R0) : Y)+(y:Y)*L1)=0:=by
   apply hR
   have:=Complex.abs_re_le_norm (((R+1:R0) : Y)+(y:Y)*L1)
   simp only [add_re,ofReal_re,mul_re,I_re,Ld,ofReal_im,I_im,Lc,Lf,
    La] at this
   linarith [le_abs_self (R+1)]
  have hf:h (((-(R+1) : R0) : Y)+(y:Y)*L1)=0:=by
   apply hR
   have:=Complex.abs_re_le_norm (((-(R+1) : R0) : Y)+(y:Y)*L1)
   simp only [add_re,ofReal_re,mul_re,I_re,Ld,ofReal_im,I_im,Lc,Lf,
    La] at this
   linarith [neg_le_abs (-(R+1))]
  rw [he,hf,Lf]
 have hi : ∫ z:Y,Kr R0 h z L1=0:=by
  rw [q2n h4]
  refine integral_eq_zero_of_ae (L0 fun x => ?_)
  have h9:∀ y:R0,y∉Set.Ioc (-(R+1)) (R+1) →
    Kr R0 h ((x:Y)+(y:Y)*L1) L1=0:=by
   intro y hy
   have h7:R < ‖(x:Y)+(y:Y)*L1‖ := by
    have ho : |y|≤ ‖(x:Y)+(y:Y)*L1‖ := by simpa using Complex.abs_im_le_norm ((x:Y)+(y:Y)*L1)
    simp only [Set.mem_Ioc,not_and_or,not_lt,not_le] at hy
    rcases hy with hl | hk
    · linarith [neg_le_abs y]
    · linarith [le_abs_self y]
   have h6:D4 {w:Y | R < ‖w‖}:=isOpen_lt N1 continuous_norm
   have h3:h =ᶠ[𝓝 ((x:Y)+(y:Y)*L1)] fun _=>0:=by
    filter_upwards [h6.mem_nhds h7] with w hw
    exact hR w (le_of_lt hw)
   rw [h3.fderiv_eq];simp
  have hb:(∫ y:R0,Kr R0 h ((x:Y)+(y:Y)*L1) L1) =
    ∫ y in (-(R+1))..(R+1),Kr R0 h ((x:Y)+(y:Y)*L1) L1:=by
   rw [U5 (by linarith)]
   symm
   exact setIntegral_eq_integral_of_forall_compl_eq_zero h9
  change (∫ y:R0,Kr R0 h ((x:Y)+(y:Y)*L1) L1)=0;rw [hb]
  have hd:=intervalIntegral.integral_eq_sub_of_hasDerivAt
   (f:=fun t:R0=>h ((x:Y)+(t:Y)*L1))
   (f':=fun t:R0=>Kr R0 h ((x:Y)+(t:Y)*L1) L1)
   (a := -(R+1)) (b:=R+1)
   (fun t _=>q3e (hc.differentiable one_ne_zero _))
   ((h2.comp (continuous_const.add (Complex.continuous_ofReal.mul N1))).intervalIntegrable _ _)
  rw [hd]
  have he:h ((x:Y)+((R+1:R0) : Y)*L1)=0:=by
   apply hR
   have:=Complex.abs_im_le_norm ((x:Y)+((R+1:R0) : Y)*L1)
   simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,Lc,I_re,Ld,
    La,Kz] at this
   linarith [le_abs_self (R+1)]
  have hf:h ((x:Y)+((-(R+1) : R0) : Y)*L1)=0:=by
   apply hR
   have:=Complex.abs_im_le_norm ((x:Y)+((-(R+1) : R0) : Y)*L1)
   simp only [add_im,ofReal_im,mul_im,ofReal_re,I_im,Lc,I_re,Ld,
    La,Kz] at this
   linarith [neg_le_abs (-(R+1))]
  rw [he,hf,Lf]
 change ∫ z:Y,(1 / 2:Y)*(Kr R0 h z 1+L1*Kr R0 h z L1)=0
 rw [V8,V6 h5 (h4.const_mul L1),
  V8,hh,hi]
 ring
lemma q0o {u v:Y→ Y}
  (hu:N8 R0 1 u) (hv:N8 R0 1 v)
  (h3:G0 u∨G0 v) :
  ∫ z:Y,dbar u z*v z = - ∫ z:Y,u z*dbar v z:=by
 have h7:N8 R0 1 (fun z=>u z*v z):=hu.mul hv
 have h6:G0 (fun z=>u z*v z):=by
  rcases h3 with h4 | h5
  · exact h4.mul_right
  · exact h5.mul_left
 have h0 : ∫ z:Y,dbar (fun w=>u w*v w) z=0 :=
  q1k h7 h6
 have ha:(fun z=>dbar (fun w=>u w*v w) z) =
   fun z=>dbar u z*v z+u z*dbar v z:=by
  ext z;exact q1q (hu.differentiable one_ne_zero z) (hv.differentiable one_ne_zero z)
 rw [ha] at h0
 have h1:∀(f:Y→ Y),N8 R0 1 f→ M9 (dbar f):=fun f hf=>by
  unfold dbar
  exact continuous_const.mul
   (((T6 R0 Y (1:Y)).continuous.comp (hf.continuous_fderiv one_ne_zero)).add
    (continuous_const.mul ((T6 R0 Y L1).continuous.comp
     (hf.continuous_fderiv one_ne_zero))))
 have h2:∀(f:Y→ Y),G0 f→ G0 (dbar f) :=
  fun f hb=>Ln hb.isCompact fun z hz=>by
   by_contra hnot
   have h9:f =ᶠ[𝓝 z] fun _=>0:=by
    filter_upwards [(Ki f).isOpen_compl.mem_nhds hnot] with w hw
    exact B7 hw
   exact hz (by rw [qg h9,Qn])
 have hc:U8 (fun z=>dbar u z*v z) U6:=by
  refine ((h1 u hu).mul hv.continuous).integrable_of_hasCompactSupport ?_
  rcases h3 with h4 | h5
  · exact (h2 u h4).mul_right
  · exact h5.mul_left
 have h8:U8 (fun z=>u z*dbar v z) U6:=by
  refine (hu.continuous.mul (h1 v hv)).integrable_of_hasCompactSupport ?_
  rcases h3 with h4 | h5
  · exact h4.mul_right
  · exact (h2 v h5).mul_left
 rw [V6 hc h8] at h0;exact eq_neg_of_add_eq_zero_left h0
def qw (R:R0) (g:Y→ Y) (z:Y) : Y :=
 -(1 / (L7:Y)) *
  ∫ r in (0:R0)..R,∫ θ in (0:R0)..(2*L7),
   g (z+(r:Y)*L4 (L1*(θ:Y))) *
    L4 (-(L1*(θ:Y)))
def q9 (p:R0 × R0) : Y :=
 (p.1:Y)*L4 (L1*(p.2:Y))
def qo (p:R0 × R0) : Y :=
 L4 (-(L1*(p.2:Y)))
lemma qv:M9 q9 :=
 (Complex.continuous_ofReal.comp continuous_fst).mul
  (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
lemma Qe:M9 qo :=
 Complex.continuous_exp.comp
  (continuous_neg.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
lemma q45 (p:R0 × R0) : ‖qo p‖ = 1:=by
 unfold qo
 have h : -(L1*(p.2:Y))=((-p.2:R0) : Y)*L1:=by push_cast;ring
 rw [h,L6]
lemma qx {R:R0} (hR:0≤ R) {g:Y→ Y} (hg:M9 g) (z:Y) :
  qw R g z =
   -(1 / (L7:Y)) *
    ∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
     qo p•g (z+q9 p):=by
 have hS:D3 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  isCompact_Icc.prod isCompact_Icc
 have h1:M9 (fun p:R0 × R0=>qo p•g (z+q9 p)) :=
  Qe.smul (hg.comp (continuous_const.add qv))
 have h2:U7 (fun p:R0 × R0=>qo p•g (z+q9 p))
   (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) U6 :=
  h1.continuousOn.integrableOn_compact hS
 have h0:(volume.restrict (T0 (0:R0) R)).prod (volume.restrict (T0 (0:R0) (2*L7))) =
   volume.restrict (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  Measure.prod_restrict _ _
 rw [qw];congr 1
 rw [← h0,integral_prod _ (by rwa [h0])]
 rw [U5 hR];rw [← integral_Icc_eq_integral_Ioc];congr 1;ext r
 rw [U5 (by positivity)]
 rw [← integral_Icc_eq_integral_Ioc];congr 1;ext θ;simp [qo,q9,B6,Ks]
lemma q1o {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E] [NormedSpace Y E]
  [CompleteSpace E] {S:Set (R0 × R0)} (hS:D3 S) (h4:D1 S)
  {H:Y→ E} (hH:N8 R0 1 H) (z0:Y) :
  HasFDerivAt (fun z=>∫ p in S,qo p•H (z+q9 p))
   (∫ p in S,(qo p•(Kr R0 H (z0+q9 p)))) z0:=by
 let μ:Measure (R0 × R0):=volume.restrict S
 have h5:IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
 have hK:D3 (K1 z0 1 ×ˢ S):=(D0 z0 1).prod hS
 have h0:M9 (fun q:Y × (R0 × R0) =>
   qo q.2•Kr R0 H (q.1+q9 q.2)) :=
  (Qe.comp continuous_snd).smul
   ((hH.continuous_fderiv one_ne_zero).comp (continuous_fst.add (qv.comp continuous_snd)))
 obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn h0.continuousOn
 have h1:∀ z:Y,M9 (fun p=>qo p•H (z+q9 p)):=fun z =>
  Qe.smul (hH.continuous.comp (continuous_const.add qv))
 have h2:M9 (fun p=>qo p•Kr R0 H (z0+q9 p)) :=
  Qe.smul
   ((hH.continuous_fderiv one_ne_zero).comp (continuous_const.add qv))
 have h3:=hasFDerivAt_integral_of_dominated_of_fderiv_le
  (μ := μ)
  (F:=fun z p=>qo p•H (z+q9 p))
  (F':=fun z p=>qo p•Kr R0 H (z+q9 p))
  (bound:=fun _=>max M 0)
  (s:=K0 z0 1)
  (Metric.ball_mem_nhds z0 zero_lt_one)
  (L0 fun z=>(h1 z).aestronglyMeasurable)
  ((h1 z0).continuousOn.integrableOn_compact hS)
  h2.aestronglyMeasurable
  (ae_restrict_of_forall_mem h4 fun p hp z hz =>
   (hM (z,p) ⟨K4 hz,hp⟩).trans (Km M 0))
  (integrable_const (max M 0))
  (L0 fun p z _=>by
   have hc:=(hH.differentiable one_ne_zero (z+q9 p)).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := R0) (E:=Y) z).add_const (q9 p))
   rw [ContinuousLinearMap.comp_id] at hc
   exact hc.const_smul (qo p))
 exact h3
lemma q1r {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E] [NormedSpace Y E]
  {S:Set (R0 × R0)} (hS:D3 S) (h1:D1 S)
  {H:Y→ E} (hH:M9 H) :
  M9 (fun z=>∫ p in S,qo p•H (z+q9 p)):=by
 rw [continuous_iff_continuousAt];intro z0;let μ:Measure (R0 × R0):=volume.restrict S
 have h2:IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
 have hK:D3 (K1 z0 1 ×ˢ S):=(D0 z0 1).prod hS
 have h0:M9 (fun q:Y × (R0 × R0)=>qo q.2•H (q.1+q9 q.2)) :=
  (Qe.comp continuous_snd).smul
   (hH.comp (continuous_fst.add (qv.comp continuous_snd)))
 obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn h0.continuousOn
 exact continuousAt_of_dominated
  (bound:=fun _=>max M 0)
  (L0 fun z =>
   (Qe.smul (hH.comp (continuous_const.add qv))).aestronglyMeasurable)
  (Filter.eventually_of_mem (Metric.ball_mem_nhds z0 zero_lt_one) fun z hz =>
   ae_restrict_of_forall_mem h1 fun p hp =>
    (hM (z,p) ⟨K4 hz,hp⟩).trans (Km M 0))
  (integrable_const (max M 0))
  (L0 fun p =>
   (continuous_const.smul (hH.comp (continuous_id.add N1))).continuousAt)
lemma q1l :
  ∀(n : ℕ) {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E] [NormedSpace Y E]
   [CompleteSpace E] {S:Set (R0 × R0)},D3 S→ D1 S →
   ∀{H:Y→ E},N8 R0 (n:WithTop ℕ∞) H →
    N8 R0 (n:WithTop ℕ∞) (fun z=>∫ p in S,qo p•H (z+q9 p))
 | 0,_,_,_,_,_,_,hS,hSm,_,hH=>by rw [Nat.cast_zero,contDiff_zero];exact q1r hS hSm hH.continuous
 | n+1,E,_,_,_,_,S,hS,hSm,H,hH=>by
  have h2:N8 R0 1 H:=hH.of_le (by norm_cast;omega)
  have h1:∀ z,HasFDerivAt (fun w=>∫ p in S,qo p•H (w+q9 p))
    (∫ p in S,qo p•Kr R0 H (z+q9 p)) z :=
   q1o hS hSm h2
  rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
  refine ⟨fun z=>(h1 z).differentiableAt,?_,?_⟩
  · simp
  · have h0:Kr R0 (fun w=>∫ p in S,qo p•H (w+q9 p)) =
      fun z=>∫ p in S,qo p•Kr R0 H (z+q9 p):=by
     ext z v;rw [(h1 z).fderiv]
    rw [h0];rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv] at hH;exact q1l n hS hSm hH.2.2
open scoped ContDiff in
lemma q20 {R:R0} (hR:0≤ R) {g:Y→ Y} (hg:N8 R0 ∞ g) :
  N8 R0 ∞ (qw R g):=by
 have h0:qw R g=fun z => -(1 / (L7:Y)) *
   ∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•g (z+q9 p):=by
  ext z;exact qx hR hg.continuous z
 rw [h0]
 have hS:D3 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  isCompact_Icc.prod isCompact_Icc
 have h1:D1 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  measurableSet_Icc.prod measurableSet_Icc
 refine contDiff_const.mul ?_
 rw [contDiff_infty];intro n;exact q1l n hS h1 (hg.of_le (WithTop.coe_le_coe.mpr le_top))
lemma q3p {R:R0} (hR:0≤ R) {g:Y→ Y} (hg:N8 R0 1 g) (z v:Y) :
  Kr R0 (qw R g) z v=qw R (fun w=>Kr R0 g w v) z:=by
 have hS:D3 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  isCompact_Icc.prod isCompact_Icc
 have h5:D1 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  measurableSet_Icc.prod measurableSet_Icc
 have h3:qw R g=fun w => -(1 / (L7:Y)) •
   ∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•g (w+q9 p):=by
  ext w
  simpa [B6] using qx hR hg.continuous w
 rw [h3]
 have h4:HasFDerivAt
   (fun w => -(1 / (L7:Y)) •
    ∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
     qo p•g (w+q9 p))
   (-(1 / (L7:Y)) •
    ∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
     qo p•Kr R0 g (z+q9 p)) z :=
  (q1o hS h5 hg z).const_smul (-(1 / (L7:Y)))
 rw [h4.fderiv];simp only [FunLike.coe_smul,U0,B6]
 have h1:U7 (fun p=>qo p•Kr R0 g (z+q9 p))
   (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) U6 :=
  (Qe.smul
   ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add qv))).continuousOn.integrableOn_compact hS
 have h2:=(T6 R0 Y v).integral_comp_comm h1
 change -(1 / (L7:Y))*((T6 R0 Y v)
   (∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•Kr R0 g (z+q9 p)))=_
 rw [← h2]
 have h0:M9 (fun w=>Kr R0 g w v) :=
  (T6 R0 Y v).continuous.comp (hg.continuous_fderiv one_ne_zero)
 rw [qx hR h0 z];congr 1
lemma q3b {R:R0} (hR:0≤ R) {g:Y→ Y} (hg:N8 R0 1 g) (z:Y) :
  dbar (qw R g) z=qw R (dbar g) z:=by
 have hS:D3 (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) :=
  isCompact_Icc.prod isCompact_Icc
 have h1:M9 (fun w=>Kr R0 g w 1) :=
  (T6 R0 Y (1:Y)).continuous.comp (hg.continuous_fderiv one_ne_zero)
 have h0:M9 (fun w=>Kr R0 g w L1) :=
  (T6 R0 Y L1).continuous.comp (hg.continuous_fderiv one_ne_zero)
 have h2:M9 (dbar g) :=
  continuous_const.mul (h1.add (continuous_const.mul h0))
 simp only [dbar,q3p hR hg]
 rw [qx hR h1 z,qx hR h0 z,
  qx hR h2 z]
 have h5:U7 (fun p=>qo p•Kr R0 g (z+q9 p) 1)
   (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) U6 :=
  (Qe.smul (h1.comp (continuous_const.add qv))).continuousOn.integrableOn_compact hS
 have h4:U7 (fun p=>qo p•Kr R0 g (z+q9 p) L1)
   (T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7)) U6 :=
  (Qe.smul (h0.comp (continuous_const.add qv))).continuousOn.integrableOn_compact hS
 have h3:(∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•dbar g (z+q9 p)) =
   (1 / 2:Y)*((∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•Kr R0 g (z+q9 p) 1) +
   L1*(∫ p in T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7),
    qo p•Kr R0 g (z+q9 p) L1)):=by
  rw [← V8,← V6 h5 (h4.const_mul L1),← V8];congr 1;ext p;simp [dbar,B6];ring
 rw [h3];ring
lemma q3u {g:Y→ Y} {z:Y} {r θ:R0} (hr:r≠0)
  (hg:N3 R0 g (z+(r:Y)*L4 (L1*(θ:Y)))) :
  deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r +
   (L1 / (r:Y)) *
    deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ =
   2*L4 (-(L1*(θ:Y))) *
    dbar g (z+(r:Y)*L4 (L1*(θ:Y))):=by
 set w:Y:=z+(r:Y)*L4 (L1*(θ:Y));set e:Y:=L4 (L1*(θ:Y))
 have h0:e=(Real.cos θ)•(1:Y)+(Real.sin θ)•L1:=by
  have h7:e=Complex.cos θ + Complex.sin θ * L1:=by rw [show e=L4 ((θ:Y)*L1) by simp [e,Ks],Complex.exp_mul_I]
  rw [h7];simp [Lu]
 have h4:L1*e=(-Real.sin θ)•(1:Y)+(Real.cos θ)•L1:=by rw [h0];apply Complex.ext <;> simp [Lu]
 have ha:HasDerivAt (fun s:R0=>g (z+(s:Y)*e)) (Kr R0 g w e) r:=by
  have h1:HasDerivAt (fun s:R0=>z+(s:Y)*e) e r:=by simpa using ((Complex.ofRealCLM.hasDerivAt (x:=r)).mul_const e).const_add z
  exact hg.hasFDerivAt.comp_hasDerivAt r h1
 have h9:HasDerivAt (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y))))
   (Kr R0 g w ((r:Y)*(L1*e))) θ := by
  have h1:HasDerivAt (fun t:R0=>L1*(t:Y)) L1 θ := by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul L1
  have h2:HasDerivAt (fun t:R0=>L4 (L1*(t:Y))) (e*L1) θ :=
   (Complex.hasDerivAt_exp _).comp θ h1
  have h3:HasDerivAt (fun t:R0=>z+(r:Y)*L4 (L1*(t:Y)))
    ((r:Y)*(L1*e)) θ := by
   have:=(h2.const_mul (r:Y)).const_add z
   simpa [Ks,mul_left_comm,Kt] using this
  exact hg.hasFDerivAt.comp_hasDerivAt θ h3
 rw [ha.deriv,h9.deriv]
 have h6:(r:Y)*(L1*e)=r•(L1*e):=by simp [Lu]
 rw [h6,Zk,h4,h0,Zj,Zj,Zk,Zk,Zk,Zk];have h8:(r:Y)≠0:=Complex.ofReal_ne_zero.mpr hr
 have h5:L4 (-(L1*(θ:Y)))=(Real.cos θ:Y) - (Real.sin θ:Y)*L1:=by
  have h : -(L1*(θ:Y))=((-θ:R0) : Y)*L1:=by push_cast;ring
  rw [h,Complex.exp_mul_I];simp [sub_eq_add_neg]
 simp only [dbar,Lu,h5];field_simp [h8];ring_nf;simp [Complex.I_sq];ring
theorem q29 {R R₀ : R0} {g:Y→ Y} {z:Y}
  (hg:N8 R0 1 g) (hQ:0≤ R₀)
  (hx:∀ w:Y,R₀≤ ‖w‖→ g w=0) (hz : ‖z‖ + R₀ < R) :
  dbar (qw R g) z=g z:=by
 have h8:0 < R:=by linarith [B3 z]
 rw [q3b h8.le hg z,qw]
 let F:R0→ Y:=fun r =>
  ∫ θ in (0:R0)..(2*L7),
   dbar g (z+(r:Y)*L4 (L1*(θ:Y))) *
    L4 (-(L1*(θ:Y)))
 have he:M9 (dbar g):=by
  unfold dbar
  exact continuous_const.mul
   (((T6 R0 Y (1:Y)).continuous.comp (hg.continuous_fderiv one_ne_zero)).add
    (continuous_const.mul ((T6 R0 Y L1).continuous.comp
     (hg.continuous_fderiv one_ne_zero))))
 have hw:∀ ε:R0,0 < ε→ ε < R →
   ∫ r in ε..R,F r =
    -(1 / 2:Y)*∫ θ in (0:R0)..(2*L7),
     g (z+(ε:Y)*L4 (L1*(θ:Y))):=by
  intro ε hεpos hεlt
  have hf:∀ r∈T0 ε R,
    F r=(1 / 2:Y)*∫ θ in (0:R0)..(2*L7),
     deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r:=by
   intro r hr;have hy:0 < r:=lt_of_lt_of_le hεpos hr.1;have hE:r≠0:=hy.ne'
   have hv:∀ θ:R0,
     dbar g (z+(r:Y)*L4 (L1*(θ:Y))) *
      L4 (-(L1*(θ:Y))) =
     (1 / 2:Y)*deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r +
     ((1 / 2:Y)*(L1 / (r:Y))) *
      deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ := by
    intro θ;have hL:=q3u (z:=z) (θ := θ) hE (hg.differentiable one_ne_zero _)
    linear_combination (1 / 2:Y)*hL.symm
   have hb:∀ θ:R0,
     deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r =
      Kr R0 g (z+(r:Y)*L4 (L1*(θ:Y)))
       (L4 (L1*(θ:Y))):=by
    intro θ
    have h1:HasDerivAt (fun s:R0=>z+(s:Y)*L4 (L1*(θ:Y)))
      (L4 (L1*(θ:Y))) r:=by
     simpa using ((Complex.ofRealCLM.hasDerivAt (x:=r)).mul_const _).const_add z
    exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r h1).deriv
   have ha:∀ θ:R0,
     deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ =
      Kr R0 g (z+(r:Y)*L4 (L1*(θ:Y)))
       ((r:Y)*(L1*L4 (L1*(θ:Y)))):=by
    intro θ
    have h1:HasDerivAt (fun t:R0=>L1*(t:Y)) L1 θ := by simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul L1
    have h2:HasDerivAt (fun t:R0=>L4 (L1*(t:Y)))
      (L4 (L1*(θ:Y))*L1) θ :=
     (Complex.hasDerivAt_exp _).comp θ h1
    have h3:HasDerivAt (fun t:R0=>z+(r:Y)*L4 (L1*(t:Y)))
      ((r:Y)*(L1*L4 (L1*(θ:Y)))) θ := by
     simpa [Ks,mul_left_comm,Kt] using (h2.const_mul (r:Y)).const_add z
    exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt θ h3).deriv
   have hp:M9 (fun θ:R0 =>
     deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r):=by
    simp_rw [hb]
    exact (hg.continuous_fderiv one_ne_zero).comp
     (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul L5)))) |>.clm_apply
     (Complex.continuous_exp.comp (continuous_const.mul L5))
   have hd:M9 (fun θ:R0 =>
     deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ):=by
    simp_rw [ha]
    exact (hg.continuous_fderiv one_ne_zero).comp
     (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul L5)))) |>.clm_apply
     (continuous_const.mul (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul L5))))
   have h9 :
     ∫ θ in (0:R0)..(2*L7),
      deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ = 0:=by
    have hj:=intervalIntegral.integral_deriv_eq_sub
     (f:=fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y))))
     (a:=0) (b:=2*L7)
     (fun t _=>by
      have h1:HasDerivAt (fun s:R0=>L1*(s:Y)) L1 t:=by simpa using (Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul L1
      have h2:=(Complex.hasDerivAt_exp _).comp t h1
      exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
       ((h2.const_mul (r:Y)).const_add z)).differentiableAt)
     (hd.intervalIntegrable _ _)
    rw [hj]
    have hF:L4 (L1*((2*L7:R0) : Y))=L4 (L1*((0:R0) : Y)):=by
     have h1:L1*((2*L7:R0) : Y)=2*(L7:Y)*L1:=by push_cast;ring
     rw [h1,Complex.exp_two_pi_mul_I];simp
    rw [hF,Lf]
   change ∫ θ in (0:R0)..(2*L7),
     dbar g (z+(r:Y)*L4 (L1*(θ:Y))) *
      L4 (-(L1*(θ:Y)))=_
   simp_rw [hv]
   have hB:=intervalIntegral.integral_add (μ := U6)
    (f:=fun θ:R0=>(1 / 2:Y)*deriv (fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y)))) r)
    (g:=fun θ:R0=>((1 / 2:Y)*(L1 / (r:Y))) *
     deriv (fun t:R0=>g (z+(r:Y)*L4 (L1*(t:Y)))) θ)
    ((continuous_const.mul hp).intervalIntegrable 0 (2*L7))
    ((continuous_const.mul hd).intervalIntegrable 0 (2*L7))
   rw [hB,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    h9,Ld,La]
  have hu : ∫ r in ε..R,F r =
    (1 / 2:Y)*∫ r in ε..R,∫ θ in (0:R0)..(2*L7),
     Kr R0 g (z+(r:Y)*L4 (L1*(θ:Y)))
      (L4 (L1*(θ:Y))):=by
   rw [← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_congr fun r hr => ?_
   rw [Set.uIcc_of_le hεlt.le] at hr;rw [hf r hr];congr 1
   refine intervalIntegral.integral_congr fun θ _ => ?_
   have h1:HasDerivAt (fun s:R0=>z+(s:Y)*L4 (L1*(θ:Y)))
     (L4 (L1*(θ:Y))) r:=by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x:=r)).mul_const _).const_add z
   exact ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r h1).deriv
  rw [hu]
  let D:R0 × R0→ Y:=fun p =>
   Kr R0 g (z+q9 p) (L4 (L1*(p.2:Y)))
  have hc:M9 D :=
   ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add qv)).clm_apply
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hS:D3 (T0 ε R ×ˢ T0 (0:R0) (2*L7)) :=
   isCompact_Icc.prod isCompact_Icc
  have hK:U7 D (T0 ε R ×ˢ T0 (0:R0) (2*L7)) U6 :=
   hc.continuousOn.integrableOn_compact hS
  have hA :
    (∫ r in ε..R,∫ θ in (0:R0)..(2*L7),D (r,θ)) =
    ∫ θ in (0:R0)..(2*L7),∫ r in ε..R,D (r,θ):=by
   have hl:(volume.restrict (T0 ε R)).prod (volume.restrict (T0 (0:R0) (2*L7))) =
     volume.restrict (T0 ε R ×ˢ T0 (0:R0) (2*L7)) :=
    Measure.prod_restrict (μ := (U6:Measure R0)) (ν := (U6:Measure R0))
     (T0 ε R) (T0 (0:R0) (2*L7))
   rw [U5 hεlt.le,← integral_Icc_eq_integral_Ioc]
   simp_rw [U5 (by positivity:(0:R0)≤ 2*L7),
    ← integral_Icc_eq_integral_Ioc]
   rw [← integral_prod _ (by rwa [hl]),integral_prod_symm _ (by rwa [hl])]
   congr 1;ext θ;rw [U5 hεlt.le,← integral_Icc_eq_integral_Ioc]
  change (1 / 2:Y)*(∫ r in ε..R,∫ θ in (0:R0)..(2*L7),D (r,θ))=_;rw [hA]
  have ht:∀ θ:R0,
    ∫ r in ε..R,D (r,θ) = -g (z+(ε:Y)*L4 (L1*(θ:Y))):=by
   intro θ
   have hj:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s:R0=>g (z+(s:Y)*L4 (L1*(θ:Y))))
    (f':=fun s:R0=>D (s,θ))
    (a := ε) (b:=R)
    (fun s _=>by
     have h1:HasDerivAt (fun t:R0=>z+(t:Y)*L4 (L1*(θ:Y)))
       (L4 (L1*(θ:Y))) s:=by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x:=s)).mul_const _).const_add z
     exact (hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1)
    ((hc.comp (continuous_id.prodMk N1)).intervalIntegrable _ _)
   rw [hj]
   have hJ:g (z+(R:Y)*L4 (L1*(θ:Y)))=0:=by
    apply hx
    have hH : ‖L4 (L1*(θ:Y))‖ = 1:=by rw [Ks];exact L6 θ
    have hD:=norm_sub_norm_le ((R:Y)*L4 (L1*(θ:Y))) (-z)
    simp only [sub_neg_eq_add,B1,L3,L8 h8.le,
     hH,Lc,Li,add_comm] at hD
    linarith
   rw [hJ,zero_sub]
  simp_rw [ht,intervalIntegral.integral_neg]
  ring
 have h5:M9 F:=by
  have hS:D3 (T0 (0:R0) (2*L7)):=isCompact_Icc;rw [continuous_iff_continuousAt];intro r0
  have hf:F=fun (r:R0)=>∫ θ in T0 (0:R0) (2*L7),
    dbar g (z+(r:Y)*L4 (L1*(θ:Y))) *
     L4 (-(L1*(θ:Y))):=by
   ext r;dsimp only [F]
   rw [U5 (by positivity),← integral_Icc_eq_integral_Ioc]
  rw [hf]
  have hP:IsFiniteMeasure (volume.restrict (T0 (0:R0) (2*L7))) :=
   ⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
  have h0:M9 (fun p:R0 × R0 =>
    dbar g (z+(p.1:Y)*L4 (L1*(p.2:Y))) *
     L4 (-(L1*(p.2:Y)))) :=
   (he.comp (continuous_const.add qv)).mul Qe
  obtain ⟨M,hM⟩:=((D0 r0 1).prod hS).exists_bound_of_continuousOn h0.continuousOn
  exact continuousAt_of_dominated
   (bound:=fun _=>max M 0)
   (L0 fun r =>
    (h0.comp (continuous_const.prodMk N2)).aestronglyMeasurable)
   (Filter.eventually_of_mem (Metric.ball_mem_nhds r0 zero_lt_one) fun r hr =>
    ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ =>
     (hM (r,θ) ⟨K4 hr,hθ⟩).trans (Km M 0))
   (integrable_const (max M 0))
   (L0 fun θ =>
    (h0.comp (continuous_id.prodMk N1)).continuousAt)
 let h4 : ℕ→ R0:=fun n=>R / ((n:R0)+2)
 have hk:∀ n,0 < h4 n:=fun n=>B5 h8 (by positivity)
 have hq:∀ n,h4 n < R:=fun n =>
  div_lt_self h8 (by linarith [Nat.cast_nonneg (α := R0) n])
 have h7:Zm h4 Zn (𝓝 0):=by
  have h1:Zm (fun n : ℕ => ((n:R0)+2)⁻¹) Zn (𝓝 0) :=
   tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [h4,div_eq_mul_inv] using h1.const_mul R
 have h6:Zm (fun n=>∫ r in h4 n..R,F r) Zn (𝓝 (∫ r in (0:R0)..R,F r)):=by
  have hh:M9 (fun a=>∫ r in a..R,F r):=by
   have h1:M9 (fun a=>∫ r in (0:R0)..a,F r) :=
    intervalIntegral.continuous_primitive (fun a b=>h5.intervalIntegrable a b) 0
   have hI:(fun a=>∫ r in a..R,F r)=fun a=>(∫ r in (0:R0)..R,F r) - ∫ r in (0:R0)..a,F r:=by
    ext a
    have:=intervalIntegral.integral_add_adjacent_intervals (μ := U6)
     (h5.intervalIntegrable 0 a) (h5.intervalIntegrable a R)
    linear_combination this
   rw [hI];exact continuous_const.sub h1
  exact hh.continuousAt.tendsto.comp h7
 have hi:Zm (fun n => -(1 / 2:Y)*∫ θ in (0:R0)..(2*L7),
   g (z+(h4 n:Y)*L4 (L1*(θ:Y)))) Zn (𝓝 (-(L7:Y)*g z)):=by
  have hn:M9 (fun ε:R0=>∫ θ in T0 (0:R0) (2*L7),
    g (z+(ε:Y)*L4 (L1*(θ:Y)))):=by
   rw [continuous_iff_continuousAt];intro ε₀;have hS:D3 (T0 (0:R0) (2*L7)):=isCompact_Icc
   have hO:IsFiniteMeasure (volume.restrict (T0 (0:R0) (2*L7))) :=
    ⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
   have h0:M9 (fun p:R0 × R0=>g (z+q9 p)) :=
    hg.continuous.comp (continuous_const.add qv)
   obtain ⟨M,hM⟩:=((D0 ε₀ 1).prod hS).exists_bound_of_continuousOn h0.continuousOn
   exact continuousAt_of_dominated
    (bound:=fun _=>max M 0)
    (L0 fun ε =>
     (h0.comp (continuous_const.prodMk N2)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds ε₀ zero_lt_one) fun ε hε =>
     ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ =>
      (hM (ε,θ) ⟨K4 hε,hθ⟩).trans (Km M 0))
    (integrable_const (max M 0))
    (L0 fun θ =>
     (h0.comp (continuous_id.prodMk N1)).continuousAt)
  have hN:(∫ θ in T0 (0:R0) (2*L7),
    g (z+((0:R0) : Y)*L4 (L1*(θ:Y)))) =
    ((2*L7:R0) : Y)*g z:=by
   simp [max_eq_left (by positivity:(0:R0)≤ 2*L7)]
  have hs:Zm (fun n=>∫ θ in (0:R0)..(2*L7),
    g (z+(h4 n:Y)*L4 (L1*(θ:Y)))) Zn
    (𝓝 (((2*L7:R0) : Y)*g z)):=by
   simp_rw [U5 (by positivity:(0:R0)≤ 2*L7),
    ← integral_Icc_eq_integral_Ioc]
   rw [← hN];exact hn.continuousAt.tendsto.comp h7
  have h2:=hs.const_mul (-(1 / 2:Y))
  have hC : -(1 / 2:Y)*(((2*L7:R0) : Y)*g z) = -(L7:Y)*g z:=by push_cast;ring
  rwa [hC] at h2
 have hm:(fun n=>∫ r in h4 n..R,F r) =
   fun n => -(1 / 2:Y)*∫ θ in (0:R0)..(2*L7),
    g (z+(h4 n:Y)*L4 (L1*(θ:Y))):=by
  ext n;exact hw (h4 n) (hk n) (hq n)
 rw [hm] at h6
 have ho : ∫ r in (0:R0)..R,F r = -(L7:Y)*g z :=
  tendsto_nhds_unique h6 hi
 change -(1 / (L7:Y))*(∫ r in (0:R0)..R,F r)=g z;rw [ho];have hG:(L7:Y)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero;field_simp [hG]
theorem q3f {R:R0} (hR:0≤ R) {g:Y→ Y}
  (hg:M9 g) (hA:G0 g) :
  ∫ z:Y,‖qw R g z‖ ^ 2≤ 4*R ^ 2*∫ w:Y,‖g w‖ ^ 2:=by
 let S:Set (R0 × R0):=T0 (0:R0) R ×ˢ T0 (0:R0) (2*L7);have hS:D3 S:=isCompact_Icc.prod isCompact_Icc;have ho:D1 S:=measurableSet_Icc.prod measurableSet_Icc
 have he:(U6 S).toReal=2*L7*R:=by
  simp only [S,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Lg,
   ENNReal.toReal_mul,ENNReal.toReal_ofReal hR,
   ENNReal.toReal_ofReal (by positivity:(0:R0)≤ 2*L7)]
  ring
 have hX:∀ z:Y,‖qw R g z‖ ^ 2 ≤
   (2*R / L7)*∫ p in S,‖g (z+q9 p)‖ ^ 2:=by
  intro z;rw [qx hR hg z]
  rw [B1,Li,B2,norm_one,L3,
   L8 Real.pi_pos.le,Lk,one_div]
  have hb : ‖∫ p in S,qo p•g (z+q9 p)‖ ≤
    ∫ p in S,‖g (z+q9 p)‖ := by
   refine (M3 _).trans_eq ?_
   congr 1;ext p;rw [norm_smul,q45,Lb]
  have hM:0≤ ∫ p in S,‖g (z+q9 p)‖ :=
   M1 fun _=>B3 _
  have hT : ‖∫ p in S,qo p•g (z+q9 p)‖ ^ 2 ≤
    (∫ p in S,‖g (z+q9 p)‖) ^ 2 :=
   pow_le_pow_left₀ (B3 _) hb 2
  have hQ:(∫ p in S,‖g (z+q9 p)‖) ^ 2 ≤
    (2*L7*R)*∫ p in S,‖g (z+q9 p)‖ ^ 2:=by
   have h6:M9 (fun p=>‖g (z+q9 p)‖) :=
    (hg.comp (continuous_const.add qv)).norm
   have h8:U7 (fun p=>‖g (z+q9 p)‖) S U6 :=
    h6.continuousOn.integrableOn_compact hS
   have h5:U7 (fun p=>‖g (z+q9 p)‖ ^ 2) S U6 :=
    (h6.pow 2).continuousOn.integrableOn_compact hS
   have h9:U7 (fun _:R0 × R0=>(1:R0)) S U6 :=
    continuousOn_const.integrableOn_compact hS
   by_cases hI : ∫ p in S,‖g (z+q9 p)‖ ^ 2=0
   · have hU:∀ᵐ p ∂(volume.restrict S),‖g (z+q9 p)‖ ^ 2=0 :=
      (M5 (fun _=>G8 _) h5).mp hI
     have hH:∀ᵐ p ∂(volume.restrict S),‖g (z+q9 p)‖ = 0 :=
      hU.mono fun p hp=>sq_eq_zero_iff.mp hp
     rw [integral_eq_zero_of_ae hH,hI];simp
   · have hf:0 < ∫ p in S,‖g (z+q9 p)‖ ^ 2 :=
      lt_of_le_of_ne (M1 fun _=>G8 _) (Ne.symm hI)
     set t:R0:=(∫ p in S,‖g (z+q9 p)‖) / ∫ p in S,‖g (z+q9 p)‖ ^ 2
     have hh:0≤ ∫ p in S,(1 - t*‖g (z+q9 p)‖) ^ 2 :=
      M1 fun _=>G8 _
     have hE:(∫ p in S,(1 - t*‖g (z+q9 p)‖) ^ 2) =
       (∫ _ in S,(1:R0)) - 2*t*(∫ p in S,‖g (z+q9 p)‖) +
       t ^ 2*(∫ p in S,‖g (z+q9 p)‖ ^ 2):=by
      have hN:(fun p=>(1 - t*‖g (z+q9 p)‖) ^ 2) =
        fun p=>(1:R0) - 2*t*‖g (z+q9 p)‖ +
         t ^ 2*‖g (z+q9 p)‖ ^ 2:=by
       ext p;ring
      have hP:U7 (fun p=>(1:R0) - 2*t*‖g (z+q9 p)‖) S U6 :=
       h9.sub (h8.const_mul (2*t))
      have hD:=V6 hP (h5.const_mul (t ^ 2));have hG:=V7 h9 (h8.const_mul (2*t));rw [hN,hD,hG,V8,V8]
     have hv:(∫ _ in S,(1:R0))=2*L7*R:=by simp [Measure.real_def,he]
     rw [hE,hv] at hh
     have hx:2*L7*R - 2*t*(∫ p in S,‖g (z+q9 p)‖) +
       t ^ 2*(∫ p in S,‖g (z+q9 p)‖ ^ 2) =
       2*L7*R - (∫ p in S,‖g (z+q9 p)‖) ^ 2 /
        ∫ p in S,‖g (z+q9 p)‖ ^ 2:=by
      dsimp only [t];field_simp [hf.ne'];ring
     rw [hx] at hh
     have hJ:(∫ p in S,‖g (z+q9 p)‖) ^ 2 /
       ∫ p in S,‖g (z+q9 p)‖ ^ 2≤ 2*L7*R:=by linarith
     exact (Ll hf).mp hJ
  calc (L7⁻¹) ^ 2*‖∫ p in S,qo p•g (z+q9 p)‖ ^ 2
      ≤ (L7⁻¹) ^ 2*((2*L7*R)*∫ p in S,‖g (z+q9 p)‖ ^ 2) :=
        G6 (hT.trans hQ) (G8 _)
    _=(2*R / L7)*∫ p in S,‖g (z+q9 p)‖ ^ 2:=by have hl:=Real.pi_ne_zero;field_simp [hl]
 obtain ⟨R₀,hr⟩:=hA.isCompact.isBounded.subset_closedBall (0:Y)
 have hk:G0 (fun z=>‖qw R g z‖ ^ 2):=by
  refine Ln (D0 (0:Y) (max R₀ 0+R))
   fun z hz => ?_
  by_contra hnot
  rw [K3,D9,not_le] at hnot
  have hB:qw R g z=0:=by
   rw [qx hR hg z]
   have:∀ p∈S,qo p•g (z+q9 p)=0:=by
    intro p hp
    have ha : ‖q9 p‖≤ R:=by
     unfold q9
     rw [B1,L3,L8 hp.1.1,
      Ks L1,L6,Lc]
     exact hp.1.2
    have hV:R₀ < ‖z+q9 p‖ := by have h7:=norm_sub_norm_le z (-q9 p);simp only [sub_neg_eq_add,Li] at h7;linarith [Km R₀ 0]
    have hm:g (z+q9 p)=0:=by
     by_contra h1
     have h3:=hr (subset_tsupport g h1);rw [K3,D9] at h3;linarith
    simp [hm]
   rw [setIntegral_eq_zero_of_forall_eq_zero this,Ld]
  exact hz (by simp [hB])
 have hj:M9 (fun z=>‖qw R g z‖ ^ 2):=by
  have hO:qw R g=fun z => -(1 / (L7:Y)) *
    ∫ p in S,qo p•g (z+q9 p):=by
   ext z;exact qx hR hg z
  rw [hO];exact ((continuous_const.mul (q1r hS ho hg)).norm).pow 2
 have hn:U8 (fun z=>‖qw R g z‖ ^ 2) U6 :=
  hj.integrable_of_hasCompactSupport hk
 have h4:M9 (fun q:Y × (R0 × R0)=>‖g (q.1+q9 q.2)‖ ^ 2) :=
  ((hg.comp (continuous_fst.add (qv.comp continuous_snd))).norm).pow 2
 have hu:G0 (fun q:Y × (R0 × R0) =>
   if q.2∈S then ‖g (q.1+q9 q.2)‖ ^ 2 else 0):=by
  refine Ln
   ((D0 (0:Y) (max R₀ 0+R)).prod hS) fun ⟨z,p⟩ h1 => ?_
  simp only [Function.mem_support,ne_eq] at h1
  by_cases hp:p∈S
  · rw [if_pos hp] at h1
    refine ⟨?_,hp⟩
    rw [K3,D9]
    have hC:g (z+q9 p)≠0:=by intro h0;exact h1 (by simp [h0])
    have h3:=hr (subset_tsupport g hC);rw [K3,D9] at h3
    have ha : ‖q9 p‖≤ R:=by
     unfold q9
     rw [B1,L3,L8 hp.1.1,
      Ks L1,L6,Lc]
     exact hp.1.2
    have h7 : ‖z‖≤ ‖z+q9 p‖ + ‖q9 p‖ := by simpa using Ku (z+q9 p) (q9 p)
    linarith [Km R₀ 0]
  · rw [if_neg hp] at h1;exact False.elim (h1 rfl)
 have h2:U8 (fun q:Y × (R0 × R0)=>‖g (q.1+q9 q.2)‖ ^ 2)
   (volume.prod (volume.restrict S)):=by
  let K:Set (Y × (R0 × R0)):=(K1 (0:Y) (max R₀ 0+R)) ×ˢ S;have hK:D3 K:=(D0 _ _).prod hS;have hW:D1 K:=measurableSet_closedBall.prod ho
  have hd:(U6:Measure Y).prod ((U6:Measure (R0 × R0)).restrict S) =
    ((U6:Measure Y).prod (U6:Measure (R0 × R0))).restrict ((W8:Set Y) ×ˢ S):=by
   conv_lhs=>rw [← Measure.restrict_univ (μ := (U6:Measure Y))]
   exact Measure.prod_restrict (W8:Set Y) S
  have hF:∀ q∈(W8 ×ˢ S) \ K,‖g (q.1+q9 q.2)‖ ^ 2=0:=by
   rintro ⟨z,p⟩ ⟨⟨_,hp⟩,hw⟩;have hy:z∉K1 (0:Y) (max R₀ 0+R):=fun hz=>hw ⟨hz,hp⟩;rw [K3,D9,not_le] at hy
   have ha : ‖q9 p‖≤ R:=by
    unfold q9
    rw [B1,L3,L8 hp.1.1,
     Ks L1,L6,Lc]
    exact hp.1.2
   have hV:R₀ < ‖z+q9 p‖ := by have h7:=norm_sub_norm_le z (-q9 p);simp only [sub_neg_eq_add,Li] at h7;linarith [Km R₀ 0]
   have hm:g (z+q9 p)=0:=by
    by_contra h1
    have h3:=hr (subset_tsupport g h1);rw [K3,D9] at h3;linarith
   simp [hm]
  rw [hd]
  have hL:U7 (K.indicator (fun q:Y × (R0 × R0)=>‖g (q.1+q9 q.2)‖ ^ 2))
    (W8 ×ˢ S) (volume.prod U6):=by
   rw [integrableOn_indicator_iff hW];exact (h4.continuousOn.integrableOn_compact hK).mono_set W3
  refine hL.congr_fun (fun q hq => ?_) (MeasurableSet.univ.prod ho)
  by_cases hqK:q∈K
  · simp [W5 hqK]
  · simp [W6 hqK,hF q ⟨hq,hqK⟩]
 have hc:U8 (fun z:Y=>(2*R / L7)*∫ p in S,‖g (z+q9 p)‖ ^ 2)
   U6:=(h2.integral_prod_left).const_mul (2*R / L7)
 have hi : ∫ z:Y,‖qw R g z‖ ^ 2 ≤
   ∫ z:Y,(2*R / L7)*∫ p in S,‖g (z+q9 p)‖ ^ 2 :=
  V9 hn hc hX
 rw [V8,integral_integral_swap h2] at hi
 have ht:∀ p:R0 × R0,
   ∫ z:Y,‖g (z+q9 p)‖ ^ 2=∫ w:Y,‖g w‖ ^ 2:=fun p =>
  integral_add_right_eq_self (fun w:Y=>‖g w‖ ^ 2) (q9 p)
 simp_rw [ht] at hi
 have hs:(∫ _ in S,∫ w:Y,‖g w‖ ^ 2)=(2*L7*R)*∫ w:Y,‖g w‖ ^ 2:=by simp [Measure.real_def,he]
 rw [hs] at hi
 refine hi.trans_eq ?_
 have hl:=Real.pi_ne_zero;field_simp [hl];ring
end MO259966.DbarCalc
end
end S1
section S2
noncomputable section
open Complex Real Set Filter Topology MeasureTheory BoundedContinuousFunction
open scoped ContDiff
open MO259966.DbarCalc
namespace MO259966.WeylMontel
lemma q0y {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  (f:Y→ E) :
  ∫ z:Y,f z =
   ∫ p in Set.Ioi (0:R0) ×ˢ W9 (-L7) L7,
    p.1•f ((p.1:Y)*L4 (L1*(p.2:Y))):=by
 rw [q16];rw [← integral_comp_polarCoord_symm (fun q:R0 × R0=>f ((q.1:Y)+(q.2:Y)*L1))];have h0:polarCoord.target=Set.Ioi (0:R0) ×ˢ W9 (-L7) L7:=rfl;rw [h0]
 refine V1 (measurableSet_Ioi.prod measurableSet_Ioo) fun p _ => ?_
 congr 1;congr 1;simp only [polarCoord_symm_apply]
 have h1:L4 (L1*(p.2:Y))=(Real.cos p.2:Y)+(Real.sin p.2:Y)*L1:=by rw [Ks,Complex.exp_mul_I];simp
 rw [h1];push_cast;ring
lemma q1v {c:Y} {R r:R0} {f:Y→ Y}
  (hf:N4 Y f (K0 c R)) (hr:0 < r) (h2:r < R) :
  ∫ θ in (0:R0)..(2*L7),f (c+(r:Y)*L4 (L1*(θ:Y))) =
   ((2*L7:R0) : Y)*f c:=by
 have h4:K1 c r⊆K0 c R:=K5 h2
 have h0:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
  (R:=r) (c:=c) (w:=c) (s := ∅) Set.countable_empty
  (K9 hr)
  (hf.continuousOn.mono h4)
  (fun z hz=>hf.differentiableAt (Metric.isOpen_ball.mem_nhds (K7 h2.le hz.1)))
 rw [circleIntegral] at h0
 have h1:(fun θ:R0=>deriv (G9 c r) θ •
   (f (G9 c r θ) / (G9 c r θ - c))) =
   fun θ:R0=>L1*f (c+(r:Y)*L4 (L1*(θ:Y))):=by
  ext θ;have hd:deriv (G9 c r) θ = G9 0 r θ * L1:=deriv_circleMap c r θ
  have h3:G9 c r θ - c=G9 0 r θ := by simp [G9]
  have h5:G9 0 r θ≠0:=by simp [G9,hr.ne',Complex.exp_ne_zero]
  have h6:G9 c r θ = c+(r:Y)*L4 (L1*(θ:Y)):=by simp [G9,Ks L1]
  rw [hd,h3,B6,h6];field_simp [h5]
 rw [h1,intervalIntegral.integral_const_mul] at h0;have hI:L1≠0:=Complex.I_ne_zero;apply mul_left_cancel₀ hI
 calc L1*∫ θ in (0:R0)..(2*L7),f (c+(r:Y)*L4 (L1*(θ:Y)))
     = 2*(L7:Y)*L1*f c:=h0
   _=L1*(((2*L7:R0) : Y)*f c):=by push_cast;ring
lemma q2c {c:Y} {R r:R0} {f:Y→ Y}
  (hf:N4 Y f (K0 c R)) (hr:0 < r) (h3:r < R) :
  ∫ θ in (-L7)..L7,f (c+(r:Y)*L4 (L1*(θ:Y))) =
   ((2*L7:R0) : Y)*f c:=by
 have h5:Function.Periodic (fun θ:R0=>f (c+(r:Y)*L4 (L1*(θ:Y))))
   (2*L7):=by
  intro θ
  have h:L1*((θ + 2*L7:R0) : Y) =
    L1*(θ:Y)+2*(L7:Y)*L1:=by push_cast;ring
  have h4:L4 (L1*((θ + 2*L7:R0) : Y)) =
    L4 (L1*(θ:Y)):=by
   rw [h,Complex.exp_add,Complex.exp_two_pi_mul_I,Lc]
  simp only [h4]
 have h6:M9 (fun θ:R0=>f (c+(r:Y)*L4 (L1*(θ:Y)))):=by
  refine hf.continuousOn.comp_continuous
   (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul L5)))) fun θ => ?_
  rw [K2,B0,add_sub_cancel_left,B1,L3,
   L8 hr.le,Ks L1,L6,Lc]
  exact h3
 have h0:=h5.intervalIntegral_add_eq (-L7) 0
 have h1 : -L7+2*L7=L7:=by ring
 have h2:(0:R0)+2*L7=2*L7:=by ring
 rw [h1,h2] at h0;rw [h0];exact q1v hf hr h3
lemma q0p (c:Y) {r:R0} (hr:0≤ r) :
  volume.real (K0 c r)=L7*r ^ 2:=by
 have h1 : ∫ z:Y,(K0 (0:Y) r).indicator (fun _=>(1:R0)) z =
   volume.real (K0 (0:Y) r):=by
  rw [integral_indicator D2,setIntegral_const,B6,Lc]
 have h2:volume.real (K0 c r)=volume.real (K0 (0:Y) r):=by simp [Measure.real_def]
 rw [h2,← h1,q0y]
 have h9:∀ p∈Set.Ioi (0:R0) ×ˢ W9 (-L7) L7,
   p.1•(K0 (0:Y) r).indicator (fun _=>(1:R0))
    ((p.1:Y)*L4 (L1*(p.2:Y))) =
   (W9 (0:R0) r ×ˢ W9 (-L7) L7).indicator (fun q:R0 × R0=>q.1) p:=by
  rintro ⟨ρ,θ⟩ ⟨hρ,hθ⟩
  have h3 : ‖(ρ:Y)*L4 (L1*(θ:Y))‖ = ρ := by
   rw [B1,L3,L8 hρ.le,
    Ks L1,L6,Lc]
  by_cases hlt:ρ < r
  · have h4:(ρ:Y)*L4 (L1*(θ:Y))∈K0 (0:Y) r:=by
     rw [K2,D9,h3];exact hlt
    have h6:(ρ,θ)∈W9 (0:R0) r ×ˢ W9 (-L7) L7:=⟨⟨hρ,hlt⟩,hθ⟩;simp [W5 h4,W5 h6]
  · have h4:(ρ:Y)*L4 (L1*(θ:Y))∉K0 (0:Y) r:=by
     rw [K2,D9,h3];exact hlt
    have h6:(ρ,θ)∉W9 (0:R0) r ×ˢ W9 (-L7) L7:=fun h=>hlt h.1.2;simp [W6 h4,W6 h6]
 rw [V1 (measurableSet_Ioi.prod measurableSet_Ioo) h9];rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
 have h5:(Set.Ioi (0:R0) ×ˢ W9 (-L7) L7) ∩
   (W9 (0:R0) r ×ˢ W9 (-L7) L7) =
   W9 (0:R0) r ×ˢ W9 (-L7) L7 :=
  Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
 rw [h5]
 have h0:((U6:Measure R0).restrict (W9 (0:R0) r)).prod
   ((U6:Measure R0).restrict (W9 (-L7) L7)) =
   (U6:Measure (R0 × R0)).restrict (W9 (0:R0) r ×ˢ W9 (-L7) L7) :=
  Measure.prod_restrict _ _
 have h8:U7 (fun q:R0 × R0=>q.1)
   (W9 (0:R0) r ×ˢ W9 (-L7) L7) U6 :=
  (continuous_fst.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
 rw [← h0,integral_prod _ (by rwa [h0])]
 have h7:∀ ρ:R0,(∫ _ in W9 (-L7) L7,ρ)=(2*L7) * ρ := by
  intro ρ
  rw [setIntegral_const,B6,Measure.real_def,Real.volume_Ioo,
   ENNReal.toReal_ofReal (by linarith [Z2] : 0≤ L7 - -L7)]
  ring
 simp_rw [h7]
 rw [V8,setIntegral_congr_set Ioo_ae_eq_Ioc,← U5 hr,integral_id];ring
lemma q3k {c:Y} {R r:R0} {f:Y→ Y}
  (hf:N4 Y f (K0 c R)) (hr:0 < r) (ha:r < R) :
  ∫ z in K0 c r,f z=((L7*r ^ 2:R0) : Y)*f c:=by
 have h3 : ∫ z in K0 c r,f z =
   ∫ w:Y,(K0 (0:Y) r).indicator (fun w=>f (c+w)) w:=by
  rw [← integral_indicator D2];rw [← integral_add_left_eq_self (fun z=>(K0 c r).indicator f z) c];congr 1;ext w
  by_cases hw:w∈K0 (0:Y) r
  · have h4:c+w∈K0 c r:=by
     simpa [K2,B0] using hw
    simp [W5 hw,W5 h4]
  · have h4:c+w∉K0 c r:=by
     simpa [K2,B0] using hw
    simp [W6 hw,W6 h4]
 rw [h3,q0y]
 have hb:∀ p∈Set.Ioi (0:R0) ×ˢ W9 (-L7) L7,
   p.1•(K0 (0:Y) r).indicator (fun w=>f (c+w))
    ((p.1:Y)*L4 (L1*(p.2:Y))) =
   (W9 (0:R0) r ×ˢ W9 (-L7) L7).indicator
    (fun q:R0 × R0=>(q.1:Y)*f (c+(q.1:Y)*L4 (L1*(q.2:Y)))) p:=by
  rintro ⟨ρ,θ⟩ ⟨hρ,hθ⟩
  have h2 : ‖(ρ:Y)*L4 (L1*(θ:Y))‖ = ρ := by
   rw [B1,L3,L8 hρ.le,
    Ks L1,L6,Lc]
  by_cases hlt:ρ < r
  · have h6:(ρ:Y)*L4 (L1*(θ:Y))∈K0 (0:Y) r:=by
     rw [K2,D9,h2];exact hlt
    have h8:(ρ,θ)∈W9 (0:R0) r ×ˢ W9 (-L7) L7:=⟨⟨hρ,hlt⟩,hθ⟩;simp [W5 h6,W5 h8,Lu]
  · have h6:(ρ:Y)*L4 (L1*(θ:Y))∉K0 (0:Y) r:=by
     rw [K2,D9,h2];exact hlt
    have h8:(ρ,θ)∉W9 (0:R0) r ×ˢ W9 (-L7) L7:=fun h=>hlt h.1.2;simp [W6 h6,W6 h8]
 rw [V1 (measurableSet_Ioi.prod measurableSet_Ioo) hb];rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
 have h7:(Set.Ioi (0:R0) ×ˢ W9 (-L7) L7) ∩
   (W9 (0:R0) r ×ˢ W9 (-L7) L7) =
   W9 (0:R0) r ×ˢ W9 (-L7) L7 :=
  Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
 rw [h7]
 have h1:((U6:Measure R0).restrict (W9 (0:R0) r)).prod
   ((U6:Measure R0).restrict (W9 (-L7) L7)) =
   (U6:Measure (R0 × R0)).restrict (W9 (0:R0) r ×ˢ W9 (-L7) L7) :=
  Measure.prod_restrict _ _
 have h0:M8
   (fun q:R0 × R0=>(q.1:Y)*f (c+(q.1:Y)*L4 (L1*(q.2:Y))))
   (T0 (0:R0) r ×ˢ T0 (-L7) L7):=by
  refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul ?_
  refine hf.continuousOn.comp
   (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp (continuous_const.mul
     (Complex.continuous_ofReal.comp continuous_snd))))).continuousOn ?_
  rintro ⟨ρ,θ⟩ ⟨hρ,_⟩
  rw [K2,B0,add_sub_cancel_left,B1,L3,
   L8 hρ.1,Ks L1,L6,Lc]
  exact Zg hρ.2 ha
 have h9:U7
   (fun q:R0 × R0=>(q.1:Y)*f (c+(q.1:Y)*L4 (L1*(q.2:Y))))
   (W9 (0:R0) r ×ˢ W9 (-L7) L7) U6 :=
  (h0.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
 rw [← h1,integral_prod _ (by rwa [h1])]
 have h5:∀ ρ∈W9 (0:R0) r,
   (∫ θ in W9 (-L7) L7,
    (ρ:Y)*f (c+(ρ:Y)*L4 (L1*(θ:Y)))) =
   (ρ:Y)*(((2*L7:R0) : Y)*f c):=by
  intro ρ hρ
  rw [V8,setIntegral_congr_set Ioo_ae_eq_Ioc,
   ← U5 (by linarith [Z2] : -L7≤ L7)]
  rw [q2c hf hρ.1 (lt_trans hρ.2 ha)]
 rw [V1 measurableSet_Ioo h5];rw [integral_mul_const,setIntegral_congr_set Ioo_ae_eq_Ioc,← U5 hr.le]
 have hc : ∫ ρ in (0:R0)..r,(ρ:Y)=((r ^ 2 / 2:R0) : Y):=by
  have h:=Complex.ofRealCLM.intervalIntegral_comp_comm (μ := U6)
   (a:=(0:R0)) (b:=r) (f:=id) (continuous_id.intervalIntegrable 0 r)
  simpa [integral_id] using h
 rw [hc];push_cast;ring
lemma q1h {α:Type*} [MeasurableSpace α]
  {μ:Measure α} {S:Set α} {g:α→ R0}
  (h8:μ S≠⊤)
  (h5:U7 g S μ) (h4:U7 (fun x=>g x ^ 2) S μ) :
  (∫ x in S,g x ∂μ) ^ 2≤ μ.real S*∫ x in S,g x ^ 2 ∂μ := by
 have h0:U7 (fun _:α => (1:R0)) S μ := integrableOn_const h8
 by_cases hI : ∫ x in S,g x ^ 2 ∂μ = 0
 · have hb:∀ᵐ x ∂(μ.restrict S),g x ^ 2=0 :=
    (M5 (fun _=>G8 _) h4).mp hI
   have h7:∀ᵐ x ∂(μ.restrict S),g x=0:=hb.mono fun x hx=>sq_eq_zero_iff.mp hx;rw [integral_eq_zero_of_ae h7,hI];simp
 · have h1:0 < ∫ x in S,g x ^ 2 ∂μ :=
    lt_of_le_of_ne (M1 fun _=>G8 _) (Ne.symm hI)
   set t:R0:=(∫ x in S,g x ∂μ) / ∫ x in S,g x ^ 2 ∂μ
   have h2:0≤ ∫ x in S,(1 - t*g x) ^ 2 ∂μ :=
    M1 fun _=>G8 _
   have h9:(fun x=>(1 - t*g x) ^ 2)=fun x=>(1:R0) - 2*t*g x+t ^ 2*g x ^ 2:=by ext x;ring
   have ha:U7 (fun x=>(1:R0) - 2*t*g x) S μ :=
    h0.sub (h5.const_mul (2*t))
   have h6:(∫ x in S,(1 - t*g x) ^ 2 ∂μ) =
     μ.real S - 2*t*(∫ x in S,g x ∂μ)+t ^ 2*(∫ x in S,g x ^ 2 ∂μ):=by
    rw [h9,V6 ha (h4.const_mul (t ^ 2)),V7 h0 (h5.const_mul (2*t)),
     V8,V8]
    simp [Measure.real_def]
   rw [h6] at h2
   have h3:μ.real S - 2*t*(∫ x in S,g x ∂μ)+t ^ 2*(∫ x in S,g x ^ 2 ∂μ) =
     μ.real S - (∫ x in S,g x ∂μ) ^ 2 / ∫ x in S,g x ^ 2 ∂μ := by
    dsimp only [t];field_simp [h1.ne'];ring
   rw [h3] at h2
   exact (Ll h1).mp (by linarith)
lemma q19 {c z:Y} {R δ:R0} {f:Y→ Y}
  (hf:N4 Y f (K0 c R)) (h7:0 < δ) (hk : ‖z - c‖ + δ < R)
  (hd:U7 (fun w=>‖f w‖ ^ 2) (K0 c R) U6) :
  ‖f z‖≤ (L9 L7 * δ)⁻¹ * L9 (∫ w in K0 c R,‖f w‖ ^ 2):=by
 set R':R0:=R - ‖z - c‖
 have h3:δ < R':=by linarith
 have h4:K0 z R'⊆K0 c R:=by
  intro w hw;rw [K2,B0] at hw ⊢
  calc ‖w - c‖ = ‖(w - z)+(z - c)‖ := by ring_nf
    _≤ ‖w - z‖ + ‖z - c‖ := Kb _ _
    _ < R'+‖z - c‖ := by linarith
    _=R:=by ring
 have h8:K0 z δ⊆K0 c R :=
  (K7 h3.le).trans h4
 have ha:=q3k (hf.mono h4) h7 h3
 have h2:L7 * δ ^ 2*‖f z‖≤ ∫ w in K0 z δ,‖f w‖ := by
  have h1 : ‖∫ w in K0 z δ,f w‖ = L7 * δ ^ 2*‖f z‖ := by rw [ha,B1,L3,L8 (by positivity)]
  rw [← h1];exact M3 _
 have h6:K1 z δ⊆K0 c R :=
  (K5 h3).trans h4
 have h0:M8 (fun w=>‖f w‖) (K1 z δ) :=
  (hf.continuousOn.mono h6).norm
 have hj:U7 (fun w=>‖f w‖) (K0 z δ) U6 :=
  (h0.integrableOn_compact (D0 z δ)).mono_set K4
 have hh:U7 (fun w=>‖f w‖ ^ 2) (K0 z δ) U6 :=
  ((h0.pow 2).integrableOn_compact (D0 z δ)).mono_set K4
 have hc:=q1h (measure_ball_lt_top.ne) hj hh;rw [q0p z h7.le] at hc
 have h9 : ∫ w in K0 z δ,‖f w‖ ^ 2≤ ∫ w in K0 c R,‖f w‖ ^ 2 :=
  Zb hd (L0 fun _=>G8 _)
   (L0 h8)
 have hi:(L7 * δ ^ 2*‖f z‖) ^ 2 ≤
   L7 * δ ^ 2*∫ w in K0 c R,‖f w‖ ^ 2:=by
  calc (L7 * δ ^ 2*‖f z‖) ^ 2
      ≤ (∫ w in K0 z δ,‖f w‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
    _≤ L7 * δ ^ 2*∫ w in K0 z δ,‖f w‖ ^ 2:=hc
    _≤ L7 * δ ^ 2*∫ w in K0 c R,‖f w‖ ^ 2 :=
        G6 h9 (by positivity)
 have hb:=Real.sqrt_le_sqrt hi
 rw [Lx (by positivity),Z1 (by positivity),
  Z1 Real.pi_pos.le,Lx h7.le] at hb
 have h5:0 < L9 L7 * δ := by positivity
 have hg:L9 L7 * δ * ‖f z‖≤ L9 (∫ w in K0 c R,‖f w‖ ^ 2):=by
  have he:L9 L7 * δ * (L9 L7 * δ * ‖f z‖) ≤
    L9 L7 * δ * L9 (∫ w in K0 c R,‖f w‖ ^ 2):=by
   have hl:L9 L7 * δ * (L9 L7 * δ * ‖f z‖) =
     L7 * δ ^ 2*‖f z‖ := by
    calc L9 L7 * δ * (L9 L7 * δ * ‖f z‖)
        = (L9 L7*L9 L7) * δ ^ 2*‖f z‖ := by ring
      _=L7 * δ ^ 2*‖f z‖ := by rw [Real.mul_self_sqrt Real.pi_pos.le]
   linarith
  exact le_of_mul_le_mul_left he h5
 calc ‖f z‖ = (L9 L7 * δ)⁻¹ * (L9 L7 * δ * ‖f z‖):=by
       field_simp [h5.ne']
   _≤ (L9 L7 * δ)⁻¹ * L9 (∫ w in K0 c R,‖f w‖ ^ 2) :=
       G6 hg (inv_nonneg.mpr h5.le)
lemma q1u {c:Y} {R r1 r2 M:R0} {f:Y→ Y}
  (hf:N4 Y f (K0 c R))
  (hb:0 < r1) (h2:r1 < r2) (hk:r2 < R) (hM:0≤ M)
  (hj:∀ w∈K1 c r2,‖f w‖≤ M) :
  ∀ w1∈K1 c r1,∀ w2∈K1 c r1,
   ‖f w1 - f w2‖≤ (r2*M / (r2 - r1) ^ 2)*‖w1 - w2‖ := by
 intro w1 hp w2 hq;have hm:K1 c r2⊆K0 c R:=K5 hk;have h8:w1∈K0 c r2:=K5 h2 hp;have h9:w2∈K0 c r2:=K5 h2 hq
 have h5:∀ z∈K0 c r2 \ ∅,N3 Y f z:=fun z hz =>
  hf.differentiableAt (Metric.isOpen_ball.mem_nhds (K7 hk.le hz.1))
 have hB:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
  Set.countable_empty h8 (hf.continuousOn.mono hm) h5
 have hC:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
  Set.countable_empty h9 (hf.continuousOn.mono hm) h5
 have hh:2*(L7:Y)*L1*(f w1 - f w2) =
   ∫ θ in (0:R0)..(2*L7),
    (deriv (G9 c r2) θ)*(f (G9 c r2 θ)*(w1 - w2) /
     ((G9 c r2 θ - w1)*(G9 c r2 θ - w2))):=by
  have ho:2*(L7:Y)*L1*(f w1 - f w2) =
    (∮ z in C(c,r2),f z / (z - w1)) - (∮ z in C(c,r2),f z / (z - w2)):=by
   rw [hB,hC];ring
  rw [ho,circleIntegral,circleIntegral]
  have h7:∀ w∈K0 c r2,M9 (fun θ:R0 =>
    deriv (G9 c r2) θ • (f (G9 c r2 θ) / (G9 c r2 θ - w))):=by
   intro w hw
   have hy:∀ θ:R0,G9 c r2 θ - w≠0:=by
    intro θ h0;have ha:G9 c r2 θ = w:=sub_eq_zero.mp h0
    have hn:dist (G9 c r2 θ) c=r2:=by simp [G9,B0,abs_of_pos (lt_trans hb h2)]
    rw [ha] at hn;rw [K2] at hw;linarith
   have h4:M9 (G9 c r2):=continuous_circleMap c r2
   have hi:M9 (fun θ => f (G9 c r2 θ)) :=
    (hf.continuousOn.mono hm).comp_continuous h4 fun θ => by rw [K3,B0,G9];simp [abs_of_pos (lt_trans hb h2)]
   have hg:M9 (fun θ => deriv (G9 c r2) θ):=by
    simp_rw [deriv_circleMap]
    exact (continuous_circleMap 0 r2).mul N1
   exact hg.smul (hi.div (h4.sub N1) hy)
  rw [← intervalIntegral.integral_sub
   ((h7 w1 h8).intervalIntegrable 0 (2*L7))
   ((h7 w2 h9).intervalIntegrable 0 (2*L7))]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have ht:G9 c r2 θ - w1≠0:=by
   intro h0;have ha:G9 c r2 θ = w1:=sub_eq_zero.mp h0;rw [K2] at h8
   have:dist (G9 c r2 θ) c=r2:=by simp [G9,B0,abs_of_pos (lt_trans hb h2)]
   rw [ha] at this;linarith
  have hv:G9 c r2 θ - w2≠0:=by
   intro h0;have ha:G9 c r2 θ = w2:=sub_eq_zero.mp h0;rw [K2] at h9
   have:dist (G9 c r2 θ) c=r2:=by simp [G9,B0,abs_of_pos (lt_trans hb h2)]
   rw [ha] at this;linarith
  simp only [B6];field_simp [ht,hv];ring
 have hc : ‖2*(L7:Y)*L1*(f w1 - f w2)‖ =
   2*L7*‖f w1 - f w2‖ := by
  rw [B1,B1,B1,Complex.norm_I,Lc,L3,
   L8 Real.pi_pos.le,Complex.norm_ofNat]
 have h3 : ‖∫ θ in (0:R0)..(2*L7),
   (deriv (G9 c r2) θ)*(f (G9 c r2 θ)*(w1 - w2) /
    ((G9 c r2 θ - w1)*(G9 c r2 θ - w2)))‖ ≤
   (r2*(M*‖w1 - w2‖ / (r2 - r1) ^ 2))*|2*L7 - 0| := by
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
  have h1:0 < r2:=lt_trans hb h2
  have h6 : ‖deriv (G9 c r2) θ‖ = r2:=by rw [deriv_circleMap,B1,Complex.norm_I,Lc];simp [G9,abs_of_pos h1]
  have hr:G9 c r2 θ∈K1 c r2:=by rw [K3,B0,G9];simp [abs_of_pos h1]
  have hE:r2 - r1≤ ‖G9 c r2 θ - w1‖ := by
   have hA : ‖w1 - c‖≤ r1:=by simpa [K3,B0] using hp
   have hl : ‖G9 c r2 θ - c‖ = r2:=by simp [G9,abs_of_pos h1]
   have hd:=norm_sub_norm_le (G9 c r2 θ - c) (w1 - c)
   have he:(G9 c r2 θ - c) - (w1 - c)=G9 c r2 θ - w1:=by ring
   rw [he,hl] at hd;linarith
  have hD:r2 - r1≤ ‖G9 c r2 θ - w2‖ := by
   have hA : ‖w2 - c‖≤ r1:=by simpa [K3,B0] using hq
   have hl : ‖G9 c r2 θ - c‖ = r2:=by simp [G9,abs_of_pos h1]
   have hd:=norm_sub_norm_le (G9 c r2 θ - c) (w2 - c)
   have he:(G9 c r2 θ - c) - (w2 - c)=G9 c r2 θ - w2:=by ring
   rw [he,hl] at hd;linarith
  have hu:0 < r2 - r1:=sub_pos.mpr h2;rw [B1,h6,B2,B1,B1]
  refine G6 ?_ h1.le
  exact div_le_div₀ (by positivity)
   (G7 (hj _ hr) (B3 _))
   (by positivity)
   (by nlinarith)
 rw [← hh,hc,Lg,abs_of_pos (by positivity:0 < 2*L7)] at h3
 have hs:0 < 2*L7:=by positivity
 have hx:2*L7*‖f w1 - f w2‖≤ 2*L7*((r2*M / (r2 - r1) ^ 2)*‖w1 - w2‖):=by
  calc 2*L7*‖f w1 - f w2‖
      ≤ r2*(M*‖w1 - w2‖ / (r2 - r1) ^ 2)*(2*L7):=h3
    _=2*L7*((r2*M / (r2 - r1) ^ 2)*‖w1 - w2‖):=by ring
 exact le_of_mul_le_mul_left hx hs
lemma q1p {c:Y} {R r:R0} {f : ℕ→ Y→ Y} {h:Y→ Y}
  (hr:0 < r) (hs:r < R)
  (hf:∀ n,N4 Y (f n) (K0 c R))
  (h9:TendstoUniformlyOn f h Zn (K1 c r)) :
  N4 Y h (K0 c r):=by
 have ht:M8 h (K1 c r) :=
  h9.continuousOn (L0 fun n =>
   (hf n).continuousOn.mono (K5 hs)).frequently
 have hA:∀ w∈K0 c r,
   h w=(2*(L7:Y)*L1)⁻¹ *
    ∫ θ in (0:R0)..(2*L7),
     deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)):=by
  intro w hw
  have hm:0 < r - ‖w - c‖ := by rw [K2,B0] at hw;linarith
  have hQ:∀ n,h w - f n w=h w - f n w:=fun _=>rfl
  have hq:Zm (fun n=>f n w) Zn (𝓝 (h w)) :=
   h9.tendsto_at (K4 hw)
  have hj:Zm (fun n =>
    ∫ θ in (0:R0)..(2*L7),
     deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w))) Zn
    (𝓝 (∫ θ in (0:R0)..(2*L7),
     deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)))):=by
   have hu:TendstoUniformlyOn
     (fun n θ => deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w)))
     (fun θ => deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)))
     Zn (Set.uIcc (0:R0) (2*L7)):=by
    rw [Lz] at h9 ⊢;intro ε hε;have hg:0 < r / (r - ‖w - c‖):=B5 hr hm
    filter_upwards [h9 (ε / (r / (r - ‖w - c‖))) (B5 hε hg)] with n hn θ _
    have hv:G9 c r θ∈K1 c r:=by rw [K3,B0,G9];simp [abs_of_pos hr]
    have hx:r - ‖w - c‖≤ ‖G9 c r θ - w‖ := by
     have hE : ‖G9 c r θ - c‖ = r:=by simp [G9,abs_of_pos hr]
     have ho:=norm_sub_norm_le (G9 c r θ - c) (w - c)
     have h6:(G9 c r θ - c) - (w - c)=G9 c r θ - w:=by ring
     rw [h6,hE] at ho;linarith
    have h7 : ‖deriv (G9 c r) θ‖ = r:=by rw [deriv_circleMap,B1,Complex.norm_I,Lc];simp [G9,abs_of_pos hr]
    rw [B0]
    have h6:deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)) -
      deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w)) =
      deriv (G9 c r) θ * ((h (G9 c r θ) - f n (G9 c r θ)) /
       (G9 c r θ - w)):=by ring
    rw [h6,B1,h7,B2]
    have h1 : ‖h (G9 c r θ) - f n (G9 c r θ)‖ < ε / (r / (r - ‖w - c‖)):=by simpa [B0] using hn _ hv
    have h2:r*(‖h (G9 c r θ) - f n (G9 c r θ)‖ / ‖G9 c r θ - w‖) ≤
      r*(‖h (G9 c r θ) - f n (G9 c r θ)‖ / (r - ‖w - c‖)):=by
     refine G6 (div_le_div_of_nonneg_left (B3 _) hm hx) hr.le
    calc r*(‖h (G9 c r θ) - f n (G9 c r θ)‖ / ‖G9 c r θ - w‖)
        ≤ (r / (r - ‖w - c‖))*‖h (G9 c r θ) - f n (G9 c r θ)‖ := by
          linarith [show r*(‖h (G9 c r θ) - f n (G9 c r θ)‖ / (r - ‖w - c‖)) =
            (r / (r - ‖w - c‖))*‖h (G9 c r θ) - f n (G9 c r θ)‖ by ring]
      _ < (r / (r - ‖w - c‖))*(ε / (r / (r - ‖w - c‖))) :=
          mul_lt_mul_of_pos_left h1 hg
      _ = ε := by field_simp [hg.ne']
   rw [Metric.tendsto_atTop];intro ε hε
   have hJ:0 < 2*L7:=by positivity
   rw [Lz] at hu
   obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (hu (ε / (2*L7+1)) (by positivity))
   refine ⟨N,fun n hn => ?_⟩
   rw [B0]
   have hl:M9 (fun θ:R0 =>
     deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w))):=by
    have h8:∀ θ:R0,G9 c r θ - w≠0:=by
     intro θ h0;have hC:G9 c r θ = w:=sub_eq_zero.mp h0
     have hd:dist (G9 c r θ) c=r:=by simp [G9,B0,abs_of_pos hr]
     rw [K2] at hw;rw [hC] at hd;linarith
    have hy:M9 (fun θ => f n (G9 c r θ)) :=
     ((hf n).continuousOn.mono (K5 hs)).comp_continuous
      (continuous_circleMap c r) fun θ => by rw [K3,B0,G9];simp [abs_of_pos hr]
    have h3:M9 (fun θ => deriv (G9 c r) θ):=by simp_rw [deriv_circleMap];exact (continuous_circleMap 0 r).mul N1
    exact h3.mul (hy.div ((continuous_circleMap c r).sub N1) h8)
   have hB:M9 (fun θ:R0 =>
     deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w))):=by
    have h8:∀ θ:R0,G9 c r θ - w≠0:=by
     intro θ h0;have hC:G9 c r θ = w:=sub_eq_zero.mp h0
     have hd:dist (G9 c r θ) c=r:=by simp [G9,B0,abs_of_pos hr]
     rw [K2] at hw;rw [hC] at hd;linarith
    have h4:M9 (fun θ => h (G9 c r θ)) :=
     ht.comp_continuous (continuous_circleMap c r) fun θ => by rw [K3,B0,G9];simp [abs_of_pos hr]
    have h3:M9 (fun θ => deriv (G9 c r) θ):=by simp_rw [deriv_circleMap];exact (continuous_circleMap 0 r).mul N1
    exact h3.mul (h4.div ((continuous_circleMap c r).sub N1) h8)
   rw [← intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
   have hH:=intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2*L7+1))
    fun θ hθ => by have h1:=hN n hn θ (Set.uIoc_subset_uIcc hθ);rw [dist_comm,B0] at h1;exact h1.le
   rw [Lg,abs_of_pos hJ] at hH
   have hR:ε / (2*L7+1)*(2*L7) < ε := by
    have hK:0 < 2*L7+1:=by linarith
    rw [div_mul_eq_mul_div,Lm hK];nlinarith
   exact Zg hH hR
  have he:∀ n,f n w=(2*(L7:Y)*L1)⁻¹ *
    ∫ θ in (0:R0)..(2*L7),
     deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w)):=by
   intro n
   have hc:=Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (R:=r) (c:=c) (w:=w) (s := ∅) Set.countable_empty hw
    ((hf n).continuousOn.mono (K5 hs))
    (fun z hz=>(hf n).differentiableAt (Metric.isOpen_ball.mem_nhds (K7 hs.le hz.1)))
   rw [circleIntegral] at hc
   have h8:(2*(L7:Y)*L1)≠0:=by simp [Real.pi_ne_zero,Complex.I_ne_zero]
   apply mul_left_cancel₀ h8;rw [← Kt,mul_inv_cancel₀ h8,Lb]
   simpa [B6] using hc.symm
  have hh:=hj.const_mul (2*(L7:Y)*L1)⁻¹
  have hi:Zm (fun n=>(2*(L7:Y)*L1)⁻¹ *
    ∫ θ in (0:R0)..(2*L7),
     deriv (G9 c r) θ * (f n (G9 c r θ) / (G9 c r θ - w)))
    Zn (𝓝 (h w)) :=
   hq.congr fun n=>he n
  exact tendsto_nhds_unique hi hh
 intro w0 hG;apply DifferentiableAt.differentiableWithinAt
 have hm:0 < r - ‖w0 - c‖ := by rw [K2,B0] at hG;linarith
 set δ:R0:=(r - ‖w0 - c‖) / 2
 have hk:0 < δ := by positivity
 have hF:K0 w0 δ⊆K0 c r:=by
  intro w hw;rw [K2,B0] at hw ⊢
  calc ‖w - c‖ = ‖(w - w0)+(w0 - c)‖ := by ring_nf
    _≤ ‖w - w0‖ + ‖w0 - c‖ := Kb _ _
    _ < δ + ‖w0 - c‖ := by linarith
    _ < r:=by dsimp only [δ];linarith
 have hD:h =ᶠ[𝓝 w0] fun w=>(2*(L7:Y)*L1)⁻¹ *
   ∫ θ in T0 (0:R0) (2*L7),
    deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)):=by
  filter_upwards [Metric.isOpen_ball.mem_nhds hG] with w hw
  rw [hA w hw,U5 (by positivity),← integral_Icc_eq_integral_Ioc]
 rw [hD.differentiableAt_iff];have hS:D3 (T0 (0:R0) (2*L7)):=isCompact_Icc;let μ:Measure R0:=volume.restrict (T0 (0:R0) (2*L7))
 have hT:IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ];exact hS.measure_lt_top⟩
 have h4:M9 (fun θ:R0=>h (G9 c r θ)) :=
  ht.comp_continuous (continuous_circleMap c r) fun θ => by rw [K3,B0,G9];simp [abs_of_pos hr]
 obtain ⟨Mh,hM⟩:=hS.exists_bound_of_continuousOn h4.continuousOn
 have h5:∀ w∈K0 w0 δ,∀ θ:R0,δ≤ ‖G9 c r θ - w‖ := by
  intro w hw θ
  have hE : ‖G9 c r θ - c‖ = r:=by simp [G9,abs_of_pos hr]
  have hP : ‖w - c‖≤ ‖w0 - c‖ + δ := by
   have hU : ‖w - w0‖ < δ := by simpa [K2,B0] using hw
   calc ‖w - c‖ = ‖(w - w0)+(w0 - c)‖ := by ring_nf
     _≤ ‖w - w0‖ + ‖w0 - c‖ := Kb _ _
     _≤ ‖w0 - c‖ + δ := by linarith
  have ho:=norm_sub_norm_le (G9 c r θ - c) (w - c)
  have h6:(G9 c r θ - c) - (w - c)=G9 c r θ - w:=by ring
  rw [h6,hE] at ho;dsimp only [δ] at hP ⊢;linarith
 have h3:M9 (fun θ:R0=>deriv (G9 c r) θ):=by simp_rw [deriv_circleMap];exact (continuous_circleMap 0 r).mul N1
 have ha:∀ w∈K0 w0 δ,M9 (fun θ:R0 =>
   deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w))):=fun w hw =>
  h3.mul (h4.div ((continuous_circleMap c r).sub N1) fun θ h0=>by
   have:=h5 w hw θ;rw [h0,Lj] at this;linarith)
 have hp:M9 (fun θ:R0 =>
   deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w0) ^ 2)) :=
  h3.mul (h4.div (((continuous_circleMap c r).sub N1).pow 2) fun θ h0=>by
   have h1:G9 c r θ - w0=0:=sq_eq_zero_iff.mp h0
   have:=h5 w0 (K9 hk) θ;rw [h1,Lj] at this;linarith)
 have hb:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (μ := μ)
  (F:=fun w θ => deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w)))
  (F':=fun w θ => deriv (G9 c r) θ * (h (G9 c r θ) / (G9 c r θ - w) ^ 2))
  (bound:=fun _=>r*(max Mh 0 / δ ^ 2))
  (s:=K0 w0 δ)
  (Metric.ball_mem_nhds w0 hk)
  (Filter.eventually_of_mem (Metric.ball_mem_nhds w0 hk) fun w hw=>(ha w hw).aestronglyMeasurable)
  ((ha w0 (K9 hk)).continuousOn.integrableOn_compact hS)
  hp.aestronglyMeasurable
  (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ w hw=>by
   have h7 : ‖deriv (G9 c r) θ‖ = r:=by rw [deriv_circleMap,B1,Complex.norm_I,Lc];simp [G9,abs_of_pos hr]
   have hO:=h5 w hw θ;rw [B1,h7,B2,norm_pow]
   exact G6
    (div_le_div₀ (by positivity) ((hM θ hθ).trans (Km Mh 0)) (by positivity)
     (pow_le_pow_left₀ hk.le hO 2)) hr.le)
  (integrable_const _)
  (L0 fun θ w hw=>by
   have h8:G9 c r θ - w≠0:=fun h0=>by have:=h5 w hw θ;rw [h0,Lj] at this;linarith
   have h6:HasDerivAt (fun z:Y=>G9 c r θ - z) (-1) w:=by simpa using (hasDerivAt_id w).const_sub (G9 c r θ)
   have hI:HasDerivAt (fun z:Y=>(G9 c r θ - z)⁻¹)
     (-(-1) / (G9 c r θ - w) ^ 2) w:=h6.inv h8
   have hL:HasDerivAt (fun z:Y=>h (G9 c r θ) / (G9 c r θ - z))
     (h (G9 c r θ) / (G9 c r θ - w) ^ 2) w:=by
    have:=hI.const_mul (h (G9 c r θ))
    simp only [neg_neg,div_eq_mul_inv,Lb] at this ⊢;exact this
   exact hL.const_mul (deriv (G9 c r) θ))
 exact (hb.2.const_mul (2*(L7:Y)*L1)⁻¹).differentiableAt
theorem q46 {c:Y} {R r M:R0} {f : ℕ→ Y→ Y}
  (hr:0 < r) (hF:r < R)
  (hf:∀ n,N4 Y (f n) (K0 c R))
  (ho:∀ n,U7 (fun w=>‖f n w‖ ^ 2) (K0 c R) U6)
  (hj:∀ n,∫ w in K0 c R,‖f n w‖ ^ 2≤ M) :
  ∃(φ : ℕ→ ℕ) (h:Y→ Y),StrictMono φ ∧
   N4 Y h (K0 c r) ∧
   M8 h (K1 c r) ∧
   TendstoUniformlyOn (fun k=>f (φ k)) h Zn (K1 c r) ∧
   Zm (fun k=>∫ w in K0 c r,‖f (φ k) w - h w‖ ^ 2) Zn (𝓝 0):=by
 set r2:R0:=(r+R) / 2
 have h0:r < r2:=by dsimp only [r2];linarith
 have h4:r2 < R:=by dsimp only [r2];linarith
 have hv:0 < r2:=lt_trans hr h0;set δ:R0:=(R - r2) / 2
 have hD:0 < δ := by dsimp only [δ];linarith
 set C1:R0:=(L9 L7 * δ)⁻¹ * L9 (max M 0)
 have hA:0≤ C1:=by positivity
 have h2:∀ n,∀ w∈K1 c r2,‖f n w‖≤ C1:=by
  intro n w hw
  have hm : ‖w - c‖ + δ < R:=by
   have hG : ‖w - c‖≤ r2:=by simpa [K3,B0] using hw
   dsimp only [δ];linarith
  have hb:=q19 (hf n) hD hm (ho n)
  refine hb.trans (G6 ?_ (by positivity))
  exact Real.sqrt_le_sqrt ((hj n).trans (Km M 0))
 set L:R0:=r2*C1 / (r2 - r) ^ 2
 have hL:0≤ L:=by positivity
 have hu:∀ n,∀ w1∈K1 c r,∀ w2∈K1 c r,
   ‖f n w1 - f n w2‖≤ L*‖w1 - w2‖ := fun n =>
  q1u (hf n) hr h0 h4 hA (h2 n)
 let K:=K1 c r;have hH:CompactSpace K:=isCompact_iff_compactSpace.mp (D0 c r)
 let g : ℕ→ (K →ᵇ Y):=fun n =>
  BoundedContinuousFunction.mkOfBound
   ⟨fun x=>f n x.1,
    ((hf n).continuousOn.mono (K5 (lt_trans h0 h4))).comp_continuous
     continuous_subtype_val fun x=>x.2⟩
   (2*C1)
   fun x y=>by
    rw [B0];have hx:=h2 n x.1 (K8 h0.le x.2);have hy:=h2 n y.1 (K8 h0.le y.2)
    calc ‖f n x.1 - f n y.1‖≤ ‖f n x.1‖ + ‖f n y.1‖ := Ku _ _
      _≤ 2*C1:=by linarith
 let A:Set (K →ᵇ Y):=B9 (Set.range g)
 have h3:∀ x:K,M9 (fun p:K →ᵇ Y=>p x):=fun x =>
  LipschitzWith.continuous (K:=1) fun p q=>by simpa [edist_dist] using ENNReal.ofReal_le_ofReal (BoundedContinuousFunction.dist_coe_le_dist (f:=p) (g:=q) x)
 have hl:∀ q∈A,∀ x:K,q x∈K1 (0:Y) C1:=by
  intro q hq x
  have h6:D7 {p:K →ᵇ Y | p x∈K1 (0:Y) C1} :=
   Metric.isClosed_closedBall.preimage (h3 x)
  have ha:Set.range g⊆{p:K →ᵇ Y | p x∈K1 (0:Y) C1}:=by
   rintro _ ⟨n,rfl⟩
   simp only [Set.mem_ofPred_eq,K3,D9,g,
    BoundedContinuousFunction.mkOfBound_coe,ContinuousMap.coe_mk]
   exact h2 n x.1 (K8 h0.le x.2)
  exact closure_minimal ha h6 hq
 have hi:∀ q∈A,∀ x y:K,dist (q x) (q y)≤ L*dist x y:=by
  intro q hq x y
  have h6:D7 {p:K →ᵇ Y | dist (p x) (p y)≤ L*dist x y} :=
   isClosed_le ((h3 x).dist (h3 y)) N1
  have ha:Set.range g⊆{p:K →ᵇ Y | dist (p x) (p y)≤ L*dist x y}:=by
   rintro _ ⟨n,rfl⟩
   simp only [Set.mem_ofPred_eq,g,BoundedContinuousFunction.mkOfBound_coe,
    ContinuousMap.coe_mk,B0]
   simpa [Subtype.dist_eq,B0] using hu n x.1 x.2 y.1 y.2
  exact closure_minimal ha h6 hq
 have he:Equicontinuous (fun p:A=>(p.1:K→ Y)):=by
  intro x;rw [Metric.equicontinuousAt_iff];intro ε hε
  refine ⟨ε / (L+1),by positivity,fun y hy p => ?_⟩
  have h1:=hi p.1 p.2 x y;rw [dist_comm] at hy
  calc dist (p.1 x) (p.1 y)≤ L*dist x y:=h1
    _≤ (L+1)*dist x y:=G7 (by linarith) dist_nonneg
    _ < (L+1)*(ε / (L+1)):=mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := by field_simp [(by positivity:0 < L+1).ne']
 have h8:D3 A :=
  BoundedContinuousFunction.arzela_ascoli₂ (K1 (0:Y) C1)
   (D0 (0:Y) C1) A Kh
   (fun q x hq=>hl q hq x) he
 obtain ⟨q,_,φ,hφ_mono,hφ_tend⟩:=h8.tendsto_subseq fun n=>Kg ⟨n,rfl⟩;let h:Y→ Y:=fun z => @dite _ (z∈K) (T7 _) (fun hz=>q ⟨z,hz⟩) (fun _=>0)
 have h5:TendstoUniformlyOn (fun k=>f (φ k)) h Zn (K1 c r):=by
  rw [Lz];intro ε hε;rw [Metric.tendsto_atTop] at hφ_tend;obtain ⟨N,hN⟩:=hφ_tend ε hε
  refine Filter.eventually_atTop.mpr ⟨N,fun k hk z hz => ?_⟩
  have hd:dist (g (φ k)) q < ε := hN k hk
  have hE:dist (g (φ k) ⟨z,hz⟩) (q ⟨z,hz⟩)≤ dist (g (φ k)) q :=
   BoundedContinuousFunction.dist_coe_le_dist (⟨z,hz⟩ : K)
  have hn:=Zg hE hd;dsimp only [h];rw [Kp hz,dist_comm]
  simpa [g] using hn
 have hg:N4 Y h (K0 c r) :=
  q1p hr (lt_trans h0 h4) (fun k=>hf (φ k)) h5
 have h7:M8 h (K1 c r) :=
  h5.continuousOn (L0 fun k =>
   (hf (φ k)).continuousOn.mono (K5 (lt_trans h0 h4))).frequently
 have hc:Zm (fun k=>∫ w in K0 c r,‖f (φ k) w - h w‖ ^ 2) Zn (𝓝 0):=by
  rw [Metric.tendsto_atTop];intro ε hε
  have hp:0 < L7*r ^ 2:=by positivity
  set η:R0:=L9 (ε / (2*L7*r ^ 2))
  have hB:0 < η := Real.sqrt_pos.mpr (by positivity)
  rw [Lz] at h5;obtain ⟨N,hN⟩:=Filter.eventually_atTop.mp (h5 η hB)
  refine ⟨N,fun k hk => ?_⟩
  rw [Lw,Lg,Kf (M1 fun _=>G8 _)]
  have hh:M8 (fun w=>‖f (φ k) w - h w‖ ^ 2) (K1 c r) :=
   ((((hf (φ k)).continuousOn.mono (K5 (lt_trans h0 h4))).sub
    h7).norm).pow 2
  have ht:U7 (fun w=>‖f (φ k) w - h w‖ ^ 2) (K0 c r) U6 :=
   (hh.integrableOn_compact (D0 c r)).mono_set K4
  have h9:U7 (fun _:Y => η ^ 2) (K0 c r) U6 :=
   integrableOn_const measure_ball_lt_top.ne
  have hC : ∫ w in K0 c r,‖f (φ k) w - h w‖ ^ 2 ≤
    ∫ _ in K0 c r,η ^ 2:=by
   refine V2 ht h9 D2 fun w hw => ?_
   have h1:=hN k hk w (K4 hw);rw [dist_comm,B0] at h1;exact pow_le_pow_left₀ (B3 _) h1.le 2
  have hs:(∫ _ in K0 c r,η ^ 2)=L7*r ^ 2 * η ^ 2:=by rw [setIntegral_const,B6,q0p c hr.le]
  rw [hs,Z0 (by positivity:0≤ ε / (2*L7*r ^ 2))] at hC
  have hn:L7*r ^ 2*(ε / (2*L7*r ^ 2)) = ε / 2:=by field_simp [hp.ne']
  linarith
 exact ⟨φ,h,hφ_mono,hg,h7,h5,hc⟩
theorem q2d :
  ∀(d : ℕ) {c:Y} {R r M:R0} {f : ℕ→ Y→ (Fin d→ Y)},
   0 < r→ r < R →
   (∀ n i,N4 Y (fun w=>f n w i) (K0 c R)) →
   (∀ n i,U7 (fun w=>‖f n w i‖ ^ 2) (K0 c R) U6) →
   (∀ n i,∫ w in K0 c R,‖f n w i‖ ^ 2≤ M) →
   ∃(φ : ℕ→ ℕ) (h:Y→ (Fin d→ Y)),StrictMono φ ∧
    (∀ i,N4 Y (fun w=>h w i) (K0 c r)) ∧
    (∀ i,M8 (fun w=>h w i) (K1 c r)) ∧
    (∀ i,Zm (fun k=>∫ w in K0 c r,‖f (φ k) w i - h w i‖ ^ 2) Zn (𝓝 0))
 | 0,_,_,_,_,_,_,_,_,_,_ =>
   ⟨id,fun _ i=>Fin.elim0 i,strictMono_id,fun i=>Fin.elim0 i,
    fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
 | d+1,c,R,r,M,f,hr,hrR,hf,hint,hbound=>by
   obtain ⟨φ₁,h1,hφ₁_mono,h5,h4,_,h7⟩ :=
    q46 hr hrR (fun n=>hf n 0) (fun n=>hint n 0) (fun n=>hbound n 0)
   obtain ⟨φ₂,h2,hφ₂_mono,h3,h0,h6⟩ :=
    q2d d hr hrR
     (f:=fun k w i=>f (φ₁ k) w i.succ)
     (fun k i=>hf (φ₁ k) i.succ)
     (fun k i=>hint (φ₁ k) i.succ)
     (fun k i=>hbound (φ₁ k) i.succ)
   refine ⟨φ₁ ∘ φ₂,fun w=>Fin.cons (h1 w) (h2 w),hφ₁_mono.comp hφ₂_mono,?_,?_,?_⟩
   · intro i;refine Fin.cases ?_ ?_ i
     · simpa using h5
     · intro j;simpa using h3 j
   · intro i;refine Fin.cases ?_ ?_ i
     · simpa using h4
     · intro j;simpa using h0 j
   · intro i;refine Fin.cases ?_ ?_ i
     · exact h7.comp hφ₂_mono.tendsto_atTop
     · intro j;exact h6 j
end MO259966.WeylMontel
end
end S2
section S3
noncomputable section
open Complex Real Set Filter Topology MeasureTheory
open scoped ContDiff
open MO259966.DbarCalc MO259966.WeylMontel
namespace MO259966.WeylLemma
def q38:ContDiffBump (0:R0) where
 rIn:=1 / 4
 rOut:=1
 rIn_pos:=by norm_num
 rIn_lt_rOut:=by norm_num
def Qy (ε:R0) (z:Y) : R0 :=
 q38 (Complex.normSq z / ε ^ 2)
lemma q30 (ε:R0) (z:Y) : 0≤ Qy ε z :=
 q38.nonneg
lemma q2l (ε:R0) : N8 R0 ∞ (Qy ε):=by
 have h0:N8 R0 ∞ (fun z:Y=>Complex.normSq z):=by
  have h1:(fun z:Y=>Complex.normSq z)=fun z=>z.re*z.re+z.im*z.im:=by ext z;exact Complex.normSq_apply z
  rw [h1]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
   (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
 exact (q38.contDiff (n := ⊤)).comp (h0.div_const (ε ^ 2))
lemma q1f {ε:R0} (h0:0 < ε) {z:Y} (hz:ε≤ ‖z‖) :
  Qy ε z=0:=by
 unfold Qy;apply q38.zero_of_le_dist
 rw [Lw,Lg,Kf (div_nonneg (Complex.normSq_nonneg z) (G8 ε)),
  Complex.normSq_eq_norm_sq]
 change (1:R0)≤ ‖z‖ ^ 2 / ε ^ 2;rw [one_le_div (Zh h0)];exact pow_le_pow_left₀ h0.le hz 2
lemma q2o {ε:R0} (h0:0 < ε) {z:Y} (hz : ‖z‖≤ ε / 2) :
  Qy ε z=1:=by
 unfold Qy;apply q38.one_of_mem_closedBall
 rw [K3,Lw,Lg,
  Kf (div_nonneg (Complex.normSq_nonneg z) (G8 ε)),
  Complex.normSq_eq_norm_sq,Ll (Zh h0)]
 change ‖z‖ ^ 2≤ (1 / 4:R0) * ε ^ 2;nlinarith [B3 z]
lemma q2w {ε:R0} (h0:0 < ε) :
  B8 (Qy ε)⊆K1 (0:Y) ε := by
 refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
 by_contra hnot
 rw [K3,D9,not_le] at hnot;exact hz (q1f h0 hnot.le)
lemma q2p {ε:R0} (h0:0 < ε) : G0 (Qy ε) :=
 Ln (D0 (0:Y) ε)
  (fun _ hz=>q2w h0 (subset_tsupport _ hz))
lemma q1w {ε:R0} (h0:0 < ε) : 0 < ∫ z:Y,Qy ε z:=by
 have h1:U8 (Qy ε) U6 :=
  (q2l ε).continuous.integrable_of_hasCompactSupport (q2p h0)
 have h3 : ∫ _ in K0 (0:Y) (ε / 2),(1:R0)≤ ∫ z:Y,Qy ε z:=by
  calc ∫ _ in K0 (0:Y) (ε / 2),(1:R0)
      = ∫ z in K0 (0:Y) (ε / 2),Qy ε z:=by
        refine V1 D2 fun z hz => ?_
        rw [K2,D9] at hz;exact (q2o h0 hz.le).symm
    _≤ ∫ z:Y,Qy ε z :=
        setIntegral_le_integral h1 (L0 (q30 ε))
 have h2 : ∫ _ in K0 (0:Y) (ε / 2),(1:R0)=L7*(ε / 2) ^ 2:=by rw [setIntegral_const,B6,Lc,q0p 0 (by positivity)]
 rw [h2] at h3
 have h4:0 < L7*(ε / 2) ^ 2:=by positivity
 linarith
def Q4 (ε:R0) (z:Y) : R0 :=
 (∫ w:Y,Qy ε w)⁻¹ * Qy ε z
lemma Qq {ε:R0} (h0:0 < ε) (z:Y) : 0≤ Q4 ε z :=
 B4 (inv_nonneg.mpr (q1w h0).le) (q30 ε z)
lemma qq (ε:R0) : N8 R0 ∞ (Q4 ε) :=
 contDiff_const.mul (q2l ε)
lemma Qj {ε:R0} (h0:0 < ε) {z:Y} (hz:ε≤ ‖z‖) :
  Q4 ε z=0:=by
 simp [Q4,q1f h0 hz]
lemma q1x {ε:R0} (h0:0 < ε) :
  B8 (Q4 ε)⊆K1 (0:Y) ε := by
 refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
 by_contra hnot
 rw [K3,D9,not_le] at hnot;exact hz (Qj h0 hnot.le)
lemma q14 {ε:R0} (h0:0 < ε) : G0 (Q4 ε) :=
 Ln (D0 (0:Y) ε)
  (fun _ hz=>q1x h0 (subset_tsupport _ hz))
lemma Qz {ε:R0} (h0:0 < ε) : U8 (Q4 ε) U6 :=
 (qq ε).continuous.integrable_of_hasCompactSupport (q14 h0)
lemma q05 {ε:R0} (h0:0 < ε) : ∫ z:Y,Q4 ε z=1:=by unfold Q4;rw [V8,Zi (q1w h0).ne']
lemma q4n (ε:R0) (z:Y) : Q4 ε (-z)=Q4 ε z:=by simp [Q4,Qy]
lemma q3l (ε r θ:R0) :
  Q4 ε ((r:Y)*L4 (L1*(θ:Y)))=Q4 ε (r:Y):=by
 unfold Q4 Qy;congr 3
 rw [Complex.normSq_mul,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,
  Ks L1,L6,one_pow,Lc]
def Q8 (ε:R0) (u:Y→ Y) (z:Y) : Y :=
 ∫ w:Y,(Q4 ε (z - w) : Y)*u w
lemma q4k {ε:R0} (h0:0 < ε) {u1 u2:Y→ Y} {z:Y}
  (h:∀ w∈K1 z ε,u1 w=u2 w) :
  Q8 ε u1 z=Q8 ε u2 z:=by
 unfold Q8;congr 1;ext w
 by_cases hw:w∈K1 z ε
 · rw [h w hw]
 · rw [K3,dist_comm,B0,not_le] at hw
   rw [Qj h0 hw.le];simp
lemma q21 {ε:R0} (hl:0 < ε) {u:Y→ Y}
  (hu:U8 u U6) (z:Y) :
  N3 R0 (Q8 ε u) z ∧
  dbar (Q8 ε u) z = - ∫ w:Y,u w*dbar (fun w'=>(Q4 ε (z - w') : Y)) w:=by
 let ψ:Y→ Y:=fun ζ => (Q4 ε ζ:Y);have h7:N8 R0 ∞ ψ := Complex.ofRealCLM.contDiff.comp (qq ε)
 have h3:G0 ψ :=
  Ln (D0 (0:Y) ε) fun ζ hζ =>
   q1x hl (subset_tsupport _ (fun h0=>hζ (by simp [ψ,h0])))
 have h9:N8 R0 1 ψ := h7.of_le (WithTop.coe_le_coe.mpr le_top);have h4:M9 (fun ζ => Kr R0 ψ ζ):=h9.continuous_fderiv one_ne_zero
 have h8:G0 (fun ζ => Kr R0 ψ ζ):=by
  refine Ln h3.isCompact fun ζ hζ => ?_
  by_contra hnot
  have ha:ψ =ᶠ[𝓝 ζ] fun _=>0:=by
   filter_upwards [(Ki ψ).isOpen_compl.mem_nhds hnot] with ξ hξ
   exact B7 hξ
  have h0:Kr R0 ψ ζ = 0:=by rw [ha.fderiv_eq];simp
  exact hζ h0
 obtain ⟨M,hM⟩:=h8.exists_bound_of_continuous h4
 have h5:∀ z':Y,U9 (fun w => ψ (z' - w)*u w) U6:=fun z' =>
  ((h7.continuous.comp (continuous_const.sub N2)).aestronglyMeasurable).mul
   hu.aestronglyMeasurable
 obtain ⟨M0,he⟩:=h3.exists_bound_of_continuous h7.continuous
 have hd:U8 (fun w => ψ (z - w)*u w) U6 :=
  hu.norm.const_mul (max M0 0) |>.mono' (h5 z) (L0 fun w=>by
   rw [B1]
   exact G7 ((he (z - w)).trans (Km M0 0)) (B3 _))
 let F':Y→ Y→ (Y →L[R0] Y):=fun z' w=>u w•Kr R0 ψ (z' - w)
 have h2:U9 (F' z) U6 :=
  hu.aestronglyMeasurable.smul
   ((h4.comp (continuous_const.sub N2)).aestronglyMeasurable)
 have hg:=hasFDerivAt_integral_of_dominated_of_fderiv_le
  (μ := U6)
  (F:=fun z' w => ψ (z' - w)*u w)
  (F':=F')
  (bound:=fun w=>M*‖u w‖)
  (s:=W8)
  Filter.univ_mem
  (L0 h5)
  hd
  h2
  (L0 fun w z' _=>by
   dsimp only [F'];rw [norm_smul,Ks]
   exact G7 (hM (z' - w)) (B3 _))
  (hu.norm.const_mul M)
  (L0 fun w z' _=>by
   have hi:HasFDerivAt (fun x:Y=>x - w) (ContinuousLinearMap.id R0 Y) z' :=
    (hasFDerivAt_id (𝕜 := R0) (E:=Y) z').sub_const w
   have hc:=(h9.differentiable one_ne_zero (z' - w)).hasFDerivAt.comp z' hi;rw [ContinuousLinearMap.comp_id] at hc;have hk:=hc.const_smul (u w)
   refine hk.congr_of_eventuallyEq (L0 fun x => ?_)
   simp [B6,Ks])
 refine ⟨hg.differentiableAt,?_⟩
 have h6:U8 (F' z) U6 :=
  (hu.norm.const_mul M).mono' h2 (L0 fun w=>by
   dsimp only [F'];rw [norm_smul,Ks]
   exact G7 (hM (z - w)) (B3 _))
 have ha:∀ v:Y,Kr R0 (Q8 ε u) z v=∫ w:Y,u w*Kr R0 ψ (z - w) v:=by intro v;change Kr R0 (fun z'=>∫ w:Y,ψ (z' - w)*u w) z v=_;rw [hg.fderiv];have h1:=(T6 R0 Y v).integral_comp_comm h6;change (T6 R0 Y v) (∫ w:Y,F' z w)=_;rw [← h1];rfl
 have hb:∀ v:Y,U8 (fun w:Y=>u w*Kr R0 ψ (z - w) v) U6:=fun v=>by
  have h1:=(T6 R0 Y v).integrable_comp h6
  simpa [F',FunLike.coe_smul,U0,B6] using h1
 unfold dbar;rw [ha 1,ha L1]
 rw [← V8,← V6 (hb 1) ((hb L1).const_mul L1),
  ← V8,← integral_neg]
 congr 1;ext w
 have hf:dbar (fun w' => ψ (z - w')) w = - dbar ψ (z - w):=by
  have hj:N3 Y (fun w':Y=>z - w') w :=
   (N5 z).sub differentiableAt_id
  have hh:deriv (fun w':Y=>z - w') w = -1 :=
   ((hasDerivAt_id w).const_sub z).deriv
  have h1:=q0n (f := ψ) (φ := fun w':Y=>z - w')
   (h9.differentiable one_ne_zero (z - w)) hj
  change dbar (fun w' => ψ (z - w')) w=star (deriv (fun w':Y=>z - w') w)*dbar ψ (z - w) at h1;rw [hh] at h1
  simpa using h1
 change (1 / 2:Y)*(u w*Kr R0 ψ (z - w) 1+L1*(u w*Kr R0 ψ (z - w) L1)) =
  -(u w*dbar (fun w' => ψ (z - w')) w)
 rw [hf];unfold dbar;ring
lemma q22 {c z:Y} {R ε:R0} {h:Y→ Y}
  (hh:N4 Y h (K0 c R)) (hd:0 < ε) (hp : ‖z - c‖ + ε < R) :
  Q8 ε h z=h z:=by
 have hk:K0 z (R - ‖z - c‖)⊆K0 c R:=by
  intro w hw;rw [K2,B0] at hw ⊢
  calc ‖w - c‖ = ‖(w - z)+(z - c)‖ := by ring_nf
    _≤ ‖w - z‖ + ‖z - c‖ := Kb _ _
    _ < R - ‖z - c‖ + ‖z - c‖ := by linarith
    _=R:=by ring
 have hb:N4 Y h (K0 z (R - ‖z - c‖)):=hh.mono hk
 have h9:ε < R - ‖z - c‖ := by linarith
 unfold Q8;have h6:=integral_sub_left_eq_self (fun ζ:Y=>(Q4 ε ζ:Y)*h (z - ζ)) U6 z;simp only [sub_sub_cancel] at h6;rw [h6];rw [q0y]
 have hn:∀ p∈Set.Ioi (0:R0) ×ˢ W9 (-L7) L7,
   p.1•((Q4 ε ((p.1:Y)*L4 (L1*(p.2:Y))) : Y) *
    h (z - (p.1:Y)*L4 (L1*(p.2:Y)))) =
   (W9 (0:R0) ε ×ˢ W9 (-L7) L7).indicator
    (fun q:R0 × R0=>(q.1:Y)*(Q4 ε (q.1:Y) : Y) *
     h (z+(q.1:Y)*L4 (L1*((q.2+L7:R0) : Y)))) p:=by
  rintro ⟨ρ,θ⟩ ⟨hρ,hθ⟩
  have h8 : -((ρ:Y)*L4 (L1*(θ:Y))) =
    (ρ:Y)*L4 (L1*((θ + L7:R0) : Y)):=by
   have h1:L1*((θ + L7:R0) : Y)=L1*(θ:Y)+(L7:Y)*L1:=by push_cast;ring
   rw [h1,Complex.exp_add,Complex.exp_pi_mul_I];ring
  have he:Q4 ε ((ρ:Y)*L4 (L1*(θ:Y)))=Q4 ε (ρ:Y) :=
   q3l ε ρ θ
  by_cases hlt:ρ < ε
  · have hm:(ρ,θ)∈W9 (0:R0) ε ×ˢ W9 (-L7) L7:=⟨⟨hρ,hlt⟩,hθ⟩
    rw [W5 hm,he,sub_eq_add_neg,h8,Lu];ring
  · have hm:(ρ,θ)∉W9 (0:R0) ε ×ˢ W9 (-L7) L7:=fun h=>hlt h.1.2
    have h4:Q4 ε (ρ:Y)=0:=by apply Qj hd;rw [L3,L8 hρ.le];exact le_of_not_gt hlt
    rw [W6 hm,he,h4];simp
 rw [V1 (measurableSet_Ioi.prod measurableSet_Ioo) hn];rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
 have h5:(Set.Ioi (0:R0) ×ˢ W9 (-L7) L7) ∩
   (W9 (0:R0) ε ×ˢ W9 (-L7) L7) =
   W9 (0:R0) ε ×ˢ W9 (-L7) L7 :=
  Set.inter_eq_right.mpr (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
 rw [h5]
 have h0:((U6:Measure R0).restrict (W9 (0:R0) ε)).prod
   ((U6:Measure R0).restrict (W9 (-L7) L7)) =
   (U6:Measure (R0 × R0)).restrict (W9 (0:R0) ε ×ˢ W9 (-L7) L7) :=
  Measure.prod_restrict _ _
 have h7:M8
   (fun q:R0 × R0=>(q.1:Y)*(Q4 ε (q.1:Y) : Y) *
    h (z+(q.1:Y)*L4 (L1*((q.2+L7:R0) : Y))))
   (T0 (0:R0) ε ×ˢ T0 (-L7) L7):=by
  refine ((Complex.continuous_ofReal.comp continuous_fst).mul
   (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
    (Complex.continuous_ofReal.comp continuous_fst)))).continuousOn.mul ?_
  refine hb.continuousOn.comp
   (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp (continuous_const.mul
     (Complex.continuous_ofReal.comp (continuous_snd.add N1)))))).continuousOn ?_
  rintro ⟨ρ,θ⟩ ⟨hρ,_⟩
  rw [K2,B0,add_sub_cancel_left,B1,L3,
   L8 hρ.1,Ks L1,L6,Lc]
  exact Zg hρ.2 h9
 have hj:U7
   (fun q:R0 × R0=>(q.1:Y)*(Q4 ε (q.1:Y) : Y) *
    h (z+(q.1:Y)*L4 (L1*((q.2+L7:R0) : Y))))
   (W9 (0:R0) ε ×ˢ W9 (-L7) L7) U6 :=
  (h7.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
 rw [← h0,integral_prod _ (by rwa [h0])]
 have hc:∀ ρ∈W9 (0:R0) ε,
   (∫ θ in W9 (-L7) L7,
    (ρ:Y)*(Q4 ε (ρ:Y) : Y) *
     h (z+(ρ:Y)*L4 (L1*((θ + L7:R0) : Y)))) =
   (ρ:Y)*(Q4 ε (ρ:Y) : Y)*(((2*L7:R0) : Y)*h z):=by
  intro ρ hρ
  rw [V8,setIntegral_congr_set Ioo_ae_eq_Ioc,
   ← U5 (by linarith [Z2] : -L7≤ L7)]
  rw [intervalIntegral.integral_comp_add_right (fun θ:R0 =>
   h (z+(ρ:Y)*L4 (L1*(θ:Y)))) L7]
  have h1 : -L7+L7=0:=by ring
  have h2:L7+L7=2*L7:=by ring
  rw [h1,h2,q1v hb hρ.1 (lt_trans hρ.2 h9)]
 rw [V1 measurableSet_Ioo hc]
 have h3:(∫ ρ in W9 (0:R0) ε,ρ * Q4 ε (ρ:Y))*(2*L7)=1:=by
  have h1:=q05 hd;rw [q0y] at h1
  have hg:∀ p∈Set.Ioi (0:R0) ×ˢ W9 (-L7) L7,
    p.1•Q4 ε ((p.1:Y)*L4 (L1*(p.2:Y))) =
    (W9 (0:R0) ε ×ˢ W9 (-L7) L7).indicator
     (fun q:R0 × R0=>q.1*Q4 ε (q.1:Y)) p:=by
   rintro ⟨ρ,θ⟩ ⟨hρ,hθ⟩;rw [q3l]
   by_cases hlt:ρ < ε
   · have hm:(ρ,θ)∈W9 (0:R0) ε ×ˢ W9 (-L7) L7:=⟨⟨hρ,hlt⟩,hθ⟩
     rw [W5 hm];rfl
   · have hm:(ρ,θ)∉W9 (0:R0) ε ×ˢ W9 (-L7) L7:=fun h=>hlt h.1.2
     have h4:Q4 ε (ρ:Y)=0:=by apply Qj hd;rw [L3,L8 hρ.le];exact le_of_not_gt hlt
     rw [W6 hm,h4];simp
  rw [V1 (measurableSet_Ioi.prod measurableSet_Ioo) hg] at h1;rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),h5] at h1
  have ho:U7 (fun q:R0 × R0=>q.1*Q4 ε (q.1:Y))
    (W9 (0:R0) ε ×ˢ W9 (-L7) L7) U6 :=
   ((continuous_fst.mul ((qq ε).continuous.comp
    (Complex.continuous_ofReal.comp continuous_fst))).continuousOn.integrableOn_compact
     (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [← h0,integral_prod _ (by rwa [h0])] at h1
  have hl:∀ ρ:R0,(∫ _ in W9 (-L7) L7,ρ * Q4 ε (ρ:Y)) =
    (ρ * Q4 ε (ρ:Y))*(2*L7):=by
   intro ρ
   rw [setIntegral_const,B6,Measure.real_def,Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Z2] : 0≤ L7 - -L7)]
   ring
  simp_rw [hl] at h1
  rwa [integral_mul_const] at h1
 have hi:(∫ ρ in W9 (0:R0) ε,(ρ:Y)*(Q4 ε (ρ:Y) : Y)*(((2*L7:R0) : Y)*h z)) =
   (((∫ ρ in W9 (0:R0) ε,ρ * Q4 ε (ρ:Y))*(2*L7) : R0) : Y)*h z:=by
  have ha:(fun ρ:R0=>(ρ:Y)*(Q4 ε (ρ:Y) : Y)*(((2*L7:R0) : Y)*h z)) =
    fun ρ:R0=>((ρ * Q4 ε (ρ:Y) : R0) : Y)*(((2*L7:R0) : Y)*h z):=by
   ext ρ;push_cast;ring
  rw [ha,integral_mul_const]
  have hf:(∫ ρ in W9 (0:R0) ε,((ρ * Q4 ε (ρ:Y) : R0) : Y)) =
    ((∫ ρ in W9 (0:R0) ε,ρ * Q4 ε (ρ:Y) : R0) : Y):=by
   exact Complex.ofRealCLM.integral_comp_comm
    ((continuous_id.mul ((qq ε).continuous.comp L5)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioo_subset_Icc_self)
  rw [hf];push_cast;ring
 rw [hi,h3];simp
lemma q4i {ε₁ ε₂ : R0} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) {u:Y→ Y}
  (hu:U8 u U6) (z:Y) :
  Q8 ε₁ (Q8 ε₂ u) z=Q8 ε₂ (Q8 ε₁ u) z:=by
 have h4:∀{a b:R0},0 < a→ 0 < b →
   U8 (fun p:Y × Y=>(Q4 a (z - p.1) : Y)*((Q4 b (p.1 - p.2) : Y)*u p.2))
    (volume.prod U6):=by
  intro a b ha hb
  have h5:U9
    (fun p:Y × Y=>(Q4 a (z - p.1) : Y)*((Q4 b (p.1 - p.2) : Y)*u p.2))
    (volume.prod U6):=by
   have h1:M9 (fun p:Y × Y=>(Q4 a (z - p.1) : Y)*(Q4 b (p.1 - p.2) : Y)) :=
    (Complex.continuous_ofReal.comp ((qq a).continuous.comp (continuous_const.sub continuous_fst))).mul
     (Complex.continuous_ofReal.comp ((qq b).continuous.comp (continuous_fst.sub continuous_snd)))
   have hc:(fun p:Y × Y=>(Q4 a (z - p.1) : Y)*((Q4 b (p.1 - p.2) : Y)*u p.2)) =
     fun p=>((Q4 a (z - p.1) : Y)*(Q4 b (p.1 - p.2) : Y))*u p.2:=by
    ext p;ring
   rw [hc];exact h1.aestronglyMeasurable.mul (hu.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff h5];obtain ⟨Mb,h7⟩:=(q14 hb).exists_bound_of_continuous (qq b).continuous;constructor
  · refine L0 fun y => ?_
    have h0:U8 (fun w:Y=>(Q4 b (y - w) : Y)*u w) U6 :=
     (hu.norm.const_mul (max Mb 0)).mono'
      ((Complex.continuous_ofReal.comp ((qq b).continuous.comp
       (continuous_const.sub N2))).aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (L0 fun w=>by
       rw [B1,L3]
       exact G7 ((h7 (y - w)).trans (Km Mb 0)) (B3 _))
    exact h0.const_mul (Q4 a (z - y) : Y)
  · have h9:U8 (fun y:Y=>Q4 a (z - y)*(max Mb 0*∫ w:Y,‖u w‖)) U6 :=
     ((Qz ha).comp_sub_left z).mul_const _
    refine h9.mono' ?_ (L0 fun y => ?_)
    · exact (h5.norm.integral_prod_right')
    · rw [L8 (M1 fun _=>B3 _)]
      have h8 : ∫ w:Y,‖(Q4 a (z - y) : Y)*((Q4 b (y - w) : Y)*u w)‖ ≤
        ∫ w:Y,Q4 a (z - y)*(max Mb 0*‖u w‖):=by
       refine V9 ?_ (hu.norm.const_mul (max Mb 0) |>.const_mul (Q4 a (z - y))) fun w => ?_
       · have h0:U8 (fun w:Y=>(Q4 b (y - w) : Y)*u w) U6 :=
          (hu.norm.const_mul (max Mb 0)).mono'
           ((Complex.continuous_ofReal.comp ((qq b).continuous.comp
            (continuous_const.sub N2))).aestronglyMeasurable.mul hu.aestronglyMeasurable)
           (L0 fun w'=>by
            rw [B1,L3]
            exact G7 ((h7 (y - w')).trans (Km Mb 0)) (B3 _))
         exact (h0.const_mul (Q4 a (z - y) : Y)).norm
       · rw [B1,B1,L3,L3,
          L8 (Qq ha _)]
         exact G6
          (G7 ((h7 (y - w)).trans (Km Mb 0)) (B3 _))
          (Qq ha _)
      refine h8.trans_eq ?_
      rw [V8,V8]
 have h6:∀{a b:R0},0 < a→ 0 < b →
   Q8 a (Q8 b u) z =
    ∫ w:Y,(∫ y:Y,(Q4 a (z - y) : Y)*(Q4 b (y - w) : Y))*u w:=by
  intro a b ha hb;unfold Q8
  simp_rw [← V8]
  rw [integral_integral_swap (h4 ha hb)];congr 1;ext w
  simp_rw [← Kt]
  rw [integral_mul_const]
 rw [h6 hε₁ hε₂,h6 hε₂ hε₁];congr 1;ext w;congr 1;rw [← integral_sub_left_eq_self (fun y:Y=>(Q4 ε₁ (z - y) : Y)*(Q4 ε₂ (y - w) : Y)) U6 (z+w)];congr 1;ext y
 have h1:z - (z+w - y) = -(w - y):=by ring
 have h2:z+w - y - w=z - y:=by ring
 have h3 : -(w - y)=y - w:=by ring
 rw [h1,h3,h2,Ks]
lemma q0w {ε:R0} (h1:0 < ε) {u:Y→ Y}
  (h6:U9 u U6)
  (hc:U8 (fun w:Y=>‖u w‖ ^ 2) U6) :
  U8 (fun z:Y=>‖Q8 ε u z‖ ^ 2) U6 ∧
  ∫ z:Y,‖Q8 ε u z‖ ^ 2≤ ∫ w:Y,‖u w‖ ^ 2:=by
 have h0:U8 (fun p:Y × Y=>Q4 ε (p.1 - p.2)*‖u p.2‖ ^ 2)
   (volume.prod U6):=by
  have h8:U9 (fun p:Y × Y=>Q4 ε (p.1 - p.2)*‖u p.2‖ ^ 2)
    (volume.prod U6) :=
   ((qq ε).continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
    (hc.aestronglyMeasurable.comp_snd)
  rw [integrable_prod_iff' h8];constructor
  · refine L0 fun w => ?_
    change U8 (fun z:Y=>Q4 ε (z - w)*‖u w‖ ^ 2) U6;exact ((Qz h1).comp_sub_right w).mul_const _
  · have hf:(fun w:Y=>∫ z:Y,‖Q4 ε (z - w)*‖u w‖ ^ 2‖) =
      fun w=>‖u w‖ ^ 2:=by
     ext w
     simp_rw [L8 (B4 (Qq h1 _) (G8 _)),
      integral_mul_const,integral_sub_right_eq_self (Q4 ε) w,
      q05 h1,Lb]
    rw [hf];exact hc
 have hd:∀ᵐ z:Y ∂U6,‖Q8 ε u z‖ ^ 2≤ ∫ w:Y,Q4 ε (z - w)*‖u w‖ ^ 2:=by
  filter_upwards [h0.prod_right_ae] with z hz
  have h4:U8 (fun w=>Q4 ε (z - w)) U6 :=
   (Qz h1).comp_sub_left z
  have hb : ∫ w:Y,Q4 ε (z - w)=1:=by rw [integral_sub_left_eq_self (Q4 ε) U6 z,q05 h1]
  have h5:U8 (fun w=>Q4 ε (z - w)*‖u w‖) U6:=by
   refine (h4.add hz).mono'
    (((qq ε).continuous.comp (continuous_const.sub N2)).aestronglyMeasurable.mul
     h6.norm)
    (L0 fun w => ?_)
   rw [L8 (B4 (Qq h1 _) (B3 _))]
   have hi : ‖u w‖≤ 1+‖u w‖ ^ 2:=by nlinarith [B3 (u w)]
   calc Q4 ε (z - w)*‖u w‖
       ≤ Q4 ε (z - w)*(1+‖u w‖ ^ 2):=G6 hi (Qq h1 _)
     _=Q4 ε (z - w)+Q4 ε (z - w)*‖u w‖ ^ 2:=by ring
  have h9 : ‖Q8 ε u z‖≤ ∫ w:Y,Q4 ε (z - w)*‖u w‖ := by
   unfold Q8
   refine (M3 _).trans_eq ?_
   congr 1;ext w;rw [B1,L3,L8 (Qq h1 _)]
  have hh:(∫ w:Y,Q4 ε (z - w)*‖u w‖) ^ 2≤ ∫ w:Y,Q4 ε (z - w)*‖u w‖ ^ 2:=by
   set t:R0:=∫ w:Y,Q4 ε (z - w)*‖u w‖
   have ha:0≤ ∫ w:Y,Q4 ε (z - w)*(‖u w‖ - t) ^ 2 :=
    M1 fun w=>B4 (Qq h1 _) (G8 _)
   have he:(fun w=>Q4 ε (z - w)*(‖u w‖ - t) ^ 2) =
     fun w=>Q4 ε (z - w)*‖u w‖ ^ 2 - 2*t*(Q4 ε (z - w)*‖u w‖) +
      t ^ 2*Q4 ε (z - w):=by
    ext w;ring
   have hg:U8 (fun w=>Q4 ε (z - w)*‖u w‖ ^ 2 -
     2*t*(Q4 ε (z - w)*‖u w‖)) U6 :=
    hz.sub (h5.const_mul (2*t))
   rw [he,V6 hg (h4.const_mul (t ^ 2)),V7 hz (h5.const_mul (2*t)),
    V8,V8,hb] at ha
   dsimp only [t] at ha ⊢;nlinarith
  exact (pow_le_pow_left₀ (B3 _) h9 2).trans hh
 have h7:U9 (Q8 ε u) U6:=by
  have h8:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*u p.2)
    (volume.prod U6) :=
   (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
    (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul h6.comp_snd
  exact h8.integral_prod_right'
 have h2:U8 (fun z:Y=>∫ w:Y,Q4 ε (z - w)*‖u w‖ ^ 2) U6 :=
  h0.integral_prod_left
 have h3:U8 (fun z:Y=>‖Q8 ε u z‖ ^ 2) U6 :=
  h2.mono' (h7.norm.pow 2) (hd.mono fun z hz=>by
   rwa [L8 (G8 _)])
 refine ⟨h3,?_⟩
 calc ∫ z:Y,‖Q8 ε u z‖ ^ 2
     ≤ ∫ z:Y,∫ w:Y,Q4 ε (z - w)*‖u w‖ ^ 2:=integral_mono_ae h3 h2 hd
   _=∫ w:Y,∫ z:Y,Q4 ε (z - w)*‖u w‖ ^ 2:=integral_integral_swap h0
   _=∫ w:Y,‖u w‖ ^ 2:=by
       congr 1;ext w
       rw [integral_mul_const,integral_sub_right_eq_self (Q4 ε) w,
         q05 h1,Lb]
lemma q0k {K:Set Y} (hK:D3 K) {f:Y→ Y}
  (hf:M8 f K) : V0 f 2 (volume.restrict K):=by
 have h1:IsFiniteMeasure (volume.restrict K) :=
  ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
 obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hf
 have h0:V0 f ⊤ (volume.restrict K) :=
  memLp_top_of_bound (hf.aestronglyMeasurable hK.measurableSet) M
   (ae_restrict_of_forall_mem hK.measurableSet hM)
 exact h0.mono_exponent le_top
lemma q2r {u:Y→ Y} (hu:V0 u 2 U6) :
  Zm (fun n : ℕ => ∫ z:Y,‖Q8 (1 / ((n:R0)+1)) u z - u z‖ ^ 2) Zn (𝓝 0):=by
 have hG:U8 (fun w:Y=>‖u w‖ ^ 2) U6:=hu.integrable_norm_pow (by norm_num)
 rw [Metric.tendsto_atTop];intro η hη;set δ:R0:=L9 (η / 24)
 have hK:0 < δ := Real.sqrt_pos.mpr (by positivity)
 obtain ⟨g,h8,hk,h0,h7⟩ :=
  hu.exists_hasCompactSupport_eLpNorm_sub_le (p:=2) (by norm_num) (ENNReal.ofReal_pos.mpr hK).ne'
 have hg:U8 (fun w:Y=>‖u w - g w‖ ^ 2) U6 :=
  (hu.sub h7).integrable_norm_pow (by norm_num)
 have hE : ∫ w:Y,‖u w - g w‖ ^ 2≤ η / 24:=by
  have h1:(∫⁻ w:Y,‖u w - g w‖ₑ ^ (2:R0)) ^ (1 / (2:R0))≤ ENNReal.ofReal δ := by
   simpa [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num:(2:ENNReal)≠0) (by norm_num:(2:ENNReal)≠⊤)]
    using hk
  have h2:(∫⁻ w:Y,‖u w - g w‖ₑ ^ (2:R0))≤ ENNReal.ofReal (δ ^ 2):=by
   have hi:=ENNReal.rpow_le_rpow h1 (by positivity:(0:R0)≤ 2)
   rw [← ENNReal.rpow_mul] at hi;norm_num at hi;have hr:ENNReal.ofReal δ ^ (2 : ℕ)=ENNReal.ofReal (δ ^ 2):=(ENNReal.ofReal_pow hK.le 2).symm;rw [← hr]
   simpa [ENNReal.rpow_two] using hi
  have hx : ∫ w:Y,‖u w - g w‖ ^ 2=(∫⁻ w:Y,‖u w - g w‖ₑ ^ (2:R0)).toReal:=by
   rw [integral_eq_lintegral_of_nonneg_ae (L0 fun _=>G8 _)
    hg.aestronglyMeasurable]
   congr 1
   refine lintegral_congr fun w => ?_
   rw [ENNReal.rpow_two,ENNReal.ofReal_pow (B3 _),ofReal_norm]
  rw [hx]
  have hH:(∫⁻ w:Y,‖u w - g w‖ₑ ^ (2:R0)).toReal≤ (ENNReal.ofReal (δ ^ 2)).toReal :=
   ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  rw [ENNReal.toReal_ofReal (G8 δ),Z0 (by positivity:0≤ η / 24)] at hH
  exact hH
 obtain ⟨Rg,hI⟩:=h8.isCompact.isBounded.subset_closedBall (0:Y);set R1:R0:=max Rg 0+1
 have hU:0 < R1:=by dsimp only [R1];linarith [Ko Rg 0]
 have hM:0 < L7*R1 ^ 2:=by positivity
 set γ:R0:=L9 (η / (12*L7*R1 ^ 2))
 have hV:0 < γ := Real.sqrt_pos.mpr (by positivity)
 have ho:UniformContinuous g:=h8.uniformContinuous_of_continuous h0;rw [Metric.uniformContinuous_iff] at ho;obtain ⟨ρ,hC,hρ_uc⟩:=ho γ hV;obtain ⟨N,hN⟩:=exists_nat_gt (max (1 / ρ) 1)
 refine ⟨N,fun n hn => ?_⟩
 set ε:R0:=1 / ((n:R0)+1)
 have h5:0 < ε := by positivity
 have hQ:ε < 1:=by
  dsimp only [ε]
  rw [div_lt_one (by positivity)]
  have h1:(1:R0) < (N:R0):=Zg (Ko _ _) hN;have h2:(N:R0)≤ (n:R0):=Nat.cast_le.mpr hn;linarith
 have hh:ε < ρ := by
  dsimp only [ε]
  rw [Lm (by positivity)]
  have h1:1 / ρ < (N:R0):=Zg (Km _ _) hN;have h2:(N:R0)≤ (n:R0):=Nat.cast_le.mpr hn
  have h3:1 / ρ < (n:R0)+1:=by linarith
  have h4:=(Lm hC).mp h3;linarith
 have hb:∀ z:Y,‖Q8 ε g z - g z‖≤ γ := by
  intro z
  have hp : ∫ w:Y,(Q4 ε (z - w) : Y)=1:=by
   have h1:=Complex.ofRealCLM.integral_comp_comm ((Qz h5).comp_sub_left z)
   have h2 : ∫ w:Y,Q4 ε (z - w)=1:=by rw [integral_sub_left_eq_self (Q4 ε) U6 z,q05 h5]
   simpa [h2] using h1
  have hP:Q8 ε g z - g z=∫ w:Y,(Q4 ε (z - w) : Y)*(g w - g z):=by
   unfold Q8
   have h1:g z=∫ w:Y,(Q4 ε (z - w) : Y)*g z:=by rw [integral_mul_const,hp,Lb]
   conv_lhs=>rw [h1]
   have hW:U8 (fun w=>(Q4 ε (z - w) : Y)*g w) U6:=by
    obtain ⟨Mg,hB⟩:=h8.exists_bound_of_continuous h0
    exact (((Qz h5).comp_sub_left z).mul_const (max Mg 0)).mono'
     ((Complex.continuous_ofReal.comp ((qq ε).continuous.comp
      (continuous_const.sub N2))).mul h0).aestronglyMeasurable
     (L0 fun w=>by
      rw [B1,L3,L8 (Qq h5 _)]
      exact G6 ((hB w).trans (Km Mg 0)) (Qq h5 _))
   have hT:U8 (fun w=>(Q4 ε (z - w) : Y)*g z) U6 :=
    ((Complex.ofRealCLM.integrable_comp ((Qz h5).comp_sub_left z))).mul_const (g z)
   rw [← V7 hW hT];congr 1;ext w;ring
  rw [hP]
  calc ‖∫ w:Y,(Q4 ε (z - w) : Y)*(g w - g z)‖
      ≤ ∫ w:Y,‖(Q4 ε (z - w) : Y)*(g w - g z)‖ := M3 _
    _≤ ∫ w:Y,Q4 ε (z - w) * γ := by
        refine V9 ?_ (((Qz h5).comp_sub_left z).mul_const γ) fun w => ?_
        · obtain ⟨Mg,hB⟩:=h8.exists_bound_of_continuous h0
          exact (((Qz h5).comp_sub_left z).mul_const (max Mg 0+‖g z‖)).mono'
            (((Complex.continuous_ofReal.comp ((qq ε).continuous.comp
              (continuous_const.sub N2))).mul (h0.sub N1)).norm).aestronglyMeasurable
            (L0 fun w'=>by
              rw [L8 (B3 _),B1,L3,
                L8 (Qq h5 _)]
              exact G6
                ((Ku (g w') (g z)).trans (add_le_add ((hB w').trans (Km Mg 0)) Zf))
                (Qq h5 _))
        · by_cases hdist : ‖z - w‖ < ε
          · rw [B1,L3,L8 (Qq h5 _)]
            have hd:dist w z < ρ := by rw [dist_comm,B0];exact lt_trans hdist hh
            exact G6 (by simpa [B0] using (hρ_uc hd).le)
              (Qq h5 _)
          · rw [not_lt] at hdist
            rw [Qj h5 hdist];simp
    _ = γ := by
        rw [integral_mul_const,integral_sub_left_eq_self (Q4 ε) U6 z,
          q05 h5,Lb]
 have hc:∀ z:Y,z∉K0 (0:Y) R1→ Q8 ε g z - g z=0:=by
  intro z hz;rw [K2,D9,not_lt] at hz
  have hX:g z=0:=by
   by_contra hne
   have hm:=hI (subset_tsupport g hne);rw [K3,D9] at hm;dsimp only [R1] at hz;linarith [Km Rg 0]
  have hY:Q8 ε g z=0:=by
   unfold Q8
   refine integral_eq_zero_of_ae (L0 fun w => ?_)
   change (Q4 ε (z - w) : Y)*g w=0
   by_cases hgw:g w=0
   · simp [hgw]
   · have hm:=hI (subset_tsupport g hgw)
     rw [K3,D9] at hm
     have hZ:ε≤ ‖z - w‖ := by have ha:=norm_sub_norm_le z w;dsimp only [R1] at hz;linarith [Km Rg 0]
     rw [Qj h5 hZ];simp
  rw [hY,hX,Lf]
 have hl : ∫ z:Y,‖Q8 ε g z - g z‖ ^ 2≤ η / 12:=by
  have hO : ∫ z:Y,‖Q8 ε g z - g z‖ ^ 2 =
    ∫ z in K0 (0:Y) R1,‖Q8 ε g z - g z‖ ^ 2:=by
   symm
   exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by simp [hc z hz]
  rw [hO]
  have hf:=(q0w h5 h0.aestronglyMeasurable
   (h7.integrable_norm_pow (by norm_num))).1
  have hs:U8 (fun z=>‖Q8 ε g z - g z‖ ^ 2) U6:=by
   refine (hf.add (h7.integrable_norm_pow (by norm_num))).const_mul 2 |>.mono'
    ?_ (L0 fun z => ?_)
   · have h9:U9 (Q8 ε g) U6:=by
      have hm:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*g p.2)
        (volume.prod U6) :=
       (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul h0.aestronglyMeasurable.comp_snd
      exact hm.integral_prod_right'
     exact ((h9.sub h0.aestronglyMeasurable).norm).pow 2
   · rw [L8 (G8 _)]
     have ha:=Ku (Q8 ε g z) (g z)
     have h1 : ‖Q8 ε g z - g z‖ ^ 2≤ (‖Q8 ε g z‖ + ‖g z‖) ^ 2 :=
      pow_le_pow_left₀ (B3 _) ha 2
     change ‖Q8 ε g z - g z‖ ^ 2≤ 2*(‖Q8 ε g z‖ ^ 2+‖g z‖ ^ 2);nlinarith [G8 (‖Q8 ε g z‖ - ‖g z‖)]
  have hJ : ∫ z in K0 (0:Y) R1,‖Q8 ε g z - g z‖ ^ 2 ≤
    ∫ _ in K0 (0:Y) R1,γ ^ 2:=by
   refine V2 hs.integrableOn (integrableOn_const measure_ball_lt_top.ne)
    D2 fun z _=>pow_le_pow_left₀ (B3 _) (hb z) 2
  rw [setIntegral_const,B6,q0p 0 hU.le,
   Z0 (by positivity:0≤ η / (12*L7*R1 ^ 2))] at hJ
  refine hJ.trans_eq ?_
  field_simp [hM.ne']
 have hq:∀ z,Q8 ε u z - Q8 ε g z=Q8 ε (fun w=>u w - g w) z:=by
  intro z;unfold Q8
  have hD:∀{v:Y→ Y},V0 v 2 U6 →
    U8 (fun w=>(Q4 ε (z - w) : Y)*v w) U6:=by
   intro v hv;have hC:U8 (fun w=>Q4 ε (z - w)) U6:=(Qz h5).comp_sub_left z
   have hS:U8 (fun w=>‖v w‖ ^ 2) U6:=hv.integrable_norm_pow (by norm_num)
   obtain ⟨Mρ,hMρ⟩:=(q14 h5).exists_bound_of_continuous (qq ε).continuous
   refine (hC.add (hS.const_mul (max Mρ 0))).mono'
    ((Complex.continuous_ofReal.comp ((qq ε).continuous.comp
     (continuous_const.sub N2))).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (L0 fun w => ?_)
   rw [B1,L3,L8 (Qq h5 _)]
   have hA : ‖v w‖≤ 1+‖v w‖ ^ 2:=by nlinarith [B3 (v w)]
   have hy:Q4 ε (z - w)*‖v w‖≤ Q4 ε (z - w)*(1+‖v w‖ ^ 2) :=
    G6 hA (Qq h5 _)
   have v0:Q4 ε (z - w)*‖v w‖ ^ 2≤ max Mρ 0*‖v w‖ ^ 2 :=
    G7
     ((le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hMρ (z - w))).trans (Km Mρ 0))
     (G8 _)
   change Q4 ε (z - w)*‖v w‖≤ Q4 ε (z - w)+max Mρ 0*‖v w‖ ^ 2;linarith
  rw [← V7 (hD hu) (hD h7)];congr 1;ext w;ring
 have h1:=q0w h5 (show U9 (fun w=>u w - g w) U6 from (hu.sub h7).aestronglyMeasurable) hg
 have h2:=q0w h5 h0.aestronglyMeasurable
  (h7.integrable_norm_pow (by norm_num))
 have h3:=q0w h5 hu.aestronglyMeasurable hG
 have h6:U8 (fun z=>‖Q8 ε g z - g z‖ ^ 2) U6:=by
  have h9:U9 (Q8 ε g) U6:=by
   have hm:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*g p.2)
     (volume.prod U6) :=
    (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
     (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul h0.aestronglyMeasurable.comp_snd
   exact hm.integral_prod_right'
  exact ((h2.1.add (h7.integrable_norm_pow (by norm_num))).const_mul 2).mono'
   (((h9.sub h0.aestronglyMeasurable).norm).pow 2)
   (L0 fun z=>by
    rw [L8 (G8 _)];have ha:=Ku (Q8 ε g z) (g z);have hA:=pow_le_pow_left₀ (B3 _) ha 2;change ‖Q8 ε g z - g z‖ ^ 2≤ 2*(‖Q8 ε g z‖ ^ 2+‖g z‖ ^ 2)
    nlinarith [G8 (‖Q8 ε g z‖ - ‖g z‖)])
 have he:U8 (fun z=>‖Q8 ε u z - u z‖ ^ 2) U6:=by
  have h9:U9 (Q8 ε u) U6:=by
   have hm:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*u p.2)
     (volume.prod U6) :=
    (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
     (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd
   exact hm.integral_prod_right'
  exact ((h3.1.add hG).const_mul 2).mono'
   (((h9.sub hu.aestronglyMeasurable).norm).pow 2)
   (L0 fun z=>by
    rw [L8 (G8 _)];have ha:=Ku (Q8 ε u z) (u z);have hA:=pow_le_pow_left₀ (B3 _) ha 2;change ‖Q8 ε u z - u z‖ ^ 2≤ 2*(‖Q8 ε u z‖ ^ 2+‖u z‖ ^ 2)
    nlinarith [G8 (‖Q8 ε u z‖ - ‖u z‖)])
 have hF:∀ z:Y,‖Q8 ε u z - u z‖ ^ 2 ≤
   3*(‖Q8 ε (fun w=>u w - g w) z‖ ^ 2+‖Q8 ε g z - g z‖ ^ 2+‖u z - g z‖ ^ 2):=by
  intro z
  have hR:Q8 ε u z - u z =
    Q8 ε (fun w=>u w - g w) z+(Q8 ε g z - g z)+(g z - u z):=by
   rw [← hq z];ring
  have hy : ‖Q8 ε u z - u z‖ ≤
    ‖Q8 ε (fun w=>u w - g w) z‖ + ‖Q8 ε g z - g z‖ + ‖u z - g z‖ := by
   rw [hR]
   calc ‖Q8 ε (fun w=>u w - g w) z+(Q8 ε g z - g z)+(g z - u z)‖
       ≤ ‖Q8 ε (fun w=>u w - g w) z+(Q8 ε g z - g z)‖ + ‖g z - u z‖ := Kb _ _
     _≤ ‖Q8 ε (fun w=>u w - g w) z‖ + ‖Q8 ε g z - g z‖ + ‖u z - g z‖ := by rw [norm_sub_rev];linarith [Kb (Q8 ε (fun w=>u w - g w) z) (Q8 ε g z - g z)]
  set a:=‖Q8 ε (fun w=>u w - g w) z‖;set b:=‖Q8 ε g z - g z‖;set c:=‖u z - g z‖
  have hL:(a+b+c) ^ 2≤ 3*(a ^ 2+b ^ 2+c ^ 2):=by nlinarith [G8 (a - b),G8 (b - c),G8 (c - a)]
  exact (pow_le_pow_left₀ (B3 _) hy 2).trans hL
 rw [Lw,Lg,Kf (M1 fun _=>G8 _)]
 have hj:U8 (fun z=>3*(‖Q8 ε (fun w=>u w - g w) z‖ ^ 2 +
   ‖Q8 ε g z - g z‖ ^ 2+‖u z - g z‖ ^ 2)) U6 :=
  ((h1.1.add h6).add hg).const_mul 3
 have ht:U8 (fun z=>‖Q8 ε (fun w=>u w - g w) z‖ ^ 2 +
   ‖Q8 ε g z - g z‖ ^ 2) U6:=h1.1.add h6
 have hw:=V9 he hj hF;rw [V8,V6 ht hg,V6 h1.1 h6] at hw;linarith [h1.2,hl,hE]
lemma q3m {U:Set Y} {c:Y} {r δ:R0}
  (hB:0 < δ) (hy:K1 c (r+2 * δ)⊆U)
  {u:Y→ Y} (ha:V0 u 2 (volume.restrict (K1 c (r+2 * δ))))
  (ht:∀ φ:Y→ Y,N8 R0 ∞ φ→ G0 φ→ B8 φ⊆U →
   ∫ z:Y,u z*dbar φ z=0) :
  ∃ h:Y→ Y,N4 Y h (K0 c r) ∧
   ∀ᵐ z ∂(volume.restrict (K0 c r)),u z=h z:=by
 let K:Set Y:=K1 c (r+2 * δ);let u0:Y→ Y:=K.indicator u
 have h5:V0 u0 2 U6:=by rw [memLp_indicator_iff_restrict measurableSet_closedBall];exact ha
 have h8:U8 u0 U6:=by
  rw [M4 measurableSet_closedBall]
  have hF:IsFiniteMeasure (volume.restrict K) :=
   ⟨by rw [Measure.restrict_apply_univ];exact (D0 _ _).measure_lt_top⟩
  exact ha.integrable one_le_two
 have h3:∀ ε:R0,0 < ε→ ε < δ →
   N4 Y (Q8 ε u0) (K0 c (r + δ)):=by
  intro ε hb hf z hz;apply DifferentiableAt.differentiableWithinAt;rw [q04];have ⟨hdiff,hdbar⟩:=q21 hb h8 z
  refine ⟨hdiff,?_⟩
  rw [hdbar];let φ:Y→ Y:=fun w'=>(Q4 ε (z - w') : Y)
  have hs:N8 R0 ∞ φ :=
   Complex.ofRealCLM.contDiff.comp ((qq ε).comp (contDiff_const.sub contDiff_id))
  have h4:B8 φ⊆K1 z ε := by
   refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
   by_contra h9
   rw [K3,dist_comm,B0,not_le] at h9
   exact hw (by simp [φ,Qj hb h9.le])
  have h6:K1 z ε⊆K:=by
   intro w hw;rw [K3,B0] at hw ⊢;rw [K2,B0] at hz
   calc ‖w - c‖ = ‖(w - z)+(z - c)‖ := by ring_nf
     _≤ ‖w - z‖ + ‖z - c‖ := Kb _ _
     _≤ ε + (r + δ):=by linarith
     _≤ r+2 * δ := by linarith
  have hd:G0 φ :=
   Ln (D0 z ε)
    (fun w hw=>h4 (subset_tsupport _ hw))
  have hr:B8 φ⊆U:=h4.trans (h6.trans hy)
  have h7:(fun w=>u0 w*dbar φ w)=fun w=>u w*dbar φ w:=by
   ext w
   by_cases hw:w∈K
   · simp [u0,W5 hw]
   · have h9:w∉B8 φ := fun h=>hw (h6 (h4 h))
     have hD:φ =ᶠ[𝓝 w] fun _=>0:=by
      filter_upwards [(Ki φ).isOpen_compl.mem_nhds h9] with ξ hξ
      exact B7 hξ
     rw [qg hD,Qn,Ld,Ld]
  change - ∫ w:Y,u0 w*dbar φ w=0;rw [h7,ht φ hs hd hr,neg_zero]
 have hk:∀ ε₁ ε₂ : R0,0 < ε₁→ ε₁ < δ→ 0 < ε₂→ ε₂ < δ →
   ∀ z∈K0 c r,Q8 ε₁ u0 z=Q8 ε₂ u0 z:=by
  intro ε₁ ε₂ hε₁ hε₁δ hε₂ hε₂δ z hz
  have hi : ‖z - c‖ + ε₁ < r + δ := by rw [K2,B0] at hz;linarith
  have hh : ‖z - c‖ + ε₂ < r + δ := by rw [K2,B0] at hz;linarith
  calc Q8 ε₁ u0 z
      = Q8 ε₂ (Q8 ε₁ u0) z :=
        (q22 (h3 ε₁ hε₁ hε₁δ) hε₂ hh).symm
    _=Q8 ε₁ (Q8 ε₂ u0) z:=q4i hε₂ hε₁ h8 z
    _=Q8 ε₂ u0 z :=
        q22 (h3 ε₂ hε₂ hε₂δ) hε₁ hi
 let h:Y→ Y:=Q8 (δ / 2) u0
 have hg:N4 Y h (K0 c r) :=
  (h3 (δ / 2) (by positivity) (by linarith)).mono (K7 (by linarith))
 refine ⟨h,hg,?_⟩
 have hc:K0 c r⊆K :=
  Metric.ball_subset_closedBall.trans (K8 (by linarith))
 have hl:U7 (fun z=>‖h z - u z‖ ^ 2) (K0 c r) U6:=by
  have hv:M8 h (K1 c r) :=
   (h3 (δ / 2) (by positivity) (by linarith)).continuousOn.mono
    (K5 (by linarith))
  have ho:V0 h 2 (volume.restrict (K0 c r)) :=
   (q0k (D0 c r) hv).mono_measure
    (Measure.restrict_mono K4 Zf)
  have hA:V0 u 2 (volume.restrict (K0 c r)) :=
   ha.mono_measure (Measure.restrict_mono hc Zf)
  exact (ho.sub hA).integrable_norm_pow (by norm_num)
 have hu : ∫ z in K0 c r,‖h z - u z‖ ^ 2=0:=by
  apply Lh _ (M1 fun _=>G8 _);have hq:=q2r h5
  have hj:∀ᶠ n : ℕ in Zn,
    ∫ z in K0 c r,‖h z - u z‖ ^ 2 ≤
     ∫ z:Y,‖Q8 (1 / ((n:R0)+1)) u0 z - u0 z‖ ^ 2:=by
   obtain ⟨N,hN⟩:=exists_nat_gt (1 / δ)
   refine Filter.eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
   set ε:R0:=1 / ((n:R0)+1)
   have hb:0 < ε := by positivity
   have hf:ε < δ := by
    dsimp only [ε]
    rw [Lm (by positivity)]
    have h1:1 / δ < (n:R0)+1:=by
     have:(N:R0)≤ (n:R0):=Nat.cast_le.mpr hn
     linarith
    have:=(Lm hB).mp h1
    linarith
   have h7 : ∫ z in K0 c r,‖h z - u z‖ ^ 2 =
     ∫ z in K0 c r,‖Q8 ε u0 z - u0 z‖ ^ 2:=by
    refine V1 D2 fun z hz => ?_
    dsimp only [h]
    rw [hk (δ / 2) ε (by positivity) (by linarith) hb hf z hz]
    simp [u0,W5 (hc hz)]
   rw [h7]
   have he:U8 (fun z:Y=>‖Q8 ε u0 z - u0 z‖ ^ 2) U6:=by
    have h2:=h5.integrable_norm_pow (by norm_num)
    have hE:=q0w hb h5.aestronglyMeasurable h2
    have hm:U9 (Q8 ε u0) U6:=by
     have hp:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*u0 p.2)
       (volume.prod U6) :=
      (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
       (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul
       h5.aestronglyMeasurable.comp_snd
     exact hp.integral_prod_right'
    exact ((hE.1.add h2).const_mul 2).mono' (((hm.sub h5.aestronglyMeasurable).norm).pow 2)
     (L0 fun z=>by
      rw [L8 (G8 _)];have hx:=Ku (Q8 ε u0 z) (u0 z);have hG:=pow_le_pow_left₀ (B3 _) hx 2;change ‖Q8 ε u0 z - u0 z‖ ^ 2≤ 2*(‖Q8 ε u0 z‖ ^ 2+‖u0 z‖ ^ 2)
      nlinarith [G8 (‖Q8 ε u0 z‖ - ‖u0 z‖)])
   exact setIntegral_le_integral he (L0 fun _=>G8 _)
  exact ge_of_tendsto hq hj
 have hC:∀ᵐ z ∂(volume.restrict (K0 c r)),‖h z - u z‖ ^ 2=0 :=
  (M5 (fun _=>G8 _) hl).mp hu
 refine hC.mono fun z hz => ?_
 have h0 : ‖h z - u z‖ = 0:=sq_eq_zero_iff.mp hz;exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
lemma q03 {V:Set Y} (hV:D4 V) {f g:Y→ Y}
  (hf:M8 f V) (hg:M8 g V)
  (h6:∀ᵐ z ∂(volume.restrict V),f z=g z) :
  Set.EqOn f g V:=by
 intro z hz
 by_contra hne
 have h1:D4 {w∈V | f w≠g w}:=by
  have h2:M8 (fun w=>f w - g w) V:=hf.sub hg
  have h3:D4 (V∩(fun w=>f w - g w) ⁻¹' {0}ᶜ) :=
   h2.isOpen_inter_preimage hV isClosed_singleton.isOpen_compl
  convert h3 using 1
  ext w;simp [sub_eq_zero]
 have h5:z∈{w∈V | f w≠g w}:=⟨hz,hne⟩;have h4:0 < U6 {w∈V | f w≠g w}:=h1.measure_pos U6 ⟨z,h5⟩
 have h0:volume.restrict V {w∈V | f w≠g w}=0:=by
  refine measure_mono_null (fun w hw=>hw.2) ?_
  change volume.restrict V {w | f w≠g w}=0
  rwa [← ae_iff]
 rw [Measure.restrict_apply h1.measurableSet,Set.inter_eq_left.mpr (fun _ hw=>hw.1)] at h0;exact h4.ne' h0
theorem q47 {U:Set Y} (hU:D4 U) {u:Y→ Y}
  (h7:∀ K:Set Y,D3 K→ K⊆U→ V0 u 2 (volume.restrict K))
  (ha:∀ φ:Y→ Y,N8 R0 ∞ φ→ G0 φ→ B8 φ⊆U →
   ∫ z:Y,u z*dbar φ z=0) :
  ∃ h:Y→ Y,N4 Y h U∧∀ᵐ z ∂(volume.restrict U),u z=h z:=by
 let ℬ : Set (Set Y):={B | ∃(c:Y) (r:R0),0 < r∧K1 c (3*r)⊆U∧B=K0 c r}
 have hℬ_open:∀ B∈ℬ,D4 B:=by rintro _ ⟨c,r,_,_,rfl⟩;exact K6
 have hℬ_cov:U = ⋃₀ ℬ := by
  ext z;constructor
  · intro hz
    obtain ⟨ε,hε,hεU⟩:=Metric.isOpen_iff.mp hU z hz
    refine Set.mem_sUnion.mpr ⟨K0 z (ε / 4),⟨z,ε / 4,by positivity,?_,rfl⟩,
     K9 (by positivity)⟩
    exact (K5 (by linarith)).trans hεU
  · rintro ⟨_,⟨c,r,hr,h8,rfl⟩,hz⟩
    exact h8 (Metric.ball_subset_closedBall.trans (K8 (by linarith)) hz)
 obtain ⟨𝒞,h𝒞_cnt,h𝒞_sub,h𝒞_cov⟩:=TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open;rw [← hℬ_cov] at h𝒞_cov
 have hd:∀ B : 𝒞,∃ h:Y→ Y,N4 Y h B.1 ∧
   ∀ᵐ z ∂(volume.restrict B.1),u z=h z:=by
  rintro ⟨B,hB⟩;obtain ⟨c,r,hr,h8,rfl⟩:=h𝒞_sub hB
  have h3:r+2*r=3*r:=by ring
  exact q3m hr (by rwa [h3])
   (h7 _ (D0 _ _) (by rwa [h3])) ha
 choose h_loc hh_diff hh_ae using hd
 have h6:∀(B₁ B₂ : 𝒞) (z:Y),z∈B₁.1→ z∈B₂.1→ h_loc B₁ z=h_loc B₂ z:=by
  intro B₁ B₂ z hz₁ hz₂;have hh:D4 B₁.1:=hℬ_open B₁.1 (h𝒞_sub B₁.2);have hi:D4 B₂.1:=hℬ_open B₂.1 (h𝒞_sub B₂.2)
  have he:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),u w=h_loc B₁ w :=
   V4 W3 (hh_ae B₁)
  have hf:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),u w=h_loc B₂ w :=
   V4 W4 (hh_ae B₂)
  have h9:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),h_loc B₁ w=h_loc B₂ w :=
   (he.and hf).mono fun w ⟨h1,h2⟩=>h1.symm.trans h2
  exact q03 (hh.inter hi)
   ((hh_diff B₁).continuousOn.mono W3)
   ((hh_diff B₂).continuousOn.mono W4) h9 ⟨hz₁,hz₂⟩
 let h:Y→ Y:=fun z =>
  @dite _ (∃ B : 𝒞,z∈B.1) (T7 _)
   (fun h0=>h_loc (T8 h0) z) (fun _=>0)
 have h5:∀(B : 𝒞),Set.EqOn h (h_loc B) B.1:=by intro B z hz;have h0:∃ B' : 𝒞,z∈B'.1:=⟨B,hz⟩;dsimp only [h];rw [Kp h0];exact h6 (T8 h0) B z (T9 h0) hz
 refine ⟨h,?_,?_⟩
 · intro z hz
   rw [← h𝒞_cov] at hz;obtain ⟨B,hB,hb⟩:=Set.mem_sUnion.mp hz;have hc:D4 B:=hℬ_open B (h𝒞_sub hB)
   have h4:N3 Y h z:=by
    have hk:h =ᶠ[𝓝 z] h_loc ⟨B,hB⟩ :=
     Filter.eventually_of_mem (hc.mem_nhds hb) fun w hw=>h5 ⟨B,hB⟩ hw
    exact hk.differentiableAt_iff.mpr ((hh_diff ⟨B,hB⟩).differentiableAt (hc.mem_nhds hb))
   exact h4.differentiableWithinAt
 · rw [← h𝒞_cov,Set.sUnion_eq_iUnion]
   have hm:Countable 𝒞 := h𝒞_cnt.to_subtype;rw [ae_restrict_iUnion_iff];intro B
   have hg:∀ᵐ z ∂(volume.restrict B.1),z∈B.1 :=
    V5 (hℬ_open B.1 (h𝒞_sub B.2)).measurableSet
   exact ((hh_ae B).and hg).mono fun z ⟨hl,hj⟩=>hl.trans (h5 B hj).symm
theorem q3x {U:Set Y} (hU:D4 U) {u f:Y→ Y}
  (hg:∀ K:Set Y,D3 K→ K⊆U→ V0 u 2 (volume.restrict K))
  (hf:N6 R0 ∞ f U)
  (hE:∀ φ:Y→ Y,N8 R0 ∞ φ→ G0 φ→ B8 φ⊆U →
   - ∫ z:Y,u z*dbar φ z=∫ z:Y,f z * φ z) :
  ∃ v:Y→ Y,N6 R0 ∞ v U∧(∀ z∈U,dbar v z=f z) ∧
   ∀ᵐ z ∂(volume.restrict U),u z=v z:=by
 let ℬ : Set (Set Y):={B | ∃(c:Y) (r:R0),0 < r∧K1 c (3*r)⊆U∧B=K0 c r}
 have hℬ_open:∀ B∈ℬ,D4 B:=by rintro _ ⟨c,r,_,_,rfl⟩;exact K6
 have hℬ_cov:U = ⋃₀ ℬ := by
  ext z;constructor
  · intro hz
    obtain ⟨ε,hε,hεU⟩:=Metric.isOpen_iff.mp hU z hz
    refine Set.mem_sUnion.mpr ⟨K0 z (ε / 4),⟨z,ε / 4,by positivity,?_,rfl⟩,
     K9 (by positivity)⟩
    exact (K5 (by linarith)).trans hεU
  · rintro ⟨_,⟨c,r,hr,h8,rfl⟩,hz⟩
    exact h8 (Metric.ball_subset_closedBall.trans (K8 (by linarith)) hz)
 obtain ⟨𝒞,h𝒞_cnt,h𝒞_sub,h𝒞_cov⟩:=TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open;rw [← hℬ_cov] at h𝒞_cov
 have hN:∀ B : 𝒞,∃ v:Y→ Y,N6 R0 ∞ v B.1∧(∀ z∈B.1,dbar v z=f z) ∧
   ∀ᵐ z ∂(volume.restrict B.1),u z=v z:=by
  rintro ⟨B,hB⟩;obtain ⟨c,r,hr,h8,rfl⟩:=h𝒞_sub hB
  let χ:ContDiffBump c :=
   { rIn:=r,rOut:=2*r,rIn_pos:=hr,rIn_lt_rOut:=by linarith }
  let g:Y→ Y:=fun z=>(χ z:Y)*f z
  have hG:B8 (fun z=>(χ z:Y))⊆K1 c (2*r):=by
   refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
   by_contra hnot
   have h0:χ z=0 := χ.zero_of_le_dist (by
    rw [K3,not_le] at hnot;exact hnot.le)
   exact hz (by simp [h0])
  have hp:N8 R0 ∞ g:=by
   rw [contDiff_iff_contDiffAt];intro z
   by_cases hz:z∈K0 c (3*r)
   · have hs:U∈𝓝 z:=hU.mem_nhds (h8 (K4 hz))
     exact (Complex.ofRealCLM.contDiff.comp (χ.contDiff (n := ⊤))).contDiffAt.mul
      (hf.contDiffAt hs)
   · have hh:D4 (K1 c (2*r))ᶜ := Metric.isClosed_closedBall.isOpen_compl
     have hv:z∈(K1 c (2*r))ᶜ := by rw [Lo,K3,not_le];rw [K2,not_lt] at hz;linarith
     have h6:g =ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [hh.mem_nhds hv] with w hw
      have h0:χ w=0 := χ.zero_of_le_dist (by
       rw [Lo,K3,not_le] at hw;exact hw.le)
      simp [g,h0]
     exact contDiffAt_const.congr_of_eventuallyEq h6
  set R₀ : R0:=‖c‖ + 2*r
  have hX:0≤ R₀ := by positivity
  have hu:∀ w:Y,R₀≤ ‖w‖→ g w=0:=by
   intro w hw
   have hd:2*r≤ dist w c:=by rw [B0];have v4:=norm_sub_norm_le w c;dsimp only [R₀] at hw;linarith
   simp [g,χ.zero_of_le_dist hd]
  set R:R0:=2*‖c‖ + 4*r+1
  have hR:0≤ R:=by positivity
  let v0:Y→ Y:=qw R g;have h5:N8 R0 ∞ v0:=q20 hR hp
  have h7:∀ z∈K0 c r,dbar v0 z=f z:=by
   intro z hz
   have v1 : ‖z‖ + R₀ < R:=by
    have h1 : ‖z - c‖ < r:=by simpa [K2,B0] using hz
    have h2 : ‖z‖≤ ‖z - c‖ + ‖c‖ := by simpa using Kb (z - c) c
    dsimp only [R₀,R];linarith
   have hd:=q29 (hp.of_le (WithTop.coe_le_coe.mpr le_top)) hX hu v1;have hM:χ z=1 := χ.one_of_mem_closedBall (K4 hz)
   simpa [v0,g,hM] using hd
  have hb:∀ φ:Y→ Y,N8 R0 ∞ φ→ G0 φ →
    B8 φ⊆K0 c r→ ∫ z:Y,(u z - v0 z)*dbar φ z=0:=by
   intro φ hφ_cd hφ_supp hφ_sub
   have ho:B8 φ⊆U :=
    hφ_sub.trans (Metric.ball_subset_closedBall.trans
     ((K8 (by linarith)).trans h8))
   have hk:N8 R0 1 φ := hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top);have hH:N8 R0 1 v0:=h5.of_le (WithTop.coe_le_coe.mpr le_top)
   have hL : ∫ z:Y,v0 z*dbar φ z = - ∫ z:Y,dbar v0 z * φ z:=by
    have h:=q0o hH hk (Or.inr hφ_supp)
    linear_combination h
   have hj:(fun z=>dbar v0 z * φ z)=fun z=>f z * φ z:=by
    ext z
    by_cases hz:z∈K0 c r
    · rw [h7 z hz]
    · have h0:φ z=0:=B7 (fun hm=>hz (hφ_sub hm))
      simp [h0]
   have h3:M9 (dbar φ):=by
    unfold dbar
    exact continuous_const.mul
     (((T6 R0 Y (1:Y)).continuous.comp (hk.continuous_fderiv one_ne_zero)).add
      (continuous_const.mul ((T6 R0 Y L1).continuous.comp
       (hk.continuous_fderiv one_ne_zero))))
   have h4:G0 (dbar φ) :=
    Ln hφ_supp.isCompact fun z hz=>by
     by_contra hnot
     have h6:φ =ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [(Ki φ).isOpen_compl.mem_nhds hnot] with w hw
      exact B7 hw
     exact hz (by rw [qg h6,Qn])
   have hO:U8 (fun z=>u z*dbar φ z) U6:=by
    have v2:V0 u 2 (volume.restrict (B8 φ)):=hg _ hφ_supp.isCompact ho
    have v5:IsFiniteMeasure (volume.restrict (B8 φ)) :=
     ⟨by rw [Measure.restrict_apply_univ];exact hφ_supp.isCompact.measure_lt_top⟩
    have hF:U7 u (B8 φ) U6:=v2.integrable one_le_two;obtain ⟨Mφ,hMφ⟩:=h4.exists_bound_of_continuous h3
    have hQ:(fun z=>u z*dbar φ z)=(B8 φ).indicator (fun z=>u z*dbar φ z):=by
     ext z
     by_cases hz:z∈B8 φ
     · simp [W5 hz]
     · have h6:φ =ᶠ[𝓝 z] fun _=>0:=by
        filter_upwards [(Ki φ).isOpen_compl.mem_nhds hz] with w hw
        exact B7 hw
       simp [W6 hz,qg h6,Qn]
    rw [hQ,M4 (Ki φ).measurableSet]
    exact (hF.norm.const_mul (max Mφ 0)).mono'
     (hF.aestronglyMeasurable.mul h3.aestronglyMeasurable)
     (L0 fun z=>by
      rw [B1,Ks]
      exact G7 ((hMφ z).trans (Km Mφ 0)) (B3 _))
   have hy:U8 (fun z=>v0 z*dbar φ z) U6 :=
    (h5.continuous.mul h3).integrable_of_hasCompactSupport h4.mul_left
   have ht:(fun z=>(u z - v0 z)*dbar φ z) =
     fun z=>u z*dbar φ z - v0 z*dbar φ z:=by ext z;ring
   rw [ht,V7 hO hy,hL,hj];have hw:=hE φ hφ_cd hφ_supp ho
   linear_combination -hw
  have h9:∀ K:Set Y,D3 K→ K⊆K0 c r →
    V0 (fun z=>u z - v0 z) 2 (volume.restrict K):=by
   intro K hK hV
   have hZ:K⊆U:=hV.trans (Metric.ball_subset_closedBall.trans
    ((K8 (by linarith)).trans h8))
   exact (hg K hK hZ).sub (q0k hK h5.continuous.continuousOn)
  obtain ⟨h,ha,hC⟩:=q47 K6 h9 hb;let v:Y→ Y:=fun z=>v0 z+h z
  have hD:N6 R0 ∞ h (K0 c r) :=
   ((ha.analyticOnNhd K6).contDiffOn (n := ∞)
    Metric.isOpen_ball.uniqueDiffOn).restrict_scalars R0
  refine ⟨v,h5.contDiffOn.add hD,fun z hz => ?_,?_⟩
  · have hx:N3 R0 v0 z:=(h5.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero z
    have hn:N3 Y h z:=ha.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    rw [q44 hx (hn.restrictScalars R0),h7 z hz,
     qy hn,La]
  · exact hC.mono fun z hz=>by dsimp only [v];linear_combination hz
 choose v_loc hv_cd hv_dbar hv_ae using hN
 have hq:∀(B₁ B₂ : 𝒞) (z:Y),z∈B₁.1→ z∈B₂.1→ v_loc B₁ z=v_loc B₂ z:=by
  intro B₁ B₂ z hz₁ hz₂;have hS:D4 B₁.1:=hℬ_open B₁.1 (h𝒞_sub B₁.2);have hT:D4 B₂.1:=hℬ_open B₂.1 (h𝒞_sub B₂.2)
  have hP:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),u w=v_loc B₁ w :=
   V4 W3 (hv_ae B₁)
  have hI:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),u w=v_loc B₂ w :=
   V4 W4 (hv_ae B₂)
  have hA:∀ᵐ w ∂(volume.restrict (B₁.1∩B₂.1)),v_loc B₁ w=v_loc B₂ w :=
   (hP.and hI).mono fun w ⟨h1,h2⟩=>h1.symm.trans h2
  exact q03 (hS.inter hT)
   ((hv_cd B₁).continuousOn.mono W3)
   ((hv_cd B₂).continuousOn.mono W4) hA ⟨hz₁,hz₂⟩
 let v:Y→ Y:=fun z =>
  @dite _ (∃ B : 𝒞,z∈B.1) (T7 _)
   (fun he=>v_loc (T8 he) z) (fun _=>0)
 have hc:∀(B : 𝒞),Set.EqOn v (v_loc B) B.1:=by intro B z hz;have he:∃ B' : 𝒞,z∈B'.1:=⟨B,hz⟩;dsimp only [v];rw [Kp he];exact hq (T8 he) B z (T9 he) hz
 refine ⟨v,?_,?_,?_⟩
 · intro z hz
   rw [← h𝒞_cov] at hz;obtain ⟨B,hB,hi⟩:=Set.mem_sUnion.mp hz;have hl:D4 B:=hℬ_open B (h𝒞_sub hB)
   have h6:v =ᶠ[𝓝 z] v_loc ⟨B,hB⟩ :=
    Filter.eventually_of_mem (hl.mem_nhds hi) fun w hw=>hc ⟨B,hB⟩ hw
   exact ((hv_cd ⟨B,hB⟩).contDiffAt (hl.mem_nhds hi)).congr_of_eventuallyEq h6 |>.contDiffWithinAt
 · intro z hz
   rw [← h𝒞_cov] at hz;obtain ⟨B,hB,hi⟩:=Set.mem_sUnion.mp hz;have hl:D4 B:=hℬ_open B (h𝒞_sub hB)
   have h6:v =ᶠ[𝓝 z] v_loc ⟨B,hB⟩ :=
    Filter.eventually_of_mem (hl.mem_nhds hi) fun w hw=>hc ⟨B,hB⟩ hw
   rw [qg h6];exact hv_dbar ⟨B,hB⟩ z hi
 · rw [← h𝒞_cov,Set.sUnion_eq_iUnion]
   have v3:Countable 𝒞 := h𝒞_cnt.to_subtype;rw [ae_restrict_iUnion_iff];intro B
   have hJ:∀ᵐ z ∂(volume.restrict B.1),z∈B.1 :=
    V5 (hℬ_open B.1 (h𝒞_sub B.2)).measurableSet
   exact ((hv_ae B).and hJ).mono fun z ⟨hW,hY⟩=>hW.trans (hc B hY).symm
end MO259966.WeylLemma
end
end S3
section S4
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.WeylMontel MO259966.WeylLemma
namespace MO259966.RiemannAtlas
section Topology
lemma q0j {X:Type} [G1 X] [G2 Y X] :
  LocallyCompactSpace X :=
 ChartedSpace.locallyCompactSpace Y X
lemma Qm {X:Type} [G1 X] [G2 Y X] :
  LocallyConnectedSpace X :=
 ChartedSpace.locallyConnectedSpace Y X
lemma q42 {X:Type} [G1 X] [G2 Y X] :
  LocallyPathConnectedSpace X :=
 ChartedSpace.locallyPathConnectedSpace Y X
lemma q32 {X:Type} [G1 X] [G3 X]
  [G2 Y X] : SigmaCompactSpace X:=by
 have:LocallyCompactSpace X:=q0j
 infer_instance
lemma q3q {X:Type} [G1 X] [T2Space X] [G2 Y X] :
  RegularSpace X:=by
 have:LocallyCompactSpace X:=q0j
 infer_instance
lemma q39 {X:Type} [G1 X] [T2Space X] [G4 X]
  (h4 : ¬ D3 (W8:Set X))
  {U:Set X} (h5:D4 U) (h1:D3 U) (h3:U.Nonempty) : False:=by
 have h0:IsClopen U:=⟨h1.isClosed,h5⟩;have h2:U=W8:=h0.eq_univ h3;rw [h2] at h1;exact h4 h1
lemma q0h {X:Type} [G1 X] {F:Set X} {x:X}
  (hx:x∈F) :
  B9 (D8 F x)∩F=D8 F x:=by
 apply Set.Subset.antisymm
 · have h0:IsPreconnected (B9 (D8 F x)∩F) :=
    isPreconnected_connectedComponentIn.subset_closure
     (Set.subset_inter Kg (connectedComponentIn_subset F x)) W3
   exact h0.subset_connectedComponentIn ⟨Kg (mem_connectedComponentIn hx),hx⟩
    W4
 · exact Set.subset_inter Kg (connectedComponentIn_subset F x)
lemma q1a {X:Type} [G1 X] [T2Space X]
  [G4 X] [G2 Y X] (h7 : ¬ D3 (W8:Set X))
  {W W':Set X} (h6:D4 W') (h4:B9 W⊆W') (h9:D3 (B9 W))
  {x:X} (hx:x∈W') :
  ∃ y∈D8 W' x,y∉B9 W:=by
 have hb:LocallyConnectedSpace X:=Qm
 by_contra hall
 push Not at hall
 let C:Set X:=D8 W' x;have h8:D4 C:=h6.connectedComponentIn;have h5:C.Nonempty:=⟨x,mem_connectedComponentIn hx⟩;have h1:C⊆B9 W:=fun y hy=>hall y hy;have h2:B9 C⊆B9 W:=closure_minimal h1 Kh
 have h0:D7 C:=by rw [← closure_subset_iff_isClosed];have h3:=q0h hx;have ha:B9 C∩W'=B9 C:=Set.inter_eq_left.mpr (h2.trans h4);rw [← ha];exact h3.subset
 exact q39 h7 h8 (h9.of_isClosed_subset h0 h1) h5
def Qu {X:Type} [G1 X] (K:Set X) : Set X :=
 K∪{x∈Kᶜ | D3 (B9 (D8 Kᶜ x))}
lemma q17 {X:Type} [G1 X] (K:Set X) : K⊆Qu K :=
 Set.subset_union_left
lemma q0s {X:Type} [G1 X] (K:Set X) (x:X) :
  x∈(Qu K)ᶜ↔x∈Kᶜ∧¬ D3 (B9 (D8 Kᶜ x)):=by
 simp only [Qu,Lo,Set.mem_union,Set.mem_ofPred_eq,not_or,not_and]
 tauto
lemma q2s {X:Type} [G1 X] [G2 Y X]
  {K:Set X} (hK:D7 K) : D7 (Qu K):=by
 have h1:LocallyConnectedSpace X:=Qm;rw [← isOpen_compl_iff];rw [isOpen_iff_forall_mem_open];intro x hx;rw [q0s] at hx
 refine ⟨D8 Kᶜ x,?_,hK.isOpen_compl.connectedComponentIn,
  mem_connectedComponentIn hx.1⟩
 intro y hy;rw [q0s];have h0:D8 Kᶜ x=D8 Kᶜ y:=connectedComponentIn_eq hy;exact ⟨connectedComponentIn_subset Kᶜ x hy,h0 ▸ hx.2⟩
lemma q0u {X:Type} [G1 X] [T2Space X] [G4 X]
  [G2 Y X] {K:Set X} (hK:D3 K) (hE:K.Nonempty) :
  D3 (Qu K):=by
 have hP:LocallyCompactSpace X:=q0j;have hR:LocallyConnectedSpace X:=Qm;have hQ:RegularSpace X:=q3q;obtain ⟨U,hf,hq,_,hB⟩:=exists_open_between_and_isCompact_closure hK D6 (Lq K)
 have h0:frontier U=B9 U \ U:=by rw [frontier,hf.interior_eq]
 have h4:∀ x∈Kᶜ,D8 Kᶜ x⊆U ∨
   ∃ y∈frontier U,y∈D8 Kᶜ x:=by
  intro x hx;let C:Set X:=D8 Kᶜ x
  by_cases hsub:C⊆U
  · exact Or.inl hsub
  · right
    by_contra hno
    push Not at hno
    have he:C⊆U∪(B9 U)ᶜ := by
     intro z hz
     by_cases hg:z∈U
     · exact Or.inl hg
     · right
       intro h7;exact hno z (h0 ▸ ⟨h7,hg⟩) hz
    have hH:IsPreconnected C:=isPreconnected_connectedComponentIn
    have hj:(C∩(B9 U)ᶜ).Nonempty:=by
     obtain ⟨z,hA,hn⟩:=Set.not_subset.mp hsub
     refine ⟨z,hA,?_⟩
     intro h7;exact hno z (h0 ▸ ⟨h7,hn⟩) hA
    have h5:C⊆(B9 U)ᶜ := by
     intro z hz
     by_contra h7
     have hg:z∈U:=by
      rcases he hz with h1 | h2
      · exact h1
      · exact False.elim (h7 h2)
     have hF:=hH U (B9 U)ᶜ hf isClosed_closure.isOpen_compl he ⟨z,hz,hg⟩ hj;obtain ⟨w,_,hJ,hr⟩:=hF;exact hr (Kg hJ)
    have ht:B9 C⊆Kᶜ := by have h1:C⊆Uᶜ := h5.trans (Set.compl_subset_compl.mpr Kg);exact (closure_minimal h1 hf.isClosed_compl).trans (Set.compl_subset_compl.mpr hq)
    have h8:D7 C:=by rw [← closure_subset_iff_isClosed];have hm:=q0h hx;have hd:B9 C∩Kᶜ = B9 C:=Set.inter_eq_left.mpr ht;rw [← hd];exact hm.subset
    have hN:D4 C:=hK.isClosed.isOpen_compl.connectedComponentIn;have hh:IsClopen C:=⟨h8,hN⟩;have hw:C=W8:=hh.eq_univ ⟨x,mem_connectedComponentIn hx⟩;obtain ⟨k,hk⟩:=hE
    have hu:k∈C:=by rw [hw];trivial
    exact connectedComponentIn_subset Kᶜ x hu hk
 have hi:frontier U⊆Kᶜ := fun y hy hk=>(h0 ▸ hy).2 (hq hk)
 have hb:D3 (frontier U):=by rw [h0];exact hB.of_isClosed_subset (isClosed_closure.inter hf.isClosed_compl) W3
 obtain ⟨F,hO,hl,ho⟩:=hb.elim_finite_subcover_image
  (c:=fun y=>D8 Kᶜ y)
  (fun y _=>hK.isClosed.isOpen_compl.connectedComponentIn)
  (fun y hy=>Set.mem_biUnion hy (mem_connectedComponentIn (hi hy)))
 let F_comp:Set X:={y∈F | D3 (B9 (D8 Kᶜ y))};have h3:F_comp.Finite:=hl.subset (fun _ hy=>hy.1);let Big:Set X:=B9 U∪⋃ y∈F_comp,B9 (D8 Kᶜ y)
 have h6:D3 Big :=
  hB.union (h3.isCompact_biUnion fun _ hy=>hy.2)
 have ha:Qu K⊆Big:=by
  intro x hx
  rcases hx with hL | ⟨h9,hp⟩
  · exact Or.inl (Kg (hq hL))
  · rcases h4 x h9 with hv | ⟨y,hI,hM⟩
    · exact Or.inl (Kg (hv (mem_connectedComponentIn h9)))
    · obtain ⟨y0,hD,hs⟩:=Set.mem_iUnion₂.mp (ho hI)
      have hC:D8 Kᶜ x=D8 Kᶜ y:=connectedComponentIn_eq hM;have hG:D8 Kᶜ y0=D8 Kᶜ y:=connectedComponentIn_eq hs;have hd:D8 Kᶜ y0=D8 Kᶜ x:=hG.trans hC.symm;have hc:y0∈F_comp:=⟨hD,hd.symm ▸ hp⟩
      refine Or.inr (Set.mem_biUnion hc ?_)
      rw [hd];exact Kg (mem_connectedComponentIn h9)
 exact h6.of_isClosed_subset (q2s hK.isClosed) ha
lemma q0z {X:Type} [G1 X] {K:Set X} {x:X}
  (hx:x∈(Qu K)ᶜ) :
  D8 (Qu K)ᶜ x=D8 Kᶜ x ∧
  ¬ D3 (B9 (D8 (Qu K)ᶜ x)):=by
 have h0:=(q0s K x).mp hx
 have h2:D8 Kᶜ x⊆(Qu K)ᶜ := by intro y hy;rw [q0s];exact ⟨connectedComponentIn_subset Kᶜ x hy,connectedComponentIn_eq hy ▸ h0.2⟩
 have h1:D8 (Qu K)ᶜ x=D8 Kᶜ x:=by
  apply Set.Subset.antisymm
  · exact connectedComponentIn_mono x (Set.compl_subset_compl.mpr (q17 K))
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
     (mem_connectedComponentIn h0.1) h2
 exact ⟨h1,h1 ▸ h0.2⟩
lemma q23 {X:Type} [G1 X] [T2Space X]
  [G2 Y X] {K W W':Set X} (hK:D3 K)
  (hh:D4 W') (hd:B9 W⊆W')
  (hj:D3 (B9 W)) {x:X} (hx:x∈W' \ Qu K) :
  ∃ y∈D8 (W' \ Qu K) x,y∉B9 W:=by
 have hk:LocallyConnectedSpace X:=Qm
 by_contra hall
 push Not at hall
 let H:Set X:=Qu K;let C:Set X:=D8 (W' \ H) x;have h4:D7 H:=q2s hK.isClosed;have hi:D4 C:=(hh.sdiff h4).connectedComponentIn;have hb:C⊆B9 W:=fun y hy=>hall y hy;have h6:B9 C⊆B9 W:=closure_minimal hb Kh
 have h8:C=D8 Hᶜ x:=by
  apply Set.Subset.antisymm
  · exact connectedComponentIn_mono x (Set.sdiff_subset_compl W' H)
  · have h3:B9 C∩Hᶜ = C:=by
     have h1:B9 C∩(W' \ H)=C:=q0h hx
     have h2:B9 C∩Hᶜ = B9 C∩(W' \ H):=by
      ext z;constructor
      · rintro ⟨h0,h9⟩;exact ⟨h0,hd (h6 h0),h9⟩
      · rintro ⟨h0,_,h9⟩;exact ⟨h0,h9⟩
     rw [h2,h1]
    have he:IsPreconnected (D8 Hᶜ x):=isPreconnected_connectedComponentIn;intro z hz
    by_contra hzC
    have hc:D8 Hᶜ x⊆C∪(B9 C)ᶜ := by
     intro w hw
     by_cases h7:w∈C
     · exact Or.inl h7
     · right;intro hf
       exact h7 (h3 ▸ ⟨hf,connectedComponentIn_subset Hᶜ x hw⟩)
    have hg:=he C (B9 C)ᶜ hi isClosed_closure.isOpen_compl hc
     ⟨x,mem_connectedComponentIn hx.2,mem_connectedComponentIn hx⟩
     ⟨z,hz,fun h0=>hzC (h3 ▸ ⟨h0,connectedComponentIn_subset Hᶜ x hz⟩)⟩
    obtain ⟨w,_,h7,ha⟩:=hg;exact ha (Kg h7)
 have h5:D3 (B9 (D8 Hᶜ x)):=by rw [← h8];exact hj.of_isClosed_subset Kh h6
 exact (q0z hx.2).2 h5
structure RE (X : Type) [G1 X] [T2Space X] [G3 X]
    [G4 X] [G2 Y X] where
  K : ℕ→ Set X
  compact:∀ n,D3 (K n)
  nonempty:∀ n,(K n).Nonempty
  runge:∀ n,Qu (K n)=K n
  subset_interior_succ:∀ n,K n⊆interior (K (n+1))
  iUnion_eq : ⋃ n,K n=W8
lemma q3r {X:Type} [G1 X] (K:Set X) :
  Qu (Qu K)=Qu K:=by
 apply Set.Subset.antisymm
 · intro x hx
   by_contra hnot
   rcases hx with h0 | ⟨h0,h1⟩
   · exact hnot h0
   · exact (q0z h0).2 h1
 · exact q17 _
lemma q3g {X:Type} [G1 X] [T2Space X] [G3 X]
  [G4 X] [G2 Y X] : Nonempty (RE X):=by
 have ha:LocallyCompactSpace X:=q0j;have hb:SigmaCompactSpace X:=q32;let ce:CompactExhaustion X:=CompactExhaustion.choice X;obtain ⟨x0⟩ : Nonempty X:=inferInstance
 have h3:∀ S:Set X,D3 S→ ∃ m : ℕ,S⊆interior (ce m):=by
  intro S hS
  have h7:S⊆⋃ m : ℕ,interior (ce m):=by intro x _;obtain ⟨m,hm⟩:=Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Lr x);exact Set.mem_iUnion.mpr ⟨m+1,ce.subset_interior_succ m hm⟩
  obtain ⟨F,hF⟩:=hS.elim_finite_subcover (fun m=>interior (ce m))
   (fun _=>D5) h7
  let M : ℕ := F.sup id
  refine ⟨M,fun x hx => ?_⟩
  obtain ⟨m,h9,h8⟩:=Set.mem_iUnion₂.mp (hF hx);have h6:m≤ M:=Finset.le_sup (f:=id) h9;exact interior_mono (ce.subset h6) h8
 let h5 : ℕ→ ℕ := fun k =>
  max (k+1) (T8 (h3 (Qu (ce k∪{x0}))
   (q0u ((ce.isCompact k).union isCompact_singleton) ⟨x0,Or.inr rfl⟩)))
 let idx : ℕ→ ℕ := Nat.rec 0 (fun _ k=>h5 k);let K : ℕ→ Set X:=fun n=>Qu (ce (idx n)∪{x0})
 have h0:∀ n,D3 (ce (idx n)∪{x0}):=fun n =>
  (ce.isCompact (idx n)).union isCompact_singleton
 have h2:∀ n,(ce (idx n)∪{x0}).Nonempty:=fun _=>⟨x0,Or.inr rfl⟩
 have h4:∀ n,n≤ idx n:=by
  intro n;induction n with
  | zero=>exact Zf
  | succ n ih =>
   change n+1≤ max (idx n+1) _;exact le_trans (Nat.succ_le_succ ih) (Km _ _)
 refine ⟨{
  K:=K
  compact:=fun n=>q0u (h0 n) (h2 n)
  nonempty:=fun n=>(h2 n).mono (q17 _)
  runge:=fun n=>q3r _
  subset_interior_succ:=fun n=>by
   have h1:K n⊆interior (ce (T8 (h3 (K n)
     (q0u (h0 n) (h2 n))))) :=
    T9 (h3 (K n) (q0u (h0 n) (h2 n)))
   have h6:T8 (h3 (K n)
     (q0u (h0 n) (h2 n)))≤ idx (n+1) :=
    Ko _ _
   exact h1.trans (interior_mono ((ce.subset h6).trans
    (Set.subset_union_left.trans (q17 _))))
  iUnion_eq:=by ext x;simp only [Set.mem_iUnion,Lr,iff_true];obtain ⟨m,hm⟩:=Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Lr x);exact ⟨m,q17 _ (Or.inl (ce.subset (h4 m) hm))⟩
 }⟩
end Topology
structure DC (X : Type) [G1 X] [G2 Y X] where
  base:OpenPartialHomeomorph X Y
  hbase:base∈atlas Y X
  center:Y
  radius:R0
  hradius:0 < radius
  hball:K1 center radius⊆base.target
namespace DC
variable {X : Type} [G1 X] [G2 Y X]
def source (c:DC X) : Set X :=
 c.base.source∩c.base ⁻¹' K0 c.center c.radius
def sS (c:DC X) (ρ:R0) : Set X :=
 c.base.source∩c.base ⁻¹' K0 c.center (ρ * c.radius)
def cS (c:DC X) (ρ:R0) : Set X :=
 c.base.source∩c.base ⁻¹' K1 c.center (ρ * c.radius)
def tf (c:DC X) (x:X) : Y :=
 (c.base x - c.center) / (c.radius:Y)
def iv (c:DC X) (z:Y) : X :=
 c.base.symm (c.center+(c.radius:Y)*z)
lemma iO (c:DC X) : D4 c.source :=
 c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source K6
lemma iOs (c:DC X) (ρ:R0) : D4 (c.sS ρ) :=
 c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source K6
lemma tB (c:DC X) {x:X} (hx:x∈c.source) :
  c.tf x∈K0 (0:Y) 1:=by
 rw [K2,D9,tf,B2,L3,
  L8 c.hradius.le,div_lt_one c.hradius]
 simpa [source,K2,B0] using hx.2
lemma mS (c:DC X) {z:Y} (hz:z∈K0 (0:Y) 1) :
  c.iv z∈c.source:=by
 have h0:c.center+(c.radius:Y)*z∈K0 c.center c.radius:=by
  rw [K2,B0,add_sub_cancel_left,B1,L3,
   L8 c.hradius.le]
  have h2 : ‖z‖ < 1:=by simpa [K2,D9] using hz
  nlinarith [c.hradius]
 have h1:c.center+(c.radius:Y)*z∈c.base.target :=
  c.hball (K4 h0)
 refine ⟨c.base.map_target h1,?_⟩
 simp only [W2,iv,c.base.right_inv h1];exact h0
lemma left_inv (c:DC X) {x:X} (hx:x∈c.source) :
  c.iv (c.tf x)=x:=by
 unfold iv tf;have hr:(c.radius:Y)≠0:=Complex.ofReal_ne_zero.mpr c.hradius.ne'
 have h1:c.center+(c.radius:Y)*((c.base x - c.center) / (c.radius:Y))=c.base x:=by field_simp [hr];ring
 rw [h1];exact c.base.left_inv hx.1
lemma right_inv (c:DC X) {z:Y} (hz:z∈K0 (0:Y) 1) :
  c.tf (c.iv z)=z:=by
 have h0:c.center+(c.radius:Y)*z∈K0 c.center c.radius:=by
  rw [K2,B0,add_sub_cancel_left,B1,L3,
   L8 c.hradius.le]
  have h2 : ‖z‖ < 1:=by simpa [K2,D9] using hz
  nlinarith [c.hradius]
 have h1:c.center+(c.radius:Y)*z∈c.base.target :=
  c.hball (K4 h0)
 unfold tf iv;rw [c.base.right_inv h1];have hr:(c.radius:Y)≠0:=Complex.ofReal_ne_zero.mpr c.hradius.ne';field_simp [hr];ring
lemma continuousOn_toFun (c:DC X) : M8 c.tf c.source:=by unfold tf;exact ((c.base.continuousOn_toFun.mono W3).sub continuousOn_const).div_const _
lemma continuousOn_invFun (c:DC X) : M8 c.iv (K1 (0:Y) 1):=by
 unfold iv
 refine c.base.continuousOn_invFun.comp
  (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun z hz => ?_
 apply c.hball
 rw [K3,B0,add_sub_cancel_left,B1,L3,
  L8 c.hradius.le]
 have h0 : ‖z‖≤ 1:=by simpa [K3,D9] using hz
 nlinarith [c.hradius]
lemma iCc [T2Space X] (c:DC X) : D3 (B9 c.source):=by
 have hK:D3 (c.iv '' K1 (0:Y) 1) :=
  (D0 (0:Y) 1).image_of_continuousOn c.continuousOn_invFun
 have h0:c.source⊆c.iv '' K1 (0:Y) 1:=fun x hx =>
  ⟨c.tf x,K4 (c.tB hx),c.left_inv hx⟩
 exact hK.of_isClosed_subset Kh (closure_minimal h0 hK.isClosed)
lemma iCs (c:DC X) {ρ:R0} (h3:ρ≤ 1) :
  D3 (c.cS ρ):=by
 have h4:c.cS ρ = c.iv '' K1 (0:Y) ρ := by
  ext x;constructor
  · intro hx
    refine ⟨c.tf x,?_,?_⟩
    · rw [K3,D9,tf,B2,L3,
       L8 c.hradius.le,Ll c.hradius]
      simpa [cS,K3,B0] using hx.2
    · unfold iv tf
      have hr:(c.radius:Y)≠0:=Complex.ofReal_ne_zero.mpr c.hradius.ne'
      have h1:c.center+(c.radius:Y)*((c.base x - c.center) / (c.radius:Y))=c.base x:=by field_simp [hr];ring
      rw [h1];exact c.base.left_inv hx.1
  · rintro ⟨z,hz,rfl⟩
    have h5 : ‖z‖≤ ρ := by simpa [K3,D9] using hz
    have h2:c.center+(c.radius:Y)*z∈K1 c.center (ρ * c.radius):=by
     rw [K3,B0,add_sub_cancel_left,B1,L3,
      L8 c.hradius.le]
     nlinarith [c.hradius]
    have h0:c.center+(c.radius:Y)*z∈c.base.target :=
     c.hball (K8 (by nlinarith [c.hradius]) h2)
    refine ⟨c.base.map_target h0,?_⟩
    simp only [W2,iv,c.base.right_inv h0];exact h2
 rw [h4]
 exact (D0 (0:Y) ρ).image_of_continuousOn
  (c.continuousOn_invFun.mono (K8 h3))
lemma tI (c:DC X) {U:Set X} (h1:D4 U) :
  D4 (c.tf '' (U∩c.source)):=by
 have h2:c.tf '' (U∩c.source)=K0 (0:Y) 1∩c.iv ⁻¹' U:=by
  ext z;constructor
  · rintro ⟨x,⟨h4,h0⟩,rfl⟩
    exact ⟨c.tB h0,by simp [W2,c.left_inv h0,h4]⟩
  · rintro ⟨hz,h3⟩
    exact ⟨c.iv z,⟨h3,c.mS hz⟩,c.right_inv hz⟩
 rw [h2]
 exact (c.continuousOn_invFun.mono K4).isOpen_inter_preimage
  K6 h1
lemma tBi (c:DC X) {ρ:R0} {x:X} (hx:x∈c.source) :
  c.tf x∈K0 (0:Y) ρ↔x∈c.sS ρ := by
 rw [K2,D9,tf,B2,L3,
  L8 c.hradius.le,Lm c.hradius]
 simp only [sS,Set.mem_inter_iff,W2,K2,B0,
  hx.1,true_and]
def q4o (c:DC X) (ρ:R0) (h0:0 < ρ) (h1:ρ≤ 1) : DC X where
 base:=c.base
 hbase:=c.hbase
 center:=c.center
 radius := ρ * c.radius
 hradius:=mul_pos h0 c.hradius
 hball:=(K8 (by nlinarith [c.hradius])).trans c.hball
lemma q0t [T2Space X] {x:X} {O:Set X} (h9:D4 O) (h8:x∈O) :
  ∃ c:DC X,x∈c.source∧c.tf x=0∧B9 c.source⊆O:=by
 let e:=chartAt Y x;have h0:x∈e.source:=mem_chart_source Y x;have h3:e∈atlas Y X:=chart_mem_atlas Y x
 have h6:D4 (e.target∩e.symm ⁻¹' O) :=
  e.continuousOn_invFun.isOpen_inter_preimage e.open_target h9
 have h2:e x∈e.target∩e.symm ⁻¹' O :=
  ⟨e.map_source h0,by simp [W2,e.left_inv h0,h8]⟩
 obtain ⟨r,ha,h4⟩:=Metric.isOpen_iff.mp h6 (e x) h2
 have h1:K1 (e x) (r / 2)⊆e.target∩e.symm ⁻¹' O :=
  (K5 (by linarith)).trans h4
 let c:DC X :=
  { base:=e,hbase:=h3,center:=e x,radius:=r / 2,
    hradius:=by positivity,hball:=h1.trans W3 }
 refine ⟨c,⟨h0,?_⟩,by simp [tf,c],?_⟩
 · change e x∈K0 (e x) (r / 2)
   exact K9 (by positivity)
 have hK:D3 (c.iv '' K1 (0:Y) 1) :=
  (D0 (0:Y) 1).image_of_continuousOn c.continuousOn_invFun
 have h5:c.source⊆c.iv '' K1 (0:Y) 1:=fun y hy =>
  ⟨c.tf y,K4 (c.tB hy),c.left_inv hy⟩
 refine (closure_minimal h5 hK.isClosed).trans ?_
 rintro _ ⟨z,hz,rfl⟩
 have hb : ‖z‖≤ 1:=by simpa [K3,D9] using hz
 have h7:e x+((r / 2:R0) : Y)*z∈K1 (e x) (r / 2):=by
  rw [K3,B0,add_sub_cancel_left,B1,L3,
   L8 (by positivity)]
  nlinarith
 exact (h1 h7).2
def Qc (c1 c2:DC X) : Set Y :=
 c1.tf '' (c2.source∩c1.source)
def q1 (c1 c2:DC X) (z:Y) : Y :=
 c2.tf (c1.iv z)
lemma Q5 (c1 c2:DC X) : D4 (Qc c1 c2) :=
 c1.tI c2.iO
lemma q7 (c1 c2:DC X) {x:X} (h1:x∈c1.source) (h0:x∈c2.source) :
  c1.tf x∈Qc c1 c2 :=
 ⟨x,⟨h0,h1⟩,rfl⟩
lemma q8 (c1 c2:DC X) {x:X} (h0:x∈c1.source) :
  q1 c1 c2 (c1.tf x)=c2.tf x:=by
 simp [q1,c1.left_inv h0]
lemma q49 (c1 c2:DC X) :
  Set.MapsTo (q1 c1 c2) (Qc c1 c2) (Qc c2 c1):=by
 rintro _ ⟨x,⟨h1,h0⟩,rfl⟩;rw [q8 c1 c2 h0];exact ⟨x,⟨h0,h1⟩,rfl⟩
lemma q0i (c1 c2:DC X) {z:Y} (hz:z∈Qc c1 c2) :
  q1 c2 c1 (q1 c1 c2 z)=z:=by
 rcases hz with ⟨x,⟨h0,h1⟩,rfl⟩
 rw [q8 c1 c2 h1,q8 c2 c1 h0]
lemma q3 [G5 𝓘(Y,Y) ω X] (c1 c2:DC X) :
  N4 Y (q1 c1 c2) (Qc c1 c2):=by
 have h4:=HasGroupoid.compatible (G:=contDiffGroupoid ω 𝓘(Y,Y)) c1.hbase c2.hbase
 have h8:N6 Y ω (c2.base ∘ c1.base.symm) (c1.base.symm.trans c2.base).source:=by simpa [contDiffPregroupoid,Function.comp_def] using h4.1
 intro z hz
 rcases hz with ⟨x,⟨h9,h6⟩,rfl⟩
 have h1:c1.center+(c1.radius:Y)*c1.tf x=c1.base x:=by unfold tf;have hr:(c1.radius:Y)≠0:=Complex.ofReal_ne_zero.mpr c1.hradius.ne';field_simp [hr];ring
 have h3:c1.base x∈(c1.base.symm.trans c2.base).source:=by
  simp only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
   Set.mem_inter_iff,W2,c1.base.left_inv h6.1]
  exact ⟨c1.base.map_source h6.1,h9.1⟩
 have h0:N3 Y (c2.base ∘ c1.base.symm) (c1.base x) :=
  (h8.contDiffAt ((c1.base.symm.trans c2.base).open_source.mem_nhds h3)).differentiableAt (by simp)
 have h7:N3 Y (fun w:Y=>c1.center+(c1.radius:Y)*w) (c1.tf x) :=
  (N5 _).add ((N5 _).mul differentiableAt_id)
 have h2:N3 Y (fun w:Y=>c2.base (c1.base.symm (c1.center+(c1.radius:Y)*w)))
   (c1.tf x):=by
  rw [← h1] at h0;exact DifferentiableAt.comp (g:=c2.base ∘ c1.base.symm) (c1.tf x) h0 h7
 have h5:N3 Y (q1 c1 c2) (c1.tf x):=by unfold q1 tf iv;exact (h2.sub (N5 _)).div_const _
 exact h5.differentiableWithinAt
lemma Qx [G5 𝓘(Y,Y) ω X] (c1 c2 c3:DC X) {x:X}
  (h0:x∈c1.source) (h1:x∈c2.source) (h3:x∈c3.source) :
  deriv (q1 c1 c3) (c1.tf x) =
   deriv (q1 c2 c3) (c2.tf x)*deriv (q1 c1 c2) (c1.tf x):=by
 have h5:N3 Y (q1 c1 c2) (c1.tf x) :=
  (q3 c1 c2).differentiableAt
   ((Q5 c1 c2).mem_nhds (q7 c1 c2 h0 h1))
 have h9:N3 Y (q1 c2 c3) (c2.tf x) :=
  (q3 c2 c3).differentiableAt
   ((Q5 c2 c3).mem_nhds (q7 c2 c3 h1 h3))
 have h8:(q1 c2 c3 ∘ q1 c1 c2) =ᶠ[𝓝 (c1.tf x)] q1 c1 c3:=by
  have hO:D4 (c1.tf '' ((c2.source∩c3.source)∩c1.source)) :=
   c1.tI (c2.iO.inter c3.iO)
  have h6:c1.tf x∈c1.tf '' ((c2.source∩c3.source)∩c1.source) :=
   ⟨x,⟨⟨h1,h3⟩,h0⟩,rfl⟩
  filter_upwards [hO.mem_nhds h6] with z hz
  rcases hz with ⟨y,⟨⟨h7,_⟩,h4⟩,rfl⟩
  simp only [Ky,q8 c1 c2 h4,q8 c2 c3 h7,q8 c1 c3 h4]
 have h2:=deriv_comp (c1.tf x) (by rwa [q8 c1 c2 h0]) h5
 rw [h8.deriv_eq,q8 c1 c2 h0] at h2;exact h2
lemma q1n [G5 𝓘(Y,Y) ω X] (c:DC X) {x:X} (hx:x∈c.source) :
  deriv (q1 c c) (c.tf x)=1:=by
 have h0:q1 c c =ᶠ[𝓝 (c.tf x)] id:=by
  filter_upwards [Metric.isOpen_ball.mem_nhds (c.tB hx)] with z hz
  exact c.right_inv hz
 rw [h0.deriv_eq,deriv_id']
lemma qp [G5 𝓘(Y,Y) ω X] (c1 c2:DC X) {x:X}
  (h2:x∈c1.source) (h3:x∈c2.source) :
  deriv (q1 c1 c2) (c1.tf x)≠0:=by
 have h1:=Qx c1 c2 c1 h2 h3 h2;rw [q1n c1 h2] at h1;intro h0;rw [h0,Ld] at h1;exact one_ne_zero h1
lemma qr [G5 𝓘(Y,Y) ω X] {E:Type*} [NormedAddCommGroup E]
  [NormedSpace R0 E] (c1 c2:DC X) {U:Set X} (hd:D4 U) (f:Y→ E) :
  ∫ w in c2.tf '' ((U∩c1.source)∩c2.source),f w =
   ∫ z in c1.tf '' ((U∩c2.source)∩c1.source),
    ‖deriv (q1 c1 c2) z‖ ^ 2•f (q1 c1 c2 z):=by
 let S1:Set Y:=c1.tf '' ((U∩c2.source)∩c1.source);have h0:D4 S1:=c1.tI (hd.inter c2.iO)
 have hc:q1 c1 c2 '' S1=c2.tf '' ((U∩c1.source)∩c2.source):=by
  ext w;constructor
  · rintro ⟨_,⟨x,⟨⟨h6,h4⟩,h3⟩,rfl⟩,rfl⟩
    exact ⟨x,⟨⟨h6,h3⟩,h4⟩,(q8 c1 c2 h3).symm⟩
  · rintro ⟨x,⟨⟨h6,h3⟩,h4⟩,rfl⟩
    exact ⟨c1.tf x,⟨x,⟨⟨h6,h4⟩,h3⟩,rfl⟩,q8 c1 c2 h3⟩
 have h7:Set.InjOn (q1 c1 c2) S1:=by rintro z1 ⟨x1,⟨⟨_,h9⟩,h8⟩,rfl⟩ z2 ⟨x2,⟨⟨_,ha⟩,hb⟩,rfl⟩ he;have h1:=q0i c1 c2 (q7 c1 c2 h8 h9);have h2:=q0i c1 c2 (q7 c1 c2 hb ha);rw [← h1,he,h2]
 have h5:∀ z∈S1,N3 Y (q1 c1 c2) z:=by
  rintro z ⟨x,⟨⟨_,h4⟩,h3⟩,rfl⟩
  exact (q3 c1 c2).differentiableAt
   ((Q5 c1 c2).mem_nhds (q7 c1 c2 h3 h4))
 rw [← hc]
 rw [integral_image_eq_integral_abs_det_fderiv_smul U6 h0.measurableSet
  (fun z hz=>((h5 z hz).restrictScalars R0).hasFDerivAt.hasFDerivWithinAt) h7 f]
 refine V1 h0.measurableSet fun z hz => ?_
 rw [q09 (h5 z hz)]
end DC
structure HA (X : Type) [G1 X] [G2 Y X] [G5 𝓘(Y, Y) ω X] where
  ι:Type
  cI:Countable ι
  ch:ι→ DC X
  cover:∀ x:X,∃ i:ι,x∈(ch i).source
lemma q4g {X:Type} [G1 X] [T2Space X]
  [G3 X] [G2 Y X] [G5 𝓘(Y,Y) ω X]
  {α:Type*} (U:α→ Set X) (h5:∀ a,D4 (U a)) (h2:∀ x,∃ a,x∈U a) :
  ∃(A:HA X) (ref:A.ι→ α),∀ i,B9 (A.ch i).source⊆U (ref i):=by
 have h7:∀ x:X,∃(a:α) (c:DC X),x∈c.source∧B9 c.source⊆U a:=by intro x;obtain ⟨a,h6⟩:=h2 x;obtain ⟨c,hx,_,h3⟩:=DC.q0t (h5 a) h6;exact ⟨a,c,hx,h3⟩
 choose a_of c_of hc_mem hc_sub using h7
 let ℬ : Set (Set X):=Set.range fun x:X=>(c_of x).source
 have hℬ_open:∀ B∈ℬ,D4 B:=by rintro _ ⟨x,rfl⟩;exact (c_of x).iO
 obtain ⟨𝒞,h𝒞_cnt,h𝒞_sub,h𝒞_cov⟩:=TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open;have h1:∀ B : 𝒞,∃ x:X,(c_of x).source=B.1:=fun B=>h𝒞_sub B.2
 choose x_of hx_of using h1
 have h0:∀ y:X,∃ B : 𝒞,y∈(c_of (x_of B)).source:=by intro y;have hy:y∈⋃₀ ℬ := Set.mem_sUnion.mpr ⟨(c_of y).source,⟨y,rfl⟩,hc_mem y⟩;rw [← h𝒞_cov] at hy;obtain ⟨B,hB,h4⟩:=Set.mem_sUnion.mp hy;exact ⟨⟨B,hB⟩,(hx_of ⟨B,hB⟩).symm ▸ h4⟩
 exact ⟨{
  ι := 𝒞
  cI:=h𝒞_cnt.to_subtype
  ch:=fun B=>c_of (x_of B)
  cover:=h0
 },fun B=>a_of (x_of B),fun B=>hc_sub (x_of B)⟩
def qz {X:Type} [G1 X] [G2 Y X] {E:Type*} [Zero E]
  (c:DC X) (f:X→ E) (z:Y) : E :=
 @dite _ (z∈K0 (0:Y) 1) (T7 _)
  (fun _=>f (c.iv z)) (fun _=>0)
structure FC {X : Type} [G1 X] [G2 Y X]
    [G5 𝓘(Y,Y) ω X] (A:HA X) (K:Set X) where
  N : ℕ
  i:Fin N→ A.ι
  f:Fin N→ DC X
  sb:∀ k,(f k).source⊆(A.ch (i k)).source
  sH:K⊆⋃ k:Fin N,(f k).sS (1 / 2)
  p0:Fin N→ X→ R0
  pn:∀ k x,0≤ p0 k x
  pz:∀ k x,x∉(f k).cS (3 / 4)→ p0 k x=0
  pC:∀ k (i:A.ι),N6 R0 ∞ (fun z=>p0 k ((A.ch i).iv z))
    (K0 (0:Y) 1)
  pS:∀ k,N8 R0 ∞ (qz (f k) (p0 k))
  ps:∃ O:Set X,D4 O∧K⊆O∧∀ x∈O,∑ k:Fin N,p0 k x=1
lemma q24 {X:Type} [G1 X] [T2Space X]
  [G2 Y X] [G5 𝓘(Y,Y) ω X] (A:HA X)
  {K:Set X} (hK:D3 K) :
  Nonempty (FC A K):=by
 have hU:∀ x:X,∃(i:A.ι) (c:DC X),
   x∈c.sS (1 / 2)∧B9 c.source⊆(A.ch i).source:=by
  intro x;obtain ⟨i,hq⟩:=A.cover x;obtain ⟨c,hM,hS,hp⟩:=DC.q0t (A.ch i).iO hq
  refine ⟨i,c,?_,hp⟩
  rw [← c.tBi hM,hS]
  exact K9 (by norm_num)
 choose i_of c_of hc_half hc_cl using hU
 obtain ⟨F,hA⟩:=hK.elim_finite_subcover (fun x:X=>(c_of x).sS (1 / 2))
  (fun x=>(c_of x).iOs (1 / 2))
  (fun x _=>Set.mem_iUnion.mpr ⟨x,hc_half x⟩)
 let N:=F.card;let hc:Fin N ≃ F:=(Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm;let idx:Fin N→ A.ι := fun k=>i_of (hc k).1;let sub:Fin N→ DC X:=fun k=>c_of (hc k).1
 let b:ContDiffBump (0:Y) :=
  { rIn:=1 / 2,rOut:=3 / 4,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let h0:Fin N→ X→ R0:=fun k x =>
  @dite _ (x∈(sub k).source) (T7 _)
   (fun _=>b ((sub k).tf x)) (fun _=>0)
 have h3:∀ k x,0≤ h0 k x:=fun k x=>by
  dsimp only [h0];split_ifs
  · exact b.nonneg
  · exact Zf
 have h8:∀ k x,x∉(sub k).cS (3 / 4)→ h0 k x=0:=by
  intro k x hx
  dsimp only [h0];split_ifs with ho
  · apply b.zero_of_le_dist
    rw [D9]
    by_contra hlt
    rw [not_le] at hlt;apply hx
    refine ⟨ho.1,?_⟩
    simp only [W2,K3,B0];have h1 : ‖(sub k).tf x‖ < 3 / 4:=hlt
    rw [DC.tf,B2,L3,L8 (sub k).hradius.le,
     Lm (sub k).hradius] at h1
    exact h1.le
  · rfl
 have h6:∀ k,qz (sub k) (h0 k)=(b:Y→ R0):=by
  intro k;ext z;dsimp only [qz,h0]
  split_ifs with hz hg
  · rw [(sub k).right_inv hz]
  · exact False.elim (hg ((sub k).mS hz))
  · symm;apply b.zero_of_le_dist
    rw [K2,D9,not_lt] at hz;change (3 / 4:R0)≤ dist z 0;rw [D9];linarith
 have h2:∀ k (i:A.ι),N6 R0 ∞ (fun z=>h0 k ((A.ch i).iv z))
   (K0 (0:Y) 1):=by
  intro k i z hz;have hx:=(A.ch i).mS hz
  by_cases hg:(A.ch i).iv z∈(sub k).source
  · have hn:z∈DC.Qc (A.ch i) (sub k) :=
     ⟨(A.ch i).iv z,⟨hg,hx⟩,(A.ch i).right_inv hz⟩
    have he:(fun w=>h0 k ((A.ch i).iv w)) =ᶠ[𝓝 z]
      fun w=>b (DC.q1 (A.ch i) (sub k) w):=by
     filter_upwards [(DC.Q5 (A.ch i) (sub k)).mem_nhds hn] with w hw
     rcases hw with ⟨y,⟨h7,hh⟩,rfl⟩
     rw [(A.ch i).left_inv hh];dsimp only [h0];rw [Kp h7,DC.q8 (A.ch i) (sub k) hh]
    have hl:N7 R0 ∞ (DC.q1 (A.ch i) (sub k)) z:=by
     have hG:=(DC.q3 (A.ch i) (sub k))
     have hJ:=(hG.analyticOnNhd (DC.Q5 _ _)).contDiffOn (n := ∞)
      (DC.Q5 _ _).uniqueDiffOn
     exact (hJ.restrict_scalars R0).contDiffAt ((DC.Q5 _ _).mem_nhds hn)
    exact ((b.contDiff (n := ⊤)).contDiffAt.comp z hl).congr_of_eventuallyEq he |>.contDiffWithinAt
  · have hf:D7 ((sub k).cS (3 / 4)) :=
     ((sub k).iCs (by norm_num)).isClosed
    have hs:(A.ch i).iv z∉(sub k).cS (3 / 4):=by
     intro hp;apply hg
     refine ⟨hp.1,?_⟩
     exact (K5 (by nlinarith [(sub k).hradius])) hp.2
    have hO:D4 (K0 (0:Y) 1∩(A.ch i).iv ⁻¹' ((sub k).cS (3 / 4))ᶜ) :=
     ((A.ch i).continuousOn_invFun.mono K4).isOpen_inter_preimage
      K6 hf.isOpen_compl
    have he:(fun w=>h0 k ((A.ch i).iv w)) =ᶠ[𝓝 z] fun _=>0:=by
     filter_upwards [hO.mem_nhds ⟨hz,hs⟩] with w hw
     exact h8 k ((A.ch i).iv w) hw.2
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt
 let O:Set X := ⋃ k:Fin N,(sub k).sS (1 / 2);have hN:D4 O:=Zd fun k=>(sub k).iOs (1 / 2)
 have hH:K⊆O:=by
  intro x hx;obtain ⟨y,hL,hR⟩:=Set.mem_iUnion₂.mp (hA hx)
  exact Set.mem_iUnion.mpr ⟨hc.symm ⟨y,hL⟩,by simpa [sub] using hR⟩
 let S:X→ R0:=fun x=>∑ k:Fin N,h0 k x
 have hy:∀ x∈O,1≤ S x:=by
  intro x hx;obtain ⟨k,hD⟩:=Set.mem_iUnion.mp hx
  have ho:x∈(sub k).source:=⟨hD.1,K7 (by nlinarith [(sub k).hradius]) hD.2⟩
  have hQ:h0 k x=1:=by
   dsimp only [h0];rw [Kp ho];apply b.one_of_mem_closedBall;rw [K3,D9]
   have:=((sub k).tBi ho).mpr hD
   rw [K2,D9] at this;exact this.le
  calc (1:R0)=h0 k x:=hQ.symm
    _≤ ∑ j:Fin N,h0 j x:=Z8 (fun j _=>h3 j x) (Z9 k)
 let b1:ContDiffBump (0:R0) :=
  { rIn:=1 / 4,rOut:=1 / 2,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let θ:R0→ R0:=fun t=>t+b1 t;have hm:N8 R0 ∞ θ := contDiff_id.add (b1.contDiff (n := ⊤))
 have h9:∀ t:R0,0≤ t→ 0 < θ t:=by
  intro t ht;dsimp only [θ]
  by_cases ht1:t≤ 1 / 4
  · have hb:b1 t=1:=b1.one_of_mem_closedBall (by
     rw [K3,Lw,Lg,Kf ht];exact ht1)
    linarith
  · linarith [b1.nonneg (x:=t)]
 have hC:∀ t:R0,1 / 2≤ t→ θ t=t:=by
  intro t ht;dsimp only [θ]
  have hb:b1 t=0:=b1.zero_of_le_dist (by
   rw [Lw,Lg,Kf (by linarith)];exact ht)
  linarith
 let p0:Fin N→ X→ R0:=fun k x=>h0 k x / θ (S x);have h5:∀ x,0≤ S x:=fun x=>Z3 fun k _=>h3 k x
 have h4:∀(i:A.ι),N6 R0 ∞ (fun z=>S ((A.ch i).iv z))
   (K0 (0:Y) 1):=fun i =>
  ContDiffOn.sum fun k _=>h2 k i
 refine ⟨{
  N:=N
  i:=idx
  f:=sub
  sb:=fun k=>subset_closure.trans (hc_cl (hc k).1)
  sH:=hH
  p0:=p0
  pn:=fun k x=>div_nonneg (h3 k x) (h9 (S x) (h5 x)).le
  pz:=fun k x hx=>by simp [p0,h8 k x hx]
  pC:=fun k i =>
   (h2 k i).div
    ((hm.comp_contDiffOn (h4 i)))
    (fun z _=>(h9 _ (h5 _)).ne')
  pS:=fun k=>by
   rw [contDiff_iff_contDiffAt];intro z
   by_cases hz:z∈K0 (0:Y) 1
   · have hn:z∈K0 (0:Y) 1:=hz
     have he:qz (sub k) (p0 k) =ᶠ[𝓝 z]
       fun w=>b w / θ (∑ j:Fin N,h0 j ((sub k).iv w)):=by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      dsimp only [qz,p0,S];rw [Kp hw]
      have:h0 k ((sub k).iv w)=b w:=by
       have:=Kv (h6 k) w
       simpa [qz,hw] using this
      rw [this]
     have hk:N7 R0 ∞ (fun w=>∑ j:Fin N,h0 j ((sub k).iv w)) z:=by
      have hx:=(sub k).mS hz
      have hq:(sub k).iv z∈(A.ch (idx k)).source :=
       subset_closure.trans (hc_cl (hc k).1) hx
      have hi:z∈DC.Qc (sub k) (A.ch (idx k)) :=
       ⟨(sub k).iv z,⟨hq,hx⟩,(sub k).right_inv hz⟩
      have hE:(fun w=>∑ j:Fin N,h0 j ((sub k).iv w)) =ᶠ[𝓝 z]
        fun w=>S ((A.ch (idx k)).iv (DC.q1 (sub k) (A.ch (idx k)) w)):=by
       filter_upwards [(DC.Q5 (sub k) (A.ch (idx k))).mem_nhds hi] with w hw
       rcases hw with ⟨y,⟨hh,h7⟩,rfl⟩
       rw [(sub k).left_inv h7,DC.q8 (sub k) (A.ch (idx k)) h7,
        (A.ch (idx k)).left_inv hh]
      have hu:N7 R0 ∞ (DC.q1 (sub k) (A.ch (idx k))) z:=by
       have hd:=DC.q3 (sub k) (A.ch (idx k))
       have ha:=(hd.analyticOnNhd (DC.Q5 _ _)).contDiffOn (n := ∞)
        (DC.Q5 _ _).uniqueDiffOn
       exact (ha.restrict_scalars R0).contDiffAt ((DC.Q5 _ _).mem_nhds hi)
      have hF:N7 R0 ∞ (fun w=>S ((A.ch (idx k)).iv w))
        (DC.q1 (sub k) (A.ch (idx k)) z):=by
       have hB:DC.q1 (sub k) (A.ch (idx k)) z∈K0 (0:Y) 1 :=
        (A.ch (idx k)).tB hq
       exact (h4 (idx k)).contDiffAt (Metric.isOpen_ball.mem_nhds hB)
      exact (hF.comp z hu).congr_of_eventuallyEq hE
     have hr:θ (∑ j:Fin N,h0 j ((sub k).iv z))≠0 :=
      (h9 _ (h5 _)).ne'
     exact (((b.contDiff (n := ⊤)).contDiffAt).div (hm.contDiffAt.comp z hk) hr).congr_of_eventuallyEq he
   · have hj:D4 (K1 (0:Y) (3 / 4))ᶜ :=
      Metric.isClosed_closedBall.isOpen_compl
     have hv:z∈(K1 (0:Y) (3 / 4))ᶜ := by rw [Lo,K3,D9,not_le];rw [K2,D9,not_lt] at hz;linarith
     have he:qz (sub k) (p0 k) =ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [hj.mem_nhds hv] with w hw
      dsimp only [qz,p0]
      split_ifs with hP
      · have hT:h0 k ((sub k).iv w)=0:=by
         have:=Kv (h6 k) w
         rw [qz,Kp hP] at this;rw [this];apply b.zero_of_le_dist;rw [Lo,K3,not_le] at hw;exact hw.le
        simp [hT]
      · rfl
     exact contDiffAt_const.congr_of_eventuallyEq he
  ps:=⟨O,hN,hH,fun x hx=>by
   have hV:1≤ S x:=hy x hx
   have hI:θ (S x)=S x:=hC (S x) (by linarith)
   simp only [p0,hI,← Finset.sum_div]
   exact div_self (by linarith)⟩
 }⟩
structure HC {X : Type} [G1 X] [G2 Y X]
    [G5 𝓘(Y,Y) ω X] (A:HA X) (r : ℕ) where
  g:A.ι→ A.ι→ X→ Matrix (Fin r) (Fin r) Y
  holo:∀ i j (a b:Fin r),
    N4 Y (fun z=>g i j ((A.ch i).iv z) a b)
      (DC.Qc (A.ch i) (A.ch j))
  diag:∀ i x,x∈(A.ch i).source→ g i i x=1
  cocycle:∀ i j k x,
    x∈(A.ch i).source→ x∈(A.ch j).source→ x∈(A.ch k).source →
    g i j x*g j k x=g i k x
namespace HC
variable {X : Type} [G1 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
 {A:HA X} {r : ℕ}
lemma mul_inv_eq_one (E:HC A r) {i j:A.ι} {x:X}
  (hi:x∈(A.ch i).source) (hj:x∈(A.ch j).source) :
  E.g i j x*E.g j i x=1 :=
 (E.cocycle i j i x hi hj hi).trans (E.diag i x hi)
lemma q4m (E:HC A r) {i j:A.ι} {x:X}
  (hi:x∈(A.ch i).source) (hj:x∈(A.ch j).source) (v:Fin r→ Y) :
  E.g i j x*ᵥ(E.g j i x*ᵥv)=v:=by
 rw [T4,E.mul_inv_eq_one hi hj,T5]
lemma g_smooth_entry (E:HC A r) (i j:A.ι) (a b:Fin r) :
  N6 R0 ∞ (fun z=>E.g i j ((A.ch i).iv z) a b)
   (DC.Qc (A.ch i) (A.ch j)) :=
 (((E.holo i j a b).analyticOnNhd (DC.Q5 _ _)).contDiffOn (n := ∞)
  (DC.Q5 _ _).uniqueDiffOn).restrict_scalars R0
def trivial (A:HA X) : HC A 1 where
 g _ _ _:=1
 holo _ _ a b:=differentiableOn_const _
 diag _ _ _:=rfl
 cocycle _ _ _ _ _ _ _:=by simp
def qc (E:HC A r) : HC A r where
 g i j x:=deriv (DC.q1 (A.ch i) (A.ch j)) ((A.ch i).tf x)•(E.g j i x)ᵀ
 holo i j a b:=by
  have h5:=DC.q3 (A.ch i) (A.ch j)
  have h2:AnalyticOnNhd Y (DC.q1 (A.ch i) (A.ch j))
    (DC.Qc (A.ch i) (A.ch j)) :=
   h5.analyticOnNhd (DC.Q5 _ _)
  have h0:N4 Y
    (fun z=>deriv (DC.q1 (A.ch i) (A.ch j)) z)
    (DC.Qc (A.ch i) (A.ch j)) :=
   (h2.deriv).differentiableOn
  have h4:N4 Y (fun z=>E.g j i ((A.ch i).iv z) b a)
    (DC.Qc (A.ch i) (A.ch j)):=by
   have h3:=(E.holo j i b a).comp h5 (DC.q49 _ _)
   refine h3.congr fun z hz => ?_
   rcases hz with ⟨x,⟨h6,h1⟩,rfl⟩
   simp only [Ky,(A.ch i).left_inv h1,
    DC.q8 (A.ch i) (A.ch j) h1,(A.ch j).left_inv h6]
  refine (h0.mul h4).congr fun z hz => ?_
  rcases hz with ⟨x,⟨_,h1⟩,rfl⟩
  simp only [Pi.mul_apply,Matrix.smul_apply,Matrix.transpose_apply,B6,
   (A.ch i).left_inv h1]
 diag i x hi:=by rw [DC.q1n (A.ch i) hi,E.diag i x hi,Matrix.transpose_one,one_smul]
 cocycle i j k x hi hj hk:=by
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,← Matrix.transpose_mul]
  rw [E.cocycle k j i x hk hj hi,
   ← DC.Qx (A.ch i) (A.ch j) (A.ch k) hi hj hk]
structure SS (E : HC A r) (W : Set X) where
  val:A.ι→ X→ (Fin r→ Y)
  smooth:∀ i a,N6 R0 ∞ (fun z=>val i ((A.ch i).iv z) a)
    ((A.ch i).tf '' (W∩(A.ch i).source))
  compat:∀ i j x,x∈W→ x∈(A.ch i).source→ x∈(A.ch j).source →
    val i x=E.g i j x*ᵥval j x
structure HS (E : HC A r) (W : Set X) where
  val:A.ι→ X→ (Fin r→ Y)
  holo:∀ i a,N4 Y (fun z=>val i ((A.ch i).iv z) a)
    ((A.ch i).tf '' (W∩(A.ch i).source))
  compat:∀ i j x,x∈W→ x∈(A.ch i).source→ x∈(A.ch j).source →
    val i x=E.g i j x*ᵥval j x
structure F0 (E : HC A r) (W : Set X) where
  val:A.ι→ X→ (Fin r→ Y)
  smooth:∀ i a,N6 R0 ∞ (fun z=>val i ((A.ch i).iv z) a)
    ((A.ch i).tf '' (W∩(A.ch i).source))
  compat:∀ i j x,x∈W→ x∈(A.ch i).source→ x∈(A.ch j).source →
    val i x=star (deriv (DC.q1 (A.ch i) (A.ch j)) ((A.ch i).tf x)) •
      (E.g i j x*ᵥval j x)
def q4 {E:HC A r} {W:Set X} (h8:D4 W) (s:SS E W) : F0 E W where
 val i x a:=dbar (fun z=>s.val i ((A.ch i).iv z) a) ((A.ch i).tf x)
 smooth i a:=by
  let D:=(A.ch i).tf '' (W∩(A.ch i).source);have he:D4 D:=(A.ch i).tI h8;have hs:=s.smooth i a
  have hc:N6 R0 ∞ (Kr R0 (fun z=>s.val i ((A.ch i).iv z) a)) D:=by
   have h1:=hs.fderiv_of_isOpen he (m := ∞) (by simp)
   exact h1
  have h1:N6 R0 ∞ (fun z=>Kr R0 (fun w=>s.val i ((A.ch i).iv w) a) z 1) D :=
   (T6 R0 Y (1:Y)).contDiff.comp_contDiffOn hc
  have h2:N6 R0 ∞ (fun z=>Kr R0 (fun w=>s.val i ((A.ch i).iv w) a) z L1) D :=
   (T6 R0 Y L1).contDiff.comp_contDiffOn hc
  refine ((N9 (c:=(1 / 2:Y))).mul
    (h1.add ((N9 (c:=L1)).mul h2))).congr fun z hz => ?_
  rcases hz with ⟨x,⟨_,h0⟩,rfl⟩
  simp only [dbar,(A.ch i).left_inv h0]
 compat i j x hxW h0 hxj:=by
  ext a;let O:=(A.ch i).tf '' ((W∩(A.ch j).source)∩(A.ch i).source);have hf:D4 O:=(A.ch i).tI (h8.inter (A.ch j).iO);have hd:(A.ch i).tf x∈O:=⟨x,⟨⟨hxW,hxj⟩,h0⟩,rfl⟩
  have hh:(fun z=>s.val i ((A.ch i).iv z) a) =ᶠ[𝓝 ((A.ch i).tf x)]
    fun z=>∑ b:Fin r,E.g i j ((A.ch i).iv z) a b *
     s.val j ((A.ch j).iv (DC.q1 (A.ch i) (A.ch j) z)) b:=by
   filter_upwards [hf.mem_nhds hd] with z hz
   rcases hz with ⟨y,⟨⟨hi,hb⟩,ha⟩,rfl⟩
   rw [(A.ch i).left_inv ha,DC.q8 (A.ch i) (A.ch j) ha,
    (A.ch j).left_inv hb]
   simpa [T1,Ke] using Kv (s.compat i j y hi ha hb) a
  rw [qg hh]
  have h3:N3 Y (DC.q1 (A.ch i) (A.ch j)) ((A.ch i).tf x) :=
   (DC.q3 (A.ch i) (A.ch j)).differentiableAt
    ((DC.Q5 _ _).mem_nhds (DC.q7 _ _ h0 hxj))
  have h6:∀ b:Fin r,
    N3 R0 (fun z=>E.g i j ((A.ch i).iv z) a b *
     s.val j ((A.ch j).iv (DC.q1 (A.ch i) (A.ch j) z)) b)
     ((A.ch i).tf x):=by
   intro b
   have h5:N3 Y (fun z=>E.g i j ((A.ch i).iv z) a b) ((A.ch i).tf x) :=
    (E.holo i j a b).differentiableAt
     ((DC.Q5 _ _).mem_nhds (DC.q7 _ _ h0 hxj))
   have h4:N3 R0 (fun w=>s.val j ((A.ch j).iv w) b) ((A.ch j).tf x) :=
    ((s.smooth j b).contDiffAt (((A.ch j).tI h8).mem_nhds
     ⟨x,⟨hxW,hxj⟩,rfl⟩)).differentiableAt (by simp)
   rw [← DC.q8 (A.ch i) (A.ch j) h0] at h4;exact (h5.restrictScalars R0).mul (h4.comp ((A.ch i).tf x) (h3.restrictScalars R0))
  have h7:dbar (fun z=>∑ b:Fin r,E.g i j ((A.ch i).iv z) a b *
     s.val j ((A.ch j).iv (DC.q1 (A.ch i) (A.ch j) z)) b)
     ((A.ch i).tf x) =
    ∑ b:Fin r,dbar (fun z=>E.g i j ((A.ch i).iv z) a b *
     s.val j ((A.ch j).iv (DC.q1 (A.ch i) (A.ch j) z)) b)
     ((A.ch i).tf x):=by
   unfold dbar;rw [fderiv_fun_sum (fun b _=>h6 b)];simp only [FunLike.coe_sum,Ls,Z6];rw [← Finset.sum_add_distrib,Z6]
  rw [h7];simp only [U0,B6,T1,Ke,Z6]
  refine Z5 rfl fun b _ => ?_
  have h5:N3 Y (fun z=>E.g i j ((A.ch i).iv z) a b) ((A.ch i).tf x) :=
   (E.holo i j a b).differentiableAt
    ((DC.Q5 _ _).mem_nhds (DC.q7 _ _ h0 hxj))
  have h4:N3 R0 (fun w=>s.val j ((A.ch j).iv w) b) ((A.ch j).tf x) :=
   ((s.smooth j b).contDiffAt (((A.ch j).tI h8).mem_nhds
    ⟨x,⟨hxW,hxj⟩,rfl⟩)).differentiableAt (by simp)
  have h9:N3 R0 (fun z=>s.val j ((A.ch j).iv
    (DC.q1 (A.ch i) (A.ch j) z)) b) ((A.ch i).tf x):=by
   rw [← DC.q8 (A.ch i) (A.ch j) h0] at h4;exact h4.comp ((A.ch i).tf x) (h3.restrictScalars R0)
  rw [q1q (h5.restrictScalars R0) h9,qy h5,
   Le,Kz]
  have hg:=q0n
   (f:=fun w=>s.val j ((A.ch j).iv w) b)
   (φ := DC.q1 (A.ch i) (A.ch j))
   (by rwa [DC.q8 (A.ch i) (A.ch j) h0]) h3
  change E.g i j ((A.ch i).iv ((A.ch i).tf x)) a b *
   dbar ((fun w=>s.val j ((A.ch j).iv w) b) ∘ DC.q1 (A.ch i) (A.ch j))
    ((A.ch i).tf x)=_
  rw [hg,(A.ch i).left_inv h0,DC.q8 (A.ch i) (A.ch j) h0];ring
def HS.toSmooth {E:HC A r} {W:Set X} (h0:D4 W) (s:HS E W) :
  SS E W where
 val:=s.val
 smooth i a :=
  (((s.holo i a).analyticOnNhd ((A.ch i).tI h0)).contDiffOn (n := ∞)
   ((A.ch i).tI h0).uniqueDiffOn).restrict_scalars R0
 compat:=s.compat
lemma HS.dbar_eq_zero {E:HC A r} {W:Set X} (h0:D4 W) (s:HS E W)
  (i:A.ι) {x:X} (h2:x∈W) (h1:x∈(A.ch i).source) :
  (q4 h0 (s.toSmooth h0)).val i x=0:=by
 ext a
 exact qy
  ((s.holo i a).differentiableAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h2,h1⟩,rfl⟩))
def SS.toHolo {E:HC A r} {W:Set X} (h0:D4 W) (s:SS E W)
  (hd:∀ i x,x∈W→ x∈(A.ch i).source→ (q4 h0 s).val i x=0) :
  HS E W where
 val:=s.val
 holo i a:=by
  rintro z ⟨x,⟨h1,h2⟩,rfl⟩;apply DifferentiableAt.differentiableWithinAt;rw [q04]
  refine ⟨((s.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds
   ⟨x,⟨h1,h2⟩,rfl⟩)).differentiableAt (by simp),?_⟩
  exact Kv (hd i x h1 h2) a
 compat:=s.compat
lemma HS.eq_zero_on_connectedComponent {E:HC A r} {W:Set X} (ht:D4 W)
  (s:HS E W) {x0:X} (hJ:x0∈W)
  {V:Set X} (hE:D4 V) (hq:V.Nonempty) (ho:V⊆D8 W x0)
  (hk:∀ i x,x∈V→ x∈(A.ch i).source→ s.val i x=0) :
  ∀ i x,x∈D8 W x0→ x∈(A.ch i).source→ s.val i x=0:=by
 have hK:LocallyConnectedSpace X:=Qm;let C:=D8 W x0;have hi:D4 C:=ht.connectedComponentIn
 let Z:Set X:={x∈C | ∀ i,x∈(A.ch i).source →
  (fun z=>s.val i ((A.ch i).iv z)) =ᶠ[𝓝 ((A.ch i).tf x)] fun _=>0}
 have hf:D4 Z:=by
  rw [isOpen_iff_forall_mem_open];intro x hx;obtain ⟨i,h3⟩:=A.cover x;obtain ⟨ε,hε,hε_zero⟩:=Metric.eventually_nhds_iff.mp (hx.2 i h3);let U:Set X:=C∩(A.ch i).source∩(A.ch i).tf ⁻¹' K0 ((A.ch i).tf x) ε
  have h9:D4 U:=by
   have h1:D4 ((A.ch i).source∩(A.ch i).tf ⁻¹' K0 ((A.ch i).tf x) ε) :=
    (A.ch i).continuousOn_toFun.isOpen_inter_preimage (A.ch i).iO K6
   have h2:=hi.inter h1
   convert h2 using 1;ext y;simp [U,and_assoc]
  have hD:x∈U:=⟨⟨hx.1,h3⟩,K9 hε⟩
  refine ⟨U,?_,h9,hD⟩
  intro y hy
  refine ⟨hy.1.1,fun j hG => ?_⟩
  have hH:D4 ((A.ch j).tf '' (U∩(A.ch j).source)) :=
   (A.ch j).tI h9
  filter_upwards [hH.mem_nhds ⟨y,⟨hy,hG⟩,rfl⟩] with w hw
  rcases hw with ⟨u,⟨h4,h8⟩,rfl⟩
  rw [(A.ch j).left_inv h8,s.compat j i u (connectedComponentIn_subset W x0 h4.1.1) h8 h4.1.2]
  have hb:s.val i u=0:=by
   have h1:=hε_zero (y:=(A.ch i).tf u) h4.2;dsimp only at h1
   rwa [(A.ch i).left_inv h4.1.2] at h1
  simp [hb]
 have h6:D4 (C \ Z):=by
  rw [isOpen_iff_forall_mem_open];intro x ⟨h5,h7⟩;obtain ⟨i,h3⟩:=A.cover x
  have ha:D4 ((A.ch i).tf '' (C∩(A.ch i).source)) :=
   (A.ch i).tI hi
  obtain ⟨r0,hm,hd⟩:=Metric.isOpen_iff.mp ha ((A.ch i).tf x) ⟨x,⟨h5,h3⟩,rfl⟩;let U:Set X:=C∩(A.ch i).source∩(A.ch i).tf ⁻¹' K0 ((A.ch i).tf x) r0
  have h9:D4 U:=by
   have h1:D4 ((A.ch i).source∩(A.ch i).tf ⁻¹' K0 ((A.ch i).tf x) r0) :=
    (A.ch i).continuousOn_toFun.isOpen_inter_preimage (A.ch i).iO K6
   have h2:=hi.inter h1
   convert h2 using 1;ext y;simp [U,and_assoc]
  refine ⟨U,?_,h9,⟨⟨h5,h3⟩,K9 hm⟩⟩
  intro y hy
  refine ⟨hy.1.1,fun hc=>h7 ⟨h5,fun j hC => ?_⟩⟩
  have hh:K0 ((A.ch i).tf x) r0⊆(A.ch i).tf '' (W∩(A.ch i).source) :=
   hd.trans (W7 (Set.inter_subset_inter_left _ (connectedComponentIn_subset W x0)))
  have he:∀ z∈K0 ((A.ch i).tf x) r0,s.val i ((A.ch i).iv z)=0:=by
   intro z hz;ext a
   have hs:AnalyticOnNhd Y (fun w=>s.val i ((A.ch i).iv w) a)
     (K0 ((A.ch i).tf x) r0) :=
    ((s.holo i a).mono hh).analyticOnNhd K6
   have hj:(fun w=>s.val i ((A.ch i).iv w) a) =ᶠ[𝓝 ((A.ch i).tf y)] 0 :=
    (hc.2 i hy.1.2).mono fun w hw=>Kv hw a
   exact hs.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hy.2 hj hz
  have hB:D4 ((A.ch j).tf '' (U∩(A.ch j).source)):=(A.ch j).tI h9
  filter_upwards [hB.mem_nhds ⟨x,⟨⟨⟨h5,h3⟩,K9 hm⟩,hC⟩,rfl⟩] with w hw
  rcases hw with ⟨u,⟨h4,h8⟩,rfl⟩
  rw [(A.ch j).left_inv h8,s.compat j i u (connectedComponentIn_subset W x0 h4.1.1) h8 h4.1.2]
  have hb:s.val i u=0:=by
   have:=he ((A.ch i).tf u) h4.2
   rwa [(A.ch i).left_inv h4.1.2] at this
  simp [hb]
 have hI:V⊆Z:=by
  intro x hl
  refine ⟨ho hl,fun i h3 => ?_⟩
  have hO:D4 ((A.ch i).tf '' (V∩(A.ch i).source)):=(A.ch i).tI hE
  filter_upwards [hO.mem_nhds ⟨x,⟨hl,h3⟩,rfl⟩] with z hz
  rcases hz with ⟨y,⟨hu,hn⟩,rfl⟩
  rw [(A.ch i).left_inv hn];exact hk i y hu hn
 have hA:C⊆Z:=by
  intro x h5
  by_contra h7
  obtain ⟨v,hv⟩:=hq
  have hr:=isPreconnected_connectedComponentIn (x:=x0) (F:=W)
   Z (C \ Z) hf h6
   (fun y hy=>by by_cases hc:y∈Z;exact Or.inl hc;exact Or.inr ⟨hy,hc⟩)
   ⟨v,ho hv,hI hv⟩ ⟨x,h5,⟨h5,h7⟩⟩
  obtain ⟨w,_,hF,⟨_,hg⟩⟩:=hr;exact hg hF
 intro i x h5 h3;have h0:=(hA h5).2 i h3;have hp:=h0.self_of_nhds;dsimp only at hp
 rwa [(A.ch i).left_inv h3] at hp
end HC
end MO259966.RiemannAtlas
end
end S4
section S5
open MO259966.RiemannAtlas.DC
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.WeylMontel MO259966.WeylLemma MO259966.RiemannAtlas
open MO259966.RiemannAtlas.HC
namespace MO259966.L2Coercivity
section Helpers
variable {X : Type} [G1 X] [G2 Y X]
lemma qf (c:DC X) {ρ:R0} (h0:ρ≤ 1) :
  c.sS ρ⊆c.source:=fun _ hx =>
 ⟨hx.1,K7 (by nlinarith [c.hradius]) hx.2⟩
lemma q6 (c:DC X) {ρ:R0} (h0:ρ < 1) :
  c.cS ρ⊆c.source:=fun _ hx =>
 ⟨hx.1,K5 (by nlinarith [c.hradius]) hx.2⟩
lemma q28 (c:DC X) {ρ₁ ρ₂ : R0} (h0:ρ₁ < ρ₂) :
  c.cS ρ₁⊆c.sS ρ₂ := fun _ hx =>
 ⟨hx.1,K5 (by nlinarith [c.hradius]) hx.2⟩
lemma qa {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  {U K:Set Y} (h3:D4 U) (h1:D3 K) (h2:K⊆U) {f:Y→ E}
  (hf:M8 f U) (h0:∀ z∈U,z∉K→ f z=0) :
  U7 f U U6:=by
 have h4:U.indicator f=K.indicator f:=by
  ext z;by_cases hz:z∈K
  · simp [W5 hz,W5 (h2 hz)]
  · simp only [W6 hz]
    by_cases hzU:z∈U
    · rw [W5 hzU,h0 z hzU hz]
    · rw [W6 hzU]
 rw [← M4 h3.measurableSet,h4,
  M4 h1.isClosed.measurableSet]
 exact (hf.mono h2).integrableOn_compact h1
lemma qh {U:Set Y} (h1:D4 U) {f:Y→ Y}
  (hf:N6 R0 ∞ f U) : M8 (dbar f) U:=by
 have h0:=hf.fderiv_of_isOpen h1 (m := ∞) (by simp)
 unfold dbar
 exact continuousOn_const.mul
  (((T6 R0 Y (1:Y)).continuous.comp_continuousOn h0.continuousOn).add
   (continuousOn_const.mul ((T6 R0 Y L1).continuous.comp_continuousOn
    h0.continuousOn)))
lemma q10 {f:Y→ Y} (hf:N8 R0 ∞ f) : M9 (dbar f):=by rw [← continuousOn_univ];exact qh D6 hf.contDiffOn
lemma qk {E:Type*} [NormedAddCommGroup E] [NormedSpace R0 E]
  {S T:Set Y} (hS:D1 S) (h1:T⊆S) {f:Y→ E}
  (h0:∀ z∈S,z∉T→ f z=0) :
  ∫ z in S,f z=∫ z in T,f z:=by
 refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hS.nullMeasurableSet h1 ?_
 filter_upwards with z hz
 exact h0 z hz.1 hz.2
lemma qn [G5 𝓘(Y,Y) ω X] (c1 c2:DC X)
  {W:Set X} (he:D4 W) {g:Y→ R0}
  (hg:U7 g (c2.tf '' ((W∩c1.source)∩c2.source)) U6) :
  U7 (fun z=>‖deriv (q1 c1 c2) z‖ ^ 2*g (q1 c1 c2 z))
   (c1.tf '' ((W∩c2.source)∩c1.source)) U6:=by
 let S1:Set Y:=c1.tf '' ((W∩c2.source)∩c1.source);let S2:Set Y:=c2.tf '' ((W∩c1.source)∩c2.source);have h6:D4 S1:=c1.tI (he.inter c2.iO)
 have hf:q1 c1 c2 '' S1=S2:=by
  ext w;constructor
  · rintro ⟨_,⟨x,⟨⟨h5,h3⟩,h0⟩,rfl⟩,rfl⟩
    exact ⟨x,⟨⟨h5,h0⟩,h3⟩,(q8 c1 c2 h0).symm⟩
  · rintro ⟨x,⟨⟨h5,h0⟩,h3⟩,rfl⟩
    exact ⟨c1.tf x,⟨x,⟨⟨h5,h3⟩,h0⟩,rfl⟩,q8 c1 c2 h0⟩
 have h8:Set.InjOn (q1 c1 c2) S1:=by rintro z1 ⟨x1,⟨⟨_,ha⟩,hc⟩,rfl⟩ z2 ⟨x2,⟨⟨_,h9⟩,hb⟩,rfl⟩ hd;have h1:=q0i c1 c2 (q7 _ _ hc ha);have h2:=q0i c1 c2 (q7 _ _ hb h9);rw [← h1,hd,h2]
 have h4:∀ z∈S1,N3 Y (q1 c1 c2) z:=by
  rintro z ⟨x,⟨⟨_,h3⟩,h0⟩,rfl⟩
  exact (q3 c1 c2).differentiableAt
   ((Q5 c1 c2).mem_nhds (q7 c1 c2 h0 h3))
 change U7 g S2 U6 at hg;rw [← hf] at hg
 have h7:=(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul U6 h6.measurableSet
  (fun z hz=>((h4 z hz).restrictScalars R0).hasFDerivAt.hasFDerivWithinAt) h8 g).mp hg
 refine h7.congr_fun (fun z hz => ?_) h6.measurableSet
 dsimp only;rw [q09 (h4 z hz),B6]
lemma q2q {K O:Set Y} (hK:D3 K) (hf:D4 O) (he:K⊆O) :
  ∃(β:Y→ R0) (V:Set Y),D4 V∧K⊆V ∧
   N8 R0 ∞ β∧G0 β∧B8 β⊆O∧∀ z∈V,β z=1:=by
 classical
 have hh:∀ z∈K,∃ r0:R0,0 < r0∧K1 z (2*r0)⊆O:=fun z hz=>by
  obtain ⟨ε,hε,hεsub⟩:=Metric.isOpen_iff.mp hf z (he hz)
  exact ⟨ε / 4,by positivity,(K5 (by linarith)).trans hεsub⟩
 choose r_of hr_pos hr_sub using hh
 obtain ⟨F,h0,h9,h5⟩:=hK.elim_finite_subcover_image
  (c:=fun z=>if hz:z∈K then K0 z (r_of z hz) else ∅)
  (fun z hz=>by simp only [Kp hz];exact K6)
  (fun z hz=>Set.mem_biUnion hz (by simp only [Kp hz];exact K9 (hr_pos z hz)))
 have _:Fintype F:=h9.fintype
 let h1:F→ ContDiffBump (0:Y):=fun z =>
  { rIn:=r_of z.1 (h0 z.2),rOut:=2*r_of z.1 (h0 z.2),
    rIn_pos:=hr_pos z.1 (h0 z.2),rIn_lt_rOut:=by linarith [hr_pos z.1 (h0 z.2)] }
 let S_c:Y→ R0:=fun w=>∑ z:F,(h1 z) (w - z.1)
 let b2:ContDiffBump (0:R0) :=
  { rIn:=1 / 4,rOut:=3 / 4,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let β:Y→ R0:=fun w=>1 - b2 (S_c w);let V:Set Y := ⋃ z:F,K0 z.1 (r_of z.1 (h0 z.2));let K':Set Y := ⋃ z:F,K1 z.1 (2*r_of z.1 (h0 z.2))
 have h7:N8 R0 ∞ S_c:=ContDiff.sum fun z _ =>
  ((h1 z).contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
 have h3:∀ w,w∉K'→ β w=0:=fun w hw=>by
  have hd:S_c w=0:=W1 fun z _=>by
   apply (h1 z).zero_of_le_dist;rw [D9]
   have h6:w∉K1 z.1 (2*r_of z.1 (h0 z.2)) :=
    fun h=>hw (Set.mem_iUnion.mpr ⟨z,h⟩)
   rw [K3,B0,not_le] at h6;exact h6.le
  have h8:b2 (S_c w)=1:=by rw [hd];exact b2.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
  simp [β,h8]
 have h2:D3 K':=isCompact_iUnion fun z=>D0 _ _
 have h4:B8 β⊆K' :=
  closure_minimal (fun w hw=>by by_contra h;exact hw (h3 w h)) h2.isClosed
 refine ⟨β,V,Zd fun _=>K6,?_,
  contDiff_const.sub ((b2.contDiff (n := ⊤)).comp h7),
  Ln h2 (fun w hw=>by by_contra h;exact hw (h3 w h)),
  h4.trans (Set.iUnion_subset fun z=>hr_sub z.1 (h0 z.2)),?_⟩
 · intro z hz
   obtain ⟨y,ha,hc⟩:=Set.mem_iUnion₂.mp (h5 hz);rw [Kp (h0 ha)] at hc;exact Set.mem_iUnion.mpr ⟨⟨y,ha⟩,hc⟩
 · intro w hw
   obtain ⟨z,hb⟩:=Set.mem_iUnion.mp hw
   have h8:(h1 z) (w - z.1)=1:=by apply (h1 z).one_of_mem_closedBall;rw [K3,D9];rw [K2,B0] at hb;exact hb.le
   have hi:1≤ S_c w:=calc
    (1:R0)=(h1 z) (w - z.1):=h8.symm
    _≤ ∑ y:F,(h1 y) (w - y.1) :=
     Z8 (f:=fun y:F=>(h1 y) (w - y.1)) (fun y _=>(h1 y).nonneg) (Z9 z)
   have hg:b2 (S_c w)=0:=b2.zero_of_le_dist (by
    rw [Lw,Lg,Kf (by linarith)];dsimp only [b2];linarith)
   simp [β,hg]
end Helpers
section Cutoffs
variable {X : Type} [G1 X] [T2Space X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
lemma q3s (A:HA X) {K O:Set X} (hK:D3 K) (hr:D4 O)
  (hs:K⊆O) :
  ∃(χ:X→ R0) (V K':Set X),
   D4 V∧K⊆V∧D3 K'∧K'⊆O ∧
   (∀ x,0≤ χ x)∧(∀ x,χ x≤ 1) ∧
   (∀ x∈V,χ x=1)∧(∀ x,x∉K'→ χ x=0) ∧
   (∀ i:A.ι,N6 R0 ∞ (fun z => χ ((A.ch i).iv z)) (K0 (0:Y) 1)):=by
 classical
 have hv:∀ x∈K,∃ c:DC X,x∈c.sS (1 / 2)∧B9 c.source⊆O:=fun x hx=>by
  obtain ⟨c,hq,hu,hg⟩:=q0t hr (hs hx)
  refine ⟨c,?_,hg⟩
  rw [← c.tBi hq,hu];exact K9 (by norm_num)
 choose c_of hc_half hc_cl using hv
 obtain ⟨F,h6,hh,hd⟩:=hK.elim_finite_subcover_image
  (c:=fun x=>if hx:x∈K then (c_of x hx).sS (1 / 2) else ∅)
  (fun x hx=>by simp only [Kp hx];exact (c_of x hx).iOs (1 / 2))
  (fun x hx=>Set.mem_biUnion hx (by simp only [Kp hx];exact hc_half x hx))
 have _:Fintype F:=hh.fintype;let N:=Fintype.card F;let h3:Fin N ≃ F:=(Fintype.equivFin F).symm;let sub:Fin N→ DC X:=fun k=>c_of (h3 k).1 (h6 (h3 k).2)
 let b:ContDiffBump (0:Y) :=
  { rIn:=1 / 2,rOut:=3 / 4,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let h0:Fin N→ X→ R0:=fun k x=>if x∈(sub k).source then b ((sub k).tf x) else 0
 have h5:∀ k x,0≤ h0 k x:=fun k x=>by
  dsimp only [h0];split_ifs
  · exact b.nonneg
  · exact Zf
 have h2:∀ k x,x∉(sub k).cS (3 / 4)→ h0 k x=0:=fun k x hx=>by
  dsimp only [h0];split_ifs with h8
  · apply b.zero_of_le_dist;rw [D9]
    by_contra hlt;rw [not_le] at hlt
    apply hx;refine ⟨h8.1,?_⟩
    simp only [W2,K3,B0];have h1 : ‖(sub k).tf x‖ < 3 / 4:=hlt
    rw [DC.tf,B2,L3,L8 (sub k).hradius.le,
     Lm (sub k).hradius] at h1
    exact h1.le
  · rfl
 have h4:∀ k (i:A.ι),N6 R0 ∞ (fun z=>h0 k ((A.ch i).iv z))
   (K0 (0:Y) 1):=by
  intro k i z hz;have hx:=(A.ch i).mS hz
  by_cases hmem:(A.ch i).iv z∈(sub k).source
  · have hc:z∈Qc (A.ch i) (sub k) :=
     ⟨(A.ch i).iv z,⟨hmem,hx⟩,(A.ch i).right_inv hz⟩
    have hf:(fun w=>h0 k ((A.ch i).iv w)) =ᶠ[𝓝 z]
      fun w=>b (q1 (A.ch i) (sub k) w):=by
     filter_upwards [(Q5 (A.ch i) (sub k)).mem_nhds hc] with w hw
     rcases hw with ⟨y,⟨hb,he⟩,rfl⟩
     rw [(A.ch i).left_inv he];dsimp only [h0];rw [if_pos hb,q8 (A.ch i) (sub k) he]
    have ha:N7 R0 ∞ (q1 (A.ch i) (sub k)) z :=
     ((((q3 (A.ch i) (sub k)).analyticOnNhd
      (Q5 _ _)).contDiffOn (n := ∞)
      (Q5 _ _).uniqueDiffOn).restrict_scalars R0).contDiffAt
      ((Q5 _ _).mem_nhds hc)
    exact ((b.contDiff (n := ⊤)).contDiffAt.comp z ha).congr_of_eventuallyEq hf |>.contDiffWithinAt
  · have h7:D7 ((sub k).cS (3 / 4)) :=
     ((sub k).iCs (by norm_num)).isClosed
    have h9:(A.ch i).iv z∉(sub k).cS (3 / 4):=fun hg =>
     hmem (q6 (sub k) (by norm_num) hg)
    have ho:D4 (K0 (0:Y) 1∩(A.ch i).iv ⁻¹' ((sub k).cS (3 / 4))ᶜ) :=
     ((A.ch i).continuousOn_invFun.mono K4).isOpen_inter_preimage
      K6 h7.isOpen_compl
    have hf:(fun w=>h0 k ((A.ch i).iv w)) =ᶠ[𝓝 z] fun _=>0:=by
     filter_upwards [ho.mem_nhds ⟨hz,h9⟩] with w hw
     exact h2 k ((A.ch i).iv w) hw.2
    exact (contDiffAt_const.congr_of_eventuallyEq hf).contDiffWithinAt
 let S:X→ R0:=fun x=>∑ k:Fin N,h0 k x
 let b2:ContDiffBump (0:R0) :=
  { rIn:=1 / 4,rOut:=3 / 4,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let χ:X→ R0:=fun x=>1 - b2 (S x);let V:Set X := ⋃ k:Fin N,(sub k).sS (1 / 2);let K':Set X := ⋃ k:Fin N,(sub k).cS (3 / 4)
 refine ⟨χ,V,K',Zd fun k=>(sub k).iOs (1 / 2),?_,
  isCompact_iUnion fun k=>(sub k).iCs (by norm_num),?_,
  fun x=>by dsimp only [χ];linarith [b2.le_one (x:=S x)],
  fun x=>by dsimp only [χ];linarith [b2.nonneg (x:=S x)],?_,?_,?_⟩
 · intro x hx
   obtain ⟨y,hi,hj⟩:=Set.mem_iUnion₂.mp (hd hx);rw [Kp (h6 hi)] at hj
   exact Set.mem_iUnion.mpr ⟨h3.symm ⟨y,hi⟩,by simpa [sub] using hj⟩
 · exact Set.iUnion_subset fun k x hx =>
    hc_cl (h3 k).1 (h6 (h3 k).2) (Kg (q6 (sub k) (by norm_num) hx))
 · intro x hx
   obtain ⟨k,hl⟩:=Set.mem_iUnion.mp hx
   have h8:x∈(sub k).source:=qf (sub k) (by norm_num) hl
   have ht:h0 k x=1:=by dsimp only [h0];rw [if_pos h8];apply b.one_of_mem_closedBall;rw [K3,D9];have h1:=((sub k).tBi h8).mpr hl;rw [K2,D9] at h1;exact h1.le
   have hy:1≤ S x:=calc
    (1:R0)=h0 k x:=ht.symm
    _≤ ∑ j:Fin N,h0 j x:=Z8 (fun j _=>h5 j x) (Z9 k)
   have hn:b2 (S x)=0:=b2.zero_of_le_dist (by
    rw [Lw,Lg,Kf (by linarith)];dsimp only [b2];linarith)
   simp [χ,hn]
 · intro x hx
   have hp:S x=0:=W1 fun k _ =>
    h2 k x (fun hk=>hx (Set.mem_iUnion.mpr ⟨k,hk⟩))
   have hm:b2 (S x)=1:=by rw [hp];exact b2.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
   simp [χ,hm]
 · intro i
   exact contDiffOn_const.sub ((b2.contDiff (n := ⊤)).comp_contDiffOn (ContDiffOn.sum fun k _=>h4 k i))
def Q2 {A:HA X} {r : ℕ} (E:HC A r) (W:Set X)
  (s:SS E W) : Prop :=
 ∃ K:Set X,D3 K∧K⊆W ∧
  ∀ i x,x∈W→ x∈(A.ch i).source→ x∉K→ s.val i x=0
def q0q {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  (h8:D4 W) (s:SS E W) (hs:Q2 E W s) :
  SS E W8 where
 val i x := @dite _ (x∈W) (T7 _) (fun _=>s.val i x) (fun _=>0)
 smooth i a:=by
  obtain ⟨K,ha,h7,h6⟩:=hs;rintro _ ⟨y,⟨_,h5⟩,rfl⟩
  by_cases hyW:y∈W
  · have hO:D4 ((A.ch i).tf '' (W∩(A.ch i).source)):=(A.ch i).tI h8
    have h0:(A.ch i).tf y∈(A.ch i).tf '' (W∩(A.ch i).source):=⟨y,⟨hyW,h5⟩,rfl⟩
    have h4:(fun w => @dite _ ((A.ch i).iv w∈W) (T7 _)
      (fun _=>s.val i ((A.ch i).iv w)) (fun _=>0) a) =ᶠ[𝓝 ((A.ch i).tf y)]
      fun w=>s.val i ((A.ch i).iv w) a:=by
     filter_upwards [hO.mem_nhds h0] with w hw
     rcases hw with ⟨u,⟨h3,h1⟩,rfl⟩
     rw [(A.ch i).left_inv h1,Kp h3]
    exact ((s.smooth i a).contDiffAt (hO.mem_nhds h0)).congr_of_eventuallyEq h4 |>.contDiffWithinAt
  · have h2:y∉K:=fun hk=>hyW (h7 hk)
    have hO:D4 ((A.ch i).tf '' (Kᶜ∩(A.ch i).source)) :=
     (A.ch i).tI ha.isClosed.isOpen_compl
    have h0:(A.ch i).tf y∈(A.ch i).tf '' (Kᶜ∩(A.ch i).source):=⟨y,⟨h2,h5⟩,rfl⟩
    have h4:(fun w => @dite _ ((A.ch i).iv w∈W) (T7 _)
      (fun _=>s.val i ((A.ch i).iv w)) (fun _=>0) a) =ᶠ[𝓝 ((A.ch i).tf y)] fun _=>0:=by
     filter_upwards [hO.mem_nhds h0] with w hw
     rcases hw with ⟨u,⟨hb,h1⟩,rfl⟩
     rw [(A.ch i).left_inv h1]
     split_ifs with h3
     · simp [h6 i u h3 h1 hb]
     · rfl
    exact (contDiffAt_const.congr_of_eventuallyEq h4).contDiffWithinAt
 compat i j x _ hxi hxj:=by
  split_ifs with h9
  · exact s.compat i j x h9 hxi hxj
  · simp
def Qs {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  (c:Y) (s:SS E W) : SS E W where
 val i x:=c•s.val i x
 smooth i a:=contDiffOn_const.mul (s.smooth i a)
 compat i j x hxW hxi hxj:=by rw [s.compat i j x hxW hxi hxj,T3]
lemma qt {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  {s:SS E W} (hs:Q2 E W s) (c:Y) :
  Q2 E W (Qs c s):=by
 obtain ⟨K,h5,h2,h0⟩:=hs
 exact ⟨K,h5,h2,fun i x h3 h4 h1=>by simp [Qs,h0 i x h3 h4 h1]⟩
def q00 {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  (s1 s2:SS E W) : SS E W where
 val i x:=s1.val i x - s2.val i x
 smooth i a:=(s1.smooth i a).sub (s2.smooth i a)
 compat i j x hxW hxi hxj:=by rw [s1.compat i j x hxW hxi hxj,s2.compat i j x hxW hxi hxj,Matrix.mulVec_sub]
lemma Qk {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  {s1 s2:SS E W} (h1:Q2 E W s1) (h2:Q2 E W s2) :
  Q2 E W (q00 s1 s2):=by
 obtain ⟨K₁,h5,h8,h6⟩:=h1;obtain ⟨K₂,h9,h7,h4⟩:=h2
 refine ⟨K₁∪K₂,h5.union h9,Set.union_subset h8 h7,fun i x h0 h3 hx => ?_⟩
 simp [q00,h6 i x h0 h3 (fun h=>hx (Or.inl h)),
  h4 i x h0 h3 (fun h=>hx (Or.inr h))]
def q2e {A:HA X} {r : ℕ} {E:HC A r} {W:Set X}
  (s:SS E W) (χ:X→ R0)
  (h1:∀ i:A.ι,N6 R0 ∞ (fun z => χ ((A.ch i).iv z)) (K0 (0:Y) 1)) :
  SS E W where
 val i x:=(χ x:Y)•s.val i x
 smooth i a:=by
  have h2:(A.ch i).tf '' (W∩(A.ch i).source)⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h0⟩,rfl⟩;exact (A.ch i).tB h0
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn ((h1 i).mono h2)).mul (s.smooth i a)
 compat i j x hxW h0 hxj:=by rw [s.compat i j x hxW h0 hxj,T3]
def Qg {A:HA X} {r : ℕ} (E:HC A r) {W:Set X}
  (i₀ : A.ι) (c:DC X) (h4:c.source⊆(A.ch i₀).source)
  (a:Fin r) (φ:Y→ Y) (ha:N8 R0 ∞ φ) (h6:G0 φ)
  (h1:B8 φ⊆c.tf '' (W∩c.source)) :
  SS E W where
 val i x :=
  @dite _ (x∈c.source∧x∈(A.ch i).source) (T7 _)
   (fun _=>E.g i i₀ x*ᵥ(φ (c.tf x)•U3 a (1:Y))) (fun _=>0)
 smooth i b:=by
  rintro z ⟨x,⟨hh,h2⟩,rfl⟩
  by_cases hxc:x∈c.source
  · have h8:(A.ch i).tf x∈Qc (A.ch i) c :=
     q7 _ _ h2 hxc
    have hO:D4 (Qc (A.ch i) c):=Q5 _ _
    have hd:(fun w => @dite _ ((A.ch i).iv w∈c.source∧(A.ch i).iv w∈(A.ch i).source)
      (T7 _)
      (fun _=>E.g i i₀ ((A.ch i).iv w)*ᵥ(φ (c.tf ((A.ch i).iv w))•U3 a 1))
      (fun _=>0) b) =ᶠ[𝓝 ((A.ch i).tf x)]
      fun w=>E.g i i₀ ((A.ch i).iv w) b a * φ (q1 (A.ch i) c w):=by
     filter_upwards [hO.mem_nhds h8] with w hw
     rcases hw with ⟨y,⟨h0,h3⟩,rfl⟩
     rw [(A.ch i).left_inv h3,Kp ⟨h0,h3⟩,q8 (A.ch i) c h3];simp [T1,Ke,Pi.single_apply]
    have he:N7 R0 ∞ (fun w=>E.g i i₀ ((A.ch i).iv w) b a) ((A.ch i).tf x) :=
     (E.g_smooth_entry i i₀ b a).contDiffAt
      ((Q5 _ _).mem_nhds (q7 _ _ h2 (h4 hxc)))
    have h9:N7 R0 ∞ (q1 (A.ch i) c) ((A.ch i).tf x) :=
     ((((q3 (A.ch i) c).analyticOnNhd hO).contDiffOn (n := ∞)
      hO.uniqueDiffOn).restrict_scalars R0).contDiffAt (hO.mem_nhds h8)
    exact (he.mul (ha.contDiffAt.comp _ h9)).congr_of_eventuallyEq hd |>.contDiffWithinAt
  · let Kx:Set X:=c.iv '' B8 φ
    have h5:D3 Kx:=by
     have h7:B8 φ⊆K1 (0:Y) 1:=h1.trans (by
      rintro _ ⟨y,⟨_,h0⟩,rfl⟩;exact K4 (c.tB h0))
     exact h6.isCompact.image_of_continuousOn (c.continuousOn_invFun.mono h7)
    have hc:x∉Kx:=by
     rintro ⟨w,hw,rfl⟩
     rcases h1 hw with ⟨y,⟨_,h0⟩,rfl⟩
     rw [c.left_inv h0] at hxc;exact hxc h0
    have hO:D4 ((A.ch i).tf '' (Kxᶜ∩(A.ch i).source)) :=
     (A.ch i).tI h5.isClosed.isOpen_compl
    have hd:(fun w => @dite _ ((A.ch i).iv w∈c.source∧(A.ch i).iv w∈(A.ch i).source)
      (T7 _)
      (fun _=>E.g i i₀ ((A.ch i).iv w)*ᵥ(φ (c.tf ((A.ch i).iv w))•U3 a 1))
      (fun _=>0) b) =ᶠ[𝓝 ((A.ch i).tf x)] fun _=>0:=by
     filter_upwards [hO.mem_nhds ⟨x,⟨hc,h2⟩,rfl⟩] with w hw
     rcases hw with ⟨y,⟨hg,h3⟩,rfl⟩
     rw [(A.ch i).left_inv h3]
     split_ifs with h0
     · have hb:c.tf y∉B8 φ := fun hf=>hg ⟨c.tf y,hf,c.left_inv h0.1⟩
       simp [B7 hb]
     · rfl
    exact (contDiffAt_const.congr_of_eventuallyEq hd).contDiffWithinAt
 compat i j x _ h2 hxj:=by
  by_cases hxc:x∈c.source
  · rw [Kp ⟨hxc,h2⟩,Kp ⟨hxc,hxj⟩,T4,
     E.cocycle i j i₀ x h2 hxj (h4 hxc)]
  · rw [Kq (fun h=>hxc h.1),Kq (fun h=>hxc h.1),Matrix.mulVec_zero]
lemma q1i {A:HA X} {r : ℕ} (E:HC A r) {W:Set X}
  (i₀ : A.ι) (c:DC X) (h6:c.source⊆(A.ch i₀).source)
  (a:Fin r) (φ:Y→ Y) (h4:N8 R0 ∞ φ) (h1:G0 φ)
  (h0:B8 φ⊆c.tf '' (W∩c.source)) :
  Q2 E W (Qg E i₀ c h6 a φ h4 h1 h0):=by
 let Kx:Set X:=c.iv '' B8 φ
 have h2:B8 φ⊆K1 (0:Y) 1:=h0.trans (by
  rintro _ ⟨y,⟨_,h3⟩,rfl⟩;exact K4 (c.tB h3))
 refine ⟨Kx,h1.isCompact.image_of_continuousOn (c.continuousOn_invFun.mono h2),?_,?_⟩
 · rintro _ ⟨w,hw,rfl⟩
   rcases h0 hw with ⟨y,⟨ha,h3⟩,rfl⟩
   rwa [c.left_inv h3]
 · intro i x _ hb h7
   dsimp only [Qg]
   split_ifs with h8
   · have h5:c.tf x∉B8 φ := fun h9=>h7 ⟨c.tf x,h9,c.left_inv h8.1⟩
     simp [B7 h5]
   · rfl
lemma q4j {A:HA X} {r : ℕ} (E:HC A r) {W:Set X}
  (i₀ : A.ι) (c:DC X) (h0:c.source⊆(A.ch i₀).source)
  (a:Fin r) (φ:Y→ Y) (h4:N8 R0 ∞ φ) (h1:G0 φ)
  (h2:B8 φ⊆c.tf '' (W∩c.source))
  {x:X} (h3:x∈c.source) :
  (Qg E i₀ c h0 a φ h4 h1 h2).val i₀ x =
   φ (c.tf x)•U3 a (1:Y):=by
 dsimp only [Qg];rw [Kp ⟨h3,h0 h3⟩,E.diag i₀ x (h0 h3),T5]
end Cutoffs
section Pairing
variable {X : Type} [G1 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
def q0 {K:Set X} (J:FC A K) (W:Set X) (k:Fin J.N) : Set Y :=
 (J.f k).tf '' (W∩(J.f k).source)
lemma q2 {K:Set X} (J:FC A K) {W:Set X} (h0:D4 W)
  (k:Fin J.N) : D4 (q0 J W k) :=
 (J.f k).tI h0
def Q3 {K:Set X} (J:FC A K) (k:Fin J.N) : Y→ Y :=
 q1 (J.f k) (A.ch (J.i k))
lemma qm {K:Set X} (J:FC A K) (k:Fin J.N) :
  N4 Y (Q3 J k) (K0 (0:Y) 1):=by
 have h0:K0 (0:Y) 1⊆Qc (J.f k) (A.ch (J.i k)):=fun z hz=>by have hx:=(J.f k).mS hz;exact ⟨(J.f k).iv z,⟨J.sb k hx,hx⟩,(J.f k).right_inv hz⟩
 exact (q3 (J.f k) (A.ch (J.i k))).mono h0
lemma q0r {K:Set X} (J:FC A K) (k:Fin J.N)
  {z:Y} (hz:z∈K0 (0:Y) 1) :
  deriv (Q3 J k) z≠0:=by
 have hx:=(J.f k).mS hz;have h:=qp (J.f k) (A.ch (J.i k)) hx (J.sb k hx)
 rwa [(J.f k).right_inv hz] at h
def q0c {K:Set X} (J:FC A K) (k:Fin J.N) (z:Y) : Y :=
 Complex.ofReal (qz (J.f k) (J.p0 k) z)
lemma q0l {K:Set X} (J:FC A K) (k:Fin J.N) :
  N8 R0 ∞ (q0c J k) :=
 Complex.ofRealCLM.contDiff.comp (J.pS k)
lemma q37 {K:Set X} (J:FC A K) (k:Fin J.N) {z:Y}
  (hz:z∈K0 (0:Y) 1) :
  q0c J k z=(J.p0 k ((J.f k).iv z) : Y):=by
 simp [q0c,qz,hz]
def Q0 {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (u:SS E W) (k:Fin J.N) (z:Y) : Fin r→ Y :=
 u.val (J.i k) ((J.f k).iv z)
def ql {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (α:F0 E W) (k:Fin J.N) (z:Y) : Fin r→ Y :=
 star (deriv (Q3 J k) z) • α.val (J.i k) ((J.f k).iv z)
def qd {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (ψ:SS (qc E) W) (k:Fin J.N) (z:Y) : Fin r→ Y :=
 deriv (Q3 J k) z • ψ.val (J.i k) ((J.f k).iv z)
def q5 {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (η:F0 (qc E) W) (k:Fin J.N) (z:Y) : Fin r→ Y :=
 ((‖deriv (Q3 J k) z‖ ^ 2:R0) : Y) • η.val (J.i k) ((J.f k).iv z)
lemma Qa {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (h4:D4 W) (u:SS E W) (k:Fin J.N) (a:Fin r) :
  N6 R0 ∞ (fun z=>Q0 J u k z a) (q0 J W k):=by
 rintro _ ⟨x,⟨h5,h0⟩,rfl⟩;have h7:x∈(A.ch (J.i k)).source:=J.sb k h0;have hO:D4 (q0 J W k):=q2 J h4 k
 have h6:(fun w=>Q0 J u k w a) =ᶠ[𝓝 ((J.f k).tf x)]
   fun w=>u.val (J.i k) ((A.ch (J.i k)).iv (Q3 J k w)) a:=by
  filter_upwards [hO.mem_nhds ⟨x,⟨h5,h0⟩,rfl⟩] with w hw
  rcases hw with ⟨y,⟨_,h2⟩,rfl⟩
  simp only [Q0,Q3,(J.f k).left_inv h2,
   q8 (J.f k) (A.ch (J.i k)) h2,
   (A.ch (J.i k)).left_inv (J.sb k h2)]
 have h1:N7 R0 ∞ (Q3 J k) ((J.f k).tf x) :=
  ((((qm J k).analyticOnNhd K6).contDiffOn (n := ∞)
   Metric.isOpen_ball.uniqueDiffOn).restrict_scalars R0).contDiffAt
   (Metric.isOpen_ball.mem_nhds ((J.f k).tB h0))
 have h3:N7 R0 ∞ (fun w=>u.val (J.i k) ((A.ch (J.i k)).iv w) a)
   (Q3 J k ((J.f k).tf x)):=by
  rw [Q3,q8 (J.f k) (A.ch (J.i k)) h0]
  exact (u.smooth (J.i k) a).contDiffAt (((A.ch (J.i k)).tI h4).mem_nhds
   ⟨x,⟨h5,h7⟩,rfl⟩)
 exact (h3.comp _ h1).congr_of_eventuallyEq h6 |>.contDiffWithinAt
lemma Qi {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (h2:D4 W) (ψ:SS (qc E) W) (k:Fin J.N) (a:Fin r) :
  N6 R0 ∞ (fun z=>qd J ψ k z a) (q0 J W k):=by
 have h1:q0 J W k⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h3⟩,rfl⟩;exact (J.f k).tB h3
 have h0:N6 R0 ∞ (fun z=>deriv (Q3 J k) z) (q0 J W k) :=
  (((((qm J k).analyticOnNhd K6).deriv).contDiffOn (n := ∞)
   Metric.isOpen_ball.uniqueDiffOn).restrict_scalars R0).mono h1
 exact h0.mul (Qa J h2 ψ k a)
lemma Qt {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (h1:D4 W) (u:SS E W) (k:Fin J.N) (a:Fin r)
  {z:Y} (hz:z∈q0 J W k) :
  dbar (fun w=>Q0 J u k w a) z=ql J (q4 h1 u) k z a:=by
 rcases hz with ⟨x,⟨h4,h0⟩,rfl⟩
 have h7:x∈(A.ch (J.i k)).source:=J.sb k h0;have hO:D4 (q0 J W k):=q2 J h1 k
 have h6:(fun w=>Q0 J u k w a) =ᶠ[𝓝 ((J.f k).tf x)]
   (fun w=>u.val (J.i k) ((A.ch (J.i k)).iv w) a) ∘ Q3 J k:=by
  filter_upwards [hO.mem_nhds ⟨x,⟨h4,h0⟩,rfl⟩] with w hw
  rcases hw with ⟨y,⟨_,h2⟩,rfl⟩
  simp only [Ky,Q0,Q3,(J.f k).left_inv h2,
   q8 (J.f k) (A.ch (J.i k)) h2,
   (A.ch (J.i k)).left_inv (J.sb k h2)]
 rw [qg h6]
 have h3:N3 Y (Q3 J k) ((J.f k).tf x) :=
  (qm J k).differentiableAt
   (Metric.isOpen_ball.mem_nhds ((J.f k).tB h0))
 have h5:N3 R0 (fun w=>u.val (J.i k) ((A.ch (J.i k)).iv w) a)
   (Q3 J k ((J.f k).tf x)):=by
  rw [Q3,q8 (J.f k) (A.ch (J.i k)) h0]
  exact ((u.smooth (J.i k) a).contDiffAt (((A.ch (J.i k)).tI h1).mem_nhds
   ⟨x,⟨h4,h7⟩,rfl⟩)).differentiableAt (by simp)
 rw [q0n h5 h3]
 simp only [ql,q4,U0,B6,(J.f k).left_inv h0,
  Q3,q8 (J.f k) (A.ch (J.i k)) h0]
lemma Qh {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (h1:D4 W) (ψ:SS (qc E) W) (k:Fin J.N) (a:Fin r)
  {z:Y} (hz:z∈q0 J W k) :
  dbar (fun w=>qd J ψ k w a) z=q5 J (q4 h1 ψ) k z a:=by
 rcases hz with ⟨x,⟨h5,h3⟩,rfl⟩
 have h0:N3 Y (fun w=>deriv (Q3 J k) w) ((J.f k).tf x) :=
  (((qm J k).analyticOnNhd K6).deriv).differentiableOn.differentiableAt
   (Metric.isOpen_ball.mem_nhds ((J.f k).tB h3))
 have h4:N3 R0 (fun w=>Q0 J ψ k w a) ((J.f k).tf x) :=
  ((Qa J h1 ψ k a).contDiffAt ((q2 J h1 k).mem_nhds
   ⟨x,⟨h5,h3⟩,rfl⟩)).differentiableAt (by simp)
 have h2:=q1q (h0.restrictScalars R0) h4;rw [qy h0,Le,Kz] at h2
 have h6:dbar (fun w=>qd J ψ k w a) ((J.f k).tf x) =
   deriv (Q3 J k) ((J.f k).tf x) *
    dbar (fun w=>Q0 J ψ k w a) ((J.f k).tf x):=h2
 rw [h6,Qt J h1 ψ k a ⟨x,⟨h5,h3⟩,rfl⟩];simp only [ql,q5,U0,B6];rw [← Kt,Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
lemma q4c {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (α:F0 E W) (k l:Fin J.N) {x:X} (h6:x∈W)
  (h4:x∈(J.f k).source) (h5:x∈(J.f l).source) :
  ql J α k ((J.f k).tf x) =
   star (deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)) •
    (E.g (J.i k) (J.i l) x*ᵥql J α l ((J.f l).tf x)):=by
 have h3:=J.sb k h4;have h0:=J.sb l h5;simp only [ql,(J.f k).left_inv h4,(J.f l).left_inv h5];rw [α.compat (J.i k) (J.i l) x h6 h3 h0,T3,smul_smul,smul_smul];congr 1;rw [← star_mul,← star_mul];congr 1;have h1:=Qx (J.f k) (A.ch (J.i k)) (A.ch (J.i l)) h4 h3 h0;have h2:=Qx (J.f k) (J.f l) (A.ch (J.i l)) h4 h5 h0;simp only [Q3];linear_combination h1.symm.trans h2
lemma q4d {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (ψ:SS (qc E) W) (k l:Fin J.N) {x:X} (h6:x∈W)
  (h4:x∈(J.f k).source) (h5:x∈(J.f l).source) :
  qd J ψ k ((J.f k).tf x) =
   deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x) •
    ((E.g (J.i l) (J.i k) x)ᵀ *ᵥ qd J ψ l ((J.f l).tf x)):=by
 have h3:=J.sb k h4;have h0:=J.sb l h5;simp only [qd,(J.f k).left_inv h4,(J.f l).left_inv h5];rw [ψ.compat (J.i k) (J.i l) x h6 h3 h0];simp only [qc,Matrix.smul_mulVec,T3,smul_smul];congr 1;have h1:=Qx (J.f k) (A.ch (J.i k)) (A.ch (J.i l)) h4 h3 h0;have h2:=Qx (J.f k) (J.f l) (A.ch (J.i l)) h4 h5 h0;simp only [Q3];linear_combination h1.symm.trans h2
lemma q3y {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (η:F0 (qc E) W) (k l:Fin J.N) {x:X} (h8:x∈W)
  (h4:x∈(J.f k).source) (h5:x∈(J.f l).source) :
  q5 J η k ((J.f k).tf x) =
   ((‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:R0) : Y) •
    ((E.g (J.i l) (J.i k) x)ᵀ *ᵥ q5 J η l ((J.f l).tf x)):=by
 have h3:=J.sb k h4;have h0:=J.sb l h5;simp only [q5,(J.f k).left_inv h4,(J.f l).left_inv h5];rw [η.compat (J.i k) (J.i l) x h8 h3 h0];simp only [qc,Matrix.smul_mulVec,T3,smul_smul];congr 1;have h1:=Qx (J.f k) (A.ch (J.i k)) (A.ch (J.i l)) h4 h3 h0;have h2:=Qx (J.f k) (J.f l) (A.ch (J.i l)) h4 h5 h0
 have h6 : ‖deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
   ((A.ch (J.i k)).tf x)‖ ^ 2*‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2 =
   ‖deriv (Q3 J l) ((J.f l).tf x)‖ ^ 2 *
    ‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:=by
  have hn:=Kw (fun c:Y=>‖c‖ ^ 2) (h1.symm.trans h2)
  simpa [Q3,B1,Lk] using hn
 have h7:star (deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
   ((A.ch (J.i k)).tf x)) *
   deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
   ((A.ch (J.i k)).tf x) =
   ((‖deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
   ((A.ch (J.i k)).tf x)‖ ^ 2:R0) : Y):=by
  rw [Ks,Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
 calc
   ((‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2:R0) : Y) *
     (star (deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
       ((A.ch (J.i k)).tf x)) *
       deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
       ((A.ch (J.i k)).tf x))
     = ((‖deriv (q1 (A.ch (J.i k)) (A.ch (J.i l)))
         ((A.ch (J.i k)).tf x)‖ ^ 2 *
         ‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2:R0) : Y):=by rw [h7];push_cast;ring
   _=((‖deriv (Q3 J l) ((J.f l).tf x)‖ ^ 2 *
         ‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:R0) : Y):=by rw [h6]
   _=((‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:R0) : Y) *
         ((‖deriv (Q3 J l) ((J.f l).tf x)‖ ^ 2:R0) : Y):=by push_cast;ring
lemma q11 {G H:Matrix (Fin r) (Fin r) Y} (h0:H*G=1)
  (v w:Fin r→ Y) :
  ∑ a:Fin r,(G*ᵥv) a*(Hᵀ *ᵥ w) a=∑ a:Fin r,v a*w a:=by
 change (G*ᵥv) ⬝ᵥ (Hᵀ *ᵥ w)=v ⬝ᵥ w;rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,T4,h0,T5]
def q01 {K:Set X} (J:FC A K) (W:Set X) {E:HC A r}
  (α:F0 E W) (ψ:SS (qc E) W) : Y :=
 ∑ k:Fin J.N,∫ z in q0 J W k,
  (J.p0 k ((J.f k).iv z) : Y)*∑ a:Fin r,ql J α k z a*qd J ψ k z a
def q4a {K:Set X} (J:FC A K) (W:Set X) {E:HC A r}
  (u:SS E W) (η:F0 (qc E) W) : Y :=
 ∑ k:Fin J.N,∫ z in q0 J W k,
  (J.p0 k ((J.f k).iv z) : Y)*∑ a:Fin r,Q0 J u k z a*q5 J η k z a
theorem q2t [T2Space X] {E:HC A r} {W:Set X} (h3:D4 W)
  (J:FC A (B9 W))
  (u:SS E W) (ψ:SS (qc E) W)
  (vv:Q2 E W u∨Q2 (qc E) W ψ) :
  q01 J W (q4 h3 u) ψ = - q4a J W u (q4 h3 ψ):=by
 have vC:∃ K₀ : Set X,D3 K₀∧K₀⊆W ∧
   ((∀ k:Fin J.N,∀ x∈W,x∈(J.f k).source→ x∉K₀ →
     Q0 J u k ((J.f k).tf x)=0) ∨
    (∀ k:Fin J.N,∀ x∈W,x∈(J.f k).source→ x∉K₀ →
     qd J ψ k ((J.f k).tf x)=0)):=by
  rcases vv with ⟨K₀,vf,vb,h0⟩ | ⟨K₀,vf,vb,h0⟩
  · refine ⟨K₀,vf,vb,Or.inl fun k x h7 h4 vk => ?_⟩
    simp [Q0,(J.f k).left_inv h4,h0 (J.i k) x h7 (J.sb k h4) vk]
  · refine ⟨K₀,vf,vb,Or.inr fun k x h7 h4 vk => ?_⟩
    simp [qd,(J.f k).left_inv h4,h0 (J.i k) x h7 (J.sb k h4) vk]
 obtain ⟨K₀,vh,vz,hl⟩:=vC;obtain ⟨O_pou,_,hG,hY⟩:=J.ps
 have hm:∀ x∈W,∑ l:Fin J.N,J.p0 l x=1 :=
  fun x hx=>hY x (hG (Kg hx))
 have hk:∀ k:Fin J.N,∃ Kc:Set Y,D3 Kc∧Kc⊆q0 J W k ∧
   Kc=(J.f k).tf '' (K₀∩(J.f k).cS (3 / 4)):=fun k=>by
  let Kx:=K₀∩(J.f k).cS (3 / 4)
  have vo:D3 Kx:=vh.inter_right ((J.f k).iCs (by norm_num)).isClosed
  have v0:Kx⊆W∩(J.f k).source:=fun x ⟨h1,h2⟩ =>
   ⟨vz h1,q6 (J.f k) (by norm_num) h2⟩
  exact ⟨(J.f k).tf '' Kx,
   vo.image_of_continuousOn ((J.f k).continuousOn_toFun.mono (v0.trans W4)),
   W7 v0,rfl⟩
 have hF:∀ k:Fin J.N,
   ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,ql J (q4 h3 u) k z a*qd J ψ k z a =
   - (∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
     ∑ a:Fin r,Q0 J u k z a*q5 J (q4 h3 ψ) k z a) -
   ∫ z in q0 J W k,dbar (q0c J k) z *
     ∑ a:Fin r,Q0 J u k z a*qd J ψ k z a:=by
  intro k;obtain ⟨Kc,h6,h5,hh⟩:=hk k
  obtain ⟨β,Vc,hy,v1,hβ_cd,hβ_supp,hβ_sub,hβ_one⟩ :=
   q2q h6 (q2 J h3 k) h5
  have hu:∀(f:Y→ Y),N6 R0 ∞ f (q0 J W k) →
    N8 R0 ∞ (fun z=>(β z:Y)*f z):=fun f hf=>by
   rw [contDiff_iff_contDiffAt];intro z
   by_cases hz:z∈B8 β
   · exact (Complex.ofRealCLM.contDiff.comp hβ_cd).contDiffAt.mul
      (hf.contDiffAt ((q2 J h3 k).mem_nhds (hβ_sub hz)))
   · have hc:(fun w=>(β w:Y)*f w) =ᶠ[𝓝 z] fun _=>0:=by
      filter_upwards [(Ki β).isOpen_compl.mem_nhds hz] with w hw
      simp [B7 hw]
     exact contDiffAt_const.congr_of_eventuallyEq hc
  have hd:∀ z∈q0 J W k,q0c J k z=(J.p0 k ((J.f k).iv z) : Y):=by rintro _ ⟨x,⟨_,h4⟩,rfl⟩;exact q37 J k ((J.f k).tB h4)
  have hg:∀(a:Fin r) (z:Y),z∈q0 J W k→ z∉Kc →
    (q0c J k z=0∧dbar (q0c J k) z=0) ∨
     (Q0 J u k z a=0∧dbar (fun w=>Q0 J u k w a) z=0) ∨
     (qd J ψ k z a=0∧dbar (fun w=>qd J ψ k w a) z=0):=by
   rintro a z ⟨x,⟨h7,h4⟩,rfl⟩ ha
   by_cases hxcl:x∈(J.f k).cS (3 / 4)
   · have h8:x∉K₀ := fun h=>ha (hh ▸ ⟨x,⟨h,hxcl⟩,rfl⟩)
     have hO:D4 ((J.f k).tf '' ((W \ K₀)∩(J.f k).source)) :=
      (J.f k).tI (h3.sdiff vh.isClosed)
     rcases hl with hJ | hψ0
     · right;left
       have hc:(fun w=>Q0 J u k w a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
        filter_upwards [hO.mem_nhds ⟨x,⟨⟨h7,h8⟩,h4⟩,rfl⟩] with w hw
        rcases hw with ⟨y,⟨⟨hP,hS⟩,hi⟩,rfl⟩
        exact Kv (hJ k y hP hi hS) a
       exact ⟨hc.self_of_nhds,by rw [qg hc,Qn]⟩
     · right;right
       have hc:(fun w=>qd J ψ k w a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
        filter_upwards [hO.mem_nhds ⟨x,⟨⟨h7,h8⟩,h4⟩,rfl⟩] with w hw
        rcases hw with ⟨y,⟨⟨hP,hS⟩,hi⟩,rfl⟩
        exact Kv (hψ0 k y hP hi hS) a
       exact ⟨hc.self_of_nhds,by rw [qg hc,Qn]⟩
   · left
     have hO:D4 ((J.f k).tf '' (((J.f k).cS (3 / 4))ᶜ∩(J.f k).source)) :=
      (J.f k).tI ((J.f k).iCs (by norm_num)).isClosed.isOpen_compl
     have hc:q0c J k =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
      filter_upwards [hO.mem_nhds ⟨x,⟨hxcl,h4⟩,rfl⟩] with w hw
      rcases hw with ⟨y,⟨hr,hi⟩,rfl⟩
      rw [q37 J k ((J.f k).tB hi),(J.f k).left_inv hi,
       J.pz k y hr];simp
     exact ⟨hc.self_of_nhds,by rw [qg hc,Qn]⟩
  have ht:M8 (fun z=>(J.p0 k ((J.f k).iv z) : Y)) (q0 J W k) :=
   (q0l J k).continuous.continuousOn.congr (fun z hz=>(hd z hz).symm)
  have hI:M8 (dbar (q0c J k)) (q0 J W k) :=
   (q10 (q0l J k)).continuousOn
  have vs:∀ a:Fin r,U7 (fun z=>(J.p0 k ((J.f k).iv z) : Y) *
    (ql J (q4 h3 u) k z a*qd J ψ k z a)) (q0 J W k) U6:=fun a=>by
   refine qa (q2 J h3 k) h6 h5 ?_ ?_
   · have vn:M8 (fun z=>ql J (q4 h3 u) k z a) (q0 J W k) :=
      (qh (q2 J h3 k) (Qa J h3 u k a)).congr
       (fun z hz=>(Qt J h3 u k a hz).symm)
     exact ht.mul (vn.mul (Qi J h3 ψ k a).continuousOn)
   · intro z hz ha
     rw [← hd z hz,← Qt J h3 u k a hz]
     rcases hg a z hz ha with ⟨h1,_⟩ | ⟨_,h1⟩ | ⟨h1,_⟩ <;> simp [h1]
  have hZ:∀ a:Fin r,U7 (fun z=>(J.p0 k ((J.f k).iv z) : Y) *
    (Q0 J u k z a*q5 J (q4 h3 ψ) k z a)) (q0 J W k) U6:=fun a=>by
   refine qa (q2 J h3 k) h6 h5 ?_ ?_
   · have vn:M8 (fun z=>q5 J (q4 h3 ψ) k z a) (q0 J W k) :=
      (qh (q2 J h3 k) (Qi J h3 ψ k a)).congr
       (fun z hz=>(Qh J h3 ψ k a hz).symm)
     exact ht.mul ((Qa J h3 u k a).continuousOn.mul vn)
   · intro z hz ha
     rw [← hd z hz,← Qh J h3 ψ k a hz]
     rcases hg a z hz ha with ⟨h1,_⟩ | ⟨h1,_⟩ | ⟨_,h1⟩ <;> simp [h1]
  have v2:∀ a:Fin r,U7 (fun z=>dbar (q0c J k) z *
    (Q0 J u k z a*qd J ψ k z a)) (q0 J W k) U6:=fun a=>by
   refine qa (q2 J h3 k) h6 h5
    (hI.mul ((Qa J h3 u k a).continuousOn.mul (Qi J h3 ψ k a).continuousOn)) ?_
   intro z hz ha
   rcases hg a z hz ha with ⟨_,h1⟩ | ⟨h1,_⟩ | ⟨h1,_⟩ <;> simp [h1]
  have hN:∀ a:Fin r,
    ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
      (ql J (q4 h3 u) k z a*qd J ψ k z a) =
    - (∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
      (Q0 J u k z a*q5 J (q4 h3 ψ) k z a)) -
    ∫ z in q0 J W k,dbar (q0c J k) z*(Q0 J u k z a*qd J ψ k z a):=by
   intro a;let Ua:Y→ Y:=fun z=>(β z:Y)*Q0 J u k z a;let Va:Y→ Y:=fun z=>(β z:Y)*(q0c J k z*qd J ψ k z a);have va:N8 R0 ∞ Ua:=hu _ (Qa J h3 u k a);have vl:N8 R0 ∞ Va:=hu _ ((q0l J k).contDiffOn.mul (Qi J h3 ψ k a));have hX:G0 Ua:=(hβ_supp.comp_left Complex.ofReal_zero).mul_right
   have v9:=q0o
    (va.of_le (WithTop.coe_le_coe.mpr le_top))
    (vl.of_le (WithTop.coe_le_coe.mpr le_top)) (Or.inl hX)
   have hs:∀ z∈Kc,Ua =ᶠ[𝓝 z] (fun w=>Q0 J u k w a) ∧
     Va =ᶠ[𝓝 z] (fun w=>q0c J k w*qd J ψ k w a):=fun z hz =>
    ⟨by filter_upwards [hy.mem_nhds (v1 hz)] with w hw;simp [Ua,hβ_one w hw],
     by filter_upwards [hy.mem_nhds (v1 hz)] with w hw;simp [Va,hβ_one w hw]⟩
   have hb:∀ z,z∉Kc→ dbar Ua z*Va z=0∧Ua z*dbar Va z=0:=by
    intro z ha
    by_cases hq:z∈q0 J W k
    · have ve:N3 R0 (fun w=>(β w:Y)) z :=
       (Complex.ofRealCLM.contDiff.comp hβ_cd).differentiable (by simp) z
      have hE:N3 R0 (q0c J k) z:=(q0l J k).differentiable (by simp) z
      have vH:N3 R0 (fun w=>Q0 J u k w a) z :=
       ((Qa J h3 u k a).contDiffAt ((q2 J h3 k).mem_nhds hq)).differentiableAt (by simp)
      have hH:N3 R0 (fun w=>qd J ψ k w a) z :=
       ((Qi J h3 ψ k a).contDiffAt ((q2 J h3 k).mem_nhds hq)).differentiableAt (by simp)
      have vG:dbar Ua z=dbar (fun w=>(β w:Y)) z*Q0 J u k z a +
        (β z:Y)*dbar (fun w=>Q0 J u k w a) z:=q1q ve vH
      have vx:dbar Va z=dbar (fun w=>(β w:Y)) z*(q0c J k z*qd J ψ k z a) +
        (β z:Y)*(dbar (q0c J k) z*qd J ψ k z a +
         q0c J k z*dbar (fun w=>qd J ψ k w a) z):=by
       have vj:N3 R0 (fun w=>q0c J k w*qd J ψ k w a) z:=hE.mul hH;change dbar (fun w=>(β w:Y)*(q0c J k w*qd J ψ k w a)) z=_;rw [q1q ve vj,q1q hE hH]
      rcases hg a z hq ha with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact ⟨by simp [Va,h1],by rw [vx,h1,h2];ring⟩
      · exact ⟨by rw [vG,h1,h2];ring,by simp [Ua,h1]⟩
      · exact ⟨by simp [Va,h1],by rw [vx,h1,h2];ring⟩
    · have v3:z∉B8 β := fun h=>hq (hβ_sub h)
      have ho:Ua =ᶠ[𝓝 z] fun _=>0:=by
       filter_upwards [(Ki β).isOpen_compl.mem_nhds v3] with w hw
       simp [Ua,B7 hw]
      exact ⟨by rw [qg ho,Qn,Le],by rw [ho.self_of_nhds,Le]⟩
   have vB : ∫ z:Y,dbar Ua z*Va z =
     ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
      (ql J (q4 h3 u) k z a*qd J ψ k z a):=by
    rw [← setIntegral_univ,qk MeasurableSet.univ
     (Lq _) (fun z _ hq=>(hb z (fun h=>hq (h5 h))).1)]
    refine V1 (q2 J h3 k).measurableSet fun z hz => ?_
    by_cases ha:z∈Kc
    · obtain ⟨ho,hW⟩:=hs z ha
      rw [qg ho,hW.self_of_nhds,Qt J h3 u k a hz];dsimp only;rw [hd z hz];ring
    · rw [(hb z ha).1,← hd z hz,← Qt J h3 u k a hz]
      rcases hg a z hz ha with ⟨h1,_⟩ | ⟨_,h1⟩ | ⟨h1,_⟩ <;> simp [h1]
   have vy : ∫ z:Y,Ua z*dbar Va z =
     (∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
      (Q0 J u k z a*q5 J (q4 h3 ψ) k z a)) +
     ∫ z in q0 J W k,dbar (q0c J k) z*(Q0 J u k z a*qd J ψ k z a):=by
    rw [← V6 (hZ a) (v2 a),← setIntegral_univ,
     qk MeasurableSet.univ (Lq _)
      (fun z _ hq=>(hb z (fun h=>hq (h5 h))).2)]
    refine V1 (q2 J h3 k).measurableSet fun z hz => ?_
    by_cases ha:z∈Kc
    · obtain ⟨ho,hW⟩:=hs z ha
      have hE:N3 R0 (q0c J k) z:=(q0l J k).differentiable (by simp) z
      have hH:N3 R0 (fun w=>qd J ψ k w a) z :=
       ((Qi J h3 ψ k a).contDiffAt ((q2 J h3 k).mem_nhds hz)).differentiableAt (by simp)
      rw [ho.self_of_nhds,qg hW,q1q hE hH,
       Qh J h3 ψ k a hz,hd z hz];ring
    · rw [(hb z ha).2,← hd z hz,← Qh J h3 ψ k a hz]
      rcases hg a z hz ha with ⟨h1,h2⟩ | ⟨h1,_⟩ | ⟨h1,h2⟩
      · simp [h1,h2]
      · simp [h1]
      · simp [h1,h2]
   rw [vB,vy] at v9;linear_combination v9
  have hA : ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,ql J (q4 h3 u) k z a*qd J ψ k z a =
    ∑ a:Fin r,∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
     (ql J (q4 h3 u) k z a*qd J ψ k z a):=by
   simp_rw [Z6];exact integral_finsetSum _ fun a _=>vs a
  have hB : ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,Q0 J u k z a*q5 J (q4 h3 ψ) k z a =
    ∑ a:Fin r,∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
     (Q0 J u k z a*q5 J (q4 h3 ψ) k z a):=by
   simp_rw [Z6];exact integral_finsetSum _ fun a _=>hZ a
  have hC : ∫ z in q0 J W k,dbar (q0c J k) z *
    ∑ a:Fin r,Q0 J u k z a*qd J ψ k z a =
    ∑ a:Fin r,∫ z in q0 J W k,dbar (q0c J k) z *
     (Q0 J u k z a*qd J ψ k z a):=by
   simp_rw [Z6];exact integral_finsetSum _ fun a _=>v2 a
  rw [hA,hB,hC];simp_rw [hN,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
 have hn : ∑ k:Fin J.N,∫ z in q0 J W k,
   dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a=0:=by
  have he:∀ k l:Fin J.N,
    N6 R0 ∞ (fun w=>(J.p0 k ((J.f l).iv w) : Y)) (K0 (0:Y) 1):=by
   intro k l w hw;have hx:=(J.f l).mS hw
   have hc:(fun z=>(J.p0 k ((J.f l).iv z) : Y)) =ᶠ[𝓝 w]
     fun z=>(J.p0 k ((A.ch (J.i l)).iv (Q3 J l z)) : Y):=by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
    have vD:=(J.f l).mS hz
    simp only [Q3,q1,(J.f l).right_inv hz,
     (A.ch (J.i l)).left_inv (J.sb l vD)]
   have v8:N7 R0 ∞ (Q3 J l) w :=
    ((((qm J l).analyticOnNhd K6).contDiffOn (n := ∞)
     Metric.isOpen_ball.uniqueDiffOn).restrict_scalars R0).contDiffAt (Metric.isOpen_ball.mem_nhds hw)
   have vr:N7 R0 ∞ (fun z=>(J.p0 k ((A.ch (J.i l)).iv z) : Y))
     (Q3 J l w) :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (J.pC k (J.i l))).contDiffAt
     (Metric.isOpen_ball.mem_nhds ((A.ch (J.i l)).tB (J.sb l hx)))
   exact (vr.comp w v8).congr_of_eventuallyEq hc |>.contDiffWithinAt
  have hD:∀ k l:Fin J.N,
    ∫ z in q0 J W k,(J.p0 l ((J.f k).iv z) : Y) *
      (dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a) =
    ∫ w in q0 J W l,(J.p0 l ((J.f l).iv w) : Y) *
      (dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w *
       ∑ a:Fin r,Q0 J u l w a*qd J ψ l w a):=by
   intro k l;let Sk:=(J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source);let Sl:=(J.f l).tf '' ((W∩(J.f k).source)∩(J.f l).source);have vI:D4 Sk:=(J.f k).tI (h3.inter (J.f l).iO);have vc:D4 Sl:=(J.f l).tI (h3.inter (J.f k).iO);have v4:Sk⊆q0 J W k:=W7 fun _ h=>⟨h.1.1,h.2⟩;have v6:Sl⊆q0 J W l:=W7 fun _ h=>⟨h.1.1,h.2⟩
   have hL : ∫ z in q0 J W k,(J.p0 l ((J.f k).iv z) : Y) *
      (dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a) =
     ∫ z in Sk,(J.p0 l ((J.f k).iv z) : Y) *
      (dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a):=by
    refine qk (q2 J h3 k).measurableSet v4 ?_
    rintro z ⟨x,⟨h7,h4⟩,rfl⟩ vp
    have hp:x∉(J.f l).cS (3 / 4):=fun vm =>
     vp ⟨x,⟨⟨h7,q6 (J.f l) (by norm_num) vm⟩,h4⟩,rfl⟩
    rw [(J.f k).left_inv h4,J.pz l x hp];simp
   have hR : ∫ w in q0 J W l,(J.p0 l ((J.f l).iv w) : Y) *
      (dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w *
       ∑ a:Fin r,Q0 J u l w a*qd J ψ l w a) =
     ∫ w in Sl,(J.p0 l ((J.f l).iv w) : Y) *
      (dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w *
       ∑ a:Fin r,Q0 J u l w a*qd J ψ l w a):=by
    refine qk (q2 J h3 l).measurableSet v6 ?_
    rintro w ⟨x,⟨h7,h9⟩,rfl⟩ vt
    have hp:x∉(J.f k).cS (3 / 4):=fun vm =>
     vt ⟨x,⟨⟨h7,q6 (J.f k) (by norm_num) vm⟩,h9⟩,rfl⟩
    have hO:D4 ((J.f l).tf '' (((J.f k).cS (3 / 4))ᶜ∩(J.f l).source)) :=
     (J.f l).tI ((J.f k).iCs (by norm_num)).isClosed.isOpen_compl
    have hc:(fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) =ᶠ[𝓝 ((J.f l).tf x)] fun _=>0:=by
     filter_upwards [hO.mem_nhds ⟨x,⟨hp,h9⟩,rfl⟩] with ζ hζ
     rcases hζ with ⟨y,⟨hr,hv⟩,rfl⟩
     rw [(J.f l).left_inv hv,J.pz k y hr];simp
    rw [qg hc,Qn];simp
   rw [hL,hR,qr (J.f l) (J.f k) h3]
   refine V1 vc.measurableSet fun w hw => ?_
   rcases hw with ⟨x,⟨⟨h7,h4⟩,h9⟩,rfl⟩
   have hM:=q8 (J.f l) (J.f k) h9
   have hQ:N3 Y (q1 (J.f l) (J.f k)) ((J.f l).tf x) :=
    (q3 _ _).differentiableAt
     ((Q5 _ _).mem_nhds (q7 _ _ h9 h4))
   have hU:dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) ((J.f l).tf x) =
     star (deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x)) *
      dbar (q0c J k) ((J.f k).tf x):=by
    have hc:(fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) =ᶠ[𝓝 ((J.f l).tf x)]
      (q0c J k) ∘ q1 (J.f l) (J.f k):=by
     filter_upwards [vc.mem_nhds ⟨x,⟨⟨h7,h4⟩,h9⟩,rfl⟩] with ζ hζ
     rcases hζ with ⟨y,⟨⟨_,hi⟩,hv⟩,rfl⟩
     simp only [Ky,q8 (J.f l) (J.f k) hv,
      q37 J k ((J.f k).tB hi),(J.f k).left_inv hi,(J.f l).left_inv hv]
    rw [qg hc,
     q0n ((q0l J k).differentiable (by simp) _) hQ,hM]
   have hV : ∑ a:Fin r,Q0 J u k ((J.f k).tf x) a *
      qd J ψ k ((J.f k).tf x) a =
     deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x) *
      ∑ a:Fin r,Q0 J u l ((J.f l).tf x) a*qd J ψ l ((J.f l).tf x) a:=by
    have vu:Q0 J u k ((J.f k).tf x) =
      E.g (J.i k) (J.i l) x*ᵥQ0 J u l ((J.f l).tf x):=by
     simp only [Q0,(J.f k).left_inv h4,(J.f l).left_inv h9];exact u.compat (J.i k) (J.i l) x h7 (J.sb k h4) (J.sb l h9)
    rw [vu,q4d J ψ k l h7 h4 h9]
    have vw : ∑ a:Fin r,(E.g (J.i k) (J.i l) x*ᵥQ0 J u l ((J.f l).tf x)) a *
       (deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x) •
        ((E.g (J.i l) (J.i k) x)ᵀ *ᵥ qd J ψ l ((J.f l).tf x))) a =
      deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x) *
       ∑ a:Fin r,(E.g (J.i k) (J.i l) x*ᵥQ0 J u l ((J.f l).tf x)) a *
        ((E.g (J.i l) (J.i k) x)ᵀ *ᵥ qd J ψ l ((J.f l).tf x)) a:=by
     rw [Z6];refine Z5 rfl fun a _=>by simp only [U0,B6];ring
    rw [vw,q11 (E.mul_inv_eq_one (J.sb l h9) (J.sb k h4))]
   have v7:deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x) *
     deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x)=1:=by
    rw [← Qx (J.f l) (J.f k) (J.f l) h9 h4 h9,
     q1n (J.f l) h9]
   have hT:((‖deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x)‖ ^ 2:R0) : Y) =
     deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x) *
      star (deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x)):=by
    rw [Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
   rw [hM,(J.f k).left_inv h4,(J.f l).left_inv h9,hV,hU,Lu,hT]
   linear_combination (J.p0 l x:Y)*dbar (q0c J k) ((J.f k).tf x) *
    star (deriv (q1 (J.f l) (J.f k)) ((J.f l).tf x)) *
    (∑ a:Fin r,Q0 J u l ((J.f l).tf x) a*qd J ψ l ((J.f l).tf x) a)*v7
  have vg:∀ k:Fin J.N,
    ∫ z in q0 J W k,dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a =
    ∑ l:Fin J.N,∫ z in q0 J W k,(J.p0 l ((J.f k).iv z) : Y) *
      (dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a):=by
   intro k;obtain ⟨Kc,h6,h5,hh⟩:=hk k
   have hj:q0 J W k⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h4⟩,rfl⟩;exact (J.f k).tB h4
   have vd:Set.EqOn
     (fun z=>dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a)
     (fun z=>∑ l:Fin J.N,(J.p0 l ((J.f k).iv z) : Y) *
      (dbar (q0c J k) z*∑ a:Fin r,Q0 J u k z a*qd J ψ k z a))
     (q0 J W k):=by
    rintro _ ⟨x,⟨h7,h4⟩,rfl⟩;dsimp only;rw [← Z7,← Complex.ofReal_sum];simp [(J.f k).left_inv h4,hm x h7]
   rw [V1 (q2 J h3 k).measurableSet vd]
   refine integral_finsetSum _ fun l _ =>
    qa (q2 J h3 k) h6 h5 ?_ ?_
   · exact ((he l k).continuousOn.mono hj).mul
      ((q10 (q0l J k)).continuousOn.mul
       (continuousOn_finset_sum _ fun a _ =>
        (Qa J h3 u k a).continuousOn.mul (Qi J h3 ψ k a).continuousOn))
   · rintro _ ⟨x,⟨h7,h4⟩,rfl⟩ ha
     by_cases hxcl:x∈(J.f k).cS (3 / 4)
     · have h8:x∉K₀ := fun h=>ha (hh ▸ ⟨x,⟨h,hxcl⟩,rfl⟩)
       rcases hl with hJ | hψ0
       · simp [hJ k x h7 h4 h8]
       · simp [hψ0 k x h7 h4 h8]
     · have hO:D4 ((J.f k).tf '' (((J.f k).cS (3 / 4))ᶜ∩(J.f k).source)) :=
        (J.f k).tI ((J.f k).iCs (by norm_num)).isClosed.isOpen_compl
       have hc:q0c J k =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
        filter_upwards [hO.mem_nhds ⟨x,⟨hxcl,h4⟩,rfl⟩] with w hw
        rcases hw with ⟨y,⟨hr,hi⟩,rfl⟩
        rw [q37 J k ((J.f k).tB hi),(J.f k).left_inv hi,
         J.pz k y hr];simp
       rw [qg hc,Qn];simp
  simp_rw [vg,hD]
  rw [Finset.sum_comm]
  refine W1 fun l _ => ?_
  obtain ⟨Kc,h6,h5,hh⟩:=hk l
  have hj:q0 J W l⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h9⟩,rfl⟩;exact (J.f l).tB h9
  have vi:∀ k:Fin J.N,U7 (fun w=>(J.p0 l ((J.f l).iv w) : Y) *
    (dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w *
     ∑ a:Fin r,Q0 J u l w a*qd J ψ l w a)) (q0 J W l) U6:=fun k =>
   qa (q2 J h3 l) h6 h5
    (((he l l).continuousOn.mono hj).mul
     (((qh K6 (he k l)).mono hj).mul
      (continuousOn_finset_sum _ fun a _ =>
       (Qa J h3 u l a).continuousOn.mul (Qi J h3 ψ l a).continuousOn)))
    (by
     rintro _ ⟨x,⟨h7,h9⟩,rfl⟩ vF
     by_cases hxcl:x∈(J.f l).cS (3 / 4)
     · have h8:x∉K₀ := fun h=>vF (hh ▸ ⟨x,⟨h,hxcl⟩,rfl⟩)
       rcases hl with hJ | hψ0
       · simp [hJ l x h7 h9 h8]
       · simp [hψ0 l x h7 h9 h8]
     · rw [(J.f l).left_inv h9,J.pz l x hxcl];simp)
  rw [← integral_finsetSum _ fun k _=>vi k]
  refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
  have hK : ∑ k:Fin J.N,dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w=0:=by
   have v5:∀ k:Fin J.N,N3 R0 (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w :=
    fun k=>((he k l).contDiffAt (Metric.isOpen_ball.mem_nhds (hj hw))).differentiableAt (by simp)
   have vE : ∑ k:Fin J.N,dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w =
     dbar (fun ζ => ∑ k:Fin J.N,(J.p0 k ((J.f l).iv ζ) : Y)) w:=by
    unfold dbar;rw [fderiv_fun_sum (fun k _=>v5 k)];simp only [FunLike.coe_sum,Ls,Z6];rw [← Finset.sum_add_distrib,Z6]
   rw [vE]
   have vA:(fun ζ => ∑ k:Fin J.N,(J.p0 k ((J.f l).iv ζ) : Y)) =ᶠ[𝓝 w] fun _=>(1:Y):=by
    filter_upwards [(q2 J h3 l).mem_nhds hw] with ζ hζ
    rcases hζ with ⟨y,⟨hP,hv⟩,rfl⟩
    rw [← Complex.ofReal_sum,(J.f l).left_inv hv,hm y hP];simp
   rw [qg vA,Qn]
  have vq:∀ S:Y,∑ k:Fin J.N,(J.p0 l ((J.f l).iv w) : Y) *
    (dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w*S) =
    (J.p0 l ((J.f l).iv w) : Y) *
     (∑ k:Fin J.N,dbar (fun ζ => (J.p0 k ((J.f l).iv ζ) : Y)) w)*S:=by
   intro S;rw [Z6,Z7]
   refine Z5 rfl fun k _=>by ring
  rw [vq,hK];ring
 unfold q01 q4a
 simp_rw [hF,Finset.sum_sub_distrib,Finset.sum_neg_distrib]
 rw [hn,Lg]
end Pairing
section TheoremU
variable {X : Type} [G1 X] [T2Space X] [G4 X]
 [G2 Y X] [G5 𝓘(Y,Y) ω X]
variable {A : HA X} {r : ℕ}
def q0f {K:Set X} (J:FC A K) (W:Set X) {E:HC A r}
  (ψ:SS E W) : R0 :=
 ∑ k:Fin J.N,∫ z in q0 J W k,
  J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖Q0 J ψ k z a‖ ^ 2
def q02 {K:Set X} (J:FC A K) {W:Set X} (h0:D4 W)
  {E:HC A r} (ψ:SS E W) : R0 :=
 ∑ k:Fin J.N,∫ z in q0 J W k,
  J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖ql J (q4 h0 ψ) k z a‖ ^ 2
lemma q4l {K:Set X} (J:FC A K) {W:Set X} (h0:D4 W)
  {E:HC A r} (ψ:SS E W) : 0≤ q0f J W ψ :=
 Z3 fun k _=>M2 (q2 J h0 k).measurableSet fun _ _ =>
  B4 (J.pn k _) (Z3 fun _ _=>G8 _)
lemma q4b {K:Set X} (J:FC A K) {W:Set X} (h0:D4 W)
  {E:HC A r} (ψ:SS E W) : 0≤ q02 J h0 ψ :=
 Z3 fun k _=>M2 (q2 J h0 k).measurableSet fun _ _ =>
  B4 (J.pn k _) (Z3 fun _ _=>G8 _)
lemma q41 {K:Set X} (J:FC A K) (W:Set X) {E:HC A r}
  (c:R0) (ψ:SS E W) :
  q0f J W (Qs (c:Y) ψ)=c ^ 2*q0f J W ψ := by
 unfold q0f;rw [Z6]
 refine Z5 rfl fun k _ => ?_
 rw [← V8];congr 1;ext z
 simp only [Q0,Qs,U0,B6,B1,
  L3,Real.norm_eq_abs,Lk,sq_abs,← Z6];ring
lemma q3z {K:Set X} (J:FC A K) {W:Set X} (h0:D4 W)
  {E:HC A r} (c:R0) (ψ:SS E W) :
  q02 J h0 (Qs (c:Y) ψ)=c ^ 2*q02 J h0 ψ := by
 unfold q02;rw [Z6]
 refine Z5 rfl fun k _ => ?_
 rw [← V8]
 refine V1 (q2 J h0 k).measurableSet fun z hz => ?_
 have h1:∀ a:Fin r,
   ‖ql J (q4 h0 (Qs (c:Y) ψ)) k z a‖ ^ 2 =
    c ^ 2*‖ql J (q4 h0 ψ) k z a‖ ^ 2:=fun a=>by
  rw [← Qt J h0 (Qs (c:Y) ψ) k a hz,← Qt J h0 ψ k a hz]
  have h2:N3 R0 (fun w=>Q0 J ψ k w a) z :=
   ((Qa J h0 ψ k a).contDiffAt ((q2 J h0 k).mem_nhds hz)).differentiableAt (by simp)
  change ‖dbar (fun w=>(c:Y)*Q0 J ψ k w a) z‖ ^ 2=_;rw [q3j (c:Y) h2,B1,L3,Real.norm_eq_abs,Lk,sq_abs]
 simp_rw [h1,← Z6];ring
lemma q13 (G:Matrix (Fin r) (Fin r) Y) (v:Fin r→ Y) :
  ∑ a:Fin r,‖(G*ᵥv) a‖ ^ 2≤ (∑ a:Fin r,∑ b:Fin r,‖G a b‖ ^ 2)*∑ b:Fin r,‖v b‖ ^ 2:=by
 rw [Z7]
 refine Z4 fun a _ => ?_
 have h1 : ‖(G*ᵥv) a‖≤ ∑ b:Fin r,‖G a b‖ * ‖v b‖ := by change ‖∑ b:Fin r,G a b*v b‖≤ _;exact (Kd _ _).trans_eq (Z5 rfl fun b _=>B1 _ _)
 exact (pow_le_pow_left₀ (B3 _) h1 2).trans
  (Finset.sum_mul_sq_le_sq_mul_sq W0 (fun b=>‖G a b‖) (fun b=>‖v b‖))
lemma q0v {B:Set Y} (h2:D4 B) {f:Y→ Y}
  (hf:M8 f B) (h1:U7 (fun z=>‖f z‖ ^ 2) B U6)
  (h0 : ∫ z in B,‖f z‖ ^ 2=0) :
  ∀ z∈B,f z=0:=by
 have h3:∀ᵐ z ∂(volume.restrict B),‖f z‖ ^ 2=0 :=
  (M5 (fun _=>G8 _) h1).mp h0
 exact fun z hz=>q03 h2 hf continuousOn_const
  (h3.mono fun w hw=>norm_eq_zero.mp (sq_eq_zero_iff.mp hw)) hz
lemma q33 (E:HC A r) {W:Set X} (h4:D4 W)
  (J:FC A (B9 W)) :
  ∃ C_g C_gJ:R0,0≤ C_g∧0≤ C_gJ ∧
   ∀(ψ:SS E W) (hi:Q2 E W ψ) (k:Fin J.N),
    (∫ z in K0 (0:Y) (15 / 16),∑ a:Fin r,‖Q0 J (q0q h4 ψ hi) k z a‖ ^ 2 ≤
     C_gJ*q0f J W ψ) ∧
    (∫ z in K0 (0:Y) (15 / 16),∑ a:Fin r,
     ‖dbar (fun w=>Q0 J (q0q h4 ψ hi) k w a) z‖ ^ 2 ≤
     C_g*q02 J h4 ψ):=by
 obtain ⟨O_pou,_,hv,hG⟩:=J.ps
 have hf:∀ x∈W,∑ l:Fin J.N,J.p0 l x=1 :=
  fun x hx=>hG x (hv (Kg hx))
 have ho:∀ k l:Fin J.N,∃ M_g M_J:R0,0≤ M_g∧0≤ M_J ∧
   ∀ x∈(J.f k).cS (15 / 16)∩(J.f l).cS (3 / 4),
    (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i k) (J.i l) x a b‖ ^ 2)≤ M_g ∧
    1≤ M_J*‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:=by
  intro k l;let Kkl:=(J.f k).cS (15 / 16)∩(J.f l).cS (3 / 4)
  have hT:D3 Kkl:=((J.f k).iCs (by norm_num)).inter_right
   ((J.f l).iCs (by norm_num)).isClosed
  have h5:Kkl⊆(J.f k).source:=fun _ h=>q6 _ (by norm_num) h.1
  have he:Kkl⊆(J.f l).source:=fun _ h=>q6 _ (by norm_num) h.2
  let Kc:=(J.f k).tf '' Kkl;have hJ:D3 Kc:=hT.image_of_continuousOn ((J.f k).continuousOn_toFun.mono h5)
  have hN:Kc⊆Qc (J.f k) (J.f l):=by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h5 hx) (he hx)
  have hQ:M8 (fun z=>∑ a:Fin r,∑ b:Fin r,
    ‖E.g (J.i k) (J.i l) ((J.f k).iv z) a b‖ ^ 2) Kc:=by
   refine N0 _ fun a _=>N0 _ fun b _ => ?_
   have h1:M8 (fun z=>E.g (J.i k) (J.i l)
     ((A.ch (J.i k)).iv (Q3 J k z)) a b) Kc :=
    (E.holo (J.i k) (J.i l) a b).continuousOn.comp
     ((qm J k).continuousOn.mono (by
      rintro _ ⟨x,hx,rfl⟩;exact (J.f k).tB (h5 hx)))
     (by
      rintro _ ⟨x,hx,rfl⟩;rw [Q3,q8 (J.f k) (A.ch (J.i k)) (h5 hx)]
      exact q7 _ _ (J.sb k (h5 hx)) (J.sb l (he hx)))
   refine ((h1.congr ?_).norm).pow 2
   rintro _ ⟨x,hx,rfl⟩
   simp only [(J.f k).left_inv (h5 hx),Q3,
    q8 (J.f k) (A.ch (J.i k)) (h5 hx),
    (A.ch (J.i k)).left_inv (J.sb k (h5 hx))]
  have hP:M8 (fun z=>(‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2)⁻¹) Kc:=by
   have v5:=(q3 (J.f k) (J.f l)).analyticOnNhd
    (Q5 _ _)
   refine (((v5.deriv.continuousOn.mono hN).norm).pow 2).inv₀ ?_
   rintro _ ⟨x,hx,rfl⟩;exact Ze 2 (norm_ne_zero_iff.mpr (qp _ _ (h5 hx) (he hx)))
  rcases Kc.eq_empty_or_nonempty with v4 | hC
  · exact ⟨0,0,Zf,Zf,fun x hx=>False.elim (by
     have ha:(J.f k).tf x∈Kc:=⟨x,hx,rfl⟩
     rwa [v4] at ha)⟩
  · obtain ⟨z1,_,hz₁⟩:=hJ.exists_isMaxOn hC hQ
    obtain ⟨z2,_,ve⟩:=hJ.exists_isMaxOn hC hP;let Mg:=max 0 (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i k) (J.i l) ((J.f k).iv z1) a b‖ ^ 2);let MJ:=max 0 (‖deriv (q1 (J.f k) (J.f l)) z2‖ ^ 2)⁻¹
    refine ⟨Mg,MJ,Km _ _,Km _ _,fun x hx => ?_⟩
    have ha:(J.f k).tf x∈Kc:=⟨x,hx,rfl⟩
    refine ⟨by
     have h : ∑ a:Fin r,∑ b:Fin r,‖E.g (J.i k) (J.i l) ((J.f k).iv ((J.f k).tf x)) a b‖ ^ 2 ≤
       ∑ a:Fin r,∑ b:Fin r,‖E.g (J.i k) (J.i l) ((J.f k).iv z1) a b‖ ^ 2:=hz₁ ha
     rw [(J.f k).left_inv (h5 hx)] at h
     exact h.trans (Ko _ _),?_⟩
    have hV:(‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2)⁻¹≤ MJ :=
     (ve ha).trans (Ko _ _)
    have hS:=Zh (norm_pos_iff.mpr (qp _ _ (h5 hx) (he hx)))
    calc (1:R0)=(‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2)⁻¹ *
          ‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2:=(Zi hS.ne').symm
      _≤ MJ*‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2 :=
          G7 hV hS.le
 choose M_g M_J hMg0 hMJ0 hpair_le using ho
 let C_g:R0:=∑ k:Fin J.N,∑ l:Fin J.N,M_g k l;let C_gJ:R0:=∑ k:Fin J.N,∑ l:Fin J.N,M_g k l*M_J k l;have v9:0≤ C_g:=Z3 fun k _=>Z3 fun l _=>hMg0 k l;have v2:0≤ C_gJ:=Z3 fun k _=>Z3 fun l _=>B4 (hMg0 k l) (hMJ0 k l)
 have hy:∀ g:Y→ R0,M8 g (K0 (0:Y) 1) →
   U7 g (K0 (0:Y) (15 / 16)) U6:=fun g hg =>
  (hg.mono (K5 (by norm_num))).integrableOn_compact (D0 _ _)
   |>.mono_set K4
 have h9:∀(k:Fin J.N) (P:Fin J.N→ Y→ R0)
   (hj:∀ l z,0≤ P l z) (hn:∀ l,U7 (fun w=>J.p0 l ((J.f l).iv w)*P l w) (q0 J W l) U6)
   (F_k:Y→ R0) (hl:M8 F_k (K0 (0:Y) 1))
   (c_kl:Fin J.N→ R0) (hu:∀ l,0≤ c_kl l) (C_tot:R0) (hH:∀ l,c_kl l≤ C_tot)
   (v7:∀ z∈K0 (0:Y) (15 / 16),F_k z ≤
    ∑ l:Fin J.N,((J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source)).indicator
     (fun ζ => c_kl l*(‖deriv (q1 (J.f k) (J.f l)) ζ‖ ^ 2 *
      (J.p0 l ((J.f l).iv (q1 (J.f k) (J.f l) ζ)) *
       P l (q1 (J.f k) (J.f l) ζ)))) z),
   ∫ z in K0 (0:Y) (15 / 16),F_k z ≤
    C_tot*∑ l:Fin J.N,∫ w in q0 J W l,J.p0 l ((J.f l).iv w)*P l w:=by
  intro k P hj hn F_k hl c_kl hu C_tot hH v7
  have hs:∀ l:Fin J.N,
    U7 (((J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source)).indicator
     (fun ζ => c_kl l*(‖deriv (q1 (J.f k) (J.f l)) ζ‖ ^ 2 *
      (J.p0 l ((J.f l).iv (q1 (J.f k) (J.f l) ζ)) *
       P l (q1 (J.f k) (J.f l) ζ))))) (K0 (0:Y) (15 / 16)) U6 ∧
    ∫ z in K0 (0:Y) (15 / 16),
     ((J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source)).indicator
      (fun ζ => c_kl l*(‖deriv (q1 (J.f k) (J.f l)) ζ‖ ^ 2 *
       (J.p0 l ((J.f l).iv (q1 (J.f k) (J.f l) ζ)) *
        P l (q1 (J.f k) (J.f l) ζ)))) z ≤
     c_kl l*∫ w in q0 J W l,J.p0 l ((J.f l).iv w)*P l w:=by
   intro l;let Sk:=(J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source);let Sl:=(J.f l).tf '' ((W∩(J.f k).source)∩(J.f l).source);have v1:D4 Sk:=(J.f k).tI (h4.inter (J.f l).iO);have hp:Sl⊆q0 J W l:=W7 fun _ h=>⟨h.1.1,h.2⟩;have v3:=(qn (J.f k) (J.f l) h4 ((hn l).mono_set hp)).const_mul (c_kl l)
   have hZ:U8 (Sk.indicator (fun ζ => c_kl l*(‖deriv (q1 (J.f k) (J.f l)) ζ‖ ^ 2 *
     (J.p0 l ((J.f l).iv (q1 (J.f k) (J.f l) ζ)) *
      P l (q1 (J.f k) (J.f l) ζ))))) U6 :=
    (M4 v1.measurableSet).mpr v3
   refine ⟨hZ.integrableOn,?_⟩
   calc ∫ z in K0 (0:Y) (15 / 16),Sk.indicator _ z
       ≤ ∫ z:Y,Sk.indicator _ z:=setIntegral_le_integral hZ (L0 fun z=>by
           change 0≤ Sk.indicator _ z
           by_cases hz:z∈Sk
           · rw [W5 hz]
             exact B4 (hu l) (B4 (G8 _) (B4 (J.pn l _) (hj l _)))
           · rw [W6 hz])
     _=c_kl l*∫ z in Sk,‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2 •
           (J.p0 l ((J.f l).iv (q1 (J.f k) (J.f l) z)) *
             P l (q1 (J.f k) (J.f l) z)):=by
           rw [integral_indicator v1.measurableSet,V8];rfl
     _=c_kl l*∫ w in Sl,J.p0 l ((J.f l).iv w)*P l w:=by
           congr 1
           exact (qr (J.f k) (J.f l) h4
             (fun w=>J.p0 l ((J.f l).iv w)*P l w)).symm
     _≤ c_kl l*∫ w in q0 J W l,J.p0 l ((J.f l).iv w)*P l w :=
           G6 (Zb (hn l)
             (L0 fun _=>B4 (J.pn l _) (hj l _)) hp.eventuallyLE) (hu l)
  have v0:=V2 (hy F_k hl)
   (integrable_finsetSum _ fun l _=>(hs l).1) D2 v7
  rw [integral_finsetSum _ fun l _=>(hs l).1] at v0;rw [Z6]
  refine (v0.trans (Z4 fun l _=>(hs l).2)).trans (Z4 fun l _ => ?_)
  exact G7 (hH l) (M2 (q2 J h4 l).measurableSet
   fun _ _=>B4 (J.pn l _) (hj l _))
 refine ⟨C_g,C_gJ,v9,v2,fun ψ hi k => ?_⟩
 let f:Fin J.N→ Y→ (Fin r→ Y):=fun k' z=>Q0 J (q0q h4 ψ hi) k' z
 have hI:∀ k' a,N6 R0 ∞ (fun z=>f k' z a) (K0 (0:Y) 1):=by
  intro k' a
  have v8:q0 J W8 k'=K0 (0:Y) 1:=by
   ext z;constructor
   · rintro ⟨x,⟨_,h6⟩,rfl⟩;exact (J.f k').tB h6
   · intro hz;exact ⟨(J.f k').iv z,⟨trivial,(J.f k').mS hz⟩,(J.f k').right_inv hz⟩
  rw [← v8];exact Qa J D6 (q0q h4 ψ hi) k' a
 have hr:∀ k' z,z∈q0 J W k' →
   f k' z=Q0 J ψ k' z∧(∀ a,dbar (fun w=>f k' w a) z=ql J (q4 h4 ψ) k' z a):=by
  rintro k' z ⟨x,⟨h8,h6⟩,rfl⟩
  refine ⟨by simp only [f,Q0,q0q];rw [(J.f k').left_inv h6,Kp h8],fun a => ?_⟩
  have hq:(fun w=>f k' w a) =ᶠ[𝓝 ((J.f k').tf x)] fun w=>Q0 J ψ k' w a:=by
   filter_upwards [(q2 J h4 k').mem_nhds ⟨x,⟨h8,h6⟩,rfl⟩] with w hw
   rcases hw with ⟨y,⟨hA,hL⟩,rfl⟩
   simp only [f,Q0,q0q];rw [(J.f k').left_inv hL,Kp hA]
  rw [qg hq,Qt J h4 ψ k' a ⟨x,⟨h8,h6⟩,rfl⟩]
 have hc:∀ k' z,z∈K0 (0:Y) 1→ z∉q0 J W k' →
   f k' z=0∧(∀ a,dbar (fun w=>f k' w a) z=0):=by
  intro k' z hz va;obtain ⟨Kn,hh,hm,hk⟩:=id hi;have h6:=(J.f k').mS hz
  have hb:(J.f k').iv z∉Kn:=fun h =>
   va ⟨(J.f k').iv z,⟨hm h,h6⟩,(J.f k').right_inv hz⟩
  have hO:D4 ((J.f k').tf '' (Knᶜ∩(J.f k').source)) :=
   (J.f k').tI hh.isClosed.isOpen_compl
  have hq:f k' =ᶠ[𝓝 z] fun _=>0:=by
   filter_upwards [hO.mem_nhds ⟨(J.f k').iv z,⟨hb,h6⟩,(J.f k').right_inv hz⟩] with w hw
   rcases hw with ⟨y,⟨hU,hL⟩,rfl⟩
   simp only [f,Q0,q0q];rw [(J.f k').left_inv hL]
   split_ifs with hA
   · exact hk (J.i k') y hA (J.sb k' hL) hU
   · rfl
  exact ⟨hq.self_of_nhds,fun a=>by rw [qg (hq.mono fun w hw=>Kv hw a),Qn]⟩
 constructor
 · exact h9 k (fun l w=>∑ a:Fin r,‖Q0 J ψ l w a‖ ^ 2)
    (fun _ _=>Z3 fun _ _=>G8 _)
    (fun l=>by
     obtain ⟨Kn,hh,hm,hk⟩:=id hi;let Kx:=Kn∩(J.f l).cS (3 / 4)
     have ht:D3 Kx:=hh.inter_right ((J.f l).iCs (by norm_num)).isClosed
     have hd:Kx⊆W∩(J.f l).source:=fun _ h=>⟨hm h.1,q6 _ (by norm_num) h.2⟩
     refine qa (q2 J h4 l)
      (ht.image_of_continuousOn ((J.f l).continuousOn_toFun.mono (hd.trans W4)))
      (W7 hd) ?_ ?_
     · have hD:M8 (fun w=>J.p0 l ((J.f l).iv w)) (q0 J W l) :=
        (J.pS l).continuous.continuousOn.congr (by
         rintro _ ⟨x,⟨_,h7⟩,rfl⟩;simp [qz,(J.f l).tB h7])
       exact hD.mul (N0 _ fun a _=>((Qa J h4 ψ l a).continuousOn.norm).pow 2)
     · rintro _ ⟨x,⟨h8,h7⟩,rfl⟩ hX
       by_cases hxcl:x∈(J.f l).cS (3 / 4)
       · have hb:x∉Kn:=fun h=>hX ⟨x,⟨h,hxcl⟩,rfl⟩
         simp [Q0,(J.f l).left_inv h7,hk (J.i l) x h8 (J.sb l h7) hb]
       · simp [(J.f l).left_inv h7,J.pz l x hxcl])
    (fun z=>∑ a:Fin r,‖f k z a‖ ^ 2)
    (N0 _ fun a _=>((hI k a).continuousOn.norm).pow 2)
    (fun l=>M_g k l*M_J k l) (fun l=>B4 (hMg0 k l) (hMJ0 k l)) C_gJ
    (fun l=>(Z8 (fun l' _=>B4 (hMg0 k l') (hMJ0 k l')) (Z9 l)).trans
     (Z8 (fun k' _=>Z3 fun l' _=>B4 (hMg0 k' l') (hMJ0 k' l')) (Z9 k)))
    (by
     intro z hz
     have hY:z∈K0 (0:Y) 1:=K7 (by norm_num) hz
     by_cases hB:z∈q0 J W k
     · rcases hB with ⟨x,⟨h8,h6⟩,rfl⟩
       have hE:x∈(J.f k).cS (15 / 16):=by have:=((J.f k).tBi h6).mp hz;exact ⟨this.1,K4 this.2⟩
       rw [(hr k _ ⟨x,⟨h8,h6⟩,rfl⟩).1]
       rw [show ∑ a:Fin r,‖Q0 J ψ k ((J.f k).tf x) a‖ ^ 2 =
        ∑ l:Fin J.N,J.p0 l x*∑ a:Fin r,‖Q0 J ψ k ((J.f k).tf x) a‖ ^ 2 from by
         rw [← Z7,hf x h8,Lb]]
       refine Z4 fun l _ => ?_
       by_cases hxcl:x∈(J.f l).cS (3 / 4)
       · have h7:=q6 (J.f l) (by norm_num) hxcl
         have ha:(J.f k).tf x∈(J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source) :=
          ⟨x,⟨⟨h8,h7⟩,h6⟩,rfl⟩
         rw [W5 ha,
          q8 (J.f k) (J.f l) h6,(J.f l).left_inv h7]
         have hM:Q0 J ψ k ((J.f k).tf x) =
           E.g (J.i k) (J.i l) x*ᵥQ0 J ψ l ((J.f l).tf x):=by
          simp only [Q0,(J.f k).left_inv h6,(J.f l).left_inv h7];exact ψ.compat (J.i k) (J.i l) x h8 (J.sb k h6) (J.sb l h7)
         obtain ⟨hR,vc⟩:=hpair_le k l x ⟨hE,hxcl⟩;have hK:=q13 (E.g (J.i k) (J.i l) x) (Q0 J ψ l ((J.f l).tf x));rw [← hM] at hK
         have hW:0≤ ∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2 :=
          Z3 fun _ _=>G8 _
         have h1:=hK.trans (G7 hR hW);have h2:=G6 vc (B4 (hMg0 k l) hW)
         have vb : ∑ a:Fin r,‖Q0 J ψ k ((J.f k).tf x) a‖ ^ 2 ≤
           (M_g k l*M_J k l)*(‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2 *
            ∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2):=by
          calc ∑ a:Fin r,‖Q0 J ψ k ((J.f k).tf x) a‖ ^ 2
              ≤ M_g k l*∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2:=h1
            _=(M_g k l*∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2)*1:=(Lc _).symm
            _≤ (M_g k l*∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2) *
                  (M_J k l*‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2):=h2
            _=(M_g k l*M_J k l)*(‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2 *
                  ∑ a:Fin r,‖Q0 J ψ l ((J.f l).tf x) a‖ ^ 2):=by ring
         have h3:=G6 vb (J.pn l x);linarith
       · rw [J.pz l x hxcl,Le]
         exact Set.indicator_nonneg (fun _ _=>B4 (B4 (hMg0 k l) (hMJ0 k l))
          (B4 (G8 _) (B4 (J.pn l _) (Z3 fun _ _=>G8 _)))) _
     · rw [(hc k z hY hB).1]
       simp only [Pi.zero_apply,Lj,zero_pow two_ne_zero,Finset.sum_const_zero]
       exact Z3 fun l _=>Set.indicator_nonneg (fun _ _ =>
        B4 (B4 (hMg0 k l) (hMJ0 k l))
         (B4 (G8 _) (B4 (J.pn l _) (Z3 fun _ _=>G8 _)))) _)
 · exact h9 k (fun l w=>∑ a:Fin r,‖ql J (q4 h4 ψ) l w a‖ ^ 2)
    (fun _ _=>Z3 fun _ _=>G8 _)
    (fun l=>by
     obtain ⟨Kn,hh,hm,hk⟩:=id hi;let Kx:=Kn∩(J.f l).cS (3 / 4)
     have ht:D3 Kx:=hh.inter_right ((J.f l).iCs (by norm_num)).isClosed
     have hd:Kx⊆W∩(J.f l).source:=fun _ h=>⟨hm h.1,q6 _ (by norm_num) h.2⟩
     refine qa (q2 J h4 l)
      (ht.image_of_continuousOn ((J.f l).continuousOn_toFun.mono (hd.trans W4)))
      (W7 hd) ?_ ?_
     · have hD:M8 (fun w=>J.p0 l ((J.f l).iv w)) (q0 J W l) :=
        (J.pS l).continuous.continuousOn.congr (by
         rintro _ ⟨x,⟨_,h7⟩,rfl⟩;simp [qz,(J.f l).tB h7])
       exact hD.mul (N0 _ fun a _ =>
        (((qh (q2 J h4 l) (Qa J h4 ψ l a)).congr
         (fun w hw=>(Qt J h4 ψ l a hw).symm)).norm).pow 2)
     · rintro _ ⟨x,⟨h8,h7⟩,rfl⟩ hX
       by_cases hxcl:x∈(J.f l).cS (3 / 4)
       · have hb:x∉Kn:=fun h=>hX ⟨x,⟨h,hxcl⟩,rfl⟩
         have hO:D4 ((J.f l).tf '' ((W \ Kn)∩(J.f l).source)) :=
          (J.f l).tI (h4.sdiff hh.isClosed)
         have h0:∀ a,ql J (q4 h4 ψ) l ((J.f l).tf x) a=0:=fun a=>by
          rw [← Qt J h4 ψ l a ⟨x,⟨h8,h7⟩,rfl⟩]
          have hq:(fun ζ => Q0 J ψ l ζ a) =ᶠ[𝓝 ((J.f l).tf x)] fun _=>0:=by
           filter_upwards [hO.mem_nhds ⟨x,⟨⟨h8,hb⟩,h7⟩,rfl⟩] with ζ hζ
           rcases hζ with ⟨y,⟨⟨hA,hU⟩,v6⟩,rfl⟩
           simp [Q0,(J.f l).left_inv v6,hk (J.i l) y hA (J.sb l v6) hU]
          rw [qg hq,Qn]
         simp [h0]
       · simp [(J.f l).left_inv h7,J.pz l x hxcl])
    (fun z=>∑ a:Fin r,‖dbar (fun w=>f k w a) z‖ ^ 2)
    (N0 _ fun a _=>((qh K6 (hI k a)).norm).pow 2)
    (fun l=>M_g k l) (fun l=>hMg0 k l) C_g
    (fun l=>(Z8 (fun l' _=>hMg0 k l') (Z9 l)).trans
     (Z8 (fun k' _=>Z3 fun l' _=>hMg0 k' l') (Z9 k)))
    (by
     intro z hz
     have hY:z∈K0 (0:Y) 1:=K7 (by norm_num) hz
     by_cases hB:z∈q0 J W k
     · rcases hB with ⟨x,⟨h8,h6⟩,rfl⟩
       have hE:x∈(J.f k).cS (15 / 16):=by have:=((J.f k).tBi h6).mp hz;exact ⟨this.1,K4 this.2⟩
       simp_rw [(hr k _ ⟨x,⟨h8,h6⟩,rfl⟩).2]
       rw [show ∑ a:Fin r,‖ql J (q4 h4 ψ) k ((J.f k).tf x) a‖ ^ 2 =
        ∑ l:Fin J.N,J.p0 l x*∑ a:Fin r,‖ql J (q4 h4 ψ) k ((J.f k).tf x) a‖ ^ 2 from by
         rw [← Z7,hf x h8,Lb]]
       refine Z4 fun l _ => ?_
       by_cases hxcl:x∈(J.f l).cS (3 / 4)
       · have h7:=q6 (J.f l) (by norm_num) hxcl
         have ha:(J.f k).tf x∈(J.f k).tf '' ((W∩(J.f l).source)∩(J.f k).source) :=
          ⟨x,⟨⟨h8,h7⟩,h6⟩,rfl⟩
         rw [W5 ha,
          q8 (J.f k) (J.f l) h6,(J.f l).left_inv h7]
         have vd:=q4c J (q4 h4 ψ) k l h8 h6 h7
         have hK:=q13 (E.g (J.i k) (J.i l) x)
          (ql J (q4 h4 ψ) l ((J.f l).tf x))
         obtain ⟨hR,_⟩:=hpair_le k l x ⟨hE,hxcl⟩
         have hF : ∑ a:Fin r,‖ql J (q4 h4 ψ) k ((J.f k).tf x) a‖ ^ 2 =
           ‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖ ^ 2 *
            ∑ a:Fin r,‖(E.g (J.i k) (J.i l) x *ᵥ
             ql J (q4 h4 ψ) l ((J.f l).tf x)) a‖ ^ 2:=by
          rw [vd,Z6];refine Z5 rfl fun a _=>by simp only [U0,B6,B1,norm_star,Lk]
         rw [hF];have hV:=hK.trans (G7 hR (Z3 fun _ _=>G8 _))
         have vf:=G6 hV
          (B4 (J.pn l x)
           (G8 ‖deriv (q1 (J.f k) (J.f l)) ((J.f k).tf x)‖))
         linarith
       · rw [J.pz l x hxcl,Le]
         exact Set.indicator_nonneg (fun _ _=>B4 (hMg0 k l)
          (B4 (G8 _) (B4 (J.pn l _) (Z3 fun _ _=>G8 _)))) _
     · simp_rw [(hc k z hY hB).2,Lj,zero_pow two_ne_zero,Finset.sum_const_zero]
       exact Z3 fun l _=>Set.indicator_nonneg (fun _ _=>B4 (hMg0 k l)
        (B4 (G8 _) (B4 (J.pn l _) (Z3 fun _ _=>G8 _)))) _)
private lemma q34
  (E:HC A r) {W:Set X} (J:FC A (B9 W))
  (f : ℕ→ Fin J.N→ Y→ (Fin r→ Y))
  (he:∀ n k a,N6 R0 ∞ (fun z=>f n k z a) (K0 (0:Y) 1))
  (hi:∀(n : ℕ) (k l:Fin J.N) (y:X),
   y∈(J.f k).source→ y∈(J.f l).source →
   f n k ((J.f k).tf y)=E.g (J.i k) (J.i l) y*ᵥf n l ((J.f l).tf y))
  (H:Fin J.N→ Y→ (Fin r→ Y))
  (h7:∀ k a,M8 (fun z=>H k z a) (K1 (0:Y) (13 / 16)))
  (hd:∀ k a,Zm (fun m=>∫ z in K0 (0:Y) (13 / 16),‖f m k z a - H k z a‖ ^ 2) Zn (𝓝 0))
  (k l:Fin J.N) (x:X)
  (hl:x∈(J.f k).sS (13 / 16)) (hr:x∈(J.f l).sS (13 / 16)) :
  H k ((J.f k).tf x)=E.g (J.i k) (J.i l) x*ᵥH l ((J.f l).tf x):=by
 have hF:=qf (J.f k) (by norm_num) hl
 have hU:=qf (J.f l) (by norm_num) hr
 let Okl:=(J.f k).tf '' (((J.f k).sS (13 / 16)∩(J.f l).sS (13 / 16))∩(J.f k).source)
 have hA:D4 Okl:=(J.f k).tI
  (((J.f k).iOs (13 / 16)).inter ((J.f l).iOs (13 / 16)))
 obtain ⟨δ,hδpos,hδsub⟩:=Metric.isOpen_iff.mp hA ((J.f k).tf x) ⟨x,⟨⟨hl,hr⟩,hF⟩,rfl⟩;let B:=K0 ((J.f k).tf x) (δ / 2)
 have h4:K1 ((J.f k).tf x) (δ / 2)⊆Okl:=(K5 (by linarith)).trans hδsub
 have ha:B⊆K0 (0:Y) (13 / 16):=fun z hz=>by
  rcases h4 (K4 hz) with ⟨y,⟨⟨hf,_⟩,h0⟩,rfl⟩
  exact ((J.f k).tBi h0).mpr hf
 have h9:K1 ((J.f k).tf x) (δ / 2)⊆Qc (J.f k) (J.f l):=fun z hz=>by
  rcases h4 hz with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
  exact q7 _ _ h0 (qf _ (by norm_num) h3)
 have hq:∀ a b:Fin r,M8 (fun z=>E.g (J.i k) (J.i l) ((J.f k).iv z) a b)
   (K1 ((J.f k).tf x) (δ / 2)):=fun a b=>by
  have h1:M8 (fun z=>E.g (J.i k) (J.i l)
    ((A.ch (J.i k)).iv (Q3 J k z)) a b) (K1 ((J.f k).tf x) (δ / 2)) :=
   (E.holo (J.i k) (J.i l) a b).continuousOn.comp
    ((qm J k).continuousOn.mono fun z hz=>by
     rcases h4 hz with ⟨y,⟨_,h0⟩,rfl⟩;exact (J.f k).tB h0)
    (fun z hz=>by
     rcases h4 hz with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
     rw [Q3,q8 (J.f k) (A.ch (J.i k)) h0]
     exact q7 _ _ (J.sb k h0)
      (J.sb l (qf _ (by norm_num) h3)))
  refine h1.congr fun z hz => ?_
  rcases h4 hz with ⟨y,⟨_,h0⟩,rfl⟩
  simp only [(J.f k).left_inv h0,Q3,q8 (J.f k) (A.ch (J.i k)) h0,
   (A.ch (J.i k)).left_inv (J.sb k h0)]
 have hB:∃ M_B:R0,0≤ M_B∧∀ z∈K1 ((J.f k).tf x) (δ / 2),
   (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i k) (J.i l) ((J.f k).iv z) a b‖ ^ 2) *
    (‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2)⁻¹≤ M_B:=by
  have hg:=(q3 (J.f k) (J.f l)).analyticOnNhd (Q5 _ _)
  have hM:M8 (fun z=>(‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2)⁻¹)
    (K1 ((J.f k).tf x) (δ / 2)) :=
   (((hg.deriv.continuousOn.mono h9).norm).pow 2).inv₀ fun z hz=>by
    rcases h4 hz with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
    exact Ze 2 (norm_ne_zero_iff.mpr (qp _ _ h0
     (qf _ (by norm_num) h3)))
  obtain ⟨z0,_,hP⟩:=(D0 ((J.f k).tf x) (δ / 2)).exists_isMaxOn
   (Metric.nonempty_closedBall.mpr (by positivity))
   ((N0 W0 fun a _=>N0 W0 fun b _=>((hq a b).norm).pow 2).mul hM)
  exact ⟨max 0 _,Km _ _,fun z hz=>(hP hz).trans (Ko _ _)⟩
 obtain ⟨M_B,hR,hx⟩:=hB;ext a
 let h5:Y→ Y:=fun z =>
  H k z a - (E.g (J.i k) (J.i l) ((J.f k).iv z)*ᵥH l (q1 (J.f k) (J.f l) z)) a
 have ho:Set.MapsTo (q1 (J.f k) (J.f l))
   (K1 ((J.f k).tf x) (δ / 2)) (K1 (0:Y) (13 / 16)):=fun z hz=>by
  rcases h4 hz with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
  rw [q8 (J.f k) (J.f l) h0]
  exact K4 (((J.f l).tBi (qf _ (by norm_num) h3)).mpr h3)
 have h8:M8 h5 (K1 ((J.f k).tf x) (δ / 2)):=by
  change M8 (fun z=>H k z a - ∑ b:Fin r,E.g (J.i k) (J.i l) ((J.f k).iv z) a b *
   H l (q1 (J.f k) (J.f l) z) b) _
  exact ((h7 k a).mono fun z hz=>K4 (by
   rcases h4 hz with ⟨y,⟨⟨hf,_⟩,h0⟩,rfl⟩;exact ((J.f k).tBi h0).mpr hf)).sub
   (N0 W0 fun b _=>(hq a b).mul
    ((h7 l b).comp ((q3 _ _).continuousOn.mono h9) ho))
 have hb:U7 (fun z=>‖h5 z‖ ^ 2) B U6 :=
  ((h8.norm).pow 2).integrableOn_compact (D0 _ _) |>.mono_set K4
 have ht : ∫ z in B,‖h5 z‖ ^ 2=0:=by
  apply Lh _ (M2 D2 fun _ _=>G8 _)
  have hh:Zm (fun m=>2*(∫ z in K0 (0:Y) (13 / 16),‖f m k z a - H k z a‖ ^ 2) +
    2*M_B*∑ b:Fin r,∫ w in K0 (0:Y) (13 / 16),‖f m l w b - H l w b‖ ^ 2) Zn (𝓝 0):=by
   have h2:Zm (fun m=>∑ b:Fin r,∫ w in K0 (0:Y) (13 / 16),‖f m l w b - H l w b‖ ^ 2) Zn (𝓝 0):=by convert tendsto_finsetSum W0 fun b _=>hd l b;simp
   convert ((hd k a).const_mul 2).add (h2.const_mul (2*M_B)) using 1;ring
  refine ge_of_tendsto hh (L0 fun m => ?_)
  have hE:∀ z∈B,f m k z=E.g (J.i k) (J.i l) ((J.f k).iv z) *ᵥ
    f m l (q1 (J.f k) (J.f l) z):=fun z hz=>by
   rcases h4 (K4 hz) with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
   have hC:=qf (J.f l) (by norm_num) h3
   rw [(J.f k).left_inv h0,q8 (J.f k) (J.f l) h0];exact hi m k l y h0 hC
  have h6:U7 (fun z=>‖f m k z a - H k z a‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   ((((he m k a).continuousOn.mono (K5 (by norm_num))).sub
    (h7 k a)).norm.pow 2).integrableOn_compact (D0 _ _)
    |>.mono_set K4
  have hc:U7 (fun z=>‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2 *
    ∑ b:Fin r,‖f m l (q1 (J.f k) (J.f l) z) b -
     H l (q1 (J.f k) (J.f l) z) b‖ ^ 2) B U6:=by
   have hg:=(q3 (J.f k) (J.f l)).analyticOnNhd (Q5 _ _)
   exact ((((hg.deriv.continuousOn.mono h9).norm).pow 2).mul
    (N0 W0 fun b _ =>
     ((((((he m l b).continuousOn.mono (K5 (by norm_num))).sub
      (h7 l b)).comp ((q3 _ _).continuousOn.mono h9)
      ho).norm).pow 2))).integrableOn_compact (D0 _ _) |>.mono_set K4
  have hn:=V2 hb
   (((h6.mono_set ha).const_mul 2).add (hc.const_mul (2*M_B))) D2 fun z hz=>by
    change ‖h5 z‖ ^ 2≤ 2*‖f m k z a - H k z a‖ ^ 2 +
     2*M_B*(‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2 *
      ∑ b:Fin r,‖f m l (q1 (J.f k) (J.f l) z) b -
       H l (q1 (J.f k) (J.f l) z) b‖ ^ 2)
    have h1:h5 z = -(f m k z a - H k z a) +
      (E.g (J.i k) (J.i l) ((J.f k).iv z) *ᵥ
       (f m l (q1 (J.f k) (J.f l) z) -
        H l (q1 (J.f k) (J.f l) z))) a:=by
     have hN:=Kv (hE z hz) a;dsimp only [h5];rw [Matrix.mulVec_sub,U2,← hN];ring
    rw [h1]
    have hy:=Kb (-(f m k z a - H k z a))
     ((E.g (J.i k) (J.i l) ((J.f k).iv z) *ᵥ
      (f m l (q1 (J.f k) (J.f l) z) -
       H l (q1 (J.f k) (J.f l) z))) a)
    rw [Li] at hy;have hT:=pow_le_pow_left₀ (B3 _) hy 2
    have hH:=(Z8 (f:=fun c:Fin r =>
      ‖(E.g (J.i k) (J.i l) ((J.f k).iv z) *ᵥ
       (f m l (q1 (J.f k) (J.f l) z) -
        H l (q1 (J.f k) (J.f l) z))) c‖ ^ 2)
      (fun _ _=>G8 _) (Z9 a)).trans
     (q13 (E.g (J.i k) (J.i l) ((J.f k).iv z))
      (f m l (q1 (J.f k) (J.f l) z) -
       H l (q1 (J.f k) (J.f l) z)))
    have hm:0 < ‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2:=by
     rcases h4 (K4 hz) with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
     exact Zh (norm_pos_iff.mpr (qp _ _ h0
      (qf _ (by norm_num) h3)))
    have hp:=G7 (hx z (K4 hz)) hm.le;rw [Kt,Zi hm.ne',Lc] at hp;have hv:=hH.trans (G7 hp (Z3 fun _ _=>G8 _));simp only [U2] at hv
    nlinarith [G8 (‖f m k z a - H k z a‖ -
     ‖(E.g (J.i k) (J.i l) ((J.f k).iv z) *ᵥ
      (f m l (q1 (J.f k) (J.f l) z) -
       H l (q1 (J.f k) (J.f l) z))) a‖)]
  dsimp only [U1] at hn
  rw [V6 ((h6.mono_set ha).const_mul 2) (hc.const_mul (2*M_B)),
   V8,V8] at hn
  have hS:=Zb h6 (L0 fun _=>G8 _) ha.eventuallyLE
  have hV : ∫ z in B,‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2 *
    ∑ b:Fin r,‖f m l (q1 (J.f k) (J.f l) z) b -
     H l (q1 (J.f k) (J.f l) z) b‖ ^ 2 ≤
    ∑ b:Fin r,∫ w in K0 (0:Y) (13 / 16),‖f m l w b - H l w b‖ ^ 2:=by
   let UB:Set X:=(J.f k).iv '' B
   have hI:D4 UB:=by
    have hO:UB=(J.f k).source∩(J.f k).tf ⁻¹' B:=by
     ext y;constructor
     · rintro ⟨z,hz,rfl⟩
       have hK:z∈K0 (0:Y) 1:=K7 (by norm_num) (ha hz)
       exact ⟨(J.f k).mS hK,by simp [(J.f k).right_inv hK,hz]⟩
     · rintro ⟨h0,hQ⟩;exact ⟨(J.f k).tf y,hQ,(J.f k).left_inv h0⟩
    rw [hO];exact (J.f k).continuousOn_toFun.isOpen_inter_preimage (J.f k).iO K6
   have hJ:(J.f k).tf '' ((UB∩(J.f l).source)∩(J.f k).source)=B:=by
    ext z;constructor
    · rintro ⟨_,⟨⟨⟨w,hw,rfl⟩,_⟩,_⟩,rfl⟩
      rwa [(J.f k).right_inv (K7 (by norm_num) (ha hw))]
    · intro hz
      rcases h4 (K4 hz) with ⟨y,⟨⟨_,h3⟩,h0⟩,rfl⟩
      exact ⟨y,⟨⟨⟨(J.f k).tf y,hz,(J.f k).left_inv h0⟩,
       qf _ (by norm_num) h3⟩,h0⟩,rfl⟩
   have hu:(J.f l).tf '' ((UB∩(J.f k).source)∩(J.f l).source) ⊆
     K0 (0:Y) (13 / 16):=by
    rintro _ ⟨y,⟨⟨⟨w,hw,hs⟩,_⟩,hC⟩,rfl⟩
    rcases h4 (K4 hw) with ⟨y',⟨⟨_,hD⟩,hL⟩,rfl⟩
    rw [(J.f k).left_inv hL] at hs;subst hs;exact ((J.f l).tBi hC).mpr hD
   have hG:=qr (J.f k) (J.f l) hI
    (fun w=>∑ b:Fin r,‖f m l w b - H l w b‖ ^ 2)
   rw [hJ] at hG
   have hj:∀ b:Fin r,U7 (fun w=>‖f m l w b - H l w b‖ ^ 2)
     (K0 (0:Y) (13 / 16)) U6:=fun b =>
    ((((he m l b).continuousOn.mono (K5 (by norm_num))).sub
     (h7 l b)).norm.pow 2).integrableOn_compact (D0 _ _)
     |>.mono_set K4
   calc ∫ z in B,‖deriv (q1 (J.f k) (J.f l)) z‖ ^ 2 *
         ∑ b:Fin r,‖f m l (q1 (J.f k) (J.f l) z) b -
           H l (q1 (J.f k) (J.f l) z) b‖ ^ 2
       = ∫ w in (J.f l).tf '' ((UB∩(J.f k).source)∩(J.f l).source),
           ∑ b:Fin r,‖f m l w b - H l w b‖ ^ 2:=by simpa [B6] using hG.symm
     _≤ ∫ w in K0 (0:Y) (13 / 16),∑ b:Fin r,‖f m l w b - H l w b‖ ^ 2 :=
         Zb (integrable_finsetSum W0 fun b _=>hj b)
           (L0 fun _=>Z3 fun _ _=>G8 _) hu.eventuallyLE
     _=∑ b:Fin r,∫ w in K0 (0:Y) (13 / 16),‖f m l w b - H l w b‖ ^ 2 :=
         integral_finsetSum _ fun b _=>hj b
  nlinarith
 have hk:=q0v K6
  (h8.mono K4) hb ht
  ((J.f k).tf x) (K9 (by positivity))
 dsimp only [h5] at hk;rw [(J.f k).left_inv hF,q8 (J.f k) (J.f l) hF] at hk;exact sub_eq_zero.mp hk
private lemma q2j (hH : ¬ D3 (W8:Set X))
  (E:HC A r) {W:Set X} (hF:D3 (B9 W))
  (J:FC A (B9 W))
  (f : ℕ→ Fin J.N→ Y→ (Fin r→ Y))
  (ht:∀ n k a,N6 R0 ∞ (fun z=>f n k z a) (K0 (0:Y) 1))
  (ha:∀ n k z,z∈K0 (0:Y) 1→ z∉q0 J W k→ f n k z=0)
  (H:Fin J.N→ Y→ (Fin r→ Y))
  (hb:∀ k a,N4 Y (fun z=>H k z a) (K0 (0:Y) (13 / 16)))
  (he:∀ k a,M8 (fun z=>H k z a) (K1 (0:Y) (13 / 16)))
  (hi:∀ k a,Zm (fun m=>∫ z in K0 (0:Y) (13 / 16),‖f m k z a - H k z a‖ ^ 2) Zn (𝓝 0))
  (h4:∀(k l:Fin J.N) (x:X),
   x∈(J.f k).sS (13 / 16)→ x∈(J.f l).sS (13 / 16) →
   H k ((J.f k).tf x)=E.g (J.i k) (J.i l) x*ᵥH l ((J.f l).tf x)) :
  ∀ k z a,z∈K0 (0:Y) (13 / 16)→ H k z a=0:=by
 let U:Set X := ⋃ k:Fin J.N,(J.f k).sS (13 / 16);have hp:D4 U:=Zd fun k=>(J.f k).iOs (13 / 16)
 have hf:B9 W⊆U:=J.sH.trans (Set.iUnion_mono fun k _ hx =>
  ⟨hx.1,K7 (by nlinarith [(J.f k).hradius]) hx.2⟩)
 let H_sec:HS E U :=
  { val:=fun i x =>
     @dite _ (∃ k:Fin J.N,x∈(J.f k).sS (13 / 16)) (T7 _)
      (fun h1=>E.g i (J.i (T8 h1)) x *ᵥ
       H (T8 h1) ((J.f (T8 h1)).tf x))
      (fun _=>0)
    holo:=fun i a _ hz=>by
     rcases hz with ⟨x,⟨h7,hc⟩,rfl⟩
     obtain ⟨k,h0⟩:=Set.mem_iUnion.mp h7
     have h5:=qf (J.f k) (by norm_num) h0
     have hs:D4 ((A.ch i).tf '' ((J.f k).sS (13 / 16)∩(A.ch i).source)) :=
      (A.ch i).tI ((J.f k).iOs (13 / 16))
     have hK:(fun w => @dite _ (∃ l:Fin J.N,(A.ch i).iv w∈(J.f l).sS (13 / 16))
       (T7 _)
       (fun h1=>E.g i (J.i (T8 h1)) ((A.ch i).iv w) *ᵥ
        H (T8 h1) ((J.f (T8 h1)).tf ((A.ch i).iv w)))
       (fun _=>0) a) =ᶠ[𝓝 ((A.ch i).tf x)]
       fun w=>∑ b:Fin r,E.g i (J.i k) ((A.ch i).iv w) a b *
        H k (q1 (A.ch i) (J.f k) w) b:=by
      filter_upwards [hs.mem_nhds ⟨x,⟨h0,hc⟩,rfl⟩] with w hw
      rcases hw with ⟨y,⟨h2,hm⟩,rfl⟩
      have hd:=qf (J.f k) (by norm_num) h2
      rw [(A.ch i).left_inv hm,Kp ⟨k,h2⟩];set l:=T8 (⟨k,h2⟩ : ∃ l:Fin J.N,y∈(J.f l).sS (13 / 16));have h8:y∈(J.f l).sS (13 / 16):=T9 (⟨k,h2⟩ : ∃ l,y∈(J.f l).sS (13 / 16))
      rw [h4 l k y h8 h2,T4,
       E.cocycle i (J.i l) (J.i k) y hm (J.sb l (qf _ (by norm_num) h8))
        (J.sb k hd),q8 (A.ch i) (J.f k) hm]
      rfl
     apply DifferentiableAt.differentiableWithinAt;rw [hK.differentiableAt_iff]
     refine DifferentiableAt.fun_sum fun b _ => ?_
     have hC:=(E.holo i (J.i k) a b).differentiableAt
      ((Q5 _ _).mem_nhds (q7 _ _ hc (J.sb k h5)))
     have hB:=(q3 (A.ch i) (J.f k)).differentiableAt
      ((Q5 _ _).mem_nhds (q7 _ _ hc h5))
     have hv:N3 Y (fun ζ => H k ζ b) (q1 (A.ch i) (J.f k) ((A.ch i).tf x)):=by
      rw [q8 (A.ch i) (J.f k) hc]
      exact (hb k b).differentiableAt
       (Metric.isOpen_ball.mem_nhds (((J.f k).tBi h5).mpr h0))
     exact hC.mul (hv.comp ((A.ch i).tf x) hB)
    compat:=fun i j x h7 hc hG=>by
     obtain ⟨k,h0⟩:=Set.mem_iUnion.mp h7;have h1:∃ l:Fin J.N,x∈(J.f l).sS (13 / 16):=⟨k,h0⟩;rw [Kp h1,Kp h1,T4]
     exact Kw (· *ᵥ _) (E.cocycle i j (J.i (T8 h1)) x hc hG
      (J.sb _ (qf _ (by norm_num) (T9 h1)))).symm }
 have h9:∀ i x,x∈U \ B9 W→ x∈(A.ch i).source→ H_sec.val i x=0:=by
  intro i x ⟨h7,hh⟩ _;obtain ⟨k,h0⟩:=Set.mem_iUnion.mp h7
  have h5:=qf (J.f k) (by norm_num) h0
  have hy:H k ((J.f k).tf x)=0:=by
   let Oout:=(J.f k).tf '' (((J.f k).sS (13 / 16) \ B9 W)∩(J.f k).source);have hI:D4 Oout:=(J.f k).tI (((J.f k).iOs (13 / 16)).sdiff Kh);obtain ⟨δ,hδpos,hδsub⟩:=Metric.isOpen_iff.mp hI ((J.f k).tf x) ⟨x,⟨⟨h0,hh⟩,h5⟩,rfl⟩;let B:=K0 ((J.f k).tf x) (δ / 2)
   have hn:B⊆Oout:=(K7 (by linarith)).trans hδsub
   have hg:B⊆K0 (0:Y) (13 / 16):=fun z hz=>by rcases hn hz with ⟨y,⟨⟨h2,_⟩,hd⟩,rfl⟩;exact ((J.f k).tBi hd).mpr h2
   ext a
   have hj:U7 (fun z=>‖H k z a‖ ^ 2) B U6 :=
    (((he k a).norm).pow 2).integrableOn_compact (D0 _ _)
     |>.mono_set (hg.trans K4)
   have ho : ∫ z in B,‖H k z a‖ ^ 2=0:=by
    apply Lh _ (M2 D2 fun _ _=>G8 _)
    refine ge_of_tendsto (hi k a) (L0 fun m => ?_)
    have hr : ∫ z in B,‖H k z a‖ ^ 2=∫ z in B,‖f m k z a - H k z a‖ ^ 2:=by
     refine V1 D2 fun z hz => ?_
     rcases hn hz with ⟨y,⟨⟨_,h6⟩,hd⟩,rfl⟩
     have hl:(J.f k).tf y∉q0 J W k:=by
      rintro ⟨y',⟨hE,hD⟩,hq⟩
      have hA:y'=y:=by have:=Kw (J.f k).iv hq;rwa [(J.f k).left_inv hD,(J.f k).left_inv hd] at this
      exact h6 (Kg (hA ▸ hE))
     rw [ha m k _ ((J.f k).tB hd) hl];simp
    rw [hr]
    exact Zb
     (((((ht m k a).continuousOn.mono (K5 (by norm_num))).sub
      (he k a)).norm.pow 2).integrableOn_compact (D0 _ _)
      |>.mono_set K4)
     (L0 fun _=>G8 _) hg.eventuallyLE
   exact q0v K6
    ((hb k a).continuousOn.mono hg) hj ho
    ((J.f k).tf x) (K9 (by positivity))
  have h1:∃ l:Fin J.N,x∈(J.f l).sS (13 / 16):=⟨k,h0⟩
  dsimp only [H_sec];rw [Kp h1,h4 (T8 h1) k x (T9 h1) h0,
   hy,Matrix.mulVec_zero,Matrix.mulVec_zero]
 intro k z a hz
 have hk:z∈K0 (0:Y) 1:=K7 (by norm_num) hz
 let x:=(J.f k).iv z;have h5:=(J.f k).mS hk
 have h0:x∈(J.f k).sS (13 / 16):=by rw [← (J.f k).tBi h5,(J.f k).right_inv hk];exact hz
 have h7:x∈U:=Set.mem_iUnion.mpr ⟨k,h0⟩;obtain ⟨y,hJ,h6⟩:=q1a hH hp hf hF h7;have hM:LocallyConnectedSpace X:=Qm
 have h3:H_sec.val (J.i k) x=0 :=
  H_sec.eq_zero_on_connectedComponent hp h7 (hp.connectedComponentIn.inter isClosed_closure.isOpen_compl)
   ⟨y,hJ,h6⟩ W3
   (fun i u hu hL=>h9 i u ⟨connectedComponentIn_subset U x hu.1,hu.2⟩ hL)
   (J.i k) x (mem_connectedComponentIn h7) (J.sb k h5)
 have h1:∃ l:Fin J.N,x∈(J.f l).sS (13 / 16):=⟨k,h0⟩;dsimp only [H_sec] at h3;rw [Kp h1] at h3;set l:=T8 h1;have h8:=T9 h1
 rw [h4 l k x h8 h0,T4,
  E.cocycle (J.i k) (J.i l) (J.i k) x (J.sb k h5)
   (J.sb l (qf _ (by norm_num) h8)) (J.sb k h5),
  E.diag (J.i k) x (J.sb k h5),T5,(J.f k).right_inv hk] at h3
 exact Kv h3 a
theorem q2u (vv : ¬ D3 (W8:Set X))
  (E:HC A r) {W:Set X} (h5:D4 W) (vy:D3 (B9 W))
  (J:FC A (B9 W)) :
  ∃ C:R0,0 < C∧∀ ψ:SS E W,Q2 E W ψ →
   q0f J W ψ≤ C*q02 J h5 ψ := by
 by_contra hno
 push Not at hno
 have vr:∀ n : ℕ,∃ ψ:SS E W,Q2 E W ψ ∧
   q0f J W ψ = 1∧q02 J h5 ψ < 1 / ((n:R0)+1):=by
  intro n
  obtain ⟨ψ₀,v3,vH⟩:=hno ((n:R0)+1) (by positivity)
  have hI:0 < q0f J W ψ₀ := by
   have h0:0≤ ((n:R0)+1)*q02 J h5 ψ₀ :=
    B4 (by positivity) (q4b J h5 ψ₀)
   linarith
  let c:R0:=(L9 (q0f J W ψ₀))⁻¹
  have hR:c ^ 2=(q0f J W ψ₀)⁻¹ := by dsimp only [c];rw [inv_pow,Z0 hI.le]
  refine ⟨Qs (c:Y) ψ₀,qt v3 (c:Y),?_,?_⟩
  · rw [q41,hR,Zi hI.ne']
  · rw [q3z,hR,inv_mul_lt_iff₀ hI]
    have h1:q0f J W ψ₀ * (1 / ((n:R0)+1))=q0f J W ψ₀ / ((n:R0)+1):=by ring
    rw [h1,lt_div_iff₀ (by positivity:(0:R0) < (n:R0)+1)];linarith
 choose ψ hψ_supp hψ_norm hψ_dbar using vr
 let h9 : ℕ→ SS E W8:=fun n=>q0q h5 (ψ n) (hψ_supp n);let f : ℕ→ Fin J.N→ Y→ (Fin r→ Y):=fun n k z=>Q0 J (h9 n) k z
 have h6:∀ n k a,N6 R0 ∞ (fun z=>f n k z a) (K0 (0:Y) 1):=by
  intro n k a
  have vp:q0 J W8 k=K0 (0:Y) 1:=by
   ext z;constructor
   · rintro ⟨x,⟨_,ha⟩,rfl⟩;exact (J.f k).tB ha
   · intro hz;exact ⟨(J.f k).iv z,⟨trivial,(J.f k).mS hz⟩,(J.f k).right_inv hz⟩
  rw [← vp];exact Qa J D6 (h9 n) k a
 have hY:∀ n k z,z∈q0 J W k →
   f n k z=Q0 J (ψ n) k z ∧
   (∀ a,dbar (fun w=>f n k w a) z=ql J (q4 h5 (ψ n)) k z a):=by
  rintro n k z ⟨x,⟨hm,ha⟩,rfl⟩
  refine ⟨by simp only [f,Q0,h9,q0q];rw [(J.f k).left_inv ha,Kp hm],fun a => ?_⟩
  have hj:(fun w=>f n k w a) =ᶠ[𝓝 ((J.f k).tf x)] fun w=>Q0 J (ψ n) k w a:=by
   filter_upwards [(q2 J h5 k).mem_nhds ⟨x,⟨hm,ha⟩,rfl⟩] with w hw
   rcases hw with ⟨y,⟨v6,hq⟩,rfl⟩
   simp only [f,Q0,h9,q0q];rw [(J.f k).left_inv hq,Kp v6]
  rw [qg hj,Qt J h5 (ψ n) k a ⟨x,⟨hm,ha⟩,rfl⟩]
 have ht:∀ n k z,z∈K0 (0:Y) 1→ z∉q0 J W k →
   f n k z=0∧(∀ a,dbar (fun w=>f n k w a) z=0):=by
  intro n k z hz he;obtain ⟨Kn,vs,vq,vo⟩:=hψ_supp n;have ha:=(J.f k).mS hz
  have v9:(J.f k).iv z∉Kn:=fun h =>
   he ⟨(J.f k).iv z,⟨vq h,ha⟩,(J.f k).right_inv hz⟩
  have hO:D4 ((J.f k).tf '' (Knᶜ∩(J.f k).source)) :=
   (J.f k).tI vs.isClosed.isOpen_compl
  have hj:f n k =ᶠ[𝓝 z] fun _=>0:=by
   filter_upwards [hO.mem_nhds ⟨(J.f k).iv z,⟨v9,ha⟩,(J.f k).right_inv hz⟩] with w hw
   rcases hw with ⟨y,⟨vu,hq⟩,rfl⟩
   simp only [f,Q0,h9,q0q];rw [(J.f k).left_inv hq]
   split_ifs with v6
   · exact vo (J.i k) y v6 (J.sb k hq) vu
   · rfl
  exact ⟨hj.self_of_nhds,fun a=>by rw [qg (hj.mono fun w hw=>Kv hw a),Qn]⟩
 obtain ⟨O_pou,_,hB,hL⟩:=J.ps
 have hA:∀ x∈W,∑ l:Fin J.N,J.p0 l x=1 :=
  fun x hx=>hL x (hB (Kg hx))
 obtain ⟨C_g,C_gJ,vD,_,hv⟩:=q33 E h5 J
 have h3:∀ g:Y→ R0,M8 g (K0 (0:Y) 1) →
   U7 g (K0 (0:Y) (15 / 16)) U6:=fun g hg =>
  (hg.mono (K5 (by norm_num))).integrableOn_compact (D0 _ _)
   |>.mono_set K4
 have hr:∀ n k,∫ z in K0 (0:Y) (15 / 16),∑ a:Fin r,‖f n k z a‖ ^ 2≤ C_gJ :=
  fun n k=>by simpa [f,h9,hψ_norm n] using (hv (ψ n) (hψ_supp n) k).1
 have hh:∀ n k,
   ∫ z in K0 (0:Y) (15 / 16),∑ a:Fin r,‖dbar (fun w=>f n k w a) z‖ ^ 2 ≤
    C_g*q02 J h5 (ψ n) :=
  fun n k=>(hv (ψ n) (hψ_supp n) k).2
 let η:ContDiffBump (0:Y) :=
  { rIn:=7 / 8,rOut:=15 / 16,rIn_pos:=by norm_num,rIn_lt_rOut:=by norm_num }
 let h2 : ℕ→ Fin J.N→ Fin r→ Y→ Y:=fun n k a z =>
  @dite _ (z∈K0 (0:Y) 1) (T7 _)
   (fun _=>(η z:Y)*dbar (fun w=>f n k w a) z) (fun _=>0)
 have h7:∀ n k a,N8 R0 ∞ (h2 n k a):=fun n k a=>by
  rw [contDiff_iff_contDiffAt];intro z
  by_cases hz:z∈K0 (0:Y) 1
  · have hF:=(h6 n k a).fderiv_of_isOpen K6 (m := ∞) (by simp)
    have vf:N6 R0 ∞ (dbar (fun w=>f n k w a)) (K0 (0:Y) 1):=by
     unfold dbar
     exact contDiffOn_const.mul
      (((T6 R0 Y (1:Y)).contDiff.comp_contDiffOn hF).add
       (contDiffOn_const.mul ((T6 R0 Y L1).contDiff.comp_contDiffOn hF)))
    have hj:h2 n k a =ᶠ[𝓝 z] fun w=>(η w:Y)*dbar (fun ζ => f n k ζ a) w:=by filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw;simp only [h2,Kp hw]
    exact ((Complex.ofRealCLM.contDiff.comp (η.contDiff (n := ⊤))).contDiffAt.mul
     (vf.contDiffAt (Metric.isOpen_ball.mem_nhds hz))).congr_of_eventuallyEq hj
  · have hC:D4 (K1 (0:Y) (15 / 16))ᶜ := Metric.isClosed_closedBall.isOpen_compl
    have v8:z∈(K1 (0:Y) (15 / 16))ᶜ := by rw [Lo,K3,D9,not_le];rw [K2,D9,not_lt] at hz;linarith
    have hj:h2 n k a =ᶠ[𝓝 z] fun _=>0:=by
     filter_upwards [hC.mem_nhds v8] with w hw
     dsimp only [h2];split_ifs with va
     · have hK:η w=0 := η.zero_of_le_dist (by rw [Lo,K3,not_le] at hw;exact hw.le)
       simp [hK]
     · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hj
 have hb:∀ n k a w,(1:R0)≤ ‖w‖→ h2 n k a w=0:=fun n k a w hw=>by dsimp only [h2];rw [Kq (by rw [K2,D9,not_lt];exact hw)]
 have hs:∀ n k a,G0 (h2 n k a):=fun n k a =>
  Ln (D0 (0:Y) 1) fun w hw=>by
   by_contra he;rw [K3,D9,not_le] at he
   exact hw (hb n k a w he.le)
 let v : ℕ→ Fin J.N→ Fin r→ Y→ Y:=fun n k a=>qw 2 (h2 n k a);let h : ℕ→ Fin J.N→ Fin r→ Y→ Y:=fun n k a z=>f n k z a - v n k a z
 have hk:∀ n k a,N8 R0 ∞ (v n k a):=fun n k a=>q20 (by norm_num) (h7 n k a)
 have h8:∀ n k a,U8 (fun z=>‖v n k a z‖ ^ 2) U6:=fun n k a=>by
  have hU:G0 (v n k a) :=
   Ln (D0 (0:Y) 3) fun z hz=>by
    by_contra he;rw [K3,D9,not_le] at he;apply hz
    rw [show v n k a z=qw 2 (h2 n k a) z from rfl,
     qx (by norm_num) (h7 n k a).continuous z]
    have h0:∀ p∈T0 (0:R0) 2 ×ˢ T0 (0:R0) (2*L7),
      qo p•h2 n k a (z+q9 p)=0:=fun p hp=>by
     have vE : ‖q9 p‖≤ 2:=by
      rw [q9,B1,L3,L8 hp.1.1,
       Ks L1,L6,Lc];exact hp.1.2
     have vl:=Kb (z+q9 p) (-q9 p);simp only [add_neg_cancel_right,Li] at vl
     simp [hb n k a _ (by linarith)]
    rw [setIntegral_eq_zero_of_forall_eq_zero h0,Ld]
  exact (((hk n k a).continuous.norm).pow 2).integrable_of_hasCompactSupport
   (hU.norm.comp_left (zero_pow two_ne_zero))
 have hP:∀ n k a,∫ z:Y,‖v n k a z‖ ^ 2≤ 16*C_g*q02 J h5 (ψ n):=by
  intro n k a
  have vh:=q3f (R:=2) (by norm_num) (h7 n k a).continuous (hs n k a)
  have v7 : ∫ w:Y,‖h2 n k a w‖ ^ 2 ≤
    ∫ w in K0 (0:Y) (15 / 16),∑ b:Fin r,‖dbar (fun ζ => f n k ζ b) w‖ ^ 2:=by
   have hy:∀ w:Y,w∉K0 (0:Y) (15 / 16)→ h2 n k a w=0:=fun w hw=>by
    dsimp only [h2];split_ifs with va
    · have hK:η w=0 := η.zero_of_le_dist (by rw [K2,not_lt] at hw;exact hw)
      simp [hK]
    · rfl
   rw [← setIntegral_univ,qk MeasurableSet.univ (Lq _)
    (fun w _ hw=>by simp [hy w hw])]
   refine V2 (h3 _ (((h7 n k a).continuous.continuousOn.norm).pow 2))
    (h3 _ (continuousOn_finset_sum _ fun b _ =>
     ((qh K6 (h6 n k b)).norm).pow 2))
    D2 fun w hw => ?_
   have va:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
   have h1 : ‖h2 n k a w‖ ^ 2≤ ‖dbar (fun ζ => f n k ζ a) w‖ ^ 2:=by
    dsimp only [h2];rw [Kp va,B1,L3,L8 η.nonneg,Lk]
    have v2:η w ^ 2≤ 1:=by nlinarith [η.nonneg (x:=w),η.le_one (x:=w)]
    nlinarith [G8 ‖dbar (fun ζ => f n k ζ a) w‖]
   exact h1.trans (Z8 (f:=fun b:Fin r=>‖dbar (fun ζ => f n k ζ b) w‖ ^ 2)
    (fun _ _=>G8 _) (Z9 a))
  have h4:(4:R0)*(2:R0) ^ 2=16:=by norm_num
  rw [h4] at vh
  calc ∫ z:Y,‖v n k a z‖ ^ 2≤ 16*∫ w:Y,‖h2 n k a w‖ ^ 2:=vh
    _≤ 16*∫ w in K0 (0:Y) (15 / 16),∑ b:Fin r,‖dbar (fun ζ => f n k ζ b) w‖ ^ 2 :=
          G6 v7 (by norm_num)
    _≤ 16*(C_g*q02 J h5 (ψ n)):=G6 (hh n k) (by norm_num)
    _=16*C_g*q02 J h5 (ψ n):=by ring
 have hV:∀ n k a,N4 Y (h n k a) (K0 (0:Y) (7 / 8)):=fun n k a z hz=>by
  apply DifferentiableAt.differentiableWithinAt;rw [q04]
  have hS:z∈K0 (0:Y) 1:=K7 (by norm_num) hz
  have hF:N3 R0 (fun w=>f n k w a) z :=
   ((h6 n k a).contDiffAt (Metric.isOpen_ball.mem_nhds hS)).differentiableAt (by simp)
  have vj:N3 R0 (v n k a) z:=(hk n k a).differentiable (by simp) z
  refine ⟨hF.sub vj,?_⟩
  rw [q4h hF vj]
  have vw : ‖z‖ + 1 < 2:=by rw [K2,D9] at hz;linarith
  have hd:=q29 ((h7 n k a).of_le (WithTop.coe_le_coe.mpr le_top))
   (by norm_num:(0:R0)≤ 1) (hb n k a) vw
  have v2:η z=1 := η.one_of_mem_closedBall (K4 hz)
  rw [show v n k a=qw 2 (h2 n k a) from rfl,hd,
   show h2 n k a z=dbar (fun w=>f n k w a) z from by simp only [h2,Kp hS,v2,Complex.ofReal_one,Lb],
   Lf]
 let M_unif:R0:=2*C_gJ+32*C_g;let H_pack : ℕ→ Y→ (Fin (J.N*r)→ Y):=fun n z idx=>h n (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 z
 have hH:∀ n idx,U7 (fun z=>‖H_pack n z idx‖ ^ 2) (K0 (0:Y) (7 / 8)) U6 :=
  fun n idx =>
   ((((h6 n _ _).continuousOn.sub (hk n _ _).continuous.continuousOn).norm.pow 2).mono
    (K5 (by norm_num:(7 / 8:R0) < 1))).integrableOn_compact (D0 _ _)
    |>.mono_set K4
 have hJ:∀ n idx,∫ z in K0 (0:Y) (7 / 8),‖H_pack n z idx‖ ^ 2≤ M_unif:=by
  intro n idx;set k:=(finProdFinEquiv.symm idx).1;set a:=(finProdFinEquiv.symm idx).2
  have hl:U7 (fun z=>‖f n k z a‖ ^ 2) (K0 (0:Y) (7 / 8)) U6 :=
   (h3 _ (((h6 n k a).continuousOn.norm).pow 2)).mono_set (K7 (by norm_num))
  have ho:U7 (fun z=>‖v n k a z‖ ^ 2) (K0 (0:Y) (7 / 8)) U6 :=
   (h8 n k a).integrableOn
  have hG:=V2 (hH n idx) ((hl.add ho).const_mul 2) D2
   fun z _=>by change ‖f n k z a - v n k a z‖ ^ 2≤ 2*(‖f n k z a‖ ^ 2+‖v n k a z‖ ^ 2);have vz:=pow_le_pow_left₀ (B3 _) (Ku (f n k z a) (v n k a z)) 2;nlinarith [G8 (‖f n k z a‖ - ‖v n k a z‖)]
  dsimp only [U1] at hG;rw [V8,V6 hl ho] at hG
  have vB : ∫ z in K0 (0:Y) (7 / 8),‖f n k z a‖ ^ 2≤ C_gJ:=by
   calc ∫ z in K0 (0:Y) (7 / 8),‖f n k z a‖ ^ 2
       ≤ ∫ z in K0 (0:Y) (15 / 16),‖f n k z a‖ ^ 2 :=
         Zb (h3 _ (((h6 n k a).continuousOn.norm).pow 2))
           (L0 fun _=>G8 _) (K7 (by norm_num)).eventuallyLE
     _≤ ∫ z in K0 (0:Y) (15 / 16),∑ b:Fin r,‖f n k z b‖ ^ 2 :=
         V2 (h3 _ (((h6 n k a).continuousOn.norm).pow 2))
           (h3 _ (N0 W0 fun b _=>((h6 n k b).continuousOn.norm).pow 2))
           D2 fun z _=>Z8 (f:=fun b:Fin r=>‖f n k z b‖ ^ 2)
             (fun _ _=>G8 _) (Z9 a)
     _≤ C_gJ:=hr n k
  have vC : ∫ z in K0 (0:Y) (7 / 8),‖v n k a z‖ ^ 2≤ 16*C_g:=by
   have vn:q02 J h5 (ψ n)≤ 1:=by
    have vF:=hψ_dbar n
    have h1:(1:R0) / ((n:R0)+1)≤ 1:=div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := R0) n]) (by positivity)
    linarith
   calc ∫ z in K0 (0:Y) (7 / 8),‖v n k a z‖ ^ 2
       ≤ ∫ z:Y,‖v n k a z‖ ^ 2:=setIntegral_le_integral (h8 n k a) (L0 fun _=>G8 _)
     _≤ 16*C_g*q02 J h5 (ψ n):=hP n k a
     _≤ 16*C_g*1:=G6 vn (by positivity)
     _=16*C_g:=Lc _
  dsimp only [M_unif];linarith
 obtain ⟨φ,H_lim,hφ_mono,hZ,hi,vd⟩ :=
  q2d (J.N*r) (by norm_num:(0:R0) < 13 / 16) (by norm_num:(13 / 16:R0) < 7 / 8)
   (fun n idx=>hV n _ _) hH hJ
 let H:Fin J.N→ Y→ (Fin r→ Y):=fun k z a=>H_lim z (finProdFinEquiv (k,a))
 have hf:∀ k a,Zm (fun m=>∫ z in K0 (0:Y) (13 / 16),‖f (φ m) k z a - H k z a‖ ^ 2)
   Zn (𝓝 0):=by
  intro k a
  have hX:Zm (fun m=>∫ z in K0 (0:Y) (13 / 16),‖v (φ m) k a z‖ ^ 2) Zn (𝓝 0):=by
   have h0:Zm (fun m=>16*C_g*(1 / ((φ m:R0)+1))) Zn (𝓝 0):=by simpa [Ld] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := R0)).comp hφ_mono.tendsto_atTop).const_mul (16*C_g)
   refine squeeze_zero (fun m=>M2 D2 fun _ _=>G8 _) (fun m => ?_) h0
   calc ∫ z in K0 (0:Y) (13 / 16),‖v (φ m) k a z‖ ^ 2
       ≤ ∫ z:Y,‖v (φ m) k a z‖ ^ 2:=setIntegral_le_integral (h8 (φ m) k a) (L0 fun _=>G8 _)
     _≤ 16*C_g*q02 J h5 (ψ (φ m)):=hP (φ m) k a
     _≤ 16*C_g*(1 / ((φ m:R0)+1)):=G6 (hψ_dbar (φ m)).le (by positivity)
  have hT:Zm (fun m=>∫ z in K0 (0:Y) (13 / 16),‖h (φ m) k a z - H k z a‖ ^ 2) Zn (𝓝 0):=by simpa [H_pack,H,Equiv.symm_apply_apply] using vd (finProdFinEquiv (k,a))
  refine squeeze_zero (fun m=>M2 D2 fun _ _=>G8 _) (fun m => ?_)
   (by simpa using (hT.const_mul 2).add (hX.const_mul 2))
  have hM:=hi (finProdFinEquiv (k,a))
  have hQ:=(h6 (φ m) k a).continuousOn.mono (K5 (by norm_num:(13 / 16:R0) < 1))
  have vc:M8 (v (φ m) k a) (K1 (0:Y) (13 / 16)) :=
   (hk (φ m) k a).continuous.continuousOn
  have ve:U7 (fun z=>‖f (φ m) k z a - H k z a‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   (((hQ.sub hM).norm).pow 2).integrableOn_compact (D0 _ _) |>.mono_set K4
  have hN:U7 (fun z=>‖h (φ m) k a z - H k z a‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   ((((hQ.sub vc).sub hM).norm).pow 2).integrableOn_compact (D0 _ _) |>.mono_set K4
  have v1:U7 (fun z=>‖v (φ m) k a z‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   (h8 (φ m) k a).integrableOn
  have hG:=V2 ve ((hN.add v1).const_mul 2) D2 fun z _=>by
   have vx:f (φ m) k z a - H k z a=(h (φ m) k a z - H k z a)+v (φ m) k a z:=by dsimp only [h];ring
   rw [vx];have vz:=pow_le_pow_left₀ (B3 _) (Kb (h (φ m) k a z - H k z a) (v (φ m) k a z)) 2;change ‖(h (φ m) k a z - H k z a)+v (φ m) k a z‖ ^ 2≤ 2*(‖h (φ m) k a z - H k z a‖ ^ 2+‖v (φ m) k a z‖ ^ 2);nlinarith [G8 (‖h (φ m) k a z - H k z a‖ - ‖v (φ m) k a z‖)]
  dsimp only [U1] at hG;rw [V8,V6 hN v1] at hG;linarith
 have hE:=q34 E J (fun m=>f (φ m))
  (fun m=>h6 (φ m))
  (fun m k l y hq vk=>by
   simp only [f,Q0,(J.f k).left_inv hq,(J.f l).left_inv vk]
   exact (h9 (φ m)).compat (J.i k) (J.i l) y trivial (J.sb k hq) (J.sb l vk))
  H (fun k a=>hi (finProdFinEquiv (k,a))) hf
 have hu:=q2j vv E vy J (fun m=>f (φ m))
  (fun m=>h6 (φ m)) (fun m k z hS he=>(ht (φ m) k z hS he).1)
  H (fun k a=>hZ (finProdFinEquiv (k,a))) (fun k a=>hi (finProdFinEquiv (k,a)))
  hf hE
 have vt:(1:R0)≤ 0:=by
  have v4:Zm (fun m=>∑ k:Fin J.N,∑ a:Fin r,
    ∫ z in K0 (0:Y) (13 / 16),‖f (φ m) k z a - H k z a‖ ^ 2) Zn (𝓝 0):=by
   convert tendsto_finsetSum W0 fun k _=>tendsto_finsetSum W0 fun a _=>hf k a;simp
  refine ge_of_tendsto v4 (L0 fun m => ?_)
  rw [← hψ_norm (φ m)];unfold q0f
  refine Z4 fun k _ => ?_
  have hn:∀ a:Fin r,U7 (fun z=>‖f (φ m) k z a‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   fun a=>(h3 _ (((h6 (φ m) k a).continuousOn.norm).pow 2)).mono_set (K7 (by norm_num))
  simp_rw [show ∀ a:Fin r,∫ z in K0 (0:Y) (13 / 16),‖f (φ m) k z a - H k z a‖ ^ 2 =
   ∫ z in K0 (0:Y) (13 / 16),‖f (φ m) k z a‖ ^ 2 from
    fun a=>V1 D2 fun z hz=>by simp [hu k z a hz]]
  rw [← integral_finsetSum _ fun a _=>hn a];let Sk:=q0 J W k∩K0 (0:Y) (13 / 16)
  have v5 : ∫ z in q0 J W k,
    J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2 =
    ∫ z in Sk,J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2:=by
   refine qk (q2 J h5 k).measurableSet
    W3 ?_
   rintro z ⟨x,⟨hm,ha⟩,rfl⟩ vb
   have v0:x∉(J.f k).cS (3 / 4):=fun vA =>
    vb ⟨⟨x,⟨hm,ha⟩,rfl⟩,((J.f k).tBi ha).mpr
     (q28 _ (by norm_num) vA)⟩
   rw [(J.f k).left_inv ha,J.pz k x v0,Le]
  rw [v5]
  have hD:∀ z∈Sk,J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2 ≤
    ∑ a:Fin r,‖f (φ m) k z a‖ ^ 2:=fun z ⟨vi,_⟩=>by
   rw [← (hY (φ m) k z vi).1]
   rcases vi with ⟨x,⟨hm,ha⟩,rfl⟩;rw [(J.f k).left_inv ha]
   have vG:J.p0 k x≤ 1:=(Z8 (fun l _=>J.pn l x) (Z9 k)).trans_eq (hA x hm);nlinarith [Z3 (s:=W0) fun a _=>G8 ‖f (φ m) k ((J.f k).tf x) a‖]
  have hc:U7 (fun z=>∑ a:Fin r,‖f (φ m) k z a‖ ^ 2) (K0 (0:Y) (13 / 16)) U6 :=
   integrable_finsetSum W0 fun a _=>hn a
  have hW:U7 (fun z=>J.p0 k ((J.f k).iv z) *
    ∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2) Sk U6:=by
   have vm:M8 (fun z=>J.p0 k ((J.f k).iv z)) Sk :=
    (J.pS k).continuous.continuousOn.congr (fun z hz=>by
     simp [qz,K7 (by norm_num:(13 / 16:R0)≤ 1) hz.2])
   have vg:U9 (fun z=>J.p0 k ((J.f k).iv z) *
     ∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2) (volume.restrict Sk) :=
    (vm.mul (N0 W0 fun a _ =>
     (((Qa J h5 (ψ (φ m)) k a).continuousOn.mono W3).norm).pow 2)).aestronglyMeasurable
     ((q2 J h5 k).inter K6).measurableSet
   refine (hc.mono_set W4).mono' vg ?_
   filter_upwards [V5 ((q2 J h5 k).inter K6).measurableSet] with z hz
   rw [L8 (B4 (J.pn k _) (Z3 fun _ _=>G8 _))];exact hD z hz
  calc ∫ z in Sk,J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖Q0 J (ψ (φ m)) k z a‖ ^ 2
      ≤ ∫ z in Sk,∑ a:Fin r,‖f (φ m) k z a‖ ^ 2 :=
        V2 hW (hc.mono_set W4)
          ((q2 J h5 k).inter K6).measurableSet hD
    _≤ ∫ z in K0 (0:Y) (13 / 16),∑ a:Fin r,‖f (φ m) k z a‖ ^ 2 :=
        Zb hc
          (L0 fun _=>Z3 fun _ _=>G8 _) Set.inter_subset_right.eventuallyLE
 linarith
theorem q2x (hH : ¬ D3 (W8:Set X))
  (E:HC A r) {W:Set X} (h0:D4 W) (hF:D3 (B9 W))
  (J:FC A (B9 W)) :
  ∃ C:R0,0 < C∧∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
   (∑ k:Fin J.N,∫ z in q0 J W k,
    J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖qd J ψ k z a‖ ^ 2) ≤
   C*(∑ k:Fin J.N,∫ z in q0 J W k,
    J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖q5 J (q4 h0 ψ) k z a‖ ^ 2):=by
 obtain ⟨C0,hu,hv⟩:=q2u hH (qc E) h0 hF J
 have hd:∀ k:Fin J.N,∃ m M:R0,0 < m∧0 < M ∧
   ∀ z∈K1 (0:Y) (3 / 4),
    m≤ ‖deriv (Q3 J k) z‖ ^ 2∧‖deriv (Q3 J k) z‖ ^ 2≤ M:=fun k=>by
  have hE:=(qm J k).analyticOnNhd K6
  have hl:M8 (fun z=>‖deriv (Q3 J k) z‖ ^ 2) (K1 (0:Y) (3 / 4)) :=
   ((hE.deriv.continuousOn.mono (K5 (by norm_num))).norm).pow 2
  obtain ⟨z1,hG,hp⟩:=(D0 (0:Y) (3 / 4)).exists_isMinOn (Metric.nonempty_closedBall.mpr (by norm_num)) hl
  obtain ⟨z2,hI,ho⟩:=(D0 (0:Y) (3 / 4)).exists_isMaxOn (Metric.nonempty_closedBall.mpr (by norm_num)) hl
  exact ⟨_,_,Zh (norm_pos_iff.mpr (q0r J k (K5 (by norm_num) hG))),
   Zh (norm_pos_iff.mpr (q0r J k (K5 (by norm_num) hI))),
   fun z hz=>⟨hp hz,ho hz⟩⟩
 choose m_d M_d hm_pos hM_pos hder_b using hd
 let M_max:R0:=1+∑ k:Fin J.N,M_d k;let h4:R0:=1+∑ k:Fin J.N,(m_d k)⁻¹
 have he:0 < M_max:=by have:=Z3 (s:=W0) fun k _=>(hM_pos k).le;linarith
 have hq:0 < h4:=by have:=Z3 (s:=W0) fun k _=>inv_nonneg.mpr (hm_pos k).le;linarith
 refine ⟨C0*M_max*h4,by positivity,fun ψ hψ => ?_⟩
 obtain ⟨K₀,ht,hC,hf⟩:=id hψ
 have hn:∀ k:Fin J.N,∃ Kc:Set Y,D3 Kc∧Kc⊆q0 J W k ∧
   Kc=(J.f k).tf '' (K₀∩(J.f k).cS (3 / 4)):=fun k=>by
  let Kx:=K₀∩(J.f k).cS (3 / 4)
  have hm:Kx⊆W∩(J.f k).source:=fun _ h=>⟨hC h.1,q6 _ (by norm_num) h.2⟩
  exact ⟨_,(ht.inter_right ((J.f k).iCs (by norm_num)).isClosed).image_of_continuousOn
   ((J.f k).continuousOn_toFun.mono (hm.trans W4)),W7 hm,rfl⟩
 have hs:(∑ k:Fin J.N,∫ z in q0 J W k,
   J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖qd J ψ k z a‖ ^ 2)≤ M_max*q0f J W ψ := by
  unfold q0f;rw [Z6];refine Z4 fun k _ => ?_
  rw [← V8];obtain ⟨Kc,h9,h8,h7⟩:=hn k
  have hb:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W k) :=
   (J.pS k).continuous.continuousOn.congr (by
    rintro _ ⟨x,⟨_,h3⟩,rfl⟩;simp [qz,(J.f k).tB h3])
  have hg:U7 (fun z=>J.p0 k ((J.f k).iv z) *
    ∑ a:Fin r,‖qd J ψ k z a‖ ^ 2) (q0 J W k) U6 :=
   qa (q2 J h0 k) h9 h8
    (hb.mul (N0 W0 fun a _=>((Qi J h0 ψ k a).continuousOn.norm).pow 2))
    (by rintro _ ⟨x,⟨h5,h3⟩,rfl⟩ hc;by_cases hxcl:x∈(J.f k).cS (3 / 4)
        · simp [qd,(J.f k).left_inv h3,hf (J.i k) x h5 (J.sb k h3) (fun h=>hc (h7 ▸ ⟨x,⟨h,hxcl⟩,rfl⟩))]
        · simp [(J.f k).left_inv h3,J.pz k x hxcl])
  have hh:U7 (fun z=>M_max*(J.p0 k ((J.f k).iv z) *
    ∑ a:Fin r,‖Q0 J ψ k z a‖ ^ 2)) (q0 J W k) U6 :=
   (qa (q2 J h0 k) h9 h8
    (hb.mul (N0 W0 fun a _=>((Qa J h0 ψ k a).continuousOn.norm).pow 2))
    (by rintro _ ⟨x,⟨h5,h3⟩,rfl⟩ hc;by_cases hxcl:x∈(J.f k).cS (3 / 4)
        · simp [Q0,(J.f k).left_inv h3,hf (J.i k) x h5 (J.sb k h3) (fun h=>hc (h7 ▸ ⟨x,⟨h,hxcl⟩,rfl⟩))]
        · simp [(J.f k).left_inv h3,J.pz k x hxcl])).const_mul M_max
  refine V2 hg hh (q2 J h0 k).measurableSet ?_
  rintro _ ⟨x,⟨_,h3⟩,rfl⟩
  by_cases hxcl:x∈(J.f k).cS (3 / 4)
  · have hk:(J.f k).tf x∈K1 (0:Y) (3 / 4):=by
     rw [K3,D9,DC.tf,B2,L3,
      L8 (J.f k).hradius.le,Ll (J.f k).hradius]
     simpa [DC.cS,K3,B0] using hxcl.2
    have hD : ‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2≤ M_max:=by have h1:=(hder_b k _ hk).2;have h2:=Z8 (fun j _=>(hM_pos j).le) (Z9 k);dsimp only [M_max];linarith
    have ha : ∑ a:Fin r,‖qd J ψ k ((J.f k).tf x) a‖ ^ 2 =
      ‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2*∑ a:Fin r,‖Q0 J ψ k ((J.f k).tf x) a‖ ^ 2:=by
     rw [Z6];refine Z5 rfl fun a _=>by simp only [qd,Q0,U0,B6,B1,Lk]
    rw [ha]
    have hr:=B4 (J.pn k ((J.f k).iv ((J.f k).tf x)))
     (Z3 (s:=W0) fun a _=>G8 ‖Q0 J ψ k ((J.f k).tf x) a‖)
    have:=G7 hD hr
    linarith
  · rw [(J.f k).left_inv h3,J.pz k x hxcl];simp
 have hw:q02 J h0 ψ≤ h4*(∑ k:Fin J.N,∫ z in q0 J W k,
   J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖q5 J (q4 h0 ψ) k z a‖ ^ 2):=by
  unfold q02;rw [Z6];refine Z4 fun k _ => ?_
  rw [← V8];obtain ⟨Kc,h9,h8,h7⟩:=hn k
  have hb:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W k) :=
   (J.pS k).continuous.continuousOn.congr (by
    rintro _ ⟨x,⟨_,h3⟩,rfl⟩;simp [qz,(J.f k).tB h3])
  have h6:∀ x∈W,x∈(J.f k).source→ x∉K₀ →
    (∀ a,ql J (q4 h0 ψ) k ((J.f k).tf x) a=0) ∧
    (∀ a,q5 J (q4 h0 ψ) k ((J.f k).tf x) a=0):=fun x h5 h3 hi=>by
   have hO:D4 ((J.f k).tf '' ((W \ K₀)∩(J.f k).source)) :=
    (J.f k).tI (h0.sdiff ht.isClosed)
   refine ⟨fun a => ?_,fun a => ?_⟩
   · rw [← Qt J h0 ψ k a ⟨x,⟨h5,h3⟩,rfl⟩]
     have hy:(fun ζ => Q0 J ψ k ζ a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
      filter_upwards [hO.mem_nhds ⟨x,⟨⟨h5,hi⟩,h3⟩,rfl⟩] with ζ hζ
      rcases hζ with ⟨y,⟨⟨hA,hx⟩,hj⟩,rfl⟩
      simp [Q0,(J.f k).left_inv hj,hf (J.i k) y hA (J.sb k hj) hx]
     rw [qg hy,Qn]
   · rw [← Qh J h0 ψ k a ⟨x,⟨h5,h3⟩,rfl⟩]
     have hy:(fun ζ => qd J ψ k ζ a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
      filter_upwards [hO.mem_nhds ⟨x,⟨⟨h5,hi⟩,h3⟩,rfl⟩] with ζ hζ
      rcases hζ with ⟨y,⟨⟨hA,hx⟩,hj⟩,rfl⟩
      simp [qd,(J.f k).left_inv hj,hf (J.i k) y hA (J.sb k hj) hx]
     rw [qg hy,Qn]
  have hg:U7 (fun z=>J.p0 k ((J.f k).iv z) *
    ∑ a:Fin r,‖ql J (q4 h0 ψ) k z a‖ ^ 2) (q0 J W k) U6 :=
   qa (q2 J h0 k) h9 h8
    (hb.mul (N0 W0 fun a _ =>
     (((qh (q2 J h0 k) (Qa J h0 ψ k a)).congr
      (fun z hz=>(Qt J h0 ψ k a hz).symm)).norm).pow 2))
    (by rintro _ ⟨x,⟨h5,h3⟩,rfl⟩ hc;by_cases hxcl:x∈(J.f k).cS (3 / 4)
        · simp [(h6 x h5 h3 (fun h=>hc (h7 ▸ ⟨x,⟨h,hxcl⟩,rfl⟩))).1]
        · simp [(J.f k).left_inv h3,J.pz k x hxcl])
  have hh:U7 (fun z=>h4*(J.p0 k ((J.f k).iv z) *
    ∑ a:Fin r,‖q5 J (q4 h0 ψ) k z a‖ ^ 2)) (q0 J W k) U6 :=
   (qa (q2 J h0 k) h9 h8
    (hb.mul (N0 W0 fun a _ =>
     (((qh (q2 J h0 k) (Qi J h0 ψ k a)).congr
      (fun z hz=>(Qh J h0 ψ k a hz).symm)).norm).pow 2))
    (by rintro _ ⟨x,⟨h5,h3⟩,rfl⟩ hc;by_cases hxcl:x∈(J.f k).cS (3 / 4)
        · simp [(h6 x h5 h3 (fun h=>hc (h7 ▸ ⟨x,⟨h,hxcl⟩,rfl⟩))).2]
        · simp [(J.f k).left_inv h3,J.pz k x hxcl])).const_mul h4
  refine V2 hg hh (q2 J h0 k).measurableSet ?_
  rintro _ ⟨x,⟨_,h3⟩,rfl⟩
  by_cases hxcl:x∈(J.f k).cS (3 / 4)
  · have hk:(J.f k).tf x∈K1 (0:Y) (3 / 4):=by
     rw [K3,D9,DC.tf,B2,L3,
      L8 (J.f k).hradius.le,Ll (J.f k).hradius]
     simpa [DC.cS,K3,B0] using hxcl.2
    have hB:1≤ h4*‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2:=by
     have h1:=(hder_b k _ hk).1
     have h2:(m_d k)⁻¹≤ h4:=by
      have:=Z8 (fun j _=>inv_nonneg.mpr (hm_pos j).le) (Z9 k)
      dsimp only [h4];linarith
     calc (1:R0)=(m_d k)⁻¹ * m_d k:=(Zi (hm_pos k).ne').symm
       _≤ h4*‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2:=mul_le_mul h2 h1 (hm_pos k).le hq.le
    have ha : ∑ a:Fin r,‖q5 J (q4 h0 ψ) k ((J.f k).tf x) a‖ ^ 2 =
      ‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2 *
       ∑ a:Fin r,‖ql J (q4 h0 ψ) k ((J.f k).tf x) a‖ ^ 2:=by
     rw [Z6];refine Z5 rfl fun a _=>by
      simp only [q5,ql,U0,B6,B1,L3,
       L8 (G8 _),norm_star,Lk];ring
    rw [ha]
    have hr:=B4 (J.pn k ((J.f k).iv ((J.f k).tf x)))
     (Z3 (s:=W0) fun a _=>G8 ‖ql J (q4 h0 ψ) k ((J.f k).tf x) a‖)
    have:=G7 hB hr
    linarith
  · rw [(J.f k).left_inv h3,J.pz k x hxcl];simp
 calc (∑ k:Fin J.N,∫ z in q0 J W k,
       J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖qd J ψ k z a‖ ^ 2)
     ≤ M_max*q0f J W ψ := hs
   _≤ M_max*(C0*q02 J h0 ψ):=G6 (hv ψ hψ) he.le
   _≤ M_max*(C0*(h4*(∑ k:Fin J.N,∫ z in q0 J W k,
         J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖q5 J (q4 h0 ψ) k z a‖ ^ 2))) :=
       G6 (G6 hw hu.le) he.le
   _=(C0*M_max*h4)*(∑ k:Fin J.N,∫ z in q0 J W k,
         J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖q5 J (q4 h0 ψ) k z a‖ ^ 2):=by ring
end TheoremU
end MO259966.L2Coercivity
end
end S5
section S6
open MO259966.RiemannAtlas.DC
namespace MO259966.DbarLocal
open scoped Manifold ContDiff ComplexConjugate Matrix
open MeasureTheory Filter Topology
open MO259966.DbarCalc MO259966.WeylMontel MO259966.WeylLemma MO259966.RiemannAtlas MO259966.L2Coercivity
open HC
noncomputable section
section BasicHelpers
private lemma q0e {S:Set Y} {β:Type} [G1 β]
  [MeasurableSpace β] [BorelSpace β] [Zero β] (h0:D1 S) {f:Y→ β}
  (hf:M8 f S) : Measurable (S.indicator f):=by
 classical
 refine measurable_of_isOpen fun U hU => ?_
 have h3:S.indicator f ⁻¹' U=(S∩f ⁻¹' U)∪(Sᶜ∩if (0:β)∈U then W8 else ∅):=by ext z;by_cases hz:z∈S <;> simp [Set.indicator,hz]
 rw [h3];obtain ⟨V,h4,h2⟩:=continuousOn_iff'.mp hf U hU
 have h1:S∩f ⁻¹' U=S∩V:=by rw [Set.inter_comm S V,← h2,Set.inter_comm]
 rw [h1]
 exact (h0.inter h4.measurableSet).union (h0.compl.inter (by split_ifs <;> simp))
lemma q2a {D:Set Y} (hD:D4 D) {f:Y→ Y}
  (ha:∀ K:Set Y,D3 K→ K⊆D→ V0 f 2 (volume.restrict K))
  (h0:∀ φ:Y→ Y,N8 R0 ∞ φ→ G0 φ→ B8 φ⊆D →
   ∫ z in D,f z * φ z=0) :
  ∀ᵐ z ∂(volume.restrict D),f z=0:=by
 let ℬ : Set (Set Y):={B | ∃(c:Y) (r:R0),0 < r∧K1 c (2*r)⊆D∧B=K0 c r}
 have hℬ_open:∀ B∈ℬ,D4 B:=by rintro _ ⟨_,_,_,_,rfl⟩;exact K6
 have hℬ_cov:D = ⋃₀ ℬ := by
  ext z;constructor
  · intro hz
    obtain ⟨ε,h9,hεD⟩:=Metric.isOpen_iff.mp hD z hz
    exact Set.mem_sUnion.mpr ⟨K0 z (ε / 4),
     ⟨z,ε / 4,by positivity,(K5 (by linarith)).trans hεD,rfl⟩,
     K9 (by positivity)⟩
  · rintro ⟨_,⟨c,r,hr,h6,rfl⟩,hz⟩
    exact h6 (Metric.ball_subset_closedBall.trans (K8 (by linarith)) hz)
 obtain ⟨𝒞,h𝒞_cnt,h𝒞_sub,h𝒞_cov⟩:=TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open;rw [← hℬ_cov] at h𝒞_cov;rw [← h𝒞_cov,Set.sUnion_eq_iUnion];have _:Countable 𝒞 := h𝒞_cnt.to_subtype;rw [ae_restrict_iUnion_iff];rintro ⟨B,hB⟩;obtain ⟨c,r,hr,h6,rfl⟩:=h𝒞_sub hB;let K:=K1 c (2*r);let f₀ : Y→ Y:=K.indicator f
 have h3:V0 f₀ 2 U6:=by rw [memLp_indicator_iff_restrict Metric.isClosed_closedBall.measurableSet];exact ha K (D0 _ _) h6
 have h8:∀ ε:R0,0 < ε→ ε < r→ ∀ z∈K0 c r,Q8 ε f₀ z=0:=by
  intro ε h9 hj z hz;let φ:Y→ Y:=fun w=>(Q4 ε (z - w) : Y)
  have hg:N8 R0 ∞ φ :=
   Complex.ofRealCLM.contDiff.comp ((qq ε).comp (contDiff_const.sub contDiff_id))
  have h5:B8 φ⊆K1 z ε := by
   refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
   by_contra h4
   rw [K3,B0,not_le] at h4;apply hw;simp only [φ,Complex.ofReal_eq_zero]
   exact Qj h9 (by rw [norm_sub_rev];exact h4.le)
  have h7:K1 z ε⊆K:=fun w hw=>by
   rw [K3,B0] at hw ⊢;rw [K2,B0] at hz;have hq:=Kb (w - z) (z - c)
   have hs:(w - z)+(z - c)=w - c:=by ring
   rw [hs] at hq;linarith
  have hb:G0 φ := Ln
   (D0 z ε) (subset_closure.trans h5)
  have he:B8 φ⊆D:=h5.trans (h7.trans h6)
  have hf:Q8 ε f₀ z=∫ w in D,f w * φ w:=by
   unfold Q8
   rw [← setIntegral_univ,qk MeasurableSet.univ (Lq D)
    (fun w _ hu=>by
     have h4:w∉B8 φ := fun h=>hu (he h);have hd:φ w=0:=B7 h4
     dsimp only [φ] at hd;simp [hd])]
   refine V1 hD.measurableSet fun w hw => ?_
   by_cases hwK:w∈K
   · simp [f₀,W5 hwK,φ,Ks]
   · have h4:w∉B8 φ := fun h=>hwK (h7 (h5 h))
     have hd:φ w=0:=B7 h4;simp [f₀,W6 hwK,hd]
  rw [hf];exact h0 φ hg hb he
 have hh:K0 c r⊆K :=
  Metric.ball_subset_closedBall.trans (K8 (by linarith))
 have hi:U7 (fun z=>‖f z‖ ^ 2) (K0 c r) U6 :=
  ((ha K (D0 _ _) h6).mono_measure
   (Measure.restrict_mono hh Zf)).integrable_norm_pow (by norm_num)
 have ho : ∫ z in K0 c r,‖f z‖ ^ 2=0:=by
  apply Lh _ (M1 fun _=>G8 _);have hl:=q2r h3
  refine ge_of_tendsto hl ?_
  obtain ⟨N,hN⟩:=exists_nat_gt (1 / r)
  refine Filter.eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  set ε:R0:=1 / ((n:R0)+1)
  have h9:0 < ε := by positivity
  have hj:ε < r:=by
   dsimp only [ε];rw [Lm (by positivity)]
   have h1:1 / r < (n:R0)+1:=by have:(N:R0)≤ (n:R0):=Nat.cast_le.mpr hn;linarith
   linarith [(Lm hr).mp h1]
  have hk : ∫ z in K0 c r,‖f z‖ ^ 2=∫ z in K0 c r,‖Q8 ε f₀ z - f₀ z‖ ^ 2 :=
   V1 D2 fun z hz=>by rw [h8 ε h9 hj z hz];simp [f₀,W5 (hh hz)]
  rw [hk]
  have h2:=h3.integrable_norm_pow (by norm_num)
  have ht:=q0w h9 h3.aestronglyMeasurable h2
  have hm:U9 (Q8 ε f₀) U6:=by
   have hp:U9 (fun p:Y × Y=>(Q4 ε (p.1 - p.2) : Y)*f₀ p.2) (volume.prod U6) :=
    (Complex.continuous_ofReal.comp ((qq ε).continuous.comp
     (continuous_fst.sub continuous_snd))).aestronglyMeasurable.mul h3.aestronglyMeasurable.comp_snd
   exact hp.integral_prod_right'
  have hc:U8 (fun z:Y=>‖Q8 ε f₀ z - f₀ z‖ ^ 2) U6 :=
   ((ht.1.add h2).const_mul 2).mono' (((hm.sub h3.aestronglyMeasurable).norm).pow 2)
    (L0 fun z=>by
     rw [L8 (G8 _)];have hv:=pow_le_pow_left₀ (B3 _) (Ku (Q8 ε f₀ z) (f₀ z)) 2;change ‖Q8 ε f₀ z - f₀ z‖ ^ 2≤ 2*(‖Q8 ε f₀ z‖ ^ 2+‖f₀ z‖ ^ 2)
     nlinarith [G8 (‖Q8 ε f₀ z‖ - ‖f₀ z‖)])
  exact setIntegral_le_integral hc (L0 fun _=>G8 _)
 exact ((M5 (fun _=>G8 _) hi).mp ho).mono fun z hz =>
  norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
variable {X : Type} [G1 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
def q4e {E:HC A r} {W W':Set X} (α:F0 E W') (h0:W⊆W') :
  F0 E W where
 val := α.val
 smooth i a:=(α.smooth i a).mono (W7 (Set.inter_subset_inter_left _ h0))
 compat i j x hxW hxi hxj := α.compat i j x (h0 hxW) hxi hxj
def q1b (E:HC A r) (W:Set X) : F0 E W where
 val _ _:=0
 smooth _ _:=N9
 compat _ _ _ _ _ _:=by simp
def q1m (E:HC A r) (W:Set X) : SS E W where
 val _ _:=0
 smooth _ _:=N9
 compat _ _ _ _ _ _:=by simp
lemma q06 (E:HC A r) (W:Set X) :
  Q2 E W (q1m E W) :=
 ⟨∅,isCompact_empty,Set.empty_subset _,fun _ _ _ _ _=>rfl⟩
def q1s {E:HC A r} {W:Set X} (s1 s2:SS E W) : SS E W where
 val i x:=s1.val i x+s2.val i x
 smooth i a:=(s1.smooth i a).add (s2.smooth i a)
 compat i j x hxW hxi hxj:=by rw [s1.compat i j x hxW hxi hxj,s2.compat i j x hxW hxi hxj,T2]
lemma Qf {E:HC A r} {W:Set X} {s1 s2:SS E W}
  (h1:Q2 E W s1) (h2:Q2 E W s2) :
  Q2 E W (q1s s1 s2):=by
 obtain ⟨K₁,h5,h8,h6⟩:=h1;obtain ⟨K₂,h9,h7,h4⟩:=h2
 refine ⟨K₁∪K₂,h5.union h9,Set.union_subset h8 h7,fun i x h0 h3 hx => ?_⟩
 simp [q1s,h6 i x h0 h3 (fun h=>hx (Or.inl h)),
  h4 i x h0 h3 (fun h=>hx (Or.inr h))]
lemma q43 {E:HC A r} {W:Set X} (h0:D4 W)
  (s1 s2:SS E W) (i:A.ι) {x:X} (h4:x∈W) (h3:x∈(A.ch i).source) :
  (q4 h0 (q1s s1 s2)).val i x=(q4 h0 s1).val i x+(q4 h0 s2).val i x:=by
 ext a;simp only [q4,q1s,U1]
 have h1:N3 R0 (fun z=>s1.val i ((A.ch i).iv z) a) ((A.ch i).tf x) :=
  ((s1.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h4,h3⟩,rfl⟩)).differentiableAt (by simp)
 have h2:N3 R0 (fun z=>s2.val i ((A.ch i).iv z) a) ((A.ch i).tf x) :=
  ((s2.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h4,h3⟩,rfl⟩)).differentiableAt (by simp)
 exact q44 h1 h2
lemma q31 {E:HC A r} {W:Set X} (h0:D4 W)
  (c:Y) (s:SS E W) (i:A.ι) {x:X} (h3:x∈W) (h2:x∈(A.ch i).source) :
  (q4 h0 (Qs c s)).val i x=c•(q4 h0 s).val i x:=by
 ext a;simp only [q4,Qs,U0,B6]
 have h1:N3 R0 (fun z=>s.val i ((A.ch i).iv z) a) ((A.ch i).tf x) :=
  ((s.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h3,h2⟩,rfl⟩)).differentiableAt (by simp)
 exact q3j c h1
lemma q25 {E:HC A r} {W:Set X} (h0:D4 W)
  (s1 s2:SS E W) (i:A.ι) {x:X} (h4:x∈W) (h3:x∈(A.ch i).source) :
  (q4 h0 (q00 s1 s2)).val i x=(q4 h0 s1).val i x - (q4 h0 s2).val i x:=by
 ext a;simp only [q4,q00,U2]
 have h1:N3 R0 (fun z=>s1.val i ((A.ch i).iv z) a) ((A.ch i).tf x) :=
  ((s1.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h4,h3⟩,rfl⟩)).differentiableAt (by simp)
 have h2:N3 R0 (fun z=>s2.val i ((A.ch i).iv z) a) ((A.ch i).tf x) :=
  ((s2.smooth i a).contDiffAt (((A.ch i).tI h0).mem_nhds ⟨x,⟨h4,h3⟩,rfl⟩)).differentiableAt (by simp)
 exact q4h h1 h2
end BasicHelpers
section CoverHilbert
variable {X : Type} [G1 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
abbrev qi {K:Set X} (J:FC A K) (W:Set X) (r : ℕ) :=
 PiLp 2 (fun k:Fin J.N=>Lp (M7 Y (Fin r)) 2 (volume.restrict (q0 J W k)))
lemma Ql {D:Set Y} {f:Y→ (Fin r→ Y)}
  (hm:∀ a:Fin r,U9 (fun z=>f z a) (volume.restrict D))
  (h1:U7 (fun z=>∑ a:Fin r,‖f z a‖ ^ 2) D U6) :
  V0 (fun z=>U4 2 (f z)) 2 (volume.restrict D):=by
 have h0:U9 f (volume.restrict D) :=
  (aemeasurable_pi_lambda f fun a=>(hm a).aemeasurable).aestronglyMeasurable
 have h2:U9 (fun z=>U4 2 (f z)) (volume.restrict D) :=
  (PiLp.continuous_toLp 2 (fun _:Fin r=>Y)).comp_aestronglyMeasurable h0
 rw [M6 h2];exact h1.congr (L0 fun z=>(EuclideanSpace.norm_sq_eq (U4 2 (f z))).symm)
def Qp {K:Set X} (J:FC A K) (W:Set X)
  (f:Fin J.N→ Y→ (Fin r→ Y))
  (h0:∀ k,V0 (fun z=>U4 2 (f k z)) 2 (volume.restrict (q0 J W k))) :
  qi J W r :=
 U4 2 fun k=>(h0 k).toLp (fun z=>U4 2 (f k z))
lemma Q9 {K:Set X} (J:FC A K) (W:Set X)
  (f:Fin J.N→ Y→ (Fin r→ Y))
  (h0:∀ k,V0 (fun z=>U4 2 (f k z)) 2 (volume.restrict (q0 J W k)))
  (k:Fin J.N) :
  ∀ᵐ z ∂(volume.restrict (q0 J W k)),
   ((Qp J W f h0).ofLp k:Y→ M7 Y (Fin r)) z=U4 2 (f k z) :=
 (h0 k).coeFn_toLp
lemma q07 {K:Set X} (J:FC A K) (W:Set X)
  (v w:qi J W r) :
  Ka Y v w=∑ k:Fin J.N,∫ z in q0 J W k,
   ∑ a:Fin r,(((w.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
    star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a):=by
 rw [PiLp.inner_apply]
 refine Z5 rfl fun k _ => ?_
 rw [L2.inner_def]
 refine V3 (L0 fun z => ?_)
 dsimp only;rw [EuclideanSpace.inner_eq_star_dotProduct];rfl
lemma q0d {K:Set X} (J:FC A K) (W:Set X)
  (v:qi J W r) :
  ‖v‖ ^ 2=∑ k:Fin J.N,∫ z in q0 J W k,
   ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2:=by
 have h1:(‖v‖ ^ 2:R0)=(Ka Y v v).re:=by have h:=inner_self_eq_norm_sq_to_K (𝕜 := Y) v;rw [h];norm_cast
 rw [h1,q07,Complex.re_sum]
 refine Z5 rfl fun k _ => ?_
 have h0:U8 (fun z=>∑ a:Fin r,
   (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
    star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a))
   (volume.restrict (q0 J W k)):=by
  have h3:=(M6 (Lp.memLp (v.ofLp k)).aestronglyMeasurable).mp (Lp.memLp (v.ofLp k))
  have h2:(fun z=>∑ a:Fin r,
    (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
     star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)) =
    fun z=>((‖((v.ofLp k:Y→ M7 Y (Fin r)) z)‖ ^ 2:R0) : Y):=by
   ext z;rw [EuclideanSpace.norm_sq_eq,Complex.ofReal_sum]
   refine Z5 rfl fun a _ => ?_
   rw [Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [h2];exact Complex.ofRealCLM.integrable_comp h3
 change RCLike.re (∫ z in q0 J W k,∑ a:Fin r,
  (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
   star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a))=_
 rw [← integral_re h0]
 refine V3 (L0 fun z => ?_)
 change (∑ a:Fin r,
  (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
   star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)).re=_
 rw [Complex.re_sum]
 refine Z5 rfl fun a _ => ?_
 rw [Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
def Qv {K:Set X} (J:FC A K) (W:Set X)
  (v:qi J W r) : qi J W r :=
 Qp J W (fun k z a=>star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)) fun k=>by
  have h0:=Lp.memLp (v.ofLp k)
  refine Ql (fun a => ?_) ?_
  · exact Complex.continuous_conj.comp_aestronglyMeasurable
     (((continuous_apply a).comp (PiLp.continuous_ofLp 2 (fun _:Fin r=>Y))).comp_aestronglyMeasurable
      h0.aestronglyMeasurable)
  · have h1:=(M6 h0.aestronglyMeasurable).mp h0
    exact h1.congr (L0 fun z=>by
     dsimp only;rw [EuclideanSpace.norm_sq_eq]
     refine Z5 rfl fun a _=>by rw [norm_star])
def qj {K:Set X} (J:FC A K) (W:Set X) {E:HC A r}
  (v:qi J W r) (η:F0 (qc E) W) : Y :=
 ∑ k:Fin J.N,∫ z in q0 J W k,
  (L9 (J.p0 k ((J.f k).iv z)) : Y) *
   ∑ a:Fin r,(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)*q5 J η k z a
def qb {K:Set X} (J:FC A K) (E:HC A r) (W:Set X)
  (v:qi J W r) (k:Fin J.N) (i:A.ι) (x:X) : Fin r→ Y :=
 @dite _ (x∈(J.f k).source) (T7 _)
  (fun _=>(L9 (J.p0 k x) : Y) •
   (E.g i (J.i k) x*ᵥ(fun a=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp a))))
  (fun _=>0)
def Q7 {K:Set X} (J:FC A K) (E:HC A r) (W:Set X)
  (v:qi J W r) (i:A.ι) (x:X) : Fin r→ Y :=
 ∑ k:Fin J.N,qb J E W v k i x
lemma q3h {K:Set X} (J:FC A K) (E:HC A r) (W:Set X)
  (v:qi J W r) (i j:A.ι) {x:X} (h1:x∈(A.ch i).source) (h2:x∈(A.ch j).source) :
  Q7 J E W v i x=E.g i j x*ᵥQ7 J E W v j x:=by
 unfold Q7 qb;rw [Matrix.mulVec_sum]
 refine Z5 rfl fun k _ => ?_
 split_ifs with h0
 · rw [T3,T4,E.cocycle i j (J.i k) x h1 h2 (J.sb k h0)]
 · simp
lemma q1g [T2Space X] {K:Set X} (J:FC A K)
  (E:HC A r) {W:Set X} (hs:D4 W) (v:qi J W r)
  (k:Fin J.N) (i:A.ι) (a:Fin r) (L:Set Y) (hD:D3 L)
  (hi:L⊆(A.ch i).tf '' (W∩(A.ch i).source)) :
  V0 (fun w=>qb J E W v k i ((A.ch i).iv w) a) 2 (volume.restrict L):=by
 let S_ik:Set Y:=(A.ch i).tf '' (W∩(J.f k).source∩(A.ch i).source);have hd:D4 S_ik:=(A.ch i).tI (hs.inter (J.f k).iO);let Kx:Set X:=(A.ch i).iv '' L∩(J.f k).cS (3 / 4)
 have hv:L⊆K0 (0:Y) 1:=hi.trans (by
  rintro _ ⟨x,⟨_,h2⟩,rfl⟩;exact (A.ch i).tB h2)
 have hH:D3 Kx :=
  (hD.image_of_continuousOn ((A.ch i).continuousOn_invFun.mono (hv.trans K4))).inter_right
   ((J.f k).iCs (by norm_num)).isClosed
 have h0:Kx⊆W∩(J.f k).source∩(A.ch i).source:=by
  rintro _ ⟨⟨w,hb,rfl⟩,hh⟩
  rcases hi hb with ⟨y,⟨v2,hS⟩,rfl⟩
  rw [(A.ch i).left_inv hS] at hh ⊢
  exact ⟨⟨v2,q6 _ (by norm_num) hh⟩,hS⟩
 let L_k:Set Y:=(A.ch i).tf '' Kx
 have ha:D3 L_k:=hH.image_of_continuousOn
  ((A.ch i).continuousOn_toFun.mono (h0.trans W4))
 have h9:L_k⊆Qc (A.ch i) (J.f k):=by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h0 hx).2 (h0 hx).1.2
 have h5:L_k⊆S_ik:=W7 h0
 have h7:M8 (fun w=>J.p0 k ((A.ch i).iv w)) L_k:=by
  have hY:M8 (fun z=>J.p0 k ((J.f k).iv z)) (K0 (0:Y) 1) :=
   (J.pS k).continuous.continuousOn.congr fun z hz=>by simp [qz,hz]
  refine (hY.comp ((q3 (A.ch i) (J.f k)).continuousOn.mono h9)
   (fun w hw=>by rcases hw with ⟨x,hx,rfl⟩;rw [q8 _ _ (h0 hx).2];exact (J.f k).tB (h0 hx).1.2)).congr fun w hw => ?_
  rcases hw with ⟨x,hx,rfl⟩
  dsimp only [Ky];rw [(A.ch i).left_inv (h0 hx).2,q8 _ _ (h0 hx).2,(J.f k).left_inv (h0 hx).1.2]
 have hN:∃ M:R0,0≤ M∧∀ w∈L_k,
   J.p0 k ((A.ch i).iv w) *
    (∑ b:Fin r,‖E.g i (J.i k) ((A.ch i).iv w) a b‖ ^ 2) *
    (‖deriv (q1 (A.ch i) (J.f k)) w‖ ^ 2)⁻¹≤ M:=by
  rcases L_k.eq_empty_or_nonempty with he | hC
  · exact ⟨0,Zf,fun w hw=>False.elim (by rwa [he] at hw)⟩
  · have hq:M8 (fun w=>∑ b:Fin r,‖E.g i (J.i k) ((A.ch i).iv w) a b‖ ^ 2) L_k :=
     N0 W0 fun b _ =>
      (((E.holo i (J.i k) a b).continuousOn.mono (h9.trans (by
       rintro _ ⟨x,⟨h3,h2⟩,rfl⟩
       exact q7 _ _ h2 (J.sb k h3)))).norm).pow 2
    have hQ:=(q3 (A.ch i) (J.f k)).analyticOnNhd (Q5 _ _)
    have hV:M8 (fun w=>(‖deriv (q1 (A.ch i) (J.f k)) w‖ ^ 2)⁻¹) L_k :=
     (((hQ.deriv.continuousOn.mono h9).norm).pow 2).inv₀ fun w hw=>by
      rcases hw with ⟨x,hx,rfl⟩
      exact Ze 2 (norm_ne_zero_iff.mpr (qp _ _ (h0 hx).2 (h0 hx).1.2))
    obtain ⟨w0,_,hw₀⟩:=ha.exists_isMaxOn hC ((h7.mul hq).mul hV);exact ⟨max 0 _,Km _ _,fun w hw=>(hw₀ hw).trans (Ko _ _)⟩
 obtain ⟨M,hZ,hO⟩:=hN;let τ := q1 (A.ch i) (J.f k)
 have hf:(J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source)⊆q0 J W k :=
  W7 fun x hx=>⟨hx.1.1,hx.2⟩
 have ho:U7 (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z‖ ^ 2) (q0 J W k) U6 :=
  (M6 (Lp.memLp (v.ofLp k)).aestronglyMeasurable).mp (Lp.memLp (v.ofLp k))
 have hl:U7 (fun z=>∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp b)‖ ^ 2)
   ((J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source)) U6 :=
  (ho.mono_set hf).congr
   (L0 fun z=>EuclideanSpace.norm_sq_eq _)
 have hn:U7 (fun w=>‖deriv τ w‖ ^ 2 *
   ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ w)).ofLp b)‖ ^ 2) S_ik U6 :=
  qn (A.ch i) (J.f k) hs hl
 have hE:U9 (fun z=>(v.ofLp k:Y→ M7 Y (Fin r)) z)
   (volume.restrict ((J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source))) :=
  (Lp.memLp (v.ofLp k)).aestronglyMeasurable.mono_measure (Measure.restrict_mono hf Zf)
 obtain ⟨g_m,hW,ht⟩:=hE
 have hj:∀ᵐ w ∂(volume.restrict S_ik),
   ((v.ofLp k:Y→ M7 Y (Fin r)) (τ w))=g_m (τ w):=by
  have hk:U7 (fun _:Y=>(0:R0))
    ((J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source)) U6:=integrableOn_zero
  have hm:U7 (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2)
    ((J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source)) U6 :=
   hk.congr (ht.mono fun z hz=>by dsimp only at hz ⊢;rw [hz,Lf,Lj,zero_pow two_ne_zero])
  have hy:=qn (A.ch i) (J.f k) hs hm
  have hK : ∫ w in S_ik,‖deriv τ w‖ ^ 2*‖(v.ofLp k:Y→ M7 Y (Fin r)) (τ w) - g_m (τ w)‖ ^ 2=0:=by
   have hG:=qr (A.ch i) (J.f k) hs
    (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2)
   have hU : ∫ z in (J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source),
     ‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2=0:=by
    calc ∫ z in (J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source),
          ‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2
        = ∫ _ in (J.f k).tf '' (W∩(A.ch i).source∩(J.f k).source),(0:R0) :=
          V3 (ht.mono fun z hz=>by dsimp only at hz ⊢;rw [hz,Lf,Lj,zero_pow two_ne_zero])
      _=0:=Zc _ _
   simp only [B6] at hG
   change ∫ w in (A.ch i).tf '' (W∩(J.f k).source∩(A.ch i).source),
    ‖deriv (q1 (A.ch i) (J.f k)) w‖ ^ 2 *
     ‖(v.ofLp k:Y→ M7 Y (Fin r)) (q1 (A.ch i) (J.f k) w) -
      g_m (q1 (A.ch i) (J.f k) w)‖ ^ 2=0
   rw [← hG,hU]
  have hX:=(M5 (fun _=>B4 (G8 _) (G8 _)) hy).mp hK
  filter_upwards [hX,V5 hd.measurableSet] with w v1 v0
  rcases v0 with ⟨x,⟨⟨_,h3⟩,h2⟩,rfl⟩
  have hC : ‖deriv τ ((A.ch i).tf x)‖ ^ 2≠0 :=
   Ze 2 (norm_ne_zero_iff.mpr (qp (A.ch i) (J.f k) h2 h3))
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v1).resolve_left hC)))
 let fn:Y→ Y:=fun w=>qb J E W v k i ((A.ch i).iv w) a
 have h8:∀ w∈L,w∉L_k→ fn w=0:=fun w hb h6=>by
  dsimp only [fn,qb]
  by_cases h3:(A.ch i).iv w∈(J.f k).source
  · rw [Kp h3]
    rcases hi hb with ⟨x,⟨_,h2⟩,rfl⟩
    rw [(A.ch i).left_inv h2] at h3 ⊢
    have hh:x∉(J.f k).cS (3 / 4):=fun v3 =>
     h6 ⟨x,⟨⟨(A.ch i).tf x,hb,(A.ch i).left_inv h2⟩,v3⟩,rfl⟩
    simp [J.pz k x hh]
  · rw [Kq h3];rfl
 have hc:U9 fn (volume.restrict L):=by
  let hg:Y→ Y:=fun w =>
   (L_k.indicator (fun u=>(L9 (J.p0 k ((A.ch i).iv u)) : Y)) w) *
    (L_k.indicator (fun u=>∑ b:Fin r,
     (L_k.indicator (fun ζ => E.g i (J.i k) ((A.ch i).iv ζ) a b) u) *
      (g_m (S_ik.indicator τ u)).ofLp b) w)
  have hI:Measurable (S_ik.indicator τ) :=
   q0e hd.measurableSet
    ((q3 (A.ch i) (J.f k)).continuousOn.mono
     (by rintro _ ⟨x,⟨⟨_,h3⟩,h2⟩,rfl⟩;exact q7 _ _ h2 h3))
  have hM:StronglyMeasurable (fun w=>g_m (S_ik.indicator τ w)):=hW.comp_measurable hI
  have h1:StronglyMeasurable (L_k.indicator fun u=>(L9 (J.p0 k ((A.ch i).iv u)) : Y)) :=
   (q0e ha.measurableSet
    (Complex.continuous_ofReal.continuousOn.comp
     (Real.continuous_sqrt.continuousOn.comp h7 (Set.mapsTo_univ _ _))
     (Set.mapsTo_univ _ _))).stronglyMeasurable
  have hF:StronglyMeasurable hg:=by
   refine h1.mul (StronglyMeasurable.indicator (Finset.stronglyMeasurable_fun_sum W0 fun b _ => ?_) ha.measurableSet)
   have hq:M8 (fun ζ => E.g i (J.i k) ((A.ch i).iv ζ) a b) L_k :=
    (E.holo i (J.i k) a b).continuousOn.mono (h9.trans (by
     rintro _ ⟨x,⟨h3,h2⟩,rfl⟩
     exact q7 _ _ h2 (J.sb k h3)))
   exact (q0e ha.measurableSet hq).stronglyMeasurable.mul
    (((continuous_apply b).comp (PiLp.continuous_ofLp 2 (fun _:Fin r=>Y))).comp_stronglyMeasurable hM)
  refine hF.aestronglyMeasurable.congr ?_
  have hA:∀ᵐ w ∂(volume.restrict L),w∈L_k →
    ((v.ofLp k:Y→ M7 Y (Fin r)) (τ w))=g_m (τ w):=by
   have hR:∀ᵐ w ∂(volume.restrict L_k),
     ((v.ofLp k:Y→ M7 Y (Fin r)) (τ w))=g_m (τ w) :=
    V4 h5 hj
   rw [ae_restrict_iff' ha.measurableSet] at hR;exact ae_restrict_of_ae hR
  filter_upwards [hA,V5 hD.measurableSet] with w hP hb
  by_cases h6:w∈L_k
  · rcases h6 with ⟨x,hx,rfl⟩
    have h3:=(h0 hx).1.2;have h2:=(h0 hx).2;have h4:(A.ch i).tf x∈L_k:=⟨x,hx,rfl⟩;have hB:τ ((A.ch i).tf x)=(J.f k).tf x:=q8 (A.ch i) (J.f k) h2
    have hL:g_m ((J.f k).tf x)=(v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x):=by rw [← hB,← hP h4]
    dsimp only [hg,fn,qb]
    rw [W5 h4,W5 h4,W5 (h5 h4),
     (A.ch i).left_inv h2,Kp h3,hB,hL]
    simp only [U0,B6,T1,Ke]
    congr 1;refine Z5 rfl fun b _ => ?_
    rw [W5 h4,(A.ch i).left_inv h2]
  · simp [hg,W6 h6,h8 w hb h6]
 rw [M6 hc]
 have hp:U7 (fun w=>M*(S_ik.indicator (fun u=>‖deriv τ u‖ ^ 2 *
   ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ u)).ofLp b)‖ ^ 2) w)) L U6:=by
  have h1:U8 (S_ik.indicator fun u=>‖deriv τ u‖ ^ 2 *
    ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ u)).ofLp b)‖ ^ 2) U6 :=
   (M4 hd.measurableSet).mpr hn
  exact (h1.const_mul M).integrableOn
 refine hp.mono' ((hc.norm).pow 2) ?_
 filter_upwards [V5 hD.measurableSet] with w hb
 rw [L8 (G8 _)]
 by_cases h6:w∈L_k
 · rcases h6 with ⟨x,hx,rfl⟩
   have h3:=(h0 hx).1.2;have h2:=(h0 hx).2;have h4:(A.ch i).tf x∈L_k:=⟨x,hx,rfl⟩;rw [W5 (h5 h4)];dsimp only [fn,qb]
   rw [(A.ch i).left_inv h2,Kp h3,U0,B6,B1,
    L3,L8 (Ly _),Lk,
    Z0 (J.pn k x)]
   have hu : ‖(E.g i (J.i k) x *ᵥ
     fun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)) a‖ ^ 2 ≤
     (∑ b:Fin r,‖E.g i (J.i k) x a b‖ ^ 2) *
      ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2:=by
    have h1 : ‖(E.g i (J.i k) x *ᵥ
      fun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)) a‖ ≤
      ∑ b:Fin r,‖E.g i (J.i k) x a b‖ *
       ‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ := by
     change ‖∑ b:Fin r,E.g i (J.i k) x a b*_‖≤ _;exact (Kd _ _).trans (Z4 fun b _=>(B1 _ _).le)
    exact (pow_le_pow_left₀ (B3 _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
   have hr:0 < ‖deriv τ ((A.ch i).tf x)‖ ^ 2 :=
    Zh (norm_pos_iff.mpr (qp (A.ch i) (J.f k) h2 h3))
   have hT:=G7 (hO _ h4) hr.le;rw [(A.ch i).left_inv h2,Kt,Zi hr.ne',Lc] at hT;have hJ:τ ((A.ch i).tf x)=(J.f k).tf x:=q8 (A.ch i) (J.f k) h2;rw [hJ]
   calc J.p0 k x*‖(E.g i (J.i k) x *ᵥ
           fun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)) a‖ ^ 2
       ≤ J.p0 k x*((∑ b:Fin r,‖E.g i (J.i k) x a b‖ ^ 2) *
           ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2) :=
         G6 hu (J.pn k x)
     _=(J.p0 k x*∑ b:Fin r,‖E.g i (J.i k) x a b‖ ^ 2) *
           ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2:=by ring
     _≤ (M*‖deriv τ ((A.ch i).tf x)‖ ^ 2) *
           ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2 :=
         G7 hT (Z3 fun _ _=>G8 _)
     _=M*(‖deriv τ ((A.ch i).tf x)‖ ^ 2 *
           ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2):=by ring
 · rw [h8 w hb h6,Lj,zero_pow two_ne_zero]
   exact B4 hZ (Set.indicator_nonneg (fun _ _=>B4 (G8 _) (Z3 fun _ _=>G8 _)) _)
lemma q35 [T2Space X] {K:Set X} (J:FC A K)
  (E:HC A r) {W:Set X} (h2:D4 W) (v:qi J W r)
  (i:A.ι) (a:Fin r) (L:Set Y) (h3:D3 L)
  (h0:L⊆(A.ch i).tf '' (W∩(A.ch i).source)) :
  V0 (fun w=>Q7 J E W v i ((A.ch i).iv w) a) 2 (volume.restrict L):=by
 have h1:=memLp_finset_sum W0 fun k _=>q1g J E h2 v k i a L h3 h0
 exact h1.ae_eq (L0 fun w=>by simp [Q7])
theorem q2f [T2Space X] {K:Set X} (J:FC A K)
  (E:HC A r) {W:Set X} (h4:D4 W)
  (v:qi J W r) (i₀ : A.ι) (a0:Fin r) (φ:Y→ Y)
  (h7:N8 R0 ∞ φ) (h0:G0 φ)
  (h3:B8 φ⊆(A.ch i₀).tf '' (W∩(A.ch i₀).source)) :
  qj J W v (q4 h4 (Qg (qc E) i₀ (A.ch i₀) Set.Subset.rfl a0 φ h7 h0 h3)) =
   ∫ w:Y,Q7 J E W v i₀ ((A.ch i₀).iv w) a0*dbar φ w:=by
 let ψ := Qg (qc E) i₀ (A.ch i₀) Set.Subset.rfl a0 φ h7 h0 h3;let Kx:Set X:=(A.ch i₀).iv '' B8 φ
 have hm:B8 φ⊆K1 (0:Y) 1:=h3.trans (by
  rintro _ ⟨x,⟨_,hT⟩,rfl⟩;exact K4 ((A.ch i₀).tB hT))
 have hH:D3 Kx:=h0.isCompact.image_of_continuousOn ((A.ch i₀).continuousOn_invFun.mono hm)
 have hs:Kx⊆W∩(A.ch i₀).source:=by rintro _ ⟨w,hw,rfl⟩;rcases h3 hw with ⟨y,⟨hS,ho⟩,rfl⟩;rw [(A.ch i₀).left_inv ho];exact ⟨hS,ho⟩
 have h6:M9 (dbar φ):=q10 h7
 have h1:∀ w:Y,w∉B8 φ→ dbar φ w=0:=fun w hw=>by
  have hj:φ =ᶠ[𝓝 w] fun _=>0:=by
   filter_upwards [(Ki φ).isOpen_compl.mem_nhds hw] with u hu
   exact B7 hu
  rw [qg hj,Qn]
 have hl:∀ k:Fin J.N,
   ∫ z in q0 J W k,(L9 (J.p0 k ((J.f k).iv z)) : Y) *
    ∑ a:Fin r,(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)*q5 J (q4 h4 ψ) k z a =
   ∫ w:Y,qb J E W v k i₀ ((A.ch i₀).iv w) a0*dbar φ w:=by
  intro k;let S1:=(J.f k).tf '' (W∩(A.ch i₀).source∩(J.f k).source);let S2:=(A.ch i₀).tf '' (W∩(J.f k).source∩(A.ch i₀).source);have hr:S1⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
  have hb:∀ z∈q0 J W k,z∉S1→ ∀ a:Fin r,q5 J (q4 h4 ψ) k z a=0:=by
   rintro z ⟨x,⟨hc,h2⟩,rfl⟩ hn a;rw [← Qh J h4 ψ k a ⟨x,⟨hc,h2⟩,rfl⟩];have hB:x∉Kx:=fun hK=>hn ⟨x,⟨⟨hc,(hs hK).2⟩,h2⟩,rfl⟩
   have hO:D4 ((J.f k).tf '' ((W \ Kx)∩(J.f k).source)) :=
    (J.f k).tI (h4.sdiff hH.isClosed)
   have hj:(fun ζ => qd J ψ k ζ a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
    filter_upwards [hO.mem_nhds ⟨x,⟨⟨hc,hB⟩,h2⟩,rfl⟩] with ζ hζ
    rcases hζ with ⟨y,⟨⟨_,hR⟩,h8⟩,rfl⟩
    simp only [qd,(J.f k).left_inv h8,ψ,Qg,U0,B6]
    split_ifs with ho
    · have hk:(A.ch i₀).tf y∉B8 φ := fun h=>hR ⟨(A.ch i₀).tf y,h,(A.ch i₀).left_inv ho.1⟩
      simp [B7 hk]
    · simp
   rw [qg hj,Qn]
  rw [qk (q2 J h4 k).measurableSet hr
   (fun z hU hn=>by simp [hb z hU hn])]
  have he:∀ z∈S1,∀ a:Fin r,
    q5 J (q4 h4 ψ) k z a =
     ((‖deriv (q1 (J.f k) (A.ch i₀)) z‖ ^ 2:R0) : Y) *
      (E.g i₀ (J.i k) ((J.f k).iv z) a0 a *
       dbar φ (q1 (J.f k) (A.ch i₀) z)):=by
   rintro z ⟨x,⟨⟨hc,h5⟩,h2⟩,rfl⟩ a;rw [← Qh J h4 ψ k a ⟨x,⟨hc,h2⟩,rfl⟩];have hP:D4 S1:=(J.f k).tI (h4.inter (A.ch i₀).iO)
   have hj:(fun ζ => qd J ψ k ζ a) =ᶠ[𝓝 ((J.f k).tf x)]
     fun ζ => (deriv (q1 (J.f k) (A.ch i₀)) ζ *
      E.g i₀ (J.i k) ((J.f k).iv ζ) a0 a) *
       φ (q1 (J.f k) (A.ch i₀) ζ):=by
    filter_upwards [hP.mem_nhds ⟨x,⟨⟨hc,h5⟩,h2⟩,rfl⟩] with ζ hζ
    rcases hζ with ⟨y,⟨⟨_,hd⟩,h8⟩,rfl⟩
    have hC:=J.sb k h8
    have hA:q1 (J.f k) (A.ch i₀) ((J.f k).tf y)=(A.ch i₀).tf y :=
     q8 (J.f k) (A.ch i₀) h8
    have hF:deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf y) =
      deriv (q1 (A.ch (J.i k)) (A.ch i₀)) ((A.ch (J.i k)).tf y) *
       deriv (Q3 J k) ((J.f k).tf y):=by
     have hI:q1 (J.f k) (A.ch i₀) =ᶠ[𝓝 ((J.f k).tf y)]
       q1 (A.ch (J.i k)) (A.ch i₀) ∘ Q3 J k:=by
      filter_upwards [(Q5 (J.f k) (A.ch i₀)).mem_nhds
       (q7 _ _ h8 hd)] with u hu
      rcases hu with ⟨y',⟨hW,hv⟩,rfl⟩
      simp only [Ky,Q3,q8 _ _ hv,
       q8 _ _ (J.sb k hv)]
     rw [hI.deriv_eq]
     have hp:=(q3 (A.ch (J.i k)) (A.ch i₀)).differentiableAt
      ((Q5 _ _).mem_nhds (q7 _ _ hC hd))
     have hE:=(qm J k).differentiableAt
      (Metric.isOpen_ball.mem_nhds ((J.f k).tB h8))
     rw [← show Q3 J k ((J.f k).tf y)=(A.ch (J.i k)).tf y from
      q8 _ _ h8] at hp ⊢
     exact deriv_comp ((J.f k).tf y) hp hE
    simp only [qd,(J.f k).left_inv h8,ψ,Qg,Kp (⟨hd,hC⟩ : y∈(A.ch i₀).source∧y∈(A.ch (J.i k)).source),
     qc,U0,B6,Matrix.smul_mulVec,T1,Ke,
     Pi.single_apply,Matrix.transpose_apply,mul_ite,Lc,Ld,Finset.sum_ite_eq',
     Z9,ite_true,hA,hF]
    ring
   rw [qg hj]
   have hi:N3 Y (fun ζ => deriv (q1 (J.f k) (A.ch i₀)) ζ *
     E.g i₀ (J.i k) ((J.f k).iv ζ) a0 a) ((J.f k).tf x):=by
    have ha:=Q5 (J.f k) (A.ch i₀);have h9:=q7 (J.f k) (A.ch i₀) h2 h5
    have hp:N3 Y (deriv (q1 (J.f k) (A.ch i₀))) ((J.f k).tf x) :=
     ((q3 (J.f k) (A.ch i₀)).analyticOnNhd ha).deriv.differentiableOn.differentiableAt
      (ha.mem_nhds h9)
    have hE:N3 Y (fun ζ => E.g i₀ (J.i k) ((J.f k).iv ζ) a0 a) ((J.f k).tf x):=by
     have hJ:(fun ζ => E.g i₀ (J.i k) ((J.f k).iv ζ) a0 a) =ᶠ[𝓝 ((J.f k).tf x)]
       (fun w=>E.g i₀ (J.i k) ((A.ch i₀).iv w) a0 a) ∘ q1 (J.f k) (A.ch i₀):=by
      filter_upwards [ha.mem_nhds h9] with ζ hζ
      rcases hζ with ⟨y,⟨hd,h8⟩,rfl⟩
      simp only [Ky,(J.f k).left_inv h8,q8 _ _ h8,
       (A.ch i₀).left_inv hd]
     rw [hJ.differentiableAt_iff]
     have ht:=(E.holo i₀ (J.i k) a0 a).differentiableAt
      ((Q5 _ _).mem_nhds (q7 _ _ h5 (J.sb k h2)))
     rw [← q8 (J.f k) (A.ch i₀) h2] at ht
     exact ht.comp ((J.f k).tf x)
      ((q3 (J.f k) (A.ch i₀)).differentiableAt (ha.mem_nhds h9))
    exact hp.mul hE
   have hq:N3 Y (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x) :=
    (q3 (J.f k) (A.ch i₀)).differentiableAt
     ((Q5 _ _).mem_nhds (q7 _ _ h2 h5))
   have hf:N3 R0 (φ ∘ q1 (J.f k) (A.ch i₀)) ((J.f k).tf x) :=
    (h7.differentiable (by simp) _).comp _ (hq.restrictScalars R0)
   change dbar (fun ζ => (deriv (q1 (J.f k) (A.ch i₀)) ζ *
    E.g i₀ (J.i k) ((J.f k).iv ζ) a0 a) *
    (φ ∘ q1 (J.f k) (A.ch i₀)) ζ) ((J.f k).tf x)=_
   rw [q1q (hi.restrictScalars R0) hf,qy hi,Le,Kz]
   rw [q0n (h7.differentiable (by simp) _) hq]
   have hQ:deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x) *
     star (deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)) =
     ((‖deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)‖ ^ 2:R0) : Y):=by
    rw [Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
   linear_combination (E.g i₀ (J.i k) ((J.f k).iv ((J.f k).tf x)) a0 a *
    dbar φ (q1 (J.f k) (A.ch i₀) ((J.f k).tf x)))*hQ
  let G_k:Y→ Y:=fun w =>
   qb J E W v k i₀ ((A.ch i₀).iv w) a0*dbar φ w
  have hD : ∫ z in S1,(L9 (J.p0 k ((J.f k).iv z)) : Y) *
    ∑ a:Fin r,(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)*q5 J (q4 h4 ψ) k z a =
    ∫ z in S1,‖deriv (q1 (J.f k) (A.ch i₀)) z‖ ^ 2 •
     G_k (q1 (J.f k) (A.ch i₀) z):=by
   refine V1 ((J.f k).tI (h4.inter (A.ch i₀).iO)).measurableSet fun z hz => ?_
   simp_rw [he z hz]
   rcases hz with ⟨x,⟨⟨_,h5⟩,h2⟩,rfl⟩
   dsimp only [G_k,qb]
   rw [q8 (J.f k) (A.ch i₀) h2,(A.ch i₀).left_inv h5,
    (J.f k).left_inv h2,Kp h2]
   simp only [Lu,U0,B6,T1,Ke];rw [Z6,Z6,Z7,Z6]
   refine Z5 rfl fun a _=>by ring
  rw [hD];dsimp only [S1];rw [← qr (J.f k) (A.ch i₀) h4 G_k]
  symm
  rw [← setIntegral_univ]
  refine qk MeasurableSet.univ (Lq S2) fun w _ hM => ?_
  by_cases hG:w∈B8 φ
  · rcases h3 hG with ⟨x,⟨hc,h5⟩,rfl⟩
    have hy:x∉(J.f k).source:=fun h2=>hM ⟨x,⟨⟨hc,h2⟩,h5⟩,rfl⟩;dsimp only [G_k,qb];rw [(A.ch i₀).left_inv h5,Kq hy];simp
  · simp [G_k,h1 w hG]
 have hh:∀ k:Fin J.N,
   U8 (fun w:Y=>qb J E W v k i₀ ((A.ch i₀).iv w) a0*dbar φ w) U6:=by
  intro k;have hV:=q1g J E h4 v k i₀ a0 (B8 φ) h0.isCompact h3
  have hX:IsFiniteMeasure (volume.restrict (B8 φ)) :=
   ⟨by rw [Measure.restrict_apply_univ];exact h0.isCompact.measure_lt_top⟩
  have hL:U7 (fun w=>qb J E W v k i₀ ((A.ch i₀).iv w) a0) (B8 φ) U6 :=
   hV.integrable one_le_two
  have hg:G0 (dbar φ) :=
   Ln h0.isCompact fun w hw=>by by_contra hk;exact hw (h1 w hk)
  obtain ⟨Mφ,hMφ⟩:=hg.exists_bound_of_continuous h6
  have hN:(fun w=>qb J E W v k i₀ ((A.ch i₀).iv w) a0*dbar φ w) =
    (B8 φ).indicator (fun w=>qb J E W v k i₀ ((A.ch i₀).iv w) a0*dbar φ w):=by
   ext w;by_cases hw:w∈B8 φ
   · simp [W5 hw]
   · simp [W6 hw,h1 w hw]
  rw [hN,M4 (Ki φ).measurableSet]
  exact (hL.norm.const_mul (max Mφ 0)).mono'
   (hL.aestronglyMeasurable.mul h6.aestronglyMeasurable)
   (L0 fun w=>by
    rw [B1,Ks]
    exact G7 ((hMφ w).trans (Km Mφ 0)) (B3 _))
 unfold qj;rw [Z5 rfl fun k _=>hl k];rw [← integral_finsetSum W0 fun k _=>hh k]
 refine V3 (L0 fun w => ?_)
 simp [Q7,Z7]
theorem q48 [T2Space X] (E:HC A r) {W:Set X} (hd:D4 W)
  (J:FC A (B9 W)) (α:F0 E W)
  (i₀ : A.ι) (a0:Fin r) (φ:Y→ Y)
  (h5:N8 R0 ∞ φ) (h3:G0 φ)
  (h2:B8 φ⊆(A.ch i₀).tf '' (W∩(A.ch i₀).source)) :
  q01 J W α (Qg (qc E) i₀ (A.ch i₀) Set.Subset.rfl a0 φ h5 h3 h2) =
   ∫ w:Y,α.val i₀ ((A.ch i₀).iv w) a0 * φ w:=by
 let ψ := Qg (qc E) i₀ (A.ch i₀) Set.Subset.rfl a0 φ h5 h3 h2;obtain ⟨O_pou,_,hf,hc⟩:=J.ps;have hg:∀ x∈W,∑ k:Fin J.N,J.p0 k x=1:=fun x hx=>hc x (hf (Kg hx))
 have hb:∀ k:Fin J.N,
   ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,ql J α k z a*qd J ψ k z a =
   ∫ w:Y,(J.p0 k ((A.ch i₀).iv w) : Y)*(α.val i₀ ((A.ch i₀).iv w) a0 * φ w):=by
  intro k;let S1:=(J.f k).tf '' (W∩(A.ch i₀).source∩(J.f k).source);let S2:=(A.ch i₀).tf '' (W∩(J.f k).source∩(A.ch i₀).source);have he:S1⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
  rw [qk (q2 J hd k).measurableSet he (by
   rintro _ ⟨x,⟨h4,h1⟩,rfl⟩ hE;have hk:x∉(A.ch i₀).source:=fun h=>hE ⟨x,⟨⟨h4,h⟩,h1⟩,rfl⟩;simp only [qd,(J.f k).left_inv h1,ψ,Qg];rw [Kq (fun h:x∈(A.ch i₀).source∧x∈(A.ch (J.i k)).source=>hk h.1)]
   simp)]
  let G_k:Y→ Y:=fun w=>(J.p0 k ((A.ch i₀).iv w) : Y)*(α.val i₀ ((A.ch i₀).iv w) a0 * φ w)
  have hm : ∫ z in S1,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,ql J α k z a*qd J ψ k z a =
    ∫ z in S1,‖deriv (q1 (J.f k) (A.ch i₀)) z‖ ^ 2 •
     G_k (q1 (J.f k) (A.ch i₀) z):=by
   refine V1 ((J.f k).tI (hd.inter (A.ch i₀).iO)).measurableSet ?_
   rintro _ ⟨x,⟨⟨h4,h0⟩,h1⟩,rfl⟩;have h7:=J.sb k h1
   have hj:q1 (J.f k) (A.ch i₀) ((J.f k).tf x)=(A.ch i₀).tf x :=
    q8 (J.f k) (A.ch i₀) h1
   have hq:deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x) =
     deriv (q1 (A.ch (J.i k)) (A.ch i₀)) ((A.ch (J.i k)).tf x) *
      deriv (Q3 J k) ((J.f k).tf x):=by
    have hs:q1 (J.f k) (A.ch i₀) =ᶠ[𝓝 ((J.f k).tf x)]
      q1 (A.ch (J.i k)) (A.ch i₀) ∘ Q3 J k:=by
     filter_upwards [(Q5 (J.f k) (A.ch i₀)).mem_nhds
      (q7 _ _ h1 h0)] with u hu
     rcases hu with ⟨y,⟨h6,h9⟩,rfl⟩
     simp only [Ky,Q3,q8 _ _ h9,
      q8 _ _ (J.sb k h9)]
    rw [hs.deriv_eq]
    have hz:=(q3 (A.ch (J.i k)) (A.ch i₀)).differentiableAt
     ((Q5 _ _).mem_nhds (q7 _ _ h7 h0))
    have hJ:=(qm J k).differentiableAt
     (Metric.isOpen_ball.mem_nhds ((J.f k).tB h1))
    rw [← show Q3 J k ((J.f k).tf x)=(A.ch (J.i k)).tf x from
     q8 _ _ h1] at hz ⊢
    exact deriv_comp ((J.f k).tf x) hz hJ
   have hl : ∑ a:Fin r,ql J α k ((J.f k).tf x) a*qd J ψ k ((J.f k).tf x) a =
     ((‖deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)‖ ^ 2:R0) : Y) *
      (α.val i₀ x a0 * φ ((A.ch i₀).tf x)):=by
    have hF := α.compat (J.i k) i₀ x h4 h7 h0
    have hI:ψ.val (J.i k) x =
      deriv (q1 (A.ch (J.i k)) (A.ch i₀)) ((A.ch (J.i k)).tf x) •
       ((E.g i₀ (J.i k) x)ᵀ *ᵥ (φ ((A.ch i₀).tf x)•U3 a0 (1:Y))):=by
     simp only [ψ,Qg,Kp (⟨h0,h7⟩ : x∈(A.ch i₀).source∧x∈(A.ch (J.i k)).source),
      qc,Matrix.smul_mulVec]
    have hG:E.g i₀ (J.i k) x*E.g (J.i k) i₀ x=1:=by rw [E.cocycle i₀ (J.i k) i₀ x h0 h7 h0,E.diag i₀ x h0]
    have ho:=q11 hG (α.val i₀ x) (φ ((A.ch i₀).tf x)•U3 a0 (1:Y))
    have hn : ∑ a:Fin r,α.val i₀ x a*(φ ((A.ch i₀).tf x)•U3 a0 (1:Y)) a =
      α.val i₀ x a0 * φ ((A.ch i₀).tf x):=by
     simp [U0,Pi.single_apply,mul_ite,Lc,Ld]
    have hH:star (deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)) *
      deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x) =
      ((‖deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)‖ ^ 2:R0) : Y):=by
     rw [Ks,Lv,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hp : ∑ a:Fin r,ql J α k ((J.f k).tf x) a*qd J ψ k ((J.f k).tf x) a =
      (star (deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)) *
       deriv (q1 (J.f k) (A.ch i₀)) ((J.f k).tf x)) *
       ∑ a:Fin r,(E.g (J.i k) i₀ x *ᵥ α.val i₀ x) a *
        ((E.g i₀ (J.i k) x)ᵀ *ᵥ (φ ((A.ch i₀).tf x)•U3 a0 (1:Y))) a:=by
     rw [Z6];refine Z5 rfl fun a _ => ?_
     simp only [ql,qd,(J.f k).left_inv h1,hF,hI,U0,B6,
      hq,star_mul']
     ring
    rw [hp,hH,ho,hn]
   dsimp only [G_k];rw [hl,hj,(J.f k).left_inv h1,(A.ch i₀).left_inv h0,Lu];ring
  rw [hm];dsimp only [S1];rw [← qr (J.f k) (A.ch i₀) hd G_k]
  symm
  rw [← setIntegral_univ]
  refine qk MeasurableSet.univ (Lq S2) fun w _ hB => ?_
  by_cases hr:w∈B8 φ
  · rcases h2 hr with ⟨x,⟨h4,h0⟩,rfl⟩
    have hi:x∉(J.f k).source:=fun h1=>hB ⟨x,⟨⟨h4,h1⟩,h0⟩,rfl⟩
    have ha:x∉(J.f k).cS (3 / 4):=fun h=>hi (q6 _ (by norm_num) h)
    simp [G_k,(A.ch i₀).left_inv h0,J.pz k x ha]
  · simp [G_k,B7 hr]
 have hh:∀ k:Fin J.N,
   U8 (fun w:Y=>(J.p0 k ((A.ch i₀).iv w) : Y)*(α.val i₀ ((A.ch i₀).iv w) a0 * φ w)) U6:=by
  intro k
  have ht:M9 (fun w:Y=>(J.p0 k ((A.ch i₀).iv w) : Y) *
    (α.val i₀ ((A.ch i₀).iv w) a0 * φ w)):=by
   rw [continuous_iff_continuousAt];intro w
   by_cases hw:w∈B8 φ
   · rcases h2 hw with ⟨x,⟨h4,h0⟩,rfl⟩
     have hO:D4 ((A.ch i₀).tf '' (W∩(A.ch i₀).source)):=(A.ch i₀).tI hd
     have hA:ContinuousAt (fun u=>(J.p0 k ((A.ch i₀).iv u) : Y)) ((A.ch i₀).tf x):=by
      by_cases h1:x∈(J.f k).source
      · have hv:=(q3 (A.ch i₀) (J.f k)).continuousOn.continuousAt
         ((Q5 _ _).mem_nhds (q7 _ _ h0 h1))
        have hC:=(q0l J k).continuous.continuousAt
         (x:=q1 (A.ch i₀) (J.f k) ((A.ch i₀).tf x))
        have h8:(fun u=>(J.p0 k ((A.ch i₀).iv u) : Y)) =ᶠ[𝓝 ((A.ch i₀).tf x)]
          fun u=>q0c J k (q1 (A.ch i₀) (J.f k) u):=by
         filter_upwards [(Q5 (A.ch i₀) (J.f k)).mem_nhds
          (q7 _ _ h0 h1)] with u hu
         rcases hu with ⟨y,⟨h9,h6⟩,rfl⟩
         rw [(A.ch i₀).left_inv h6,q8 _ _ h6,
          q37 J k ((J.f k).tB h9),(J.f k).left_inv h9]
        exact (hC.comp hv).congr h8.symm
      · have hy:=(A.ch i₀).tI ((J.f k).iCs (ρ := 3 / 4) (by norm_num)).isClosed.isOpen_compl
        have ha:x∉(J.f k).cS (3 / 4):=fun h=>h1 (q6 _ (by norm_num) h)
        have h8:(fun u=>(J.p0 k ((A.ch i₀).iv u) : Y)) =ᶠ[𝓝 ((A.ch i₀).tf x)] fun _=>0:=by
         filter_upwards [hy.mem_nhds ⟨x,⟨ha,h0⟩,rfl⟩] with u hu
         rcases hu with ⟨y,⟨hD,h6⟩,rfl⟩
         simp [(A.ch i₀).left_inv h6,J.pz k y hD]
        exact continuousAt_const.congr h8.symm
     exact hA.mul (((α.smooth i₀ a0).continuousOn.continuousAt (hO.mem_nhds ⟨x,⟨h4,h0⟩,rfl⟩)).mul h5.continuous.continuousAt)
   · have h8:(fun u=>(J.p0 k ((A.ch i₀).iv u) : Y)*(α.val i₀ ((A.ch i₀).iv u) a0 * φ u)) =ᶠ[𝓝 w] fun _=>0:=by
      filter_upwards [(Ki φ).isOpen_compl.mem_nhds hw] with u hu
      simp [B7 hu]
     exact continuousAt_const.congr h8.symm
  exact ht.integrable_of_hasCompactSupport (h3.mul_left.mul_left)
 unfold q01;rw [Z5 rfl fun k _=>hb k];rw [← integral_finsetSum W0 fun k _=>hh k]
 refine V3 (L0 fun w => ?_)
 by_cases hw:w∈B8 φ
 · rcases h2 hw with ⟨x,⟨h4,h0⟩,rfl⟩
   dsimp only;rw [← Z7,← Complex.ofReal_sum,(A.ch i₀).left_inv h0,hg x h4,Complex.ofReal_one,Lb]
 · simp [B7 hw]
theorem q1d [T2Space X] (E:HC A r) {W:Set X} (h2:D4 W)
  (J:FC A (B9 W)) (v:qi J W r) (α:F0 E W)
  (hq:∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
   qj J W v (q4 h2 ψ) = -q01 J W α ψ) :
  ∃ u:SS E W,
   (∀(i:A.ι) (x:X),x∈W→ x∈(A.ch i).source→ (q4 h2 u).val i x = α.val i x) ∧
   ∀(i:A.ι) (a:Fin r),∀ᵐ w ∂(volume.restrict ((A.ch i).tf '' (W∩(A.ch i).source))),
    Q7 J E W v i ((A.ch i).iv w) a=u.val i ((A.ch i).iv w) a:=by
 have hs:∀(i:A.ι) (a:Fin r),
   ∃ f:Y→ Y,N6 R0 ∞ f ((A.ch i).tf '' (W∩(A.ch i).source)) ∧
    (∀ w∈(A.ch i).tf '' (W∩(A.ch i).source),dbar f w = α.val i ((A.ch i).iv w) a) ∧
    ∀ᵐ w ∂(volume.restrict ((A.ch i).tf '' (W∩(A.ch i).source))),
     Q7 J E W v i ((A.ch i).iv w) a=f w:=fun i a=>by
  refine q3x ((A.ch i).tI h2)
   (fun K hF ho=>q35 J E h2 v i a K hF ho)
   (α.smooth i a) fun φ hφ_cd hφ_supp hφ_sub => ?_
  let ψ := Qg (qc E) i (A.ch i) Set.Subset.rfl a φ hφ_cd hφ_supp hφ_sub;have hw:=hq ψ (q1i (qc E) i (A.ch i) Set.Subset.rfl a φ hφ_cd hφ_supp hφ_sub)
  rw [q2f J E h2 v i a φ hφ_cd hφ_supp hφ_sub,
   q48 E h2 J α i a φ hφ_cd hφ_supp hφ_sub] at hw
  rw [hw,neg_neg]
 choose f_loc hf_cd hf_dbar hf_ae using hs
 have hf:∀(i j:A.ι) (x:X),x∈W→ x∈(A.ch i).source→ x∈(A.ch j).source →
   (fun a=>f_loc i a ((A.ch i).tf x)) =
    E.g i j x*ᵥ(fun a=>f_loc j a ((A.ch j).tf x)):=by
  intro i j x hc h3 hA;let Oij:=(A.ch i).tf '' (W∩(A.ch j).source∩(A.ch i).source);have h6:D4 Oij:=(A.ch i).tI (h2.inter (A.ch j).iO);have h4:Oij⊆(A.ch i).tf '' (W∩(A.ch i).source):=W7 fun y hy=>⟨hy.1.1,hy.2⟩
  have h7:(A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source) ⊆
    (A.ch j).tf '' (W∩(A.ch j).source):=W7 fun y hy=>⟨hy.1.1,hy.2⟩
  let τ := q1 (A.ch i) (A.ch j)
  have hb:∀ b:Fin r,∀ᵐ z ∂(volume.restrict Oij),
    Q7 J E W v j ((A.ch i).iv z) b=f_loc j b (τ z):=fun b=>by
   have hd:=V4 h7 (hf_ae j b)
   have h8:U7 (fun _:Y=>(0:R0))
     ((A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source)) U6:=integrableOn_zero
   have h9:U7 (fun w=>‖Q7 J E W v j ((A.ch j).iv w) b - f_loc j b w‖ ^ 2)
     ((A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source)) U6 :=
    h8.congr (hd.mono fun w hw=>by dsimp only;rw [hw,Lf,Lj,zero_pow two_ne_zero])
   have hh:=qn (A.ch i) (A.ch j) h2 h9
   have hp : ∫ z in Oij,‖deriv τ z‖ ^ 2 *
     ‖Q7 J E W v j ((A.ch j).iv (τ z)) b - f_loc j b (τ z)‖ ^ 2=0:=by
    have hl:=qr (A.ch i) (A.ch j) h2
     (fun w=>‖Q7 J E W v j ((A.ch j).iv w) b - f_loc j b w‖ ^ 2)
    have h0 : ∫ w in (A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source),
      ‖Q7 J E W v j ((A.ch j).iv w) b - f_loc j b w‖ ^ 2=0:=by
     calc ∫ w in (A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source),
           ‖Q7 J E W v j ((A.ch j).iv w) b - f_loc j b w‖ ^ 2
         = ∫ _ in (A.ch j).tf '' (W∩(A.ch i).source∩(A.ch j).source),(0:R0) :=
           V3 (hd.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
       _=0:=Zc _ _
    simp only [B6] at hl
    change ∫ z in (A.ch i).tf '' (W∩(A.ch j).source∩(A.ch i).source),
     ‖deriv (q1 (A.ch i) (A.ch j)) z‖ ^ 2 *
      ‖Q7 J E W v j ((A.ch j).iv (q1 (A.ch i) (A.ch j) z)) b -
       f_loc j b (q1 (A.ch i) (A.ch j) z)‖ ^ 2=0
    rw [← hl,h0]
   have ht:=(M5 (fun _=>B4 (G8 _) (G8 _)) hh).mp hp
   filter_upwards [ht,V5 h6.measurableSet] with z hx hk
   rcases hk with ⟨y,⟨⟨_,h5⟩,h1⟩,rfl⟩
   have hv : ‖deriv τ ((A.ch i).tf y)‖ ^ 2≠0 :=
    Ze 2 (norm_ne_zero_iff.mpr (qp (A.ch i) (A.ch j) h1 h5))
   have hu:=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left hv)))
   simpa [(A.ch i).left_inv h1,τ,q8 _ _ h1,(A.ch j).left_inv h5] using hu
  ext a;have hn:=V4 h4 (hf_ae i a)
  have hg:∀ᵐ z ∂(volume.restrict Oij),∀ b:Fin r,
    Q7 J E W v j ((A.ch i).iv z) b=f_loc j b (τ z):=ae_all_iff.mpr hb
  have hi:∀ᵐ z ∂(volume.restrict Oij),
    f_loc i a z=∑ b:Fin r,E.g i j ((A.ch i).iv z) a b*f_loc j b (τ z):=by
   filter_upwards [hn,hg,V5 h6.measurableSet] with z hB hG hk
   rcases hk with ⟨y,⟨⟨_,h5⟩,h1⟩,rfl⟩
   rw [← hB,(A.ch i).left_inv h1,q3h J E W v i j h1 h5];change ∑ b:Fin r,E.g i j y a b*Q7 J E W v j y b=_
   refine Z5 rfl fun b _ => ?_
   have he:=hG b;rw [(A.ch i).left_inv h1] at he;rw [he]
  have ha:M8 (fun z=>∑ b:Fin r,E.g i j ((A.ch i).iv z) a b*f_loc j b (τ z)) Oij:=by
   refine N0 W0 fun b _ => ?_
   have hj:Oij⊆Qc (A.ch i) (A.ch j):=by rintro _ ⟨y,⟨⟨_,h5⟩,h1⟩,rfl⟩;exact q7 _ _ h1 h5
   have hm:Set.MapsTo τ Oij ((A.ch j).tf '' (W∩(A.ch j).source)):=by rintro _ ⟨y,⟨⟨hD,h5⟩,h1⟩,rfl⟩;rw [show τ ((A.ch i).tf y)=(A.ch j).tf y from q8 _ _ h1];exact ⟨y,⟨hD,h5⟩,rfl⟩
   exact ((E.holo i j a b).continuousOn.mono hj).mul
    ((hf_cd j b).continuousOn.comp ((q3 _ _).continuousOn.mono hj) hm)
  have hE:=q03 h6 ((hf_cd i a).continuousOn.mono h4) ha hi
   ⟨x,⟨⟨hc,hA⟩,h3⟩,rfl⟩
  simpa [(A.ch i).left_inv h3,τ,q8 (A.ch i) (A.ch j) h3,T1,Ke] using hE
 let u:SS E W :=
  { val:=fun i x a=>f_loc i a ((A.ch i).tf x)
    smooth:=fun i a=>(hf_cd i a).congr (by
     rintro _ ⟨x,⟨_,h3⟩,rfl⟩;simp [(A.ch i).left_inv h3])
    compat:=hf }
 refine ⟨u,?_,fun i a => ?_⟩
 · intro i x hc h3
   ext a;have hO:=(A.ch i).tI h2
   have hC:(fun z=>u.val i ((A.ch i).iv z) a) =ᶠ[𝓝 ((A.ch i).tf x)] f_loc i a:=by
    filter_upwards [hO.mem_nhds ⟨x,⟨hc,h3⟩,rfl⟩] with z hz
    rcases hz with ⟨y,⟨_,h1⟩,rfl⟩;simp [u,(A.ch i).left_inv h1]
   change dbar (fun z=>u.val i ((A.ch i).iv z) a) ((A.ch i).tf x) = α.val i x a;rw [qg hC,hf_dbar i a _ ⟨x,⟨hc,h3⟩,rfl⟩,(A.ch i).left_inv h3]
 · filter_upwards [hf_ae i a,V5 ((A.ch i).tI h2).measurableSet] with w hw hr
   rcases hr with ⟨x,⟨_,h3⟩,rfl⟩
   simpa [u,(A.ch i).left_inv h3] using hw
end CoverHilbert
section SolveLocal
variable {X : Type} [G1 X] [T2Space X] [G4 X]
 [G2 Y X] [G5 𝓘(Y,Y) ω X]
variable {A : HA X} {r : ℕ}
lemma Qo {K:Set X} (J:FC A K) {E:HC A r}
  {W:Set X} (h3:D4 W) (ψ:SS (qc E) W) (hb:Q2 (qc E) W ψ)
  (k:Fin J.N) :
  V0 (fun z=>U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   qd J ψ k z a)) 2 (volume.restrict (q0 J W k)):=by
 obtain ⟨K₀,h7,h8,h6⟩:=hb;let Kx:=K₀∩(J.f k).cS (3 / 4)
 have h2:Kx⊆W∩(J.f k).source:=fun _ h=>⟨h8 h.1,q6 _ (by norm_num) h.2⟩
 let Kc:=(J.f k).tf '' Kx
 have h5:D3 Kc :=
  (h7.inter_right ((J.f k).iCs (by norm_num)).isClosed).image_of_continuousOn
   ((J.f k).continuousOn_toFun.mono (h2.trans W4))
 have h4:Kc⊆q0 J W k:=W7 h2
 have h9:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W k) :=
  (J.pS k).continuous.continuousOn.congr (by
   rintro _ ⟨x,⟨_,h1⟩,rfl⟩;simp [qz,(J.f k).tB h1])
 have h0:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   qd J ψ k z a) (q0 J W k):=fun a =>
  (Complex.continuous_ofReal.continuousOn.comp
   (Real.continuous_sqrt.continuousOn.comp h9 (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul
   (Qi J h3 ψ k a).continuousOn
 refine Ql (fun a=>(h0 a).aestronglyMeasurable (q2 J h3 k).measurableSet) ?_
 refine qa (q2 J h3 k) h5 h4
  (N0 W0 fun a _=>((h0 a).norm).pow 2) ?_
 rintro _ ⟨x,⟨hc,h1⟩,rfl⟩ ha
 by_cases hxcl:x∈(J.f k).cS (3 / 4)
 · simp [qd,(J.f k).left_inv h1,
    h6 (J.i k) x hc (J.sb k h1) (fun h=>ha ⟨x,⟨h,hxcl⟩,rfl⟩)]
 · simp [(J.f k).left_inv h1,J.pz k x hxcl]
lemma Q6 {K:Set X} (J:FC A K) {E:HC A r}
  {W:Set X} (h0:D4 W) (ψ:SS (qc E) W) (hf:Q2 (qc E) W ψ)
  (k:Fin J.N) :
  V0 (fun z=>U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h0 ψ) k z a)) 2 (volume.restrict (q0 J W k)):=by
 obtain ⟨K₀,h5,hd,hb⟩:=hf;let Kx:=K₀∩(J.f k).cS (3 / 4)
 have h4:Kx⊆W∩(J.f k).source:=fun _ h=>⟨hd h.1,q6 _ (by norm_num) h.2⟩
 let Kc:=(J.f k).tf '' Kx
 have h8:D3 Kc :=
  (h5.inter_right ((J.f k).iCs (by norm_num)).isClosed).image_of_continuousOn
   ((J.f k).continuousOn_toFun.mono (h4.trans W4))
 have h7:Kc⊆q0 J W k:=W7 h4
 have hc:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W k) :=
  (J.pS k).continuous.continuousOn.congr (by
   rintro _ ⟨x,⟨_,h2⟩,rfl⟩;simp [qz,(J.f k).tB h2])
 have h3:∀ a:Fin r,M8 (fun z=>q5 J (q4 h0 ψ) k z a) (q0 J W k):=fun a =>
  (qh (q2 J h0 k) (Qi J h0 ψ k a)).congr
   (fun z hz=>(Qh J h0 ψ k a hz).symm)
 have h1:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h0 ψ) k z a) (q0 J W k):=fun a =>
  (Complex.continuous_ofReal.continuousOn.comp
   (Real.continuous_sqrt.continuousOn.comp hc (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul (h3 a)
 refine Ql (fun a=>(h1 a).aestronglyMeasurable (q2 J h0 k).measurableSet) ?_
 refine qa (q2 J h0 k) h8 h7
  (N0 W0 fun a _=>((h1 a).norm).pow 2) ?_
 rintro _ ⟨x,⟨h9,h2⟩,rfl⟩ hh
 by_cases hxcl:x∈(J.f k).cS (3 / 4)
 · have h6:x∉K₀ := fun h=>hh ⟨x,⟨h,hxcl⟩,rfl⟩
   have hO:D4 ((J.f k).tf '' ((W \ K₀)∩(J.f k).source)) :=
    (J.f k).tI (h0.sdiff h5.isClosed)
   have he:∀ a:Fin r,q5 J (q4 h0 ψ) k ((J.f k).tf x) a=0:=fun a=>by
    rw [← Qh J h0 ψ k a ⟨x,⟨h9,h2⟩,rfl⟩]
    have hi:(fun ζ => qd J ψ k ζ a) =ᶠ[𝓝 ((J.f k).tf x)] fun _=>0:=by
     filter_upwards [hO.mem_nhds ⟨x,⟨⟨h9,h6⟩,h2⟩,rfl⟩] with ζ hζ
     rcases hζ with ⟨y,⟨⟨hj,hg⟩,ha⟩,rfl⟩
     simp [qd,(J.f k).left_inv ha,hb (J.i k) y hj (J.sb k ha) hg]
    rw [qg hi,Qn]
   simp [he]
 · simp [(J.f k).left_inv h2,J.pz k x hxcl]
theorem q3n (vc : ¬ D3 (W8:Set X))
  (E:HC A r) {W W':Set X} (h4:D4 W) (vh:D4 W')
  (hw:B9 W⊆W') (v4:D3 (B9 W))
  (J:FC A (B9 W)) (α:F0 E W') :
  ∃ u:SS E W,
   ∀(i:A.ι) (x:X),x∈W→ x∈(A.ch i).source→ (q4 h4 u).val i x = α.val i x:=by
 let h7:F0 E W:=q4e α (subset_closure.trans hw)
 have hq:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*star (ql J h7 k z a)))
   2 (volume.restrict (q0 J W k)):=fun k=>by
  let Kx:=B9 W∩(J.f k).cS (3 / 4)
  have hY:D3 Kx:=v4.inter_right ((J.f k).iCs (by norm_num)).isClosed
  have hE:Kx⊆W'∩(J.f k).source:=fun _ h=>⟨hw h.1,q6 _ (by norm_num) h.2⟩
  let Kc:=(J.f k).tf '' Kx;have hZ:D3 Kc:=hY.image_of_continuousOn ((J.f k).continuousOn_toFun.mono (hE.trans W4));have hI:Kc⊆q0 J W' k:=W7 hE
  have hg:∀ a:Fin r,M8 (fun z=>ql J α k z a) (q0 J W' k):=fun a=>by
   have hn:q0 J W' k⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h6⟩,rfl⟩;exact (J.f k).tB h6
   have v6:M8 (fun z=>star (deriv (Q3 J k) z)) (q0 J W' k) :=
    Complex.continuous_conj.continuousOn.comp
     ((((qm J k).analyticOnNhd K6).deriv.continuousOn).mono hn)
     (Set.mapsTo_univ _ _)
   have hX:M8 (fun z => α.val (J.i k) ((J.f k).iv z) a) (q0 J W' k):=by
    have h1:M8 (fun z => α.val (J.i k) ((A.ch (J.i k)).iv (Q3 J k z)) a)
      (q0 J W' k) :=
     (α.smooth (J.i k) a).continuousOn.comp ((qm J k).continuousOn.mono hn)
      (by rintro _ ⟨x,⟨hxW',h6⟩,rfl⟩
          rw [Q3,q8 _ _ h6]
          exact ⟨x,⟨hxW',J.sb k h6⟩,rfl⟩)
    refine h1.congr fun z hz => ?_
    rcases hz with ⟨x,⟨_,h6⟩,rfl⟩
    simp only [(J.f k).left_inv h6,Q3,q8 _ _ h6,
     (A.ch (J.i k)).left_inv (J.sb k h6)]
   exact v6.mul hX
  have v7:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W' k) :=
   (J.pS k).continuous.continuousOn.congr (by
    rintro _ ⟨x,⟨_,h6⟩,rfl⟩;simp [qz,(J.f k).tB h6])
  have hf:∀ a:Fin r,M8 (fun z =>
    (L9 (J.p0 k ((J.f k).iv z)) : Y)*star (ql J α k z a)) (q0 J W' k):=fun a =>
   (Complex.continuous_ofReal.continuousOn.comp
    (Real.continuous_sqrt.continuousOn.comp v7 (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul
    (Complex.continuous_conj.continuousOn.comp (hg a) (Set.mapsTo_univ _ _))
  have hi:q0 J W k⊆q0 J W' k :=
   W7 (Set.inter_subset_inter_left _ (subset_closure.trans hw))
  have hC:M8 (fun z=>∑ a:Fin r,
    ‖(L9 (J.p0 k ((J.f k).iv z)) : Y)*star (ql J α k z a)‖ ^ 2) Kc :=
   (N0 W0 fun a _=>((hf a).norm).pow 2).mono hI
  have hV:∃ M:R0,0≤ M∧∀ z∈q0 J W k,
    ∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv z)) : Y)*star (ql J h7 k z a)‖ ^ 2≤ M:=by
   rcases Kc.eq_empty_or_nonempty with he | va
   · refine ⟨0,Zf,?_⟩
     rintro _ ⟨x,⟨hd,h6⟩,rfl⟩
     have hk:x∉(J.f k).cS (3 / 4):=fun vg=>by
      have hm:(J.f k).tf x∈Kc:=⟨x,⟨Kg hd,vg⟩,rfl⟩
      rwa [he] at hm
     simp [(J.f k).left_inv h6,J.pz k x hk]
   · obtain ⟨z0,_,vb⟩:=hZ.exists_isMaxOn va hC
     refine ⟨max 0 (∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv z0)) : Y)*star (ql J α k z0 a)‖ ^ 2),
      Km _ _,?_⟩
     rintro _ ⟨x,⟨hd,h6⟩,rfl⟩
     by_cases hk:x∈(J.f k).cS (3 / 4)
     · exact (vb ⟨x,⟨Kg hd,hk⟩,rfl⟩).trans (Ko _ _)
     · simp [(J.f k).left_inv h6,J.pz k x hk]
  obtain ⟨M,vi,v3⟩:=hV
  refine Ql (fun a=>((hf a).mono hi).aestronglyMeasurable (q2 J h4 k).measurableSet) ?_
  have v8:U6 (q0 J W k) < ⊤ :=
   Zg (measure_mono (by rintro _ ⟨x,⟨_,h6⟩,rfl⟩;exact K4 ((J.f k).tB h6)))
    (D0 (0:Y) 1).measure_lt_top
  have hP:U7 (fun _:Y=>M) (q0 J W k) U6:=integrableOn_const v8.ne
  refine hP.mono' ((N0 W0 fun a _ =>
    (((hf a).mono hi).norm).pow 2).aestronglyMeasurable (q2 J h4 k).measurableSet) ?_
  filter_upwards [V5 (q2 J h4 k).measurableSet] with z hz
  rw [L8 (Z3 fun _ _=>G8 _)];exact v3 z hz
 let h8:qi J W r:=Qp J W
  (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y)*star (ql J h7 k z a)) hq
 let D_of:(ψ:SS (qc E) W)→ Q2 (qc E) W ψ→ qi J W r :=
  fun ψ h3=>Qp J W (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   qd J ψ k z a) (Qo J h4 ψ h3)
 let T_of:(ψ:SS (qc E) W)→ Q2 (qc E) W ψ→ qi J W r :=
  fun ψ h3=>Qp J W (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h4 ψ) k z a) (Q6 J h4 ψ h3)
 have hH:T_of (q1m (qc E) W) (q06 _ _)=0:=by
  ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Q6 J h4 _ (q06 _ _)) k,
   Lp.coeFn_zero (M7 Y (Fin r)) 2 (volume.restrict (q0 J W k)),
   V5 (q2 J h4 k).measurableSet] with z h1 h2 hz
  dsimp only [T_of];rw [PiLp.zero_apply,h1,h2];ext a;simp only [Pi.zero_apply,PiLp.zero_apply];rw [← Qh J h4 (q1m (qc E) W) k a hz]
  have h0:(fun w=>qd J (q1m (qc E) W) k w a)=fun _=>0:=by ext w;simp [qd,q1m]
  rw [h0,Qn,Ld]
 have ho:∀{ψ₁ ψ₂} (h₁ : Q2 (qc E) W ψ₁) (h₂ : Q2 (qc E) W ψ₂),
   T_of (q1s ψ₁ ψ₂) (Qf h₁ h₂)=T_of ψ₁ h₁ + T_of ψ₂ h₂ := fun {ψ₁ ψ₂} h₁ h₂ => by
  ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Q6 J h4 _ (Qf h₁ h₂)) k,
   Q9 J W _ (Q6 J h4 _ h₁) k,
   Q9 J W _ (Q6 J h4 _ h₂) k,
   Lp.coeFn_add ((T_of ψ₁ h₁).ofLp k) ((T_of ψ₂ h₂).ofLp k),
   V5 (q2 J h4 k).measurableSet] with z hh h1 h2 ht hz
  rcases hz with ⟨x,⟨hd,h6⟩,rfl⟩
  rw [PiLp.add_apply,ht,U1];dsimp only [T_of];rw [hh,h1,h2];ext a
  simp only [PiLp.add_apply,WithLp.ofLp_toLp,q5,(J.f k).left_inv h6,
   q43 h4 ψ₁ ψ₂ (J.i k) hd (J.sb k h6),U1,U0,B6]
  ring
 have hj:∀(c:Y) {ψ} (h3:Q2 (qc E) W ψ),
   T_of (Qs c ψ) (qt h3 c)=c•T_of ψ h3:=fun c {ψ} h3=>by
  ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Q6 J h4 _ (qt h3 c)) k,
   Q9 J W _ (Q6 J h4 _ h3) k,
   Lp.coeFn_smul c ((T_of ψ h3).ofLp k),
   V5 (q2 J h4 k).measurableSet] with z hc h1 hO hz
  rcases hz with ⟨x,⟨hd,h6⟩,rfl⟩
  rw [PiLp.smul_apply,hO,U0];dsimp only [T_of];rw [hc,h1];ext a
  simp only [PiLp.smul_apply,WithLp.ofLp_toLp,q5,(J.f k).left_inv h6,
   q31 h4 c ψ (J.i k) hd (J.sb k h6),U0,B6]
  ring
 have hK:∀{ψ₁ ψ₂} (h₁ : Q2 (qc E) W ψ₁) (h₂ : Q2 (qc E) W ψ₂),
   T_of (q00 ψ₁ ψ₂) (Qk h₁ h₂)=T_of ψ₁ h₁ - T_of ψ₂ h₂ := fun {ψ₁ ψ₂} h₁ h₂ => by
  ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Q6 J h4 _ (Qk h₁ h₂)) k,
   Q9 J W _ (Q6 J h4 _ h₁) k,
   Q9 J W _ (Q6 J h4 _ h₂) k,
   Lp.coeFn_sub ((T_of ψ₁ h₁).ofLp k) ((T_of ψ₂ h₂).ofLp k),
   V5 (q2 J h4 k).measurableSet] with z hh h1 h2 hB hz
  rcases hz with ⟨x,⟨hd,h6⟩,rfl⟩
  rw [PiLp.sub_apply,hB,U2];dsimp only [T_of];rw [hh,h1,h2];ext a
  simp only [PiLp.sub_apply,WithLp.ofLp_toLp,q5,(J.f k).left_inv h6,
   q25 h4 ψ₁ ψ₂ (J.i k) hd (J.sb k h6),U2,U0,B6]
  ring
 have h5:∀ ψ (h3:Q2 (qc E) W ψ),
   Ka Y h8 (D_of ψ h3)=q01 J W h7 ψ := fun ψ h3=>by
  rw [q07];unfold q01
  refine Z5 rfl fun k _ => ?_
  refine V3 ?_
  filter_upwards [Q9 J W _ hq k,Q9 J W _ (Qo J h4 ψ h3) k] with z ha hD
  dsimp only [h8,D_of];rw [ha,hD]
  rw [Z6];refine Z5 rfl fun a _ => ?_
  simp only [star_mul',star_star];rw [Lv,Complex.conj_ofReal]
  have v5:(L9 (J.p0 k ((J.f k).iv z)) : Y)*(L9 (J.p0 k ((J.f k).iv z)) : Y) =
    (J.p0 k ((J.f k).iv z) : Y):=by
   rw [← Lt,Real.mul_self_sqrt (J.pn k _)]
  linear_combination (ql J h7 k z a*qd J ψ k z a)*v5
 obtain ⟨C_coerc,hQ,hL⟩:=q2x vc E h4 v4 J;let K_bd:R0:=‖h8‖ * L9 C_coerc
 have v9:0≤ K_bd:=by positivity
 have h9:∀ ψ (h3:Q2 (qc E) W ψ),
   ‖-q01 J W h7 ψ‖≤ K_bd*‖T_of ψ h3‖ := fun ψ h3=>by
  rw [Li,← h5 ψ h3];have ve:=norm_inner_le_norm (𝕜 := Y) h8 (D_of ψ h3)
  have hW : ‖D_of ψ h3‖ ^ 2=∑ k:Fin J.N,∫ z in q0 J W k,
    J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖qd J ψ k z a‖ ^ 2:=by
   rw [q0d];refine Z5 rfl fun k _=>V3 ?_
   filter_upwards [Q9 J W _ (Qo J h4 ψ h3) k] with z hD
   rw [hD];simp only [WithLp.ofLp_toLp,B1,L3,
    L8 (Ly _),Lk,Z0 (J.pn k _),← Z6]
  have hU : ‖T_of ψ h3‖ ^ 2=∑ k:Fin J.N,∫ z in q0 J W k,
    J.p0 k ((J.f k).iv z)*∑ a:Fin r,‖q5 J (q4 h4 ψ) k z a‖ ^ 2:=by
   rw [q0d];refine Z5 rfl fun k _=>V3 ?_
   filter_upwards [Q9 J W _ (Q6 J h4 ψ h3) k] with z hT
   rw [hT];simp only [WithLp.ofLp_toLp,B1,L3,
    L8 (Ly _),Lk,Z0 (J.pn k _),← Z6]
  have vf : ‖D_of ψ h3‖≤ L9 C_coerc*‖T_of ψ h3‖ := by
   have v5 : ‖D_of ψ h3‖ ^ 2≤ (L9 C_coerc*‖T_of ψ h3‖) ^ 2:=by rw [Lk,Z0 hQ.le,hW,hU];exact hL ψ h3
   nlinarith [B3 (D_of ψ h3),B4 (Ly C_coerc) (B3 (T_of ψ h3))]
  calc ‖Ka Y h8 (D_of ψ h3)‖≤ ‖h8‖ * ‖D_of ψ h3‖ := ve
    _≤ ‖h8‖ * (L9 C_coerc*‖T_of ψ h3‖):=G6 vf (B3 _)
    _=K_bd*‖T_of ψ h3‖ := by dsimp only [K_bd];ring
 have hs:∀{ψ₁ ψ₂} (h₁ : Q2 (qc E) W ψ₁) (h₂ : Q2 (qc E) W ψ₂),
   q01 J W h7 (q00 ψ₁ ψ₂)=q01 J W h7 ψ₁ - q01 J W h7 ψ₂ := fun {ψ₁ ψ₂} h₁ h₂ => by
  rw [← h5 _ (Qk h₁ h₂),← h5 _ h₁,← h5 _ h₂,← inner_sub_right];congr 1;ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Qo J h4 _ (Qk h₁ h₂)) k,
   Q9 J W _ (Qo J h4 _ h₁) k,
   Q9 J W _ (Qo J h4 _ h₂) k,
   Lp.coeFn_sub ((D_of ψ₁ h₁).ofLp k) ((D_of ψ₂ h₂).ofLp k)] with z hh h1 h2 hB
  rw [PiLp.sub_apply,hB,U2];dsimp only [D_of];rw [hh,h1,h2];ext a;simp only [PiLp.sub_apply,WithLp.ofLp_toLp,qd,q00,U2,U0,B6];ring
 have hr:∀{ψ₁ ψ₂} (h₁ : Q2 (qc E) W ψ₁) (h₂ : Q2 (qc E) W ψ₂),
   q01 J W h7 (q1s ψ₁ ψ₂)=q01 J W h7 ψ₁ + q01 J W h7 ψ₂ := fun {ψ₁ ψ₂} h₁ h₂ => by
  rw [← h5 _ (Qf h₁ h₂),← h5 _ h₁,← h5 _ h₂,← inner_add_right];congr 1;ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Qo J h4 _ (Qf h₁ h₂)) k,
   Q9 J W _ (Qo J h4 _ h₁) k,
   Q9 J W _ (Qo J h4 _ h₂) k,
   Lp.coeFn_add ((D_of ψ₁ h₁).ofLp k) ((D_of ψ₂ h₂).ofLp k)] with z hh h1 h2 ht
  rw [PiLp.add_apply,ht,U1];dsimp only [D_of];rw [hh,h1,h2];ext a;simp only [PiLp.add_apply,WithLp.ofLp_toLp,qd,q1s,U1,U0,B6];ring
 have hl:∀(c:Y) {ψ} (h3:Q2 (qc E) W ψ),
   q01 J W h7 (Qs c ψ)=c*q01 J W h7 ψ := fun c {ψ} h3=>by
  rw [← h5 _ (qt h3 c),← h5 _ h3,← inner_smul_right];congr 1;ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J W _ (Qo J h4 _ (qt h3 c)) k,
   Q9 J W _ (Qo J h4 _ h3) k,
   Lp.coeFn_smul c ((D_of ψ h3).ofLp k)] with z hc h1 hO
  rw [PiLp.smul_apply,hO,U0];dsimp only [D_of];rw [hc,h1];ext a;simp only [PiLp.smul_apply,WithLp.ofLp_toLp,qd,Qs,U0,B6];ring
 let V₀ : Submodule Y (qi J W r) :=
  { carrier:={x | ∃(ψ:SS (qc E) W) (h3:Q2 (qc E) W ψ),x=T_of ψ h3}
    zero_mem':=⟨q1m (qc E) W,q06 _ _,hH.symm⟩
    add_mem':=by rintro _ _ ⟨ψ₁,h₁,rfl⟩ ⟨ψ₂,h₂,rfl⟩;exact ⟨q1s ψ₁ ψ₂,Qf h₁ h₂,(ho h₁ h₂).symm⟩
    smul_mem':=by rintro c _ ⟨ψ,h3,rfl⟩;exact ⟨Qs c ψ,qt h3 c,(hj c h3).symm⟩ }
 have hJ:∀{ψ₁ ψ₂} (h₁ : Q2 (qc E) W ψ₁) (h₂ : Q2 (qc E) W ψ₂),
   T_of ψ₁ h₁ = T_of ψ₂ h₂→ -q01 J W h7 ψ₁ = -q01 J W h7 ψ₂ := fun {ψ₁ ψ₂} h₁ h₂ vd=>by
  have h0:=h9 (q00 ψ₁ ψ₂) (Qk h₁ h₂);rw [hK h₁ h₂,vd,Lf,Lj,Ld] at h0
  have hp:q01 J W h7 (q00 ψ₁ ψ₂)=0:=by have:=norm_eq_zero.mp (Lh h0 (B3 _));exact neg_eq_zero.mp this
  rw [hs h₁ h₂,sub_eq_zero] at hp;rw [hp]
 let L_lin:V₀ →ₗ[Y] Y :=
  { toFun:=fun x => -q01 J W h7 (T8 x.2)
    map_add':=fun x y=>by
     have hx:=T9 x.2;have hy:=T9 y.2;have hN:=T9 (x+y).2
     have hu:T_of (T8 (x+y).2) (T8 hN) =
       T_of (q1s (T8 x.2) (T8 y.2))
        (Qf (T8 hx) (T8 hy)):=by
      rw [ho (T8 hx) (T8 hy),← T9 hx,
       ← T9 hy,← T9 hN];rfl
     rw [hJ (T8 hN) (Qf (T8 hx) (T8 hy)) hu,
      hr (T8 hx) (T8 hy)];ring
    map_smul':=fun c x=>by
     have hx:=T9 x.2;have hM:=T9 (c•x).2
     have hu:T_of (T8 (c•x).2) (T8 hM) =
       T_of (Qs c (T8 x.2)) (qt (T8 hx) c):=by
      rw [hj c (T8 hx),← T9 hx,← T9 hM];rfl
     simp only [RingHom.id_apply,B6]
     rw [hJ (T8 hM) (qt (T8 hx) c) hu,
      hl c (T8 hx)];ring }
 let L₀ : StrongDual Y V₀ := L_lin.mkContinuous K_bd fun x=>by have hx:=T9 x.2;have hb:=h9 (T8 x.2) (T8 hx);rw [← T9 hx] at hb;exact hb
 obtain ⟨L,hR,_⟩:=exists_extension_norm_eq V₀ L₀;let v0:qi J W r:=(InnerProductSpace.toDual Y (qi J W r)).symm L;let v:qi J W r:=Qv J W v0
 have v1:∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
   qj J W v (q4 h4 ψ) = -q01 J W h7 ψ := fun ψ h3=>by
  have hS:Ka Y v0 (T_of ψ h3) = -q01 J W h7 ψ := by rw [InnerProductSpace.toDual_symm_apply];have hA:T_of ψ h3∈V₀ := ⟨ψ,h3,rfl⟩;rw [show L (T_of ψ h3)=L₀ ⟨T_of ψ h3,hA⟩ from hR ⟨T_of ψ h3,hA⟩];have hF:=T9 hA;exact hJ (T8 hF) h3 (T9 hF).symm
  rw [← hS,q07];unfold qj
  refine Z5 rfl fun k _=>V3 ?_
  have v2:∀ᵐ z ∂(volume.restrict (q0 J W k)),
    ((v.ofLp k:Y→ M7 Y (Fin r)) z) =
     U4 2 (fun a=>star (((v0.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)) :=
   Q9 J W _ _ k
  filter_upwards [v2,Q9 J W _ (Q6 J h4 ψ h3) k] with z hv hT
  dsimp only [T_of];rw [hv,hT];simp only [Z6]
  refine Z5 rfl fun a _=>by ring
 obtain ⟨u,hG,_⟩:=q1d E h4 J v h7 v1;exact ⟨u,hG⟩
end SolveLocal
end
end MO259966.DbarLocal
end S6
section S7
open MO259966.RiemannAtlas.DC
namespace MO259966.RungeApprox
open scoped Manifold ContDiff ComplexConjugate Matrix
open MeasureTheory Filter Topology
open MO259966.DbarCalc MO259966.WeylMontel MO259966.WeylLemma MO259966.RiemannAtlas
 MO259966.L2Coercivity MO259966.DbarLocal
open HC
noncomputable section
section CoverOps
variable {X : Type} [G1 X] [T2Space X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
def q4f {K₁ K₂ : Set X} (J:FC A K₂) (h0:K₁⊆K₂) :
  FC A K₁ where
 N:=J.N
 i:=J.i
 f:=J.f
 sb:=J.sb
 sH:=h0.trans J.sH
 p0:=J.p0
 pn:=J.pn
 pC:=J.pC
 pS:=J.pS
 pz:=J.pz
 ps:=by obtain ⟨O,h3,h2,h1⟩:=J.ps;exact ⟨O,h3,h0.trans h2,h1⟩
lemma q3a (E:HC A r) (i j:A.ι) {x:X}
  (h2:x∈(A.ch i).source) (h3:x∈(A.ch j).source) :
  (qc (qc E)).g i j x=E.g i j x:=by
 have h1:deriv (q1 (A.ch i) (A.ch j)) ((A.ch i).tf x) *
   deriv (q1 (A.ch j) (A.ch i)) ((A.ch j).tf x)=1:=by
  have h5:q1 (A.ch j) (A.ch i) ∘ q1 (A.ch i) (A.ch j) =ᶠ[𝓝 ((A.ch i).tf x)] id:=by
   filter_upwards [(Q5 (A.ch i) (A.ch j)).mem_nhds
    (q7 _ _ h2 h3)] with z hz
   exact q0i (A.ch i) (A.ch j) hz
  have h6:=(q3 (A.ch j) (A.ch i)).differentiableAt
   ((Q5 _ _).mem_nhds (q7 _ _ h3 h2))
  have h4:=(q3 (A.ch i) (A.ch j)).differentiableAt
   ((Q5 _ _).mem_nhds (q7 _ _ h2 h3))
  have h0:=deriv_comp ((A.ch i).tf x) (by rwa [q8 (A.ch i) (A.ch j) h2]) h4
  rw [h5.deriv_eq,deriv_id'] at h0;rw [q8 (A.ch i) (A.ch j) h2] at h0;rw [Ks,← h0]
 simp only [qc,Matrix.transpose_smul,Matrix.transpose_transpose,smul_smul,h1,one_smul]
def qs {E:HC A r} {W:Set X} (h:SS E W) :
  SS (qc (qc E)) W where
 val:=h.val
 smooth:=h.smooth
 compat i j x hxW hxi hxj:=by rw [q3a E i j hxi hxj];exact h.compat i j x hxW hxi hxj
lemma q2y {E:HC A r} {W:Set X} {h:SS E W}
  (hh:Q2 E W h) : Q2 (qc (qc E)) W (qs h):=hh
def Q1 {K:Set X} (J:FC A K) {E:HC A r} {W:Set X}
  (u:SS E W)
  (h0:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a))
   2 (volume.restrict (q0 J W k))) : qi J W r :=
 Qp J W (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a) h0
lemma qu {K:Set X} (J:FC A K) {E:HC A r}
  {W:Set X} (h3:D4 W) (u:SS E W) (hu:Q2 E W u) (k:Fin J.N) :
  V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a))
   2 (volume.restrict (q0 J W k)):=by
 obtain ⟨K₀,h6,h7,h5⟩:=hu;let Kx:=K₀∩(J.f k).cS (3 / 4)
 have h2:Kx⊆W∩(J.f k).source:=fun _ h=>⟨h7 h.1,q6 _ (by norm_num) h.2⟩
 let Kc:=(J.f k).tf '' Kx
 have h4:D3 Kc :=
  (h6.inter_right ((J.f k).iCs (by norm_num)).isClosed).image_of_continuousOn
   ((J.f k).continuousOn_toFun.mono (h2.trans W4))
 have h8:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W k) :=
  (J.pS k).continuous.continuousOn.congr (by
   rintro _ ⟨x,⟨_,h1⟩,rfl⟩;simp [qz,(J.f k).tB h1])
 have h0:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   Q0 J u k z a) (q0 J W k):=fun a =>
  (Complex.continuous_ofReal.continuousOn.comp
   (Real.continuous_sqrt.continuousOn.comp h8 (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul
   (Qa J h3 u k a).continuousOn
 refine Ql (fun a=>(h0 a).aestronglyMeasurable (q2 J h3 k).measurableSet) ?_
 refine qa (q2 J h3 k) h4 (W7 h2)
  (N0 W0 fun a _=>((h0 a).norm).pow 2) ?_
 rintro _ ⟨x,⟨ha,h1⟩,rfl⟩ h9
 by_cases hxcl:x∈(J.f k).cS (3 / 4)
 · simp [Q0,(J.f k).left_inv h1,
    h5 (J.i k) x ha (J.sb k h1) (fun h=>h9 ⟨x,⟨h,hxcl⟩,rfl⟩)]
 · simp [(J.f k).left_inv h1,J.pz k x hxcl]
lemma q08 {K:Set X} (J:FC A K) {E:HC A r}
  {W W':Set X} (h6:D4 W) (hf:D4 W') (h5:B9 W⊆W')
  (hg:D3 (B9 W)) (u:SS E W') (k:Fin J.N) :
  V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a))
   2 (volume.restrict (q0 J W k)):=by
 let Kx:=B9 W∩(J.f k).cS (3 / 4)
 have h8:D3 Kx:=hg.inter_right ((J.f k).iCs (by norm_num)).isClosed
 have h4:Kx⊆W'∩(J.f k).source:=fun _ h=>⟨h5 h.1,q6 _ (by norm_num) h.2⟩
 let Kc:=(J.f k).tf '' Kx;have ha:D3 Kc:=h8.image_of_continuousOn ((J.f k).continuousOn_toFun.mono (h4.trans W4))
 have hc:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W' k) :=
  (J.pS k).continuous.continuousOn.congr (by
   rintro _ ⟨x,⟨_,h2⟩,rfl⟩;simp [qz,(J.f k).tB h2])
 have h0:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   Q0 J u k z a) (q0 J W' k):=fun a =>
  (Complex.continuous_ofReal.continuousOn.comp
   (Real.continuous_sqrt.continuousOn.comp hc (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).mul
   (Qa J hf u k a).continuousOn
 have h1:q0 J W k⊆q0 J W' k :=
  W7 (Set.inter_subset_inter_left _ (subset_closure.trans h5))
 have h9:∃ M:R0,0≤ M∧∀ z∈q0 J W k,
   ∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a‖ ^ 2≤ M:=by
  rcases Kc.eq_empty_or_nonempty with he | hh
  · refine ⟨0,Zf,?_⟩;rintro _ ⟨x,⟨h7,h2⟩,rfl⟩
    have h3:x∉(J.f k).cS (3 / 4):=fun hj=>by have hm:(J.f k).tf x∈Kc:=⟨x,⟨Kg h7,hj⟩,rfl⟩;rwa [he] at hm
    simp [(J.f k).left_inv h2,J.pz k x h3]
  · obtain ⟨z0,_,hi⟩:=ha.exists_isMaxOn hh
     ((N0 W0 fun a _=>((h0 a).norm).pow 2).mono (W7 h4))
    refine ⟨max 0 (∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv z0)) : Y)*Q0 J u k z0 a‖ ^ 2),
     Km _ _,?_⟩
    rintro _ ⟨x,⟨h7,h2⟩,rfl⟩
    by_cases h3:x∈(J.f k).cS (3 / 4)
    · exact (hi ⟨x,⟨Kg h7,h3⟩,rfl⟩).trans (Ko _ _)
    · simp [(J.f k).left_inv h2,J.pz k x h3]
 obtain ⟨M,_,hb⟩:=h9
 refine Ql (fun a=>((h0 a).mono h1).aestronglyMeasurable (q2 J h6 k).measurableSet) ?_
 have hd:U6 (q0 J W k) < ⊤ :=
  Zg (measure_mono (by rintro _ ⟨x,⟨_,h2⟩,rfl⟩;exact K4 ((J.f k).tB h2)))
   (D0 (0:Y) 1).measure_lt_top
 refine (integrableOn_const hd.ne).mono' ((N0 W0 fun a _ =>
   (((h0 a).mono h1).norm).pow 2).aestronglyMeasurable (q2 J h6 k).measurableSet) ?_
 filter_upwards [V5 (q2 J h6 k).measurableSet] with z hz
 rw [L8 (Z3 fun _ _=>G8 _)];exact hb z hz
def Qb {K:Set X} (J:FC A K) {U W:Set X} (h0:U⊆W)
  (v:qi J W r) : qi J U r :=
 U4 2 fun k =>
  ((Lp.memLp (v.ofLp k)).mono_measure
   (Measure.restrict_mono (W7 (Set.inter_subset_inter_left _ h0)) Zf)).toLp
   (v.ofLp k:Y→ M7 Y (Fin r))
def q0g {K:Set X} (J:FC A K) {U W:Set X} (h2:D4 U)
  (h1:U⊆W) (μ:qi J U r) : qi J W r :=
 U4 2 fun k =>
  (by
   have h3:q0 J U k⊆q0 J W k:=W7 (Set.inter_subset_inter_left _ h1);have h4:=Lp.memLp (μ.ofLp k)
   have h0:V0 ((q0 J U k).indicator (μ.ofLp k:Y→ M7 Y (Fin r))) 2 U6:=by rwa [memLp_indicator_iff_restrict (q2 J h2 k).measurableSet]
   exact h0.mono_measure Measure.restrict_le_self :
    V0 ((q0 J U k).indicator (μ.ofLp k:Y→ M7 Y (Fin r))) 2
     (volume.restrict (q0 J W k))).toLp _
lemma q15 {K:Set X} (J:FC A K) {U W:Set X}
  (h1:D4 U) (h5:D4 W) (h0:U⊆W)
  (μ:qi J U r) (w:qi J W r) :
  Ka Y (q0g J h1 h0 μ) w=Ka Y μ (Qb J h0 w):=by
 rw [q07,q07]
 refine Z5 rfl fun k _ => ?_
 have h4:q0 J U k⊆q0 J W k:=W7 (Set.inter_subset_inter_left _ h0)
 have h2:∀ᵐ z ∂(volume.restrict (q0 J W k)),
   ((q0g J h1 h0 μ).ofLp k:Y→ M7 Y (Fin r)) z =
    (q0 J U k).indicator (μ.ofLp k:Y→ M7 Y (Fin r)) z:=by
  dsimp only [q0g];exact MemLp.coeFn_toLp _
 have h3:∀ᵐ z ∂(volume.restrict (q0 J U k)),
   ((Qb J h0 w).ofLp k:Y→ M7 Y (Fin r)) z =
    (w.ofLp k:Y→ M7 Y (Fin r)) z:=by
  dsimp only [Qb];exact MemLp.coeFn_toLp _
 calc ∫ z in q0 J W k,∑ a:Fin r,(((w.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
         star ((((q0g J h1 h0 μ).ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)
     = ∫ z in q0 J W k,(q0 J U k).indicator (fun z =>
         ∑ a:Fin r,(((w.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
           star (((μ.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)) z:=by
       refine V3 (h2.mono fun z hz => ?_)
       dsimp only;rw [hz];by_cases hzU:z∈q0 J U k
       · simp [W5 hzU]
       · simp [W6 hzU]
   _=∫ z in q0 J U k,∑ a:Fin r,(((w.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
         star (((μ.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a):=by
       rw [setIntegral_indicator (q2 J h1 k).measurableSet,Set.inter_eq_right.mpr h4]
   _=∫ z in q0 J U k,∑ a:Fin r,
         ((((Qb J h0 w).ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
           star (((μ.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) :=
       V3 (h3.mono fun z hz=>by dsimp only;rw [hz])
lemma q27 (E:HC A r) {W:Set X} (ha:D4 W)
  (J:FC A (B9 W)) :
  ∃ Q:qi J W r →L[Y] qi J W r,
   ∀(v:qi J W r) (j:Fin J.N),
    ∀ᵐ z ∂(volume.restrict (q0 J W j)),
     ((Q v).ofLp j:Y→ M7 Y (Fin r)) z =
      U4 2 (fun a=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
       Q7 J E W v (J.i j) ((J.f j).iv z) a):=by
 have hB:∀ j k:Fin J.N,∃ M:R0,0≤ M ∧
   ∀ x∈(J.f j).cS (3 / 4)∩(J.f k).cS (3 / 4),
    (J.p0 j x*J.p0 k x) *
     (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) x a b‖ ^ 2) *
     (‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2)⁻¹≤ M:=fun j k=>by
  let Kjk:=(J.f j).cS (3 / 4)∩(J.f k).cS (3 / 4)
  have hM:D3 Kjk :=
   ((J.f j).iCs (by norm_num)).inter_right
    ((J.f k).iCs (by norm_num)).isClosed
  have h4:Kjk⊆(J.f j).source:=fun _ h=>q6 _ (by norm_num) h.1
  have hd:Kjk⊆(J.f k).source:=fun _ h=>q6 _ (by norm_num) h.2
  let Kc:=(J.f j).tf '' Kjk;have v8:D3 Kc:=hM.image_of_continuousOn ((J.f j).continuousOn_toFun.mono h4)
  have hq:Kc⊆Qc (J.f j) (J.f k):=by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h4 hx) (hd hx)
  rcases Kc.eq_empty_or_nonempty with he | hy
  · exact ⟨0,Zf,fun x hx=>False.elim (by have hm:(J.f j).tf x∈Kc:=⟨x,hx,rfl⟩;rwa [he] at hm)⟩
  · have vg:M8 (fun z=>J.p0 j ((J.f j).iv z)) Kc :=
     ((J.pS j).continuous.continuousOn.mono
      (by rintro _ ⟨x,hx,rfl⟩;exact (J.f j).tB (h4 hx))).congr
      (by rintro _ ⟨x,hx,rfl⟩;simp [qz,(J.f j).tB (h4 hx)])
    have vj:M8 (fun z=>J.p0 k ((J.f j).iv z)) Kc:=by
     have h1:M8 (fun w=>J.p0 k ((J.f k).iv w)) (K0 (0:Y) 1) :=
      (J.pS k).continuous.continuousOn.congr fun w hw=>by simp [qz,hw]
     refine (h1.comp ((q3 (J.f j) (J.f k)).continuousOn.mono hq)
      (by rintro _ ⟨x,hx,rfl⟩;rw [q8 _ _ (h4 hx)];exact (J.f k).tB (hd hx))).congr ?_
     rintro _ ⟨x,hx,rfl⟩;dsimp only [Ky];rw [(J.f j).left_inv (h4 hx),q8 _ _ (h4 hx),(J.f k).left_inv (hd hx)]
    have vk:M8 (fun z=>∑ a:Fin r,∑ b:Fin r,
      ‖E.g (J.i j) (J.i k) ((J.f j).iv z) a b‖ ^ 2) Kc :=
     N0 W0 fun a _=>N0 W0 fun b _=>by
      have h1:M8 (fun z=>E.g (J.i j) (J.i k)
        ((A.ch (J.i j)).iv (Q3 J j z)) a b) Kc :=
       (E.holo (J.i j) (J.i k) a b).continuousOn.comp
        ((qm J j).continuousOn.mono
         (by rintro _ ⟨x,hx,rfl⟩;exact (J.f j).tB (h4 hx)))
        (by rintro _ ⟨x,hx,rfl⟩;rw [Q3,q8 _ _ (h4 hx)]
            exact q7 _ _ (J.sb j (h4 hx)) (J.sb k (hd hx)))
      refine ((h1.congr fun z hz => ?_).norm).pow 2
      rcases hz with ⟨x,hx,rfl⟩
      simp only [(J.f j).left_inv (h4 hx),Q3,q8 _ _ (h4 hx),
       (A.ch (J.i j)).left_inv (J.sb j (h4 hx))]
    have v9:=(q3 (J.f j) (J.f k)).analyticOnNhd (Q5 _ _)
    have vn:M8 (fun z=>(‖deriv (q1 (J.f j) (J.f k)) z‖ ^ 2)⁻¹) Kc :=
     (((v9.deriv.continuousOn.mono hq).norm).pow 2).inv₀ fun z hz=>by
      rcases hz with ⟨x,hx,rfl⟩
      exact Ze 2 (norm_ne_zero_iff.mpr (qp _ _ (h4 hx) (hd hx)))
    obtain ⟨z0,_,hz₀⟩:=v8.exists_isMaxOn hy (((vg.mul vj).mul vk).mul vn)
    refine ⟨max 0 (((J.p0 j ((J.f j).iv z0)*J.p0 k ((J.f j).iv z0)) *
      (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) ((J.f j).iv z0) a b‖ ^ 2)) *
      (‖deriv (q1 (J.f j) (J.f k)) z0‖ ^ 2)⁻¹),Km _ _,fun x hx => ?_⟩
    have vd:(((J.p0 j ((J.f j).iv ((J.f j).tf x))*J.p0 k ((J.f j).iv ((J.f j).tf x))) *
      (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) ((J.f j).iv ((J.f j).tf x)) a b‖ ^ 2)) *
      (‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2)⁻¹) ≤
      (((J.p0 j ((J.f j).iv z0)*J.p0 k ((J.f j).iv z0)) *
      (∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) ((J.f j).iv z0) a b‖ ^ 2)) *
      (‖deriv (q1 (J.f j) (J.f k)) z0‖ ^ 2)⁻¹):=hz₀ ⟨x,hx,rfl⟩
    rw [(J.f j).left_inv (h4 hx)] at vd;exact vd.trans (Ko 0 _)
 choose M_jk hM0 hM_le using hB
 let C_Q:R0:=(J.N:R0)*∑ j:Fin J.N,∑ k:Fin J.N,M_jk j k;have vo:0≤ C_Q:=B4 (Nat.cast_nonneg _) (Z3 fun j _=>Z3 fun k _=>hM0 j k)
 have h7:∀(v:qi J W r) (j:Fin J.N),
   V0 (fun z=>U4 2 (fun a=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
    Q7 J E W v (J.i j) ((J.f j).iv z) a)) 2 (volume.restrict (q0 J W j)) ∧
   ∫ z in q0 J W j,∑ a:Fin r,‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
    Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2 ≤
    (J.N:R0)*∑ k:Fin J.N,M_jk j k *
     ∫ w in q0 J W k,∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2:=by
  intro v j;let Kj:=(J.f j).cS (3 / 4)
  have ht:∀(k:Fin J.N) (a:Fin r),
    U9 (fun z=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
     qb J E W v k (J.i j) ((J.f j).iv z) a)
     (volume.restrict (q0 J W j)):=fun k a=>by
   have vh:q0 J W j⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h3⟩,rfl⟩;exact (J.f j).tB h3
   let Sj:=q0 J W j∩K1 (0:Y) (3 / 4)
   have vx:D3 (Q3 J j '' (K1 (0:Y) (3 / 4))) :=
    (D0 (0:Y) (3 / 4)).image_of_continuousOn
     ((qm J j).continuousOn.mono (K5 (by norm_num)))
   let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);have h5:D4 S_jk:=(J.f j).tI (ha.inter (J.f k).iO);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h9:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;obtain ⟨g_m,vp,hI⟩:=(Lp.memLp (v.ofLp k)).aestronglyMeasurable.mono_measure (Measure.restrict_mono h9 Zf);let τ := q1 (J.f j) (J.f k)
   have hu:∀ᵐ z ∂(volume.restrict S_jk),((v.ofLp k:Y→ M7 Y (Fin r)) (τ z))=g_m (τ z):=by
    have hV:U7 (fun _:Y=>(0:R0)) S_kj U6:=integrableOn_zero
    have hK:U7 (fun w=>‖(v.ofLp k:Y→ M7 Y (Fin r)) w - g_m w‖ ^ 2) S_kj U6 :=
     hV.congr (hI.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
    have hS:=qn (J.f j) (J.f k) ha hK
    have hT : ∫ z in S_jk,‖deriv τ z‖ ^ 2*‖(v.ofLp k:Y→ M7 Y (Fin r)) (τ z) - g_m (τ z)‖ ^ 2=0:=by
     have hh:=qr (J.f j) (J.f k) ha
      (fun w=>‖(v.ofLp k:Y→ M7 Y (Fin r)) w - g_m w‖ ^ 2)
     have h0 : ∫ w in S_kj,‖(v.ofLp k:Y→ M7 Y (Fin r)) w - g_m w‖ ^ 2=0:=by
      calc ∫ w in S_kj,‖(v.ofLp k:Y→ M7 Y (Fin r)) w - g_m w‖ ^ 2
          = ∫ _ in S_kj,(0:R0):=V3 (hI.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
        _=0:=Zc _ _
     simp only [B6] at hh;rw [← hh,h0]
    have hA:=(M5 (fun _=>B4 (G8 _) (G8 _)) hS).mp hT
    filter_upwards [hA,V5 h5.measurableSet] with z hQ hi
    rcases hi with ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩
    have hy : ‖deriv τ ((J.f j).tf x)‖ ^ 2≠0 :=
     Ze 2 (norm_ne_zero_iff.mpr (qp _ _ h3 h6))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ).resolve_left hy)))
   let Kjk_c:=(J.f j).tf '' ((J.f j).cS (3 / 4)∩(J.f k).cS (3 / 4))
   have vb:D3 Kjk_c :=
    (((J.f j).iCs (by norm_num)).inter_right
     ((J.f k).iCs (by norm_num)).isClosed).image_of_continuousOn
     ((J.f j).continuousOn_toFun.mono fun _ h=>q6 _ (by norm_num) h.1)
   have ho:S_jk⊆Qc (J.f j) (J.f k):=by rintro _ ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩;exact q7 _ _ h3 h6
   have hX:Measurable (S_jk.indicator τ):=by
    have h1:M8 τ S_jk:=(q3 (J.f j) (J.f k)).continuousOn.mono ho
    exact measurable_of_isOpen fun U hU=>by
     classical
     have hp:S_jk.indicator τ ⁻¹' U=(S_jk∩τ ⁻¹' U)∪(S_jkᶜ∩if (0:Y)∈U then W8 else ∅):=by ext z;by_cases hz:z∈S_jk <;> simp [Set.indicator,hz]
     rw [hp];obtain ⟨V,vq,vm⟩:=continuousOn_iff'.mp h1 U hU
     rw [show S_jk∩τ ⁻¹' U=S_jk∩V by rw [Set.inter_comm S_jk V,← vm,Set.inter_comm]]
     exact (h5.measurableSet.inter vq.measurableSet).union (h5.measurableSet.compl.inter (by split_ifs <;> simp))
   have hY:StronglyMeasurable (fun z=>g_m (S_jk.indicator τ z)):=vp.comp_measurable hX
   have v4:U9 (fun z=>(L9 (J.p0 j ((J.f j).iv z)) : Y))
     (volume.restrict (q0 J W j)) :=
    (Complex.continuous_ofReal.continuousOn.comp
     (Real.continuous_sqrt.continuousOn.comp
      ((J.pS j).continuous.continuousOn.congr (by
       rintro _ ⟨x,⟨_,h3⟩,rfl⟩;simp [qz,(J.f j).tB h3]))
      (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)).aestronglyMeasurable (q2 J ha j).measurableSet
   have hZ:U9 (S_jk.indicator fun z=>(L9 (J.p0 k ((J.f j).iv z)) : Y))
     (volume.restrict (q0 J W j)):=by
    have vf:M8 (fun z=>(L9 (J.p0 k ((J.f j).iv z)) : Y)) S_jk:=by
     have h1:M8 (fun w=>(L9 (J.p0 k ((J.f k).iv w)) : Y)) (K0 (0:Y) 1) :=
      Complex.continuous_ofReal.continuousOn.comp (Real.continuous_sqrt.continuousOn.comp
       ((J.pS k).continuous.continuousOn.congr fun w hw=>by simp [qz,hw]) (Set.mapsTo_univ _ _))
       (Set.mapsTo_univ _ _)
     refine (h1.comp ((q3 _ _).continuousOn.mono ho)
      (by rintro _ ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩;rw [q8 _ _ h3];exact (J.f k).tB h6)).congr ?_
     rintro _ ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩;dsimp only [Ky];rw [(J.f j).left_inv h3,q8 _ _ h3,(J.f k).left_inv h6]
    have h2:U9 (S_jk.indicator fun z=>(L9 (J.p0 k ((J.f j).iv z)) : Y)) U6:=by rw [aestronglyMeasurable_indicator_iff h5.measurableSet];exact vf.aestronglyMeasurable h5.measurableSet
    exact h2.mono_measure Measure.restrict_le_self
   have hO:∀ b:Fin r,U9 (S_jk.indicator fun z=>E.g (J.i j) (J.i k) ((J.f j).iv z) a b)
     (volume.restrict (q0 J W j)):=fun b=>by
    have vr:M8 (fun z=>E.g (J.i j) (J.i k) ((J.f j).iv z) a b) S_jk:=by
     have h1:M8 (fun z=>E.g (J.i j) (J.i k)
       ((A.ch (J.i j)).iv (Q3 J j z)) a b) S_jk :=
      (E.holo (J.i j) (J.i k) a b).continuousOn.comp
       ((qm J j).continuousOn.mono
        (by rintro _ ⟨x,⟨_,h3⟩,rfl⟩;exact (J.f j).tB h3))
       (by rintro _ ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩;rw [Q3,q8 _ _ h3]
           exact q7 _ _ (J.sb j h3) (J.sb k h6))
     refine h1.congr ?_;rintro _ ⟨x,⟨_,h3⟩,rfl⟩
     simp only [(J.f j).left_inv h3,Q3,q8 _ _ h3,
      (A.ch (J.i j)).left_inv (J.sb j h3)]
    have h2:U9 (S_jk.indicator fun z=>E.g (J.i j) (J.i k) ((J.f j).iv z) a b) U6:=by rw [aestronglyMeasurable_indicator_iff h5.measurableSet];exact vr.aestronglyMeasurable h5.measurableSet
    exact h2.mono_measure Measure.restrict_le_self
   have v3:U9 (fun z=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
     ((S_jk.indicator (fun u=>(L9 (J.p0 k ((J.f j).iv u)) : Y)) z) *
      ∑ b:Fin r,(S_jk.indicator (fun u=>E.g (J.i j) (J.i k) ((J.f j).iv u) a b) z) *
       (g_m (S_jk.indicator τ z)).ofLp b)) (volume.restrict (q0 J W j)) :=
    v4.mul (hZ.mul (Finset.aestronglyMeasurable_fun_sum W0 fun b _ =>
     (hO b).mul ((((continuous_apply b).comp (PiLp.continuous_ofLp 2 (fun _:Fin r=>Y))).comp_stronglyMeasurable hY).aestronglyMeasurable)))
   refine v3.congr ?_
   have hJ:∀ᵐ z ∂(volume.restrict (q0 J W j)),z∈S_jk →
     ((v.ofLp k:Y→ M7 Y (Fin r)) (τ z))=g_m (τ z):=by
    have h1:=(ae_restrict_iff' h5.measurableSet).mp hu;exact ae_restrict_of_ae h1
   filter_upwards [hJ,V5 (q2 J ha j).measurableSet] with z v7 hL
   rcases hL with ⟨x,⟨hv,h3⟩,rfl⟩
   by_cases h6:x∈(J.f k).source
   · have hi:(J.f j).tf x∈S_jk:=⟨x,⟨⟨hv,h6⟩,h3⟩,rfl⟩
     have hN:τ ((J.f j).tf x)=(J.f k).tf x:=q8 (J.f j) (J.f k) h3
     have vi:g_m ((J.f k).tf x)=(v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x):=by rw [← hN,← v7 hi]
     dsimp only [qb];rw [W5 hi,W5 hi,(J.f j).left_inv h3,Kp h6,hN,vi];simp only [U0,B6,T1,Ke]
     congr 2;refine Z5 rfl fun b _ => ?_
     rw [W5 hi,(J.f j).left_inv h3]
   · have hW:(J.f j).tf x∉S_jk:=by
      rintro ⟨y,⟨⟨_,vw⟩,vu⟩,hp⟩
      have vs:y=x:=by have:=Kw (J.f j).iv hp;rwa [(J.f j).left_inv vu,(J.f j).left_inv h3] at this
      exact h6 (vs ▸ vw)
     dsimp only [qb];rw [W6 hW,(J.f j).left_inv h3,Kq h6];simp
  have hl:∀ a:Fin r,U9 (fun z=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
    Q7 J E W v (J.i j) ((J.f j).iv z) a) (volume.restrict (q0 J W j)):=fun a =>
   (Finset.aestronglyMeasurable_fun_sum W0 fun k _=>ht k a).congr
    (L0 fun z=>by simp [Q7,Z6])
  let h8:Fin J.N→ Y→ R0:=fun k z =>
   ((J.f j).tf '' (W∩(J.f k).source∩(J.f j).source)).indicator
    (fun u=>M_jk j k*(‖deriv (q1 (J.f j) (J.f k)) u‖ ^ 2 *
     ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r))
      (q1 (J.f j) (J.f k) u)).ofLp b)‖ ^ 2)) z
  have hb:∀ k:Fin J.N,U7 (h8 k) (q0 J W j) U6 ∧
    ∫ z in q0 J W j,h8 k z ≤
     M_jk j k*∫ w in q0 J W k,∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2:=fun k=>by
   let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h5:D4 S_jk:=(J.f j).tI (ha.inter (J.f k).iO);have hD:S_jk⊆q0 J W j:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have h9:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
   have hn:U7 (fun w=>∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2)
     (q0 J W k) U6 :=
    ((M6 (Lp.memLp (v.ofLp k)).aestronglyMeasurable).mp (Lp.memLp (v.ofLp k))).congr
     (L0 fun w=>EuclideanSpace.norm_sq_eq _)
   have hj:=(qn (J.f j) (J.f k) ha (hn.mono_set h9)).const_mul (M_jk j k);have hE:U8 (h8 k) U6:=(M4 h5.measurableSet).mpr hj
   refine ⟨hE.integrableOn,?_⟩
   rw [show ∫ z in q0 J W j,h8 k z=∫ z in S_jk,M_jk j k *
      (‖deriv (q1 (J.f j) (J.f k)) z‖ ^ 2 *
       ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r))
        (q1 (J.f j) (J.f k) z)).ofLp b)‖ ^ 2) from by
    dsimp only [h8];rw [setIntegral_indicator h5.measurableSet,Set.inter_eq_right.mpr hD]]
   rw [V8]
   have hh:=qr (J.f j) (J.f k) ha
    (fun w=>∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2)
   simp only [B6] at hh;rw [← hh]
   exact G6 (Zb hn
    (L0 fun _=>Z3 fun _ _=>G8 _) h9.eventuallyLE) (hM0 j k)
  have hs:∀ z∈q0 J W j,
    ∑ a:Fin r,‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
     Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2 ≤
    (J.N:R0)*∑ k:Fin J.N,h8 k z:=by
   rintro _ ⟨x,⟨hv,h3⟩,rfl⟩
   have v6:∀ a:Fin r,‖(L9 (J.p0 j x) : Y)*Q7 J E W v (J.i j) x a‖ ^ 2 ≤
     (J.N:R0)*∑ k:Fin J.N,‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ^ 2:=fun a=>by
    rw [Q7,Ls,Z6]
    have h1 : ‖∑ k:Fin J.N,(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ≤
      ∑ k:Fin J.N,(1:R0)*‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ := by
     simp only [Lb];exact Kd _ _
    have h2:=(pow_le_pow_left₀ (B3 _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin] using h2
   rw [(J.f j).left_inv h3]
   calc ∑ a:Fin r,‖(L9 (J.p0 j x) : Y)*Q7 J E W v (J.i j) x a‖ ^ 2
       ≤ ∑ a:Fin r,(J.N:R0)*∑ k:Fin J.N,
           ‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ^ 2 :=
         Z4 fun a _=>v6 a
     _=(J.N:R0)*∑ k:Fin J.N,∑ a:Fin r,
           ‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ^ 2:=by
         rw [← Z6,Finset.sum_comm]
     _≤ (J.N:R0)*∑ k:Fin J.N,h8 k ((J.f j).tf x):=by
         refine G6 (Z4 fun k _ => ?_) (Nat.cast_nonneg _)
         by_cases hmem_cl:x∈(J.f j).cS (3 / 4)∧x∈(J.f k).cS (3 / 4)
         · have h6:=q6 (J.f k) (by norm_num) hmem_cl.2
           have hi:(J.f j).tf x∈(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source) :=
             ⟨x,⟨⟨hv,h6⟩,h3⟩,rfl⟩
           dsimp only [h8];rw [W5 hi,q8 (J.f j) (J.f k) h3]
           have v5 : ∑ a:Fin r,‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ^ 2 =
               (J.p0 j x*J.p0 k x)*∑ a:Fin r,
                 ‖(E.g (J.i j) (J.i k) x*ᵥfun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)) a‖ ^ 2:=by
             rw [Z6];refine Z5 rfl fun a _ => ?_
             dsimp only [qb];rw [Kp h6]
             simp only [U0,B6,B1,L3,
               L8 (Ly _),Lk,Z0 (J.pn j x),
               Z0 (J.pn k x)];ring
           rw [v5]
           have vv:=q13 (E.g (J.i j) (J.i k) x)
             (fun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b))
           have hH:0 < ‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 :=
             Zh (norm_pos_iff.mpr (qp _ _ h3 h6))
           have vc:=G7 (hM_le j k x hmem_cl) hH.le;rw [Kt,Zi hH.ne',Lc] at vc
           calc (J.p0 j x*J.p0 k x)*∑ a:Fin r,
                   ‖(E.g (J.i j) (J.i k) x*ᵥfun b=>(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)) a‖ ^ 2
               ≤ (J.p0 j x*J.p0 k x) *
                   ((∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) x a b‖ ^ 2) *
                     ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2) :=
                 G6 vv (B4 (J.pn j x) (J.pn k x))
             _=((J.p0 j x*J.p0 k x) *
                   ∑ a:Fin r,∑ b:Fin r,‖E.g (J.i j) (J.i k) x a b‖ ^ 2) *
                   ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2:=by ring
             _≤ (M_jk j k*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2) *
                   ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2 :=
                 G7 vc (Z3 fun _ _=>G8 _)
             _=M_jk j k*(‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 *
                   ∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b)‖ ^ 2):=by ring
         · have h0 : ∑ a:Fin r,‖(L9 (J.p0 j x) : Y)*qb J E W v k (J.i j) x a‖ ^ 2=0:=by
             refine W1 fun a _ => ?_
             by_cases hjcl:x∈(J.f j).cS (3 / 4)
             · have vl:x∉(J.f k).cS (3 / 4):=fun h=>hmem_cl ⟨hjcl,h⟩
               dsimp only [qb];split_ifs
               · simp [J.pz k x vl]
               · simp
             · simp [J.pz j x hjcl]
           rw [h0]
           exact Set.indicator_nonneg (fun _ _=>B4 (hM0 j k)
             (B4 (G8 _) (Z3 fun _ _=>G8 _))) _
  have hg:U7 (fun z=>(J.N:R0)*∑ k:Fin J.N,h8 k z) (q0 J W j) U6 :=
   (integrable_finsetSum W0 fun k _=>(hb k).1).const_mul (J.N:R0)
  have hr:U7 (fun z=>∑ a:Fin r,
    ‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
     Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2) (q0 J W j) U6 :=
   hg.mono' (Finset.aestronglyMeasurable_fun_sum W0 fun a _=>((hl a).norm).pow 2)
    (by filter_upwards [V5 (q2 J ha j).measurableSet] with z hz
        rw [L8 (Z3 fun _ _=>G8 _)];exact hs z hz)
  refine ⟨Ql hl hr,?_⟩
  calc ∫ z in q0 J W j,∑ a:Fin r,‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
          Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2
      ≤ ∫ z in q0 J W j,(J.N:R0)*∑ k:Fin J.N,h8 k z :=
        V2 hr hg (q2 J ha j).measurableSet hs
    _=(J.N:R0)*∑ k:Fin J.N,∫ z in q0 J W j,h8 k z:=by rw [V8,integral_finsetSum W0 fun k _=>(hb k).1]
    _≤ (J.N:R0)*∑ k:Fin J.N,M_jk j k *
          ∫ w in q0 J W k,∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2 :=
        G6 (Z4 fun k _=>(hb k).2) (Nat.cast_nonneg _)
 let Q_fun:qi J W r→ qi J W r:=fun v =>
  Qp J W (fun j z a=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
   Q7 J E W v (J.i j) ((J.f j).iv z) a) (fun j=>(h7 v j).1)
 have hk:∀(v1 v2:qi J W r) (f:Fin J.N→ Y→ M7 Y (Fin r))
   (hf:∀ k,((v1.ofLp k:Y→ M7 Y (Fin r)) =ᵐ[volume.restrict (q0 J W k)] f k))
   (j:Fin J.N) (k:Fin J.N),
   ∀ᵐ z ∂(volume.restrict (q0 J W j)),
    (J.f j).iv z∈(J.f k).source →
     ((v1.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) =
      f k ((J.f k).tf ((J.f j).iv z)):=fun v1 _ f hf j k=>by
  let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h5:D4 S_jk:=(J.f j).tI (ha.inter (J.f k).iO);have h9:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have hR:=V4 h9 (hf k);have hV:U7 (fun _:Y=>(0:R0)) S_kj U6:=integrableOn_zero
  have hK:U7 (fun w=>‖(v1.ofLp k:Y→ M7 Y (Fin r)) w - f k w‖ ^ 2) S_kj U6 :=
   hV.congr (hR.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
  have hS:=qn (J.f j) (J.f k) ha hK
  have hT : ∫ z in S_jk,‖deriv (q1 (J.f j) (J.f k)) z‖ ^ 2 *
    ‖(v1.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) z) -
     f k (q1 (J.f j) (J.f k) z)‖ ^ 2=0:=by
   have hh:=qr (J.f j) (J.f k) ha
    (fun w=>‖(v1.ofLp k:Y→ M7 Y (Fin r)) w - f k w‖ ^ 2)
   have h0 : ∫ w in S_kj,‖(v1.ofLp k:Y→ M7 Y (Fin r)) w - f k w‖ ^ 2=0:=by
    calc ∫ w in S_kj,‖(v1.ofLp k:Y→ M7 Y (Fin r)) w - f k w‖ ^ 2
        = ∫ _ in S_kj,(0:R0):=V3 (hR.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
      _=0:=Zc _ _
   simp only [B6] at hh;rw [← hh,h0]
  have hA:=(M5 (fun _=>B4 (G8 _) (G8 _)) hS).mp hT
  have h1:∀ᵐ z ∂(volume.restrict S_jk),
    ((v1.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) z)) =
     f k (q1 (J.f j) (J.f k) z):=by
   filter_upwards [hA,V5 h5.measurableSet] with z hQ hi
   rcases hi with ⟨x,⟨⟨_,h6⟩,h3⟩,rfl⟩
   have hy : ‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2≠0 :=
    Ze 2 (norm_ne_zero_iff.mpr (qp _ _ h3 h6))
   exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ).resolve_left hy)))
  have h2:=ae_restrict_of_ae (μ := U6) (s:=q0 J W j) ((ae_restrict_iff' h5.measurableSet).mp h1)
  filter_upwards [h2,V5 (q2 J ha j).measurableSet] with z hz hL h6
  rcases hL with ⟨x,⟨hv,h3⟩,rfl⟩
  rw [(J.f j).left_inv h3] at h6 ⊢
  have:=hz ⟨x,⟨⟨hv,h6⟩,h3⟩,rfl⟩
  rwa [q8 (J.f j) (J.f k) h3] at this
 let Q_lin:qi J W r →ₗ[Y] qi J W r :=
  { toFun:=Q_fun
    map_add':=fun v1 v2=>by
     ext j:1;rw [Lp.ext_iff]
     have hF:∀ᵐ z ∂(volume.restrict (q0 J W j)),∀ k:Fin J.N,
       (J.f j).iv z∈(J.f k).source →
        (((v1+v2).ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) =
         ((v1.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) +
          ((v2.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) :=
      ae_all_iff.mpr fun k=>hk (v1+v2) v1 (fun k z=>(v1.ofLp k:Y→ M7 Y (Fin r)) z+(v2.ofLp k:Y→ M7 Y (Fin r)) z)
       (fun k=>by rw [PiLp.add_apply];exact Lp.coeFn_add (v1.ofLp k) (v2.ofLp k)) j k
     filter_upwards [Q9 J W _ (fun j=>(h7 (v1+v2) j).1) j,
      Q9 J W _ (fun j=>(h7 v1 j).1) j,
      Q9 J W _ (fun j=>(h7 v2 j).1) j,
      Lp.coeFn_add ((Q_fun v1).ofLp j) ((Q_fun v2).ofLp j),hF] with z va h1 h2 ve hj
     rw [PiLp.add_apply,ve,U1];dsimp only [Q_fun] at va h1 h2 ⊢;rw [va,h1,h2];ext a;simp only [PiLp.add_apply,Q7,Ls,Z6,← Finset.sum_add_distrib]
     refine Z5 rfl fun k _ => ?_
     dsimp only [qb];split_ifs with h6
     · have hp:=hj k h6
       have hC:(fun b=>(((v1+v2).ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))).ofLp b) =
         (fun b=>((v1.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))).ofLp b) +
         (fun b=>((v2.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))).ofLp b):=by
        ext b;rw [hp];rfl
       rw [hC,T2,smul_add,U1];ring
     · simp
    map_smul':=fun c v=>by
     ext j:1;rw [Lp.ext_iff]
     have hF:∀ᵐ z ∂(volume.restrict (q0 J W j)),∀ k:Fin J.N,
       (J.f j).iv z∈(J.f k).source →
        (((c•v).ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) =
         c•((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))) :=
      ae_all_iff.mpr fun k=>hk (c•v) v (fun k z=>c•(v.ofLp k:Y→ M7 Y (Fin r)) z)
       (fun k=>by rw [PiLp.smul_apply];exact Lp.coeFn_smul c (v.ofLp k)) j k
     filter_upwards [Q9 J W _ (fun j=>(h7 (c•v) j).1) j,
      Q9 J W _ (fun j=>(h7 v j).1) j,
      Lp.coeFn_smul c ((Q_fun v).ofLp j),hF] with z hc h1 vt hj
     rw [RingHom.id_apply,PiLp.smul_apply,vt,U0];dsimp only [Q_fun] at hc h1 ⊢;rw [hc,h1];ext a;simp only [PiLp.smul_apply,B6,Q7,Ls,Z6]
     refine Z5 rfl fun k _ => ?_
     dsimp only [qb];split_ifs with h6
     · have hp:=hj k h6
       have hC:(fun b=>(((c•v).ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))).ofLp b) =
         c•(fun b=>((v.ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf ((J.f j).iv z))).ofLp b):=by
        ext b;rw [hp];rfl
       rw [hC,T3,smul_comm,U0,B6];ring
     · simp }
 refine ⟨Q_lin.mkContinuous (L9 C_Q) fun v => ?_,fun v j=>Q9 J W _ (fun j=>(h7 v j).1) j⟩
 have vy : ‖Q_lin v‖ ^ 2≤ (L9 C_Q*‖v‖) ^ 2:=by
  rw [Lk,Z0 vo,q0d,q0d]
  have hG:∀ j:Fin J.N,∫ z in q0 J W j,
    ∑ a:Fin r,‖(((Q_fun v).ofLp j:Y→ M7 Y (Fin r)) z).ofLp a‖ ^ 2 =
    ∫ z in q0 J W j,∑ a:Fin r,
     ‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
      Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2:=fun j =>
   V3 ((Q9 J W _ (fun j=>(h7 v j).1) j).mono fun z hz=>by dsimp only [Q_fun];rw [hz])
  change ∑ j:Fin J.N,∫ z in q0 J W j,
    ∑ a:Fin r,‖(((Q_fun v).ofLp j:Y→ M7 Y (Fin r)) z).ofLp a‖ ^ 2≤ _
  simp_rw [hG]
  let B_k:Fin J.N→ R0:=fun k =>
   ∫ w in q0 J W k,∑ b:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) w).ofLp b)‖ ^ 2
  have hP:∀ k,0≤ B_k k:=fun k=>M1 fun _=>Z3 fun _ _=>G8 _
  have v0:∀ S_B:R0,(∑ j:Fin J.N,(J.N:R0)*∑ k:Fin J.N,M_jk j k*S_B)=C_Q*S_B:=fun S_B=>by dsimp only [C_Q];simp_rw [← Z7,← Z6];rw [← Z7];ring
  calc ∑ j:Fin J.N,∫ z in q0 J W j,∑ a:Fin r,
          ‖(L9 (J.p0 j ((J.f j).iv z)) : Y) *
            Q7 J E W v (J.i j) ((J.f j).iv z) a‖ ^ 2
      ≤ ∑ j:Fin J.N,(J.N:R0)*∑ k:Fin J.N,M_jk j k*B_k k :=
        Z4 fun j _=>(h7 v j).2
    _≤ ∑ j:Fin J.N,(J.N:R0)*∑ k:Fin J.N,M_jk j k*(∑ l:Fin J.N,B_k l) :=
        Z4 fun j _=>G6 (Z4 fun k _ =>
          G6 (Z8 (fun l _=>hP l) (Z9 k)) (hM0 j k)) (Nat.cast_nonneg _)
    _=C_Q*∑ l:Fin J.N,B_k l:=v0 (∑ l:Fin J.N,B_k l)
 nlinarith [B3 (Q_lin v),B4 (Ly C_Q) (B3 v)]
def Qd (E:HC A r) {W:Set X} (h0:D4 W)
  (J:FC A (B9 W)) : Submodule Y (qi J W r) :=
 LinearMap.ker ((T8 (q27 E h0 J) - ContinuousLinearMap.id Y (qi J W r)).toLinearMap)
lemma q1y (E:HC A r) {W:Set X} (h0:D4 W)
  (J:FC A (B9 W)) :
  D7 (Qd E h0 J:Set (qi J W r)) :=
 ContinuousLinearMap.isClosed_ker (T8 (q27 E h0 J) - ContinuousLinearMap.id Y (qi J W r))
lemma q2z (E:HC A r) {W:Set X} (h0:D4 W)
  (J:FC A (B9 W)) :
  (Qd E h0 J).HasOrthogonalProjection:=by
 have _:D7 (Qd E h0 J:Set (qi J W r)):=q1y E h0 J;have _:CompleteSpace (Qd E h0 J):=IsClosed.completeSpace_coe;exact Submodule.HasOrthogonalProjection.ofCompleteSpace _
lemma q1e (E:HC A r) {W:Set X} (h0:D4 W)
  (J:FC A (B9 W)) (v:qi J W r) :
  v∈Qd E h0 J ↔
   ∀ j:Fin J.N,∀ᵐ z ∂(volume.restrict (q0 J W j)),
    ((v.ofLp j:Y→ M7 Y (Fin r)) z) =
     U4 2 (fun a=>(L9 (J.p0 j ((J.f j).iv z)) : Y) *
      Q7 J E W v (J.i j) ((J.f j).iv z) a):=by
 let Q:qi J W r →L[Y] qi J W r:=T8 (q27 E h0 J);have hQ:=T9 (q27 E h0 J);change (Q - ContinuousLinearMap.id Y (qi J W r)) v=0↔_;rw [FunLike.coe_sub,U2,ContinuousLinearMap.id_apply,sub_eq_zero];constructor
 · intro h2 j
   filter_upwards [hQ v j] with z hz
   rw [← hz,h2]
 · intro h
   ext j:1;rw [Lp.ext_iff]
   filter_upwards [hQ v j,h j] with z h3 h1
   rw [h3,h1]
lemma q0b (E:HC A r) {W:Set X} (h6:D4 W)
  (J:FC A (B9 W)) (u:SS E W)
  (h2:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a))
   2 (volume.restrict (q0 J W k))) :
  Q1 J u h2∈Qd E h6 J:=by
 obtain ⟨O_pou,_,he,h9⟩:=J.ps;have hf:∀ x∈W,∑ k:Fin J.N,J.p0 k x=1:=fun x hx=>h9 x (he (Kg hx));rw [q1e];intro j
 have hc:∀ k:Fin J.N,∀ᵐ z ∂(volume.restrict (q0 J W j)),
   (J.f j).iv z∈(J.f k).source →
    (((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r))
     ((J.f k).tf ((J.f j).iv z))) =
    U4 2 (fun a=>(L9 (J.p0 k ((J.f j).iv z)) : Y) *
     u.val (J.i k) ((J.f j).iv z) a):=fun k=>by
  let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h7:D4 S_jk:=(J.f j).tI (h6.inter (J.f k).iO);have h8:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have hb:=V4 h8 (Q9 J W _ h2 k);have hq:U7 (fun _:Y=>(0:R0)) S_kj U6:=integrableOn_zero
  let h3:Y→ M7 Y (Fin r):=fun w =>
   U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv w)) : Y)*Q0 J u k w a)
  have hu:U7 (fun w=>‖((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) w - h3 w‖ ^ 2)
    S_kj U6 :=
   hq.congr (hb.mono fun w hw=>by dsimp only [Q1,h3] at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
  have hv:=qn (J.f j) (J.f k) h6 hu
  have hp : ∫ z in S_jk,‖deriv (q1 (J.f j) (J.f k)) z‖ ^ 2 *
    ‖((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) z) -
     h3 (q1 (J.f j) (J.f k) z)‖ ^ 2=0:=by
   have hg:=qr (J.f j) (J.f k) h6
    (fun w=>‖((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) w - h3 w‖ ^ 2)
   have h0 : ∫ w in S_kj,‖((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) w - h3 w‖ ^ 2=0:=by
    calc ∫ w in S_kj,_=∫ _ in S_kj,(0:R0) :=
          V3 (hb.mono fun w hw=>by dsimp only [Q1,h3] at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
      _=0:=Zc _ _
   simp only [B6] at hg;rw [← hg,h0]
  have hn:=(M5 (fun _=>B4 (G8 _) (G8 _)) hv).mp hp
  have h1:∀ᵐ z ∂(volume.restrict S_jk),
    ((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) z) =
     h3 (q1 (J.f j) (J.f k) z):=by
   filter_upwards [hn,V5 h7.measurableSet] with z ht hs
   rcases hs with ⟨x,⟨⟨_,h5⟩,h4⟩,rfl⟩
   have hr : ‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2≠0 :=
    Ze 2 (norm_ne_zero_iff.mpr (qp _ _ h4 h5))
   exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hr)))
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' h7.measurableSet).mp h1),
   V5 (q2 J h6 j).measurableSet] with z hz hd h5
  rcases hd with ⟨x,⟨ha,h4⟩,rfl⟩
  rw [(J.f j).left_inv h4] at h5 ⊢;have hy:=hz ⟨x,⟨⟨ha,h5⟩,h4⟩,rfl⟩
  simpa [h3,Q0,q8 (J.f j) (J.f k) h4,(J.f k).left_inv h5] using hy
 filter_upwards [Q9 J W _ h2 j,ae_all_iff.mpr hc,
  V5 (q2 J h6 j).measurableSet] with z hj hl hd
 rcases hd with ⟨x,⟨ha,h4⟩,rfl⟩
 have hi:Q7 J E W (Q1 J u h2) (J.i j) x=u.val (J.i j) x:=by
  unfold Q7
  have hh:∀ k:Fin J.N,qb J E W (Q1 J u h2) k (J.i j) x =
    (J.p0 k x:Y)•u.val (J.i j) x:=fun k=>by
   dsimp only [qb]
   by_cases h5:x∈(J.f k).source
   · rw [Kp h5]
     have hk:=hl k (by rwa [(J.f j).left_inv h4])
     rw [(J.f j).left_inv h4] at hk
     have ho:(fun b=>(((Q1 J u h2).ofLp k:Y→ M7 Y (Fin r)) ((J.f k).tf x)).ofLp b) =
       (L9 (J.p0 k x) : Y)•u.val (J.i k) x:=by
      ext b;rw [hk];rfl
     rw [ho,T3,smul_smul,← Lt,Real.mul_self_sqrt (J.pn k x),
      ← u.compat (J.i j) (J.i k) x ha (J.sb j h4) (J.sb k h5)]
   · rw [Kq h5]
     have hm:x∉(J.f k).cS (3 / 4):=fun h=>h5 (q6 _ (by norm_num) h)
     rw [J.pz k x hm];simp
  simp_rw [hh,← Finset.sum_smul,← Complex.ofReal_sum,hf x ha,Complex.ofReal_one,one_smul]
 rw [(J.f j).left_inv h4,hi];dsimp only [Q1] at hj ⊢;rw [hj];ext a;simp only [Q0,(J.f j).left_inv h4]
lemma q40 (E:HC A r) {W:Set X} (h1:D4 W)
  (J:FC A (B9 W)) (v:qi J W r)
  (hv:v∈Qd E h1 J)
  (he:∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
   qj J W v (q4 h1 ψ)=0) :
  ∃ g:HS E W,∀ k:Fin J.N,
   ∀ᵐ z ∂(volume.restrict (q0 J W k)),
    ((v.ofLp k:Y→ M7 Y (Fin r)) z) =
     U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
      Q0 J (g.toSmooth h1) k z a):=by
 have ha:∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
   qj J W v (q4 h1 ψ) = -q01 J W (q1b E W) ψ := fun ψ hψ => by
  rw [he ψ hψ];unfold q01
  have h0:∀ k:Fin J.N,∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
    ∑ a:Fin r,ql J (q1b E W) k z a*qd J ψ k z a=0:=fun k=>by
   simp [ql,q1b]
  simp [h0]
 obtain ⟨u,h5,hd⟩:=q1d E h1 J v (q1b E W) ha;let g:HS E W:=u.toHolo h1 fun i x h3 hp=>h5 i x h3 hp
 refine ⟨g,fun k => ?_⟩
 have hb:=(q1e E h1 J v).mp hv k
 have h7:∀ a:Fin r,∀ᵐ z ∂(volume.restrict (q0 J W k)),
   Q7 J E W v (J.i k) ((J.f k).iv z) a=Q0 J (g.toSmooth h1) k z a:=fun a=>by
  let S1:=(J.f k).tf '' (W∩(A.ch (J.i k)).source∩(J.f k).source);let S2:=(A.ch (J.i k)).tf '' (W∩(J.f k).source∩(A.ch (J.i k)).source)
  have h8:S1=q0 J W k:=by
   ext z;constructor
   · rintro ⟨x,⟨⟨h3,_⟩,h2⟩,rfl⟩;exact ⟨x,⟨h3,h2⟩,rfl⟩
   · rintro ⟨x,⟨h3,h2⟩,rfl⟩;exact ⟨x,⟨⟨h3,J.sb k h2⟩,h2⟩,rfl⟩
  have h6:S2⊆(A.ch (J.i k)).tf '' (W∩(A.ch (J.i k)).source) :=
   W7 fun x hx=>⟨hx.1.1,hx.2⟩
  have h4:=V4 h6 (hd (J.i k) a);have hj:U7 (fun _:Y=>(0:R0)) S2 U6:=integrableOn_zero
  have hf:U7 (fun w=>‖Q7 J E W v (J.i k) ((A.ch (J.i k)).iv w) a -
    u.val (J.i k) ((A.ch (J.i k)).iv w) a‖ ^ 2) S2 U6 :=
   hj.congr (h4.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
  have hi:=qn (J.f k) (A.ch (J.i k)) h1 hf
  have hh : ∫ z in S1,‖deriv (Q3 J k) z‖ ^ 2 *
    ‖Q7 J E W v (J.i k) ((A.ch (J.i k)).iv (Q3 J k z)) a -
     u.val (J.i k) ((A.ch (J.i k)).iv (Q3 J k z)) a‖ ^ 2=0:=by
   have hc:=qr (J.f k) (A.ch (J.i k)) h1
    (fun w=>‖Q7 J E W v (J.i k) ((A.ch (J.i k)).iv w) a -
     u.val (J.i k) ((A.ch (J.i k)).iv w) a‖ ^ 2)
   have h0 : ∫ w in S2,‖Q7 J E W v (J.i k) ((A.ch (J.i k)).iv w) a -
     u.val (J.i k) ((A.ch (J.i k)).iv w) a‖ ^ 2=0:=by
    calc ∫ w in S2,_=∫ _ in S2,(0:R0) :=
          V3 (h4.mono fun w hw=>by dsimp only at hw ⊢;rw [hw,Lf,Lj,zero_pow two_ne_zero])
      _=0:=Zc _ _
   simp only [B6] at hc;dsimp only [S1,Q3];rw [← hc,h0]
  have h9:=(M5 (fun _=>B4 (G8 _) (G8 _)) hi).mp hh;rw [show (J.f k).tf '' (W∩(A.ch (J.i k)).source∩(J.f k).source)=q0 J W k from h8] at h9
  filter_upwards [h9,V5 (q2 J h1 k).measurableSet] with z hl ho
  rcases ho with ⟨x,⟨_,h2⟩,rfl⟩
  have hk : ‖deriv (Q3 J k) ((J.f k).tf x)‖ ^ 2≠0 :=
   Ze 2 (norm_ne_zero_iff.mpr (q0r J k ((J.f k).tB h2)))
  have hg:=sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hl).resolve_left hk)))
  simpa [Q3,q8 (J.f k) (A.ch (J.i k)) h2,
   (A.ch (J.i k)).left_inv (J.sb k h2),(J.f k).left_inv h2,
   Q0,HS.toSmooth,g,SS.toHolo] using hg
 filter_upwards [hb,ae_all_iff.mpr h7] with z hm hn
 rw [hm];ext a;simp only [WithLp.ofLp_toLp,hn a]
end CoverOps
section RungeSection
variable {X : Type} [G1 X] [T2Space X] [G4 X]
 [G2 Y X] [G5 𝓘(Y,Y) ω X]
variable {A : HA X} {r : ℕ}
lemma q3c (E:HC A r) {W:Set X} (h3:D4 W)
  (J:FC A (B9 W)) [(Qd E h3 J).HasOrthogonalProjection] :
  ∃ C_M:R0,0 < C_M∧∀(ψ:SS (qc E) W) (hO:Q2 (qc E) W ψ),
   let S_ψ:qi J W r:=Qv J W (Qp J W
    (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
     q5 J (q4 h3 ψ) k z a) (Q6 J h3 ψ hO))
   ‖S_ψ‖ ^ 2≤ C_M*‖(Qd E h3 J).starProjection S_ψ‖ ^ 2:=by
 obtain ⟨O_pou,_,vs,v4⟩:=J.ps;have vu:∀ x∈W,∑ k:Fin J.N,J.p0 k x=1:=fun x hx=>v4 x (vs (Kg hx))
 have hX:∀ j k:Fin J.N,∃ M:R0,0≤ M ∧
   ∀ x∈(J.f j).cS (3 / 4)∩(J.f k).cS (3 / 4),
    (J.p0 j x*J.p0 k x) *
     ‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 *
     (∑ a:Fin r,∑ a0:Fin r,‖E.g (J.i k) (J.i j) x a a0‖ ^ 2)≤ M:=fun j k=>by
  let Kjk:=(J.f j).cS (3 / 4)∩(J.f k).cS (3 / 4)
  have vr:D3 Kjk :=
   ((J.f j).iCs (by norm_num)).inter_right
    ((J.f k).iCs (by norm_num)).isClosed
  have h7:Kjk⊆(J.f j).source:=fun _ h=>q6 _ (by norm_num) h.1
  have hg:Kjk⊆(J.f k).source:=fun _ h=>q6 _ (by norm_num) h.2
  let Kc:=(J.f j).tf '' Kjk;have vT:D3 Kc:=vr.image_of_continuousOn ((J.f j).continuousOn_toFun.mono h7)
  have hE:Kc⊆Qc (J.f j) (J.f k):=by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h7 hx) (hg hx)
  rcases Kc.eq_empty_or_nonempty with he | hQ
  · exact ⟨0,Zf,fun x hx=>False.elim (by have hm:(J.f j).tf x∈Kc:=⟨x,hx,rfl⟩;rwa [he] at hm)⟩
  · have vZ:M8 (fun z=>J.p0 j ((J.f j).iv z)) Kc :=
     ((J.pS j).continuous.continuousOn.mono
      (by rintro _ ⟨x,hx,rfl⟩;exact (J.f j).tB (h7 hx))).congr
      (by rintro _ ⟨x,hx,rfl⟩;simp [qz,(J.f j).tB (h7 hx)])
    have hZ:M8 (fun z=>J.p0 k ((J.f j).iv z)) Kc:=by
     have h1:M8 (fun w=>J.p0 k ((J.f k).iv w)) (K0 (0:Y) 1) :=
      (J.pS k).continuous.continuousOn.congr fun w hw=>by simp [qz,hw]
     refine (h1.comp ((q3 _ _).continuousOn.mono hE)
      (by rintro _ ⟨x,hx,rfl⟩;rw [q8 _ _ (h7 hx)];exact (J.f k).tB (hg hx))).congr ?_
     rintro _ ⟨x,hx,rfl⟩;dsimp only [Ky];rw [(J.f j).left_inv (h7 hx),q8 _ _ (h7 hx),(J.f k).left_inv (hg hx)]
    have hM:=(q3 (J.f j) (J.f k)).analyticOnNhd (Q5 _ _)
    have hL:M8 (fun z=>‖deriv (q1 (J.f j) (J.f k)) z‖ ^ 2) Kc :=
     ((hM.deriv.continuousOn.mono hE).norm).pow 2
    have hK:M8 (fun z=>∑ a:Fin r,∑ a0:Fin r,
      ‖E.g (J.i k) (J.i j) ((J.f j).iv z) a a0‖ ^ 2) Kc :=
     N0 W0 fun a _=>N0 W0 fun a0 _=>by
      have h1:M8 (fun z=>E.g (J.i k) (J.i j)
        ((A.ch (J.i k)).iv (q1 (J.f j) (A.ch (J.i k)) z)) a a0) Kc :=
       (E.holo (J.i k) (J.i j) a a0).continuousOn.comp
        ((q3 _ _).continuousOn.mono
         (by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h7 hx) (J.sb k (hg hx))))
        (by rintro _ ⟨x,hx,rfl⟩;rw [q8 _ _ (h7 hx)]
            exact q7 _ _ (J.sb k (hg hx)) (J.sb j (h7 hx)))
      refine ((h1.congr fun z hz => ?_).norm).pow 2
      rcases hz with ⟨x,hx,rfl⟩
      simp only [(J.f j).left_inv (h7 hx),q8 _ _ (h7 hx),
       (A.ch (J.i k)).left_inv (J.sb k (hg hx))]
    obtain ⟨z0,_,hz0⟩:=vT.exists_isMaxOn hQ (((vZ.mul hZ).mul hL).mul hK)
    refine ⟨max 0 (((J.p0 j ((J.f j).iv z0)*J.p0 k ((J.f j).iv z0)) *
      ‖deriv (q1 (J.f j) (J.f k)) z0‖ ^ 2) *
      ∑ a:Fin r,∑ a0:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv z0) a a0‖ ^ 2),Km _ _,fun x hx => ?_⟩
    have vV:(((J.p0 j ((J.f j).iv ((J.f j).tf x))*J.p0 k ((J.f j).iv ((J.f j).tf x))) *
      ‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2) *
      ∑ a:Fin r,∑ a0:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0‖ ^ 2) ≤
      (((J.p0 j ((J.f j).iv z0)*J.p0 k ((J.f j).iv z0)) *
      ‖deriv (q1 (J.f j) (J.f k)) z0‖ ^ 2) *
      ∑ a:Fin r,∑ a0:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv z0) a a0‖ ^ 2):=hz0 ⟨x,hx,rfl⟩
    rw [(J.f j).left_inv (h7 hx)] at vV;exact vV.trans (Ko 0 _)
 choose M_jk hM0 hM_le using hX
 let C_M:R0:=1+(J.N:R0)*∑ j:Fin J.N,∑ k:Fin J.N,M_jk j k
 have vc:0 < C_M:=by
  have:0≤ (J.N:R0)*∑ j:Fin J.N,∑ k:Fin J.N,M_jk j k :=
   B4 (Nat.cast_nonneg _) (Z3 fun j _=>Z3 fun k _=>hM0 j k)
  dsimp only [C_M];linarith
 refine ⟨C_M,vc,fun ψ hO => ?_⟩
 let S_ψ:qi J W r:=Qv J W (Qp J W
  (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h3 ψ) k z a) (Q6 J h3 ψ hO))
 let v:qi J W r:=(Qd E h3 J).starProjection S_ψ
 let F_j:Fin J.N→ Fin r→ Y→ Y:=fun j a0 w =>
  ∑ k:Fin J.N,@dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
   (fun _=>((L9 (J.p0 k ((J.f j).iv w)) *
    ‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
    ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
     star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a))
   (fun _=>0)
 have v6:∀ k:Fin J.N,∀ᵐ z ∂(volume.restrict (q0 J W k)),
   ((S_ψ.ofLp k:Y→ M7 Y (Fin r)) z) =
    U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
     star (q5 J (q4 h3 ψ) k z a)):=fun k=>by
  have h1:∀ᵐ z ∂(volume.restrict (q0 J W k)),
    ((S_ψ.ofLp k:Y→ M7 Y (Fin r)) z) =
     U4 2 (fun a=>star (((Qp J W _ (Q6 J h3 ψ hO)).ofLp k :
      Y→ M7 Y (Fin r)) z).ofLp a):=Q9 J W _ _ k
  filter_upwards [h1,Q9 J W _ (Q6 J h3 ψ hO) k] with z hz1 hz2
  rw [hz1,hz2];ext a;simp only [Pi.star_apply,star_mul'];rw [Lv,Complex.conj_ofReal,Ks]
 have v3:∀(j:Fin J.N) (a0:Fin r),
   ∀ᵐ w ∂(volume.restrict (q0 J W j)),
    q5 J (q4 h3 ψ) j w a0=F_j j a0 w:=fun j a0=>by
  have hH:∀ᵐ w ∂(volume.restrict (q0 J W j)),
    q5 J (q4 h3 ψ) j w a0 - F_j j a0 w=0:=by
   refine q2a (q2 J h3 j) ?_ ?_
   ·
    intro L v7 ho
    have vQ:M8 (fun w=>q5 J (q4 h3 ψ) j w a0) L :=
     ((qh (q2 J h3 j) (Qi J h3 ψ j a0)).congr
      (fun z hz=>(Qh J h3 ψ j a0 hz).symm)).mono ho
    have vG:V0 (fun w=>q5 J (q4 h3 ψ) j w a0) 2 (volume.restrict L) :=
     q0k v7 vQ
    have vq:V0 (F_j j a0) 2 (volume.restrict L):=by
     refine memLp_finsetSum W0 fun k _ => ?_
     let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h8:D4 S_jk:=(J.f j).tI (h3.inter (J.f k).iO);have hb:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
     let L_ball:L⊆K0 (0:Y) 1:=ho.trans (by rintro _ ⟨x,⟨_,h4⟩,rfl⟩;exact (J.f j).tB h4)
     let Kx:=(J.f j).iv '' L∩(J.f k).cS (3 / 4)
     have vP:D3 Kx :=
      (v7.image_of_continuousOn ((J.f j).continuousOn_invFun.mono (L_ball.trans K4))).inter_right
       ((J.f k).iCs (by norm_num)).isClosed
     have h6:Kx⊆W∩(J.f k).source∩(J.f j).source:=by
      rintro _ ⟨⟨w,hB,rfl⟩,hc⟩
      rcases ho hB with ⟨y,⟨hyW,hn⟩,rfl⟩
      rw [(J.f j).left_inv hn] at hc ⊢
      exact ⟨⟨hyW,q6 _ (by norm_num) hc⟩,hn⟩
     let L_k:=(J.f j).tf '' Kx;have hy:D3 L_k:=vP.image_of_continuousOn ((J.f j).continuousOn_toFun.mono (h6.trans W4));have hd:L_k⊆S_jk:=W7 h6
     have hF:L_k⊆Qc (J.f j) (J.f k):=by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h6 hx).2 (h6 hx).1.2
     let τ := q1 (J.f j) (J.f k);obtain ⟨g_m,h06,v9⟩:=(Lp.memLp (v.ofLp k)).aestronglyMeasurable.mono_measure (Measure.restrict_mono hb Zf)
     have hN:∀ᵐ w ∂(volume.restrict S_jk),((v.ofLp k:Y→ M7 Y (Fin r)) (τ w))=g_m (τ w):=by
      have h0i:U7 (fun _:Y=>(0:R0)) S_kj U6:=integrableOn_zero
      have hdi:U7 (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2) S_kj U6 :=
       h0i.congr (v9.mono fun z hz=>by dsimp only at hz ⊢;rw [hz,Lf,Lj,zero_pow two_ne_zero])
      have hp0:=qn (J.f j) (J.f k) h3 hdi
      have hi0 : ∫ w in S_jk,‖deriv τ w‖ ^ 2*‖(v.ofLp k:Y→ M7 Y (Fin r)) (τ w) - g_m (τ w)‖ ^ 2=0:=by
       have hl:=qr (J.f j) (J.f k) h3
        (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2)
       have h0 : ∫ z in S_kj,‖(v.ofLp k:Y→ M7 Y (Fin r)) z - g_m z‖ ^ 2=0:=by
        calc ∫ z in S_kj,_=∫ _ in S_kj,(0:R0) :=
              V3 (v9.mono fun z hz=>by dsimp only at hz ⊢;rw [hz,Lf,Lj,zero_pow two_ne_zero])
          _=0:=Zc _ _
       simp only [B6] at hl;rw [← hl,h0]
      have h00:=(M5 (fun _=>B4 (G8 _) (G8 _)) hp0).mp hi0
      filter_upwards [h00,V5 h8.measurableSet] with w hw0 hwS
      rcases hwS with ⟨x,⟨⟨_,h5⟩,h4⟩,rfl⟩
      have hQ : ‖deriv τ ((J.f j).tf x)‖ ^ 2≠0 :=
       Ze 2 (norm_ne_zero_iff.mpr (qp _ _ h4 h5))
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hw0).resolve_left hQ)))
     have hA:M8 (fun w=>J.p0 k ((J.f j).iv w)) L_k:=by
      have h1:M8 (fun z=>J.p0 k ((J.f k).iv z)) (K0 (0:Y) 1) :=
       (J.pS k).continuous.continuousOn.congr fun z hz=>by simp [qz,hz]
      refine (h1.comp ((q3 _ _).continuousOn.mono hF)
       (by rintro _ ⟨x,hx,rfl⟩;rw [q8 _ _ (h6 hx).2];exact (J.f k).tB (h6 hx).1.2)).congr ?_
      rintro _ ⟨x,hx,rfl⟩;dsimp only [Ky];rw [(J.f j).left_inv (h6 hx).2,q8 _ _ (h6 hx).2,(J.f k).left_inv (h6 hx).1.2]
     have hM:=(q3 (J.f j) (J.f k)).analyticOnNhd (Q5 _ _);have hL:M8 (fun w=>‖deriv τ w‖ ^ 2) L_k:=((hM.deriv.continuousOn.mono hF).norm).pow 2
     have hK:∀ a:Fin r,M8 (fun w=>E.g (J.i k) (J.i j) ((J.f j).iv w) a a0) L_k:=fun a=>by
      have h1:M8 (fun w=>E.g (J.i k) (J.i j)
        ((A.ch (J.i k)).iv (q1 (J.f j) (A.ch (J.i k)) w)) a a0) L_k :=
       (E.holo (J.i k) (J.i j) a a0).continuousOn.comp
        ((q3 _ _).continuousOn.mono
         (by rintro _ ⟨x,hx,rfl⟩;exact q7 _ _ (h6 hx).2 (J.sb k (h6 hx).1.2)))
        (by rintro _ ⟨x,hx,rfl⟩;rw [q8 _ _ (h6 hx).2]
            exact q7 _ _ (J.sb k (h6 hx).1.2) (J.sb j (h6 hx).2))
      refine h1.congr ?_;rintro _ ⟨x,hx,rfl⟩
      simp only [(J.f j).left_inv (h6 hx).2,q8 _ _ (h6 hx).2,
       (A.ch (J.i k)).left_inv (J.sb k (h6 hx).1.2)]
     have vE:∃ M_L:R0,0≤ M_L∧∀ w∈L_k,
       J.p0 k ((J.f j).iv w)*‖deriv τ w‖ ^ 2 *
        ∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv w) a a0‖ ^ 2≤ M_L:=by
      rcases L_k.eq_empty_or_nonempty with he | hQ
      · exact ⟨0,Zf,fun w hw=>False.elim (by rwa [he] at hw)⟩
      · obtain ⟨w0,_,hw₀⟩:=hy.exists_isMaxOn hQ
         ((hA.mul hL).mul (N0 W0 fun a _=>((hK a).norm).pow 2))
        exact ⟨max 0 (J.p0 k ((J.f j).iv w0)*‖deriv τ w0‖ ^ 2 *
         ∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv w0) a a0‖ ^ 2),
         Km _ _,fun w hw=>(hw₀ hw).trans (Ko 0 _)⟩
     obtain ⟨M_L,h08,vA⟩:=vE
     have vJ:Measurable (S_jk.indicator τ):=by
      have h1:M8 τ S_jk:=(q3 _ _).continuousOn.mono
       (by rintro _ ⟨x,⟨⟨_,h5⟩,h4⟩,rfl⟩;exact q7 _ _ h4 h5)
      exact measurable_of_isOpen fun U hU=>by
       classical
       have hS:S_jk.indicator τ ⁻¹' U=(S_jk∩τ ⁻¹' U)∪(S_jkᶜ∩if (0:Y)∈U then W8 else ∅):=by ext w;by_cases hw:w∈S_jk <;> simp [Set.indicator,hw]
       rw [hS];obtain ⟨V,hVo,h03⟩:=continuousOn_iff'.mp h1 U hU
       rw [show S_jk∩τ ⁻¹' U=S_jk∩V by rw [Set.inter_comm S_jk V,← h03,Set.inter_comm]]
       exact (h8.measurableSet.inter hVo.measurableSet).union (h8.measurableSet.compl.inter (by split_ifs <;> simp))
     have vK:StronglyMeasurable (fun w=>g_m (S_jk.indicator τ w)):=h06.comp_measurable vJ
     have vt:M8 (fun w=>((L9 (J.p0 k ((J.f j).iv w))*‖deriv τ w‖ ^ 2:R0) : Y)) L_k :=
      Complex.continuous_ofReal.continuousOn.comp
       ((Real.continuous_sqrt.continuousOn.comp hA (Set.mapsTo_univ _ _)).mul hL) (Set.mapsTo_univ _ _)
     have ht:∀{f:Y→ Y},M8 f L_k→ U9 (L_k.indicator f) (volume.restrict L):=fun hf =>
      ((aestronglyMeasurable_indicator_iff hy.measurableSet).mpr (hf.aestronglyMeasurable hy.measurableSet)).mono_measure
       Measure.restrict_le_self
     have hv:U9 (fun w => @dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
       (fun _=>((L9 (J.p0 k ((J.f j).iv w))*‖deriv τ w‖ ^ 2:R0) : Y) *
        ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
         star (((v.ofLp k:Y→ M7 Y (Fin r)) (τ w)).ofLp a))
       (fun _=>0)) (volume.restrict L):=by
      have vO:U9 (fun w=>(L_k.indicator (fun u=>((L9 (J.p0 k ((J.f j).iv u)) *
        ‖deriv τ u‖ ^ 2:R0) : Y)) w)*∑ a:Fin r,(L_k.indicator (fun u=>E.g (J.i k) (J.i j)
         ((J.f j).iv u) a a0) w)*star ((g_m (S_jk.indicator τ w)).ofLp a)) (volume.restrict L) :=
       (ht vt).mul (Finset.aestronglyMeasurable_fun_sum W0 fun a _ =>
        (ht (hK a)).mul ((Complex.continuous_conj.comp ((continuous_apply a).comp
         (PiLp.continuous_ofLp 2 (fun _:Fin r=>Y)))).comp_stronglyMeasurable vK).aestronglyMeasurable)
      refine vO.congr ?_
      have vz:=ae_restrict_of_ae (μ := U6) (s:=L) ((ae_restrict_iff' hy.measurableSet).mp
       (V4 hd hN))
      filter_upwards [vz,V5 v7.measurableSet] with w vL hB
      by_cases hs:w∈L_k
      · rcases hs with ⟨x,hx,rfl⟩
        have h5:=(h6 hx).1.2;have h4:=(h6 hx).2;have hh:(J.f j).tf x∈L_k:=⟨x,hx,rfl⟩
        rw [W5 hh,W5 (hd hh),
         Kp (by rwa [(J.f j).left_inv h4])]
        congr 1;refine Z5 rfl fun a _ => ?_
        rw [W5 hh,← vL hh]
      · rw [W6 hs,Le]
        symm;split_ifs with h5
        · rcases ho hB with ⟨x,⟨_,h4⟩,rfl⟩
          rw [(J.f j).left_inv h4] at h5 ⊢
          have hc:x∉(J.f k).cS (3 / 4):=fun vH =>
           hs ⟨x,⟨⟨(J.f j).tf x,hB,(J.f j).left_inv h4⟩,vH⟩,rfl⟩
          simp [J.pz k x hc]
        · rfl
     rw [M6 hv]
     have hW:U7 (fun z=>‖(v.ofLp k:Y→ M7 Y (Fin r)) z‖ ^ 2)
       (q0 J W k) U6 :=
      (M6 (Lp.memLp (v.ofLp k)).aestronglyMeasurable).mp (Lp.memLp (v.ofLp k))
     have hi:U7 (fun z=>∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2)
       S_kj U6 :=
      (hW.mono_set hb).congr (L0 fun z=>EuclideanSpace.norm_sq_eq _)
     have hI:=qn (J.f j) (J.f k) h3 hi
     have hY:U7 (fun w=>M_L*(S_jk.indicator (fun u=>‖deriv τ u‖ ^ 2 *
       ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ u)).ofLp a)‖ ^ 2) w)) L U6 :=
      (((M4 h8.measurableSet).mpr hI).const_mul M_L).integrableOn
     refine hY.mono' ((hv.norm).pow 2) ?_
     filter_upwards [V5 v7.measurableSet] with w hB
     rw [L8 (G8 _)]
     by_cases hs:w∈L_k
     · rcases hs with ⟨x,hx,rfl⟩
       have h5:=(h6 hx).1.2;have h4:=(h6 hx).2;have hh:(J.f j).tf x∈L_k:=⟨x,hx,rfl⟩
       rw [W5 (hd hh),Kp (by rwa [(J.f j).left_inv h4]),
        B1,L3,L8 (B4 (Ly _) (G8 _)),
        Lk,Lk,Z0 (J.pn k _)]
       have hcs : ‖∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0 *
         star (((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2 ≤
         (∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0‖ ^ 2) *
          ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2:=by
        have h1 : ‖∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0 *
          star (((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ≤
          ∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0‖ *
           ‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ := by
         exact (Kd _ _).trans (Z4 fun a _=>by rw [B1,norm_star])
        exact (pow_le_pow_left₀ (B3 _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
       have hMb:=vA _ hh
       calc J.p0 k ((J.f j).iv ((J.f j).tf x))*(‖deriv τ ((J.f j).tf x)‖ ^ 2) ^ 2 *
               ‖∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0 *
                 star (((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2
           ≤ J.p0 k ((J.f j).iv ((J.f j).tf x))*(‖deriv τ ((J.f j).tf x)‖ ^ 2) ^ 2 *
               ((∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0‖ ^ 2) *
                 ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2) :=
             G6 hcs (B4 (J.pn k _) (G8 _))
         _=(J.p0 k ((J.f j).iv ((J.f j).tf x))*‖deriv τ ((J.f j).tf x)‖ ^ 2 *
               ∑ a:Fin r,‖E.g (J.i k) (J.i j) ((J.f j).iv ((J.f j).tf x)) a a0‖ ^ 2) *
               (‖deriv τ ((J.f j).tf x)‖ ^ 2 *
                 ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2):=by ring
         _≤ M_L*(‖deriv τ ((J.f j).tf x)‖ ^ 2 *
               ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (τ ((J.f j).tf x))).ofLp a)‖ ^ 2) :=
             G7 hMb (B4 (G8 _) (Z3 fun _ _=>G8 _))
     · have h0:(@dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
         (fun _=>((L9 (J.p0 k ((J.f j).iv w))*‖deriv τ w‖ ^ 2:R0) : Y) *
          ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
           star (((v.ofLp k:Y→ M7 Y (Fin r)) (τ w)).ofLp a))
         (fun _=>0))=0:=by
        split_ifs with h5
        · rcases ho hB with ⟨x,⟨_,h4⟩,rfl⟩
          rw [(J.f j).left_inv h4] at h5 ⊢
          have hc:x∉(J.f k).cS (3 / 4):=fun vH =>
           hs ⟨x,⟨⟨(J.f j).tf x,hB,(J.f j).left_inv h4⟩,vH⟩,rfl⟩
          simp [J.pz k x hc]
        · rfl
       rw [h0,Lj,zero_pow two_ne_zero];exact B4 h08 (Set.indicator_nonneg (fun _ _=>B4 (G8 _) (Z3 fun _ _=>G8 _)) _)
    exact vG.sub vq
   ·
    intro φ hφ_cd hφ_supp hφ_sub;let h:SS E W:=Qg E (J.i j) (J.f j) (J.sb j) a0 φ hφ_cd hφ_supp hφ_sub;have hk:Q2 E W h:=q1i E (J.i j) (J.f j) (J.sb j) a0 φ hφ_cd hφ_supp hφ_sub;let ih:qi J W r:=Q1 J h (qu J h3 h hk);have vl:ih∈Qd E h3 J:=q0b E h3 J h _
    have v2:Ka Y v ih=Ka Y S_ψ ih:=by dsimp only [v];rw [Submodule.inner_starProjection_left_eq_right,(Submodule.starProjection_eq_self_iff).mpr vl]
    have vW:Ka Y S_ψ ih=∫ w in q0 J W j,q5 J (q4 h3 ψ) j w a0 * φ w:=by
     rw [q07]
     have vb:∀ k:Fin J.N,
       ∫ z in q0 J W k,∑ a:Fin r,(((ih.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
        star (((S_ψ.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) =
       ∫ w in q0 J W j,(J.p0 k ((J.f j).iv w) : Y) *
        (q5 J (q4 h3 ψ) j w a0 * φ w):=fun k=>by
      have hr : ∫ z in q0 J W k,∑ a:Fin r,(((ih.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
        star (((S_ψ.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) =
        ∫ z in q0 J W k,(J.p0 k ((J.f k).iv z) : Y) *
         ∑ a:Fin r,Q0 J h k z a*q5 J (q4 h3 ψ) k z a:=by
       refine V3 ?_
       filter_upwards [Q9 J W _ (qu J h3 h hk) k,v6 k] with z h1 h2
       dsimp only [ih,Q1] at h1 ⊢
       rw [h1,h2];rw [Z6];refine Z5 rfl fun a _ => ?_
       simp only [WithLp.ofLp_toLp,star_mul',star_star];rw [Lv,Complex.conj_ofReal]
       have hsq:(L9 (J.p0 k ((J.f k).iv z)) : Y)*(L9 (J.p0 k ((J.f k).iv z)) : Y) =
         (J.p0 k ((J.f k).iv z) : Y):=by
        rw [← Lt,Real.mul_self_sqrt (J.pn k _)]
       linear_combination (Q0 J h k z a*q5 J (q4 h3 ψ) k z a)*hsq
      rw [hr];let S1:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);let S2:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);have hp:S1⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have hq:S2⊆q0 J W j:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
      rw [qk (q2 J h3 k).measurableSet hp (by
       rintro _ ⟨x,⟨h9,h5⟩,rfl⟩ v0;have h4:x∉(J.f j).source:=fun h=>v0 ⟨x,⟨⟨h9,h⟩,h5⟩,rfl⟩;simp only [Q0,(J.f k).left_inv h5,h,Qg]
       rw [Kq (fun h':x∈(J.f j).source∧x∈(A.ch (J.i k)).source=>h4 h'.1)];simp)]
      let G_k:Y→ Y:=fun w=>(J.p0 k ((J.f j).iv w) : Y)*(q5 J (q4 h3 ψ) j w a0 * φ w)
      have vi : ∫ z in S1,(J.p0 k ((J.f k).iv z) : Y) *
        ∑ a:Fin r,Q0 J h k z a*q5 J (q4 h3 ψ) k z a =
        ∫ z in S1,‖deriv (q1 (J.f k) (J.f j)) z‖ ^ 2 •
         G_k (q1 (J.f k) (J.f j) z):=by
       refine V1 ((J.f k).tI (h3.inter (J.f j).iO)).measurableSet ?_
       rintro _ ⟨x,⟨⟨h9,h4⟩,h5⟩,rfl⟩;have htr:=q8 (J.f k) (J.f j) h5
       have vN:Q0 J h k ((J.f k).tf x) =
         E.g (J.i k) (J.i j) x*ᵥ(φ ((J.f j).tf x)•U3 a0 (1:Y)):=by
        simp only [Q0,(J.f k).left_inv h5,h,Qg,
         Kp (⟨h4,J.sb k h5⟩ : x∈(J.f j).source∧x∈(A.ch (J.i k)).source)]
       have vo:=q3y J (q4 h3 ψ) k j h9 h5 h4
       have hHG:E.g (J.i j) (J.i k) x*E.g (J.i k) (J.i j) x=1:=by
        rw [E.cocycle (J.i j) (J.i k) (J.i j) x (J.sb j h4) (J.sb k h5) (J.sb j h4),
         E.diag (J.i j) x (J.sb j h4)]
       have vB:=q11 hHG
        (φ ((J.f j).tf x)•U3 a0 (1:Y)) (q5 J (q4 h3 ψ) j ((J.f j).tf x))
       have vw : ∑ a:Fin r,Q0 J h k ((J.f k).tf x) a*q5 J (q4 h3 ψ) k ((J.f k).tf x) a =
         ((‖deriv (q1 (J.f k) (J.f j)) ((J.f k).tf x)‖ ^ 2:R0) : Y) *
          (q5 J (q4 h3 ψ) j ((J.f j).tf x) a0 * φ ((J.f j).tf x)):=by
        have h1 : ∑ a:Fin r,Q0 J h k ((J.f k).tf x) a*q5 J (q4 h3 ψ) k ((J.f k).tf x) a =
          ((‖deriv (q1 (J.f k) (J.f j)) ((J.f k).tf x)‖ ^ 2:R0) : Y) *
           ∑ a:Fin r,(E.g (J.i k) (J.i j) x*ᵥ(φ ((J.f j).tf x)•U3 a0 (1:Y))) a *
            ((E.g (J.i j) (J.i k) x)ᵀ *ᵥ q5 J (q4 h3 ψ) j ((J.f j).tf x)) a:=by
         rw [vN,vo,Z6];refine Z5 rfl fun a _=>by simp only [U0,B6];ring
        rw [h1,vB];congr 1;simp [U0,Pi.single_apply,ite_mul,Lb,Le,Ks]
       dsimp only [G_k];rw [vw,htr,(J.f k).left_inv h5,(J.f j).left_inv h4,Lu];ring
      rw [vi];dsimp only [S1];rw [← qr (J.f k) (J.f j) h3 G_k]
      symm
      refine qk (q2 J h3 j).measurableSet hq ?_
      rintro _ ⟨x,⟨h9,h4⟩,rfl⟩ v5;have h5:x∉(J.f k).source:=fun h=>v5 ⟨x,⟨⟨h9,h⟩,h4⟩,rfl⟩
      have hc:x∉(J.f k).cS (3 / 4):=fun h=>h5 (q6 _ (by norm_num) h)
      simp [G_k,(J.f j).left_inv h4,J.pz k x hc]
     simp_rw [vb]
     have vv:∀ k:Fin J.N,U7 (fun w=>(J.p0 k ((J.f j).iv w) : Y) *
       (q5 J (q4 h3 ψ) j w a0 * φ w)) (q0 J W j) U6:=fun k=>by
      refine qa (q2 J h3 j) hφ_supp.isCompact hφ_sub ?_
       (fun w _ hw=>by simp [B7 hw])
      have vX:M8 (fun w=>(J.p0 k ((J.f j).iv w) : Y)) (q0 J W j):=by
       intro w hw;rcases hw with ⟨x,⟨h9,h4⟩,rfl⟩
       apply ContinuousAt.continuousWithinAt
       by_cases h5:x∈(J.f k).source
       · have vU:=(q3 (J.f j) (J.f k)).continuousOn.continuousAt
          ((Q5 _ _).mem_nhds (q7 _ _ h4 h5))
         have hZ:=(q0l J k).continuous.continuousAt (x:=q1 (J.f j) (J.f k) ((J.f j).tf x))
         have vy:(fun u=>(J.p0 k ((J.f j).iv u) : Y)) =ᶠ[𝓝 ((J.f j).tf x)]
           fun u=>q0c J k (q1 (J.f j) (J.f k) u):=by
          filter_upwards [(Q5 (J.f j) (J.f k)).mem_nhds
           (q7 _ _ h4 h5)] with u hu
          rcases hu with ⟨y,⟨va,hn⟩,rfl⟩
          rw [(J.f j).left_inv hn,q8 _ _ hn,
           q37 J k ((J.f k).tB va),(J.f k).left_inv va]
         exact (hZ.comp vU).congr vy.symm
       · have vM:=(J.f j).tI ((J.f k).iCs (ρ := 3 / 4) (by norm_num)).isClosed.isOpen_compl
         have hc:x∉(J.f k).cS (3 / 4):=fun h=>h5 (q6 _ (by norm_num) h)
         have vy:(fun u=>(J.p0 k ((J.f j).iv u) : Y)) =ᶠ[𝓝 ((J.f j).tf x)] fun _=>0:=by
          filter_upwards [vM.mem_nhds ⟨x,⟨hc,h4⟩,rfl⟩] with u hu
          rcases hu with ⟨y,⟨h04,hn⟩,rfl⟩
          simp [(J.f j).left_inv hn,J.pz k y h04]
         exact continuousAt_const.congr vy.symm
      exact vX.mul (((qh (q2 J h3 j) (Qi J h3 ψ j a0)).congr
       (fun z hz=>(Qh J h3 ψ j a0 hz).symm)).mul hφ_cd.continuous.continuousOn)
     rw [← integral_finsetSum W0 fun k _=>vv k]
     refine V1 (q2 J h3 j).measurableSet ?_
     rintro _ ⟨x,⟨h9,h4⟩,rfl⟩;dsimp only;rw [← Z7,← Complex.ofReal_sum,(J.f j).left_inv h4,vu x h9,Complex.ofReal_one,Lb]
    have hV:∀ k:Fin J.N,U7 (fun w =>
      (@dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
       (fun _=>((L9 (J.p0 k ((J.f j).iv w)) *
        ‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
        ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
         star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a))
       (fun _=>0)) * φ w) (q0 J W j) U6:=fun k=>by
     let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);have h8:D4 S_jk:=(J.f j).tI (h3.inter (J.f k).iO)
     have hG:U7 (fun z=>∑ a:Fin r,(((ih.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
       star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)) (q0 J W k) U6:=by
      have h1:=L2.integrable_inner (𝕜 := Y) (v.ofLp k) (ih.ofLp k)
      exact h1.congr (L0 fun z=>by
       dsimp only;rw [EuclideanSpace.inner_eq_star_dotProduct];rfl)
     have hT:U7 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
       ∑ a:Fin r,Q0 J h k z a*star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a))
       ((J.f k).tf '' (W∩(J.f j).source∩(J.f k).source)) U6:=by
      have vF:(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source)⊆q0 J W k :=
       W7 fun x hx=>⟨hx.1.1,hx.2⟩
      refine (hG.mono_set vF).congr (V4 vF ?_)
      filter_upwards [Q9 J W _ (qu J h3 h hk) k] with z h1
      dsimp only [ih,Q1] at h1 ⊢;rw [h1,Z6]
      refine Z5 rfl fun a _=>by simp only [WithLp.ofLp_toLp];ring
     have vm:U7 (fun w=>((‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
       ((L9 (J.p0 k ((J.f k).iv (q1 (J.f j) (J.f k) w))) : Y) *
        ∑ a:Fin r,Q0 J h k (q1 (J.f j) (J.f k) w) a *
         star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a)))
       S_jk U6:=by
      have him:q1 (J.f j) (J.f k) '' S_jk =
        (J.f k).tf '' (W∩(J.f j).source∩(J.f k).source):=by
       ext z;constructor
       · rintro ⟨_,⟨x,⟨⟨h9,h5⟩,h4⟩,rfl⟩,rfl⟩
         rw [q8 _ _ h4];exact ⟨x,⟨⟨h9,h4⟩,h5⟩,rfl⟩
       · rintro ⟨x,⟨⟨h9,h4⟩,h5⟩,rfl⟩
         exact ⟨(J.f j).tf x,⟨x,⟨⟨h9,h5⟩,h4⟩,rfl⟩,q8 _ _ h4⟩
      have vY:Set.InjOn (q1 (J.f j) (J.f k)) S_jk:=by rintro z1 ⟨x1,⟨⟨_,h05⟩,h0a⟩,rfl⟩ z2 ⟨x2,⟨⟨_,h01⟩,h07⟩,rfl⟩ hS;have h1:=q0i (J.f j) (J.f k) (q7 _ _ h0a h05);have h2:=q0i (J.f j) (J.f k) (q7 _ _ h07 h01);rw [← h1,hS,h2]
      have v8:∀ w∈S_jk,N3 Y (q1 (J.f j) (J.f k)) w:=by
       rintro _ ⟨x,⟨⟨_,h5⟩,h4⟩,rfl⟩
       exact (q3 _ _).differentiableAt
        ((Q5 _ _).mem_nhds (q7 _ _ h4 h5))
      rw [← him] at hT
      have vk:=(integrableOn_image_iff_integrableOn_abs_det_fderiv_smul U6 h8.measurableSet
       (fun w hw=>((v8 w hw).restrictScalars R0).hasFDerivAt.hasFDerivWithinAt) vY _).mp hT
      refine vk.congr_fun (fun w hw => ?_) h8.measurableSet
      dsimp only;rw [q09 (v8 w hw),Lu]
     have vd:∀ w∈q0 J W j,
       (@dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
        (fun _=>((L9 (J.p0 k ((J.f j).iv w)) *
         ‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
         ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
          star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a))
        (fun _=>0)) * φ w =
       S_jk.indicator (fun w=>((‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
        ((L9 (J.p0 k ((J.f k).iv (q1 (J.f j) (J.f k) w))) : Y) *
         ∑ a:Fin r,Q0 J h k (q1 (J.f j) (J.f k) w) a *
          star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a))) w:=by
      rintro _ ⟨x,⟨h9,h4⟩,rfl⟩
      by_cases h5:x∈(J.f k).source
      · have vD:(J.f j).tf x∈S_jk:=⟨x,⟨⟨h9,h5⟩,h4⟩,rfl⟩
        rw [W5 vD,(J.f j).left_inv h4,Kp h5,
         q8 (J.f j) (J.f k) h4,(J.f k).left_inv h5,Lt]
        have hD:∀ a:Fin r,Q0 J h k ((J.f k).tf x) a =
          E.g (J.i k) (J.i j) x a a0 * φ ((J.f j).tf x):=fun a=>by
         simp only [Q0,(J.f k).left_inv h5,h,Qg,
          Kp (⟨h4,J.sb k h5⟩ : x∈(J.f j).source∧x∈(A.ch (J.i k)).source),
          T1,Ke,U0,B6,Pi.single_apply,mul_ite,Lc,Ld,
          Finset.sum_ite_eq',Z9,ite_true]
        simp_rw [hD,Z6,Z7]
        refine Z5 rfl fun a _=>by ring
      · have vI:(J.f j).tf x∉S_jk:=by
         rintro ⟨y,⟨⟨_,va⟩,hn⟩,hS⟩
         have hxy:y=x:=by have:=Kw (J.f j).iv hS;rwa [(J.f j).left_inv hn,(J.f j).left_inv h4] at this
         exact h5 (hxy ▸ va)
        rw [W6 vI,(J.f j).left_inv h4,Kq h5,Le]
     exact (((M4 h8.measurableSet).mpr vm).integrableOn).congr_fun
      (fun w hw=>(vd w hw).symm) (q2 J h3 j).measurableSet
    have h09:Ka Y v ih=∫ w in q0 J W j,F_j j a0 w * φ w:=by
     rw [q07]
     have vf:∀ k:Fin J.N,
       ∫ z in q0 J W k,∑ a:Fin r,(((ih.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
        star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) =
       ∫ w in q0 J W j,(@dite _ ((J.f j).iv w∈(J.f k).source) (T7 _)
        (fun _=>((L9 (J.p0 k ((J.f j).iv w)) *
         ‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2:R0) : Y) *
         ∑ a:Fin r,E.g (J.i k) (J.i j) ((J.f j).iv w) a a0 *
          star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) w)).ofLp a))
        (fun _=>0)) * φ w:=fun k=>by
      have hr : ∫ z in q0 J W k,∑ a:Fin r,(((ih.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
        star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) =
        ∫ z in q0 J W k,(L9 (J.p0 k ((J.f k).iv z)) : Y) *
         ∑ a:Fin r,Q0 J h k z a*star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a):=by
       refine V3 ((Q9 J W _ (qu J h3 h hk) k).mono fun z h1 => ?_)
       dsimp only [ih,Q1] at h1 ⊢;rw [h1,Z6]
       refine Z5 rfl fun a _=>by simp only [WithLp.ofLp_toLp];ring
      rw [hr];let S1:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);let S2:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);have hp:S1⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have hq:S2⊆q0 J W j:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
      rw [qk (q2 J h3 k).measurableSet hp (by
       rintro _ ⟨x,⟨h9,h5⟩,rfl⟩ v0;have h4:x∉(J.f j).source:=fun h=>v0 ⟨x,⟨⟨h9,h⟩,h5⟩,rfl⟩;simp only [Q0,(J.f k).left_inv h5,h,Qg]
       rw [Kq (fun h':x∈(J.f j).source∧x∈(A.ch (J.i k)).source=>h4 h'.1)];simp)]
      let G_k:Y→ Y:=fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
       ∑ a:Fin r,Q0 J h k z a*star (((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)
      have hl:=qr (J.f j) (J.f k) h3 G_k;change ∫ z in S1,G_k z=_;rw [hl]
      symm
      rw [qk (q2 J h3 j).measurableSet hq (by
       rintro _ ⟨x,⟨h9,h4⟩,rfl⟩ v5;have h5:x∉(J.f k).source:=fun h=>v5 ⟨x,⟨⟨h9,h⟩,h4⟩,rfl⟩
       rw [(J.f j).left_inv h4,Kq h5,Le])]
      refine V1 ((J.f j).tI (h3.inter (J.f k).iO)).measurableSet ?_
      rintro _ ⟨x,⟨⟨h9,h5⟩,h4⟩,rfl⟩;dsimp only [G_k]
      rw [(J.f j).left_inv h4,Kp h5,q8 (J.f j) (J.f k) h4,
       (J.f k).left_inv h5,Lu,Lt]
      have hD:∀ a:Fin r,Q0 J h k ((J.f k).tf x) a =
        E.g (J.i k) (J.i j) x a a0 * φ ((J.f j).tf x):=fun a=>by
       simp only [Q0,(J.f k).left_inv h5,h,Qg,
        Kp (⟨h4,J.sb k h5⟩ : x∈(J.f j).source∧x∈(A.ch (J.i k)).source),
        T1,Ke,U0,B6,Pi.single_apply,mul_ite,Lc,Ld,
        Finset.sum_ite_eq',Z9,ite_true]
      simp_rw [hD,Z6,Z7]
      refine Z5 rfl fun a _=>by ring
     simp_rw [vf]
     rw [← integral_finsetSum W0 fun k _=>hV k]
     refine V1 (q2 J h3 j).measurableSet fun w _ => ?_
     dsimp only [F_j];rw [Z7]
    have vh:U7 (fun w=>q5 J (q4 h3 ψ) j w a0 * φ w) (q0 J W j) U6 :=
     qa (q2 J h3 j) hφ_supp.isCompact hφ_sub
      (((qh (q2 J h3 j) (Qi J h3 ψ j a0)).congr
       (fun z hz=>(Qh J h3 ψ j a0 hz).symm)).mul hφ_cd.continuous.continuousOn)
      (fun w _ hw=>by simp [B7 hw])
    have vC:U7 (fun w=>F_j j a0 w * φ w) (q0 J W j) U6 :=
     (integrable_finsetSum W0 fun k _=>hV k).congr
      (L0 fun w=>by dsimp only [F_j];rw [Z7])
    have ve:(fun w=>(q5 J (q4 h3 ψ) j w a0 - F_j j a0 w) * φ w) =
      fun w=>q5 J (q4 h3 ψ) j w a0 * φ w - F_j j a0 w * φ w:=by ext w;ring
    rw [ve,V7 vh vC,← vW,← h09,v2,Lf]
  exact hH.mono fun w hw=>sub_eq_zero.mp hw
 dsimp only;rw [q0d,q0d]
 have hR:∀ j:Fin J.N,∫ w in q0 J W j,
   ∑ a0:Fin r,‖(((S_ψ.ofLp j:Y→ M7 Y (Fin r)) w).ofLp a0)‖ ^ 2 ≤
   (J.N:R0)*∑ k:Fin J.N,M_jk j k *
    ∫ z in q0 J W k,∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2:=by
  intro j
  have vj:∀ᵐ w ∂(volume.restrict (q0 J W j)),
    ∀ a0:Fin r,q5 J (q4 h3 ψ) j w a0=F_j j a0 w:=ae_all_iff.mpr (v3 j)
  let ha:Fin J.N→ Y→ R0:=fun k w =>
   ((J.f j).tf '' (W∩(J.f k).source∩(J.f j).source)).indicator
    (fun u=>M_jk j k*(‖deriv (q1 (J.f j) (J.f k)) u‖ ^ 2 *
     ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r))
      (q1 (J.f j) (J.f k) u)).ofLp a)‖ ^ 2)) w
  have hj:∀ k:Fin J.N,U7 (ha k) (q0 J W j) U6 ∧
    ∫ w in q0 J W j,ha k w ≤
     M_jk j k*∫ z in q0 J W k,∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2:=fun k=>by
   let S_jk:=(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source);let S_kj:=(J.f k).tf '' (W∩(J.f j).source∩(J.f k).source);have h8:D4 S_jk:=(J.f j).tI (h3.inter (J.f k).iO);have v1:S_jk⊆q0 J W j:=W7 fun x hx=>⟨hx.1.1,hx.2⟩;have hb:S_kj⊆q0 J W k:=W7 fun x hx=>⟨hx.1.1,hx.2⟩
   have hi:U7 (fun z=>∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2)
     (q0 J W k) U6 :=
    ((M6 (Lp.memLp (v.ofLp k)).aestronglyMeasurable).mp (Lp.memLp (v.ofLp k))).congr
     (L0 fun z=>EuclideanSpace.norm_sq_eq _)
   have hI:=(qn (J.f j) (J.f k) h3 (hi.mono_set hb)).const_mul (M_jk j k)
   refine ⟨((M4 h8.measurableSet).mpr hI).integrableOn,?_⟩
   rw [show ∫ w in q0 J W j,ha k w=∫ w in S_jk,M_jk j k *
      (‖deriv (q1 (J.f j) (J.f k)) w‖ ^ 2 *
       ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r))
        (q1 (J.f j) (J.f k) w)).ofLp a)‖ ^ 2) from by
    dsimp only [ha];rw [setIntegral_indicator h8.measurableSet,Set.inter_eq_right.mpr v1]]
   rw [V8]
   have hl:=qr (J.f j) (J.f k) h3
    (fun z=>∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2)
   simp only [B6] at hl;rw [← hl]
   exact G6 (Zb hi
    (L0 fun _=>Z3 fun _ _=>G8 _) hb.eventuallyLE) (hM0 j k)
  have vp:U7 (fun w=>∑ a0:Fin r,‖(((S_ψ.ofLp j:Y→ M7 Y (Fin r)) w).ofLp a0)‖ ^ 2)
    (q0 J W j) U6 :=
   ((M6 (Lp.memLp (S_ψ.ofLp j)).aestronglyMeasurable).mp (Lp.memLp (S_ψ.ofLp j))).congr
    (L0 fun w=>EuclideanSpace.norm_sq_eq _)
  have hC:U7 (fun w=>(J.N:R0)*∑ k:Fin J.N,ha k w) (q0 J W j) U6 :=
   (integrable_finsetSum W0 fun k _=>(hj k).1).const_mul (J.N:R0)
  have vx:∀ᵐ w ∂(volume.restrict (q0 J W j)),
    ∑ a0:Fin r,‖(((S_ψ.ofLp j:Y→ M7 Y (Fin r)) w).ofLp a0)‖ ^ 2 ≤
     (J.N:R0)*∑ k:Fin J.N,ha k w:=by
   filter_upwards [v6 j,vj,V5 (q2 J h3 j).measurableSet] with w hSw hFw hwD
   rcases hwD with ⟨x,⟨h9,h4⟩,rfl⟩
   rw [hSw]
   have vg : ∑ a0:Fin r,‖((U4 2 fun a=>(L9 (J.p0 j ((J.f j).iv ((J.f j).tf x))) : Y) *
     star (q5 J (q4 h3 ψ) j ((J.f j).tf x) a)).ofLp a0)‖ ^ 2 =
     J.p0 j x*∑ a0:Fin r,‖F_j j a0 ((J.f j).tf x)‖ ^ 2:=by
    rw [Z6];refine Z5 rfl fun a0 _ => ?_
    simp only [WithLp.ofLp_toLp,(J.f j).left_inv h4,B1,L3,
     L8 (Ly _),norm_star,Lk,Z0 (J.pn j x),hFw a0]
   rw [vg]
   have vS:∀ a0:Fin r,‖F_j j a0 ((J.f j).tf x)‖ ^ 2 ≤
     (J.N:R0)*∑ k:Fin J.N,‖@dite _ (x∈(J.f k).source) (T7 _)
      (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
       ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
        star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
      (fun _=>0)‖ ^ 2:=fun a0=>by
    dsimp only [F_j];rw [(J.f j).left_inv h4]
    let hJ:Fin J.N→ Y:=fun k => @dite _ (x∈(J.f k).source) (T7 _)
      (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
       ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
        star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
      (fun _=>0)
    have h1 : ‖∑ k:Fin J.N,hJ k‖≤ ∑ k:Fin J.N,(1:R0)*‖hJ k‖ := by simp only [Lb];exact Kd _ _
    have h2:=(pow_le_pow_left₀ (B3 _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _);change ‖∑ k:Fin J.N,hJ k‖ ^ 2≤ (J.N:R0)*∑ k:Fin J.N,‖hJ k‖ ^ 2
    simpa [Finset.sum_const,Finset.card_univ,Fintype.card_fin] using h2
   calc J.p0 j x*∑ a0:Fin r,‖F_j j a0 ((J.f j).tf x)‖ ^ 2
       ≤ J.p0 j x*∑ a0:Fin r,(J.N:R0)*∑ k:Fin J.N,‖@dite _ (x∈(J.f k).source) (T7 _)
           (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
             ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
               star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
           (fun _=>0)‖ ^ 2 :=
         G6 (Z4 fun a0 _=>vS a0) (J.pn j x)
     _=(J.N:R0)*∑ k:Fin J.N,J.p0 j x*∑ a0:Fin r,‖@dite _ (x∈(J.f k).source) (T7 _)
           (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
             ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
               star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
           (fun _=>0)‖ ^ 2:=by
         rw [← Z6,Finset.sum_comm,← Kt,Ks (J.p0 j x),Kt,Z6]
     _≤ (J.N:R0)*∑ k:Fin J.N,ha k ((J.f j).tf x):=by
         refine G6 (Z4 fun k _ => ?_) (Nat.cast_nonneg _)
         by_cases hmem_cl:x∈(J.f j).cS (3 / 4)∧x∈(J.f k).cS (3 / 4)
         · have h5:=q6 (J.f k) (by norm_num) hmem_cl.2
           have vD:(J.f j).tf x∈(J.f j).tf '' (W∩(J.f k).source∩(J.f j).source) :=
             ⟨x,⟨⟨h9,h5⟩,h4⟩,rfl⟩
           dsimp only [ha];rw [W5 vD]
           have vn:∀ a0:Fin r,‖@dite _ (x∈(J.f k).source) (T7 _)
               (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
                 ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
                   star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
               (fun _=>0)‖ ^ 2 ≤
               J.p0 k x*(‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2) ^ 2 *
                 ((∑ a:Fin r,‖E.g (J.i k) (J.i j) x a a0‖ ^ 2) *
                   ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ ^ 2):=fun a0=>by
             rw [Kp h5,B1,L3,
               L8 (B4 (Ly _) (G8 _)),Lk,Lk,
               Z0 (J.pn k x)]
             refine G6 ?_ (B4 (J.pn k x) (G8 _))
             have h1 : ‖∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
                 star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ ≤
                 ∑ a:Fin r,‖E.g (J.i k) (J.i j) x a a0‖ *
                   ‖(((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ :=
               (Kd _ _).trans (Z4 fun a _=>by rw [B1,norm_star])
             exact (pow_le_pow_left₀ (B3 _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
           calc J.p0 j x*∑ a0:Fin r,_
               ≤ J.p0 j x*∑ a0:Fin r,J.p0 k x*(‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2) ^ 2 *
                   ((∑ a:Fin r,‖E.g (J.i k) (J.i j) x a a0‖ ^ 2) *
                     ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ ^ 2) :=
                 G6 (Z4 fun a0 _=>vn a0) (J.pn j x)
             _=((J.p0 j x*J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 *
                   ∑ a:Fin r,∑ a0:Fin r,‖E.g (J.i k) (J.i j) x a a0‖ ^ 2) *
                   (‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 *
                     ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ ^ 2):=by
                 rw [← Z6,← Z7,Finset.sum_comm (f:=fun a0 a=>‖E.g (J.i k) (J.i j) x a a0‖ ^ 2)];ring
             _≤ M_jk j k*(‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2 *
                   ∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a)‖ ^ 2) :=
                 G7 (hM_le j k x hmem_cl) (B4 (G8 _) (Z3 fun _ _=>G8 _))
         · have h0:J.p0 j x*∑ a0:Fin r,‖@dite _ (x∈(J.f k).source) (T7 _)
               (fun _=>((L9 (J.p0 k x)*‖deriv (q1 (J.f j) (J.f k)) ((J.f j).tf x)‖ ^ 2:R0) : Y) *
                 ∑ a:Fin r,E.g (J.i k) (J.i j) x a a0 *
                   star (((v.ofLp k:Y→ M7 Y (Fin r)) (q1 (J.f j) (J.f k) ((J.f j).tf x))).ofLp a))
               (fun _=>0)‖ ^ 2=0:=by
             by_cases hjcl:x∈(J.f j).cS (3 / 4)
             · have h02:x∉(J.f k).cS (3 / 4):=fun h=>hmem_cl ⟨hjcl,h⟩
               refine mul_eq_zero_of_right _ (W1 fun a0 _ => ?_)
               by_cases h5:x∈(J.f k).source
               · rw [Kp h5];simp [J.pz k x h02]
               · simp [Kq h5]
             · simp [J.pz j x hjcl]
           rw [h0]
           exact Set.indicator_nonneg (fun _ _=>B4 (hM0 j k)
             (B4 (G8 _) (Z3 fun _ _=>G8 _))) _
  calc ∫ w in q0 J W j,∑ a0:Fin r,‖(((S_ψ.ofLp j:Y→ M7 Y (Fin r)) w).ofLp a0)‖ ^ 2
      ≤ ∫ w in q0 J W j,(J.N:R0)*∑ k:Fin J.N,ha k w :=
        integral_mono_ae vp hC vx
    _=(J.N:R0)*∑ k:Fin J.N,∫ w in q0 J W j,ha k w:=by rw [V8,integral_finsetSum W0 fun k _=>(hj k).1]
    _≤ (J.N:R0)*∑ k:Fin J.N,M_jk j k *
          ∫ z in q0 J W k,∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2 :=
        G6 (Z4 fun k _=>(hj k).2) (Nat.cast_nonneg _)
 let B_k:Fin J.N→ R0:=fun k =>
  ∫ z in q0 J W k,∑ a:Fin r,‖(((v.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)‖ ^ 2
 have hP:∀ k,0≤ B_k k:=fun k=>M1 fun _=>Z3 fun _ _=>G8 _
 calc ∑ j:Fin J.N,∫ w in q0 J W j,∑ a0:Fin r,‖(((S_ψ.ofLp j:Y→ M7 Y (Fin r)) w).ofLp a0)‖ ^ 2
     ≤ ∑ j:Fin J.N,(J.N:R0)*∑ k:Fin J.N,M_jk j k*B_k k :=
       Z4 fun j _=>hR j
   _≤ ∑ j:Fin J.N,(J.N:R0)*∑ k:Fin J.N,M_jk j k*(∑ l:Fin J.N,B_k l) :=
       Z4 fun j _=>G6 (Z4 fun k _ =>
         G6 (Z8 (fun l _=>hP l) (Z9 k)) (hM0 j k)) (Nat.cast_nonneg _)
   _=((J.N:R0)*∑ j:Fin J.N,∑ k:Fin J.N,M_jk j k)*∑ l:Fin J.N,B_k l:=by simp_rw [← Z7,← Z6];rw [← Z7];ring
   _≤ C_M*∑ l:Fin J.N,B_k l :=
       G7 (by dsimp only [C_M];linarith) (Z3 fun l _=>hP l)
end RungeSection
end
end MO259966.RungeApprox
end S7
section S8
open MO259966.RiemannAtlas.DC
open Complex MeasureTheory Filter Topology Set Metric Finset Matrix
open scoped Manifold ContDiff InnerProductSpace
namespace MO259966.Malgrange
noncomputable section
open MO259966.DbarCalc MO259966.WeylMontel MO259966.WeylLemma MO259966.RiemannAtlas
open MO259966.L2Coercivity MO259966.DbarLocal MO259966.RungeApprox HC DC
section Helpers
variable {X : Type} [G1 X] [T2Space X] [G4 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
lemma q1j {c1 c2:DC X} {W:Set X} (h4:D4 W) {P:Y→ Prop}
  (hP:∀ᵐ w ∂(volume.restrict (c2.tf '' (W∩c2.source))),P w) :
  ∀ᵐ z ∂(volume.restrict (c1.tf '' (W∩c1.source))),
   c1.iv z∈c2.source→ P (c2.tf (c1.iv z)):=by
 let S12:=c1.tf '' (W∩c2.source∩c1.source);let S21:=c2.tf '' (W∩c1.source∩c2.source);have hb:D4 S12:=c1.tI (h4.inter c2.iO);have hf:D4 (c1.tf '' (W∩c1.source)):=c1.tI h4;have h3:S21⊆c2.tf '' (W∩c2.source):=image_mono fun _ h=>⟨h.1.1,h.2⟩;have hd:=V4 h3 hP;let φ:Y→ R0:=fun w => @ite R0 (P w) (T7 _) 0 1
 have h0:φ =ᵐ[volume.restrict S21] fun _=>(0:R0) :=
  hd.mono fun w hw=>by simp [φ,hw]
 have h5:U7 φ S21 U6:=integrableOn_zero.congr h0.symm;have h1:=qn c1 c2 h4 h5;have h8:=qr c1 c2 h4 φ;simp only [B6] at h8
 have ha : ∫ z in S12,‖deriv (q1 c1 c2) z‖ ^ 2 * φ (q1 c1 c2 z)=0:=by rw [← h8,V3 h0,Zc]
 have hg:∀ z,0≤ ‖deriv (q1 c1 c2) z‖ ^ 2 * φ (q1 c1 c2 z):=fun z =>
  B4 (G8 _) (by dsimp only [φ];split_ifs <;> norm_num)
 have h9:=(M5 hg h1).mp ha
 have h7:∀ᵐ z ∂U6,z∈S12→ P (q1 c1 c2 z):=by
  have h2:∀ᵐ z ∂(volume.restrict S12),‖deriv (q1 c1 c2) z‖ ^ 2 * φ (q1 c1 c2 z)=0:=h9;rw [ae_restrict_iff' hb.measurableSet] at h2
  filter_upwards [h2] with z hz hj
  rcases hj with ⟨x,⟨⟨_,hx₂⟩,hx₁⟩,rfl⟩
  have hi : ‖deriv (q1 c1 c2) (c1.tf x)‖ ^ 2≠0 :=
   Ze 2 (norm_ne_zero_iff.mpr (qp c1 c2 hx₁ hx₂))
  have he:=(mul_eq_zero.mp (hz ⟨x,⟨⟨‹_›,hx₂⟩,hx₁⟩,rfl⟩)).resolve_left hi
  by_contra hnot;simp [φ,hnot] at he
 rw [ae_restrict_iff' hf.measurableSet]
 filter_upwards [h7] with z hz hk hc
 rcases hk with ⟨x,⟨hh,h6⟩,rfl⟩
 rw [c1.left_inv h6] at hc ⊢
 simpa [q8 c1 c2 h6] using hz ⟨x,⟨⟨hh,hc⟩,h6⟩,rfl⟩
def q2m {E:HC A r} {W:Set X}
  (h:SS (qc (qc E)) W) : SS E W where
 val:=h.val
 smooth:=h.smooth
 compat i j x hxW hxi hxj:=by
  have hc:=h.compat i j x hxW hxi hxj
  rwa [q3a E i j hxi hxj] at hc
def qe {E:HC A r} {W₁ W₂ : Set X} (h0:W₁⊆W₂)
  (s:SS E W₂) : SS E W₁ where
 val:=s.val
 smooth i a:=(s.smooth i a).mono (image_mono (Kl _ h0))
 compat i j x hxW hxi hxj:=s.compat i j x (h0 hxW) hxi hxj
def q0m {E:HC A r} {W₁ W₂ : Set X} (h4:D4 W₁) (ha:W₁⊆W₂)
  (s:SS E W₁) (hs:Q2 E W₁ s) : SS E W₂ where
 val i x := @dite _ (x∈W₁) (T7 _) (fun _=>s.val i x) (fun _=>0)
 smooth i a:=by
  obtain ⟨K₀,h5,h9,h8⟩:=hs;rintro _ ⟨x,⟨hb,h1⟩,rfl⟩
  by_cases hxW1:x∈W₁
  · have hO:=(A.ch i).tI h4
    have h3:(fun w => @dite _ ((A.ch i).iv w∈W₁) (T7 _)
      (fun _=>s.val i ((A.ch i).iv w)) (fun _=>0) a) =ᶠ[𝓝 ((A.ch i).tf x)]
      fun w=>s.val i ((A.ch i).iv w) a:=by
     filter_upwards [hO.mem_nhds ⟨x,⟨hxW1,h1⟩,rfl⟩] with w hw
     rcases hw with ⟨y,⟨h0,h2⟩,rfl⟩
     rw [(A.ch i).left_inv h2,Kp h0]
    exact ((s.smooth i a).contDiffAt (hO.mem_nhds ⟨x,⟨hxW1,h1⟩,rfl⟩)).congr_of_eventuallyEq h3 |>.contDiffWithinAt
  · have hO:=(A.ch i).tI h5.isClosed.isOpen_compl
    have h6:x∉K₀ := fun h=>hxW1 (h9 h)
    have h3:(fun w => @dite _ ((A.ch i).iv w∈W₁) (T7 _)
      (fun _=>s.val i ((A.ch i).iv w)) (fun _=>0) a) =ᶠ[𝓝 ((A.ch i).tf x)] fun _=>0:=by
     filter_upwards [hO.mem_nhds ⟨x,⟨h6,h1⟩,rfl⟩] with w hw
     rcases hw with ⟨y,⟨h7,h2⟩,rfl⟩
     rw [(A.ch i).left_inv h2]
     by_cases h0:y∈W₁
     · rw [Kp h0];exact Kv (h8 i y h0 h2 h7) a
     · rw [Kq h0];rfl
    exact (contDiffAt_const.congr_of_eventuallyEq h3).contDiffWithinAt
 compat i j x _ h1 hxj:=by
  by_cases hxW1:x∈W₁
  · rw [Kp hxW1,Kp hxW1];exact s.compat i j x hxW1 h1 hxj
  · rw [Kq hxW1,Kq hxW1,Matrix.mulVec_zero]
lemma q2k {E:HC A r} {W₁ W₂ : Set X} (h1:D4 W₁)
  (h0:W₁⊆W₂) {s:SS E W₁} (hs:Q2 E W₁ s) :
  Q2 E W₂ (q0m h1 h0 s hs):=by
 obtain ⟨K₀,h2,h4,h3⟩:=hs
 refine ⟨K₀,h2,h4.trans h0,fun i x _ h6 h5 => ?_⟩
 dsimp only [q0m]
 by_cases hxW1:x∈W₁
 · rw [Kp hxW1];exact h3 i x hxW1 h6 h5
 · rw [Kq hxW1]
lemma q1c {H:Type*} [NormedAddCommGroup H] [InnerProductSpace Y H]
  [CompleteSpace H] (S:Submodule Y H) {x:H} (h:∀ μ∈Sᗮ,Ka Y μ x=0) :
  x∈S.topologicalClosure:=by
 have _:D7 (S.topologicalClosure:Set H):=S.isClosed_topologicalClosure;have _:CompleteSpace S.topologicalClosure:=IsClosed.completeSpace_coe;have _:=Submodule.HasOrthogonalProjection.ofCompleteSpace S.topologicalClosure;rw [← Submodule.orthogonal_orthogonal S.topologicalClosure,Submodule.mem_orthogonal];intro μ hμ
 exact h μ ((Submodule.mem_orthogonal S μ).mpr fun y hy =>
  (Submodule.mem_orthogonal S.topologicalClosure μ).mp hμ y (S.le_topologicalClosure hy))
lemma qf (c:DC X) {ρ:R0} (h0:ρ≤ 1) : c.sS ρ⊆c.source:=by intro x hx;refine ⟨hx.1,K7 ?_ hx.2⟩;nlinarith [c.hradius]
lemma Qw (c:DC X) {ρ:R0} {x:X}
  (hx:x∈c.cS ρ) : c.tf x∈K1 (0:Y) ρ := by
 rw [K3,D9,DC.tf,B2,L3,
  L8 c.hradius.le,Ll c.hradius]
 simpa [DC.cS,K3,B0] using hx.2
lemma q12 (c:DC X) {ρ:R0} {x:X}
  (hx:x∈c.sS ρ) : c.tf x∈K0 (0:Y) ρ := by
 rw [K2,D9,DC.tf,B2,L3,
  L8 c.hradius.le,Lm c.hradius]
 simpa [DC.sS,K2,B0] using hx.2
lemma q0a (c:DC X) {ρ:R0} (h0:ρ < 1) {w:Y}
  (hw:w∈K1 (0:Y) ρ) : c.iv w∈c.cS ρ := by
 have h3:w∈K0 (0:Y) 1:=K5 h0 hw;have h4:=c.mS h3
 refine ⟨h4.1,?_⟩
 have h1 : ‖w‖≤ ρ := by simpa [K3,D9] using hw
 have h2:c.base (c.iv w)=c.center+(c.radius:Y)*w:=by
  have hball:c.center+(c.radius:Y)*w∈K1 c.center c.radius:=by
   rw [K3,B0,add_sub_cancel_left,B1,L3,
    L8 c.hradius.le]
   nlinarith [c.hradius]
  exact c.base.right_inv (c.hball hball)
 rw [W2,K3,B0,h2,add_sub_cancel_left,B1,
  L3,L8 c.hradius.le]
 nlinarith [c.hradius]
lemma q2g (c:DC X) {ρ:R0} (h0:ρ≤ 1) {w:Y}
  (hw:w∈K0 (0:Y) ρ) : c.iv w∈c.sS ρ := by
 have h3:w∈K0 (0:Y) 1:=K7 h0 hw;have h4:=c.mS h3
 refine ⟨h4.1,?_⟩
 have h1 : ‖w‖ < ρ := by simpa [K2,D9] using hw
 have h2:c.base (c.iv w)=c.center+(c.radius:Y)*w:=by
  have hball:c.center+(c.radius:Y)*w∈K1 c.center c.radius:=by
   rw [K3,B0,add_sub_cancel_left,B1,L3,
    L8 c.hradius.le]
   nlinarith [c.hradius]
  exact c.base.right_inv (c.hball hball)
 rw [W2,K2,B0,h2,add_sub_cancel_left,B1,
  L3,L8 c.hradius.le]
 nlinarith [c.hradius]
lemma q3t (c:DC X) {ρ₁ ρ₂ : R0} (h:ρ₁≤ ρ₂) :
  c.cS ρ₁⊆c.cS ρ₂ := fun _ hx =>
 ⟨hx.1,K8 (G7 h c.hradius.le) hx.2⟩
lemma q3o (c:DC X) {ρ₁ ρ₂ : R0} (h:ρ₁≤ ρ₂) :
  c.sS ρ₁⊆c.sS ρ₂ := fun _ hx =>
 ⟨hx.1,K7 (G7 h c.hradius.le) hx.2⟩
lemma Qr (c:DC X) {ρ₁ ρ₂ : R0} (h:ρ₁≤ ρ₂) :
  c.sS ρ₁⊆c.cS ρ₂ := fun _ hx =>
 ⟨hx.1,K4 (K7 (G7 h c.hradius.le) hx.2)⟩
lemma q2h (c:DC X) {ρ:R0} (h3:0 < ρ) {x:X}
  (hx:x∈c.source) (h0:c.tf x=0) : x∈c.sS ρ := by
 refine ⟨hx.1,?_⟩
 have h2:c.base x=c.center:=by have h1:(c.base x - c.center) / (c.radius:Y)=0:=h0;have hr:(c.radius:Y)≠0:=Complex.ofReal_ne_zero.mpr c.hradius.ne';exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hr)
 rw [W2,h2];exact K9 (mul_pos h3 c.hradius)
lemma q1t {S:Set Y} {f : ℕ→ Y→ Y} {N₀ : ℕ}
  (h0:∀ k : ℕ,∀ z∈S,‖f (k+1) z - f k z‖ < (1 / 2:R0) ^ (N₀ + k)) :
  (∀ z∈S,Zm (fun k=>f k z) Zn (𝓝 (atTop.limUnder fun k=>f k z))) ∧
  TendstoUniformlyOn f (fun z=>atTop.limUnder fun k=>f k z) Zn S:=by
 have h4:∀ z∈S,CauchySeq (fun k=>f k z):=fun z hz =>
  cauchySeq_of_le_geometric (1 / 2) ((1 / 2:R0) ^ N₀) (by norm_num) fun k=>by rw [dist_comm,B0,← pow_add];exact (h0 k z hz).le
 have h1:∀ z∈S,Zm (fun k=>f k z) Zn (𝓝 (atTop.limUnder fun k=>f k z)) :=
  fun z hz=>tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h4 z hz))
 refine ⟨h1,?_⟩
 rw [Lz];intro δ hδ
 obtain ⟨K₀,h8⟩:=exists_pow_lt_of_lt_one (B5 hδ (by norm_num:(0:R0) < 2)) (by norm_num:(1 / 2:R0) < 1)
 filter_upwards [Za K₀] with k hk z hz
 have h2:∀ m : ℕ,dist (f (m+k) z) (f k z)≤ 2*(1 / 2:R0) ^ (N₀ + k) - 2*(1 / 2:R0) ^ (N₀ + k+m):=fun m=>by
  induction m with
  | zero=>simp
  | succ m ih =>
   have hs:dist (f (m+1+k) z) (f (m+k) z)≤ (1 / 2:R0) ^ (N₀ + k+m):=by
    rw [B0,show m+1+k=(m+k)+1 by omega,show N₀ + k+m=N₀ + (m+k) by omega]
    exact (h0 (m+k) z hz).le
   have h7:=dist_triangle (f (m+1+k) z) (f (m+k) z) (f k z)
   have h6:(1 / 2:R0) ^ (N₀ + k+(m+1))=(1 / 2:R0)*(1 / 2:R0) ^ (N₀ + k+m):=by rw [show N₀ + k+(m+1)=(N₀ + k+m)+1 by omega,pow_succ']
   linarith
 have h3:Zm (fun m=>dist (f (m+k) z) (f k z)) Zn (𝓝 (dist (atTop.limUnder fun n=>f n z) (f k z))) :=
  ((tendsto_add_atTop_iff_nat k).mpr (h1 z hz)).dist tendsto_const_nhds
 have h9:dist (atTop.limUnder fun n=>f n z) (f k z)≤ 2*(1 / 2:R0) ^ (N₀ + k) :=
  le_of_tendsto h3 (Eventually.of_forall fun m=>(h2 m).trans
   (by linarith [pow_nonneg (by norm_num:(0:R0)≤ 1 / 2) (N₀ + k+m)]))
 have h5:(1 / 2:R0) ^ (N₀ + k)≤ (1 / 2:R0) ^ K₀ :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
 linarith
lemma q0x {K:Set X} (J:FC A K)
  {E:HC A r} {W:Set X} (h1:D4 W)
  (h:SS E W) (ψ:SS (qc E) W)
  (h0:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J ψ k z a))
   2 (volume.restrict (q0 J W k))) :
  qj J W (Q1 J ψ h0) (q4 h1 (qs h)) =
   q01 J W (q4 h1 h) ψ := by
 unfold qj q01
 refine Z5 rfl fun k _ => ?_
 refine V3 ((Q9 J W _ h0 k).mono fun z hz => ?_)
 dsimp only [Q1] at hz ⊢;rw [hz]
 simp only [WithLp.ofLp_toLp,q5,ql,qd,q4,qs,
  Q0,U0,B6,Z6]
 refine Z5 rfl fun a _ => ?_
 have h3:(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   (L9 (J.p0 k ((J.f k).iv z)) : Y)=(J.p0 k ((J.f k).iv z) : Y):=by
  rw [← Lt,Real.mul_self_sqrt (J.pn k _)]
 have h2:star (deriv (Q3 J k) z)*deriv (Q3 J k) z =
   ((‖deriv (Q3 J k) z‖ ^ 2:R0) : Y):=by
  rw [Lv,Complex.conj_mul',Complex.ofReal_pow]
 linear_combination
  (ψ.val (J.i k) ((J.f k).iv z) a *
   dbar (fun w=>h.val (J.i k) ((A.ch (J.i k)).iv w) a)
    ((A.ch (J.i k)).tf ((J.f k).iv z))) *
   (((‖deriv (Q3 J k) z‖ ^ 2:R0) : Y)*h3 -
    (J.p0 k ((J.f k).iv z) : Y)*h2)
lemma q2i {K:Set X} (J:FC A K)
  {E:HC A r} {W:Set X} (h0:D4 W)
  (u:SS E W)
  (h1:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J u k z a))
   2 (volume.restrict (q0 J W k)))
  (ψ:SS (qc E) W) (h2:Q2 (qc E) W ψ) :
  Ka Y (Qv J W (Qp J W (fun k z a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J (q4 h0 ψ) k z a)
   (Q6 J h0 ψ h2))) (Q1 J u h1) =
   q4a J W u (q4 h0 ψ):=by
 rw [q07];unfold q4a
 refine Z5 rfl fun k _ => ?_
 have hS:∀ᵐ z ∂(volume.restrict (q0 J W k)),
   ((Qv J W (Qp J W (fun k z a =>
    (L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J (q4 h0 ψ) k z a)
    (Q6 J h0 ψ h2))).ofLp k:Y→ M7 Y (Fin r)) z =
   U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
    star (q5 J (q4 h0 ψ) k z a)):=by
  filter_upwards [Q9 J W _ _ k,Q9 J W _ (Q6 J h0 ψ h2) k]
   with z h4 h5
  dsimp only [Qv] at h4 ⊢;rw [h4,h5];ext a;simp [star_mul',Complex.conj_ofReal]
 refine V3 ?_
 filter_upwards [hS,Q9 J W _ h1 k] with z h7 h3
 dsimp only [Q1] at h3 ⊢;rw [h7,h3,Z6]
 refine Z5 rfl fun a _ => ?_
 have h6:(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   (L9 (J.p0 k ((J.f k).iv z)) : Y)=(J.p0 k ((J.f k).iv z) : Y):=by
  rw [← Lt,Real.mul_self_sqrt (J.pn k _)]
 rw [star_mul',star_star,Lv,Complex.conj_ofReal]
 linear_combination Q0 J u k z a*q5 J (q4 h0 ψ) k z a*h6
lemma q2v {K:Set X} (J:FC A K)
  {E:HC A r} {W W':Set X} (h4:D4 W) (h2:D4 W')
  (ha:B9 W⊆W') (hm:D3 (B9 W))
  (ψ:SS (qc E) W') (k:Fin J.N) :
  V0 (fun z=>U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h4 (qe (subset_closure.trans ha) ψ)) k z a))
   2 (volume.restrict (q0 J W k)):=by
 let Kx:=B9 W∩(J.f k).cS (3 / 4)
 have hh:D3 Kx:=hm.inter_right ((J.f k).iCs (by norm_num)).isClosed
 have he:Kx⊆W'∩(J.f k).source:=fun _ h =>
  ⟨ha h.1,q6 _ (by norm_num) h.2⟩
 let Kc:=(J.f k).tf '' Kx
 have hj:D3 Kc :=
  hh.image_of_continuousOn ((J.f k).continuousOn_toFun.mono (he.trans inter_subset_right))
 have h3:W⊆W':=subset_closure.trans ha
 have hk:M8 (fun z=>J.p0 k ((J.f k).iv z)) (q0 J W' k) :=
  (J.pS k).continuous.continuousOn.congr (by
   rintro _ ⟨x,⟨_,h6⟩,rfl⟩;simp [qz,(J.f k).tB h6])
 have hi:∀ a:Fin r,M8 (fun z=>q5 J (q4 h2 ψ) k z a) (q0 J W' k):=fun a =>
  (qh (q2 J h2 k) (Qi J h2 ψ k a)).congr
   (fun z hz=>(Qh J h2 ψ k a hz).symm)
 have h5:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h2 ψ) k z a) (q0 J W' k):=fun a =>
  (Complex.continuous_ofReal.continuousOn.comp
   (Real.continuous_sqrt.continuousOn.comp hk (mapsTo_univ _ _)) (mapsTo_univ _ _)).mul (hi a)
 have hd:∀ a:Fin r,∀ z∈q0 J W k,
   q5 J (q4 h4 (qe h3 ψ)) k z a =
   q5 J (q4 h2 ψ) k z a:=by
  rintro a _ ⟨x,⟨hg,h6⟩,rfl⟩;simp only [q5,q4,qe]
 have hb:q0 J W k⊆q0 J W' k:=image_mono (Kl _ h3)
 have h7:∀ a:Fin r,M8 (fun z=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
   q5 J (q4 h4 (qe h3 ψ)) k z a) (q0 J W k):=fun a =>
  ((h5 a).mono hb).congr fun z hz=>by rw [hd a z hz]
 refine Ql (fun a=>(h7 a).aestronglyMeasurable (q2 J h4 k).measurableSet) ?_
 have hn:∃ M:R0,0≤ M∧∀ z∈Kc,∑ a:Fin r,
   ‖(L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J (q4 h2 ψ) k z a‖ ^ 2≤ M:=by
  by_cases hne:Kc.Nonempty
  · obtain ⟨z0,_,hl⟩:=hj.exists_isMaxOn hne
     ((N0 W0 fun a _=>((h5 a).norm).pow 2).mono (image_mono he))
    exact ⟨max 0 (∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv z0)) : Y) *
     q5 J (q4 h2 ψ) k z0 a‖ ^ 2),Km _ _,fun z hz=>(hl hz).trans (Ko _ _)⟩
  · exact ⟨0,Zf,fun z hz=>(hne ⟨z,hz⟩).elim⟩
 obtain ⟨M,ho,hM⟩:=hn;have h9:U6 (K0 (0:Y) 1) < ⊤ := measure_ball_lt_top
 have h8:q0 J W k⊆K0 (0:Y) 1:=by rintro _ ⟨x,⟨_,h6⟩,rfl⟩;exact (J.f k).tB h6
 have hc:U6 (q0 J W k) < ⊤ := (measure_mono h8).trans_lt h9
 have _:IsFiniteMeasure (volume.restrict (q0 J W k)):=⟨by rw [Measure.restrict_apply_univ];exact hc⟩
 refine (integrableOn_const (C:=M)).mono'
  ((N0 W0 fun a _=>((h7 a).norm).pow 2).aestronglyMeasurable
   (q2 J h4 k).measurableSet) ?_
 filter_upwards [V5 (q2 J h4 k).measurableSet] with z hz
 rw [L8 (Z3 fun _ _=>G8 _)]
 rcases hz with ⟨x,⟨hg,h6⟩,rfl⟩
 by_cases hxcl:x∈(J.f k).cS (3 / 4)
 · have hf:(J.f k).tf x∈Kc:=⟨x,⟨Kg hg,hxcl⟩,rfl⟩
   have h1:=hM _ hf
   simpa only [hd _ _ ⟨x,⟨hg,h6⟩,rfl⟩] using h1
 · have h0 : ∑ a:Fin r,‖(L9 (J.p0 k ((J.f k).iv ((J.f k).tf x))) : Y) *
     q5 J (q4 h4 (qe h3 ψ)) k ((J.f k).tf x) a‖ ^ 2=0:=by
    simp [(J.f k).left_inv h6,J.pz k x hxcl]
   linarith
lemma q18 {K:Set X} (J:FC A K)
  {E:HC A r} {W:Set X} (v:qi J W r) (η:F0 (qc E) W)
  (h0:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J η k z a))
   2 (volume.restrict (q0 J W k))) :
  qj J W v η = Ka Y (Qv J W (Qp J W
   (fun k z a=>(L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J η k z a) h0)) v:=by
 rw [q07];unfold qj
 refine Z5 rfl fun k _ => ?_
 have hS:∀ᵐ z ∂(volume.restrict (q0 J W k)),
   ((Qv J W (Qp J W (fun k z a =>
    (L9 (J.p0 k ((J.f k).iv z)) : Y)*q5 J η k z a) h0)).ofLp k :
    Y→ M7 Y (Fin r)) z =
   U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
    star (q5 J η k z a)):=by
  filter_upwards [Q9 J W _ _ k,Q9 J W _ h0 k] with z h1 h2
  dsimp only [Qv] at h1 ⊢;rw [h1,h2];ext a;simp [star_mul',Complex.conj_ofReal]
 refine V3 (hS.mono fun z hz => ?_)
 dsimp only;rw [hz,Z6]
 refine Z5 rfl fun a _ => ?_
 rw [star_mul',star_star,Lv,Complex.conj_ofReal];ring
lemma q2b {K:Set X} (J:FC A K) :
  ∃ c_min:R0,0 < c_min∧∀(k:Fin J.N) (z:Y),z∈K1 (0:Y) (3 / 4) →
   c_min≤ ‖deriv (Q3 J k) z‖ ^ 2:=by
 have h1:∀ k:Fin J.N,∃ c:R0,0 < c∧∀ z∈K1 (0:Y) (3 / 4),
   c≤ ‖deriv (Q3 J k) z‖ ^ 2:=fun k=>by
  have h0:M8 (fun z=>‖deriv (Q3 J k) z‖ ^ 2) (K1 (0:Y) (3 / 4)) :=
   (((((qm J k).analyticOnNhd K6).deriv).continuousOn.mono
    (K5 (by norm_num))).norm).pow 2
  obtain ⟨z0,h6,h3⟩:=(D0 (0:Y) (3 / 4)).exists_isMinOn
   ⟨0,Metric.mem_closedBall_self (by norm_num)⟩ h0
  have h2:0 < ‖deriv (Q3 J k) z0‖ ^ 2 :=
   Zh (norm_pos_iff.mpr (q0r J k (K5 (by norm_num) h6)))
  exact ⟨‖deriv (Q3 J k) z0‖ ^ 2,h2,fun z hz=>h3 hz⟩
 choose c_k hc_pos hc_le using h1
 by_cases hN:J.N=0
 · exact ⟨1,one_pos,fun k=>(Nat.not_lt_zero k.1 (hN ▸ k.2)).elim⟩
 · have h5:(W0:Finset (Fin J.N)).Nonempty :=
    ⟨⟨0,Nat.pos_of_ne_zero hN⟩,Z9 _⟩
   obtain ⟨k0,_,h4⟩:=Finset.exists_min_image W0 c_k h5;exact ⟨c_k k0,hc_pos k0,fun k z hz=>(h4 k (Z9 k)).trans (hc_le k z hz)⟩
end Helpers
section RungeSection
variable {X : Type} [G1 X] [T2Space X] [G3 X]
variable [G4 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
theorem q3i (hnc : ¬ D3 (W8:Set X))
  (E:HC A r) (ex:RE X) (n : ℕ)
  (J:FC A (B9 (interior (ex.K (n+4)))))
  (f:HS E (interior (ex.K (n+2)))) {ε:R0} (hε:0 < ε) :
  let U:=interior (ex.K (n+1));let V_f:=interior (ex.K (n+2));let W:=interior (ex.K (n+3))
  let hr:B9 U⊆V_f:=(closure_minimal interior_subset (ex.compact (n+1)).isClosed).trans
   (ex.subset_interior_succ (n+1))
  let hL:B9 U⊆W:=hr.trans
   (interior_subset.trans (ex.subset_interior_succ (n+2)))
  let hG:D3 (B9 U) :=
   (ex.compact (n+1)).of_isClosed_subset Kh (closure_minimal interior_subset (ex.compact (n+1)).isClosed)
  ∃ g:HS E W,
   ‖Q1 J (qe (subset_closure.trans hL) (g.toSmooth D5))
     (q08 J D5 D5 hL hG (g.toSmooth D5)) -
    Q1 J (qe (subset_closure.trans hr) (f.toSmooth D5))
     (q08 J D5 D5 hr hG (f.toSmooth D5))‖ < ε := by
 intro U V_f W hr hL hG;let K₁ := ex.K (n+1);let W':=interior (ex.K (n+4));have v8:D4 U:=D5;have hB:D4 V_f:=D5;have h4:D4 W:=D5;have vr:D4 W':=D5;have hk:D4 (W' \ K₁):=vr.sdiff (ex.compact (n+1)).isClosed;have vi:B9 W⊆ex.K (n+3):=closure_minimal interior_subset (ex.compact (n+3)).isClosed;have hQ:B9 W⊆W':=vi.trans (ex.subset_interior_succ (n+3));have hX:D3 (B9 W):=(ex.compact (n+3)).of_isClosed_subset Kh vi
 have ht:U⊆W:=subset_closure.trans hL;have hT:W⊆W':=subset_closure.trans hQ;have h0z:V_f⊆W:=interior_subset.trans (ex.subset_interior_succ (n+2));let Jw:FC A (B9 W):=q4f J (closure_mono hT);let Jk:FC A (B9 (W' \ K₁)):=q4f J (closure_mono Set.sdiff_subset)
 let hD:HS E W→ qi J U r:=fun g =>
  Q1 J (qe ht (g.toSmooth h4))
   (q08 J v8 h4 hL hG (g.toSmooth h4))
 let vg:qi J U r :=
  Q1 J (qe (subset_closure.trans hr) (f.toSmooth hB))
   (q08 J v8 hB hr hG (f.toSmooth hB))
 let A2_U:Submodule Y (qi J U r):=Submodule.span Y (Set.range hD)
 have h0k:vg∈A2_U.topologicalClosure:=by
  refine q1c A2_U fun μ hμ => ?_
  have vK:∀ g:HS E W,Ka Y μ (hD g)=0:=fun g =>
   ((Submodule.mem_orthogonal A2_U μ).mp hμ (hD g) (Submodule.subset_span ⟨g,rfl⟩)) |> fun h=>by rw [← inner_conj_symm,h,Zl]
  have _:=q2z E h4 Jw;let π := (Qd E h4 Jw).starProjection;let vw:qi Jw U r := μ;let hJ:qi Jw W r:=q0g Jw v8 ht vw;let h7:qi Jw W r := π hJ
  let S_of:∀(ψ:SS (qc E) W),Q2 (qc E) W ψ→ qi Jw W r :=
   fun ψ he=>Qv Jw W (Qp Jw W
    (fun k z a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y)*q5 Jw (q4 h4 ψ) k z a)
    (Q6 Jw h4 ψ he))
  have h0x:∀(ψ₁ ψ₂ : SS (qc E) W) h₁ h₂,
    S_of (q1s ψ₁ ψ₂) (Qf h₁ h₂)=S_of ψ₁ h₁ + S_of ψ₂ h₂ := fun ψ₁ ψ₂ h₁ h₂ => by
   ext k:1;rw [Lp.ext_iff]
   have hF:∀(ψ:SS (qc E) W) he,∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
     ((S_of ψ he).ofLp k:Y→ M7 Y (Fin r)) z =
     U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
      star (q5 Jw (q4 h4 ψ) k z a)):=fun ψ he=>by
    filter_upwards [Q9 Jw W _ _ k,Q9 Jw W _ (Q6 Jw h4 ψ he) k]
     with z hi hu
    dsimp only [S_of,Qv] at hi ⊢;rw [hi,hu];ext a;simp [star_mul',Complex.conj_ofReal]
   filter_upwards [hF _ (Qf h₁ h₂),hF ψ₁ h₁,hF ψ₂ h₂,
    Lp.coeFn_add ((S_of ψ₁ h₁).ofLp k) ((S_of ψ₂ h₂).ofLp k),
    V5 (q2 Jw h4 k).measurableSet] with z hz ha hb vC hI
   rcases hI with ⟨x,⟨hp,h8⟩,rfl⟩
   rw [PiLp.add_apply,vC,U1,hz,ha,hb];ext a
   simp only [PiLp.add_apply,q5,U0,B6,
    (Jw.f k).left_inv h8,q43 h4 ψ₁ ψ₂ (Jw.i k) hp (Jw.sb k h8),
    U1,mul_add,star_add]
  have h0n:∀(ψ₁ ψ₂ : SS (qc E) W) h₁ h₂,
    S_of (q00 ψ₁ ψ₂) (Qk h₁ h₂)=S_of ψ₁ h₁ - S_of ψ₂ h₂ := fun ψ₁ ψ₂ h₁ h₂ => by
   ext k:1;rw [Lp.ext_iff]
   have hF:∀(ψ:SS (qc E) W) he,∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
     ((S_of ψ he).ofLp k:Y→ M7 Y (Fin r)) z =
     U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
      star (q5 Jw (q4 h4 ψ) k z a)):=fun ψ he=>by
    filter_upwards [Q9 Jw W _ _ k,Q9 Jw W _ (Q6 Jw h4 ψ he) k]
     with z hi hu
    dsimp only [S_of,Qv] at hi ⊢;rw [hi,hu];ext a;simp [star_mul',Complex.conj_ofReal]
   filter_upwards [hF _ (Qk h₁ h₂),hF ψ₁ h₁,hF ψ₂ h₂,
    Lp.coeFn_sub ((S_of ψ₁ h₁).ofLp k) ((S_of ψ₂ h₂).ofLp k),
    V5 (q2 Jw h4 k).measurableSet] with z hz ha hb vN hI
   rcases hI with ⟨x,⟨hp,h8⟩,rfl⟩
   rw [PiLp.sub_apply,vN,U2,hz,ha,hb];ext a
   simp only [PiLp.sub_apply,q5,U0,B6,
    (Jw.f k).left_inv h8,q25 h4 ψ₁ ψ₂ (Jw.i k) hp (Jw.sb k h8),
    U2,mul_sub,star_sub]
  have h0d:∀(c:Y) (ψ:SS (qc E) W) he,
    S_of (Qs (star c) ψ) (qt he (star c))=c•S_of ψ he:=fun c ψ he=>by
   ext k:1;rw [Lp.ext_iff]
   have hF:∀(ψ':SS (qc E) W) hψ',∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
     ((S_of ψ' hψ').ofLp k:Y→ M7 Y (Fin r)) z =
     U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
      star (q5 Jw (q4 h4 ψ') k z a)):=fun ψ' hψ'=>by
    filter_upwards [Q9 Jw W _ _ k,Q9 Jw W _ (Q6 Jw h4 ψ' hψ') k]
     with z hi hu
    dsimp only [S_of,Qv] at hi ⊢;rw [hi,hu];ext a;simp [star_mul',Complex.conj_ofReal]
   filter_upwards [hF _ (qt he (star c)),hF ψ he,
    Lp.coeFn_smul c ((S_of ψ he).ofLp k),
    V5 (q2 Jw h4 k).measurableSet] with z hz ha hsm hI
   rcases hI with ⟨x,⟨hp,h8⟩,rfl⟩
   rw [PiLp.smul_apply,hsm,U0,hz,ha];ext a
   simp only [PiLp.smul_apply,B6,q5,U0,
    (Jw.f k).left_inv h8,q31 h4 (star c) ψ (Jw.i k) hp (Jw.sb k h8),
    star_mul',star_star];ring
  have h04:S_of (q1m (qc E) W) (q06 (qc E) W)=0:=by
   ext k:1;rw [Lp.ext_iff]
   filter_upwards [Q9 Jw W _ _ k,
    Q9 Jw W _ (Q6 Jw h4 (q1m (qc E) W) (q06 (qc E) W)) k,
    Lp.coeFn_zero (M7 Y (Fin r)) 2 (volume.restrict (q0 Jw W k))] with z h1 h2 h0
   dsimp only [S_of,Qv] at h1 ⊢;rw [PiLp.zero_apply,h0,h1,h2];ext a;simp [q5,q4,q1m,Qn]
  let R_sub:Submodule Y (qi Jw W r) :=
   { carrier:={ w | ∃(ψ:SS (qc E) W) (he:Q2 (qc E) W ψ),w = π (S_of ψ he) }
     zero_mem':=⟨q1m (qc E) W,q06 _ _,by rw [h04,Zl]⟩
     add_mem':=by rintro _ _ ⟨ψ₁,h₁,rfl⟩ ⟨ψ₂,h₂,rfl⟩;exact ⟨q1s ψ₁ ψ₂,Qf h₁ h₂,by rw [h0x ψ₁ ψ₂ h₁ h₂,Zj]⟩
     smul_mem':=by rintro c _ ⟨ψ,he,rfl⟩;exact ⟨Qs (star c) ψ,qt he _,by rw [h0d c ψ he,Zk]⟩ }
  have h0c:h7∈R_sub.topologicalClosure:=by
   refine q1c R_sub fun v hv => ?_
   let v1 := π v;have vk:v1∈Qd E h4 Jw:=Submodule.starProjection_apply_mem _ v;have vP:v - v1∈(Qd E h4 Jw)ᗮ := Submodule.sub_starProjection_mem_orthogonal v;have vJ:h7∈Qd E h4 Jw:=Submodule.starProjection_apply_mem _ hJ
   have h0p:Ka Y v h7=Ka Y v1 h7:=by
    have h2:=(Submodule.mem_orthogonal (Qd E h4 Jw) (v - v1)).mp vP h7 vJ
    have h2':Ka Y (v - v1) h7=0:=by rw [← inner_conj_symm,h2,Zl]
    rw [inner_sub_left,sub_eq_zero] at h2';exact h2'
   rw [h0p]
   have vF:∀ ψ:SS (qc E) W,Q2 (qc E) W ψ →
     qj Jw W v1 (q4 h4 ψ)=0:=fun ψ he=>by
    rw [q18 Jw v1 (q4 h4 ψ) (Q6 Jw h4 ψ he)];have h0:=(Submodule.mem_orthogonal R_sub v).mp hv (π (S_of ψ he)) ⟨ψ,he,rfl⟩;change Ka Y (π (S_of ψ he)) v=0 at h0;rw [Submodule.inner_starProjection_left_eq_right] at h0;exact h0
   obtain ⟨g,h1e⟩:=q40 E h4 Jw v1 vk vF
   have vG:Qb Jw ht v1=(hD g:qi Jw U r):=by
    ext k:1;rw [Lp.ext_iff];have ho:q0 Jw U k⊆q0 Jw W k:=image_mono (Kl _ ht)
    have hy:∀ᵐ z ∂(volume.restrict (q0 Jw U k)),
      ((Qb Jw ht v1).ofLp k:Y→ M7 Y (Fin r)) z =
      ((v1.ofLp k:Y→ M7 Y (Fin r)) z):=by
     dsimp only [Qb];exact MemLp.coeFn_toLp _
    have vo:∀ᵐ z ∂(volume.restrict (q0 Jw U k)),
      (((hD g:qi Jw U r).ofLp k:Y→ M7 Y (Fin r)) z) =
      U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
       Q0 Jw (qe ht (g.toSmooth h4)) k z a):=by
     dsimp only [hD,Q1,Qp];exact MemLp.coeFn_toLp _
    filter_upwards [hy,V4 ho (h1e k),vo]
     with z hi hu hz3
    exact hi.trans (hu.trans hz3.symm)
   have h0f:Ka Y h7 v1=0:=by
    dsimp only [h7]
    rw [Submodule.inner_starProjection_left_eq_right,
     (Submodule.starProjection_eq_self_iff).mpr vk]
    dsimp only [hJ];rw [q15 Jw v8 h4 ht vw v1,vG];exact vK g
   rw [← inner_conj_symm,h0f,Zl]
  have h0a:∀ m : ℕ,∃(ψ:SS (qc E) W) (he:Q2 (qc E) W ψ),
    ‖π (S_of ψ he) - h7‖ < (1:R0) / ((m:R0)+1):=fun m=>by
   obtain ⟨w,hwR,vq⟩:=Metric.mem_closure_iff.mp h0c ((1:R0) / ((m:R0)+1)) (by positivity)
   rcases hwR with ⟨ψ,he,rfl⟩
   exact ⟨ψ,he,by rwa [dist_comm,B0] at vq⟩
  choose ψ_m hψ_m hψ_conv using h0a
  have hK:Zm (fun m => π (S_of (ψ_m m) (hψ_m m))) Zn (𝓝 h7):=by
   rw [Metric.tendsto_atTop];intro δ hδ;obtain ⟨M,hM⟩:=exists_nat_gt (1 / δ)
   refine ⟨M,fun m hm => ?_⟩
   rw [B0]
   have hm1:(1:R0) / ((m:R0)+1) < δ := by
    have h1y:(0:R0) < (m:R0)+1:=by positivity
    rw [Lm h1y]
    have h1:1 / δ < (m:R0)+1:=hM.trans_le (by exact_mod_cast (Nat.le_succ_of_le hm))
    rwa [Lm hδ,Ks] at h1
   exact (hψ_conv m).trans hm1
  let hq : ℕ→ qi Jw W r:=fun m =>
   Q1 Jw (ψ_m m) (qu Jw h4 (ψ_m m) (hψ_m m))
  obtain ⟨C_coerc,vj,hCc⟩:=q2u hnc (qc E) h4 hX Jw;obtain ⟨C_M,h26,hCM⟩:=q3c E h4 Jw;obtain ⟨c_min,hs,vS⟩:=q2b Jw
  have h0b:∀ m l : ℕ,‖hq m - hq l‖ ^ 2 ≤
    (C_coerc*c_min⁻¹ * C_M)*‖π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l))‖ ^ 2:=fun m l=>by
   let h5:=q00 (ψ_m m) (ψ_m l);have hg:Q2 (qc E) W h5:=Qk (hψ_m m) (hψ_m l)
   have h0y:hq m - hq l=Q1 Jw h5 (qu Jw h4 h5 hg):=by
    ext k:1;rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_sub ((hq m).ofLp k) ((hq l).ofLp k),
     Q9 Jw W _ (qu Jw h4 (ψ_m m) (hψ_m m)) k,
     Q9 Jw W _ (qu Jw h4 (ψ_m l) (hψ_m l)) k,
     Q9 Jw W _ (qu Jw h4 h5 hg) k] with z vN hm hl hd
    rw [PiLp.sub_apply,vN,U2];dsimp only [hq,Q1] at hm hl hd ⊢;rw [hm,hl,hd];ext a;simp [Q0,h5,q00,mul_sub]
   have h0g : ‖hq m - hq l‖ ^ 2=q0f Jw W h5:=by
    rw [h0y,q0d];unfold q0f
    refine Z5 rfl fun k _ => ?_
    refine V3 ((Q9 Jw W _ (qu Jw h4 h5 hg) k).mono fun z hz => ?_)
    dsimp only [Q1] at hz ⊢;rw [hz,Z6]
    refine Z5 rfl fun a _ => ?_
    simp only [B1,L3,
     L8 (Ly _),Lk,Z0 (Jw.pn k _)]
   have vE:q02 Jw h4 h5≤ c_min⁻¹ * ‖S_of h5 hg‖ ^ 2:=by
    rw [q0d];unfold q02;rw [Z6]
    refine Z4 fun k _ => ?_
    have vT:∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
      ∑ a:Fin r,‖(((S_of h5 hg).ofLp k:Y→ M7 Y (Fin r)) z).ofLp a‖ ^ 2 =
      Jw.p0 k ((Jw.f k).iv z)*∑ a:Fin r,‖q5 Jw (q4 h4 h5) k z a‖ ^ 2:=by
     filter_upwards [Q9 Jw W _ _ k,Q9 Jw W _ (Q6 Jw h4 h5 hg) k]
      with z hi hu
     dsimp only [S_of,Qv] at hi ⊢;rw [hi,hu,Z6]
     refine Z5 rfl fun a _ => ?_
     simp only [norm_star,B1,L3,
      L8 (Ly _),Lk,Z0 (Jw.pn k _)]
    have vu:U7 (fun z=>∑ a:Fin r,‖(((S_of h5 hg).ofLp k:Y→ M7 Y (Fin r)) z).ofLp a‖ ^ 2)
      (q0 Jw W k) U6:=by
     have hlp:=Lp.memLp ((S_of h5 hg).ofLp k)
     exact ((M6 hlp.aestronglyMeasurable).mp hlp).congr
      (L0 fun z=>EuclideanSpace.norm_sq_eq _)
    have h03:U7 (fun z=>Jw.p0 k ((Jw.f k).iv z) *
      ∑ a:Fin r,‖ql Jw (q4 h4 h5) k z a‖ ^ 2) (q0 Jw W k) U6:=by
     have hcm:U7 (fun z=>c_min⁻¹ * ∑ a:Fin r,
       ‖(((S_of h5 hg).ofLp k:Y→ M7 Y (Fin r)) z).ofLp a‖ ^ 2) (q0 Jw W k) U6 :=
      vu.const_mul c_min⁻¹
     have h1b:U9 (fun z=>Jw.p0 k ((Jw.f k).iv z) *
       ∑ a:Fin r,‖ql Jw (q4 h4 h5) k z a‖ ^ 2) (volume.restrict (q0 Jw W k)):=by
      have h1o:M8 (fun z=>Jw.p0 k ((Jw.f k).iv z)) (q0 Jw W k) :=
       (Jw.pS k).continuous.continuousOn.congr (by
        rintro _ ⟨x,⟨_,h8⟩,rfl⟩;simp [qz,(Jw.f k).tB h8])
      have h1f:∀ a:Fin r,M8 (fun z=>ql Jw (q4 h4 h5) k z a) (q0 Jw W k):=fun a =>
       (qh (q2 Jw h4 k) (Qa Jw h4 h5 k a)).congr
        (fun z hz=>(Qt Jw h4 h5 k a hz).symm)
      exact (h1o.mul (N0 W0 fun a _=>((h1f a).norm).pow 2)).aestronglyMeasurable
       (q2 Jw h4 k).measurableSet
     refine hcm.mono' h1b ?_
     filter_upwards [vT,V5 (q2 Jw h4 k).measurableSet] with z hz hI
     rw [L8 (B4 (Jw.pn k _) (Z3 fun _ _=>G8 _)),hz]
     rcases hI with ⟨x,⟨_,h8⟩,rfl⟩
     by_cases hxcl:x∈(Jw.f k).cS (3 / 4)
     · have hcb:(Jw.f k).tf x∈K1 (0:Y) (3 / 4) :=
        Qw (Jw.f k) hxcl
       have hlo:=vS k _ hcb
       have vH : ∑ a:Fin r,‖q5 Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2 =
         ‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
          ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2:=by
        rw [Z6];refine Z5 rfl fun a _ => ?_
        simp only [q5,ql,U0,B6,B1,L3,
         L8 (G8 _),norm_star,Lk];ring
       have h1:c_min*(Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2) ≤
         Jw.p0 k x*∑ a:Fin r,‖q5 Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2:=by
        rw [vH]
        have vn:0≤ ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2 :=
         Z3 fun _ _=>G8 _
        calc c_min*(Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2)
            ≤ ‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
                (Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2) :=
              G7 hlo (B4 (Jw.pn k x) vn)
          _=Jw.p0 k x*(‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
                ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2):=by ring
       rw [(Jw.f k).left_inv h8];have h2:=G6 h1 (inv_nonneg.mpr hs.le)
       rwa [← Kt,Zi hs.ne',Lb] at h2
     · simp [(Jw.f k).left_inv h8,Jw.pz k x hxcl]
    rw [← V8]
    refine integral_mono_ae h03 (vu.const_mul c_min⁻¹) ?_
    filter_upwards [vT,V5 (q2 Jw h4 k).measurableSet] with z hz hI
    rw [hz]
    rcases hI with ⟨x,⟨_,h8⟩,rfl⟩
    by_cases hxcl:x∈(Jw.f k).cS (3 / 4)
    · have hcb:(Jw.f k).tf x∈K1 (0:Y) (3 / 4) :=
       Qw (Jw.f k) hxcl
      have hlo:=vS k _ hcb
      have vH : ∑ a:Fin r,‖q5 Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2 =
        ‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
         ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2:=by
       rw [Z6];refine Z5 rfl fun a _ => ?_
       simp only [q5,ql,U0,B6,B1,L3,
        L8 (G8 _),norm_star,Lk];ring
      have h1:c_min*(Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2) ≤
        Jw.p0 k x*∑ a:Fin r,‖q5 Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2:=by
       rw [vH]
       have vn:0≤ ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2 :=
        Z3 fun _ _=>G8 _
       calc c_min*(Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2)
           ≤ ‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
               (Jw.p0 k x*∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2) :=
             G7 hlo (B4 (Jw.pn k x) vn)
         _=Jw.p0 k x*(‖deriv (Q3 Jw k) ((Jw.f k).tf x)‖ ^ 2 *
               ∑ a:Fin r,‖ql Jw (q4 h4 h5) k ((Jw.f k).tf x) a‖ ^ 2):=by ring
      rw [(Jw.f k).left_inv h8];have h2:=G6 h1 (inv_nonneg.mpr hs.le)
      rwa [← Kt,Zi hs.ne',Lb] at h2
    · simp [(Jw.f k).left_inv h8,Jw.pz k x hxcl]
   have h07:π (S_of h5 hg) = π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l)):=by rw [h0n (ψ_m m) (ψ_m l) (hψ_m m) (hψ_m l),map_sub]
   calc ‖hq m - hq l‖ ^ 2
       = q0f Jw W h5:=h0g
     _≤ C_coerc*q02 Jw h4 h5:=hCc h5 hg
     _≤ C_coerc*(c_min⁻¹ * ‖S_of h5 hg‖ ^ 2):=G6 vE vj.le
     _≤ C_coerc*(c_min⁻¹ * (C_M*‖π (S_of h5 hg)‖ ^ 2)) :=
         G6 (G6 (hCM h5 hg) (inv_nonneg.mpr hs.le)) vj.le
     _=(C_coerc*c_min⁻¹ * C_M)*‖π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l))‖ ^ 2:=by rw [h07];ring
  have vt:CauchySeq hq:=by
   let K_c:=L9 (C_coerc*c_min⁻¹ * C_M)+1
   have v6:0 < K_c:=by positivity
   have h25:∀ m l,dist (hq m) (hq l)≤ K_c*dist (π (S_of (ψ_m m) (hψ_m m))) (π (S_of (ψ_m l) (hψ_m l))):=fun m l=>by
    rw [B0,B0];have hsq:=h0b m l
    have hK0:0≤ C_coerc*c_min⁻¹ * C_M:=by positivity
    have h1 : ‖hq m - hq l‖≤ L9 (C_coerc*c_min⁻¹ * C_M) *
      ‖π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l))‖ := by
     rw [← Lx (B3 (π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l)))),← Z1 hK0];exact Real.le_sqrt_of_sq_le hsq
    nlinarith [B3 (π (S_of (ψ_m m) (hψ_m m)) - π (S_of (ψ_m l) (hψ_m l)))]
   rw [Metric.cauchySeq_iff];intro δ hδ;obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hK.cauchySeq (δ / K_c) (B5 hδ v6)
   exact ⟨N,fun m hm l hl=>(h25 m l).trans_lt (by
    have h1:=hN m hm l hl
    calc K_c*dist _ _ < K_c*(δ / K_c):=mul_lt_mul_of_pos_left h1 v6
      _ = δ := mul_div_cancel₀ δ v6.ne')⟩
  obtain ⟨d_lim,v5⟩:=cauchySeq_tendsto_of_complete vt
  have vQ:d_lim∈Qd (qc E) h4 Jw :=
   (q1y (qc E) h4 Jw).mem_of_tendsto v5
    (Eventually.of_forall fun m=>q0b (qc E) h4 Jw (ψ_m m) _)
  let hj:qi Jk W' r:=q0g Jk h4 hT d_lim;let h9:qi Jk (W' \ K₁) r:=Qb Jk sdiff_subset hj
  have vx:∀ h:SS (qc (qc E)) (W' \ K₁),
    Q2 (qc (qc E)) (W' \ K₁) h →
    qj Jk (W' \ K₁) h9 (q4 hk h) =
     -q01 Jk (W' \ K₁) (q1b (qc E) (W' \ K₁)) h:=by
   intro h hh
   have vs:q01 Jk (W' \ K₁) (q1b (qc E) (W' \ K₁)) h=0:=by
    unfold q01;refine W1 fun k _ => ?_
    simp [ql,q1b]
   rw [vs,neg_zero];let hE:SS E (W' \ K₁):=q2m h;have hhE:Q2 E (W' \ K₁) hE:=hh;let vm:SS E W':=q0m hk sdiff_subset hE hhE;let hW:SS E W:=qe hT vm;have hf:=q08 Jw h4 vr hQ hX vm
   have vM:qj Jk (W' \ K₁) h9 (q4 hk h) =
     qj Jw W d_lim (q4 h4 (qs hW)):=by
    obtain ⟨K_h,h1g,h0h,h1u⟩:=hh
    change qj Jk (W' \ K₁) h9 (q4 hk h) =
     qj Jk W d_lim (q4 h4 (qs hW))
    unfold qj
    refine Z5 rfl fun k _ => ?_
    have vf:q0 Jk (W' \ K₁) k⊆q0 Jk W' k:=image_mono (Kl _ sdiff_subset);have h1i:q0 Jk W k⊆q0 Jk W' k:=image_mono (Kl _ hT)
    have v9:q0 Jk (W' \ K₁) k∩q0 Jk W k=q0 Jk (W \ K₁) k:=by
     ext z;constructor
     · rintro ⟨⟨x,⟨⟨_,hZ⟩,h8⟩,rfl⟩,⟨y,⟨vW,hyk⟩,hxy⟩⟩
       have vc:y=x:=by have:=Kw (Jk.f k).iv hxy;rwa [(Jk.f k).left_inv hyk,(Jk.f k).left_inv h8] at this
       exact ⟨x,⟨⟨vc ▸ vW,hZ⟩,h8⟩,rfl⟩
     · rintro ⟨x,⟨⟨hp,hZ⟩,h8⟩,rfl⟩
       exact ⟨⟨x,⟨⟨hT hp,hZ⟩,h8⟩,rfl⟩,⟨x,⟨hp,h8⟩,rfl⟩⟩
    have vv:∀ᵐ z ∂(volume.restrict (q0 Jk (W' \ K₁) k)),
      ((h9.ofLp k:Y→ M7 Y (Fin r)) z) =
      (q0 Jk W k).indicator (d_lim.ofLp k:Y→ M7 Y (Fin r)) z:=by
     have h1:∀ᵐ z ∂(volume.restrict (q0 Jk (W' \ K₁) k)),
       ((h9.ofLp k:Y→ M7 Y (Fin r)) z) =
       ((hj.ofLp k:Y→ M7 Y (Fin r)) z):=by
      dsimp only [h9,Qb];exact MemLp.coeFn_toLp _
     have h2:∀ᵐ z ∂(volume.restrict (q0 Jk W' k)),
       ((hj.ofLp k:Y→ M7 Y (Fin r)) z) =
       (q0 Jk W k).indicator (d_lim.ofLp k:Y→ M7 Y (Fin r)) z:=by
      dsimp only [hj,q0g];exact MemLp.coeFn_toLp _
     filter_upwards [h1,V4 vf h2] with z hi hu
     rw [hi,hu]
    have vD:∀ z∈q0 Jk (W \ K₁) k,
      q5 Jk (q4 hk h) k z=q5 Jk (q4 h4 (qs hW)) k z:=by
     rintro _ ⟨x,⟨⟨hp,hZ⟩,h8⟩,rfl⟩;ext a;simp only [q5,U0,B6,(Jk.f k).left_inv h8,q4,qs];congr 1;apply qg;have hO:=(A.ch (Jk.i k)).tI (h4.sdiff (ex.compact (n+1)).isClosed)
     filter_upwards [hO.mem_nhds ⟨x,⟨⟨hp,hZ⟩,Jk.sb k h8⟩,rfl⟩] with w hw
     rcases hw with ⟨y,⟨⟨vW,hyK⟩,vh⟩,rfl⟩
     simp only [hW,vm,qe,q0m,(A.ch (Jk.i k)).left_inv vh,hE,q2m];have hY:y∈W' \ K₁ := ⟨hT vW,hyK⟩;rw [Kp hY]
    have va:∀ z∈q0 Jk W k,z∉q0 Jk (W \ K₁) k →
      q5 Jk (q4 h4 (qs hW)) k z=0:=by
     rintro _ ⟨x,⟨hp,h8⟩,rfl⟩ h22
     have hZ:x∈K₁ := by by_contra hn;exact h22 ⟨x,⟨⟨hp,hn⟩,h8⟩,rfl⟩
     have h1t:x∉K_h:=fun h=>(h0h h).2 hZ;ext a;simp only [q5,U0,B6,(Jk.f k).left_inv h8,q4,qs,Pi.zero_apply];have hO:=(A.ch (Jk.i k)).tI (h4.sdiff h1g.isClosed)
     have hev:(fun w=>hW.val (Jk.i k) ((A.ch (Jk.i k)).iv w) a) =ᶠ[𝓝 ((A.ch (Jk.i k)).tf x)] fun _=>0:=by
      filter_upwards [hO.mem_nhds ⟨x,⟨⟨hp,h1t⟩,Jk.sb k h8⟩,rfl⟩] with w hw
      rcases hw with ⟨y,⟨⟨vW,h23⟩,vh⟩,rfl⟩
      simp only [hW,vm,qe,q0m,(A.ch (Jk.i k)).left_inv vh]
      by_cases hY:y∈W' \ K₁
      · rw [Kp hY];exact Kv (h1u (Jk.i k) y hY vh h23) a
      · rw [Kq hY];rfl
     rw [qg hev,Qn,Ld]
    calc ∫ z in q0 Jk (W' \ K₁) k,(L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
            ∑ a:Fin r,(((h9.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
              q5 Jk (q4 hk h) k z a
        = ∫ z in q0 Jk (W' \ K₁) k,(q0 Jk W k).indicator (fun z =>
            (L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
              ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
                q5 Jk (q4 hk h) k z a) z:=by
          refine V3 (vv.mono fun z hz => ?_)
          dsimp only;rw [hz];by_cases vX:z∈q0 Jk W k
          · simp [indicator_of_mem vX]
          · simp [indicator_of_notMem vX]
      _=∫ z in q0 Jk (W \ K₁) k,(L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
            ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
              q5 Jk (q4 hk h) k z a:=by
          rw [setIntegral_indicator (q2 Jk h4 k).measurableSet,v9]
      _=∫ z in q0 Jk (W \ K₁) k,(L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
            ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
              q5 Jk (q4 h4 (qs hW)) k z a :=
          V1 (q2 Jk (h4.sdiff (ex.compact (n+1)).isClosed) k).measurableSet
            fun z hz=>by rw [vD z hz]
      _=∫ z in q0 Jk W k,(q0 Jk (W \ K₁) k).indicator (fun z =>
            (L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
              ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
                q5 Jk (q4 h4 (qs hW)) k z a) z:=by
          have h18:q0 Jk (W \ K₁) k⊆q0 Jk W k :=
            image_mono (Kl _ Set.sdiff_subset)
          rw [setIntegral_indicator (q2 Jk (h4.sdiff (ex.compact (n+1)).isClosed) k).measurableSet,
            inter_eq_right.mpr h18]
      _=∫ z in q0 Jk W k,(L9 (Jk.p0 k ((Jk.f k).iv z)) : Y) *
            ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a) *
              q5 Jk (q4 h4 (qs hW)) k z a:=by
          refine V1 (q2 Jk h4 k).measurableSet fun z hz => ?_
          by_cases v0:z∈q0 Jk (W \ K₁) k
          · exact indicator_of_mem v0 _
          · rw [indicator_of_notMem v0,va z hz v0];simp
   rw [vM];let hP:=q4 h4 (qs hW);have vl:=q2v Jw h4 vr hQ hX (qs vm)
   have h0e:M9 (fun v:qi Jw W r=>qj Jw W v hP):=by
    have vc:(fun v=>qj Jw W v hP)=fun v =>
      Ka Y (Qv Jw W (Qp Jw W (fun k z a =>
       (L9 (Jw.p0 k ((Jw.f k).iv z)) : Y)*q5 Jw hP k z a) vl)) v:=by
     ext v;exact q18 Jw v hP vl
    rw [vc];exact continuous_const.inner N2
   have h0m:Zm (fun m=>qj Jw W (hq m) hP) Zn
     (𝓝 (qj Jw W d_lim hP)):=(h0e.tendsto d_lim).comp v5
   have vO:∀ m,qj Jw W (hq m) hP =
     -Ka Y (π (S_of (ψ_m m) (hψ_m m))) (Q1 Jw hW hf):=fun m=>by
    rw [q0x Jw h4 hW (ψ_m m),
     q2t h4 Jw hW (ψ_m m) (Or.inr (hψ_m m)),
     ← q2i Jw h4 hW hf (ψ_m m) (hψ_m m),
     Submodule.inner_starProjection_left_eq_right,
     (Submodule.starProjection_eq_self_iff).mpr (q0b E h4 Jw hW hf)]
   have h0q:Zm (fun m => -Ka Y (π (S_of (ψ_m m) (hψ_m m))) (Q1 Jw hW hf)) Zn
     (𝓝 (-Ka Y h7 (Q1 Jw hW hf))) :=
    ((continuous_id.inner N1).neg.tendsto h7).comp hK
   have h08:qj Jw W d_lim hP = -Ka Y h7 (Q1 Jw hW hf) :=
    tendsto_nhds_unique h0m (by simpa only [vO] using h0q)
   rw [h08,neg_eq_zero];dsimp only [h7]
   rw [Submodule.inner_starProjection_left_eq_right,
    (Submodule.starProjection_eq_self_iff).mpr (q0b E h4 Jw hW hf)]
   dsimp only [hJ];rw [q15 Jw v8 h4 ht vw (Q1 Jw hW hf)]
   have h13:Qb Jw ht (Q1 Jw hW hf)=0:=by
    ext k:1;rw [Lp.ext_iff];have ho:q0 Jw U k⊆q0 Jw W k:=image_mono (Kl _ ht)
    have hy:∀ᵐ z ∂(volume.restrict (q0 Jw U k)),
      ((Qb Jw ht (Q1 Jw hW hf)).ofLp k:Y→ M7 Y (Fin r)) z =
      ((Q1 Jw hW hf).ofLp k:Y→ M7 Y (Fin r)) z:=by
     dsimp only [Qb];exact MemLp.coeFn_toLp _
    have v2:∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
      ((Q1 Jw hW hf).ofLp k:Y→ M7 Y (Fin r)) z =
      U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y)*Q0 Jw hW k z a):=by
     dsimp only [Q1,Qp];exact MemLp.coeFn_toLp _
    filter_upwards [hy,V4 ho v2,
     Lp.coeFn_zero (M7 Y (Fin r)) 2 (volume.restrict (q0 Jw U k)),
     V5 (q2 Jw v8 k).measurableSet] with z hi hu hz0 hzU
    rw [PiLp.zero_apply,hz0,hi,hu];rcases hzU with ⟨x,⟨hxU,h8⟩,rfl⟩
    ext a;simp only [Pi.zero_apply,PiLp.zero_apply,Q0,(Jw.f k).left_inv h8,
     hW,vm,qe,q0m]
    have h1a:x∉W' \ K₁ := fun h=>h.2 (interior_subset hxU);rw [Kq h1a];simp
   rw [h13,inner_zero_right]
  obtain ⟨u_out,h06,vZ⟩:=q1d (qc E) hk Jk h9 (q1b (qc E) (W' \ K₁)) vx;let hV:HS (qc E) (W' \ K₁):=u_out.toHolo hk h06
  have vd:∀(i:A.ι) (x:X),x∈W' \ K₁→ x∈(A.ch i).source→ hV.val i x=0:=by
   intro i x hx hH;have _:LocallyConnectedSpace X:=Qm
   have hxR:x∈W' \ Qu K₁ := by rwa [ex.runge (n+1)]
   obtain ⟨y,hyC,h19⟩:=q23 (ex.compact (n+1)) vr hQ hX hxR;rw [ex.runge (n+1)] at hyC;let V:=D8 (W' \ K₁) x∩(B9 W)ᶜ;have vU:D4 V:=hk.connectedComponentIn.inter isClosed_closure.isOpen_compl;have h21:V.Nonempty:=⟨y,hyC,h19⟩;have hVC:V⊆D8 (W' \ K₁) x:=inter_subset_left
   have h05:∀(j:A.ι) (w:X),w∈V→ w∈(A.ch j).source→ hV.val j w=0:=by
    intro j w hwV hwj;have h01:V⊆W' \ K₁ := hVC.trans (connectedComponentIn_subset _ _);have h24:D4 ((A.ch j).tf '' (V∩(A.ch j).source)):=(A.ch j).tI vU
    have vz:(A.ch j).tf '' (V∩(A.ch j).source)⊆(A.ch j).tf '' ((W' \ K₁)∩(A.ch j).source) :=
     image_mono (Kl _ h01)
    ext a
    have h0o:∀ᵐ z ∂(volume.restrict ((A.ch j).tf '' (V∩(A.ch j).source))),
      Q7 Jk (qc E) (W' \ K₁) h9 j ((A.ch j).iv z) a=0:=by
     have hk0:∀ k:Fin Jk.N,∀ᵐ z ∂(volume.restrict ((A.ch j).tf '' (V∩(A.ch j).source))),
       qb Jk (qc E) (W' \ K₁) h9 k j ((A.ch j).iv z)=0:=fun k=>by
      have h1q:∀ᵐ ζ ∂(volume.restrict (q0 Jk V k)),
        ((h9.ofLp k:Y→ M7 Y (Fin r)) ζ)=0:=by
       have h00:q0 Jk V k⊆q0 Jk (W' \ K₁) k:=image_mono (Kl _ h01);have h1h:q0 Jk V k⊆q0 Jk W' k:=h00.trans (image_mono (Kl _ sdiff_subset))
       have hy:∀ᵐ ζ ∂(volume.restrict (q0 Jk (W' \ K₁) k)),
         ((h9.ofLp k:Y→ M7 Y (Fin r)) ζ) =
         ((hj.ofLp k:Y→ M7 Y (Fin r)) ζ):=by
        dsimp only [h9,Qb];exact MemLp.coeFn_toLp _
       have v2:∀ᵐ ζ ∂(volume.restrict (q0 Jk W' k)),
         ((hj.ofLp k:Y→ M7 Y (Fin r)) ζ) =
         (q0 Jk W k).indicator (d_lim.ofLp k:Y→ M7 Y (Fin r)) ζ := by
        dsimp only [hj,q0g];exact MemLp.coeFn_toLp _
       filter_upwards [V4 h00 hy,
        V4 h1h v2,
        V5 (q2 Jk vU k).measurableSet] with ζ h1 h2 hζV
       rw [h1,h2]
       have h1c:ζ∉q0 Jk W k:=by
        rcases hζV with ⟨p,⟨hpV,hpk⟩,rfl⟩
        rintro ⟨q,⟨hqW,hqk⟩,hpq⟩
        have vc:q=p:=by have:=Kw (Jk.f k).iv hpq;rwa [(Jk.f k).left_inv hqk,(Jk.f k).left_inv hpk] at this
        exact hpV.2 (Kg (vc ▸ hqW))
       exact indicator_of_notMem h1c _
      filter_upwards [q1j (c1:=A.ch j) (c2:=Jk.f k) vU h1q] with z hz
      dsimp only [qb]
      by_cases v0:(A.ch j).iv z∈(Jk.f k).source
      · rw [Kp v0,hz v0];simp only [PiLp.zero_apply]
        rw [show (fun _:Fin r=>(0:Y))=0 from rfl,Matrix.mulVec_zero,smul_zero]
      · rw [Kq v0]
     filter_upwards [ae_all_iff.mpr hk0] with z hz
     simp [Q7,hz]
    have h14:∀ᵐ z ∂(volume.restrict ((A.ch j).tf '' (V∩(A.ch j).source))),
      hV.val j ((A.ch j).iv z) a=0:=by
     filter_upwards [V4 vz (vZ j a),h0o] with z h1 h2
     exact h1.symm.trans h2
    have hpt:=q03 h24
     ((u_out.smooth j a).continuousOn.mono vz) continuousOn_const h14 ⟨w,⟨hwV,hwj⟩,rfl⟩
    simpa [hV,SS.toHolo,(A.ch j).left_inv hwj] using hpt
   exact HS.eq_zero_on_connectedComponent hk hV hx vU h21 hVC h05 i x (mem_connectedComponentIn hx) hH
  have ve:∀ k:Fin Jw.N,∀ᵐ z ∂(volume.restrict (q0 Jw (W \ K₁) k)),
    ((d_lim.ofLp k:Y→ M7 Y (Fin r)) z)=0:=fun k=>by
   have hU:D4 (W \ K₁):=h4.sdiff (ex.compact (n+1)).isClosed;have vY:W \ K₁⊆W:=sdiff_subset;have v7:W \ K₁⊆W' \ K₁ := Set.sdiff_subset_sdiff_left hT;have ho:q0 Jw (W \ K₁) k⊆q0 Jw W k:=image_mono (Kl _ vY);have h15:=V4 ho ((q1e (qc E) h4 Jw d_lim).mp vQ k)
   have vB:∀ j:Fin Jw.N,∀ᵐ z ∂(volume.restrict (q0 Jw (W \ K₁) k)),
     (Jw.f k).iv z∈(Jw.f j).source →
     ((d_lim.ofLp j:Y→ M7 Y (Fin r)) ((Jw.f j).tf ((Jw.f k).iv z))) =
     ((h9.ofLp j:Y→ M7 Y (Fin r)) ((Jw.f j).tf ((Jw.f k).iv z))):=fun j=>by
    have h0i:∀ᵐ w ∂(volume.restrict (q0 Jw (W \ K₁) j)),
      ((d_lim.ofLp j:Y→ M7 Y (Fin r)) w) =
      ((h9.ofLp j:Y→ M7 Y (Fin r)) w):=by
     have h1:q0 Jw (W \ K₁) j⊆q0 Jk (W' \ K₁) j:=image_mono (Kl _ v7);have h2:q0 Jw (W \ K₁) j⊆q0 Jk W' j:=h1.trans (image_mono (Kl _ sdiff_subset));have h3:q0 Jw (W \ K₁) j⊆q0 Jk W j:=image_mono (Kl _ vY)
     have hy:∀ᵐ w ∂(volume.restrict (q0 Jk (W' \ K₁) j)),
       ((h9.ofLp j:Y→ M7 Y (Fin r)) w) =
       ((hj.ofLp j:Y→ M7 Y (Fin r)) w):=by
      dsimp only [h9,Qb];exact MemLp.coeFn_toLp _
     have v2:∀ᵐ w ∂(volume.restrict (q0 Jk W' j)),
       ((hj.ofLp j:Y→ M7 Y (Fin r)) w) =
       (q0 Jk W j).indicator (d_lim.ofLp j:Y→ M7 Y (Fin r)) w:=by
      dsimp only [hj,q0g];exact MemLp.coeFn_toLp _
     filter_upwards [V4 h1 hy,
      V4 h2 v2,
      V5 (q2 Jw hU j).measurableSet] with w hw1 hw2 hwD
     rw [hw1,hw2,indicator_of_mem (h3 hwD)]
    exact q1j (c1:=Jw.f k) (c2:=Jw.f j) hU h0i
   have vI:∀ a:Fin r,∀ᵐ z ∂(volume.restrict (q0 Jw (W \ K₁) k)),
     Q7 Jk (qc E) (W' \ K₁) h9 (Jw.i k) ((Jw.f k).iv z) a=0:=fun a=>by
    have h16:∀ᵐ w ∂(volume.restrict ((A.ch (Jw.i k)).tf '' ((W \ K₁)∩(A.ch (Jw.i k)).source))),
      Q7 Jk (qc E) (W' \ K₁) h9 (Jw.i k) ((A.ch (Jw.i k)).iv w) a=0:=by
     have h1d:(A.ch (Jw.i k)).tf '' ((W \ K₁)∩(A.ch (Jw.i k)).source) ⊆
       (A.ch (Jw.i k)).tf '' ((W' \ K₁)∩(A.ch (Jw.i k)).source) :=
      image_mono (Kl _ v7)
     filter_upwards [V4 h1d (vZ (Jw.i k) a),
      V5 ((A.ch (Jw.i k)).tI hU).measurableSet] with w hw1 hwD
     rcases hwD with ⟨x,⟨h1z,hH⟩,rfl⟩
     rw [hw1,(A.ch (Jw.i k)).left_inv hH];exact Kv (vd (Jw.i k) x (v7 h1z) hH) a
    filter_upwards [q1j (c1:=Jw.f k) (c2:=A.ch (Jw.i k)) hU h16,
     V5 (q2 Jw hU k).measurableSet] with z hz hI
    rcases hI with ⟨x,⟨_,h8⟩,rfl⟩
    have hH:=Jw.sb k h8
    simpa [(Jw.f k).left_inv h8,(A.ch (Jw.i k)).left_inv hH] using hz (by rwa [(Jw.f k).left_inv h8])
   filter_upwards [h15,ae_all_iff.mpr vB,ae_all_iff.mpr vI] with z v0 h1p h1x
   rw [v0];ext a;simp only [PiLp.zero_apply]
   have hge:Q7 Jw (qc E) W d_lim (Jw.i k) ((Jw.f k).iv z) =
     Q7 Jk (qc E) (W' \ K₁) h9 (Jw.i k) ((Jw.f k).iv z):=by
    change Q7 Jw (qc E) W d_lim (Jw.i k) ((Jw.f k).iv z) =
     Q7 Jw (qc E) (W' \ K₁) h9 (Jw.i k) ((Jw.f k).iv z)
    unfold Q7;refine Z5 rfl fun j _ => ?_
    dsimp only [qb]
    by_cases hzj:(Jw.f k).iv z∈(Jw.f j).source
    · rw [Kp hzj,Kp hzj,h1p j hzj];rfl
    · rw [Kq hzj,Kq hzj]
   rw [hge,h1x a,Ld]
  obtain ⟨χ,V_χ,K_χ,hVχo,hK₁_Vχ,hKχc,hKχ_Vf,_,_,hχ1,hχ0,hχ_cd⟩ :=
   q3s A (ex.compact (n+1)) hB (ex.subset_interior_succ (n+1))
  let v3:SS E V_f:=q2e (f.toSmooth hB) χ hχ_cd
  have hS:Q2 E V_f v3 :=
   ⟨K_χ,hKχc,hKχ_Vf,fun i x _ _ hZ=>by simp [v3,q2e,hχ0 x hZ]⟩
  let hc:SS E W:=q0m hB h0z v3 hS;have hR:Q2 E W hc:=q2k hB h0z hS;have h6:=qu Jw h4 hc hR
  have h02:Qb Jw ht (Q1 Jw hc h6)=(vg:qi Jw U r):=by
   ext k:1;rw [Lp.ext_iff];have ho:q0 Jw U k⊆q0 Jw W k:=image_mono (Kl _ ht)
   have hy:∀ᵐ z ∂(volume.restrict (q0 Jw U k)),
     ((Qb Jw ht (Q1 Jw hc h6)).ofLp k:Y→ M7 Y (Fin r)) z =
     ((Q1 Jw hc h6).ofLp k:Y→ M7 Y (Fin r)) z:=by
    dsimp only [Qb];exact MemLp.coeFn_toLp _
   have vo:∀ᵐ z ∂(volume.restrict (q0 Jw U k)),
     (((vg:qi Jw U r).ofLp k:Y→ M7 Y (Fin r)) z) =
     U4 2 (fun a=>(L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
      Q0 Jw (qe (subset_closure.trans hr) (f.toSmooth hB)) k z a):=by
    dsimp only [vg,Q1,Qp];exact MemLp.coeFn_toLp _
   filter_upwards [hy,V4 ho (Q9 Jw W _ h6 k),
    vo,V5 (q2 Jw v8 k).measurableSet] with z hi hu hz3 hzU
   rw [hi];refine Eq.trans ?_ hz3.symm
   dsimp only [Q1] at hu ⊢;rw [hu]
   rcases hzU with ⟨x,⟨hxU,h8⟩,rfl⟩
   have v4:x∈K₁ := interior_subset hxU;ext a;simp only [Q0,(Jw.f k).left_inv h8,hc,q0m,qe];rw [Kp (ex.subset_interior_succ (n+1) v4)];simp only [v3,q2e,hχ1 x (hK₁_Vχ v4),Complex.ofReal_one,one_smul]
  let hA:=q4 h4 (qs hc);have vb:=Q6 Jw h4 (qs hc) (q2y hR)
  have h09:M9 (fun v:qi Jw W r=>qj Jw W v hA):=by
   have vc:(fun v=>qj Jw W v hA)=fun v =>
     Ka Y (Qv Jw W (Qp Jw W (fun k z a =>
      (L9 (Jw.p0 k ((Jw.f k).iv z)) : Y)*q5 Jw hA k z a) vb)) v:=by
    ext v;exact q18 Jw v hA vb
   rw [vc];exact continuous_const.inner N2
  have vA:Ka Y μ vg = -qj Jw W d_lim hA:=by
   change Ka Y vw (vg:qi Jw U r)=_;rw [← h02,← q15 Jw v8 h4 ht vw (Q1 Jw hc h6)]
   have vL:Ka Y hJ (Q1 Jw hc h6) =
     Ka Y h7 (Q1 Jw hc h6):=by
    dsimp only [h7]
    rw [Submodule.inner_starProjection_left_eq_right,
     (Submodule.starProjection_eq_self_iff).mpr (q0b E h4 Jw hc h6)]
   rw [vL]
   have ht1:Zm (fun m=>Ka Y (π (S_of (ψ_m m) (hψ_m m))) (Q1 Jw hc h6)) Zn
     (𝓝 (Ka Y h7 (Q1 Jw hc h6))) :=
    ((continuous_id.inner N1).tendsto h7).comp hK
   have ht2:Zm (fun m => -qj Jw W (hq m) hA) Zn
     (𝓝 (-qj Jw W d_lim hA)):=(h09.neg.tendsto d_lim).comp v5
   have h17:∀ m,Ka Y (π (S_of (ψ_m m) (hψ_m m))) (Q1 Jw hc h6) =
     -qj Jw W (hq m) hA:=fun m=>by
    rw [Submodule.inner_starProjection_left_eq_right,
     (Submodule.starProjection_eq_self_iff).mpr (q0b E h4 Jw hc h6),
     q2i Jw h4 hc h6 (ψ_m m) (hψ_m m),
     q0x Jw h4 hc (ψ_m m),
     q2t h4 Jw hc (ψ_m m) (Or.inr (hψ_m m)),neg_neg]
   exact tendsto_nhds_unique ht1 (by simpa only [h17] using ht2)
  rw [vA,neg_eq_zero];unfold qj
  refine W1 fun k _ => ?_
  have h1s:∀ᵐ z ∂(volume.restrict (q0 Jw W k)),
    (L9 (Jw.p0 k ((Jw.f k).iv z)) : Y) *
     ∑ a:Fin r,(((d_lim.ofLp k:Y→ M7 Y (Fin r)) z).ofLp a)*q5 Jw hA k z a=0:=by
   have hU:D4 (W \ K₁):=h4.sdiff (ex.compact (n+1)).isClosed;have vy:=ve k;rw [ae_restrict_iff' (q2 Jw hU k).measurableSet] at vy;rw [ae_restrict_iff' (q2 Jw h4 k).measurableSet]
   filter_upwards [vy] with z hz vX
   by_cases hzWK:z∈q0 Jw (W \ K₁) k
   · rw [hz hzWK];simp
   · rcases vX with ⟨x,⟨hp,h8⟩,rfl⟩
     have v4:x∈K₁ := by by_contra hn;exact hzWK ⟨x,⟨⟨hp,hn⟩,h8⟩,rfl⟩
     have hO:=(A.ch (Jw.i k)).tI (hVχo.inter hB)
     have h20:∀ a:Fin r,q5 Jw hA k ((Jw.f k).tf x) a=0:=fun a=>by
      simp only [q5,U0,B6,(Jw.f k).left_inv h8,hA,q4,qs]
      have hev:(fun w=>hc.val (Jw.i k) ((A.ch (Jw.i k)).iv w) a) =ᶠ[𝓝 ((A.ch (Jw.i k)).tf x)]
        fun w=>f.val (Jw.i k) ((A.ch (Jw.i k)).iv w) a:=by
       filter_upwards [hO.mem_nhds ⟨x,⟨⟨hK₁_Vχ v4,ex.subset_interior_succ (n+1) v4⟩,Jw.sb k h8⟩,rfl⟩]
        with w hw
       rcases hw with ⟨y,⟨⟨hyVχ,h1w⟩,vh⟩,rfl⟩
       simp only [hc,q0m,Kp h1w,v3,q2e,(A.ch (Jw.i k)).left_inv vh,
        hχ1 y hyVχ,Complex.ofReal_one,one_smul,HS.toSmooth]
      rw [qg hev]
      have h1r:N3 Y (fun w=>f.val (Jw.i k) ((A.ch (Jw.i k)).iv w) a)
        ((A.ch (Jw.i k)).tf x) :=
       (f.holo (Jw.i k) a).differentiableAt (((A.ch (Jw.i k)).tI hB).mem_nhds
        ⟨x,⟨ex.subset_interior_succ (n+1) v4,Jw.sb k h8⟩,rfl⟩)
      rw [qy h1r,Ld]
     simp [h20]
  rw [V3 h1s,Zc]
 obtain ⟨w,h1v,vq⟩:=Metric.mem_closure_iff.mp h0k ε hε
 have hC:∀(g:HS E W) (k:Fin J.N),∀ᵐ z ∂(volume.restrict (q0 J U k)),
   ((hD g).ofLp k:Y→ M7 Y (Fin r)) z =
    U4 2 (fun a=>(L9 (J.p0 k ((J.f k).iv z)) : Y) *
     Q0 J (qe ht (g.toSmooth h4)) k z a):=fun g k=>by
  dsimp only [hD,Q1,Qp];exact MemLp.coeFn_toLp _
 have vp:∀ v∈A2_U,∃ g:HS E W,v=hD g:=by
  intro v hv
  refine Submodule.span_induction (p:=fun v _ => ∃ g:HS E W,v=hD g) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨g,rfl⟩;exact ⟨g,rfl⟩
  · refine ⟨{ val:=fun _ _=>0,holo:=fun _ _=>differentiableOn_const 0,
              compat:=fun _ _ _ _ _ _=>by simp },?_⟩
    ext k:1;rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_zero (M7 Y (Fin r)) 2 (volume.restrict (q0 J U k)),
      hC _ k] with z hz0 hi
    rw [PiLp.zero_apply,hz0,hi];ext a;simp [Q0,qe,HS.toSmooth]
  · rintro _ _ _ _ ⟨g1,rfl⟩ ⟨g2,rfl⟩
    refine ⟨{ val:=fun i x=>g1.val i x+g2.val i x,
              holo:=fun i a=>(g1.holo i a).add (g2.holo i a),
              compat:=fun i j x hp hH vV=>by
               rw [T2,← g1.compat i j x hp hH vV,← g2.compat i j x hp hH vV] },?_⟩
    ext k:1;rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add ((hD g1).ofLp k) ((hD g2).ofLp k),
     hC g1 k,hC g2 k,hC _ k] with z vC h1 h2 hF
    rw [PiLp.add_apply,vC,U1,h1,h2,hF];ext a;simp [Q0,qe,HS.toSmooth,mul_add]
  · rintro c _ _ ⟨g,rfl⟩
    refine ⟨{ val:=fun i x=>c•g.val i x,
              holo:=fun i a=>(differentiableOn_const c).mul (g.holo i a),
              compat:=fun i j x hp hH vV=>by
               rw [T3,← g.compat i j x hp hH vV] },?_⟩
    ext k:1;rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_smul c ((hD g).ofLp k),hC g k,hC _ k]
     with z hsm h1 h2
    rw [PiLp.smul_apply,hsm,U0,h1,h2];ext a;simp [Q0,qe,HS.toSmooth];ring
 obtain ⟨g,rfl⟩:=vp w h1v
 exact ⟨g,by rwa [dist_comm,B0] at vq⟩
lemma q3v (E:HC A r) {K_cov U:Set X} (h6:D4 U)
  (J:FC A K_cov) (c:DC X) (i:A.ι)
  (h7:c.source⊆(A.ch i).source)
  (he:c.cS (3 / 4)⊆U) (hY:c.cS (3 / 4)⊆K_cov) :
  ∃ C:R0,0 < C∧∀(h:HS E U)
   (h2:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun a =>
    (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J (h.toSmooth h6) k z a))
    2 (volume.restrict (q0 J U k))),
   ∀ x∈c.cS (1 / 2),∀ a:Fin r,
    ‖h.val i x a‖≤ C*‖Q1 J (h.toSmooth h6) h2‖ := by
 obtain ⟨O_pou,_,hZ,ht⟩:=J.ps
 have ho:∀ k:Fin J.N,∃ M:R0,0≤ M ∧
   ∀ x∈c.cS (3 / 4)∩(J.f k).cS (3 / 4),
    (∑ a:Fin r,∑ b:Fin r,‖E.g i (J.i k) x a b‖ ^ 2) *
     (‖deriv (q1 c (J.f k)) (c.tf x)‖ ^ 2)⁻¹≤ M:=fun k=>by
  let Kk:=c.cS (3 / 4)∩(J.f k).cS (3 / 4)
  have hN:D3 Kk :=
   (c.iCs (by norm_num)).inter_right ((J.f k).iCs (by norm_num)).isClosed
  have h0:Kk⊆c.source∩(J.f k).source:=fun _ hx =>
   ⟨q6 _ (by norm_num) hx.1,q6 _ (by norm_num) hx.2⟩
  have hR:M8 (fun x=>(∑ a:Fin r,∑ b:Fin r,‖E.g i (J.i k) x a b‖ ^ 2) *
    (‖deriv (q1 c (J.f k)) (c.tf x)‖ ^ 2)⁻¹) Kk:=by
   have v2:∀ a b:Fin r,M8 (fun x=>E.g i (J.i k) x a b) Kk:=fun a b=>by
    have h1:M8 (fun x=>E.g i (J.i k) ((A.ch i).iv ((A.ch i).tf x)) a b) Kk :=
     ((E.holo i (J.i k) a b).continuousOn).comp
      ((A.ch i).continuousOn_toFun.mono (fun x hx=>h7 (h0 hx).1))
      (fun x hx=>q7 _ _ (h7 (h0 hx).1) (J.sb k (h0 hx).2))
    exact h1.congr fun x hx=>by dsimp only;rw [(A.ch i).left_inv (h7 (h0 hx).1)]
   have hF:M8 (fun x=>deriv (q1 c (J.f k)) (c.tf x)) Kk :=
    (((q3 c (J.f k)).analyticOnNhd (Q5 c (J.f k))).deriv).continuousOn.comp
     (c.continuousOn_toFun.mono (h0.trans inter_subset_left))
     (fun x hx=>q7 c (J.f k) (h0 hx).1 (h0 hx).2)
   refine (N0 W0 fun a _=>N0 W0 fun b _ =>
    ((v2 a b).norm).pow 2).mul (ContinuousOn.inv₀ ((hF.norm).pow 2) fun x hx =>
    Ze 2 (norm_ne_zero_iff.mpr (qp c (J.f k) (h0 hx).1 (h0 hx).2)))
  by_cases hne:Kk.Nonempty
  · obtain ⟨x0,_,v1⟩:=hN.exists_isMaxOn hne hR
    exact ⟨max 0 _,Km _ _,fun x hx=>(v1 hx).trans (Ko _ _)⟩
  · exact ⟨0,Zf,fun x hx=>(hne ⟨x,hx⟩).elim⟩
 choose M_k hM0 hM using ho
 let C_tot:=(L9 L7*(1 / 8:R0))⁻¹ * L9 (∑ k:Fin J.N,M_k k)+1
 refine ⟨C_tot,by positivity,fun h h2 x hx a => ?_⟩
 have hT:c.tf x∈K1 (0:Y) (1 / 2) :=
  Qw c hx
 have v7:x∈c.source:=q6 c (by norm_num) hx
 let h3:Y→ Y:=fun w=>h.val i (c.iv w) a
 have hi:K0 (0:Y) (3 / 4)⊆Qc c (A.ch i):=fun w hw=>by
  have hl:=c.mS (K7 (by norm_num) hw)
  exact ⟨c.iv w,⟨h7 hl,hl⟩,c.right_inv (K7 (by norm_num) hw)⟩
 have hK:N4 Y h3 (K0 (0:Y) (3 / 4)):=by
  have hf:MapsTo (q1 c (A.ch i)) (K0 (0:Y) (3 / 4)) ((A.ch i).tf '' (U∩(A.ch i).source)):=fun w hw=>by
   have h4:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
   have h8:=c.mS h4
   have v3:c.iv w∈U:=he (q0a c (by norm_num) (K4 hw))
   exact ⟨c.iv w,⟨v3,h7 h8⟩,rfl⟩
  refine ((h.holo i a).comp ((q3 c (A.ch i)).mono hi) hf).congr fun w hw => ?_
  have h4:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
  simp [h3,q1,(A.ch i).left_inv (h7 (c.mS h4))]
 have hj:U7 (fun w=>‖h3 w‖ ^ 2) (K0 (0:Y) (3 / 4)) U6:=by
  have hq:M8 (fun w=>‖h3 w‖ ^ 2) (K1 (0:Y) (3 / 4)):=by
   have hf:MapsTo (q1 c (A.ch i)) (K1 (0:Y) (3 / 4)) ((A.ch i).tf '' (U∩(A.ch i).source)):=fun w hw=>by
    have h4:w∈K0 (0:Y) 1:=K5 (by norm_num) hw
    have h8:=c.mS h4
    exact ⟨c.iv w,⟨he (q0a c (by norm_num) hw),h7 h8⟩,rfl⟩
   have hD:K1 (0:Y) (3 / 4)⊆Qc c (A.ch i):=fun w hw=>by
    have h4:w∈K0 (0:Y) 1:=K5 (by norm_num) hw
    have h8:=c.mS h4;exact ⟨c.iv w,⟨h7 h8,h8⟩,c.right_inv h4⟩
   exact (((((h.holo i a).continuousOn).comp ((q3 c (A.ch i)).continuousOn.mono hD) hf).congr
    fun w hw=>by
     have h4:w∈K0 (0:Y) 1:=K5 (by norm_num) hw
     simp [h3,q1,(A.ch i).left_inv (h7 (c.mS h4))]).norm).pow 2
  exact (hq.integrableOn_compact (D0 _ _)).mono_set K4
 have hS : ‖c.tf x - 0‖ + (1 / 8:R0) < 3 / 4:=by
  have h1 : ‖c.tf x‖≤ 1 / 2:=by simpa [K3,D9] using hT
  rw [Lg];linarith
 have hW:=q19 hK (by norm_num:(0:R0) < 1 / 8) hS hj
 have hG:h3 (c.tf x)=h.val i x a:=by simp [h3,c.left_inv v7]
 rw [hG] at hW;let W_c:=c.sS (3 / 4);have hp:D4 W_c:=c.iOs (3 / 4);have hn:W_c⊆U:=(Qr c Zf).trans he
 have hs:K0 (0:Y) (3 / 4)=c.tf '' (W_c∩c.source):=by
  ext w;constructor
  · intro hw
    have h4:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
    exact ⟨c.iv w,⟨q2g c (by norm_num) hw,c.mS h4⟩,c.right_inv h4⟩
  · rintro ⟨y,⟨v8,_⟩,rfl⟩;exact q12 c v8
 let h5:Fin J.N→ Y→ R0:=fun k w =>
  (c.tf '' (W_c∩(J.f k).source∩c.source)).indicator
   (fun u=>M_k k*(‖deriv (q1 c (J.f k)) u‖ ^ 2 *
    (J.p0 k (c.iv u)*∑ b:Fin r,‖h.val (J.i k) (c.iv u) b‖ ^ 2))) w
 have h9:∀ k:Fin J.N,U7 (h5 k) (K0 (0:Y) (3 / 4)) U6 ∧
   ∫ w in K0 (0:Y) (3 / 4),h5 k w ≤
    M_k k*∫ z in q0 J U k,∑ b:Fin r,‖(((Q1 J (h.toSmooth h6) h2).ofLp k:Y→ M7 Y (Fin r)) z).ofLp b‖ ^ 2:=fun k=>by
  let S1:=c.tf '' (W_c∩(J.f k).source∩c.source);let S2:=(J.f k).tf '' (W_c∩c.source∩(J.f k).source);have hb:D4 S1:=c.tI (hp.inter (J.f k).iO);have hc:S2⊆q0 J U k:=image_mono fun y hy=>⟨hn hy.1.1,hy.2⟩;have hA:=Lp.memLp ((Q1 J (h.toSmooth h6) h2).ofLp k)
  have hH:U7 (fun z=>∑ b:Fin r,
    ‖(((Q1 J (h.toSmooth h6) h2).ofLp k:Y→ M7 Y (Fin r)) z).ofLp b‖ ^ 2)
    (q0 J U k) U6 :=
   ((M6 hA.aestronglyMeasurable).mp hA).congr
    (Eventually.of_forall fun z=>EuclideanSpace.norm_sq_eq _)
  have hm:U7 (fun z=>J.p0 k ((J.f k).iv z) *
    ∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv z) b‖ ^ 2) (q0 J U k) U6:=by
   refine hH.congr ((Q9 J U _ h2 k).mono fun z hz => ?_)
   dsimp only [Q1] at hz ⊢;rw [hz,Z6]
   refine Z5 rfl fun b _ => ?_
   simp only [WithLp.ofLp_toLp,Q0,HS.toSmooth,B1,L3,
    L8 (Ly _),Lk,Z0 (J.pn k _)]
  have hQ:=qn c (J.f k) hp ((hm.mono_set hc).const_mul (M_k k))
  have hd:S1⊆K0 (0:Y) (3 / 4):=by rw [hs];exact image_mono fun y hy=>⟨hy.1.1,hy.2⟩
  have hk:∀ u∈S1,
    ‖deriv (q1 c (J.f k)) u‖ ^ 2 *
     (M_k k*(J.p0 k ((J.f k).iv (q1 c (J.f k) u)) *
      ∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv (q1 c (J.f k) u)) b‖ ^ 2)) =
    M_k k*(‖deriv (q1 c (J.f k)) u‖ ^ 2 *
     (J.p0 k (c.iv u)*∑ b:Fin r,‖h.val (J.i k) (c.iv u) b‖ ^ 2)):=by
   rintro _ ⟨y,⟨⟨_,hh⟩,hV⟩,rfl⟩;rw [c.left_inv hV,q8 c (J.f k) hV,(J.f k).left_inv hh];ring
  have hC:U7 (fun u=>M_k k*(‖deriv (q1 c (J.f k)) u‖ ^ 2 *
    (J.p0 k (c.iv u)*∑ b:Fin r,‖h.val (J.i k) (c.iv u) b‖ ^ 2))) S1 U6 :=
   hQ.congr_fun hk hb.measurableSet
  have hr:U7 (h5 k) (K0 (0:Y) (3 / 4)) U6:=by
   dsimp only [h5]
   rw [U7,M4 hb.measurableSet,U7,
    Measure.restrict_restrict hb.measurableSet,inter_eq_left.mpr hd]
   exact hC
  refine ⟨hr,?_⟩
  rw [setIntegral_indicator hb.measurableSet,inter_eq_right.mpr hd]
  have hL:=qr c (J.f k) hp
   (fun z=>M_k k*(J.p0 k ((J.f k).iv z)*∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv z) b‖ ^ 2))
  simp only [B6] at hL
  calc ∫ u in S1,M_k k*(‖deriv (q1 c (J.f k)) u‖ ^ 2 *
          (J.p0 k (c.iv u)*∑ b:Fin r,‖h.val (J.i k) (c.iv u) b‖ ^ 2))
      = ∫ u in S1,‖deriv (q1 c (J.f k)) u‖ ^ 2 *
          (M_k k*(J.p0 k ((J.f k).iv (q1 c (J.f k) u)) *
            ∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv (q1 c (J.f k) u)) b‖ ^ 2)) :=
        V1 hb.measurableSet fun u hu=>(hk u hu).symm
    _=∫ z in S2,M_k k*(J.p0 k ((J.f k).iv z) *
          ∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv z) b‖ ^ 2):=hL.symm
    _≤ ∫ z in q0 J U k,M_k k*(J.p0 k ((J.f k).iv z) *
          ∑ b:Fin r,‖h.val (J.i k) ((J.f k).iv z) b‖ ^ 2) :=
        Zb (hm.const_mul (M_k k))
          (Eventually.of_forall fun _=>B4 (hM0 k) (B4 (J.pn k _)
            (Z3 fun _ _=>G8 _))) (Eventually.of_forall hc)
    _=M_k k*∫ z in q0 J U k,∑ b:Fin r,
          ‖(((Q1 J (h.toSmooth h6) h2).ofLp k:Y→ M7 Y (Fin r)) z).ofLp b‖ ^ 2:=by
        rw [V8];congr 1
        refine V3 ((Q9 J U _ h2 k).mono fun z hz => ?_)
        dsimp only [Q1] at hz ⊢;rw [hz,Z6]
        refine Z5 rfl fun b _ => ?_
        simp only [WithLp.ofLp_toLp,Q0,HS.toSmooth,B1,L3,
          L8 (Ly _),Lk,Z0 (J.pn k _)]
 have hB : ∫ w in K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2 ≤
   (∑ k:Fin J.N,M_k k)*‖Q1 J (h.toSmooth h6) h2‖ ^ 2:=by
  have hI:∀ w∈K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2≤ ∑ k:Fin J.N,h5 k w:=fun w hw=>by
   have h4:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
   have hJ:=c.mS h4
   have hg:c.iv w∈c.cS (3 / 4):=q0a c (by norm_num) (K4 hw)
   have hO : ∑ k:Fin J.N,J.p0 k (c.iv w)=1:=ht _ (hZ (hY hg))
   calc ‖h3 w‖ ^ 2=(∑ k:Fin J.N,J.p0 k (c.iv w))*‖h3 w‖ ^ 2:=by rw [hO,Lb]
     _=∑ k:Fin J.N,J.p0 k (c.iv w)*‖h3 w‖ ^ 2:=Z7 ..
     _≤ ∑ k:Fin J.N,h5 k w:=Z4 fun k _=>by
         by_cases hyk_cl:c.iv w∈(J.f k).cS (3 / 4)
         · have hh:c.iv w∈(J.f k).source:=q6 _ (by norm_num) hyk_cl
           have v6:w∈c.tf '' (W_c∩(J.f k).source∩c.source) :=
             ⟨c.iv w,⟨⟨q2g c (by norm_num) hw,hh⟩,hJ⟩,c.right_inv h4⟩
           dsimp only [h5];rw [indicator_of_mem v6]
           have hP:h.val i (c.iv w) a=∑ b:Fin r,E.g i (J.i k) (c.iv w) a b *
               h.val (J.i k) (c.iv w) b:=by
             rw [h.compat i (J.i k) (c.iv w) (he hg) (h7 hJ) (J.sb k hh)];rfl
           have v0 : ‖h3 w‖≤ ∑ b:Fin r,‖E.g i (J.i k) (c.iv w) a b‖ *
               ‖h.val (J.i k) (c.iv w) b‖ := by
             dsimp only [h3];rw [hP]
             exact (Kd _ _).trans (Z4 fun b _=>by rw [B1])
           have v4:=(pow_le_pow_left₀ (B3 _) v0 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
           have hX : ∑ b:Fin r,‖E.g i (J.i k) (c.iv w) a b‖ ^ 2 ≤
               ∑ a':Fin r,∑ b:Fin r,‖E.g i (J.i k) (c.iv w) a' b‖ ^ 2 :=
             Z8 (f:=fun a'=>∑ b:Fin r,‖E.g i (J.i k) (c.iv w) a' b‖ ^ 2)
               (fun a' _=>Z3 fun _ _=>G8 _) (Z9 a)
           have hU:=hM k (c.iv w) ⟨hg,hyk_cl⟩;rw [c.right_inv h4] at hU
           have ha:0 < ‖deriv (q1 c (J.f k)) w‖ ^ 2:=by have h1:=qp c (J.f k) hJ hh;rw [c.right_inv h4] at h1;exact Zh (norm_pos_iff.mpr h1)
           have v5 : ∑ a':Fin r,∑ b:Fin r,‖E.g i (J.i k) (c.iv w) a' b‖ ^ 2 ≤
               M_k k*‖deriv (q1 c (J.f k)) w‖ ^ 2:=by
             have:=G7 hU ha.le
             rwa [inv_mul_cancel_right₀ ha.ne'] at this
           have v9 : ‖h3 w‖ ^ 2≤ (M_k k*‖deriv (q1 c (J.f k)) w‖ ^ 2) *
               ∑ b:Fin r,‖h.val (J.i k) (c.iv w) b‖ ^ 2 :=
             v4.trans (G7 (hX.trans v5) (Z3 fun _ _=>G8 _))
           nlinarith [J.pn k (c.iv w)]
         · rw [J.pz k (c.iv w) hyk_cl,Le]
           exact indicator_nonneg (fun _ _=>B4 (hM0 k) (B4 (G8 _)
             (B4 (J.pn k _) (Z3 fun _ _=>G8 _)))) _
  rw [q0d]
  let B_k:Fin J.N→ R0:=fun k=>∫ z in q0 J U k,∑ b:Fin r,
   ‖(((Q1 J (h.toSmooth h6) h2).ofLp k:Y→ M7 Y (Fin r)) z).ofLp b‖ ^ 2
  have hE:∀ k,0≤ B_k k:=fun k=>M1 fun _=>Z3 fun _ _=>G8 _
  calc ∫ w in K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2
      ≤ ∫ w in K0 (0:Y) (3 / 4),∑ k:Fin J.N,h5 k w :=
        integral_mono_ae hj (integrable_finsetSum W0 fun k _=>(h9 k).1)
          (by filter_upwards [V5 Metric.isOpen_ball.measurableSet] with w hw;exact hI w hw)
    _=∑ k:Fin J.N,∫ w in K0 (0:Y) (3 / 4),h5 k w :=
        integral_finsetSum W0 fun k _=>(h9 k).1
    _≤ ∑ k:Fin J.N,M_k k*B_k k:=Z4 fun k _=>(h9 k).2
    _≤ ∑ k:Fin J.N,M_k k*(∑ l:Fin J.N,B_k l) :=
        Z4 fun k _=>G6
          (Z8 (fun l _=>hE l) (Z9 k)) (hM0 k)
    _=(∑ k:Fin J.N,M_k k)*∑ l:Fin J.N,B_k l:=(Z7 ..).symm
 have hv:L9 (∫ w in K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2) ≤
   L9 (∑ k:Fin J.N,M_k k)*‖Q1 J (h.toSmooth h6) h2‖ := by
  calc L9 (∫ w in K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2)
      ≤ L9 ((∑ k:Fin J.N,M_k k)*‖Q1 J (h.toSmooth h6) h2‖ ^ 2) :=
        Real.sqrt_le_sqrt hB
    _=L9 (∑ k:Fin J.N,M_k k)*‖Q1 J (h.toSmooth h6) h2‖ := by rw [Z1 (Z3 fun k _=>hM0 k),Lx (B3 _)]
 calc ‖h.val i x a‖
     ≤ (L9 L7*(1 / 8:R0))⁻¹ * L9 (∫ w in K0 (0:Y) (3 / 4),‖h3 w‖ ^ 2):=hW
   _≤ (L9 L7*(1 / 8:R0))⁻¹ * (L9 (∑ k:Fin J.N,M_k k)*‖Q1 J (h.toSmooth h6) h2‖) :=
       G6 hv (by positivity)
   _≤ C_tot*‖Q1 J (h.toSmooth h6) h2‖ := by dsimp only [C_tot];nlinarith [B3 (Q1 J (h.toSmooth h6) h2)]
theorem q3w (ho : ¬ D3 (W8:Set X))
  (E:HC A r) (ex:RE X) (n : ℕ)
  {M : ℕ} (c:Fin M→ DC X) (idx:Fin M→ A.ι)
  (hm:∀ m,(c m).source⊆(A.ch (idx m)).source)
  (he:∀ m,(c m).cS (3 / 4)⊆interior (ex.K (n+1)))
  (f:HS E (interior (ex.K (n+2)))) {ε:R0} (hn:0 < ε) :
  ∃ g:HS E (interior (ex.K (n+3))),
   ∀ m:Fin M,∀ x∈(c m).cS (1 / 2),∀ a:Fin r,
    ‖g.val (idx m) x a - f.val (idx m) x a‖ < ε := by
 have hc:D3 (B9 (interior (ex.K (n+4)))) :=
  (ex.compact (n+4)).of_isClosed_subset Kh (closure_minimal interior_subset (ex.compact (n+4)).isClosed)
 obtain ⟨J⟩:=q24 A hc
 have hi:interior (ex.K (n+1))⊆B9 (interior (ex.K (n+4))):=by have h1:=ex.subset_interior_succ (n+1);have h2:=ex.subset_interior_succ (n+2);have h3:=ex.subset_interior_succ (n+3);exact interior_subset.trans (h1.trans (interior_subset.trans (h2.trans (interior_subset.trans (h3.trans Kg)))))
 have hp:∀ m:Fin M,∃ C:R0,0 < C∧∀(h:HS E (interior (ex.K (n+1)))) hmem,
   ∀ x∈(c m).cS (1 / 2),∀ a:Fin r,
    ‖h.val (idx m) x a‖≤ C*‖Q1 J (h.toSmooth D5) hmem‖ := fun m =>
  q3v E D5 J (c m) (idx m) (hm m) (he m) ((he m).trans hi)
 choose C_m hCm_pos hCm using hp
 let C_max:R0:=1+∑ m:Fin M,C_m m;have h5:0 < C_max:=add_pos_of_pos_of_nonneg one_pos (Z3 fun m _=>(hCm_pos m).le);obtain ⟨g,hg⟩:=q3i ho E ex n J f (B5 hn h5)
 refine ⟨g,fun m x hx a => ?_⟩
 let h0:HS E (interior (ex.K (n+1))) :=
  { val:=fun i y=>g.val i y - f.val i y
    holo:=fun i b =>
     ((g.holo i b).mono (image_mono (Kl _
      (interior_subset.trans ((ex.subset_interior_succ (n+1)).trans
       (interior_subset.trans (ex.subset_interior_succ (n+2)))))))).sub
     ((f.holo i b).mono (image_mono (Kl _
      (interior_subset.trans (ex.subset_interior_succ (n+1))))))
    compat:=fun i j y hy hl hk=>by
     have hh:y∈interior (ex.K (n+2)):=ex.subset_interior_succ (n+1) (interior_subset hy);have hq:y∈interior (ex.K (n+3)):=ex.subset_interior_succ (n+2) (interior_subset hh)
     rw [Matrix.mulVec_sub,← g.compat i j y hq hl hk,← f.compat i j y hh hl hk] }
 have h8:B9 (interior (ex.K (n+1)))⊆interior (ex.K (n+2)) :=
  (closure_minimal interior_subset (ex.compact (n+1)).isClosed).trans (ex.subset_interior_succ (n+1))
 have h9:B9 (interior (ex.K (n+1)))⊆interior (ex.K (n+3)) :=
  h8.trans (interior_subset.trans (ex.subset_interior_succ (n+2)))
 have ha:D3 (B9 (interior (ex.K (n+1)))) :=
  (ex.compact (n+1)).of_isClosed_subset Kh (closure_minimal interior_subset (ex.compact (n+1)).isClosed)
 have h7:=q08 J D5 D5 h9 ha (g.toSmooth D5);have h6:=q08 J D5 D5 h8 ha (f.toSmooth D5)
 have h4:∀ k:Fin J.N,V0 (fun z=>U4 2 (fun b =>
   (L9 (J.p0 k ((J.f k).iv z)) : Y)*Q0 J (h0.toSmooth D5) k z b))
   2 (volume.restrict (q0 J (interior (ex.K (n+1))) k)):=fun k=>by
  have hb:=(h7 k).sub (h6 k)
  refine hb.ae_eq (Eventually.of_forall fun z => ?_)
  ext b;simp [Q0,h0,HS.toSmooth,qe,mul_sub]
 have hj:Q1 J (h0.toSmooth D5) h4 =
   Q1 J (qe (subset_closure.trans h9) (g.toSmooth D5)) h7 -
   Q1 J (qe (subset_closure.trans h8) (f.toSmooth D5)) h6:=by
  ext k:1;rw [Lp.ext_iff]
  filter_upwards [Q9 J _ _ h4 k,
   Lp.coeFn_sub ((Q1 J (qe (subset_closure.trans h9) (g.toSmooth D5)) h7).ofLp k)
    ((Q1 J (qe (subset_closure.trans h8) (f.toSmooth D5)) h6).ofLp k),
   Q9 J _ _ h7 k,Q9 J _ _ h6 k] with z hd hb hg' hf'
  rw [PiLp.sub_apply,hb,U2];dsimp only [Q1] at hd hg' hf' ⊢
  change ((Qp J _ _ h4).ofLp k:Y→ M7 Y (Fin r)) z =
   ((Qp J _ _ h7).ofLp k:Y→ M7 Y (Fin r)) z -
   ((Qp J _ _ h6).ofLp k:Y→ M7 Y (Fin r)) z
  rw [hd,hg',hf'];ext b;simp [Q0,h0,HS.toSmooth,qe,mul_sub]
 have hf:C_m m≤ C_max:=by dsimp only [C_max];have h1:=Z8 (f:=C_m) (fun j _=>(hCm_pos j).le) (Z9 m);linarith
 calc ‖g.val (idx m) x a - f.val (idx m) x a‖
     = ‖h0.val (idx m) x a‖ := rfl
   _≤ C_m m*‖Q1 J (h0.toSmooth D5) h4‖ := hCm m h0 h4 x hx a
   _≤ C_max*‖Q1 J (h0.toSmooth D5) h4‖ :=
       G7 hf (B3 _)
   _ < C_max*(ε / C_max):=mul_lt_mul_of_pos_left (hj ▸ hg) h5
   _ = ε := mul_div_cancel₀ ε h5.ne'
end RungeSection
section MalgrangeSection
variable {X : Type} [G1 X] [T2Space X] [G3 X]
variable [G4 X] [G2 Y X] [G5 𝓘(Y, Y) ω X]
variable {A : HA X} {r : ℕ}
lemma q36 (A:HA X) {K U:Set X} (hK:D3 K) (h3:D4 U) (h6:K⊆U) :
  ∃(M : ℕ) (c:Fin M→ DC X) (idx:Fin M→ A.ι),
   (∀ m,(c m).source⊆(A.ch (idx m)).source) ∧
   (∀ m,(c m).cS (3 / 4)⊆U) ∧
   K⊆⋃ m:Fin M,(c m).sS (1 / 4):=by
 have h5:∀ x∈K,∃(i:A.ι) (c:DC X),x∈c.sS (1 / 4) ∧
   c.source⊆(A.ch i).source∧c.cS (3 / 4)⊆U:=fun x hx=>by
  obtain ⟨i,h7⟩:=A.cover x;obtain ⟨c,h2,h8,h0⟩:=q0t (h3.inter (A.ch i).iO) ⟨h6 hx,h7⟩
  refine ⟨i,c,q2h c (by norm_num) h2 h8,
   subset_closure.trans (h0.trans inter_subset_right),
   (q6 c (by norm_num)).trans (subset_closure.trans (h0.trans inter_subset_left))⟩
 choose i_x c_x hx_in hx_i hx_U using fun x:K=>h5 x.1 x.2
 obtain ⟨F,hF⟩:=hK.elim_finite_subcover (fun x:K=>(c_x x).sS (1 / 4))
  (fun x=>(c_x x).iOs (1 / 4)) (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hx_in ⟨x,hx⟩⟩)
 let e:=F.equivFin
 refine ⟨F.card,fun m=>c_x (e.symm m).1,fun m=>i_x (e.symm m).1,
  fun m=>hx_i (e.symm m).1,fun m=>hx_U (e.symm m).1,fun x hx => ?_⟩
 obtain ⟨y,h1,h4⟩:=mem_iUnion₂.mp (hF hx)
 exact mem_iUnion.mpr ⟨e ⟨y,h1⟩,by simpa only [Equiv.symm_apply_apply] using h4⟩
theorem malgrange_dbar_surjective (vd : ¬ D3 (W8:Set X))
  (E:HC A r) (α:F0 E W8) :
  ∃ u:SS E W8,
   ∀(i:A.ι) (x:X),x∈(A.ch i).source→ (q4 D6 u).val i x = α.val i x:=by
 obtain ⟨ex⟩:=q3g (X:=X);let U : ℕ→ Set X:=fun n=>interior (ex.K (n+1));have hb:∀ n,D4 (U n):=fun _=>D5
 have h4:∀{m n},m≤ n→ U m⊆U n:=by
  intro m n vi
  induction vi with
  | refl=>exact Subset.rfl
  | step h ih=>exact ih.trans (interior_subset.trans (ex.subset_interior_succ _))
 have vb:∀ n : ℕ,∃(M : ℕ) (c:Fin M→ DC X) (idx:Fin M→ A.ι),
   (∀ m,(c m).source⊆(A.ch (idx m)).source) ∧
   (∀ m,(c m).cS (3 / 4)⊆U n) ∧
   ex.K n⊆⋃ m:Fin M,(c m).sS (1 / 4):=fun n =>
  q36 A (ex.compact n) D5 (ex.subset_interior_succ n)
 choose M_b c_b idx_b hcb_i hcb_U hcb_cov using vb
 let F_cum:∀ n : ℕ,Equiv (Σ j:Fin (n+1),Fin (M_b j.1)) (Fin (Fintype.card (Σ j:Fin (n+1),Fin (M_b j.1)))) :=
  fun n=>Fintype.equivFin _
 have v4:∀ n : ℕ,∃ v:SS E (U (n+1)),
   ∀(i:A.ι) (x:X),x∈U (n+1)→ x∈(A.ch i).source →
    (q4 (hb (n+1)) v).val i x = α.val i x:=fun n=>by
  have hW:D3 (B9 (U (n+1))) :=
   (ex.compact (n+2)).of_isClosed_subset Kh (closure_minimal interior_subset (ex.compact (n+2)).isClosed)
  obtain ⟨J⟩:=q24 A hW;exact q3n vd E (hb (n+1)) D6 (subset_univ _) hW J α
 choose v hv_dbar using v4
 let P_step:∀ n : ℕ,Type:=fun n =>
  { s:SS E (U (n+1)) // ∀(i:A.ι) (x:X),x∈U (n+1)→ x∈(A.ch i).source →
     (q4 (hb (n+1)) s).val i x = α.val i x }
 have hV:∀(n : ℕ) (prev:P_step n),∃ next:P_step (n+1),
   ∀(j:Fin (n+1)) (m:Fin (M_b j.1)) (x:X),
    x∈(c_b j.1 m).cS (1 / 2)→ ∀ a:Fin r,
    ‖next.1.val (idx_b j.1 m) x a - prev.1.val (idx_b j.1 m) x a‖ < (1 / 2:R0) ^ n:=fun n prev=>by
  let hU:SS E (U (n+1)) :=
   q00 (qe (h4 (Nat.le_succ (n+1))) (v (n+1))) prev.1
  have hE:∀ i x,x∈U (n+1)→ x∈(A.ch i).source→ (q4 (hb (n+1)) hU).val i x=0:=by
   intro i x hx h7;rw [q25 (hb (n+1)) _ prev.1 i hx h7,prev.2 i x hx h7]
   have vh:(q4 (hb (n+1)) (qe (h4 (Nat.le_succ (n+1))) (v (n+1)))).val i x = α.val i x:=by simpa [q4,qe] using hv_dbar (n+1) i x (h4 (Nat.le_succ (n+1)) hx) h7
   rw [vh,Lf]
  let f:HS E (interior (ex.K (n+2))):=hU.toHolo (hb (n+1)) hE
  let ho:Fin (Fintype.card (Σ j:Fin (n+1),Fin (M_b j.1)))→ DC X :=
   fun p=>c_b ((F_cum n).symm p).1.1 ((F_cum n).symm p).2
  let hl:Fin (Fintype.card (Σ j:Fin (n+1),Fin (M_b j.1)))→ A.ι :=
   fun p=>idx_b ((F_cum n).symm p).1.1 ((F_cum n).symm p).2
  have vg:∀ p,(ho p).source⊆(A.ch (hl p)).source:=fun p=>hcb_i _ _
  have vj:∀ p,(ho p).cS (3 / 4)⊆interior (ex.K (n+1)):=fun p =>
   (hcb_U _ _).trans (h4 (Nat.le_of_lt_succ ((F_cum n).symm p).1.2))
  obtain ⟨g,hg⟩:=q3w vd E ex n ho hl vg vj f (by positivity:(0:R0) < (1 / 2:R0) ^ n)
  let hp:SS E (U (n+2)):=q00 (v (n+1)) (g.toSmooth D5)
  have hK:∀ i x,x∈U (n+2)→ x∈(A.ch i).source→ (q4 (hb (n+2)) hp).val i x = α.val i x:=by
   intro i x hx h7
   rw [q25 (hb (n+2)) (v (n+1)) (g.toSmooth D5) i hx h7,
    hv_dbar (n+1) i x hx h7,HS.dbar_eq_zero (hb (n+2)) g i hx h7,Lg]
  refine ⟨⟨hp,hK⟩,fun j m x hx a => ?_⟩
  have hY:(F_cum n).symm (F_cum n ⟨j,m⟩)=⟨j,m⟩:=Equiv.symm_apply_apply _ _
  have hs:=hg (F_cum n ⟨j,m⟩) x (by dsimp only [ho];rw [hY];exact hx) a
  dsimp only [hl] at hs;rw [hY] at hs
  have hM:hp.val (idx_b j.1 m) x a - prev.1.val (idx_b j.1 m) x a =
    -(g.val (idx_b j.1 m) x a - f.val (idx_b j.1 m) x a):=by
   simp [hp,q00,f,SS.toHolo,HS.toSmooth,hU,qe];ring
  rw [hM,Li];exact hs
 let h0:∀ n : ℕ,P_step n:=Nat.rec ⟨v 0,hv_dbar 0⟩ (fun n prev=>T8 (hV n prev))
 have v2:∀(n : ℕ) (j:Fin (n+1)) (m:Fin (M_b j.1)) (x:X),
   x∈(c_b j.1 m).cS (1 / 2)→ ∀ a:Fin r,
   ‖(h0 (n+1)).1.val (idx_b j.1 m) x a - (h0 n).1.val (idx_b j.1 m) x a‖ < (1 / 2:R0) ^ n :=
  fun n=>T9 (hV n (h0 n))
 let h5:A.ι→ X→ ℕ→ (Fin r→ Y):=fun i x n =>
  @dite _ (x∈U (n+1)) (T7 _) (fun _=>(h0 n).1.val i x) (fun _=>0)
 have hm:∀(N₀ : ℕ) (m0:Fin (M_b N₀)),
   ∃ h3:Y→ (Fin r→ Y),
    (∀ a:Fin r,N4 Y (fun z=>h3 z a) (K0 (0:Y) (3 / 8))) ∧
    ∀(x:X),x∈(c_b N₀ m0).cS (1 / 2) →
     Zm (fun n=>h5 (idx_b N₀ m0) x n) Zn
      (𝓝 ((h0 N₀).1.val (idx_b N₀ m0) x+h3 ((c_b N₀ m0).tf x))):=by
  intro N₀ m0;let c0:=c_b N₀ m0;let i1:=idx_b N₀ m0;have v9:c0.cS (3 / 4)⊆U N₀ := hcb_U N₀ m0
  have hL:∀ k : ℕ,c0.cS (1 / 2)⊆U (N₀ + k+1):=fun k x hx =>
   h4 (by omega) (v9 (q3t c0 (by norm_num) hx))
  let ha : ℕ→ Y→ Fin r→ Y:=fun k z a =>
   (h0 (N₀ + k)).1.val i1 (c0.iv z) a - (h0 N₀).1.val i1 (c0.iv z) a
  have hT:∀(k : ℕ) (z:Y),z∈K1 (0:Y) (1 / 2)→ ∀ a:Fin r,
    ‖ha (k+1) z a - ha k z a‖ < (1 / 2:R0) ^ (N₀ + k):=fun k z hz a=>by
   have hx:c0.iv z∈c0.cS (1 / 2):=q0a c0 (by norm_num) hz
   have h1:=v2 (N₀ + k) ⟨N₀,by omega⟩ m0 (c0.iv z) hx a
   have hM:ha (k+1) z a - ha k z a =
     (h0 (N₀ + k+1)).1.val i1 (c0.iv z) a - (h0 (N₀ + k)).1.val i1 (c0.iv z) a:=by
    dsimp only [ha];rw [show N₀ + (k+1)=N₀ + k+1 by omega];ring
   rw [hM];exact h1
  let h3:Y→ Fin r→ Y:=fun z a=>atTop.limUnder (fun k=>ha k z a)
  have ht:∀ a:Fin r,
    (∀ z∈K1 (0:Y) (1 / 2),Zm (fun k=>ha k z a) Zn (𝓝 (h3 z a))) ∧
    TendstoUniformlyOn (fun k z=>ha k z a) (fun z=>h3 z a) Zn (K1 (0:Y) (1 / 2)) :=
   fun a=>q1t (fun k z hz=>hT k z hz a)
  have hR:∀(z:Y),z∈K1 (0:Y) (1 / 2)→ ∀ a:Fin r,
    Zm (fun k=>ha k z a) Zn (𝓝 (h3 z a)):=fun z hz a=>(ht a).1 z hz
  have hP:∀ a:Fin r,TendstoUniformlyOn (fun k z=>ha k z a) (fun z=>h3 z a)
    Zn (K1 (0:Y) (3 / 8)):=fun a =>
   (ht a).2.mono (K8 (by norm_num))
  have v1:∀(k : ℕ) (a:Fin r),N4 Y (fun z=>ha k z a) (K0 (0:Y) (1 / 2)):=fun k a=>by
   have hf:D4 (U (N₀ + 1)):=hb (N₀ + 1)
   let hG:SS E (U (N₀ + 1)) :=
    q00 (qe (h4 (by omega)) (h0 (N₀ + k)).1) (h0 N₀).1
   have vm:∀ i x,x∈U (N₀ + 1)→ x∈(A.ch i).source→ (q4 hf hG).val i x=0:=by
    intro i x hx h7;rw [q25 hf _ (h0 N₀).1 i hx h7,(h0 N₀).2 i x hx h7]
    have h1:(q4 hf (qe (h4 (by omega)) (h0 (N₀ + k)).1)).val i x = α.val i x:=by simpa [q4,qe] using (h0 (N₀ + k)).2 i x (h4 (by omega) hx) h7
    rw [h1,Lf]
   let ve:HS E (U (N₀ + 1)):=hG.toHolo hf vm
   have hJ:K0 (0:Y) (1 / 2)⊆Qc c0 (A.ch i1):=fun w hw=>by
    have hu:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
    have hX:=c0.mS hu;exact ⟨c0.iv w,⟨hcb_i N₀ m0 hX,hX⟩,c0.right_inv hu⟩
   have hD:MapsTo (q1 c0 (A.ch i1)) (K0 (0:Y) (1 / 2))
     ((A.ch i1).tf '' (U (N₀ + 1)∩(A.ch i1).source)):=fun w hw=>by
    have hu:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
    have hX:=c0.mS hu
    exact ⟨c0.iv w,⟨hL 0 (q0a c0 (by norm_num) (K4 hw)),hcb_i N₀ m0 hX⟩,rfl⟩
   refine ((ve.holo i1 a).comp ((q3 c0 (A.ch i1)).mono hJ) hD).congr fun w hw => ?_
   have hu:w∈K0 (0:Y) 1:=K7 (by norm_num) hw
   simp [ha,ve,SS.toHolo,hG,q00,qe,q1,Ky,
    (A.ch i1).left_inv (hcb_i N₀ m0 (c0.mS hu))]
  refine ⟨h3,fun a=>q1p (by norm_num:(0:R0) < 3 / 8) (by norm_num:(3 / 8:R0) < 1 / 2)
   (fun k=>v1 k a) (hP a),fun x hx => ?_⟩
  have vo:=q6 c0 (by norm_num) hx
  have vk:c0.tf x∈K1 (0:Y) (1 / 2):=Qw c0 hx;rw [tendsto_pi_nhds];intro a
  have v8:Zm (fun k=>h5 i1 x (k+N₀) a) Zn
    (𝓝 (((h0 N₀).1.val i1 x+h3 (c0.tf x)) a)):=by
   have he:(fun k=>h5 i1 x (k+N₀) a)=fun k=>(h0 N₀).1.val i1 x a+ha k (c0.tf x) a:=by
    ext k;dsimp only [h5]
    rw [show k+N₀ = N₀ + k by omega,Kp (hL k hx)];simp [ha,c0.left_inv vo]
   rw [he];exact tendsto_const_nhds.add (hR (c0.tf x) vk a)
  exact (tendsto_add_atTop_iff_nat N₀).mp v8
 have hI:∀(i:A.ι) (x:X),x∈(A.ch i).source →
   ∃ L:Fin r→ Y,Zm (fun n=>h5 i x n) Zn (𝓝 L):=by
  intro i x h7;obtain ⟨N₀,hv⟩:=mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x);obtain ⟨m0,v3⟩:=mem_iUnion.mp (hcb_cov N₀ hv);obtain ⟨h3,_,hN⟩:=hm N₀ m0
  have v6:x∈(c_b N₀ m0).cS (1 / 2):=Qr _ (by norm_num) v3
  have va:x∈(A.ch (idx_b N₀ m0)).source:=hcb_i N₀ m0 (q6 _ (by norm_num) v6)
  have hH:∀ n≥ N₀,x∈U (n+1):=fun n hn =>
   h4 (by omega) (ex.subset_interior_succ N₀ hv)
  have he:∀ᶠ n in Zn,h5 i x n=E.g i (idx_b N₀ m0) x*ᵥh5 (idx_b N₀ m0) x n:=by
   filter_upwards [Za N₀] with n hn
   dsimp only [h5];rw [Kp (hH n hn),Kp (hH n hn)];exact (h0 n).1.compat i (idx_b N₀ m0) x (hH n hn) h7 va
  have h8:M9 (fun v:Fin r→ Y=>E.g i (idx_b N₀ m0) x*ᵥv) :=
   continuous_pi fun a=>continuous_finsetSum W0 fun b _=>continuous_const.mul (continuous_apply b)
  exact ⟨E.g i (idx_b N₀ m0) x*ᵥ((h0 N₀).1.val (idx_b N₀ m0) x+h3 ((c_b N₀ m0).tf x)),
   ((h8.tendsto _).comp (hN x v6)).congr' (he.mono fun _ h=>h.symm)⟩
 let hj:A.ι→ X→ (Fin r→ Y):=fun i x=>atTop.limUnder (fun n=>h5 i x n)
 have hk:∀(i:A.ι) (x:X),x∈(A.ch i).source →
   Zm (fun n=>h5 i x n) Zn (𝓝 (hj i x)):=fun i x h7 =>
  tendsto_nhds_limUnder (hI i x h7)
 have hr:∀(i:A.ι) (x0:X),x0∈(A.ch i).source →
   ∃(N₀ : ℕ) (m0:Fin (M_b N₀)) (h3:Y→ Fin r→ Y),
    x0∈(c_b N₀ m0).sS (1 / 4) ∧
    (∀ a:Fin r,N4 Y (fun z=>h3 z a) (K0 (0:Y) (3 / 8))) ∧
    ∀ y∈(c_b N₀ m0).sS (3 / 8)∩(A.ch i).source,
     hj i y=(h0 N₀).1.val i y+E.g i (idx_b N₀ m0) y*ᵥh3 ((c_b N₀ m0).tf y):=by
  intro i x0 h6;obtain ⟨N₀,hv⟩:=mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x0);obtain ⟨m0,v3⟩:=mem_iUnion.mp (hcb_cov N₀ hv);obtain ⟨h3,hq,hN⟩:=hm N₀ m0
  refine ⟨N₀,m0,h3,v3,hq,fun y ⟨hQ,h9⟩ => ?_⟩
  have vf:y∈(c_b N₀ m0).cS (1 / 2):=Qr _ (by norm_num) hQ
  have hZ:y∈(A.ch (idx_b N₀ m0)).source:=hcb_i N₀ m0 (qf _ (by norm_num) hQ)
  have v0:∀ n≥ N₀,y∈U (n+1):=fun n hn =>
   h4 (by omega) (hcb_U N₀ m0 (Qr _ (by norm_num) hQ))
  have he:∀ᶠ n in Zn,h5 i y n=E.g i (idx_b N₀ m0) y*ᵥh5 (idx_b N₀ m0) y n:=by
   filter_upwards [Za N₀] with n hn
   dsimp only [h5];rw [Kp (v0 n hn),Kp (v0 n hn)];exact (h0 n).1.compat i (idx_b N₀ m0) y (v0 n hn) h9 hZ
  have h8:M9 (fun v:Fin r→ Y=>E.g i (idx_b N₀ m0) y*ᵥv) :=
   continuous_pi fun a=>continuous_finsetSum W0 fun b _=>continuous_const.mul (continuous_apply b)
  have vn:=((h8.tendsto _).comp (hN y vf)).congr' (he.mono fun _ h=>h.symm);have hM:=tendsto_nhds_unique (hk i y h9) vn;rw [hM,T2,← (h0 N₀).1.compat i (idx_b N₀ m0) y (v0 N₀ Zf) h9 hZ]
 let u:SS E W8 :=
  { val:=hj
    smooth:=fun i a=>by
     rintro _ ⟨x0,⟨_,h6⟩,rfl⟩;obtain ⟨N₀,m0,h3,hd,hq,hO⟩:=hr i x0 h6;let c0:=c_b N₀ m0;let i1:=idx_b N₀ m0;let O:=c0.sS (3 / 8)∩(A.ch i).source;have v7:D4 O:=(c0.iOs (3 / 8)).inter (A.ch i).iO
     have hc:x0∈O:=⟨q3o c0 (by norm_num) hd,h6⟩
     have hh:D4 ((A.ch i).tf '' (O∩(A.ch i).source)):=(A.ch i).tI v7
     have hC:O⊆U (N₀ + 1):=fun y hy =>
      h4 (by omega) (hcb_U N₀ m0 (Qr c0 (by norm_num) hy.1))
     have he:(fun w=>hj i ((A.ch i).iv w) a) =ᶠ[𝓝 ((A.ch i).tf x0)]
       fun w=>(h0 N₀).1.val i ((A.ch i).iv w) a +
        ∑ b:Fin r,E.g i i1 ((A.ch i).iv w) a b*h3 (q1 (A.ch i) c0 w) b:=by
      filter_upwards [hh.mem_nhds ⟨x0,⟨hc,h6⟩,rfl⟩] with w hw
      rcases hw with ⟨y,⟨hi,h9⟩,rfl⟩
      rw [(A.ch i).left_inv h9,hO y hi,q8 (A.ch i) c0 h9];rfl
     have h1:N7 R0 ∞ (fun w=>(h0 N₀).1.val i ((A.ch i).iv w) a) ((A.ch i).tf x0) :=
      ((h0 N₀).1.smooth i a).contDiffAt
       (((A.ch i).tI (hb (N₀ + 1))).mem_nhds ⟨x0,⟨hC hc,h6⟩,rfl⟩)
     have h2:N7 R0 ∞ (fun w=>∑ b:Fin r,E.g i i1 ((A.ch i).iv w) a b *
       h3 (q1 (A.ch i) c0 w) b) ((A.ch i).tf x0):=by
      have hS:N4 Y (fun w=>∑ b:Fin r,E.g i i1 ((A.ch i).iv w) a b *
        h3 (q1 (A.ch i) c0 w) b) ((A.ch i).tf '' (O∩(A.ch i).source)):=by
       refine DifferentiableOn.fun_sum fun b _ => ?_
       have hF:(A.ch i).tf '' (O∩(A.ch i).source)⊆Qc (A.ch i) (A.ch i1):=by rintro _ ⟨y,⟨hi,h9⟩,rfl⟩;exact q7 _ _ h9 (hcb_i N₀ m0 (qf c0 (by norm_num) hi.1))
       have hB:(A.ch i).tf '' (O∩(A.ch i).source)⊆Qc (A.ch i) c0:=by rintro _ ⟨y,⟨hi,h9⟩,rfl⟩;exact q7 _ _ h9 (qf c0 (by norm_num) hi.1)
       have hD:MapsTo (q1 (A.ch i) c0) ((A.ch i).tf '' (O∩(A.ch i).source)) (K0 (0:Y) (3 / 8)):=by rintro _ ⟨y,⟨hi,h9⟩,rfl⟩;rw [q8 (A.ch i) c0 h9];exact q12 c0 hi.1
       exact ((E.holo i i1 a b).mono hF).mul
        ((hq b).comp ((q3 (A.ch i) c0).mono hB) hD)
      exact (((hS.analyticOnNhd hh).contDiffOn (n := ∞) hh.uniqueDiffOn).restrict_scalars R0).contDiffAt
       (hh.mem_nhds ⟨x0,⟨hc,h6⟩,rfl⟩)
     exact ((h1.add h2).congr_of_eventuallyEq he).contDiffWithinAt
    compat:=fun i j x _ h7 vc=>by
     obtain ⟨N₀,hv⟩:=mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
     have he:∀ᶠ n in Zn,h5 i x n=E.g i j x*ᵥh5 j x n:=by
      filter_upwards [Za N₀] with n hn
      have v5:x∈U (n+1):=h4 (by omega) (ex.subset_interior_succ N₀ hv)
      dsimp only [h5];rw [Kp v5,Kp v5];exact (h0 n).1.compat i j x v5 h7 vc
     have h8:M9 (fun v:Fin r→ Y=>E.g i j x*ᵥv) :=
      continuous_pi fun a=>continuous_finsetSum W0 fun b _=>continuous_const.mul (continuous_apply b)
     exact tendsto_nhds_unique (hk i x h7)
      (((h8.tendsto _).comp (hk j x vc)).congr' (he.mono fun _ h=>h.symm)) }
 refine ⟨u,fun i x0 h6 => ?_⟩
 obtain ⟨N₀,m0,h3,hd,hq,hO⟩:=hr i x0 h6;let c0:=c_b N₀ m0;let i1:=idx_b N₀ m0;let O:=c0.sS (3 / 8)∩(A.ch i).source;have v7:D4 O:=(c0.iOs (3 / 8)).inter (A.ch i).iO
 have hc:x0∈O:=⟨q3o c0 (by norm_num) hd,h6⟩
 have hh:D4 ((A.ch i).tf '' (O∩(A.ch i).source)):=(A.ch i).tI v7
 have hC:O⊆U (N₀ + 1):=fun y hy =>
  h4 (by omega) (hcb_U N₀ m0 (Qr c0 (by norm_num) hy.1))
 ext a;simp only [q4,u]
 have he:(fun w=>hj i ((A.ch i).iv w) a) =ᶠ[𝓝 ((A.ch i).tf x0)]
   fun w=>(h0 N₀).1.val i ((A.ch i).iv w) a +
    ∑ b:Fin r,E.g i i1 ((A.ch i).iv w) a b*h3 (q1 (A.ch i) c0 w) b:=by
  filter_upwards [hh.mem_nhds ⟨x0,⟨hc,h6⟩,rfl⟩] with w hw
  rcases hw with ⟨y,⟨hi,h9⟩,rfl⟩
  rw [(A.ch i).left_inv h9,hO y hi,q8 (A.ch i) c0 h9];rfl
 have vl:N3 R0 (fun w=>(h0 N₀).1.val i ((A.ch i).iv w) a) ((A.ch i).tf x0) :=
  (((h0 N₀).1.smooth i a).contDiffAt
   (((A.ch i).tI (hb (N₀ + 1))).mem_nhds ⟨x0,⟨hC hc,h6⟩,rfl⟩)).differentiableAt (by simp)
 have hA:N3 Y (fun w=>∑ b:Fin r,E.g i i1 ((A.ch i).iv w) a b *
   h3 (q1 (A.ch i) c0 w) b) ((A.ch i).tf x0):=by
  refine DifferentiableAt.fun_sum fun b _ => ?_
  have hF:(A.ch i).tf x0∈Qc (A.ch i) (A.ch i1) :=
   q7 _ _ h6 (hcb_i N₀ m0 (qf c0 (by norm_num) hd))
  have hB:(A.ch i).tf x0∈Qc (A.ch i) c0 :=
   q7 _ _ h6 (qf c0 (by norm_num) hd)
  exact ((E.holo i i1 a b).differentiableAt ((Q5 _ _).mem_nhds hF)).mul
   (((hq b).differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [q8 (A.ch i) c0 h6];exact q12 c0 hc.1))).comp
    _ ((q3 (A.ch i) c0).differentiableAt ((Q5 _ _).mem_nhds hB)))
 rw [qg he,q44 vl (hA.restrictScalars R0),qy hA,La];exact Kv ((h0 N₀).2 i x0 (hC hc) h6) a
end MalgrangeSection
end
end MO259966.Malgrange
end S8
section FinalH1
open Matrix
open scoped ContDiff Manifold
private lemma q26 {X:Type} [G1 X] [G2 Y X]
  (c:MO259966.RiemannAtlas.DC X) :
  c.tf '' (W8∩c.source)=K0 (0:Y) 1:=by
 ext z;constructor
 · rintro ⟨x,⟨_,hx⟩,rfl⟩;exact c.tB hx
 · intro hz;exact ⟨c.iv z,⟨Lr _,c.mS hz⟩,c.right_inv hz⟩
theorem mo_259966_r1_h1:OMA.R_mo_259966_R1.H1:=by
 dsimp only [OMA.R_mo_259966_R1.H1];intro X _ _ _ _ _ _ h8 ι _ r b c ρ g hP α hα_sm hα_compat
 rcases hP with ⟨h6,hρ_pos,h1,h7,h3,h2,h4⟩
 let A:MO259966.RiemannAtlas.HA X :=
  { ι := ι
    cI:=inferInstance
    ch:=fun i =>
     { base:=b i,hbase:=h6 i,center:=c i,radius := ρ i,
       hradius:=hρ_pos i,hball:=h1 i }
    cover:=h7 }
 let E:MO259966.RiemannAtlas.HC A r :=
  { g:=g,holo:=h3,diag:=h2,cocycle:=h4 }
 let h9:MO259966.RiemannAtlas.HC.F0 E W8 :=
  { val := α
    smooth:=fun i a=>by rw [q26 (A.ch i)];exact hα_sm i a
    compat:=fun i j x _ h0 h5=>hα_compat i j x h0 h5 }
 obtain ⟨u,hu⟩:=MO259966.Malgrange.malgrange_dbar_surjective h8 E h9
 refine ⟨u.val,fun i a => ?_,fun i j x h0 h5=>u.compat i j x (Lr x) h0 h5,
  fun i x a h0=>Kv (hu i x h0) a⟩
 rw [← q26 (A.ch i)];exact u.smooth i a
end FinalH1

end

section -- mo-259966.R1.H2.lean.renamed (verbatim; 0 declarations already emitted)
section DbarSec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory
namespace MO259966.DbarCalc
def dbarC (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)
lemma dbar_congr_nhds {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    dbarC f z = dbarC g z := by
  simp only [dbarC, h.fderiv_eq]
lemma dbar_const (c z : ℂ) : dbarC (fun _ => c) z = 0 := by
  simp [dbarC]
lemma dbar_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarC (fun w => f w + g w) z = dbarC f z + dbarC g z := by
  simp only [dbarC, fderiv_fun_add hf hg, FunLike.coe_add, Pi.add_apply]
  ring
lemma dbar_sub {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarC (fun w => f w - g w) z = dbarC f z - dbarC g z := by
  simp only [dbarC, fderiv_fun_sub hf hg, FunLike.coe_sub, Pi.sub_apply]
  ring
lemma dbar_const_mul (c : ℂ) {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbarC (fun w => c * f w) z = c * dbarC f z := by
  have h1 : fderiv ℝ (fun w => c * f w) z =
      (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).comp (fderiv ℝ f z) := by
    have hsm : (fun w => c * f w) = fun w => (ContinuousLinearMap.mulLeftRight ℝ ℂ c 1) (f w) := by
      ext w; simp
    rw [hsm]
    exact ((ContinuousLinearMap.mulLeftRight ℝ ℂ c 1).hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simp only [dbarC, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mulLeftRight_apply,
    mul_one]
  ring
lemma dbar_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbarC (fun w => f w * g w) z = dbarC f z * g z + f z * dbarC g z := by
  have h : fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [dbarC, h, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbarC f z = 0 := by
  have hr : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    (hf.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ f z 1 = fderiv ℂ f z 1 := by rw [hr]; rfl
  have h2 : fderiv ℝ f z Complex.I = fderiv ℂ f z Complex.I := by rw [hr]; rfl
  have hI : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    have := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at this
    exact this
  simp only [dbarC, h1, h2, hI]
  ring_nf
  simp [Complex.I_sq]
lemma differentiableAt_complex_iff_dbar_eq_zero {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ DifferentiableAt ℝ f z ∧ dbarC f z = 0 := by
  constructor
  · intro hf
    exact ⟨hf.restrictScalars ℝ, dbar_eq_zero_of_differentiableAt hf⟩
  · rintro ⟨hfr, hd⟩
    set a : ℂ := fderiv ℝ f z 1
    have hI : fderiv ℝ f z Complex.I = Complex.I * a := by
      have h0 : a + Complex.I * fderiv ℝ f z Complex.I = 0 := by
        have := hd
        simp only [dbarC] at this
        have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp this).resolve_left h2
      have := congrArg (fun u => (-Complex.I) * u) h0
      simp only [mul_zero, mul_add, ← mul_assoc] at this
      have hII : -Complex.I * Complex.I = 1 := by simp
      rw [hII, one_mul] at this
      linear_combination this
    let L : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) a
    have hEq : fderiv ℝ f z = L.restrictScalars ℝ := by
      ext w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      conv_lhs => rw [hw]
      change fderiv ℝ f z (w.re • (1 : ℂ) + w.im • Complex.I) = L w
      simp only [map_add, map_smul, L, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, hI, a]
      conv_rhs => rw [hw]
      simp only [Complex.real_smul]
      ring
    have hfd : HasFDerivAt f L z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have h0 := hfr.hasFDerivAt
      rw [hEq, hasFDerivAt_iff_isLittleO_nhds_zero] at h0
      exact h0
    exact hfd.differentiableAt
lemma dbar_comp_holomorphic {f φ : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (φ z)) (hφ : DifferentiableAt ℂ φ z) :
    dbarC (f ∘ φ) z = star (deriv φ z) * dbarC f (φ z) := by
  have hφr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have hcomp : fderiv ℝ (f ∘ φ) z = (fderiv ℝ f (φ z)).comp (fderiv ℝ φ z) :=
    (hf.hasFDerivAt.comp z (hφ.restrictScalars ℝ).hasFDerivAt).fderiv
  set a : ℂ := deriv φ z
  have h1 : fderiv ℝ φ z 1 = a := by
    rw [hφr]
    change fderiv ℂ φ z 1 = a
    rw [hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a]
  have h2 : fderiv ℝ φ z Complex.I = Complex.I * a := by
    rw [hφr]
    change fderiv ℂ φ z Complex.I = Complex.I * a
    have hm := (fderiv ℂ φ z).map_smul Complex.I (1 : ℂ)
    simp only [smul_eq_mul, mul_one] at hm
    rw [hm, hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a]
  have ha1 : a = a.re • (1 : ℂ) + a.im • Complex.I := by
    simp [Complex.real_smul, Complex.re_add_im]
  have ha2 : Complex.I * a = (-a.im) • (1 : ℂ) + a.re • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hf1 : fderiv ℝ (f ∘ φ) z 1 = (a.re : ℂ) * fderiv ℝ f (φ z) 1 +
      (a.im : ℂ) * fderiv ℝ f (φ z) Complex.I := by
    rw [hcomp, ContinuousLinearMap.comp_apply, h1, ha1, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hf2 : fderiv ℝ (f ∘ φ) z Complex.I = (-a.im : ℂ) * fderiv ℝ f (φ z) 1 +
      (a.re : ℂ) * fderiv ℝ f (φ z) Complex.I := by
    rw [hcomp, ContinuousLinearMap.comp_apply, h2, ha2, map_add, map_smul, map_smul]
    simp [Complex.real_smul]
  have hstar : star a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  simp only [dbarC, hf1, hf2, hstar]
  ring_nf
  simp [Complex.I_sq]
  ring
lemma abs_det_fderiv_real_of_differentiableAt {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℂ φ z) :
    |(fderiv ℝ φ z).det| = ‖deriv φ z‖ ^ 2 := by
  set a : ℂ := deriv φ z
  have hφr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ :=
    (hφ.hasFDerivAt.restrictScalars ℝ).fderiv
  have happly : ∀ w : ℂ, fderiv ℝ φ z w = a * w := by
    intro w
    rw [hφr]
    change fderiv ℂ φ z w = a * w
    rw [hφ.hasDerivAt.hasFDerivAt.fderiv]
    simp [a, mul_comm]
  have hdet : (fderiv ℝ φ z).det = ‖a‖ ^ 2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI]
    have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
        (fderiv ℝ φ z).toLinearMap = Matrix.of ![![a.re, -a.im], ![a.im, a.re]] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LinearMap.toMatrix_apply, Complex.basisOneI, happly]
    rw [hmat, Matrix.det_fin_two_of]
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hdet, abs_of_nonneg (sq_nonneg _)]
end MO259966.DbarCalc
end
end DbarSec
section RASec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc
namespace MO259966.RiemannAtlas
section Topology
lemma locallyCompactSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyCompactSpace X :=
  ChartedSpace.locallyCompactSpace ℂ X
lemma locallyConnectedSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyConnectedSpace X :=
  ChartedSpace.locallyConnectedSpace ℂ X
lemma locallyPathConnectedSpace_surface {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] :
    LocallyPathConnectedSpace X :=
  ChartedSpace.locallyPathConnectedSpace ℂ X
lemma sigmaCompactSpace_surface {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    [ChartedSpace ℂ X] : SigmaCompactSpace X := by
  have : LocallyCompactSpace X := locallyCompactSpace_surface
  infer_instance
lemma regularSpace_surface {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] :
    RegularSpace X := by
  have : LocallyCompactSpace X := locallyCompactSpace_surface
  infer_instance
lemma no_compact_open_nonempty {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (hnc : ¬ IsCompact (Set.univ : Set X))
    {U : Set X} (hUo : IsOpen U) (hUc : IsCompact U) (hUne : U.Nonempty) : False := by
  have hclopen : IsClopen U := ⟨hUc.isClosed, hUo⟩
  have huniv : U = Set.univ := hclopen.eq_univ hUne
  rw [huniv] at hUc
  exact hnc hUc
lemma closure_connectedComponentIn_inter {X : Type} [TopologicalSpace X] {F : Set X} {x : X}
    (hx : x ∈ F) :
    closure (connectedComponentIn F x) ∩ F = connectedComponentIn F x := by
  apply Set.Subset.antisymm
  · have hpre : IsPreconnected (closure (connectedComponentIn F x) ∩ F) :=
      isPreconnected_connectedComponentIn.subset_closure
        (Set.subset_inter subset_closure (connectedComponentIn_subset F x)) Set.inter_subset_left
    exact hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩
      Set.inter_subset_right
  · exact Set.subset_inter subset_closure (connectedComponentIn_subset F x)
lemma exists_mem_diff_closure_of_connectedComponent {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] (hnc : ¬ IsCompact (Set.univ : Set X))
    {W W' : Set X} (hW'o : IsOpen W') (hsub : closure W ⊆ W') (hWc : IsCompact (closure W))
    {x : X} (hx : x ∈ W') :
    ∃ y ∈ connectedComponentIn W' x, y ∉ closure W := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  by_contra hall
  push Not at hall
  let C : Set X := connectedComponentIn W' x
  have hCo : IsOpen C := hW'o.connectedComponentIn
  have hCne : C.Nonempty := ⟨x, mem_connectedComponentIn hx⟩
  have hCsub : C ⊆ closure W := fun y hy => hall y hy
  have hcl_sub : closure C ⊆ closure W := closure_minimal hCsub isClosed_closure
  have hCclosed : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    have hinter := closure_connectedComponentIn_inter hx
    have heq : closure C ∩ W' = closure C := Set.inter_eq_left.mpr (hcl_sub.trans hsub)
    rw [← heq]
    exact hinter.subset
  exact no_compact_open_nonempty hnc hCo (hWc.of_isClosed_subset hCclosed hCsub) hCne
def rungeHull {X : Type} [TopologicalSpace X] (K : Set X) : Set X :=
  K ∪ {x ∈ Kᶜ | IsCompact (closure (connectedComponentIn Kᶜ x))}
lemma subset_rungeHull {X : Type} [TopologicalSpace X] (K : Set X) : K ⊆ rungeHull K :=
  Set.subset_union_left
lemma mem_compl_rungeHull_iff {X : Type} [TopologicalSpace X] (K : Set X) (x : X) :
    x ∈ (rungeHull K)ᶜ ↔ x ∈ Kᶜ ∧ ¬ IsCompact (closure (connectedComponentIn Kᶜ x)) := by
  simp only [rungeHull, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and]
  tauto
lemma isClosed_rungeHull {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {K : Set X} (hK : IsClosed K) : IsClosed (rungeHull K) := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  rw [mem_compl_rungeHull_iff] at hx
  refine ⟨connectedComponentIn Kᶜ x, ?_, hK.isOpen_compl.connectedComponentIn,
    mem_connectedComponentIn hx.1⟩
  intro y hy
  rw [mem_compl_rungeHull_iff]
  have heq : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy
  exact ⟨connectedComponentIn_subset Kᶜ x hy, heq ▸ hx.2⟩
lemma isCompact_rungeHull {X : Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    IsCompact (rungeHull K) := by
  have hlc_c : LocallyCompactSpace X := locallyCompactSpace_surface
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  have hreg : RegularSpace X := regularSpace_surface
  obtain ⟨U, hUo, hKU, _, hUc⟩ := exists_open_between_and_isCompact_closure hK isOpen_univ (Set.subset_univ K)
  have hfr_eq : frontier U = closure U \ U := by rw [frontier, hUo.interior_eq]
  have hcomp_dich : ∀ x ∈ Kᶜ, connectedComponentIn Kᶜ x ⊆ U ∨
      ∃ y ∈ frontier U, y ∈ connectedComponentIn Kᶜ x := by
    intro x hx
    let C : Set X := connectedComponentIn Kᶜ x
    by_cases hsub : C ⊆ U
    · exact Or.inl hsub
    · right
      by_contra hno
      push Not at hno
      have hdisj : C ⊆ U ∪ (closure U)ᶜ := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · right
          intro hcl
          exact hno z (hfr_eq ▸ ⟨hcl, hzU⟩) hz
      have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
      have hne_out : (C ∩ (closure U)ᶜ).Nonempty := by
        obtain ⟨z, hzC, hznotU⟩ := Set.not_subset.mp hsub
        refine ⟨z, hzC, ?_⟩
        intro hcl; exact hno z (hfr_eq ▸ ⟨hcl, hznotU⟩) hzC
      have hC_sub_out : C ⊆ (closure U)ᶜ := by
        intro z hz
        by_contra hcl
        have hzU : z ∈ U := by
          rcases hdisj hz with h1 | h2
          · exact h1
          · exact False.elim (hcl h2)
        have hsep := hpre U (closure U)ᶜ hUo isClosed_closure.isOpen_compl hdisj ⟨z, hz, hzU⟩ hne_out
        obtain ⟨w, _, hwU, hwnot⟩ := hsep
        exact hwnot (subset_closure hwU)
      have hcl_C : closure C ⊆ Kᶜ := by
        have h1 : C ⊆ Uᶜ := hC_sub_out.trans (Set.compl_subset_compl.mpr subset_closure)
        exact (closure_minimal h1 hUo.isClosed_compl).trans (Set.compl_subset_compl.mpr hKU)
      have hCclosed : IsClosed C := by
        rw [← closure_subset_iff_isClosed]
        have hinter := closure_connectedComponentIn_inter hx
        have heq : closure C ∩ Kᶜ = closure C := Set.inter_eq_left.mpr hcl_C
        rw [← heq]; exact hinter.subset
      have hCo : IsOpen C := hK.isClosed.isOpen_compl.connectedComponentIn
      have hclopen : IsClopen C := ⟨hCclosed, hCo⟩
      have huniv : C = Set.univ := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
      obtain ⟨k, hk⟩ := hKne
      have hk_in : k ∈ C := by rw [huniv]; trivial
      exact connectedComponentIn_subset Kᶜ x hk_in hk
  have hfr_sub : frontier U ⊆ Kᶜ := fun y hy hk => (hfr_eq ▸ hy).2 (hKU hk)
  have hfr_comp : IsCompact (frontier U) := by
    rw [hfr_eq]
    exact hUc.of_isClosed_subset (isClosed_closure.inter hUo.isClosed_compl) Set.inter_subset_left
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hfr_comp.elim_finite_subcover_image
    (c := fun y => connectedComponentIn Kᶜ y)
    (fun y _ => hK.isClosed.isOpen_compl.connectedComponentIn)
    (fun y hy => Set.mem_biUnion hy (mem_connectedComponentIn (hfr_sub hy)))
  let F_comp : Set X := {y ∈ F | IsCompact (closure (connectedComponentIn Kᶜ y))}
  have hF_comp_fin : F_comp.Finite := hF_fin.subset (fun _ hy => hy.1)
  let Big : Set X := closure U ∪ ⋃ y ∈ F_comp, closure (connectedComponentIn Kᶜ y)
  have hBig_comp : IsCompact Big :=
    hUc.union (hF_comp_fin.isCompact_biUnion fun _ hy => hy.2)
  have hsub_Big : rungeHull K ⊆ Big := by
    intro x hx
    rcases hx with hxK | ⟨hxKc, hxcomp⟩
    · exact Or.inl (subset_closure (hKU hxK))
    · rcases hcomp_dich x hxKc with hsubU | ⟨y, hyfr, hyC⟩
      · exact Or.inl (subset_closure (hsubU (mem_connectedComponentIn hxKc)))
      · obtain ⟨y₀, hy₀F, hy_in⟩ := Set.mem_iUnion₂.mp (hF_cov hyfr)
        have heq1 : connectedComponentIn Kᶜ x = connectedComponentIn Kᶜ y := connectedComponentIn_eq hyC
        have heq2 : connectedComponentIn Kᶜ y₀ = connectedComponentIn Kᶜ y := connectedComponentIn_eq hy_in
        have heq : connectedComponentIn Kᶜ y₀ = connectedComponentIn Kᶜ x := heq2.trans heq1.symm
        have hy₀_comp : y₀ ∈ F_comp := ⟨hy₀F, heq.symm ▸ hxcomp⟩
        refine Or.inr (Set.mem_biUnion hy₀_comp ?_)
        rw [heq]
        exact subset_closure (mem_connectedComponentIn hxKc)
  exact hBig_comp.of_isClosed_subset (isClosed_rungeHull hK.isClosed) hsub_Big
lemma connectedComponentIn_compl_rungeHull {X : Type} [TopologicalSpace X] {K : Set X} {x : X}
    (hx : x ∈ (rungeHull K)ᶜ) :
    connectedComponentIn (rungeHull K)ᶜ x = connectedComponentIn Kᶜ x ∧
    ¬ IsCompact (closure (connectedComponentIn (rungeHull K)ᶜ x)) := by
  have hx' := (mem_compl_rungeHull_iff K x).mp hx
  have hsub : connectedComponentIn Kᶜ x ⊆ (rungeHull K)ᶜ := by
    intro y hy
    rw [mem_compl_rungeHull_iff]
    exact ⟨connectedComponentIn_subset Kᶜ x hy, connectedComponentIn_eq hy ▸ hx'.2⟩
  have heq : connectedComponentIn (rungeHull K)ᶜ x = connectedComponentIn Kᶜ x := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_mono x (Set.compl_subset_compl.mpr (subset_rungeHull K))
    · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx'.1) hsub
  exact ⟨heq, heq ▸ hx'.2⟩
lemma rungeHull_component_meets_outside {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {K W W' : Set X} (hK : IsCompact K)
    (hW'o : IsOpen W') (hWW' : closure W ⊆ W')
    (hWc : IsCompact (closure W)) {x : X} (hx : x ∈ W' \ rungeHull K) :
    ∃ y ∈ connectedComponentIn (W' \ rungeHull K) x, y ∉ closure W := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  by_contra hall
  push Not at hall
  let H : Set X := rungeHull K
  let C : Set X := connectedComponentIn (W' \ H) x
  have hH_closed : IsClosed H := isClosed_rungeHull hK.isClosed
  have hCo : IsOpen C := (hW'o.sdiff hH_closed).connectedComponentIn
  have hCsub : C ⊆ closure W := fun y hy => hall y hy
  have hcl_C : closure C ⊆ closure W := closure_minimal hCsub isClosed_closure
  have hC_eq_H : C = connectedComponentIn Hᶜ x := by
    apply Set.Subset.antisymm
    · exact connectedComponentIn_mono x (Set.sdiff_subset_compl W' H)
    · have hcl_inter : closure C ∩ Hᶜ = C := by
        have h1 : closure C ∩ (W' \ H) = C := closure_connectedComponentIn_inter hx
        have h2 : closure C ∩ Hᶜ = closure C ∩ (W' \ H) := by
          ext z; constructor
          · rintro ⟨hzcl, hzH⟩; exact ⟨hzcl, hWW' (hcl_C hzcl), hzH⟩
          · rintro ⟨hzcl, _, hzH⟩; exact ⟨hzcl, hzH⟩
        rw [h2, h1]
      have hpre : IsPreconnected (connectedComponentIn Hᶜ x) := isPreconnected_connectedComponentIn
      intro z hz
      by_contra hzC
      have hdisj : connectedComponentIn Hᶜ x ⊆ C ∪ (closure C)ᶜ := by
        intro w hw
        by_cases hwC : w ∈ C
        · exact Or.inl hwC
        · right; intro hwcl
          exact hwC (hcl_inter ▸ ⟨hwcl, connectedComponentIn_subset Hᶜ x hw⟩)
      have hsep := hpre C (closure C)ᶜ hCo isClosed_closure.isOpen_compl hdisj
        ⟨x, mem_connectedComponentIn hx.2, mem_connectedComponentIn hx⟩
        ⟨z, hz, fun hzcl => hzC (hcl_inter ▸ ⟨hzcl, connectedComponentIn_subset Hᶜ x hz⟩)⟩
      obtain ⟨w, _, hwC, hwnot⟩ := hsep
      exact hwnot (subset_closure hwC)
  have hcomp_cl : IsCompact (closure (connectedComponentIn Hᶜ x)) := by
    rw [← hC_eq_H]
    exact hWc.of_isClosed_subset isClosed_closure hcl_C
  exact (connectedComponentIn_compl_rungeHull hx.2).2 hcomp_cl
structure RungeExhaustion (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] where
  K : ℕ → Set X
  compact : ∀ n, IsCompact (K n)
  nonempty : ∀ n, (K n).Nonempty
  runge : ∀ n, rungeHull (K n) = K n
  subset_interior_succ : ∀ n, K n ⊆ interior (K (n + 1))
  iUnion_eq : ⋃ n, K n = Set.univ
lemma rungeHull_idempotent {X : Type} [TopologicalSpace X] (K : Set X) :
    rungeHull (rungeHull K) = rungeHull K := by
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hnot
    rcases hx with hx1 | ⟨hx1, hx2⟩
    · exact hnot hx1
    · exact (connectedComponentIn_compl_rungeHull hx1).2 hx2
  · exact subset_rungeHull _
lemma exists_rungeExhaustion {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] : Nonempty (RungeExhaustion X) := by
  have hlc : LocallyCompactSpace X := locallyCompactSpace_surface
  have hsc : SigmaCompactSpace X := sigmaCompactSpace_surface
  let ce : CompactExhaustion X := CompactExhaustion.choice X
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hstep : ∀ S : Set X, IsCompact S → ∃ m : ℕ, S ⊆ interior (ce m) := by
    intro S hS
    have hcov : S ⊆ ⋃ m : ℕ, interior (ce m) := by
      intro x _
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨m + 1, ce.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover (fun m => interior (ce m))
      (fun _ => isOpen_interior) hcov
    let M : ℕ := F.sup id
    refine ⟨M, fun x hx => ?_⟩
    obtain ⟨m, hmF, hxm⟩ := Set.mem_iUnion₂.mp (hF hx)
    have hle : m ≤ M := Finset.le_sup (f := id) hmF
    exact interior_mono (ce.subset hle) hxm
  let stepFn : ℕ → ℕ := fun k =>
    max (k + 1) (Classical.choose (hstep (rungeHull (ce k ∪ {x₀}))
      (isCompact_rungeHull ((ce.isCompact k).union isCompact_singleton) ⟨x₀, Or.inr rfl⟩)))
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ k => stepFn k)
  let K : ℕ → Set X := fun n => rungeHull (ce (idx n) ∪ {x₀})
  have hbase_comp : ∀ n, IsCompact (ce (idx n) ∪ {x₀}) := fun n =>
    (ce.isCompact (idx n)).union isCompact_singleton
  have hbase_ne : ∀ n, (ce (idx n) ∪ {x₀}).Nonempty := fun _ => ⟨x₀, Or.inr rfl⟩
  have hidx_ge : ∀ n, n ≤ idx n := by
    intro n; induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change n + 1 ≤ max (idx n + 1) _
      exact le_trans (Nat.succ_le_succ ih) (le_max_left _ _)
  refine ⟨{
    K := K
    compact := fun n => isCompact_rungeHull (hbase_comp n) (hbase_ne n)
    nonempty := fun n => (hbase_ne n).mono (subset_rungeHull _)
    runge := fun n => rungeHull_idempotent _
    subset_interior_succ := fun n => by
      have h1 : K n ⊆ interior (ce (Classical.choose (hstep (K n)
          (isCompact_rungeHull (hbase_comp n) (hbase_ne n))))) :=
        Classical.choose_spec (hstep (K n) (isCompact_rungeHull (hbase_comp n) (hbase_ne n)))
      have hle : Classical.choose (hstep (K n)
          (isCompact_rungeHull (hbase_comp n) (hbase_ne n))) ≤ idx (n + 1) :=
        le_max_right _ _
      exact h1.trans (interior_mono ((ce.subset hle).trans
        (Set.subset_union_left.trans (subset_rungeHull _))))
    iUnion_eq := by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (ce.iUnion_eq.symm ▸ Set.mem_univ x)
      exact ⟨m, subset_rungeHull _ (Or.inl (ce.subset (hidx_ge m) hm))⟩
  }⟩
end Topology
structure DiscChart (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  base : OpenPartialHomeomorph X ℂ
  hbase : base ∈ atlas ℂ X
  center : ℂ
  radius : ℝ
  hradius : 0 < radius
  hball : Metric.closedBall center radius ⊆ base.target
namespace DiscChart
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
def source (c : DiscChart X) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.ball c.center c.radius
def subSource (c : DiscChart X) (ρ : ℝ) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.ball c.center (ρ * c.radius)
def closedSubSource (c : DiscChart X) (ρ : ℝ) : Set X :=
  c.base.source ∩ c.base ⁻¹' Metric.closedBall c.center (ρ * c.radius)
def toFun (c : DiscChart X) (x : X) : ℂ :=
  (c.base x - c.center) / (c.radius : ℂ)
def invFun (c : DiscChart X) (z : ℂ) : X :=
  c.base.symm (c.center + (c.radius : ℂ) * z)
lemma isOpen_source (c : DiscChart X) : IsOpen c.source :=
  c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source Metric.isOpen_ball
lemma isOpen_subSource (c : DiscChart X) (ρ : ℝ) : IsOpen (c.subSource ρ) :=
  c.base.continuousOn_toFun.isOpen_inter_preimage c.base.open_source Metric.isOpen_ball
lemma toFun_mem_ball (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    c.toFun x ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_one c.hradius]
  simpa [source, Metric.mem_ball, dist_eq_norm] using hx.2
lemma mem_source_of_invFun (c : DiscChart X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c.invFun z ∈ c.source := by
  have hmem_ball : c.center + (c.radius : ℂ) * z ∈ Metric.ball c.center c.radius := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg c.hradius.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [c.hradius]
  have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
    c.hball (Metric.ball_subset_closedBall hmem_ball)
  refine ⟨c.base.map_target hmem_tgt, ?_⟩
  simp only [Set.mem_preimage, invFun, c.base.right_inv hmem_tgt]
  exact hmem_ball
lemma left_inv (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    c.invFun (c.toFun x) = x := by
  unfold invFun toFun
  have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
  have h1 : c.center + (c.radius : ℂ) * ((c.base x - c.center) / (c.radius : ℂ)) = c.base x := by
    field_simp [hr]; ring
  rw [h1]
  exact c.base.left_inv hx.1
lemma right_inv (c : DiscChart X) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c.toFun (c.invFun z) = z := by
  have hmem_ball : c.center + (c.radius : ℂ) * z ∈ Metric.ball c.center c.radius := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg c.hradius.le]
    have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    nlinarith [c.hradius]
  have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
    c.hball (Metric.ball_subset_closedBall hmem_ball)
  unfold toFun invFun
  rw [c.base.right_inv hmem_tgt]
  have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
  field_simp [hr]
  ring
lemma continuousOn_toFun (c : DiscChart X) : ContinuousOn c.toFun c.source := by
  unfold toFun
  exact ((c.base.continuousOn_toFun.mono Set.inter_subset_left).sub continuousOn_const).div_const _
lemma continuousOn_invFun (c : DiscChart X) : ContinuousOn c.invFun (Metric.closedBall (0 : ℂ) 1) := by
  unfold invFun
  refine c.base.continuousOn_invFun.comp
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun z hz => ?_
  apply c.hball
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le]
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  nlinarith [c.hradius]
lemma isCompact_closure_source [T2Space X] (c : DiscChart X) : IsCompact (closure c.source) := by
  have hK : IsCompact (c.invFun '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn c.continuousOn_invFun
  have hsub : c.source ⊆ c.invFun '' Metric.closedBall (0 : ℂ) 1 := fun x hx =>
    ⟨c.toFun x, Metric.ball_subset_closedBall (c.toFun_mem_ball hx), c.left_inv hx⟩
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
lemma isCompact_closedSubSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    IsCompact (c.closedSubSource ρ) := by
  have heq : c.closedSubSource ρ = c.invFun '' Metric.closedBall (0 : ℂ) ρ := by
    ext x; constructor
    · intro hx
      refine ⟨c.toFun x, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, toFun, norm_div, Complex.norm_real,
          Real.norm_of_nonneg c.hradius.le, div_le_iff₀ c.hradius]
        simpa [closedSubSource, Metric.mem_closedBall, dist_eq_norm] using hx.2
      · unfold invFun toFun
        have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
        have h1 : c.center + (c.radius : ℂ) * ((c.base x - c.center) / (c.radius : ℂ)) = c.base x := by
          field_simp [hr]; ring
        rw [h1]; exact c.base.left_inv hx.1
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hcb : c.center + (c.radius : ℂ) * z ∈ Metric.closedBall c.center (ρ * c.radius) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg c.hradius.le]
        nlinarith [c.hradius]
      have hmem_tgt : c.center + (c.radius : ℂ) * z ∈ c.base.target :=
        c.hball (Metric.closedBall_subset_closedBall (by nlinarith [c.hradius]) hcb)
      refine ⟨c.base.map_target hmem_tgt, ?_⟩
      simp only [Set.mem_preimage, invFun, c.base.right_inv hmem_tgt]
      exact hcb
  rw [heq]
  exact (isCompact_closedBall (0 : ℂ) ρ).image_of_continuousOn
    (c.continuousOn_invFun.mono (Metric.closedBall_subset_closedBall hρ1))
lemma toFun_image_open (c : DiscChart X) {U : Set X} (hUo : IsOpen U) :
    IsOpen (c.toFun '' (U ∩ c.source)) := by
  have heq : c.toFun '' (U ∩ c.source) = Metric.ball (0 : ℂ) 1 ∩ c.invFun ⁻¹' U := by
    ext z; constructor
    · rintro ⟨x, ⟨hxU, hxS⟩, rfl⟩
      exact ⟨c.toFun_mem_ball hxS, by simp [Set.mem_preimage, c.left_inv hxS, hxU]⟩
    · rintro ⟨hz, hzU⟩
      exact ⟨c.invFun z, ⟨hzU, c.mem_source_of_invFun hz⟩, c.right_inv hz⟩
  rw [heq]
  exact (c.continuousOn_invFun.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
    Metric.isOpen_ball hUo
lemma toFun_mem_ball_iff (c : DiscChart X) {ρ : ℝ} {x : X} (hx : x ∈ c.source) :
    c.toFun x ∈ Metric.ball (0 : ℂ) ρ ↔ x ∈ c.subSource ρ := by
  rw [Metric.mem_ball, dist_zero_right, toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_iff₀ c.hradius]
  simp only [subSource, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
    hx.1, true_and]
def shrink (c : DiscChart X) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : DiscChart X where
  base := c.base
  hbase := c.hbase
  center := c.center
  radius := ρ * c.radius
  hradius := mul_pos hρ0 c.hradius
  hball := (Metric.closedBall_subset_closedBall (by nlinarith [c.hradius])).trans c.hball
lemma exists_discChart_subset [T2Space X] {x : X} {O : Set X} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ c : DiscChart X, x ∈ c.source ∧ c.toFun x = 0 ∧ closure c.source ⊆ O := by
  let e := chartAt ℂ x
  have he_src : x ∈ e.source := mem_chart_source ℂ x
  have he_mem : e ∈ atlas ℂ X := chart_mem_atlas ℂ x
  have hO_im : IsOpen (e.target ∩ e.symm ⁻¹' O) :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hOo
  have hex_mem : e x ∈ e.target ∩ e.symm ⁻¹' O :=
    ⟨e.map_source he_src, by simp [Set.mem_preimage, e.left_inv he_src, hxO]⟩
  obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp hO_im (e x) hex_mem
  have hcb_sub : Metric.closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrsub
  let c : DiscChart X :=
    { base := e, hbase := he_mem, center := e x, radius := r / 2,
      hradius := by positivity, hball := hcb_sub.trans Set.inter_subset_left }
  refine ⟨c, ⟨he_src, ?_⟩, by simp [toFun, c], ?_⟩
  · change e x ∈ Metric.ball (e x) (r / 2)
    exact Metric.mem_ball_self (by positivity)
  have hK : IsCompact (c.invFun '' Metric.closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn c.continuousOn_invFun
  have hsubK : c.source ⊆ c.invFun '' Metric.closedBall (0 : ℂ) 1 := fun y hy =>
    ⟨c.toFun y, Metric.ball_subset_closedBall (c.toFun_mem_ball hy), c.left_inv hy⟩
  refine (closure_minimal hsubK hK.isClosed).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hmem : e x + ((r / 2 : ℝ) : ℂ) * z ∈ Metric.closedBall (e x) (r / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    nlinarith
  exact (hcb_sub hmem).2
def transDom (c₁ c₂ : DiscChart X) : Set ℂ :=
  c₁.toFun '' (c₂.source ∩ c₁.source)
def transMap (c₁ c₂ : DiscChart X) (z : ℂ) : ℂ :=
  c₂.toFun (c₁.invFun z)
lemma isOpen_transDom (c₁ c₂ : DiscChart X) : IsOpen (transDom c₁ c₂) :=
  c₁.toFun_image_open c₂.isOpen_source
lemma mem_transDom_of_mem (c₁ c₂ : DiscChart X) {x : X} (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    c₁.toFun x ∈ transDom c₁ c₂ :=
  ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
lemma transMap_eq (c₁ c₂ : DiscChart X) {x : X} (hx₁ : x ∈ c₁.source) :
    transMap c₁ c₂ (c₁.toFun x) = c₂.toFun x := by
  simp [transMap, c₁.left_inv hx₁]
lemma transMap_mapsTo (c₁ c₂ : DiscChart X) :
    Set.MapsTo (transMap c₁ c₂) (transDom c₁ c₂) (transDom c₂ c₁) := by
  rintro _ ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  rw [transMap_eq c₁ c₂ hx₁]
  exact ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
lemma transMap_left_inv (c₁ c₂ : DiscChart X) {z : ℂ} (hz : z ∈ transDom c₁ c₂) :
    transMap c₂ c₁ (transMap c₁ c₂ z) = z := by
  rcases hz with ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  rw [transMap_eq c₁ c₂ hx₁, transMap_eq c₂ c₁ hx₂]
lemma transMap_differentiableOn [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ : DiscChart X) :
    DifferentiableOn ℂ (transMap c₁ c₂) (transDom c₁ c₂) := by
  have hcomp := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, ℂ)) c₁.hbase c₂.hbase
  have hcd : ContDiffOn ℂ ω (c₂.base ∘ c₁.base.symm) (c₁.base.symm.trans c₂.base).source := by
    simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
  intro z hz
  rcases hz with ⟨x, ⟨hx₂, hx₁⟩, rfl⟩
  have h1 : c₁.center + (c₁.radius : ℂ) * c₁.toFun x = c₁.base x := by
    unfold toFun
    have hr : (c₁.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c₁.hradius.ne'
    field_simp [hr]; ring
  have hmem_src : c₁.base x ∈ (c₁.base.symm.trans c₂.base).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, c₁.base.left_inv hx₁.1]
    exact ⟨c₁.base.map_source hx₁.1, hx₂.1⟩
  have hdiff_base : DifferentiableAt ℂ (c₂.base ∘ c₁.base.symm) (c₁.base x) :=
    (hcd.contDiffAt ((c₁.base.symm.trans c₂.base).open_source.mem_nhds hmem_src)).differentiableAt (by simp)
  have haff : DifferentiableAt ℂ (fun w : ℂ => c₁.center + (c₁.radius : ℂ) * w) (c₁.toFun x) :=
    (differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id)
  have hcomp_at : DifferentiableAt ℂ (fun w : ℂ => c₂.base (c₁.base.symm (c₁.center + (c₁.radius : ℂ) * w)))
      (c₁.toFun x) := by
    rw [← h1] at hdiff_base
    exact DifferentiableAt.comp (g := c₂.base ∘ c₁.base.symm) (c₁.toFun x) hdiff_base haff
  have hfull : DifferentiableAt ℂ (transMap c₁ c₂) (c₁.toFun x) := by
    unfold transMap toFun invFun
    exact (hcomp_at.sub (differentiableAt_const _)).div_const _
  exact hfull.differentiableWithinAt
lemma transMap_deriv_comp [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ c₃ : DiscChart X) {x : X}
    (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) (hx₃ : x ∈ c₃.source) :
    deriv (transMap c₁ c₃) (c₁.toFun x) =
      deriv (transMap c₂ c₃) (c₂.toFun x) * deriv (transMap c₁ c₂) (c₁.toFun x) := by
  have hd12 : DifferentiableAt ℂ (transMap c₁ c₂) (c₁.toFun x) :=
    (transMap_differentiableOn c₁ c₂).differentiableAt
      ((isOpen_transDom c₁ c₂).mem_nhds (mem_transDom_of_mem c₁ c₂ hx₁ hx₂))
  have hd23 : DifferentiableAt ℂ (transMap c₂ c₃) (c₂.toFun x) :=
    (transMap_differentiableOn c₂ c₃).differentiableAt
      ((isOpen_transDom c₂ c₃).mem_nhds (mem_transDom_of_mem c₂ c₃ hx₂ hx₃))
  have hev : (transMap c₂ c₃ ∘ transMap c₁ c₂) =ᶠ[𝓝 (c₁.toFun x)] transMap c₁ c₃ := by
    have hO : IsOpen (c₁.toFun '' ((c₂.source ∩ c₃.source) ∩ c₁.source)) :=
      c₁.toFun_image_open (c₂.isOpen_source.inter c₃.isOpen_source)
    have hmem : c₁.toFun x ∈ c₁.toFun '' ((c₂.source ∩ c₃.source) ∩ c₁.source) :=
      ⟨x, ⟨⟨hx₂, hx₃⟩, hx₁⟩, rfl⟩
    filter_upwards [hO.mem_nhds hmem] with z hz
    rcases hz with ⟨y, ⟨⟨hy₂, _⟩, hy₁⟩, rfl⟩
    simp only [Function.comp_apply, transMap_eq c₁ c₂ hy₁, transMap_eq c₂ c₃ hy₂, transMap_eq c₁ c₃ hy₁]
  have hch := deriv_comp (c₁.toFun x) (by rwa [transMap_eq c₁ c₂ hx₁]) hd12
  rw [hev.deriv_eq, transMap_eq c₁ c₂ hx₁] at hch
  exact hch
lemma transMap_deriv_self [IsManifold 𝓘(ℂ, ℂ) ω X] (c : DiscChart X) {x : X} (hx : x ∈ c.source) :
    deriv (transMap c c) (c.toFun x) = 1 := by
  have hev : transMap c c =ᶠ[𝓝 (c.toFun x)] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (c.toFun_mem_ball hx)] with z hz
    exact c.right_inv hz
  rw [hev.deriv_eq, deriv_id']
lemma transMap_deriv_ne_zero [IsManifold 𝓘(ℂ, ℂ) ω X] (c₁ c₂ : DiscChart X) {x : X}
    (hx₁ : x ∈ c₁.source) (hx₂ : x ∈ c₂.source) :
    deriv (transMap c₁ c₂) (c₁.toFun x) ≠ 0 := by
  have h1 := transMap_deriv_comp c₁ c₂ c₁ hx₁ hx₂ hx₁
  rw [transMap_deriv_self c₁ hx₁] at h1
  intro h0
  rw [h0, mul_zero] at h1
  exact one_ne_zero h1
lemma integral_transMap_eq [IsManifold 𝓘(ℂ, ℂ) ω X] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c₁ c₂ : DiscChart X) {U : Set X} (hUo : IsOpen U) (f : ℂ → E) :
    ∫ w in c₂.toFun '' ((U ∩ c₁.source) ∩ c₂.source), f w =
      ∫ z in c₁.toFun '' ((U ∩ c₂.source) ∩ c₁.source),
        ‖deriv (transMap c₁ c₂) z‖ ^ 2 • f (transMap c₁ c₂ z) := by
  let S₁ : Set ℂ := c₁.toFun '' ((U ∩ c₂.source) ∩ c₁.source)
  have hS₁_open : IsOpen S₁ := c₁.toFun_image_open (hUo.inter c₂.isOpen_source)
  have him : transMap c₁ c₂ '' S₁ = c₂.toFun '' ((U ∩ c₁.source) ∩ c₂.source) := by
    ext w; constructor
    · rintro ⟨_, ⟨x, ⟨⟨hxU, hx₂⟩, hx₁⟩, rfl⟩, rfl⟩
      exact ⟨x, ⟨⟨hxU, hx₁⟩, hx₂⟩, (transMap_eq c₁ c₂ hx₁).symm⟩
    · rintro ⟨x, ⟨⟨hxU, hx₁⟩, hx₂⟩, rfl⟩
      exact ⟨c₁.toFun x, ⟨x, ⟨⟨hxU, hx₂⟩, hx₁⟩, rfl⟩, transMap_eq c₁ c₂ hx₁⟩
  have hinj : Set.InjOn (transMap c₁ c₂) S₁ := by
    rintro z₁ ⟨x₁, ⟨⟨_, hx₁₂⟩, hx₁₁⟩, rfl⟩ z₂ ⟨x₂, ⟨⟨_, hx₂₂⟩, hx₂₁⟩, rfl⟩ heq
    have h1 := transMap_left_inv c₁ c₂ (mem_transDom_of_mem c₁ c₂ hx₁₁ hx₁₂)
    have h2 := transMap_left_inv c₁ c₂ (mem_transDom_of_mem c₁ c₂ hx₂₁ hx₂₂)
    rw [← h1, heq, h2]
  have hdiff : ∀ z ∈ S₁, DifferentiableAt ℂ (transMap c₁ c₂) z := by
    rintro z ⟨x, ⟨⟨_, hx₂⟩, hx₁⟩, rfl⟩
    exact (transMap_differentiableOn c₁ c₂).differentiableAt
      ((isOpen_transDom c₁ c₂).mem_nhds (mem_transDom_of_mem c₁ c₂ hx₁ hx₂))
  rw [← him]
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS₁_open.measurableSet
    (fun z hz => ((hdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hinj f]
  refine setIntegral_congr_fun hS₁_open.measurableSet fun z hz => ?_
  rw [abs_det_fderiv_real_of_differentiableAt (hdiff z hz)]
end DiscChart
structure HoloAtlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] where
  ι : Type
  countable_ι : Countable ι
  chart : ι → DiscChart X
  cover : ∀ x : X, ∃ i : ι, x ∈ (chart i).source
lemma exists_holoAtlas_refining {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
    {α : Type*} (U : α → Set X) (hUo : ∀ a, IsOpen (U a)) (hUcov : ∀ x, ∃ a, x ∈ U a) :
    ∃ (A : HoloAtlas X) (ref : A.ι → α), ∀ i, closure (A.chart i).source ⊆ U (ref i) := by
  have hpt : ∀ x : X, ∃ (a : α) (c : DiscChart X), x ∈ c.source ∧ closure c.source ⊆ U a := by
    intro x
    obtain ⟨a, hxa⟩ := hUcov x
    obtain ⟨c, hx, _, hsub⟩ := DiscChart.exists_discChart_subset (hUo a) hxa
    exact ⟨a, c, hx, hsub⟩
  choose a_of c_of hc_mem hc_sub using hpt
  let ℬ : Set (Set X) := Set.range fun x : X => (c_of x).source
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by rintro _ ⟨x, rfl⟩; exact (c_of x).isOpen_source
  obtain ⟨𝒞, h𝒞_cnt, h𝒞_sub, h𝒞_cov⟩ := TopologicalSpace.isOpen_sUnion_countable ℬ hℬ_open
  have hpick : ∀ B : 𝒞, ∃ x : X, (c_of x).source = B.1 := fun B => h𝒞_sub B.2
  choose x_of hx_of using hpick
  have hcov_all : ∀ y : X, ∃ B : 𝒞, y ∈ (c_of (x_of B)).source := by
    intro y
    have hy : y ∈ ⋃₀ ℬ := Set.mem_sUnion.mpr ⟨(c_of y).source, ⟨y, rfl⟩, hc_mem y⟩
    rw [← h𝒞_cov] at hy
    obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.mp hy
    exact ⟨⟨B, hB⟩, (hx_of ⟨B, hB⟩).symm ▸ hyB⟩
  exact ⟨{
    ι := 𝒞
    countable_ι := h𝒞_cnt.to_subtype
    chart := fun B => c_of (x_of B)
    cover := hcov_all
  }, fun B => a_of (x_of B), fun B => hc_sub (x_of B)⟩
def chartPull {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {E : Type*} [Zero E]
    (c : DiscChart X) (f : X → E) (z : ℂ) : E :=
  @dite _ (z ∈ Metric.ball (0 : ℂ) 1) (Classical.propDecidable _)
    (fun _ => f (c.invFun z)) (fun _ => 0)
structure FiniteDiscCover {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X) (K : Set X) where
  N : ℕ
  idx : Fin N → A.ι
  sub : Fin N → DiscChart X
  sub_subset : ∀ k, (sub k).source ⊆ (A.chart (idx k)).source
  sub_half_cover : K ⊆ ⋃ k : Fin N, (sub k).subSource (1 / 2)
  pou : Fin N → X → ℝ
  pou_nonneg : ∀ k x, 0 ≤ pou k x
  pou_zero_outside : ∀ k x, x ∉ (sub k).closedSubSource (3 / 4) → pou k x = 0
  pou_smooth_chart : ∀ k (i : A.ι), ContDiffOn ℝ ∞ (fun z => pou k ((A.chart i).invFun z))
    (Metric.ball (0 : ℂ) 1)
  pou_smooth_sub : ∀ k, ContDiff ℝ ∞ (chartPull (sub k) (pou k))
  pou_sum_eq_one : ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, ∑ k : Fin N, pou k x = 1
lemma exists_finiteDiscCover {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X)
    {K : Set X} (hK : IsCompact K) :
    Nonempty (FiniteDiscCover A K) := by
  have hpt : ∀ x : X, ∃ (i : A.ι) (c : DiscChart X),
      x ∈ c.subSource (1 / 2) ∧ closure c.source ⊆ (A.chart i).source := by
    intro x
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨c, hxc, hx0, hcl⟩ := DiscChart.exists_discChart_subset (A.chart i).isOpen_source hxi
    refine ⟨i, c, ?_, hcl⟩
    rw [← c.toFun_mem_ball_iff hxc, hx0]
    exact Metric.mem_ball_self (by norm_num)
  choose i_of c_of hc_half hc_cl using hpt
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : X => (c_of x).subSource (1 / 2))
    (fun x => (c_of x).isOpen_subSource (1 / 2))
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hc_half x⟩)
  let N := F.card
  let eFin : Fin N ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let idx : Fin N → A.ι := fun k => i_of (eFin k).1
  let sub : Fin N → DiscChart X := fun k => c_of (eFin k).1
  let b : ContDiffBump (0 : ℂ) :=
    { rIn := 1 / 2, rOut := 3 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let bump : Fin N → X → ℝ := fun k x =>
    @dite _ (x ∈ (sub k).source) (Classical.propDecidable _)
      (fun _ => b ((sub k).toFun x)) (fun _ => 0)
  have hbump_nonneg : ∀ k x, 0 ≤ bump k x := fun k x => by
    dsimp only [bump]; split_ifs
    · exact b.nonneg
    · exact le_rfl
  have hbump_zero : ∀ k x, x ∉ (sub k).closedSubSource (3 / 4) → bump k x = 0 := by
    intro k x hx
    dsimp only [bump]; split_ifs with hxs
    · apply b.zero_of_le_dist
      rw [dist_zero_right]
      by_contra hlt
      rw [not_le] at hlt
      apply hx
      refine ⟨hxs.1, ?_⟩
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖(sub k).toFun x‖ < 3 / 4 := hlt
      rw [DiscChart.toFun, norm_div, Complex.norm_real, Real.norm_of_nonneg (sub k).hradius.le,
        div_lt_iff₀ (sub k).hradius] at h1
      exact h1.le
    · rfl
  have hbump_pull : ∀ k, chartPull (sub k) (bump k) = (b : ℂ → ℝ) := by
    intro k; ext z
    dsimp only [chartPull, bump]
    split_ifs with hz hmem
    · rw [(sub k).right_inv hz]
    · exact False.elim (hmem ((sub k).mem_source_of_invFun hz))
    · symm; apply b.zero_of_le_dist
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hz
      change (3 / 4 : ℝ) ≤ dist z 0
      rw [dist_zero_right]; linarith
  have hbump_smooth_chart : ∀ k (i : A.ι), ContDiffOn ℝ ∞ (fun z => bump k ((A.chart i).invFun z))
      (Metric.ball (0 : ℂ) 1) := by
    intro k i z hz
    have hx := (A.chart i).mem_source_of_invFun hz
    by_cases hmem : (A.chart i).invFun z ∈ (sub k).source
    · have hdom : z ∈ DiscChart.transDom (A.chart i) (sub k) :=
        ⟨(A.chart i).invFun z, ⟨hmem, hx⟩, (A.chart i).right_inv hz⟩
      have hev : (fun w => bump k ((A.chart i).invFun w)) =ᶠ[𝓝 z]
          fun w => b (DiscChart.transMap (A.chart i) (sub k) w) := by
        filter_upwards [(DiscChart.isOpen_transDom (A.chart i) (sub k)).mem_nhds hdom] with w hw
        rcases hw with ⟨y, ⟨hy_sub, hy_i⟩, rfl⟩
        rw [(A.chart i).left_inv hy_i]
        dsimp only [bump]
        rw [dif_pos hy_sub, DiscChart.transMap_eq (A.chart i) (sub k) hy_i]
      have htrans_cd : ContDiffAt ℝ ∞ (DiscChart.transMap (A.chart i) (sub k)) z := by
        have hdiff := (DiscChart.transMap_differentiableOn (A.chart i) (sub k))
        have han := (hdiff.analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
          (DiscChart.isOpen_transDom _ _).uniqueDiffOn
        exact (han.restrict_scalars ℝ).contDiffAt ((DiscChart.isOpen_transDom _ _).mem_nhds hdom)
      exact ((b.contDiff (n := ⊤)).contDiffAt.comp z htrans_cd).congr_of_eventuallyEq hev |>.contDiffWithinAt
    · have hclosed_sub : IsClosed ((sub k).closedSubSource (3 / 4)) :=
        ((sub k).isCompact_closedSubSource (by norm_num)).isClosed
      have hnot_cl : (A.chart i).invFun z ∉ (sub k).closedSubSource (3 / 4) := by
        intro hcl; apply hmem
        refine ⟨hcl.1, ?_⟩
        exact (Metric.closedBall_subset_ball (by nlinarith [(sub k).hradius])) hcl.2
      have hO : IsOpen (Metric.ball (0 : ℂ) 1 ∩ (A.chart i).invFun ⁻¹' ((sub k).closedSubSource (3 / 4))ᶜ) :=
        ((A.chart i).continuousOn_invFun.mono Metric.ball_subset_closedBall).isOpen_inter_preimage
          Metric.isOpen_ball hclosed_sub.isOpen_compl
      have hev : (fun w => bump k ((A.chart i).invFun w)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hO.mem_nhds ⟨hz, hnot_cl⟩] with w hw
        exact hbump_zero k ((A.chart i).invFun w) hw.2
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  let O : Set X := ⋃ k : Fin N, (sub k).subSource (1 / 2)
  have hOo : IsOpen O := isOpen_iUnion fun k => (sub k).isOpen_subSource (1 / 2)
  have hKO : K ⊆ O := by
    intro x hx
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hF_cov hx)
    exact Set.mem_iUnion.mpr ⟨eFin.symm ⟨y, hyF⟩, by simpa [sub] using hxy⟩
  let S : X → ℝ := fun x => ∑ k : Fin N, bump k x
  have hS_pos : ∀ x ∈ O, 1 ≤ S x := by
    intro x hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    have hxs : x ∈ (sub k).source := ⟨hxk.1, Metric.ball_subset_ball (by nlinarith [(sub k).hradius]) hxk.2⟩
    have hb1 : bump k x = 1 := by
      dsimp only [bump]; rw [dif_pos hxs]
      apply b.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right]
      have := ((sub k).toFun_mem_ball_iff hxs).mpr hxk
      rw [Metric.mem_ball, dist_zero_right] at this
      exact this.le
    calc (1 : ℝ) = bump k x := hb1.symm
      _ ≤ ∑ j : Fin N, bump j x := Finset.single_le_sum (fun j _ => hbump_nonneg j x) (Finset.mem_univ k)
  let b₁ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let θ : ℝ → ℝ := fun t => t + b₁ t
  have hθ_cd : ContDiff ℝ ∞ θ := contDiff_id.add (b₁.contDiff (n := ⊤))
  have hθ_pos : ∀ t : ℝ, 0 ≤ t → 0 < θ t := by
    intro t ht
    dsimp only [θ]
    by_cases ht1 : t ≤ 1 / 4
    · have hb : b₁ t = 1 := b₁.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact ht1)
      linarith
    · linarith [b₁.nonneg (x := t)]
  have hθ_id : ∀ t : ℝ, 1 / 2 ≤ t → θ t = t := by
    intro t ht
    dsimp only [θ]
    have hb : b₁ t = 0 := b₁.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; exact ht)
    linarith
  let pou : Fin N → X → ℝ := fun k x => bump k x / θ (S x)
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun k _ => hbump_nonneg k x
  have hS_smooth_chart : ∀ (i : A.ι), ContDiffOn ℝ ∞ (fun z => S ((A.chart i).invFun z))
      (Metric.ball (0 : ℂ) 1) := fun i =>
    ContDiffOn.sum fun k _ => hbump_smooth_chart k i
  refine ⟨{
    N := N
    idx := idx
    sub := sub
    sub_subset := fun k => subset_closure.trans (hc_cl (eFin k).1)
    sub_half_cover := hKO
    pou := pou
    pou_nonneg := fun k x => div_nonneg (hbump_nonneg k x) (hθ_pos (S x) (hS_nonneg x)).le
    pou_zero_outside := fun k x hx => by simp [pou, hbump_zero k x hx]
    pou_smooth_chart := fun k i =>
      (hbump_smooth_chart k i).div
        ((hθ_cd.comp_contDiffOn (hS_smooth_chart i)))
        (fun z _ => (hθ_pos _ (hS_nonneg _)).ne')
    pou_smooth_sub := fun k => by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · have hdom : z ∈ Metric.ball (0 : ℂ) 1 := hz
        have hev : chartPull (sub k) (pou k) =ᶠ[𝓝 z]
            fun w => b w / θ (∑ j : Fin N, bump j ((sub k).invFun w)) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
          dsimp only [chartPull, pou, S]
          rw [dif_pos hw]
          have : bump k ((sub k).invFun w) = b w := by
            have := congrFun (hbump_pull k) w
            simpa [chartPull, hw] using this
          rw [this]
        have hS_sub_cd : ContDiffAt ℝ ∞ (fun w => ∑ j : Fin N, bump j ((sub k).invFun w)) z := by
          have hx := (sub k).mem_source_of_invFun hz
          have hxi : (sub k).invFun z ∈ (A.chart (idx k)).source :=
            subset_closure.trans (hc_cl (eFin k).1) hx
          have hdom_t : z ∈ DiscChart.transDom (sub k) (A.chart (idx k)) :=
            ⟨(sub k).invFun z, ⟨hxi, hx⟩, (sub k).right_inv hz⟩
          have hev_S : (fun w => ∑ j : Fin N, bump j ((sub k).invFun w)) =ᶠ[𝓝 z]
              fun w => S ((A.chart (idx k)).invFun (DiscChart.transMap (sub k) (A.chart (idx k)) w)) := by
            filter_upwards [(DiscChart.isOpen_transDom (sub k) (A.chart (idx k))).mem_nhds hdom_t] with w hw
            rcases hw with ⟨y, ⟨hy_i, hy_sub⟩, rfl⟩
            rw [(sub k).left_inv hy_sub, DiscChart.transMap_eq (sub k) (A.chart (idx k)) hy_sub,
              (A.chart (idx k)).left_inv hy_i]
          have htr_cd : ContDiffAt ℝ ∞ (DiscChart.transMap (sub k) (A.chart (idx k))) z := by
            have hd := DiscChart.transMap_differentiableOn (sub k) (A.chart (idx k))
            have ha := (hd.analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
              (DiscChart.isOpen_transDom _ _).uniqueDiffOn
            exact (ha.restrict_scalars ℝ).contDiffAt ((DiscChart.isOpen_transDom _ _).mem_nhds hdom_t)
          have hS_at : ContDiffAt ℝ ∞ (fun w => S ((A.chart (idx k)).invFun w))
              (DiscChart.transMap (sub k) (A.chart (idx k)) z) := by
            have hmem_b : DiscChart.transMap (sub k) (A.chart (idx k)) z ∈ Metric.ball (0 : ℂ) 1 :=
              (A.chart (idx k)).toFun_mem_ball hxi
            exact (hS_smooth_chart (idx k)).contDiffAt (Metric.isOpen_ball.mem_nhds hmem_b)
          exact (hS_at.comp z htr_cd).congr_of_eventuallyEq hev_S
        have hden_ne : θ (∑ j : Fin N, bump j ((sub k).invFun z)) ≠ 0 :=
          (hθ_pos _ (hS_nonneg _)).ne'
        exact (((b.contDiff (n := ⊤)).contDiffAt).div (hθ_cd.contDiffAt.comp z hS_sub_cd) hden_ne).congr_of_eventuallyEq hev
      · have hopen_out : IsOpen (Metric.closedBall (0 : ℂ) (3 / 4))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have hz_out : z ∈ (Metric.closedBall (0 : ℂ) (3 / 4))ᶜ := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hz; linarith
        have hev : chartPull (sub k) (pou k) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hopen_out.mem_nhds hz_out] with w hw
          dsimp only [chartPull, pou]
          split_ifs with hwb
          · have hb0 : bump k ((sub k).invFun w) = 0 := by
              have := congrFun (hbump_pull k) w
              rw [chartPull, dif_pos hwb] at this
              rw [this]
              apply b.zero_of_le_dist
              rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hw
              exact hw.le
            simp [hb0]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    pou_sum_eq_one := ⟨O, hOo, hKO, fun x hx => by
      have hS1 : 1 ≤ S x := hS_pos x hx
      have hθS : θ (S x) = S x := hθ_id (S x) (by linarith)
      simp only [pou, hθS, ← Finset.sum_div]
      exact div_self (by linarith)⟩
  }⟩
structure HoloCocycle {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ω X] (A : HoloAtlas X) (r : ℕ) where
  g : A.ι → A.ι → X → Matrix (Fin r) (Fin r) ℂ
  holo : ∀ i j (a b : Fin r),
    DifferentiableOn ℂ (fun z => g i j ((A.chart i).invFun z) a b)
      (DiscChart.transDom (A.chart i) (A.chart j))
  diag : ∀ i x, x ∈ (A.chart i).source → g i i x = 1
  cocycle : ∀ i j k x,
    x ∈ (A.chart i).source → x ∈ (A.chart j).source → x ∈ (A.chart k).source →
    g i j x * g j k x = g i k x
namespace HoloCocycle
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
  {A : HoloAtlas X} {r : ℕ}
lemma mul_inv_eq_one (E : HoloCocycle A r) {i j : A.ι} {x : X}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    E.g i j x * E.g j i x = 1 :=
  (E.cocycle i j i x hi hj hi).trans (E.diag i x hi)
lemma mulVec_cancel (E : HoloCocycle A r) {i j : A.ι} {x : X}
    (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) (v : Fin r → ℂ) :
    E.g i j x *ᵥ (E.g j i x *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, E.mul_inv_eq_one hi hj, Matrix.one_mulVec]
lemma g_smooth_entry (E : HoloCocycle A r) (i j : A.ι) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun z => E.g i j ((A.chart i).invFun z) a b)
      (DiscChart.transDom (A.chart i) (A.chart j)) :=
  (((E.holo i j a b).analyticOnNhd (DiscChart.isOpen_transDom _ _)).contDiffOn (n := ∞)
    (DiscChart.isOpen_transDom _ _).uniqueDiffOn).restrict_scalars ℝ
def trivial (A : HoloAtlas X) : HoloCocycle A 1 where
  g _ _ _ := 1
  holo _ _ a b := differentiableOn_const _
  diag _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := by simp
def dualK (E : HoloCocycle A r) : HoloCocycle A r where
  g i j x := deriv (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x) • (E.g j i x)ᵀ
  holo i j a b := by
    have htr := DiscChart.transMap_differentiableOn (A.chart i) (A.chart j)
    have htr_an : AnalyticOnNhd ℂ (DiscChart.transMap (A.chart i) (A.chart j))
        (DiscChart.transDom (A.chart i) (A.chart j)) :=
      htr.analyticOnNhd (DiscChart.isOpen_transDom _ _)
    have hder_diff : DifferentiableOn ℂ
        (fun z => deriv (DiscChart.transMap (A.chart i) (A.chart j)) z)
        (DiscChart.transDom (A.chart i) (A.chart j)) :=
      (htr_an.deriv).differentiableOn
    have hg_ji : DifferentiableOn ℂ (fun z => E.g j i ((A.chart i).invFun z) b a)
        (DiscChart.transDom (A.chart i) (A.chart j)) := by
      have hcomp := (E.holo j i b a).comp htr (DiscChart.transMap_mapsTo _ _)
      refine hcomp.congr fun z hz => ?_
      rcases hz with ⟨x, ⟨hxj, hxi⟩, rfl⟩
      simp only [Function.comp_apply, (A.chart i).left_inv hxi,
        DiscChart.transMap_eq (A.chart i) (A.chart j) hxi, (A.chart j).left_inv hxj]
    refine (hder_diff.mul hg_ji).congr fun z hz => ?_
    rcases hz with ⟨x, ⟨_, hxi⟩, rfl⟩
    simp only [Pi.mul_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul,
      (A.chart i).left_inv hxi]
  diag i x hi := by
    rw [DiscChart.transMap_deriv_self (A.chart i) hi, E.diag i x hi, Matrix.transpose_one, one_smul]
  cocycle i j k x hi hj hk := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.transpose_mul]
    rw [E.cocycle k j i x hk hj hi,
      ← DiscChart.transMap_deriv_comp (A.chart i) (A.chart j) (A.chart k) hi hj hk]
structure SmoothSec (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = E.g i j x *ᵥ val j x
structure HoloSec (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  holo : ∀ i a, DifferentiableOn ℂ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = E.g i j x *ᵥ val j x
structure Form01 (E : HoloCocycle A r) (W : Set X) where
  val : A.ι → X → (Fin r → ℂ)
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun z => val i ((A.chart i).invFun z) a)
    ((A.chart i).toFun '' (W ∩ (A.chart i).source))
  compat : ∀ i j x, x ∈ W → x ∈ (A.chart i).source → x ∈ (A.chart j).source →
    val i x = star (deriv (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x)) •
      (E.g i j x *ᵥ val j x)
def dbarSec {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : SmoothSec E W) : Form01 E W where
  val i x a := dbarC (fun z => s.val i ((A.chart i).invFun z) a) ((A.chart i).toFun x)
  smooth i a := by
    let D := (A.chart i).toFun '' (W ∩ (A.chart i).source)
    have hDo : IsOpen D := (A.chart i).toFun_image_open hWo
    have hs := s.smooth i a
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun z => s.val i ((A.chart i).invFun z) a)) D := by
      have h1 := hs.fderiv_of_isOpen hDo (m := ∞) (by simp)
      exact h1
    have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => s.val i ((A.chart i).invFun w) a) z 1) D :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
    have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => s.val i ((A.chart i).invFun w) a) z Complex.I) D :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
    refine ((contDiffOn_const (c := (1 / 2 : ℂ))).mul
        (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))).congr fun z hz => ?_
    rcases hz with ⟨x, ⟨_, hxi⟩, rfl⟩
    simp only [dbarC, (A.chart i).left_inv hxi]
  compat i j x hxW hxi hxj := by
    ext a
    let O := (A.chart i).toFun '' ((W ∩ (A.chart j).source) ∩ (A.chart i).source)
    have hOo : IsOpen O := (A.chart i).toFun_image_open (hWo.inter (A.chart j).isOpen_source)
    have hmem : (A.chart i).toFun x ∈ O := ⟨x, ⟨⟨hxW, hxj⟩, hxi⟩, rfl⟩
    have hev : (fun z => s.val i ((A.chart i).invFun z) a) =ᶠ[𝓝 ((A.chart i).toFun x)]
        fun z => ∑ b : Fin r, E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b := by
      filter_upwards [hOo.mem_nhds hmem] with z hz
      rcases hz with ⟨y, ⟨⟨hyW, hyj⟩, hyi⟩, rfl⟩
      rw [(A.chart i).left_inv hyi, DiscChart.transMap_eq (A.chart i) (A.chart j) hyi,
        (A.chart j).left_inv hyj]
      simpa [Matrix.mulVec, dotProduct] using congrFun (s.compat i j y hyW hyi hyj) a
    rw [dbar_congr_nhds hev]
    have htr_diff : DifferentiableAt ℂ (DiscChart.transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x) :=
      (DiscChart.transMap_differentiableOn (A.chart i) (A.chart j)).differentiableAt
        ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
    have hterm_diff : ∀ b : Fin r,
        DifferentiableAt ℝ (fun z => E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) := by
      intro b
      have hg_d : DifferentiableAt ℂ (fun z => E.g i j ((A.chart i).invFun z) a b) ((A.chart i).toFun x) :=
        (E.holo i j a b).differentiableAt
          ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
      have hsj_d : DifferentiableAt ℝ (fun w => s.val j ((A.chart j).invFun w) b) ((A.chart j).toFun x) :=
        ((s.smooth j b).contDiffAt (((A.chart j).toFun_image_open hWo).mem_nhds
          ⟨x, ⟨hxW, hxj⟩, rfl⟩)).differentiableAt (by simp)
      rw [← DiscChart.transMap_eq (A.chart i) (A.chart j) hxi] at hsj_d
      exact (hg_d.restrictScalars ℝ).mul (hsj_d.comp ((A.chart i).toFun x) (htr_diff.restrictScalars ℝ))
    have hdbar_sum : dbarC (fun z => ∑ b : Fin r, E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) =
        ∑ b : Fin r, dbarC (fun z => E.g i j ((A.chart i).invFun z) a b *
          s.val j ((A.chart j).invFun (DiscChart.transMap (A.chart i) (A.chart j) z)) b)
          ((A.chart i).toFun x) := by
      unfold dbarC
      rw [fderiv_fun_sum (fun b _ => hterm_diff b)]
      simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [hdbar_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hg_d : DifferentiableAt ℂ (fun z => E.g i j ((A.chart i).invFun z) a b) ((A.chart i).toFun x) :=
      (E.holo i j a b).differentiableAt
        ((DiscChart.isOpen_transDom _ _).mem_nhds (DiscChart.mem_transDom_of_mem _ _ hxi hxj))
    have hsj_d : DifferentiableAt ℝ (fun w => s.val j ((A.chart j).invFun w) b) ((A.chart j).toFun x) :=
      ((s.smooth j b).contDiffAt (((A.chart j).toFun_image_open hWo).mem_nhds
        ⟨x, ⟨hxW, hxj⟩, rfl⟩)).differentiableAt (by simp)
    have hcomp_d : DifferentiableAt ℝ (fun z => s.val j ((A.chart j).invFun
        (DiscChart.transMap (A.chart i) (A.chart j) z)) b) ((A.chart i).toFun x) := by
      rw [← DiscChart.transMap_eq (A.chart i) (A.chart j) hxi] at hsj_d
      exact hsj_d.comp ((A.chart i).toFun x) (htr_diff.restrictScalars ℝ)
    rw [dbar_mul (hg_d.restrictScalars ℝ) hcomp_d, dbar_eq_zero_of_differentiableAt hg_d,
      zero_mul, zero_add]
    have hch := dbar_comp_holomorphic
      (f := fun w => s.val j ((A.chart j).invFun w) b)
      (φ := DiscChart.transMap (A.chart i) (A.chart j))
      (by rwa [DiscChart.transMap_eq (A.chart i) (A.chart j) hxi]) htr_diff
    change E.g i j ((A.chart i).invFun ((A.chart i).toFun x)) a b *
      dbarC ((fun w => s.val j ((A.chart j).invFun w) b) ∘ DiscChart.transMap (A.chart i) (A.chart j))
        ((A.chart i).toFun x) = _
    rw [hch, (A.chart i).left_inv hxi, DiscChart.transMap_eq (A.chart i) (A.chart j) hxi]
    ring
def HoloSec.toSmooth {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : HoloSec E W) :
    SmoothSec E W where
  val := s.val
  smooth i a :=
    (((s.holo i a).analyticOnNhd ((A.chart i).toFun_image_open hWo)).contDiffOn (n := ∞)
      ((A.chart i).toFun_image_open hWo).uniqueDiffOn).restrict_scalars ℝ
  compat := s.compat
lemma HoloSec.dbar_eq_zero {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : HoloSec E W)
    (i : A.ι) {x : X} (hxW : x ∈ W) (hxi : x ∈ (A.chart i).source) :
    (dbarSec hWo (s.toSmooth hWo)).val i x = 0 := by
  ext a
  exact dbar_eq_zero_of_differentiableAt
    ((s.holo i a).differentiableAt (((A.chart i).toFun_image_open hWo).mem_nhds ⟨x, ⟨hxW, hxi⟩, rfl⟩))
def SmoothSec.toHolo {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W) (s : SmoothSec E W)
    (hd : ∀ i x, x ∈ W → x ∈ (A.chart i).source → (dbarSec hWo s).val i x = 0) :
    HoloSec E W where
  val := s.val
  holo i a := by
    rintro z ⟨x, ⟨hxW, hxi⟩, rfl⟩
    apply DifferentiableAt.differentiableWithinAt
    rw [differentiableAt_complex_iff_dbar_eq_zero]
    refine ⟨((s.smooth i a).contDiffAt (((A.chart i).toFun_image_open hWo).mem_nhds
      ⟨x, ⟨hxW, hxi⟩, rfl⟩)).differentiableAt (by simp), ?_⟩
    exact congrFun (hd i x hxW hxi) a
  compat := s.compat
lemma HoloSec.eq_zero_on_connectedComponent {E : HoloCocycle A r} {W : Set X} (hWo : IsOpen W)
    (s : HoloSec E W) {x₀ : X} (hx₀ : x₀ ∈ W)
    {V : Set X} (hVo : IsOpen V) (hVne : V.Nonempty) (hVC : V ⊆ connectedComponentIn W x₀)
    (hzero : ∀ i x, x ∈ V → x ∈ (A.chart i).source → s.val i x = 0) :
    ∀ i x, x ∈ connectedComponentIn W x₀ → x ∈ (A.chart i).source → s.val i x = 0 := by
  have hlc : LocallyConnectedSpace X := locallyConnectedSpace_surface
  let C := connectedComponentIn W x₀
  have hCo : IsOpen C := hWo.connectedComponentIn
  let Z : Set X := {x ∈ C | ∀ i, x ∈ (A.chart i).source →
    (fun z => s.val i ((A.chart i).invFun z)) =ᶠ[𝓝 ((A.chart i).toFun x)] fun _ => 0}
  have hZ_open : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨ε, hε, hε_zero⟩ := Metric.eventually_nhds_iff.mp (hx.2 i hxi)
    let U : Set X := C ∩ (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) ε
    have hUo : IsOpen U := by
      have h1 : IsOpen ((A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) ε) :=
        (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have h2 := hCo.inter h1
      convert h2 using 1; ext y; simp [U, and_assoc]
    have hxU : x ∈ U := ⟨⟨hx.1, hxi⟩, Metric.mem_ball_self hε⟩
    refine ⟨U, ?_, hUo, hxU⟩
    intro y hy
    refine ⟨hy.1.1, fun j hyj => ?_⟩
    have hOy : IsOpen ((A.chart j).toFun '' (U ∩ (A.chart j).source)) :=
      (A.chart j).toFun_image_open hUo
    filter_upwards [hOy.mem_nhds ⟨y, ⟨hy, hyj⟩, rfl⟩] with w hw
    rcases hw with ⟨u, ⟨huU, huj⟩, rfl⟩
    rw [(A.chart j).left_inv huj, s.compat j i u (connectedComponentIn_subset W x₀ huU.1.1) huj huU.1.2]
    have hsi0 : s.val i u = 0 := by
      have h1 := hε_zero (y := (A.chart i).toFun u) huU.2
      dsimp only at h1
      rwa [(A.chart i).left_inv huU.1.2] at h1
    simp [hsi0]
  have hZ_closed_in_C : IsOpen (C \ Z) := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨hxC, hxnotZ⟩
    obtain ⟨i, hxi⟩ := A.cover x
    have hCi_open : IsOpen ((A.chart i).toFun '' (C ∩ (A.chart i).source)) :=
      (A.chart i).toFun_image_open hCo
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hCi_open ((A.chart i).toFun x) ⟨x, ⟨hxC, hxi⟩, rfl⟩
    let U : Set X := C ∩ (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) r₀
    have hUo : IsOpen U := by
      have h1 : IsOpen ((A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun x) r₀) :=
        (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have h2 := hCo.inter h1
      convert h2 using 1; ext y; simp [U, and_assoc]
    refine ⟨U, ?_, hUo, ⟨⟨hxC, hxi⟩, Metric.mem_ball_self hr₀⟩⟩
    intro y hy
    refine ⟨hy.1.1, fun hyZ => hxnotZ ⟨hxC, fun j hxj => ?_⟩⟩
    have hB_sub : Metric.ball ((A.chart i).toFun x) r₀ ⊆ (A.chart i).toFun '' (W ∩ (A.chart i).source) :=
      hr₀_sub.trans (Set.image_mono (Set.inter_subset_inter_left _ (connectedComponentIn_subset W x₀)))
    have hB_zero : ∀ z ∈ Metric.ball ((A.chart i).toFun x) r₀, s.val i ((A.chart i).invFun z) = 0 := by
      intro z hz
      ext a
      have han : AnalyticOnNhd ℂ (fun w => s.val i ((A.chart i).invFun w) a)
          (Metric.ball ((A.chart i).toFun x) r₀) :=
        ((s.holo i a).mono hB_sub).analyticOnNhd Metric.isOpen_ball
      have hev_y : (fun w => s.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 ((A.chart i).toFun y)] 0 :=
        (hyZ.2 i hy.1.2).mono fun w hw => congrFun hw a
      exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball _ _).isPreconnected hy.2 hev_y hz
    have hOj : IsOpen ((A.chart j).toFun '' (U ∩ (A.chart j).source)) := (A.chart j).toFun_image_open hUo
    filter_upwards [hOj.mem_nhds ⟨x, ⟨⟨⟨hxC, hxi⟩, Metric.mem_ball_self hr₀⟩, hxj⟩, rfl⟩] with w hw
    rcases hw with ⟨u, ⟨huU, huj⟩, rfl⟩
    rw [(A.chart j).left_inv huj, s.compat j i u (connectedComponentIn_subset W x₀ huU.1.1) huj huU.1.2]
    have hsi0 : s.val i u = 0 := by
      have := hB_zero ((A.chart i).toFun u) huU.2
      rwa [(A.chart i).left_inv huU.1.2] at this
    simp [hsi0]
  have hVZ : V ⊆ Z := by
    intro x hxV
    refine ⟨hVC hxV, fun i hxi => ?_⟩
    have hO : IsOpen ((A.chart i).toFun '' (V ∩ (A.chart i).source)) := (A.chart i).toFun_image_open hVo
    filter_upwards [hO.mem_nhds ⟨x, ⟨hxV, hxi⟩, rfl⟩] with z hz
    rcases hz with ⟨y, ⟨hyV, hyi⟩, rfl⟩
    rw [(A.chart i).left_inv hyi]
    exact hzero i y hyV hyi
  have hCZ : C ⊆ Z := by
    intro x hxC
    by_contra hxnotZ
    obtain ⟨v, hv⟩ := hVne
    have hsep := isPreconnected_connectedComponentIn (x := x₀) (F := W)
      Z (C \ Z) hZ_open hZ_closed_in_C
      (fun y hy => by by_cases hyZ : y ∈ Z; exact Or.inl hyZ; exact Or.inr ⟨hy, hyZ⟩)
      ⟨v, hVC hv, hVZ hv⟩ ⟨x, hxC, ⟨hxC, hxnotZ⟩⟩
    obtain ⟨w, _, hwZ, ⟨_, hwnotZ⟩⟩ := hsep
    exact hwnotZ hwZ
  intro i x hxC hxi
  have h0 := (hCZ hxC).2 i hxi
  have hpt := h0.self_of_nhds
  dsimp only at hpt
  rwa [(A.chart i).left_inv hxi] at hpt
end HoloCocycle
end MO259966.RiemannAtlas
end
end RASec
section L2Sec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.RiemannAtlas HoloCocycle DiscChart
namespace MO259966.L2Coercivity
section Helpers
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
lemma closedSubSource_subset_source (c : DiscChart X) {ρ : ℝ} (hρ : ρ < 1) :
    c.closedSubSource ρ ⊆ c.source := fun _ hx =>
  ⟨hx.1, Metric.closedBall_subset_ball (by nlinarith [c.hradius]) hx.2⟩
lemma exists_smooth_cutoff_complex {K O : Set ℂ} (hK : IsCompact K) (hOo : IsOpen O) (hKO : K ⊆ O) :
    ∃ (β : ℂ → ℝ) (V : Set ℂ), IsOpen V ∧ K ⊆ V ∧
      ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧ tsupport β ⊆ O ∧ ∀ z ∈ V, β z = 1 := by
  classical
  have hpt : ∀ z ∈ K, ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.closedBall z (2 * r₀) ⊆ O := fun z hz => by
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hOo z (hKO hz)
    exact ⟨ε / 4, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεsub⟩
  choose r_of hr_pos hr_sub using hpt
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
    (c := fun z => if hz : z ∈ K then Metric.ball z (r_of z hz) else ∅)
    (fun z hz => by simp only [dif_pos hz]; exact Metric.isOpen_ball)
    (fun z hz => Set.mem_biUnion hz (by simp only [dif_pos hz]; exact Metric.mem_ball_self (hr_pos z hz)))
  have _ : Fintype F := hF_fin.fintype
  let bmp : F → ContDiffBump (0 : ℂ) := fun z =>
    { rIn := r_of z.1 (hF_sub z.2), rOut := 2 * r_of z.1 (hF_sub z.2),
      rIn_pos := hr_pos z.1 (hF_sub z.2), rIn_lt_rOut := by linarith [hr_pos z.1 (hF_sub z.2)] }
  let S_c : ℂ → ℝ := fun w => ∑ z : F, (bmp z) (w - z.1)
  let b₂ : ContDiffBump (0 : ℝ) :=
    { rIn := 1 / 4, rOut := 3 / 4, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let β : ℂ → ℝ := fun w => 1 - b₂ (S_c w)
  let V : Set ℂ := ⋃ z : F, Metric.ball z.1 (r_of z.1 (hF_sub z.2))
  let K' : Set ℂ := ⋃ z : F, Metric.closedBall z.1 (2 * r_of z.1 (hF_sub z.2))
  have hSc_cd : ContDiff ℝ ∞ S_c := ContDiff.sum fun z _ =>
    ((bmp z).contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)
  have hβ_zero : ∀ w, w ∉ K' → β w = 0 := fun w hw => by
    have hS0 : S_c w = 0 := Finset.sum_eq_zero fun z _ => by
      apply (bmp z).zero_of_le_dist; rw [dist_zero_right]
      have hnot : w ∉ Metric.closedBall z.1 (2 * r_of z.1 (hF_sub z.2)) :=
        fun h => hw (Set.mem_iUnion.mpr ⟨z, h⟩)
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hnot; exact hnot.le
    have hb1 : b₂ (S_c w) = 1 := by rw [hS0]; exact b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    simp [β, hb1]
  have hK'_comp : IsCompact K' := isCompact_iUnion fun z => isCompact_closedBall _ _
  have hβ_tsupp : tsupport β ⊆ K' :=
    closure_minimal (fun w hw => by by_contra h; exact hw (hβ_zero w h)) hK'_comp.isClosed
  refine ⟨β, V, isOpen_iUnion fun _ => Metric.isOpen_ball, ?_,
    contDiff_const.sub ((b₂.contDiff (n := ⊤)).comp hSc_cd),
    HasCompactSupport.of_support_subset_isCompact hK'_comp (fun w hw => by by_contra h; exact hw (hβ_zero w h)),
    hβ_tsupp.trans (Set.iUnion_subset fun z => hr_sub z.1 (hF_sub z.2)), ?_⟩
  · intro z hz
    obtain ⟨y, hyF, hzy⟩ := Set.mem_iUnion₂.mp (hF_cov hz)
    rw [dif_pos (hF_sub hyF)] at hzy
    exact Set.mem_iUnion.mpr ⟨⟨y, hyF⟩, hzy⟩
  · intro w hw
    obtain ⟨z, hwz⟩ := Set.mem_iUnion.mp hw
    have hb1 : (bmp z) (w - z.1) = 1 := by
      apply (bmp z).one_of_mem_closedBall; rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hwz; exact hwz.le
    have hS1 : 1 ≤ S_c w := calc
      (1 : ℝ) = (bmp z) (w - z.1) := hb1.symm
      _ ≤ ∑ y : F, (bmp y) (w - y.1) :=
        Finset.single_le_sum (f := fun y : F => (bmp y) (w - y.1)) (fun y _ => (bmp y).nonneg) (Finset.mem_univ z)
    have hb0 : b₂ (S_c w) = 0 := b₂.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; dsimp only [b₂]; linarith)
    simp [β, hb0]
end Helpers
end MO259966.L2Coercivity
end
end L2Sec
section MalSec
noncomputable section
open Complex Real Set Filter Topology MeasureTheory Matrix
open scoped ContDiff Manifold
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity HoloCocycle DiscChart
namespace MO259966.Malgrange
section MalBasic
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
lemma subSource_subset_source (c : DiscChart X) {ρ : ℝ} (hρ : ρ ≤ 1) : c.subSource ρ ⊆ c.source := by
  intro x hx; refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩; nlinarith [c.hradius]
lemma toFun_mem_closedBall_of_closedSubSource (c : DiscChart X) {ρ : ℝ} {x : X}
    (hx : x ∈ c.closedSubSource ρ) : c.toFun x ∈ Metric.closedBall (0 : ℂ) ρ := by
  rw [Metric.mem_closedBall, dist_zero_right, DiscChart.toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_le_iff₀ c.hradius]
  simpa [DiscChart.closedSubSource, Metric.mem_closedBall, dist_eq_norm] using hx.2
lemma toFun_mem_ball_of_subSource (c : DiscChart X) {ρ : ℝ} {x : X}
    (hx : x ∈ c.subSource ρ) : c.toFun x ∈ Metric.ball (0 : ℂ) ρ := by
  rw [Metric.mem_ball, dist_zero_right, DiscChart.toFun, norm_div, Complex.norm_real,
    Real.norm_of_nonneg c.hradius.le, div_lt_iff₀ c.hradius]
  simpa [DiscChart.subSource, Metric.mem_ball, dist_eq_norm] using hx.2
lemma invFun_mem_closedSubSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ < 1) {w : ℂ}
    (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) : c.invFun w ∈ c.closedSubSource ρ := by
  have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hρ1 hw
  have hxs := c.mem_source_of_invFun hw1
  refine ⟨hxs.1, ?_⟩
  have h1 : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  have h2 : c.base (c.invFun w) = c.center + (c.radius : ℂ) * w := by
    have hball : c.center + (c.radius : ℂ) * w ∈ Metric.closedBall c.center c.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg c.hradius.le]
      nlinarith [c.hradius]
    exact c.base.right_inv (c.hball hball)
  rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, h2, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg c.hradius.le]
  nlinarith [c.hradius]
lemma invFun_mem_subSource (c : DiscChart X) {ρ : ℝ} (hρ1 : ρ ≤ 1) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) ρ) : c.invFun w ∈ c.subSource ρ := by
  have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hρ1 hw
  have hxs := c.mem_source_of_invFun hw1
  refine ⟨hxs.1, ?_⟩
  have h1 : ‖w‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h2 : c.base (c.invFun w) = c.center + (c.radius : ℂ) * w := by
    have hball : c.center + (c.radius : ℂ) * w ∈ Metric.closedBall c.center c.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg c.hradius.le]
      nlinarith [c.hradius]
    exact c.base.right_inv (c.hball hball)
  rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, h2, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg c.hradius.le]
  nlinarith [c.hradius]
lemma closedSubSource_mono (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.closedSubSource ρ₁ ⊆ c.closedSubSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2⟩
lemma subSource_mono (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.subSource ρ₁ ⊆ c.subSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2⟩
lemma subSource_subset_closedSubSource (c : DiscChart X) {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    c.subSource ρ₁ ⊆ c.closedSubSource ρ₂ := fun _ hx =>
  ⟨hx.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right h c.hradius.le) hx.2)⟩
lemma mem_subSource_of_toFun_eq_zero (c : DiscChart X) {ρ : ℝ} (hρ : 0 < ρ) {x : X}
    (hx : x ∈ c.source) (h0 : c.toFun x = 0) : x ∈ c.subSource ρ := by
  refine ⟨hx.1, ?_⟩
  have hbc : c.base x = c.center := by
    have h1 : (c.base x - c.center) / (c.radius : ℂ) = 0 := h0
    have hr : (c.radius : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.hradius.ne'
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hr)
  rw [Set.mem_preimage, hbc]; exact Metric.mem_ball_self (mul_pos hρ c.hradius)
end MalBasic
section MalSurf
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
lemma exists_finite_disc_family (A : HoloAtlas X) {K U : Set X} (hK : IsCompact K) (hUo : IsOpen U) (hKU : K ⊆ U) :
    ∃ (M : ℕ) (c : Fin M → DiscChart X) (idx : Fin M → A.ι),
      (∀ m, (c m).source ⊆ (A.chart (idx m)).source) ∧
      (∀ m, (c m).closedSubSource (3 / 4) ⊆ U) ∧
      K ⊆ ⋃ m : Fin M, (c m).subSource (1 / 4) := by
  have hpt : ∀ x ∈ K, ∃ (i : A.ι) (c : DiscChart X), x ∈ c.subSource (1 / 4) ∧
      c.source ⊆ (A.chart i).source ∧ c.closedSubSource (3 / 4) ⊆ U := fun x hx => by
    obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨c, hxc, hc0, hcl⟩ := exists_discChart_subset (hUo.inter (A.chart i).isOpen_source) ⟨hKU hx, hxi⟩
    refine ⟨i, c, mem_subSource_of_toFun_eq_zero c (by norm_num) hxc hc0,
      subset_closure.trans (hcl.trans inter_subset_right),
      (closedSubSource_subset_source c (by norm_num)).trans (subset_closure.trans (hcl.trans inter_subset_left))⟩
  choose i_x c_x hx_in hx_i hx_U using fun x : K => hpt x.1 x.2
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x : K => (c_x x).subSource (1 / 4))
    (fun x => (c_x x).isOpen_subSource (1 / 4)) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in ⟨x, hx⟩⟩)
  let e := F.equivFin
  refine ⟨F.card, fun m => c_x (e.symm m).1, fun m => i_x (e.symm m).1,
    fun m => hx_i (e.symm m).1, fun m => hx_U (e.symm m).1, fun x hx => ?_⟩
  obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.mp (hF hx)
  exact mem_iUnion.mpr ⟨e ⟨y, hyF⟩, by simpa only [Equiv.symm_apply_apply] using hxy⟩
abbrev MalgrangeHyp (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X] : Prop :=
  ∀ (A : HoloAtlas X) (r : ℕ) (E : HoloCocycle A r) (α : Form01 E Set.univ),
    ∃ u : SmoothSec E Set.univ,
      ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → (dbarSec isOpen_univ u).val i x = α.val i x
end MalSurf
end MO259966.Malgrange
end
end MalSec
section WeierSec
open Complex MeasureTheory Filter Topology Set Metric Finset
open scoped Manifold ContDiff
namespace MO259966.Weierstrass
noncomputable section
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity MO259966.Malgrange HoloCocycle DiscChart
section Chains
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
lemma rungeHull_empty (hnc : ¬ IsCompact (Set.univ : Set X)) : rungeHull (∅ : Set X) = ∅ := by
  ext x; simp only [mem_empty_iff_false, iff_false]
  rw [← mem_compl_iff, mem_compl_rungeHull_iff]
  refine ⟨mem_compl (notMem_empty x), ?_⟩
  have hcc : connectedComponentIn (∅ : Set X)ᶜ x = Set.univ := by
    rw [compl_empty, connectedComponentIn_univ]
    exact eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ x))
  rw [hcc, closure_univ]; exact hnc
lemma exists_disc_chain_to_outside (hnc : ¬ IsCompact (Set.univ : Set X))
    {K L : Set X} (hKc : IsCompact K) (hKr : rungeHull K = K) (hLc : IsCompact L)
    {p : X} (hp : p ∈ Kᶜ) :
    ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
      1 ≤ T ∧ x 0 = p ∧ x (Fin.last T) ∉ L ∧
      ∀ t : Fin T, closure (d t).source ⊆ Kᶜ ∧
        x t.castSucc ∈ (d t).subSource (1 / 8) ∧
        x t.succ ∈ (d t).subSource (1 / 8) ∧
        x t.castSucc ≠ x t.succ := by
  let L' := L ∪ {p}
  have hL'c : IsCompact L' := hLc.union isCompact_singleton
  let Reach : Set X := { q ∈ Kᶜ | ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
    x 0 = p ∧ x (Fin.last T) = q ∧ ∀ t : Fin T,
      closure (d t).source ⊆ Kᶜ ∧ x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) }
  have hpR : p ∈ Reach := ⟨hp, 0, fun _ => p, fun t => Fin.elim0 t, rfl, rfl, fun t => Fin.elim0 t⟩
  have hstep_append : ∀ {q₁ q₂ : X} (d₀ : DiscChart X),
      closure d₀.source ⊆ Kᶜ → q₁ ∈ d₀.subSource (1 / 8) → q₂ ∈ d₀.subSource (1 / 8) →
      q₁ ∈ Reach → q₂ ∈ Reach := by
    rintro q₁ q₂ d₀ hd₀ hq₁ hq₂ ⟨_, T, x, d, hx0, hxT, hall⟩
    have hq₂K : q₂ ∈ Kᶜ := hd₀ (subset_closure (Malgrange.subSource_subset_source d₀ (by norm_num) hq₂))
    refine ⟨hq₂K, T + 1, Fin.snoc x q₂, Fin.snoc d d₀, ?_, by simp, fun t => ?_⟩
    · simp [Fin.snoc, hx0]
    · refine Fin.lastCases ?_ (fun j => ?_) t
      · simp only [Fin.snoc_last, Fin.snoc_castSucc, hxT, Fin.succ_last]
        exact ⟨hd₀, hq₁, hq₂⟩
      · simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hall j
  have hReach_open : IsOpen Reach := by
    rw [isOpen_iff_mem_nhds]; intro q hq
    obtain ⟨d₀, hqd, hd0, hcl⟩ := exists_discChart_subset hKc.isClosed.isOpen_compl hq.1
    have hq18 := mem_subSource_of_toFun_eq_zero d₀ (by norm_num : (0 : ℝ) < 1 / 8) hqd hd0
    exact Filter.mem_of_superset ((d₀.isOpen_subSource (1 / 8)).mem_nhds hq18) fun q' hq' =>
      hstep_append d₀ hcl hq18 hq' hq
  have hCompl_open : IsOpen (Kᶜ \ Reach) := by
    rw [isOpen_iff_mem_nhds]; intro q ⟨hqK, hqnot⟩
    obtain ⟨d₀, hqd, hd0, hcl⟩ := exists_discChart_subset hKc.isClosed.isOpen_compl hqK
    have hq18 := mem_subSource_of_toFun_eq_zero d₀ (by norm_num : (0 : ℝ) < 1 / 8) hqd hd0
    refine Filter.mem_of_superset ((d₀.isOpen_subSource (1 / 8)).mem_nhds hq18) fun q' hq' => ?_
    refine ⟨hcl (subset_closure (Malgrange.subSource_subset_source d₀ (by norm_num) hq')), fun hq'R =>
      hqnot (hstep_append d₀ hcl hq' hq18 hq'R)⟩
  have hCC_sub : connectedComponentIn Kᶜ p ⊆ Reach := by
    intro q hq; by_contra hqnot
    have hsep := (isPreconnected_connectedComponentIn (F := Kᶜ) (x := p)) Reach (Kᶜ \ Reach)
      hReach_open hCompl_open
      (fun y hy => by by_cases hyR : y ∈ Reach; exact Or.inl hyR; exact Or.inr ⟨connectedComponentIn_subset Kᶜ p hy, hyR⟩)
      ⟨p, mem_connectedComponentIn hp, hpR⟩ ⟨q, hq, ⟨connectedComponentIn_subset Kᶜ p hq, hqnot⟩⟩
    obtain ⟨w, _, hwR, _, hwnot⟩ := hsep; exact hwnot hwR
  have hnot_sub_L' : ¬ (connectedComponentIn Kᶜ p ⊆ L') := by
    intro hsub
    have hcomp : IsCompact (closure (connectedComponentIn Kᶜ p)) :=
      hL'c.of_isClosed_subset isClosed_closure (closure_minimal hsub hL'c.isClosed)
    have hp_cr : p ∈ (rungeHull K)ᶜ := by rwa [hKr]
    exact (mem_compl_rungeHull_iff K p).mp hp_cr |>.2 hcomp
  obtain ⟨q, hqC, hqnotL'⟩ := not_subset.mp hnot_sub_L'
  have hP : ∃ T : ℕ, ∃ (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
      x 0 = p ∧ x (Fin.last T) ∉ L' ∧ ∀ t : Fin T,
        closure (d t).source ⊆ Kᶜ ∧ x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) := by
    obtain ⟨_, T, x, d, hx0, hxT, hall⟩ := hCC_sub hqC
    exact ⟨T, x, d, hx0, hxT.symm ▸ hqnotL', hall⟩
  classical
  let T := Nat.find hP
  obtain ⟨x, d, hx0, hxL', hall⟩ := Nat.find_spec hP
  have hT1 : 1 ≤ T := by
    by_contra h0
    have hT0 : T = 0 := by omega
    have hlast0 : Fin.last T = (0 : Fin (T + 1)) := by ext; simp [hT0]
    rw [hlast0, hx0] at hxL'
    exact hxL' (Or.inr rfl)
  have hne : ∀ t : Fin T, x t.castSucc ≠ x t.succ := by
    intro t heq
    let T' := T - 1
    have hTT' : T' + 1 = T := Nat.sub_add_cancel hT1
    have ht_lt : t.1 < T := t.2
    let idxX : Fin (T' + 1) → Fin (T + 1) := fun j =>
      if j.1 ≤ t.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    let idxD : Fin T' → Fin T := fun j =>
      if j.1 < t.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
    have hex_shorter : ∃ (x' : Fin (T' + 1) → X) (d' : Fin T' → DiscChart X),
        x' 0 = p ∧ x' (Fin.last T') ∉ L' ∧ ∀ s : Fin T',
          closure (d' s).source ⊆ Kᶜ ∧ x' s.castSucc ∈ (d' s).subSource (1 / 8) ∧ x' s.succ ∈ (d' s).subSource (1 / 8) := by
      refine ⟨fun j => x (idxX j), fun s => d (idxD s), ?_, ?_, fun s => ?_⟩
      · simp [idxX, hx0]
      · have hlast : x (idxX (Fin.last T')) = x (Fin.last T) := by
          by_cases hle : T' ≤ t.1
          · have hteq : t.1 = T' := by omega
            have ha : idxX (Fin.last T') = t.castSucc := by
              apply Fin.ext; dsimp only [idxX]
              rw [if_pos (by rw [Fin.val_last]; exact hle)]
              simp only [Fin.val_last, Fin.val_castSucc, hteq]
            have hb : t.succ = Fin.last T := by
              apply Fin.ext; simp only [Fin.val_succ, Fin.val_last]; omega
            rw [ha, heq, hb]
          · congr 1; apply Fin.ext; dsimp only [idxX]
            rw [if_neg (by rw [Fin.val_last]; exact hle)]
            simp only [Fin.val_last]; omega
        dsimp only; rw [hlast]; exact hxL'
      · have hs_lt : s.1 < T' := s.2
        dsimp only [idxD]
        by_cases hs : s.1 < t.1
        · rw [if_pos hs]
          have h1 : idxX s.castSucc = (⟨s.1, by omega⟩ : Fin T).castSucc := by
            apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_pos (by omega)]
          have h2 : idxX s.succ = (⟨s.1, by omega⟩ : Fin T).succ := by
            apply Fin.ext; simp only [idxX, Fin.val_succ]; rw [if_pos (by omega)]
          rw [h1, h2]; exact hall ⟨s.1, by omega⟩
        · rw [if_neg hs]
          have h1 : x (idxX s.castSucc) = x (⟨s.1 + 1, by omega⟩ : Fin T).castSucc := by
            by_cases heq_st : s.1 = t.1
            · have ha : idxX s.castSucc = t.castSucc := by
                apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_pos (by omega)]; exact heq_st
              have hb : (⟨s.1 + 1, by omega⟩ : Fin T).castSucc = t.succ := by
                apply Fin.ext; simp [Fin.val_castSucc, Fin.val_succ, heq_st]
              rw [ha, hb, heq]
            · congr 1; apply Fin.ext; simp only [idxX, Fin.val_castSucc]; rw [if_neg (by omega)]
          have h2 : idxX s.succ = (⟨s.1 + 1, by omega⟩ : Fin T).succ := by
            apply Fin.ext; simp only [idxX, Fin.val_succ]; rw [if_neg (by omega)]
          rw [h1, h2]; exact hall ⟨s.1 + 1, by omega⟩
    exact Nat.find_min hP (by omega : T' < T) hex_shorter
  exact ⟨T, x, d, hT1, hx0, fun h => hxL' (Or.inl h), fun t => ⟨(hall t).1, (hall t).2.1, (hall t).2.2, hne t⟩⟩
lemma exhaustion_K_mono (ex : RungeExhaustion X) {a b : ℕ} (h : a ≤ b) : ex.K a ⊆ ex.K b := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact Subset.trans ih ((ex.subset_interior_succ _).trans interior_subset)
lemma exists_escaping_chain (hnc : ¬ IsCompact (Set.univ : Set X))
    (ex : RungeExhaustion X) (p : X) (s₀ : ℕ)
    (hp : p ∉ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1))) :
    ∃ (y : ℕ → X) (d : ℕ → DiscChart X),
      y 0 = p ∧
      (∀ t : ℕ, y t ∈ (d t).subSource (1 / 8) ∧ y (t + 1) ∈ (d t).subSource (1 / 8) ∧ y t ≠ y (t + 1)) ∧
      (∀ t : ℕ, closure (d t).source ⊆ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1))ᶜ) ∧
      (∀ N : ℕ, ∃ T_N : ℕ, ∀ t ≥ T_N, closure (d t).source ⊆ (ex.K N)ᶜ) := by
  let Kopt : ℕ → Set X := fun m => if m = 0 then ∅ else ex.K (m - 1)
  have hKopt_c : ∀ m, IsCompact (Kopt m) := fun m => by
    dsimp only [Kopt]; split_ifs; exact isCompact_empty; exact ex.compact _
  have hKopt_r : ∀ m, rungeHull (Kopt m) = Kopt m := fun m => by
    dsimp only [Kopt]; split_ifs; exact rungeHull_empty hnc; exact ex.runge _
  have hKopt_mono : ∀ {a b}, a ≤ b → Kopt a ⊆ Kopt b := by
    intro a b hab
    cases a with
    | zero => dsimp only [Kopt]; simp
    | succ a =>
      have hb : b ≠ 0 := by omega
      dsimp only [Kopt]; rw [if_neg (Nat.succ_ne_zero a), if_neg hb]
      exact exhaustion_K_mono ex (by omega)
  let Stage : ℕ → Type := fun j => { q : X // q ∉ Kopt (s₀ + j) }
  have hseg_ex : ∀ (j : ℕ) (st : Stage j),
      ∃ (T : ℕ) (x : Fin (T + 1) → X) (d : Fin T → DiscChart X),
        1 ≤ T ∧ x 0 = st.1 ∧ x (Fin.last T) ∉ Kopt (s₀ + j + 1) ∧
        ∀ t : Fin T, closure (d t).source ⊆ (Kopt (s₀ + j))ᶜ ∧
          x t.castSucc ∈ (d t).subSource (1 / 8) ∧ x t.succ ∈ (d t).subSource (1 / 8) ∧
          x t.castSucc ≠ x t.succ := fun j st =>
    exists_disc_chain_to_outside hnc (hKopt_c (s₀ + j)) (hKopt_r (s₀ + j)) (hKopt_c (s₀ + j + 1)) st.2
  let stRec : ∀ j : ℕ, Stage j := Nat.rec ⟨p, hp⟩ fun j st =>
    let T := Classical.choose (hseg_ex j st)
    let x := Classical.choose (Classical.choose_spec (hseg_ex j st))
    let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseg_ex j st)))
    ⟨x (Fin.last T), hspec.2.2.1⟩
  let T_j : ℕ → ℕ := fun j => Classical.choose (hseg_ex j (stRec j))
  let x_j : ∀ j : ℕ, Fin (T_j j + 1) → X := fun j => Classical.choose (Classical.choose_spec (hseg_ex j (stRec j)))
  let d_j : ∀ j : ℕ, Fin (T_j j) → DiscChart X := fun j =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hseg_ex j (stRec j))))
  have hspec_j : ∀ j : ℕ, 1 ≤ T_j j ∧ x_j j 0 = (stRec j).1 ∧ x_j j (Fin.last (T_j j)) = (stRec (j + 1)).1 ∧
      ∀ t : Fin (T_j j), closure (d_j j t).source ⊆ (Kopt (s₀ + j))ᶜ ∧
        x_j j t.castSucc ∈ (d_j j t).subSource (1 / 8) ∧
        x_j j t.succ ∈ (d_j j t).subSource (1 / 8) ∧ x_j j t.castSucc ≠ x_j j t.succ := fun j => by
    have h := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseg_ex j (stRec j))))
    exact ⟨h.1, h.2.1, rfl, h.2.2.2⟩
  let S : ℕ → ℕ := Nat.rec 0 fun j acc => acc + T_j j
  have hS_strict : ∀ j, S j < S (j + 1) := fun j => by
    change S j < S j + T_j j; have := (hspec_j j).1; omega
  have hS_mono : ∀ {a b}, a ≤ b → S a ≤ S b := fun hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hS_strict _).le
  have hS_ge : ∀ j, j ≤ S j := fun j => by
    induction j with
    | zero => exact le_rfl
    | succ j ih => have := hS_strict j; omega
  have hlocate : ∀ t : ℕ, ∃ j : ℕ, t < S (j + 1) := fun t => ⟨t, lt_of_le_of_lt (hS_ge t) (hS_strict t)⟩
  classical
  let jOf : ℕ → ℕ := fun t => Nat.find (hlocate t)
  have hjOf_lt : ∀ t, t < S (jOf t + 1) := fun t => Nat.find_spec (hlocate t)
  have hjOf_ge : ∀ t, S (jOf t) ≤ t := fun t => by
    cases h : jOf t with
    | zero => simp [S]
    | succ k =>
      have hmin := Nat.find_min (hlocate t) (by omega : k < jOf t)
      omega
  have hjOf_eq : ∀ {t j}, S j ≤ t → t < S (j + 1) → jOf t = j := fun {t j} h1 h2 => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : S (jOf t + 1) ≤ S j := hS_mono (Nat.succ_le_of_lt hlt)
      have := hjOf_lt t; omega
    · have : S (j + 1) ≤ S (jOf t) := hS_mono (Nat.succ_le_of_lt hgt)
      have := hjOf_ge t; omega
  let locIdx : ∀ t : ℕ, Fin (T_j (jOf t)) := fun t =>
    ⟨t - S (jOf t), by have h1 := hjOf_ge t; have h2 := hjOf_lt t; change t < S (jOf t) + T_j (jOf t) at h2; omega⟩
  let y : ℕ → X := fun t => x_j (jOf t) (locIdx t).castSucc
  let d : ℕ → DiscChart X := fun t => d_j (jOf t) (locIdx t)
  refine ⟨y, d, ?_, fun t => ?_, fun t => ?_, fun N => ?_⟩
  · have hj0 : jOf 0 = 0 := hjOf_eq (by simp [S]) (by have := hS_strict 0; simp [S] at this ⊢; exact this)
    have hloc0 : (locIdx 0).castSucc = (0 : Fin (T_j (jOf 0) + 1)) := by ext; simp [locIdx, hj0, S]
    dsimp only [y]; rw [hloc0, (hspec_j _).2.1, hj0]; rfl
  · have ht_spec := (hspec_j (jOf t)).2.2.2 (locIdx t)
    have hy_succ : y (t + 1) = x_j (jOf t) (locIdx t).succ := by
      by_cases hlt : t + 1 < S (jOf t + 1)
      · have hj1 : jOf (t + 1) = jOf t := hjOf_eq ((hjOf_ge t).trans (Nat.le_succ t)) hlt
        dsimp only [y]
        have hidx : ∀ (a b : ℕ), a = b → ∀ (ia : Fin (T_j a + 1)) (ib : Fin (T_j b + 1)),
            ia.1 = ib.1 → x_j a ia = x_j b ib := by
          rintro a _ rfl ia ib hval; exact congrArg (x_j a) (Fin.ext hval)
        exact hidx (jOf (t + 1)) (jOf t) hj1 (locIdx (t + 1)).castSucc (locIdx t).succ (by
          simp only [locIdx, Fin.val_castSucc, Fin.val_succ, hj1]; have := hjOf_ge t; omega)
      · have heq : t + 1 = S (jOf t + 1) := by have := hjOf_lt t; omega
        have hj1 : jOf (t + 1) = jOf t + 1 := hjOf_eq heq.ge (heq ▸ hS_strict (jOf t + 1))
        have hloc_end : (locIdx t).succ = Fin.last (T_j (jOf t)) := by
          apply Fin.ext; simp only [locIdx, Fin.val_succ, Fin.val_last]
          have h1 := hjOf_ge t; change t + 1 = S (jOf t) + T_j (jOf t) at heq; omega
        have hloc_start : (locIdx (t + 1)).castSucc = 0 := by
          apply Fin.ext; simp only [locIdx, Fin.val_castSucc, Fin.val_zero]; rw [hj1, heq, Nat.sub_self]
        dsimp only [y]; rw [hloc_start, hloc_end, (hspec_j (jOf (t + 1))).2.1, hj1, (hspec_j (jOf t)).2.2.1]
    rw [hy_succ]; exact ⟨ht_spec.2.1, ht_spec.2.2.1, ht_spec.2.2.2⟩
  · exact ((hspec_j (jOf t)).2.2.2 (locIdx t)).1.trans (compl_subset_compl.mpr (hKopt_mono (Nat.le_add_right s₀ _)))
  · refine ⟨S (N + 1), fun t ht => ?_⟩
    have hj_ge : N + 1 ≤ jOf t := by
      by_contra hlt; push Not at hlt
      have : S (jOf t + 1) ≤ S (N + 1) := hS_mono hlt
      have := hjOf_lt t; omega
    have hKsub : ex.K N ⊆ Kopt (s₀ + jOf t) := by
      have : Kopt (N + 1) = ex.K N := by simp [Kopt]
      rw [← this]; exact hKopt_mono (by omega)
    exact ((hspec_j (jOf t)).2.2.2 (locIdx t)).1.trans (compl_subset_compl.mpr hKsub)
end Chains
section Dipole
lemma dbar_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbarC (fun w => Complex.exp (f w)) z = Complex.exp (f z) * dbarC f z := by
  have hf_exp := (Complex.hasDerivAt_exp (f z)).hasFDerivAt.restrictScalars ℝ
  have hcomp := hf_exp.comp z hf.hasFDerivAt
  unfold dbarC
  have hfcomp : (fun w => Complex.exp (f w)) = Complex.exp ∘ f := rfl
  rw [hfcomp, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring
lemma dbar_pow {f : ℂ → ℂ} {z : ℂ} (n : ℕ) (hf : DifferentiableAt ℝ f z) :
    dbarC (fun w => f w ^ n) z = (n : ℂ) * f z ^ (n - 1) * dbarC f z := by
  induction n with
  | zero => simp [dbar_const]
  | succ n ih =>
    have hpow : (fun w => f w ^ (n + 1)) = fun w => f w ^ n * f w := by ext w; rw [pow_succ]
    have hfn : DifferentiableAt ℝ (fun w => f w ^ n) z := hf.pow n
    rw [hpow, dbar_mul hfn hf, ih]
    cases n with
    | zero => simp
    | succ n => push_cast; simp [pow_succ]; ring
lemma dbar_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (hne : ∀ i ∈ s, f i z ≠ 0) :
    dbarC (fun w => ∏ i ∈ s, f i w) z = (∏ i ∈ s, f i z) * ∑ i ∈ s, dbarC (f i) z / f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dbar_const]
  | insert a s ha ih =>
    have hprod_eq : (fun w => ∏ i ∈ insert a s, f i w) = fun w => f a w * ∏ i ∈ s, f i w := by
      ext w; exact Finset.prod_insert ha
    have hda : DifferentiableAt ℝ (f a) z := hf a (Finset.mem_insert_self a s)
    have hds : DifferentiableAt ℝ (fun w => ∏ i ∈ s, f i w) z := by
      have hf' : ∀ i ∈ s, DifferentiableAt ℝ (f i) z := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ha ih hprod_eq hda hf hne
      induction s using Finset.induction_on with
      | empty => simpa using differentiableAt_const (1 : ℂ)
      | insert b t hb iht =>
        have h1 : (fun w => ∏ i ∈ insert b t, f i w) = fun w => f b w * ∏ i ∈ t, f i w := by
          ext w; exact Finset.prod_insert hb
        rw [h1]
        exact (hf' b (Finset.mem_insert_self b t)).mul (iht fun i hi => hf' i (Finset.mem_insert_of_mem hi))
    rw [hprod_eq, dbar_mul hda hds, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha, Finset.sum_insert ha]
    have hne_a : f a z ≠ 0 := hne a (Finset.mem_insert_self a s)
    field_simp [hne_a]
lemma dipole_quot_mem_slitPlane {z₀ z₁ z : ℂ} (h0 : ‖z₀‖ < 1 / 8) (h1 : ‖z₁‖ < 1 / 8) (hz : 3 / 8 ≤ ‖z‖) :
    (z - z₀) / (z - z₁) ∈ Complex.slitPlane := by
  have hden_lb : (1 / 4 : ℝ) < ‖z - z₁‖ := by
    have := norm_sub_norm_le z z₁; linarith
  have hden_ne : z - z₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hnum_ub : ‖z₁ - z₀‖ < 1 / 4 := by
    have := norm_sub_le z₁ z₀; linarith
  have hq : (z - z₀) / (z - z₁) = 1 + (z₁ - z₀) / (z - z₁) := by
    field_simp [hden_ne]; ring
  have hnorm_lt : ‖(z₁ - z₀) / (z - z₁)‖ < 1 := by
    rw [norm_div, div_lt_one (by linarith)]; linarith
  rw [Complex.mem_slitPlane_iff]; left
  rw [hq, Complex.add_re, Complex.one_re]
  have hre : -‖(z₁ - z₀) / (z - z₁)‖ ≤ ((z₁ - z₀) / (z - z₁)).re := neg_le_of_neg_le (by
    have := Complex.abs_re_le_norm ((z₁ - z₀) / (z - z₁))
    exact (neg_le_abs _).trans this)
  linarith
lemma exists_local_dipole {χ₀ : ℂ → ℝ} {V₀ : Set ℂ} (hV₀o : IsOpen V₀)
    (hcb_V₀ : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ V₀) (hχ₀_cd : ContDiff ℝ ∞ χ₀)
    (hχ₀_supp : HasCompactSupport χ₀) (hχ₀_sub : tsupport χ₀ ⊆ Metric.ball (0 : ℂ) (3 / 4))
    (hχ₀_one : ∀ z ∈ V₀, χ₀ z = 1)
    {z₀ z₁ : ℂ} (h0 : ‖z₀‖ < 1 / 8) (h1 : ‖z₁‖ < 1 / 8) (hne : z₀ ≠ z₁) :
    ∃ (φ β : ℂ → ℂ),
      (∀ z, z ∉ Metric.ball (0 : ℂ) (3 / 4) → φ z = 1 ∧ β z = 0) ∧
      ContDiff ℝ ∞ β ∧
      tsupport β ⊆ Metric.ball (0 : ℂ) (3 / 4) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), φ z = (z - z₀) / (z - z₁) ∧ β z = 0) ∧
      (∀ z, z ≠ z₀ → z ≠ z₁ → φ z ≠ 0 ∧ ContDiffAt ℝ ∞ φ z ∧ dbarC φ z = φ z * β z) := by
  let L : ℂ → ℂ := fun z => (χ₀ z : ℂ) * Complex.log ((z - z₀) / (z - z₁))
  let φ : ℂ → ℂ := fun z => if ‖z‖ < 1 / 2 then (z - z₀) / (z - z₁) else Complex.exp (L z)
  let β : ℂ → ℂ := fun z => if 3 / 8 < ‖z‖ then dbarC L z else 0
  have hlog_hol : ∀ z : ℂ, 3 / 8 < ‖z‖ → DifferentiableAt ℂ (fun w => Complex.log ((w - z₀) / (w - z₁))) z := fun z hz => by
    have hden : z - z₁ ≠ 0 := by
      have := norm_sub_norm_le z z₁; exact norm_pos_iff.mp (by linarith)
    have hq_d : DifferentiableAt ℂ (fun w => (w - z₀) / (w - z₁)) z :=
      (differentiableAt_id.sub (differentiableAt_const z₀)).div
        (differentiableAt_id.sub (differentiableAt_const z₁)) hden
    exact (Complex.differentiableAt_log (dipole_quot_mem_slitPlane h0 h1 hz.le)).comp z hq_d
  have hL_cd : ∀ z : ℂ, 3 / 8 < ‖z‖ → ContDiffAt ℝ ∞ L z := fun z hz => by
    have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hlog_on : DifferentiableOn ℂ (fun w => Complex.log ((w - z₀) / (w - z₁))) {w : ℂ | 3 / 8 < ‖w‖} :=
      fun w hw => (hlog_hol w hw).differentiableWithinAt
    have hlog_cd : ContDiffAt ℝ ∞ (fun w => Complex.log ((w - z₀) / (w - z₁))) z :=
      (((hlog_on.analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hz)
    exact (Complex.ofRealCLM.contDiff.comp hχ₀_cd).contDiffAt.mul hlog_cd
  have hβ_zero_V₀ : ∀ z ∈ V₀, β z = 0 := fun z hzV => by
    dsimp only [β]; split_ifs with hnorm
    · have hev : L =ᶠ[𝓝 z] fun w => Complex.log ((w - z₀) / (w - z₁)) := by
        filter_upwards [hV₀o.mem_nhds hzV] with w hw; simp [L, hχ₀_one w hw]
      rw [dbar_congr_nhds hev, dbar_eq_zero_of_differentiableAt (hlog_hol z hnorm)]
    · rfl
  have hβ_zero_out : ∀ z, z ∉ tsupport χ₀ → β z = 0 := fun z hz => by
    dsimp only [β]; split_ifs with hnorm
    · have hev : L =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hz] with w hw
        simp [L, image_eq_zero_of_notMem_tsupport hw]
      rw [dbar_congr_nhds hev, dbar_const]
    · rfl
  have hφ_eq_exp : ∀ z : ℂ, 3 / 8 < ‖z‖ → φ z = Complex.exp (L z) := fun z hz => by
    dsimp only [φ]; split_ifs with h12
    · have hzV : z ∈ V₀ := hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h12.le))
      have hslit := dipole_quot_mem_slitPlane h0 h1 hz.le
      have hne0 : (z - z₀) / (z - z₁) ≠ 0 := Complex.slitPlane_ne_zero hslit
      simp [L, hχ₀_one z hzV, Complex.exp_log hne0]
    · rfl
  refine ⟨φ, β, fun z hz => ?_, ?_, ?_, fun z hz => ?_, fun z hz0 hz1 => ?_⟩
  · have hz_ts : z ∉ tsupport χ₀ := fun h => hz (hχ₀_sub h)
    have hnorm : (3 / 4 : ℝ) ≤ ‖z‖ := by
      by_contra hlt; push Not at hlt; exact hz (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
    have h12 : ¬ ‖z‖ < 1 / 2 := by linarith
    refine ⟨?_, hβ_zero_out z hz_ts⟩
    dsimp only [φ]; rw [if_neg h12]
    simp [L, image_eq_zero_of_notMem_tsupport hz_ts]
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hnorm : 3 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : β =ᶠ[𝓝 z] dbarC L := by
        filter_upwards [hO.mem_nhds hnorm] with w hw; simp [β, hw]
      have hL_on : ContDiffOn ℝ ∞ L {w : ℂ | 3 / 8 < ‖w‖} := fun w hw => (hL_cd w hw).contDiffWithinAt
      have hdbar_cd : ContDiffOn ℝ ∞ (dbarC L) {w : ℂ | 3 / 8 < ‖w‖} := by
        have hfd : ContDiffOn ℝ ∞ (fderiv ℝ L) {w : ℂ | 3 / 8 < ‖w‖} :=
          hL_on.fderiv_of_isOpen hO (m := ∞) (by simp)
        have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
        have h2 := (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
        exact (contDiffOn_const (c := (1 / 2 : ℂ))).mul (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))
      exact (hdbar_cd.contDiffAt (hO.mem_nhds hnorm)).congr_of_eventuallyEq hev
    · have hzV : z ∈ V₀ := hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hev : β =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hV₀o.mem_nhds hzV] with w hw; exact hβ_zero_V₀ w hw
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine closure_minimal (fun z hz => ?_) (isClosed_tsupport χ₀) |>.trans hχ₀_sub
    by_contra hnot; exact hz (hβ_zero_out z hnot)
  · have hnorm : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact ⟨by simp only [φ, if_pos hnorm], hβ_zero_V₀ z (hcb_V₀ (Metric.ball_subset_closedBall hz))⟩
  · by_cases hnorm : 3 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 3 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hev : φ =ᶠ[𝓝 z] fun w => Complex.exp (L w) := by
        filter_upwards [hO.mem_nhds hnorm] with w hw; exact hφ_eq_exp w hw
      have hcd : ContDiffAt ℝ ∞ (fun w => Complex.exp (L w)) z :=
        ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).contDiffAt.comp z (hL_cd z hnorm)
      refine ⟨by rw [hφ_eq_exp z hnorm]; exact Complex.exp_ne_zero _, hcd.congr_of_eventuallyEq hev, ?_⟩
      rw [dbar_congr_nhds hev, dbar_exp ((hL_cd z hnorm).differentiableAt (by simp)), hφ_eq_exp z hnorm]
      simp [β, hnorm]
    · have h12 : ‖z‖ < 1 / 2 := by linarith
      have hO : IsOpen (Metric.ball (0 : ℂ) (1 / 2) \ {z₁}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hzO : z ∈ Metric.ball (0 : ℂ) (1 / 2) \ {z₁} :=
        ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; exact h12), hz1⟩
      have hev : φ =ᶠ[𝓝 z] fun w => (w - z₀) / (w - z₁) := by
        filter_upwards [hO.mem_nhds hzO] with w hw
        have hw12 : ‖w‖ < 1 / 2 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp hw.1
        simp only [φ, if_pos hw12]
      have hq_hol : DifferentiableOn ℂ (fun w => (w - z₀) / (w - z₁)) (Metric.ball (0 : ℂ) (1 / 2) \ {z₁}) :=
        fun w hw => ((differentiableAt_id.sub (differentiableAt_const z₀)).div
          (differentiableAt_id.sub (differentiableAt_const z₁)) (sub_ne_zero.mpr hw.2)).differentiableWithinAt
      have hcd : ContDiffAt ℝ ∞ (fun w => (w - z₀) / (w - z₁)) z :=
        (((hq_hol.analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hzO)
      have hne0 : (z - z₀) / (z - z₁) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hz0) (sub_ne_zero.mpr hz1)
      refine ⟨by rw [show φ z = (z - z₀) / (z - z₁) from if_pos h12]; exact hne0, hcd.congr_of_eventuallyEq hev, ?_⟩
      rw [dbar_congr_nhds hev, dbar_eq_zero_of_differentiableAt (hq_hol.differentiableAt (hO.mem_nhds hzO)),
        hβ_zero_V₀ z (hcb_V₀ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))), mul_zero]
end Dipole
section WeierstrassMain
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
theorem weierstrass_theorem (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    (A : HoloAtlas X) (Z : Set X) (hZ_fin : ∀ K : Set X, IsCompact K → (Z ∩ K).Finite)
    (m : X → ℕ) (hm_pos : ∀ p ∈ Z, 0 < m p) :
    ∃ h : X → ℂ,
      (∀ i : A.ι, DifferentiableOn ℂ (fun z => h ((A.chart i).invFun z)) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ x ∉ Z, h x ≠ 0) ∧
      (∀ p ∈ Z, ∀ i : A.ι, p ∈ (A.chart i).source →
        ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ((A.chart i).toFun p) ∧ g ((A.chart i).toFun p) ≠ 0 ∧
          (fun w => h ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun p)]
            fun w => (w - (A.chart i).toFun p) ^ (m p) * g w) := by
  classical
  obtain ⟨ex⟩ := exists_rungeExhaustion (X := X)
  obtain ⟨χ₀, V₀, hV₀o, hcb_V₀, hχ₀_cd, hχ₀_supp, hχ₀_sub, hχ₀_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 3 / 4))
  have hchain : ∀ p : Z, ∃ (y : ℕ → X) (d : ℕ → DiscChart X),
      y 0 = p.1 ∧
      (∀ t : ℕ, y t ∈ (d t).subSource (1 / 8) ∧ y (t + 1) ∈ (d t).subSource (1 / 8) ∧ y t ≠ y (t + 1)) ∧
      (∀ N : ℕ, p.1 ∉ ex.K N → ∀ t : ℕ, closure (d t).source ⊆ (ex.K N)ᶜ) ∧
      (∀ N : ℕ, ∃ T_N : ℕ, ∀ t ≥ T_N, closure (d t).source ⊆ (ex.K N)ᶜ) := fun p => by
    have hex_p : ∃ n : ℕ, p.1 ∈ ex.K n := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ p.1)
    let s₀ := Nat.find hex_p
    have hp_not : p.1 ∉ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1)) := by
      split_ifs with h0
      · exact notMem_empty _
      · exact Nat.find_min hex_p (by omega : s₀ - 1 < s₀)
    obtain ⟨y, d, hy0, hstep, hbase, hesc⟩ := exists_escaping_chain hnc ex p.1 s₀ hp_not
    refine ⟨y, d, hy0, hstep, fun N hpN t => ?_, hesc⟩
    have hs_ge : N + 1 ≤ s₀ := by
      by_contra hlt; push Not at hlt
      exact hpN (exhaustion_K_mono ex (by omega : s₀ ≤ N) (Nat.find_spec hex_p))
    have hKsub : ex.K N ⊆ (if s₀ = 0 then (∅ : Set X) else ex.K (s₀ - 1)) := by
      rw [if_neg (by omega : s₀ ≠ 0)]
      exact exhaustion_K_mono ex (by omega : N ≤ s₀ - 1)
    exact (hbase t).trans (compl_subset_compl.mpr hKsub)
  choose y d hy0 hstep hbase hesc using hchain
  have hloc_fin : ∀ N : ℕ, { pt : Z × ℕ | (closure (d pt.1 pt.2).source ∩ ex.K N).Nonempty }.Finite := fun N => by
    have hZN_fin : { p : Z | p.1 ∈ ex.K N }.Finite := by
      have h1 := (hZ_fin (ex.K N) (ex.compact N)).preimage (f := (Subtype.val : Z → X)) Subtype.val_injective.injOn
      exact h1.subset fun p hp => ⟨p.2, hp⟩
    let T_of : Z → ℕ := fun p => Classical.choose (hesc p N)
    have hsub : { pt : Z × ℕ | (closure (d pt.1 pt.2).source ∩ ex.K N).Nonempty } ⊆
        ⋃ p ∈ { p : Z | p.1 ∈ ex.K N }, ({p} : Set Z) ×ˢ (Finset.range (T_of p) : Set ℕ) := by
      rintro ⟨p, t⟩ ⟨x, hxd, hxK⟩
      have hpK : p.1 ∈ ex.K N := by
        by_contra hpN; exact hbase p N hpN t hxd hxK
      have ht_lt : t < T_of p := by
        by_contra hge; push Not at hge
        exact Classical.choose_spec (hesc p N) t hge hxd hxK
      exact mem_biUnion hpK ⟨rfl, Finset.mem_range.mpr ht_lt⟩
    exact (hZN_fin.biUnion fun p _ => (finite_singleton p).prod (Finset.finite_toSet _)).subset hsub
  have hdip : ∀ pt : Z × ℕ, ∃ (φ β : ℂ → ℂ),
      (∀ z, z ∉ Metric.ball (0 : ℂ) (3 / 4) → φ z = 1 ∧ β z = 0) ∧
      ContDiff ℝ ∞ β ∧
      tsupport β ⊆ Metric.ball (0 : ℂ) (3 / 4) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), φ z = (z - (d pt.1 pt.2).toFun (y pt.1 pt.2)) /
        (z - (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))) ∧ β z = 0) ∧
      (∀ z, z ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) → z ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) →
        φ z ≠ 0 ∧ ContDiffAt ℝ ∞ φ z ∧ dbarC φ z = φ z * β z) := fun pt => by
    have hs := hstep pt.1 pt.2
    have h0 : ‖(d pt.1 pt.2).toFun (y pt.1 pt.2)‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_zero_right] using toFun_mem_ball_of_subSource (d pt.1 pt.2) hs.1
    have h1 : ‖(d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))‖ < 1 / 8 := by
      simpa [Metric.mem_ball, dist_zero_right] using toFun_mem_ball_of_subSource (d pt.1 pt.2) hs.2.1
    have hne : (d pt.1 pt.2).toFun (y pt.1 pt.2) ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun heq =>
      hs.2.2 (by
        have := congrArg (d pt.1 pt.2).invFun heq
        rwa [(d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) hs.1),
          (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) hs.2.1)] at this)
    exact exists_local_dipole hV₀o hcb_V₀ hχ₀_cd hχ₀_supp hχ₀_sub hχ₀_one h0 h1 hne
  choose φ_loc β_loc hdip_out hdip_cd hdip_ts hdip_in hdip_dbar using hdip
  let φ_X : Z × ℕ → X → ℂ := fun pt x =>
    if x ∈ (d pt.1 pt.2).source then φ_loc pt ((d pt.1 pt.2).toFun x) else 1
  let α_term : Z × ℕ → A.ι → X → ℂ := fun pt i x =>
    if x ∈ (d pt.1 pt.2).source ∧ x ∈ (A.chart i).source then
      (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ((A.chart i).toFun x)) *
        β_loc pt ((d pt.1 pt.2).toFun x)
    else 0
  have hα_term_cd : ∀ (pt : Z × ℕ) (i : A.ι),
      ContDiffOn ℝ ∞ (fun w => α_term pt i ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun pt i => by
    intro w hw
    have hxs := (A.chart i).mem_source_of_invFun hw
    let x := (A.chart i).invFun w
    by_cases hxd : x ∈ (d pt.1 pt.2).source
    · have hO := isOpen_transDom (A.chart i) (d pt.1 pt.2)
      have hwO : w ∈ transDom (A.chart i) (d pt.1 pt.2) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (d pt.1 pt.2) hxs hxd
      have hev : (fun ζ => α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ =>
          (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ζ) *
            β_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ) := by
        filter_upwards [hO.mem_nhds hwO] with ζ hζ
        rcases hζ with ⟨q, ⟨hqd, hqi⟩, rfl⟩
        simp [α_term, (A.chart i).left_inv hqi, hqd, hqi, transMap_eq _ _ hqi]
      have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) (d pt.1 pt.2)) w :=
        ((((transMap_differentiableOn _ _).analyticOnNhd hO).contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hwO)
      have hder_cd : ContDiffAt ℝ ∞ (fun ζ => star (deriv (transMap (A.chart i) (d pt.1 pt.2)) ζ)) w :=
        Complex.conjCLE.contDiff.contDiffAt.comp _
          (((((transMap_differentiableOn _ _).analyticOnNhd hO).deriv.contDiffOn (n := ∞) hO.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hO.mem_nhds hwO))
      exact (((contDiffAt_const.mul hder_cd).mul ((hdip_cd pt).contDiffAt.comp _ htr_cd)).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
      have hxnotK : x ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hxd (closedSubSource_subset_source _ (by norm_num) h)
      have hO := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
      have hev : (fun ζ => α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hO.mem_nhds ⟨x, ⟨hxnotK, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqK, hqi⟩, rfl⟩
        simp only [α_term, (A.chart i).left_inv hqi]
        split_ifs with hq
        · have hnot34 : (d pt.1 pt.2).toFun q ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
            hqK (subSource_subset_closedSubSource _ le_rfl (by
              have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
              rwa [(d pt.1 pt.2).left_inv hq.1] at this))
          rw [(hdip_out pt _ hnot34).2, mul_zero]
        · rfl
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hα_term_compat : ∀ (pt : Z × ℕ) (i j : A.ι) (x : X), x ∈ (A.chart i).source → x ∈ (A.chart j).source →
      α_term pt i x = star (deriv (transMap (A.chart i) (A.chart j)) ((A.chart i).toFun x)) * α_term pt j x := by
    intro pt i j x hxi hxj
    dsimp only [α_term]
    by_cases hxd : x ∈ (d pt.1 pt.2).source
    · rw [if_pos ⟨hxd, hxi⟩, if_pos ⟨hxd, hxj⟩]
      have hch := transMap_deriv_comp (A.chart i) (A.chart j) (d pt.1 pt.2) hxi hxj hxd
      rw [hch, star_mul]; ring
    · rw [if_neg (fun h => hxd h.1), if_neg (fun h => hxd h.1), mul_zero]
  let α : Form01 (HoloCocycle.trivial A) Set.univ :=
    { val := fun i x _ => ∑' pt : Z × ℕ, α_term pt i x
      smooth := fun i a => by
        intro w hw
        have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
          rcases hw with ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
        let x := (A.chart i).invFun w
        have hxs := (A.chart i).mem_source_of_invFun hw_ball
        obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
        let O := interior (ex.K (N + 1)) ∩ (A.chart i).source
        have hOo : IsOpen O := isOpen_interior.inter (A.chart i).isOpen_source
        have hxO : x ∈ O := ⟨ex.subset_interior_succ N hN, hxs⟩
        let F : Finset (Z × ℕ) := (hloc_fin (N + 1)).toFinset
        have hev : (fun ζ => ∑' pt : Z × ℕ, α_term pt i ((A.chart i).invFun ζ)) =ᶠ[𝓝 w]
            fun ζ => ∑ pt ∈ F, α_term pt i ((A.chart i).invFun ζ) := by
          filter_upwards [((A.chart i).toFun_image_open hOo).mem_nhds ⟨x, ⟨hxO, hxs⟩, (A.chart i).right_inv hw_ball⟩] with ζ hζ
          rcases hζ with ⟨q, ⟨⟨hq_int, hqi⟩, _⟩, rfl⟩
          rw [(A.chart i).left_inv hqi]
          refine tsum_eq_sum fun pt hptF => ?_
          have hnot_d : q ∉ (d pt.1 pt.2).source := fun hqd =>
            hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨q, subset_closure hqd, interior_subset hq_int⟩)
          simp [α_term, hnot_d]
        have hsum_cd : ContDiffAt ℝ ∞ (fun ζ => ∑ pt ∈ F, α_term pt i ((A.chart i).invFun ζ)) w :=
          ContDiffAt.sum fun pt _ => (hα_term_cd pt i).contDiffAt (Metric.isOpen_ball.mem_nhds hw_ball)
        exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
      compat := fun i j x _ hxi hxj => by
        obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
        let F : Finset (Z × ℕ) := (hloc_fin N).toFinset
        have h0_out : ∀ (k : A.ι) (pt : Z × ℕ), pt ∉ F → α_term pt k x = 0 := fun k pt hpt => by
          have hnot : x ∉ (d pt.1 pt.2).source := fun hxd =>
            hpt ((hloc_fin N).mem_toFinset.mpr ⟨x, subset_closure hxd, hN⟩)
          simp [α_term, hnot]
        ext a; simp only [HoloCocycle.trivial, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
        rw [tsum_eq_sum (h0_out i), tsum_eq_sum (h0_out j), Finset.mul_sum]
        refine Finset.sum_congr rfl fun pt _ => hα_term_compat pt i j x hxi hxj }
  obtain ⟨u, hu_dbar⟩ := hMal A 1 (HoloCocycle.trivial A) α
  let u_fn : X → ℂ := fun x => u.val (A.cover x).choose x 0
  have hu_eq : ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → u_fn x = u.val i x 0 := fun i x hxi => by
    have hc := u.compat (A.cover x).choose i x (mem_univ x) (A.cover x).choose_spec hxi
    simpa [HoloCocycle.trivial, u_fn] using congrFun hc 0
  let h₀ : X → ℂ := fun x => Complex.exp (-u_fn x) * ∏' pt : Z × ℕ, (φ_X pt x) ^ (m pt.1.1)
  have hloc_factor : ∀ (i : A.ι) (x₀ : X), x₀ ∈ (A.chart i).source →
      ∃ (δ : ℝ) (L : ℂ), 0 < δ ∧ Metric.ball ((A.chart i).toFun x₀) δ ⊆ Metric.ball (0 : ℂ) 1 ∧
        L ≠ 0 ∧
        DifferentiableOn ℂ (fun w => h₀ ((A.chart i).invFun w)) (Metric.ball ((A.chart i).toFun x₀) δ \ {(A.chart i).toFun x₀}) ∧
        Tendsto (fun w => h₀ ((A.chart i).invFun w) / (w - (A.chart i).toFun x₀) ^ (if x₀ ∈ Z then m x₀ else 0))
          (𝓝[≠] ((A.chart i).toFun x₀)) (𝓝 L) := by
    intro i x₀ hxi₀
    let w₀ := (A.chart i).toFun x₀
    obtain ⟨N, hN⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x₀)
    let O₀ := interior (ex.K (N + 1)) ∩ (A.chart i).source
    have hO₀o : IsOpen O₀ := isOpen_interior.inter (A.chart i).isOpen_source
    have hx₀O : x₀ ∈ O₀ := ⟨ex.subset_interior_succ N hN, hxi₀⟩
    let F : Finset (Z × ℕ) := (hloc_fin (N + 1)).toFinset
    let badPts : Set X := ⋃ pt ∈ (F : Set (Z × ℕ)), ({y pt.1 pt.2, y pt.1 (pt.2 + 1)} : Set X) \ {x₀}
    have hbad_fin : badPts.Finite :=
      F.finite_toSet.biUnion fun pt _ => ((finite_singleton _).union (finite_singleton _)).diff
    have hx₀_not_bad : x₀ ∉ badPts := by
      simp [badPts]
    let O := O₀ \ badPts
    have hOo : IsOpen O := hO₀o.sdiff hbad_fin.isClosed
    have hx₀O' : x₀ ∈ O := ⟨hx₀O, hx₀_not_bad⟩
    have hO_im : IsOpen ((A.chart i).toFun '' (O ∩ (A.chart i).source)) := (A.chart i).toFun_image_open hOo
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hO_im w₀ ⟨x₀, ⟨hx₀O', hxi₀⟩, rfl⟩
    have hδ_ball : Metric.ball w₀ δ ⊆ Metric.ball (0 : ℂ) 1 := hδ_sub.trans (by
      rintro _ ⟨q, ⟨_, hqi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hqi)
    have hout_F : ∀ w ∈ Metric.ball w₀ δ, ∀ pt : Z × ℕ, pt ∉ F →
        (A.chart i).invFun w ∉ (d pt.1 pt.2).source ∧ φ_X pt ((A.chart i).invFun w) = 1 ∧ α_term pt i ((A.chart i).invFun w) = 0 := by
      intro w hw pt hptF
      rcases hδ_sub hw with ⟨q, ⟨⟨⟨hq_int, _⟩, _⟩, hqi⟩, hqw⟩
      have hqeq : (A.chart i).invFun w = q := by rw [← hqw, (A.chart i).left_inv hqi]
      have hnot : q ∉ (d pt.1 pt.2).source := fun hqd =>
        hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨q, subset_closure hqd, interior_subset hq_int⟩)
      rw [hqeq]; exact ⟨hnot, by simp [φ_X, hnot], by simp [α_term, hnot]⟩
    have hno_node : ∀ w ∈ Metric.ball w₀ δ \ {w₀}, ∀ pt ∈ F,
        (A.chart i).invFun w ≠ y pt.1 pt.2 ∧ (A.chart i).invFun w ≠ y pt.1 (pt.2 + 1) := by
      intro w ⟨hw, hwne⟩ pt hptF
      rcases hδ_sub hw with ⟨q, ⟨⟨_, hqnb⟩, hqi⟩, hqw⟩
      have hqeq : (A.chart i).invFun w = q := by rw [← hqw, (A.chart i).left_inv hqi]
      have hqne : q ≠ x₀ := fun h => hwne (by rw [← hqw, h]; rfl)
      rw [hqeq]
      exact ⟨fun h => hqnb (mem_biUnion hptF ⟨Or.inl h, hqne⟩),
             fun h => hqnb (mem_biUnion hptF ⟨Or.inr h, hqne⟩)⟩
    have hhol_punct : DifferentiableOn ℂ (fun w => h₀ ((A.chart i).invFun w)) (Metric.ball w₀ δ \ {w₀}) := by
      intro w hw
      have hwO : w ∈ Metric.ball w₀ δ \ {w₀} := hw
      have hOp : IsOpen (Metric.ball w₀ δ \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hprod_eq : (fun ζ => h₀ ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ =>
          Complex.exp (-u.val i ((A.chart i).invFun ζ) 0) * ∏ pt ∈ F, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1) := by
        filter_upwards [hOp.mem_nhds hwO] with ζ hζ
        dsimp only [h₀]
        rw [hu_eq i _ ((A.chart i).mem_source_of_invFun (hδ_ball hζ.1)),
          tprod_eq_prod (fun pt hptF => by rw [(hout_F ζ hζ.1 pt hptF).2.1, one_pow])]
      have hfac : ∀ pt ∈ F,
          φ_X pt ((A.chart i).invFun w) ≠ 0 ∧
          DifferentiableAt ℝ (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w ∧
          dbarC (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w =
            (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) * α_term pt i ((A.chart i).invFun w) := by
        intro pt hptF
        let q := (A.chart i).invFun w
        have hqi := (A.chart i).mem_source_of_invFun (hδ_ball hwO.1)
        by_cases hqd : q ∈ (d pt.1 pt.2).source
        · have hTd := isOpen_transDom (A.chart i) (d pt.1 pt.2)
          have hwT : w ∈ transDom (A.chart i) (d pt.1 pt.2) := by
            simpa [(A.chart i).right_inv (hδ_ball hwO.1)] using mem_transDom_of_mem (A.chart i) (d pt.1 pt.2) hqi hqd
          have hne01 := hno_node w hwO pt hptF
          have hz_ne0 : (d pt.1 pt.2).toFun q ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) := fun h =>
            hne01.1 (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hqd,
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this)
          have hz_ne1 : (d pt.1 pt.2).toFun q ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun h =>
            hne01.2 (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hqd,
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this)
          obtain ⟨hφne, hφcd, hφdb⟩ := hdip_dbar pt ((d pt.1 pt.2).toFun q) hz_ne0 hz_ne1
          have hev_φ : (fun ζ => φ_X pt ((A.chart i).invFun ζ)) =ᶠ[𝓝 w]
              fun ζ => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ) := by
            filter_upwards [hTd.mem_nhds hwT] with ζ hζ
            rcases hζ with ⟨p', ⟨hp'd, hp'i⟩, rfl⟩
            simp [φ_X, (A.chart i).left_inv hp'i, hp'd, transMap_eq _ _ hp'i]
          have htr_hol : DifferentiableAt ℂ (transMap (A.chart i) (d pt.1 pt.2)) w :=
            (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
          have htr_val : transMap (A.chart i) (d pt.1 pt.2) w = (d pt.1 pt.2).toFun q := rfl
          have hφ_da : DifferentiableAt ℝ (fun ζ => φ_X pt ((A.chart i).invFun ζ)) w :=
            ((hφcd.differentiableAt (by simp)).comp w (htr_hol.restrictScalars ℝ)).congr_of_eventuallyEq hev_φ
          have hφ_db : dbarC (fun ζ => φ_X pt ((A.chart i).invFun ζ)) w =
              star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) * (φ_loc pt ((d pt.1 pt.2).toFun q) * β_loc pt ((d pt.1 pt.2).toFun q)) := by
            have hφ_da_tr : DifferentiableAt ℝ (φ_loc pt) (transMap (A.chart i) (d pt.1 pt.2) w) :=
              hφcd.differentiableAt (by simp)
            rw [dbar_congr_nhds hev_φ,
              show (fun ζ => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) ζ)) = φ_loc pt ∘ transMap (A.chart i) (d pt.1 pt.2) from rfl,
              dbar_comp_holomorphic hφ_da_tr htr_hol, htr_val, hφdb]
          have hφX_q : φ_X pt ((A.chart i).invFun w) = φ_loc pt ((d pt.1 pt.2).toFun q) := if_pos hqd
          have hα_q : α_term pt i ((A.chart i).invFun w) =
              (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) * β_loc pt ((d pt.1 pt.2).toFun q) := by
            have hqi_both : (A.chart i).invFun w ∈ (d pt.1 pt.2).source ∧ (A.chart i).invFun w ∈ (A.chart i).source := ⟨hqd, hqi⟩
            dsimp only [α_term]; rw [if_pos hqi_both, (A.chart i).right_inv (hδ_ball hwO.1)]
          refine ⟨by rw [hφX_q]; exact hφne, hφ_da.pow (m pt.1.1), ?_⟩
          rw [dbar_pow (m pt.1.1) hφ_da, hφ_db, hφX_q, hα_q]
          have hm1 : 1 ≤ m pt.1.1 := hm_pos pt.1.1 pt.1.2
          have hpow_mul : (φ_loc pt ((d pt.1 pt.2).toFun q)) ^ (m pt.1.1 - 1) * φ_loc pt ((d pt.1 pt.2).toFun q) =
              (φ_loc pt ((d pt.1 pt.2).toFun q)) ^ (m pt.1.1) := by
            rw [← pow_succ, Nat.sub_add_cancel hm1]
          linear_combination (m pt.1.1 : ℂ) * star (deriv (transMap (A.chart i) (d pt.1 pt.2)) w) *
            β_loc pt ((d pt.1 pt.2).toFun q) * hpow_mul
        · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
          have hqnotK : q ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hqd (closedSubSource_subset_source _ (by norm_num) h)
          have hOc := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
          have hev1 : (fun ζ => φ_X pt ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 1 := by
            filter_upwards [hOc.mem_nhds ⟨q, ⟨hqnotK, hqi⟩, (A.chart i).right_inv (hδ_ball hwO.1)⟩] with ζ hζ
            rcases hζ with ⟨p', ⟨hp'K, hp'i⟩, rfl⟩
            simp only [φ_X, (A.chart i).left_inv hp'i]
            split_ifs with hp'd
            · have hnot34 : (d pt.1 pt.2).toFun p' ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
                hp'K (subSource_subset_closedSubSource _ le_rfl (by
                  have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
                  rwa [(d pt.1 pt.2).left_inv hp'd] at this))
              exact (hdip_out pt _ hnot34).1
            · rfl
          have hev_pow : (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) =ᶠ[𝓝 w] fun _ => 1 :=
            hev1.mono fun ζ hζ => by simp [hζ]
          have hφX_q : φ_X pt ((A.chart i).invFun w) = 1 := if_neg hqd
          have hα_q : α_term pt i ((A.chart i).invFun w) = 0 := if_neg (fun h => hqd h.1)
          refine ⟨by rw [hφX_q]; exact one_ne_zero, differentiableAt_const (1 : ℂ) |>.congr_of_eventuallyEq hev_pow, ?_⟩
          rw [dbar_congr_nhds hev_pow, dbar_const, hα_q, mul_zero]
      have hu_da : DifferentiableAt ℝ (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) w :=
        (((u.smooth i 0).contDiffAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
          ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun (hδ_ball hwO.1)⟩,
            (A.chart i).right_inv (hδ_ball hwO.1)⟩)).differentiableAt (by simp)).neg
      have hexp_da : DifferentiableAt ℝ (fun ζ => Complex.exp (-u.val i ((A.chart i).invFun ζ) 0)) w :=
        ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp w hu_da
      have hprod_da : DifferentiableAt ℝ (fun ζ => ∏ pt ∈ F, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w := by
        suffices ∀ s : Finset (Z × ℕ),
            (∀ pt ∈ s, DifferentiableAt ℝ (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w) →
            DifferentiableAt ℝ (fun ζ => ∏ pt ∈ s, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w from
          this F fun pt hptF => (hfac pt hptF).2.1
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp [differentiableAt_const]
        | insert b t hb iht =>
          intro hst
          have h1 : (fun ζ => ∏ pt ∈ insert b t, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) =
              fun ζ => (φ_X b ((A.chart i).invFun ζ)) ^ (m b.1.1) *
                ∏ pt ∈ t, (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1) := by ext ζ; exact Finset.prod_insert hb
          rw [h1]
          exact (hst b (Finset.mem_insert_self b t)).mul (iht fun pt hpt => hst pt (Finset.mem_insert_of_mem hpt))
      have hda_all : DifferentiableAt ℝ (fun ζ => h₀ ((A.chart i).invFun ζ)) w :=
        (hexp_da.mul hprod_da).congr_of_eventuallyEq hprod_eq
      refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨hda_all, ?_⟩).differentiableWithinAt
      rw [dbar_congr_nhds hprod_eq, dbar_mul hexp_da hprod_da, dbar_exp hu_da,
        dbar_finset_prod F (fun pt hptF => (hfac pt hptF).2.1) (fun pt hptF => pow_ne_zero _ (hfac pt hptF).1)]
      have hsum_eq : ∑ pt ∈ F, dbarC (fun ζ => (φ_X pt ((A.chart i).invFun ζ)) ^ (m pt.1.1)) w /
          (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) = ∑ pt ∈ F, α_term pt i ((A.chart i).invFun w) :=
        Finset.sum_congr rfl fun pt hptF => by
          rw [(hfac pt hptF).2.2, mul_div_cancel_left₀ _ (pow_ne_zero _ (hfac pt hptF).1)]
      have hu_db : dbarC (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) w = -∑ pt ∈ F, α_term pt i ((A.chart i).invFun w) := by
        have hneg : (fun ζ => -u.val i ((A.chart i).invFun ζ) 0) = fun ζ => (-1 : ℂ) * u.val i ((A.chart i).invFun ζ) 0 := by
          ext ζ; ring
        have hu_pos_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) 0) w := by simpa using hu_da.neg
        rw [hneg, dbar_const_mul (-1 : ℂ) hu_pos_da]
        have hdb := congrFun (hu_dbar i ((A.chart i).invFun w) ((A.chart i).mem_source_of_invFun (hδ_ball hwO.1))) 0
        dsimp only [dbarSec, α] at hdb
        rw [(A.chart i).right_inv (hδ_ball hwO.1)] at hdb
        rw [hdb, tsum_eq_sum (fun pt hptF => (hout_F w hwO.1 pt hptF).2.2)]; ring
      rw [hsum_eq, hu_db]; ring
    let e_pt : Z × ℕ → ℤ := fun pt =>
      if y pt.1 pt.2 = x₀ then (m pt.1.1 : ℤ) else if y pt.1 (pt.2 + 1) = x₀ then -(m pt.1.1 : ℤ) else 0
    have hfac_lim : ∀ pt ∈ F, ∃ L_pt : ℂ, L_pt ≠ 0 ∧
        Tendsto (fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt))
          (𝓝[≠] w₀) (𝓝 L_pt) := by
      intro pt hptF
      by_cases hy0_eq : y pt.1 pt.2 = x₀
      · have hne1 : y pt.1 (pt.2 + 1) ≠ x₀ := fun h => (hstep pt.1 pt.2).2.2 (hy0_eq.trans h.symm)
        have hxd : x₀ ∈ (d pt.1 pt.2).subSource (1 / 8) := hy0_eq ▸ (hstep pt.1 pt.2).1
        have hxd_s : x₀ ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hxd
        let τ := transMap (A.chart i) (d pt.1 pt.2)
        have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
          ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
            (mem_transDom_of_mem _ _ hxi₀ hxd_s))).hasDerivAt
        have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hxi₀ hxd_s
        have hτ0 : τ w₀ = (d pt.1 pt.2).toFun (y pt.1 pt.2) := by rw [hy0_eq]; exact transMap_eq _ _ hxi₀
        let z₁ := (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1))
        have hsub_ne : τ w₀ - z₁ ≠ 0 := sub_ne_zero.mpr fun h => hne1 (by
          have := congrArg (d pt.1 pt.2).invFun h
          rw [hτ0, (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1),
            (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this
          exact this.symm.trans hy0_eq)
        have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
          (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
        have hden_t : Tendsto (fun w => τ w - z₁) (𝓝[≠] w₀) (𝓝 (τ w₀ - z₁)) :=
          ((hτ_d.continuousAt.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
        have hq_t : Tendsto (fun w => ((τ w - τ w₀) / (w - w₀) / (τ w - z₁)) ^ (m pt.1.1)) (𝓝[≠] w₀)
            (𝓝 ((deriv τ w₀ / (τ w₀ - z₁)) ^ (m pt.1.1))) :=
          ((hslope.div hden_t hsub_ne).pow (m pt.1.1))
        have hev : (fun w => ((τ w - τ w₀) / (w - w₀) / (τ w - z₁)) ^ (m pt.1.1)) =ᶠ[𝓝[≠] w₀]
            fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt) := by
          have hO12 := (A.chart i).toFun_image_open ((d pt.1 pt.2).isOpen_subSource (1 / 2))
          have hx12 : x₀ ∈ (d pt.1 pt.2).subSource (1 / 2) := subSource_mono _ (by norm_num) hxd
          filter_upwards [nhdsWithin_le_nhds (hO12.mem_nhds ⟨x₀, ⟨hx12, hxi₀⟩, rfl⟩), self_mem_nhdsWithin] with w hw hne_w
          rcases hw with ⟨q, ⟨hq12, hqi⟩, rfl⟩
          have hqd : q ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hq12
          have hφq : φ_X pt ((A.chart i).invFun ((A.chart i).toFun q)) = (τ ((A.chart i).toFun q) - τ w₀) / (τ ((A.chart i).toFun q) - z₁) := by
            rw [(A.chart i).left_inv hqi, show φ_X pt q = φ_loc pt ((d pt.1 pt.2).toFun q) from if_pos hqd,
              (hdip_in pt _ (toFun_mem_ball_of_subSource _ hq12)).1, ← hτ0, ← transMap_eq (A.chart i) (d pt.1 pt.2) hqi]
          rw [hφq]; simp only [e_pt, if_pos hy0_eq, zpow_natCast]
          rw [div_pow, div_pow, div_pow, div_div, div_div, mul_comm]
        exact ⟨(deriv τ w₀ / (τ w₀ - z₁)) ^ (m pt.1.1), pow_ne_zero _ (div_ne_zero hder_ne hsub_ne), hq_t.congr' hev⟩
      · by_cases hy1_eq : y pt.1 (pt.2 + 1) = x₀
        · have hxd : x₀ ∈ (d pt.1 pt.2).subSource (1 / 8) := hy1_eq ▸ (hstep pt.1 pt.2).2.1
          have hxd_s : x₀ ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hxd
          let τ := transMap (A.chart i) (d pt.1 pt.2)
          have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
            ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
              (mem_transDom_of_mem _ _ hxi₀ hxd_s))).hasDerivAt
          have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hxi₀ hxd_s
          have hτ1 : τ w₀ = (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := by rw [hy1_eq]; exact transMap_eq _ _ hxi₀
          let z₀ := (d pt.1 pt.2).toFun (y pt.1 pt.2)
          have hsub_ne : τ w₀ - z₀ ≠ 0 := sub_ne_zero.mpr fun h => hy0_eq (by
            have := congrArg (d pt.1 pt.2).invFun h
            rw [hτ1, (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1),
              (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this
            exact this.symm.trans hy1_eq)
          have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
            (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
          have hnum_t : Tendsto (fun w => τ w - z₀) (𝓝[≠] w₀) (𝓝 (τ w₀ - z₀)) :=
            ((hτ_d.continuousAt.sub continuousAt_const).tendsto).mono_left nhdsWithin_le_nhds
          have hq_t : Tendsto (fun w => ((τ w - z₀) / ((τ w - τ w₀) / (w - w₀))) ^ (m pt.1.1)) (𝓝[≠] w₀)
              (𝓝 (((τ w₀ - z₀) / deriv τ w₀) ^ (m pt.1.1))) :=
            ((hnum_t.div hslope hder_ne).pow (m pt.1.1))
          have hev : (fun w => ((τ w - z₀) / ((τ w - τ w₀) / (w - w₀))) ^ (m pt.1.1)) =ᶠ[𝓝[≠] w₀]
              fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1) / (w - w₀) ^ (e_pt pt) := by
            have hO12 := (A.chart i).toFun_image_open ((d pt.1 pt.2).isOpen_subSource (1 / 2))
            have hx12 : x₀ ∈ (d pt.1 pt.2).subSource (1 / 2) := subSource_mono _ (by norm_num) hxd
            filter_upwards [nhdsWithin_le_nhds (hO12.mem_nhds ⟨x₀, ⟨hx12, hxi₀⟩, rfl⟩), self_mem_nhdsWithin] with w hw hne_w
            rcases hw with ⟨q, ⟨hq12, hqi⟩, rfl⟩
            have hqd : q ∈ (d pt.1 pt.2).source := Malgrange.subSource_subset_source _ (by norm_num) hq12
            have hφq : φ_X pt ((A.chart i).invFun ((A.chart i).toFun q)) = (τ ((A.chart i).toFun q) - z₀) / (τ ((A.chart i).toFun q) - τ w₀) := by
              rw [(A.chart i).left_inv hqi, show φ_X pt q = φ_loc pt ((d pt.1 pt.2).toFun q) from if_pos hqd,
                (hdip_in pt _ (toFun_mem_ball_of_subSource _ hq12)).1, ← hτ1, ← transMap_eq (A.chart i) (d pt.1 pt.2) hqi]
            rw [hφq]; simp only [e_pt, if_neg hy0_eq, if_pos hy1_eq, _root_.zpow_neg, zpow_natCast, div_inv_eq_mul]
            rw [div_div_eq_mul_div, div_pow, mul_pow, div_pow, mul_div_right_comm]
          exact ⟨((τ w₀ - z₀) / deriv τ w₀) ^ (m pt.1.1), pow_ne_zero _ (div_ne_zero hsub_ne hder_ne), hq_t.congr' hev⟩
        ·
          have hφ_cont : φ_X pt x₀ ≠ 0 ∧ ContinuousAt (fun w => φ_X pt ((A.chart i).invFun w)) w₀ := by
            by_cases hxd : x₀ ∈ (d pt.1 pt.2).source
            · have hTd := isOpen_transDom (A.chart i) (d pt.1 pt.2)
              have hwT : w₀ ∈ transDom (A.chart i) (d pt.1 pt.2) := mem_transDom_of_mem _ _ hxi₀ hxd
              have hz_ne0 : (d pt.1 pt.2).toFun x₀ ≠ (d pt.1 pt.2).toFun (y pt.1 pt.2) := fun h =>
                hy0_eq (Eq.symm (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hxd,
                  (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)] at this))
              have hz_ne1 : (d pt.1 pt.2).toFun x₀ ≠ (d pt.1 pt.2).toFun (y pt.1 (pt.2 + 1)) := fun h =>
                hy1_eq (Eq.symm (by have := congrArg (d pt.1 pt.2).invFun h; rwa [(d pt.1 pt.2).left_inv hxd,
                  (d pt.1 pt.2).left_inv (Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)] at this))
              obtain ⟨hφne, hφcd, _⟩ := hdip_dbar pt ((d pt.1 pt.2).toFun x₀) hz_ne0 hz_ne1
              have hev : (fun w => φ_X pt ((A.chart i).invFun w)) =ᶠ[𝓝 w₀] fun w => φ_loc pt (transMap (A.chart i) (d pt.1 pt.2) w) := by
                filter_upwards [hTd.mem_nhds hwT] with w hw
                rcases hw with ⟨q, ⟨hqd, hqi⟩, rfl⟩
                simp [φ_X, (A.chart i).left_inv hqi, hqd, transMap_eq _ _ hqi]
              have htr_c : ContinuousAt (transMap (A.chart i) (d pt.1 pt.2)) w₀ :=
                ((transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)).continuousAt
              refine ⟨by simpa [φ_X, hxd] using hφne, ?_⟩
              have htr0 : transMap (A.chart i) (d pt.1 pt.2) w₀ = (d pt.1 pt.2).toFun x₀ := transMap_eq _ _ hxi₀
              have hφc' : ContinuousAt (φ_loc pt) (transMap (A.chart i) (d pt.1 pt.2) w₀) := by
                rw [htr0]; exact hφcd.continuousAt
              exact (hφc'.comp htr_c).congr hev.symm
            · have hKx_c : IsCompact ((d pt.1 pt.2).closedSubSource (3 / 4)) := (d pt.1 pt.2).isCompact_closedSubSource (by norm_num)
              have hxnotK : x₀ ∉ (d pt.1 pt.2).closedSubSource (3 / 4) := fun h => hxd (closedSubSource_subset_source _ (by norm_num) h)
              have hOc := (A.chart i).toFun_image_open hKx_c.isClosed.isOpen_compl
              have hev1 : (fun w => φ_X pt ((A.chart i).invFun w)) =ᶠ[𝓝 w₀] fun _ => 1 := by
                filter_upwards [hOc.mem_nhds ⟨x₀, ⟨hxnotK, hxi₀⟩, rfl⟩] with w hw
                rcases hw with ⟨q, ⟨hqK, hqi⟩, rfl⟩
                simp only [φ_X, (A.chart i).left_inv hqi]
                split_ifs with hqd
                · have hnot34 : (d pt.1 pt.2).toFun q ∉ Metric.ball (0 : ℂ) (3 / 4) := fun hb =>
                    hqK (subSource_subset_closedSubSource _ le_rfl (by
                      have := invFun_mem_subSource (d pt.1 pt.2) (by norm_num) hb
                      rwa [(d pt.1 pt.2).left_inv hqd] at this))
                  exact (hdip_out pt _ hnot34).1
                · rfl
              exact ⟨by simp [φ_X, hxd], continuousAt_const.congr hev1.symm⟩
          refine ⟨(φ_X pt x₀) ^ (m pt.1.1), pow_ne_zero _ hφ_cont.1, ?_⟩
          have he0 : e_pt pt = 0 := by simp [e_pt, hy0_eq, hy1_eq]
          simp only [he0, zpow_zero, div_one]
          have ht : Tendsto (fun w => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1)) (𝓝[≠] w₀)
              (𝓝 ((φ_X pt ((A.chart i).invFun w₀)) ^ (m pt.1.1))) :=
            ((hφ_cont.2.pow (m pt.1.1)).tendsto).mono_left nhdsWithin_le_nhds
          simpa [w₀, (A.chart i).left_inv hxi₀] using ht
    choose L_pt hLpt_ne hLpt_t using hfac_lim
    have hexp_sum : ∑ pt ∈ F, e_pt pt = (if x₀ ∈ Z then (m x₀ : ℤ) else 0) := by
      let P_set : Finset Z := F.image Prod.fst
      let T_max : ℕ := F.sup Prod.snd + 1
      have hF_sub : F ⊆ P_set ×ˢ Finset.range T_max := by
        intro pt hptF
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hptF,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hptF))⟩
      have hzero_out : ∀ pt ∈ P_set ×ˢ Finset.range T_max, pt ∉ F → e_pt pt = 0 := by
        intro pt _ hptF
        have hxnot_d : x₀ ∉ (d pt.1 pt.2).source := fun hxd =>
          hptF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨x₀, subset_closure hxd, interior_subset hx₀O.1⟩)
        have hne0 : y pt.1 pt.2 ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).1)
        have hne1 : y pt.1 (pt.2 + 1) ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep pt.1 pt.2).2.1)
        simp [e_pt, hne0, hne1]
      rw [Finset.sum_subset hF_sub hzero_out, Finset.sum_product]
      have hinner : ∀ p ∈ P_set, ∑ t ∈ Finset.range T_max, e_pt (p, t) = if p.1 = x₀ then (m p.1 : ℤ) else 0 := by
        intro p _
        have hterm : ∀ t : ℕ, e_pt (p, t) =
            (if y p t = x₀ then (m p.1 : ℤ) else 0) - (if y p (t + 1) = x₀ then (m p.1 : ℤ) else 0) := fun t => by
          dsimp only [e_pt]
          by_cases h0 : y p t = x₀
          · have h1 : y p (t + 1) ≠ x₀ := fun h => (hstep p t).2.2 (h0.trans h.symm)
            simp [h0, h1]
          · simp only [if_neg h0]; split_ifs <;> ring
        simp_rw [hterm]
        have htel : ∑ t ∈ Finset.range T_max,
            ((if y p t = x₀ then (m p.1 : ℤ) else 0) - (if y p (t + 1) = x₀ then (m p.1 : ℤ) else 0)) =
            (if y p 0 = x₀ then (m p.1 : ℤ) else 0) - (if y p T_max = x₀ then (m p.1 : ℤ) else 0) := by
          have h := Finset.sum_range_sub' (fun t => if y p t = x₀ then (m p.1 : ℤ) else 0) T_max
          exact h
        rw [htel, hy0 p]
        have hTnotF : (p, T_max) ∉ F := fun h => by
          have hle := Finset.le_sup (f := Prod.snd) h; dsimp only [T_max] at hle; omega
        have hxnot_d : x₀ ∉ (d p T_max).source := fun hxd =>
          hTnotF ((hloc_fin (N + 1)).mem_toFinset.mpr ⟨x₀, subset_closure hxd, interior_subset hx₀O.1⟩)
        have hneT : y p T_max ≠ x₀ := fun h =>
          hxnot_d (h ▸ Malgrange.subSource_subset_source _ (by norm_num) (hstep p T_max).1)
        simp [hneT]
      rw [Finset.sum_congr rfl hinner]
      by_cases hxZ : x₀ ∈ Z
      · have hx0d : x₀ ∈ (d ⟨x₀, hxZ⟩ 0).source := by
          change (⟨x₀, hxZ⟩ : Z).1 ∈ (d ⟨x₀, hxZ⟩ 0).source
          rw [← hy0 ⟨x₀, hxZ⟩]; exact Malgrange.subSource_subset_source _ (by norm_num) (hstep ⟨x₀, hxZ⟩ 0).1
        have hmemF : (⟨x₀, hxZ⟩, 0) ∈ F := (hloc_fin (N + 1)).mem_toFinset.mpr
          ⟨x₀, subset_closure hx0d, interior_subset hx₀O.1⟩
        have hmemP : ⟨x₀, hxZ⟩ ∈ P_set := Finset.mem_image_of_mem Prod.fst hmemF
        rw [if_pos hxZ, Finset.sum_eq_single ⟨x₀, hxZ⟩]
        · simp
        · intro p _ hpne; rw [if_neg fun h => hpne (Subtype.ext h)]
        · intro h; exact (h hmemP).elim
      · rw [if_neg hxZ]; refine Finset.sum_eq_zero fun p _ => if_neg (fun h : p.1 = x₀ => hxZ (h ▸ p.2))
    let L_all : ℂ := Complex.exp (-u.val i x₀ 0) * ∏ pt ∈ F.attach, L_pt pt.1 pt.2
    have hL_ne : L_all ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _)
      (Finset.prod_ne_zero_iff.mpr fun pt _ => hLpt_ne pt.1 pt.2)
    have hu_t : Tendsto (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) (𝓝[≠] w₀)
        (𝓝 (Complex.exp (-u.val i x₀ 0))) := by
      have hc : ContinuousAt (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) w₀ :=
        Complex.continuous_exp.continuousAt.comp
          (((u.smooth i 0).continuousOn.continuousAt
            (((A.chart i).toFun_image_open isOpen_univ).mem_nhds ⟨x₀, ⟨mem_univ _, hxi₀⟩, rfl⟩)).neg)
      have ht : Tendsto (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0)) (𝓝[≠] w₀)
          (𝓝 (Complex.exp (-u.val i ((A.chart i).invFun w₀) 0))) := hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [w₀, (A.chart i).left_inv hxi₀] using ht
    have hprod_t : Tendsto (fun w => ∏ pt ∈ F.attach, (φ_X pt.1 ((A.chart i).invFun w)) ^ (m pt.1.1.1) / (w - w₀) ^ (e_pt pt.1))
        (𝓝[≠] w₀) (𝓝 (∏ pt ∈ F.attach, L_pt pt.1 pt.2)) :=
      tendsto_finsetProd F.attach fun pt _ => hLpt_t pt.1 pt.2
    have hev_all : (fun w => Complex.exp (-u.val i ((A.chart i).invFun w) 0) *
          ∏ pt ∈ F.attach, (φ_X pt.1 ((A.chart i).invFun w)) ^ (m pt.1.1.1) / (w - w₀) ^ (e_pt pt.1)) =ᶠ[𝓝[≠] w₀]
        fun w => h₀ ((A.chart i).invFun w) / (w - w₀) ^ (if x₀ ∈ Z then m x₀ else 0) := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne_w
      have hwne : w - w₀ ≠ 0 := sub_ne_zero.mpr hne_w
      have hzpow_prod : ∏ pt ∈ F, (w - w₀) ^ (e_pt pt) = (w - w₀) ^ (∑ pt ∈ F, e_pt pt) := by
        induction F using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hwne, ih]
      dsimp only [h₀]
      rw [hu_eq i _ ((A.chart i).mem_source_of_invFun (hδ_ball hw)),
        tprod_eq_prod (fun pt hptF => by rw [(hout_F w hw pt hptF).2.1, one_pow]),
        Finset.prod_div_distrib, Finset.prod_attach (s := F) (f := fun pt => (φ_X pt ((A.chart i).invFun w)) ^ (m pt.1.1)),
        Finset.prod_attach (s := F) (f := fun pt => (w - w₀) ^ (e_pt pt)),
        hzpow_prod, hexp_sum, mul_div_assoc]
      congr 2; split_ifs <;> simp
    exact ⟨δ, L_all, hδ_pos, hδ_ball, hL_ne, hhol_punct, (hu_t.mul hprod_t).congr' hev_all⟩
  let h : X → ℂ := fun x => (𝓝[≠] x).limUnder h₀
  have hcont_of_punct : ∀ (w₀ : ℂ) (φ : ℂ → ℂ), Tendsto φ (𝓝[≠] w₀) (𝓝 (φ w₀)) → ContinuousAt φ w₀ := by
    intro w₀ φ hφ
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    by_cases hw0 : w = w₀
    · rw [hw0, dist_self]; exact hε
    · exact hball hw0 hw
  have hh_loc : ∀ (i : A.ι) (x₀ : X), x₀ ∈ (A.chart i).source →
      ∃ (δ : ℝ) (L : ℂ), 0 < δ ∧ Metric.ball ((A.chart i).toFun x₀) δ ⊆ Metric.ball (0 : ℂ) 1 ∧
        L ≠ 0 ∧
        (∀ w ∈ Metric.ball ((A.chart i).toFun x₀) δ \ {(A.chart i).toFun x₀}, h ((A.chart i).invFun w) = h₀ ((A.chart i).invFun w)) ∧
        h x₀ = (if x₀ ∈ Z then 0 else L) ∧
        DifferentiableAt ℂ (fun w => h ((A.chart i).invFun w)) ((A.chart i).toFun x₀) ∧
        (x₀ ∈ Z → ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ((A.chart i).toFun x₀) ∧ g ((A.chart i).toFun x₀) ≠ 0 ∧
          (fun w => h ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun x₀)] fun w => (w - (A.chart i).toFun x₀) ^ (m x₀) * g w) := by
    intro i x₀ hxi₀
    let w₀ := (A.chart i).toFun x₀
    obtain ⟨δ, L, hδ_pos, hδ_ball, hL_ne, hhol_p, hlim_q⟩ := hloc_factor i x₀ hxi₀
    have hh_eq_punct : ∀ w ∈ Metric.ball w₀ δ \ {w₀}, h ((A.chart i).invFun w) = h₀ ((A.chart i).invFun w) := by
      intro w hw
      have hOp : IsOpen (Metric.ball w₀ δ \ {w₀}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hcont_w : ContinuousAt (fun ζ => h₀ ((A.chart i).invFun ζ)) w :=
        (hhol_p.differentiableAt (hOp.mem_nhds hw)).continuousAt
      have hxs := (A.chart i).mem_source_of_invFun (hδ_ball hw.1)
      have hcont_x : ContinuousAt h₀ ((A.chart i).invFun w) := by
        have hev : (fun y => h₀ ((A.chart i).invFun ((A.chart i).toFun y))) =ᶠ[𝓝 ((A.chart i).invFun w)] h₀ := by
          filter_upwards [(A.chart i).isOpen_source.mem_nhds hxs] with y hy; rw [(A.chart i).left_inv hy]
        have hrw : (A.chart i).toFun ((A.chart i).invFun w) = w := (A.chart i).right_inv (hδ_ball hw.1)
        exact (hrw ▸ hcont_w).comp ((A.chart i).continuousOn_toFun.continuousAt ((A.chart i).isOpen_source.mem_nhds hxs)) |>.congr hev
      have hnb : (𝓝[≠] ((A.chart i).invFun w)).NeBot := by
        have hmap : Filter.Tendsto (A.chart i).invFun (𝓝[≠] w) (𝓝[≠] ((A.chart i).invFun w)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((A.chart i).continuousOn_invFun.continuousAt
              (Metric.isOpen_ball.mem_nhds (hδ_ball hw.1) |> fun h => Filter.mem_of_superset h Metric.ball_subset_closedBall)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (hδ_ball hw.1)), self_mem_nhdsWithin] with ζ hζ hne
            intro heq; exact hne (by have := congrArg (A.chart i).toFun heq; rwa [(A.chart i).right_inv hζ, (A.chart i).right_inv (hδ_ball hw.1)] at this)
        exact Filter.neBot_of_le hmap
      exact (hcont_x.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
    have hlim_h0 : Tendsto (fun w => h₀ ((A.chart i).invFun w)) (𝓝[≠] w₀) (𝓝 (if x₀ ∈ Z then 0 else L)) := by
      by_cases hxZ : x₀ ∈ Z
      · rw [if_pos hxZ]
        have hp0 : Tendsto (fun w => (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 0) := by
          have hc : ContinuousAt (fun w => (w - w₀) ^ (m x₀)) w₀ := (continuousAt_id.sub continuousAt_const).pow _
          have hval : (w₀ - w₀) ^ (m x₀) = 0 := by rw [sub_self, zero_pow (hm_pos x₀ hxZ).ne']
          have ht : Tendsto (fun w => (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 ((w₀ - w₀) ^ (m x₀))) :=
            hc.tendsto.mono_left nhdsWithin_le_nhds
          rwa [hval] at ht
        have hmul := hp0.mul hlim_q
        rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        rw [if_pos hxZ, mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
      · simpa [hxZ] using hlim_q
    have hh_at_x₀ : h x₀ = (if x₀ ∈ Z then 0 else L) := by
      have ht_x : Tendsto h₀ (𝓝[≠] x₀) (𝓝 (if x₀ ∈ Z then 0 else L)) := by
        have hto : Tendsto (A.chart i).toFun (𝓝[≠] x₀) (𝓝[≠] w₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · exact ((A.chart i).continuousOn_toFun.continuousAt ((A.chart i).isOpen_source.mem_nhds hxi₀)).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds ((A.chart i).isOpen_source.mem_nhds hxi₀), self_mem_nhdsWithin] with y hy hne
            intro heq; exact hne (by have := congrArg (A.chart i).invFun heq; rwa [(A.chart i).left_inv hy, (A.chart i).left_inv hxi₀] at this)
        have hev : (fun y => h₀ ((A.chart i).invFun ((A.chart i).toFun y))) =ᶠ[𝓝[≠] x₀] h₀ :=
          nhdsWithin_le_nhds (by filter_upwards [(A.chart i).isOpen_source.mem_nhds hxi₀] with y hy; rw [(A.chart i).left_inv hy])
        exact (hlim_h0.comp hto).congr' hev
      have hnb : (𝓝[≠] x₀).NeBot := by
        have hmap : Filter.Tendsto (A.chart i).invFun (𝓝[≠] w₀) (𝓝[≠] x₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 := ((A.chart i).continuousOn_invFun.continuousAt
              (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hxi₀)) Metric.ball_subset_closedBall))
            simpa [(A.chart i).left_inv hxi₀] using h1.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hxi₀)), self_mem_nhdsWithin] with ζ hζ hne
            intro heq; exact hne (by have := congrArg (A.chart i).toFun heq; rwa [(A.chart i).right_inv hζ] at this)
        exact Filter.neBot_of_le hmap
      exact ht_x.limUnder_eq
    have hh_hol_p : DifferentiableOn ℂ (fun w => h ((A.chart i).invFun w)) (Metric.ball w₀ δ \ {w₀}) :=
      hhol_p.congr fun w hw => hh_eq_punct w hw
    have hh_cont_w₀ : ContinuousAt (fun w => h ((A.chart i).invFun w)) w₀ := by
      refine hcont_of_punct w₀ _ ?_
      rw [(A.chart i).left_inv hxi₀, hh_at_x₀]
      refine hlim_h0.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne
      exact (hh_eq_punct w ⟨hw, hne⟩).symm
    have hh_diff_at : DifferentiableAt ℂ (fun w => h ((A.chart i).invFun w)) w₀ := by
      have hrem := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp
        ⟨hh_hol_p, hh_cont_w₀⟩
      exact hrem.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    refine ⟨δ, L, hδ_pos, hδ_ball, hL_ne, hh_eq_punct, hh_at_x₀, hh_diff_at, fun hxZ => ?_⟩
    let g : ℂ → ℂ := fun w => if w = w₀ then L else h ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)
    have hg_hol_p : DifferentiableOn ℂ g (Metric.ball w₀ δ \ {w₀}) := by
      have h1 : DifferentiableOn ℂ (fun w => h ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)) (Metric.ball w₀ δ \ {w₀}) :=
        hh_hol_p.div ((differentiableOn_id.sub (differentiableOn_const w₀)).pow _)
          (fun w hw => pow_ne_zero _ (sub_ne_zero.mpr hw.2))
      exact h1.congr fun w hw => by dsimp only [g]; rw [if_neg (show w ≠ w₀ from hw.2)]
    have hg_cont : ContinuousAt g w₀ := by
      refine hcont_of_punct w₀ g ?_
      have hg0 : g w₀ = L := if_pos rfl
      rw [hg0]
      have hlim_z : Tendsto (fun w => h₀ ((A.chart i).invFun w) / (w - w₀) ^ (m x₀)) (𝓝[≠] w₀) (𝓝 L) := by
        simpa [hxZ] using hlim_q
      refine hlim_z.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)), self_mem_nhdsWithin]
        with w hw hne
      dsimp only [g]; rw [if_neg (show w ≠ w₀ from hne), hh_eq_punct w ⟨hw, hne⟩]
    have hg_diff : DifferentiableAt ℂ g w₀ :=
      ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp
        ⟨hg_hol_p, hg_cont⟩).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
    refine ⟨g, hg_diff, by dsimp only [g]; rw [if_pos rfl]; exact hL_ne, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)] with w hw
    by_cases hw0 : w = w₀
    · rw [hw0, (A.chart i).left_inv hxi₀, hh_at_x₀, if_pos hxZ, sub_self, zero_pow (hm_pos x₀ hxZ).ne', zero_mul]
    · simp only [g, if_neg hw0]; rw [mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw0))]
  refine ⟨h, fun i w hw => ?_, fun x hxZ => ?_, fun p hpZ i hpi => ?_⟩
  · have hxs := (A.chart i).mem_source_of_invFun hw
    obtain ⟨_, _, _, _, _, _, _, hda, _⟩ := hh_loc i ((A.chart i).invFun w) hxs
    rw [(A.chart i).right_inv hw] at hda
    exact hda.differentiableWithinAt
  · obtain ⟨i, hxi⟩ := A.cover x
    obtain ⟨_, L, _, _, hLne, _, hval, _, _⟩ := hh_loc i x hxi
    rw [hval, if_neg hxZ]; exact hLne
  · obtain ⟨_, _, _, _, _, _, _, _, hfac⟩ := hh_loc i p hpi
    exact hfac hpZ
end WeierstrassMain
end
end MO259966.Weierstrass
end WeierSec
section GRSec
open Complex MeasureTheory Filter Topology Set Metric Finset Matrix
open scoped Manifold ContDiff
namespace MO259966.GrauertRohrl
noncomputable section
open MO259966.DbarCalc MO259966.RiemannAtlas MO259966.L2Coercivity MO259966.Malgrange MO259966.Weierstrass
open HoloCocycle DiscChart
variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
variable [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ, ℂ) ω X]
private lemma dbar_contDiffOn_of_contDiffOn {U : Set ℂ} (hUo : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (dbarC f) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hUo (m := ∞) (by simp)
  have h1 := (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hfd
  have h2 := (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp_contDiffOn hfd
  exact (contDiffOn_const (c := (1 / 2 : ℂ))).mul (h1.add ((contDiffOn_const (c := Complex.I)).mul h2))
private lemma continuousAt_of_tendsto_punctured {w₀ : ℂ} {φ : ℂ → ℂ}
    (hφ : Tendsto φ (𝓝[≠] w₀) (𝓝 (φ w₀))) : ContinuousAt φ w₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ ε hε
  refine ⟨δ, hδ, fun w hw => ?_⟩
  by_cases hw0 : w = w₀
  · rw [hw0, dist_self]; exact hε
  · exact hball hw0 hw
lemma exists_global_pou (A : HoloAtlas X) :
    ∃ (N_idx : Type) (_ : Countable N_idx) (idx : N_idx → A.ι) (ψ : N_idx → X → ℝ),
      (∀ n x, 0 ≤ ψ n x) ∧
      (∀ n, tsupport (ψ n) ⊆ (A.chart (idx n)).source) ∧
      (∀ n i, ContDiffOn ℝ ∞ (fun w => ψ n ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1)) ∧
      (∀ K : Set X, IsCompact K → { n : N_idx | (tsupport (ψ n) ∩ K).Nonempty }.Finite) ∧
      (∀ x : X, ∑' n : N_idx, ψ n x = 1) := by
  classical
  obtain ⟨ex⟩ := exists_rungeExhaustion (X := X)
  let L : ℕ → Set X := fun m => if m = 0 then ex.K 1 else ex.K (m + 1) \ interior (ex.K m)
  let O : ℕ → Set X := fun m => if m ≤ 1 then interior (ex.K (m + 2)) else interior (ex.K (m + 2)) \ ex.K (m - 1)
  have hLc : ∀ m, IsCompact (L m) := fun m => by
    dsimp only [L]; split_ifs
    · exact ex.compact 1
    · exact (ex.compact _).diff isOpen_interior
  have hOo : ∀ m, IsOpen (O m) := fun m => by
    dsimp only [O]; split_ifs
    · exact isOpen_interior
    · exact isOpen_interior.sdiff (ex.compact _).isClosed
  have hLO : ∀ m, L m ⊆ O m := fun m => by
    dsimp only [L, O]
    by_cases hm0 : m = 0
    · simp [hm0, ex.subset_interior_succ 1]
    · by_cases hm1 : m ≤ 1
      · have hm : m = 1 := by omega
        subst hm; simp only [OfNat.one_ne_ofNat, ↓reduceIte, le_refl]
        exact Set.sdiff_subset.trans (ex.subset_interior_succ 2)
      · rw [if_neg hm0, if_neg hm1]
        intro x ⟨hx1, hx2⟩
        refine ⟨ex.subset_interior_succ (m + 1) hx1, fun hxm => hx2 ?_⟩
        have hsub : ex.K (m - 1) ⊆ interior (ex.K m) := by
          have := ex.subset_interior_succ (m - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at this
        exact hsub hxm
  have hcov_m : ∀ m : ℕ, ∃ (M : ℕ) (c : Fin M → DiscChart X) (i_m : Fin M → A.ι),
      (∀ j, (c j).source ⊆ (A.chart (i_m j)).source) ∧
      (∀ j, (c j).closedSubSource (3 / 4) ⊆ O m) ∧
      L m ⊆ ⋃ j : Fin M, (c j).subSource (1 / 4) := fun m =>
    exists_finite_disc_family A (hLc m) (hOo m) (hLO m)
  choose M_m c_m i_m hcm_i hcm_O hcm_cov using hcov_m
  obtain ⟨β₀, V₀, hV₀o, hcb_V₀, hβ₀_cd, hβ₀_supp, hβ₀_sub, hβ₀_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 4)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  let β : ℂ → ℝ := fun z => (β₀ z) ^ 2
  have hβ_nn : ∀ z, 0 ≤ β z := fun z => sq_nonneg _
  have hβ_cd : ContDiff ℝ ∞ β := hβ₀_cd.pow 2
  have hβ_ts : tsupport β ⊆ Metric.ball (0 : ℂ) (1 / 2) :=
    (closure_minimal (fun z hz => by
      have : β₀ z ≠ 0 := fun h => hz (by simp [β, h])
      exact subset_tsupport β₀ this) (isClosed_tsupport β₀)).trans hβ₀_sub
  have hβ_one : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 4), β z = 1 := fun z hz => by
    simp [β, hβ₀_one z (hcb_V₀ hz)]
  let N_idx := Σ m : ℕ, Fin (M_m m)
  let cOf : N_idx → DiscChart X := fun n => c_m n.1 n.2
  let idxOf : N_idx → A.ι := fun n => i_m n.1 n.2
  let ρ : N_idx → X → ℝ := fun n x => if x ∈ (cOf n).source then β ((cOf n).toFun x) else 0
  have hρ_nn : ∀ n x, 0 ≤ ρ n x := fun n x => by dsimp only [ρ]; split_ifs; exact hβ_nn _; exact le_rfl
  have hρ_ts_sub : ∀ n, tsupport (ρ n) ⊆ (cOf n).closedSubSource (1 / 2) := fun n => by
    refine closure_minimal (fun x hx => ?_) ((cOf n).isCompact_closedSubSource (by norm_num)).isClosed
    rw [Function.mem_support] at hx; dsimp only [ρ] at hx
    split_ifs at hx with hxc
    · have hb : (cOf n).toFun x ∈ Metric.ball (0 : ℂ) (1 / 2) := hβ_ts (subset_tsupport β hx)
      have h1 := invFun_mem_closedSubSource (cOf n) (by norm_num) (Metric.ball_subset_closedBall hb)
      rwa [(cOf n).left_inv hxc] at h1
    · exact (hx rfl).elim
  have hρ_ts_O : ∀ n, tsupport (ρ n) ⊆ O n.1 := fun n =>
    (hρ_ts_sub n).trans ((closedSubSource_mono _ (by norm_num)).trans (hcm_O n.1 n.2))
  have hρ_ts_chart : ∀ n, tsupport (ρ n) ⊆ (A.chart (idxOf n)).source := fun n =>
    (hρ_ts_sub n).trans ((closedSubSource_subset_source _ (by norm_num)).trans (hcm_i n.1 n.2))
  have hρ_cd : ∀ (n : N_idx) (i : A.ι), ContDiffOn ℝ ∞ (fun w => ρ n ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun n i => by
    intro w hw
    let x := (A.chart i).invFun w
    have hxs := (A.chart i).mem_source_of_invFun hw
    by_cases hxc : x ∈ (cOf n).source
    · have hTd := isOpen_transDom (A.chart i) (cOf n)
      have hwT : w ∈ transDom (A.chart i) (cOf n) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (cOf n) hxs hxc
      have hev : (fun ζ => ρ n ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ => β (transMap (A.chart i) (cOf n) ζ) := by
        filter_upwards [hTd.mem_nhds hwT] with ζ hζ
        rcases hζ with ⟨q, ⟨hqc, hqi⟩, rfl⟩
        simp [ρ, (A.chart i).left_inv hqi, hqc, transMap_eq _ _ hqi]
      have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) (cOf n)) w :=
        ((((transMap_differentiableOn _ _).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
      exact ((hβ_cd.contDiffAt.comp w htr_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxnot : x ∉ tsupport (ρ n) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) (hρ_ts_sub n h))
      have hOc := (A.chart i).toFun_image_open (isClosed_tsupport (ρ n)).isOpen_compl
      have hev : (fun ζ => ρ n ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnot, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqnot, hqi⟩, rfl⟩
        rw [(A.chart i).left_inv hqi]; exact image_eq_zero_of_notMem_tsupport hqnot
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hloc_fin_K : ∀ k : ℕ, { n : N_idx | (tsupport (ρ n) ∩ ex.K k).Nonempty }.Finite := fun k => by
    have hsub : { n : N_idx | (tsupport (ρ n) ∩ ex.K k).Nonempty } ⊆
        ⋃ m ∈ Finset.range (k + 2), (Set.range (fun j : Fin (M_m m) => (⟨m, j⟩ : N_idx))) := by
      rintro ⟨m, j⟩ ⟨x, hxts, hxK⟩
      have hm_le : m < k + 2 := by
        by_contra hge; push Not at hge
        have hxO := hρ_ts_O ⟨m, j⟩ hxts
        dsimp only [O] at hxO; rw [if_neg (by omega : ¬ m ≤ 1)] at hxO
        have hkm : ex.K k ⊆ ex.K (m - 1) := exhaustion_K_mono ex (by omega)
        exact hxO.2 (hkm hxK)
      exact mem_biUnion (Finset.mem_range.mpr hm_le) ⟨j, rfl⟩
    exact ((Finset.range (k + 2)).finite_toSet.biUnion fun m _ => finite_range _).subset hsub
  have hcomp_in_ex : ∀ K : Set X, IsCompact K → ∃ k : ℕ, K ⊆ ex.K k := fun K hKc => by
    obtain ⟨F, hF⟩ := hKc.elim_finite_subcover (fun m => interior (ex.K (m + 1))) (fun _ => isOpen_interior)
      (fun x _ => by obtain ⟨m, hm⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x); exact mem_iUnion.mpr ⟨m, ex.subset_interior_succ m hm⟩)
    let k := F.sup id + 1
    refine ⟨k, fun x hx => ?_⟩
    obtain ⟨m, hmF, hxm⟩ := mem_iUnion₂.mp (hF hx)
    have hle : m + 1 ≤ k := Nat.succ_le_succ (Finset.le_sup (f := id) hmF)
    exact exhaustion_K_mono ex hle (interior_subset hxm)
  have hloc_fin : ∀ K : Set X, IsCompact K → { n : N_idx | (tsupport (ρ n) ∩ K).Nonempty }.Finite := fun K hKc => by
    obtain ⟨k, hk⟩ := hcomp_in_ex K hKc
    exact (hloc_fin_K k).subset fun n ⟨x, hx1, hx2⟩ => ⟨x, hx1, hk hx2⟩
  have hcov_all : ∀ x : X, ∃ n : N_idx, ρ n x = 1 := fun x => by
    have hex_x : ∃ m : ℕ, x ∈ ex.K m := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let m0 := Nat.find hex_x
    have hxL : x ∈ L (if m0 ≤ 1 then 0 else m0 - 1) := by
      by_cases h1 : m0 ≤ 1
      · simp only [h1, ↓reduceIte, L]
        exact exhaustion_K_mono ex h1 (Nat.find_spec hex_x)
      · simp only [h1, ↓reduceIte, L, if_neg (by omega : m0 - 1 ≠ 0), Nat.sub_add_cancel (by omega : 1 ≤ m0)]
        refine ⟨Nat.find_spec hex_x, fun hint => ?_⟩
        exact Nat.find_min hex_x (by omega : m0 - 1 < m0) (interior_subset hint)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcm_cov _ hxL)
    refine ⟨⟨_, j⟩, ?_⟩
    have hxs : x ∈ (cOf ⟨_, j⟩).source := Malgrange.subSource_subset_source _ (by norm_num) hj
    simp only [ρ, if_pos hxs]
    exact hβ_one _ (Metric.ball_subset_closedBall (toFun_mem_ball_of_subSource _ hj))
  let S : X → ℝ := fun x => ∑' n : N_idx, ρ n x
  have hS_pos : ∀ x : X, 0 < S x := fun x => by
    obtain ⟨n₀, hn₀⟩ := hcov_all x
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let F := (hloc_fin_K k).toFinset
    have h0_out : ∀ n ∉ F, ρ n x = 0 := fun n hn => by
      by_contra hne; exact hn ((hloc_fin_K k).mem_toFinset.mpr ⟨x, subset_tsupport _ hne, hk⟩)
    have hn₀F : n₀ ∈ F := by by_contra h; have := h0_out n₀ h; linarith
    dsimp only [S]; rw [tsum_eq_sum h0_out]
    have hle := Finset.single_le_sum (f := fun n => ρ n x) (fun n _ => hρ_nn n x) hn₀F
    linarith
  have hS_cd : ∀ i : A.ι, ContDiffOn ℝ ∞ (fun w => S ((A.chart i).invFun w)) (Metric.ball (0 : ℂ) 1) := fun i => by
    intro w hw
    let x := (A.chart i).invFun w
    have hxs := (A.chart i).mem_source_of_invFun hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let O_x := interior (ex.K (k + 1)) ∩ (A.chart i).source
    have hOxo : IsOpen O_x := isOpen_interior.inter (A.chart i).isOpen_source
    have hxOx : x ∈ O_x := ⟨ex.subset_interior_succ k hk, hxs⟩
    let F := (hloc_fin_K (k + 1)).toFinset
    have hev : (fun ζ => S ((A.chart i).invFun ζ)) =ᶠ[𝓝 w] fun ζ => ∑ n ∈ F, ρ n ((A.chart i).invFun ζ) := by
      filter_upwards [((A.chart i).toFun_image_open hOxo).mem_nhds ⟨x, ⟨hxOx, hxs⟩, (A.chart i).right_inv hw⟩] with ζ hζ
      rcases hζ with ⟨q, ⟨⟨hqint, hqi⟩, _⟩, rfl⟩
      rw [(A.chart i).left_inv hqi]; dsimp only [S]
      refine tsum_eq_sum fun n hnF => ?_
      by_contra hne; exact hnF ((hloc_fin_K (k + 1)).mem_toFinset.mpr ⟨q, subset_tsupport _ hne, interior_subset hqint⟩)
    have hsum_cd : ContDiffAt ℝ ∞ (fun ζ => ∑ n ∈ F, ρ n ((A.chart i).invFun ζ)) w :=
      ContDiffAt.sum fun n _ => (hρ_cd n i).contDiffAt (Metric.isOpen_ball.mem_nhds hw)
    exact (hsum_cd.congr_of_eventuallyEq hev).contDiffWithinAt
  let ψ : N_idx → X → ℝ := fun n x => ρ n x / S x
  refine ⟨N_idx, inferInstance, idxOf, ψ, fun n x => div_nonneg (hρ_nn n x) (hS_pos x).le, fun n => ?_, fun n i => ?_, fun K hKc => ?_, fun x => ?_⟩
  · refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport (ρ n))).trans (hρ_ts_chart n)
    have : ρ n x ≠ 0 := fun h => hx (by simp [ψ, h])
    exact subset_tsupport (ρ n) this
  · exact (hρ_cd n i).div (hS_cd i) fun w _ => (hS_pos _).ne'
  · exact (hloc_fin K hKc).subset fun n ⟨x, hxts, hxK⟩ => by
      have hts_sub : tsupport (ψ n) ⊆ tsupport (ρ n) := closure_minimal (fun y hy => by
        have : ρ n y ≠ 0 := fun h => hy (by simp [ψ, h])
        exact subset_tsupport (ρ n) this) (isClosed_tsupport (ρ n))
      exact ⟨x, hts_sub hxts, hxK⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.mp (ex.iUnion_eq.symm ▸ mem_univ x)
    let F := (hloc_fin_K k).toFinset
    have h0_out : ∀ n ∉ F, ρ n x = 0 := fun n hn => by
      by_contra hne; exact hn ((hloc_fin_K k).mem_toFinset.mpr ⟨x, subset_tsupport _ hne, hk⟩)
    have hψ0_out : ∀ n ∉ F, ψ n x = 0 := fun n hn => by simp [ψ, h0_out n hn]
    rw [tsum_eq_sum hψ0_out]
    dsimp only [ψ]; rw [← Finset.sum_div]
    have hS_eq : S x = ∑ n ∈ F, ρ n x := tsum_eq_sum h0_out
    rw [← hS_eq, div_self (hS_pos x).ne']
theorem exists_nonzero_holoSec (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    {A : HoloAtlas X} {r : ℕ} (hr : 0 < r) (E : HoloCocycle A r) :
    ∃ (s : HoloSec E Set.univ) (p₀ : X) (i₀ : A.ι), p₀ ∈ (A.chart i₀).source ∧ s.val i₀ p₀ ≠ 0 := by
  classical
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hp₀i⟩ := A.cover p₀
  obtain ⟨c, hp₀c, hc0, hcl⟩ := exists_discChart_subset (A.chart i₀).isOpen_source hp₀i
  have hc_sub : c.source ⊆ (A.chart i₀).source := subset_closure.trans hcl
  obtain ⟨h, hh_hol, hh_nz, hh_fac⟩ := weierstrass_theorem hnc hMal A {p₀}
    (fun K _ => (finite_singleton p₀).subset inter_subset_left) (fun _ => 1) (fun _ _ => one_pos)
  obtain ⟨χ, V_χ, hVχo, hcb_Vχ, hχ_cd, hχ_supp, hχ_sub, hχ_one⟩ :=
    exists_smooth_cutoff_complex (isCompact_closedBall (0 : ℂ) (1 / 4)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  let β_pole : ℂ → ℂ := fun z => if 1 / 8 < ‖z‖ then dbarC (fun w => (χ w : ℂ) / w) z else 0
  have hβ_cd : ContDiff ℝ ∞ β_pole := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h18 : 1 / 8 < ‖z‖
    · have hO : IsOpen {w : ℂ | 1 / 8 < ‖w‖} := isOpen_lt continuous_const continuous_norm
      have hdiv_cd : ContDiffOn ℝ ∞ (fun w : ℂ => (χ w : ℂ) / w) {w : ℂ | 1 / 8 < ‖w‖} := by
        have hnum : ContDiffOn ℝ ∞ (fun w : ℂ => (χ w : ℂ)) {w : ℂ | 1 / 8 < ‖w‖} :=
          (Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffOn
        have hinv : ContDiffOn ℝ ∞ (fun w : ℂ => w⁻¹) {w : ℂ | 1 / 8 < ‖w‖} :=
          ((contDiffOn_inv (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).mono fun w hw =>
            norm_pos_iff.mp (by linarith [show (1 / 8 : ℝ) < ‖w‖ from hw])
        simpa [div_eq_mul_inv] using hnum.mul hinv
      have hev : β_pole =ᶠ[𝓝 z] dbarC (fun w : ℂ => (χ w : ℂ) / w) := by
        filter_upwards [hO.mem_nhds h18] with w hw; dsimp only [β_pole]; rw [if_pos hw]
      exact ((dbar_contDiffOn_of_contDiffOn hO hdiv_cd).contDiffAt (hO.mem_nhds h18)).congr_of_eventuallyEq hev
    · have hzV : z ∈ V_χ := hcb_Vχ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
      have hev : β_pole =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hVχo.mem_nhds hzV] with w hw
        dsimp only [β_pole]; split_ifs with hw18
        · have hev' : (fun ζ : ℂ => (χ ζ : ℂ) / ζ) =ᶠ[𝓝 w] fun ζ => (1 : ℂ) / ζ := by
            filter_upwards [hVχo.mem_nhds hw] with ζ hζ; simp [hχ_one ζ hζ]
          have hhol : DifferentiableAt ℂ (fun ζ : ℂ => (1 : ℂ) / ζ) w :=
            (differentiableAt_const (1 : ℂ)).div differentiableAt_id (norm_pos_iff.mp (by linarith))
          rw [dbar_congr_nhds hev', dbar_eq_zero_of_differentiableAt hhol]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hβ_zero_out : ∀ z, z ∉ tsupport χ → β_pole z = 0 := fun z hz => by
    dsimp only [β_pole]; split_ifs with h18
    · have hev : (fun w : ℂ => (χ w : ℂ) / w) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      rw [dbar_congr_nhds hev, dbar_const]
    · rfl
  let e0 : Fin r → ℂ := Pi.single ⟨0, hr⟩ (1 : ℂ)
  let α : Form01 E Set.univ :=
    { val := fun i x =>
        if x ∈ c.source ∧ x ∈ (A.chart i).source then
          (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun x)) * β_pole (c.toFun x)) • (E.g i i₀ x *ᵥ e0)
        else 0
      smooth := fun i a => by
        rintro _ ⟨x, ⟨_, hxi⟩, rfl⟩
        by_cases hxc : x ∈ c.source
        · have hTd := isOpen_transDom (A.chart i) c
          have hwT := mem_transDom_of_mem (A.chart i) c hxi hxc
          have hev : (fun w => (if (A.chart i).invFun w ∈ c.source ∧ (A.chart i).invFun w ∈ (A.chart i).source then
              (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun ((A.chart i).invFun w))) * β_pole (c.toFun ((A.chart i).invFun w))) •
                (E.g i i₀ ((A.chart i).invFun w) *ᵥ e0) else 0) a) =ᶠ[𝓝 ((A.chart i).toFun x)]
              fun w => star (deriv (transMap (A.chart i) c) w) * β_pole (transMap (A.chart i) c w) *
                E.g i i₀ ((A.chart i).invFun w) a ⟨0, hr⟩ := by
            filter_upwards [hTd.mem_nhds hwT] with w hw
            rcases hw with ⟨q, ⟨hqc, hqi⟩, rfl⟩
            simp [(A.chart i).left_inv hqi, hqc, hqi, transMap_eq _ _ hqi, e0, Matrix.mulVec, dotProduct, Pi.single_apply]
          have htr_cd : ContDiffAt ℝ ∞ (transMap (A.chart i) c) ((A.chart i).toFun x) :=
            ((((transMap_differentiableOn _ _).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
          have hder_cd : ContDiffAt ℝ ∞ (fun w => star (deriv (transMap (A.chart i) c) w)) ((A.chart i).toFun x) :=
            Complex.conjCLE.contDiff.contDiffAt.comp _
              (((((transMap_differentiableOn _ _).analyticOnNhd hTd).deriv.contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT))
          have hg_cd : ContDiffAt ℝ ∞ (fun w => E.g i i₀ ((A.chart i).invFun w) a ⟨0, hr⟩) ((A.chart i).toFun x) :=
            (E.g_smooth_entry i i₀ a ⟨0, hr⟩).contDiffAt
              ((isOpen_transDom _ _).mem_nhds (mem_transDom_of_mem _ _ hxi (hc_sub hxc)))
          exact (((hder_cd.mul (hβ_cd.contDiffAt.comp _ htr_cd)).mul hg_cd).congr_of_eventuallyEq hev).contDiffWithinAt
        · have hxnotK : x ∉ c.closedSubSource (1 / 2) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) h)
          have hK12c : IsCompact (c.closedSubSource (1 / 2)) := c.isCompact_closedSubSource (by norm_num)
          have hOc := (A.chart i).toFun_image_open hK12c.isClosed.isOpen_compl
          have hev : (fun w => (if (A.chart i).invFun w ∈ c.source ∧ (A.chart i).invFun w ∈ (A.chart i).source then
              (star (deriv (transMap (A.chart i) c) ((A.chart i).toFun ((A.chart i).invFun w))) * β_pole (c.toFun ((A.chart i).invFun w))) •
                (E.g i i₀ ((A.chart i).invFun w) *ᵥ e0) else 0) a) =ᶠ[𝓝 ((A.chart i).toFun x)] fun _ => 0 := by
            filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnotK, hxi⟩, rfl⟩] with w hw
            rcases hw with ⟨q, ⟨hqK, hqi⟩, rfl⟩
            rw [(A.chart i).left_inv hqi]
            split_ifs with hq
            · have hnot : c.toFun q ∉ tsupport χ := fun hts => hqK (by
                have hb : c.toFun q ∈ Metric.ball (0 : ℂ) (1 / 2) := hχ_sub hts
                have h1 := invFun_mem_closedSubSource c (by norm_num) (Metric.ball_subset_closedBall hb)
                rwa [c.left_inv hq.1] at h1)
              simp [hβ_zero_out _ hnot]
            · rfl
          exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
      compat := fun i j x _ hxi hxj => by
        by_cases hxc : x ∈ c.source
        · rw [if_pos ⟨hxc, hxi⟩, if_pos ⟨hxc, hxj⟩, Matrix.mulVec_smul, smul_smul,
            Matrix.mulVec_mulVec, E.cocycle i j i₀ x hxi hxj (hc_sub hxc)]
          congr 1
          have hch := transMap_deriv_comp (A.chart i) (A.chart j) c hxi hxj hxc
          rw [hch, star_mul]; ring
        · rw [if_neg (fun h => hxc h.1), if_neg (fun h => hxc h.1), Matrix.mulVec_zero, smul_zero] }
  obtain ⟨u, hu_dbar⟩ := hMal A r E α
  let s₀ : A.ι → X → (Fin r → ℂ) := fun i x =>
    h x • (u.val i x - if x ∈ c.source then ((χ (c.toFun x) : ℂ) / c.toFun x) • (E.g i i₀ x *ᵥ e0) else 0)
  have hs₀_compat : ∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → s₀ i x = E.g i j x *ᵥ s₀ j x := by
    intro i j x hxi hxj
    dsimp only [s₀]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, ← u.compat i j x (mem_univ x) hxi hxj]
    congr 2; split_ifs with hxc
    · rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, E.cocycle i j i₀ x hxi hxj (hc_sub hxc)]
    · rw [Matrix.mulVec_zero]
  have hs₀_hol : ∀ (i : A.ι) (a : Fin r),
      DifferentiableOn ℂ (fun w => s₀ i ((A.chart i).invFun w) a)
        (Metric.ball (0 : ℂ) 1 \ {w | (A.chart i).invFun w = p₀}) := by
    intro i a w ⟨hw, hwne⟩
    let x := (A.chart i).invFun w
    have hxi := (A.chart i).mem_source_of_invFun hw
    have hh_da : DifferentiableAt ℂ (fun ζ => h ((A.chart i).invFun ζ)) w :=
      (hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
    have hu_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) a) w :=
      ((u.smooth i a).contDiffAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
        ⟨x, ⟨mem_univ _, hxi⟩, (A.chart i).right_inv hw⟩)).differentiableAt (by simp)
    let pole : ℂ → ℂ := fun ζ =>
      (if (A.chart i).invFun ζ ∈ c.source then
        ((χ (c.toFun ((A.chart i).invFun ζ)) : ℂ) / c.toFun ((A.chart i).invFun ζ)) •
          (E.g i i₀ ((A.chart i).invFun ζ) *ᵥ e0) else 0) a
    have hpole_da_db : DifferentiableAt ℝ pole w ∧ dbarC pole w = α.val i x a := by
      by_cases hxc : x ∈ c.source
      · have hTd := isOpen_transDom (A.chart i) c
        have hwT : w ∈ transDom (A.chart i) c := by
          simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) c hxi hxc
        have hcx_ne : c.toFun x ≠ 0 := fun h0 => hwne (by
          have := congrArg c.invFun (h0.trans hc0.symm); rwa [c.left_inv hxc, c.left_inv hp₀c] at this)
        have hev : pole =ᶠ[𝓝 w] fun ζ =>
            ((χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) *
              E.g i i₀ ((A.chart i).invFun ζ) a ⟨0, hr⟩ := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqc, hqi⟩, rfl⟩
          simp [pole, (A.chart i).left_inv hqi, hqc, transMap_eq _ _ hqi, e0, Matrix.mulVec, dotProduct, Pi.single_apply]
        have htr_hol : DifferentiableAt ℂ (transMap (A.chart i) c) w :=
          (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
        have htr_val : transMap (A.chart i) c w = c.toFun x := rfl
        have hq_da : DifferentiableAt ℝ (fun z : ℂ => (χ z : ℂ) / z) (c.toFun x) := by
          have h1 : DifferentiableAt ℝ (fun z : ℂ => (χ z : ℂ)) (c.toFun x) :=
            ((Complex.ofRealCLM.contDiff.comp hχ_cd).contDiffAt (x := c.toFun x)).differentiableAt (by simp)
          have h2 : DifferentiableAt ℝ (fun z : ℂ => z⁻¹) (c.toFun x) :=
            (differentiableAt_inv (𝕜 := ℂ) hcx_ne).restrictScalars ℝ
          exact (h1.mul h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_mul_inv (χ z : ℂ) z)
        have hcomp_da : DifferentiableAt ℝ (fun ζ => (χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) w :=
          (htr_val ▸ hq_da).comp w (htr_hol.restrictScalars ℝ)
        have hg_hol : DifferentiableAt ℂ (fun ζ => E.g i i₀ ((A.chart i).invFun ζ) a ⟨0, hr⟩) w :=
          (E.holo i i₀ a ⟨0, hr⟩).differentiableAt ((isOpen_transDom _ _).mem_nhds
            (by simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (A.chart i₀) hxi (hc_sub hxc)))
        have hβ_eq : dbarC (fun z : ℂ => (χ z : ℂ) / z) (c.toFun x) = β_pole (c.toFun x) := by
          dsimp only [β_pole]; split_ifs with h18
          · rfl
          · have hzV : c.toFun x ∈ V_χ := hcb_Vχ (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith))
            have hev' : (fun z : ℂ => (χ z : ℂ) / z) =ᶠ[𝓝 (c.toFun x)] fun z => (1 : ℂ) / z := by
              filter_upwards [hVχo.mem_nhds hzV] with z hz; simp [hχ_one z hz]
            have h1z : DifferentiableAt ℂ (fun z : ℂ => (1 : ℂ) / z) (c.toFun x) :=
              (differentiableAt_const (1 : ℂ)).div differentiableAt_id hcx_ne
            rw [dbar_congr_nhds hev', dbar_eq_zero_of_differentiableAt h1z]
        refine ⟨(hcomp_da.mul (hg_hol.restrictScalars ℝ)).congr_of_eventuallyEq hev, ?_⟩
        rw [dbar_congr_nhds hev, dbar_mul hcomp_da (hg_hol.restrictScalars ℝ),
          dbar_eq_zero_of_differentiableAt hg_hol, mul_zero, add_zero,
          show (fun ζ => (χ (transMap (A.chart i) c ζ) : ℂ) / transMap (A.chart i) c ζ) =
            (fun z : ℂ => (χ z : ℂ) / z) ∘ transMap (A.chart i) c from rfl,
          dbar_comp_holomorphic (htr_val ▸ hq_da) htr_hol, htr_val, hβ_eq]
        have hboth : x ∈ c.source ∧ x ∈ (A.chart i).source := ⟨hxc, hxi⟩
        dsimp only [α]; rw [if_pos hboth]
        simp [x, (A.chart i).right_inv hw, e0]
      · have hxnotK : x ∉ c.closedSubSource (1 / 2) := fun h => hxc (closedSubSource_subset_source _ (by norm_num) h)
        have hK12c : IsCompact (c.closedSubSource (1 / 2)) := c.isCompact_closedSubSource (by norm_num)
        have hOc := (A.chart i).toFun_image_open hK12c.isClosed.isOpen_compl
        have hev : pole =ᶠ[𝓝 w] fun _ => 0 := by
          filter_upwards [hOc.mem_nhds ⟨x, ⟨hxnotK, hxi⟩, (A.chart i).right_inv hw⟩] with ζ hζ
          rcases hζ with ⟨q, ⟨hqK, hqi⟩, rfl⟩
          simp only [pole, (A.chart i).left_inv hqi]
          split_ifs with hqc
          · have hnot : c.toFun q ∉ tsupport χ := fun hts => hqK (by
              have hb : c.toFun q ∈ Metric.ball (0 : ℂ) (1 / 2) := hχ_sub hts
              have h1 := invFun_mem_closedSubSource c (by norm_num) (Metric.ball_subset_closedBall hb)
              rwa [c.left_inv hqc] at h1)
            simp [image_eq_zero_of_notMem_tsupport hnot]
          · rfl
        refine ⟨differentiableAt_const (0 : ℂ) |>.congr_of_eventuallyEq hev, ?_⟩
        rw [dbar_congr_nhds hev, dbar_const]; simp [α, hxc]
    have hsub_da : DifferentiableAt ℝ (fun ζ => u.val i ((A.chart i).invFun ζ) a - pole ζ) w :=
      hu_da.sub hpole_da_db.1
    have hda_all : DifferentiableAt ℝ (fun ζ => s₀ i ((A.chart i).invFun ζ) a) w :=
      (hh_da.restrictScalars ℝ).mul hsub_da
    refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨hda_all, ?_⟩).differentiableWithinAt
    change dbarC (fun ζ => h ((A.chart i).invFun ζ) * (u.val i ((A.chart i).invFun ζ) a - pole ζ)) w = 0
    rw [dbar_mul (hh_da.restrictScalars ℝ) hsub_da,
      dbar_eq_zero_of_differentiableAt hh_da, zero_mul, zero_add,
      dbar_sub hu_da hpole_da_db.1, hpole_da_db.2]
    have hdb := congrFun (hu_dbar i x hxi) a
    dsimp only [dbarSec] at hdb
    rw [(A.chart i).right_inv hw] at hdb
    rw [hdb, sub_self, mul_zero]
  obtain ⟨g_h, hgh_da, hgh_ne, hgh_ev⟩ := hh_fac p₀ rfl i₀ hp₀i
  let w₀ := (A.chart i₀).toFun p₀
  let τ := transMap (A.chart i₀) c
  have hτ_d : HasDerivAt τ (deriv τ w₀) w₀ :=
    ((transMap_differentiableOn _ _).differentiableAt ((isOpen_transDom _ _).mem_nhds
      (mem_transDom_of_mem _ _ hp₀i hp₀c))).hasDerivAt
  have hder_ne : deriv τ w₀ ≠ 0 := transMap_deriv_ne_zero _ _ hp₀i hp₀c
  have hτ0 : τ w₀ = 0 := by dsimp only [τ, w₀]; rw [transMap_eq _ _ hp₀i, hc0]
  have hlim_i₀ : Tendsto (fun w => s₀ i₀ ((A.chart i₀).invFun w)) (𝓝[≠] w₀)
      (𝓝 ((-(g_h w₀ / deriv τ w₀)) • e0)) := by
    rw [tendsto_pi_nhds]; intro a
    have hslope : Tendsto (fun w => (τ w - τ w₀) / (w - w₀)) (𝓝[≠] w₀) (𝓝 (deriv τ w₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun w => slope_def_field τ w₀ w
    have h1 : Tendsto (fun w => (w - w₀) * g_h w * u.val i₀ ((A.chart i₀).invFun w) a) (𝓝[≠] w₀) (𝓝 0) := by
      have hc1 : ContinuousAt (fun w => (w - w₀) * g_h w * u.val i₀ ((A.chart i₀).invFun w) a) w₀ :=
        ((continuousAt_id.sub continuousAt_const).mul hgh_da.continuousAt).mul
          ((u.smooth i₀ a).continuousOn.continuousAt (((A.chart i₀).toFun_image_open isOpen_univ).mem_nhds
            ⟨p₀, ⟨mem_univ _, hp₀i⟩, rfl⟩))
      simpa using hc1.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w => (g_h w / ((τ w - τ w₀) / (w - w₀))) * e0 a) (𝓝[≠] w₀)
        (𝓝 ((g_h w₀ / deriv τ w₀) * e0 a)) :=
      ((hgh_da.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div hslope hder_ne).mul tendsto_const_nhds
    have hsub_t := h1.sub h2
    rw [zero_sub] at hsub_t
    have heq_lim : -(g_h w₀ / deriv τ w₀ * e0 a) = ((-(g_h w₀ / deriv τ w₀)) • e0) a := by simp [neg_mul]
    rw [heq_lim] at hsub_t
    refine hsub_t.congr' ?_
    have hO14 := (A.chart i₀).toFun_image_open (c.isOpen_subSource (1 / 4))
    have hp₀14 := mem_subSource_of_toFun_eq_zero c (by norm_num : (0 : ℝ) < 1 / 4) hp₀c hc0
    filter_upwards [nhdsWithin_le_nhds hgh_ev, nhdsWithin_le_nhds (hO14.mem_nhds ⟨p₀, ⟨hp₀14, hp₀i⟩, rfl⟩),
      self_mem_nhdsWithin] with w hgw hw14 hne_w
    rcases hw14 with ⟨q, ⟨hq14, hqi₀⟩, rfl⟩
    have hqc := Malgrange.subSource_subset_source c (by norm_num) hq14
    have hχq : χ (c.toFun q) = 1 := hχ_one _ (hcb_Vχ (Metric.ball_subset_closedBall (toFun_mem_ball_of_subSource c hq14)))
    have hτq : τ ((A.chart i₀).toFun q) = c.toFun q := transMap_eq _ _ hqi₀
    have hτq_ne : c.toFun q ≠ 0 := fun h0 => hne_w (by
      have hqp : q = p₀ := by have := congrArg c.invFun (h0.trans hc0.symm); rwa [c.left_inv hqc, c.left_inv hp₀c] at this
      rw [hqp]; rfl)
    have hw_ne : (A.chart i₀).toFun q - w₀ ≠ 0 := sub_ne_zero.mpr hne_w
    have hEq_g : E.g i₀ i₀ q *ᵥ e0 = e0 := by rw [E.diag i₀ q hqi₀, Matrix.one_mulVec]
    dsimp only [s₀]
    rw [(A.chart i₀).left_inv hqi₀, if_pos hqc, hχq, Complex.ofReal_one, hEq_g]
    have hhq : h q = ((A.chart i₀).toFun q - w₀) * g_h ((A.chart i₀).toFun q) := by
      simpa [(A.chart i₀).left_inv hqi₀, pow_one] using hgw
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hhq, hτ0, sub_zero, hτq]
    field_simp [hτq_ne, hw_ne]
  let v₀ : Fin r → ℂ := (-(g_h w₀ / deriv τ w₀)) • e0
  let s_val : A.ι → X → (Fin r → ℂ) := fun i x =>
    if x = p₀ then E.g i i₀ p₀ *ᵥ v₀ else s₀ i x
  have hs_hol : ∀ (i : A.ι) (a : Fin r),
      DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) ((A.chart i).toFun '' (Set.univ ∩ (A.chart i).source)) := by
    intro i a
    have him : (A.chart i).toFun '' (Set.univ ∩ (A.chart i).source) = Metric.ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
      · intro hw; exact ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hw⟩, (A.chart i).right_inv hw⟩
    rw [him]
    by_cases hp₀_in : p₀ ∈ (A.chart i).source
    · let ζ₀ := (A.chart i).toFun p₀
      have hζ₀ : ζ₀ ∈ Metric.ball (0 : ℂ) 1 := (A.chart i).toFun_mem_ball hp₀_in
      have hhol_p : DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) (Metric.ball (0 : ℂ) 1 \ {ζ₀}) := by
        refine (hs₀_hol i a).mono (fun w hw => ⟨hw.1, fun heq => hw.2 (by
          dsimp only [ζ₀]; rw [Set.mem_singleton_iff, ← heq, (A.chart i).right_inv hw.1])⟩) |>.congr fun w hw => ?_
        have hne : (A.chart i).invFun w ≠ p₀ := fun heq => hw.2 (by
          dsimp only [ζ₀]; rw [Set.mem_singleton_iff, ← heq, (A.chart i).right_inv hw.1])
        simp [s_val, hne]
      have hcont_ζ₀ : ContinuousAt (fun w => s_val i ((A.chart i).invFun w) a) ζ₀ := by
        refine continuousAt_of_tendsto_punctured ?_
        have hval0 : s_val i ((A.chart i).invFun ζ₀) a = (E.g i i₀ p₀ *ᵥ v₀) a := by
          rw [(A.chart i).left_inv hp₀_in]; simp [s_val]
        rw [hval0]
        let τi := transMap (A.chart i) (A.chart i₀)
        have hτi_o := isOpen_transDom (A.chart i) (A.chart i₀)
        have hζ₀T := mem_transDom_of_mem (A.chart i) (A.chart i₀) hp₀_in hp₀i
        have hτi_to : Tendsto τi (𝓝[≠] ζ₀) (𝓝[≠] w₀) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc := ((transMap_differentiableOn (A.chart i) (A.chart i₀)).differentiableAt (hτi_o.mem_nhds hζ₀T)).continuousAt
            simpa [τi, transMap_eq _ _ hp₀_in] using hc.tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [nhdsWithin_le_nhds (hτi_o.mem_nhds hζ₀T), self_mem_nhdsWithin] with w hw hne
            rcases hw with ⟨q, ⟨hqi₀, hqi⟩, rfl⟩
            dsimp only [τi]; rw [transMap_eq _ _ hqi]; intro heq
            exact hne (by
              have hqp : q = p₀ := by have := congrArg (A.chart i₀).invFun heq; rwa [(A.chart i₀).left_inv hqi₀, (A.chart i₀).left_inv hp₀i] at this
              rw [hqp]; rfl)
        have hg_t : ∀ b : Fin r, Tendsto (fun w => E.g i i₀ ((A.chart i).invFun w) a b) (𝓝[≠] ζ₀) (𝓝 (E.g i i₀ p₀ a b)) := fun b => by
          have hc := ((E.holo i i₀ a b).continuousOn.continuousAt (hτi_o.mem_nhds hζ₀T))
          simpa [(A.chart i).left_inv hp₀_in] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hs_t : Tendsto (fun w => ∑ b : Fin r, E.g i i₀ ((A.chart i).invFun w) a b * s₀ i₀ ((A.chart i₀).invFun (τi w)) b)
            (𝓝[≠] ζ₀) (𝓝 ((E.g i i₀ p₀ *ᵥ v₀) a)) :=
          tendsto_finset_sum Finset.univ fun b _ => (hg_t b).mul ((tendsto_pi_nhds.mp (hlim_i₀.comp hτi_to)) b)
        refine hs_t.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (hτi_o.mem_nhds hζ₀T), self_mem_nhdsWithin] with w hw hne
        rcases hw with ⟨q, ⟨hqi₀, hqi⟩, rfl⟩
        have hqp : q ≠ p₀ := fun h => hne (by rw [h]; rfl)
        rw [(A.chart i).left_inv hqi, show s_val i q = s₀ i q from if_neg hqp, hs₀_compat i i₀ q hqi hqi₀]
        simp only [Matrix.mulVec, dotProduct, τi, transMap_eq _ _ hqi, (A.chart i₀).left_inv hqi₀]
      exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.isOpen_ball.mem_nhds hζ₀)).mp ⟨hhol_p, hcont_ζ₀⟩
    · refine (hs₀_hol i a).mono (fun w hw => ⟨hw, fun heq => hp₀_in (heq ▸ (A.chart i).mem_source_of_invFun hw)⟩) |>.congr fun w hw => ?_
      have hne : (A.chart i).invFun w ≠ p₀ := fun heq => hp₀_in (heq ▸ (A.chart i).mem_source_of_invFun hw)
      simp [s_val, hne]
  refine ⟨{ val := s_val, holo := hs_hol, compat := fun i j x _ hxi hxj => ?_ }, p₀, i₀, hp₀i, ?_⟩
  · dsimp only [s_val]; split_ifs with hxp
    · rw [hxp, Matrix.mulVec_mulVec, E.cocycle i j i₀ p₀ (hxp ▸ hxi) (hxp ▸ hxj) hp₀i]
    · exact hs₀_compat i j x hxi hxj
  · dsimp only [s_val]; rw [if_pos rfl, E.diag i₀ p₀ hp₀i, Matrix.one_mulVec]
    intro h0
    have h0' := congrFun h0 ⟨0, hr⟩
    simp only [v₀, e0, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, Pi.zero_apply, neg_eq_zero] at h0'
    exact div_ne_zero hgh_ne hder_ne h0'
theorem exists_nowhere_vanishing_holoSec (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X)
    {A : HoloAtlas X} {r : ℕ} (hr : 0 < r) (E : HoloCocycle A r) :
    ∃ s : HoloSec E Set.univ, ∀ (i : A.ι) (x : X), x ∈ (A.chart i).source → s.val i x ≠ 0 := by
  classical
  obtain ⟨s₁, p₀, i₀, hp₀i, hs₁_ne⟩ := exists_nonzero_holoSec hnc hMal hr E
  let Z : Set X := { x : X | ∀ i : A.ι, x ∈ (A.chart i).source → s₁.val i x = 0 }
  have hord_at : ∀ p : X, ∃ m_p : ℕ,
      (p ∈ Z ↔ 0 < m_p) ∧
      ∀ (i : A.ι), p ∈ (A.chart i).source →
        ∃ (q : ℂ → (Fin r → ℂ)),
          (∀ a, DifferentiableAt ℂ (fun w => q w a) ((A.chart i).toFun p)) ∧
          q ((A.chart i).toFun p) ≠ 0 ∧
          (fun w => s₁.val i ((A.chart i).invFun w)) =ᶠ[𝓝 ((A.chart i).toFun p)]
            fun w => (w - (A.chart i).toFun p) ^ m_p • q w := by
    intro p
    let i := (A.cover p).choose
    have hpi : p ∈ (A.chart i).source := (A.cover p).choose_spec
    let w₀ := (A.chart i).toFun p
    have him : (A.chart i).toFun '' (Set.univ ∩ (A.chart i).source) = Metric.ball (0 : ℂ) 1 := by
      ext w; constructor
      · rintro ⟨x, ⟨_, hxi⟩, rfl⟩; exact (A.chart i).toFun_mem_ball hxi
      · intro hw; exact ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hw⟩, (A.chart i).right_inv hw⟩
    have han : ∀ a : Fin r, AnalyticAt ℂ (fun w => s₁.val i ((A.chart i).invFun w) a) w₀ := fun a =>
      ((s₁.holo i a).analyticOnNhd ((A.chart i).toFun_image_open isOpen_univ)) w₀ ⟨p, ⟨mem_univ _, hpi⟩, rfl⟩
    let nz : Finset (Fin r) := Finset.univ.filter fun a => ¬ ((fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0)
    have hnz : nz.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ a : Fin r, (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0 := fun a => by
        by_contra hne
        have : a ∈ nz := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
        rw [hempty] at this; exact Finset.notMem_empty a this
      have hall_ev : ∀ᶠ w in 𝓝 w₀, ∀ a : Fin r, s₁.val i ((A.chart i).invFun w) a = 0 :=
        Filter.eventually_all.mpr hall0
      obtain ⟨δ, hδ_pos, hδ_zero⟩ := Metric.eventually_nhds_iff.mp
        (hall_ev.and (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)))
      let V := (A.chart i).invFun '' Metric.ball w₀ δ
      have hVo : IsOpen V := by
        have heq : V = (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball w₀ δ := by
          ext x; constructor
          · rintro ⟨w, hw, rfl⟩
            have hw1 := (hδ_zero hw).2
            exact ⟨(A.chart i).mem_source_of_invFun hw1, by simpa [(A.chart i).right_inv hw1] using hw⟩
          · rintro ⟨hxi, hwb⟩
            exact ⟨(A.chart i).toFun x, hwb, (A.chart i).left_inv hxi⟩
        rw [heq]
        exact (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball
      have hVne : V.Nonempty := ⟨p, w₀, Metric.mem_ball_self hδ_pos, (A.chart i).left_inv hpi⟩
      have hVzero : ∀ j x, x ∈ V → x ∈ (A.chart j).source → s₁.val j x = 0 := by
        rintro j _ ⟨w, hw, rfl⟩ hxj
        have hwi := (A.chart i).mem_source_of_invFun (hδ_zero hw).2
        rw [s₁.compat j i _ (mem_univ _) hxj hwi]
        have h0 : s₁.val i ((A.chart i).invFun w) = 0 := funext fun a => (hδ_zero hw).1 a
        rw [h0, Matrix.mulVec_zero]
      have hcc_univ : connectedComponentIn Set.univ p = Set.univ := by
        rw [connectedComponentIn_univ]
        exact eq_univ_of_univ_subset (isPreconnected_univ.subset_connectedComponent (mem_univ p))
      exact hs₁_ne (HoloSec.eq_zero_on_connectedComponent isOpen_univ s₁ (mem_univ p) hVo hVne
        (by rw [hcc_univ]; exact subset_univ _) hVzero i₀ p₀ (by rw [hcc_univ]; exact mem_univ _) hp₀i)
    have hfac_a : ∀ a : Fin r, a ∈ nz → ∃ (n : ℕ) (g : ℂ → ℂ),
        AnalyticAt ℂ g w₀ ∧ g w₀ ≠ 0 ∧
        (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ n * g w := fun a ha => by
      have hne : ¬ ((fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0) := (Finset.mem_filter.mp ha).2
      obtain ⟨n, g, hg_an, hg_ne, hgev⟩ := (han a).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
      exact ⟨n, g, hg_an, hg_ne, hgev.mono fun w hw => by simpa [smul_eq_mul] using hw⟩
    let n_of : Fin r → ℕ := fun a => if ha : a ∈ nz then Classical.choose (hfac_a a ha) else 0
    let m_p : ℕ := nz.inf' hnz n_of
    obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hnz n_of
    have hqi_ex : ∀ a : Fin r, ∃ q_a : ℂ → ℂ, DifferentiableAt ℂ q_a w₀ ∧
        (a = a₀ → q_a w₀ ≠ 0) ∧
        (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] fun w => (w - w₀) ^ m_p * q_a w := fun a => by
      by_cases ha : a ∈ nz
      · obtain ⟨g, hg_an, hg_ne, hgev⟩ := Classical.choose_spec (hfac_a a ha)
        let na := Classical.choose (hfac_a a ha)
        have hle : m_p ≤ na := by
          have : m_p ≤ n_of a := Finset.inf'_le n_of ha
          simpa [n_of, ha, na] using this
        refine ⟨fun w => (w - w₀) ^ (na - m_p) * g w,
          ((differentiableAt_id.sub (differentiableAt_const w₀)).pow _).mul hg_an.differentiableAt,
          fun heq => ?_, hgev.mono fun w hw => ?_⟩
        · have hmeq : m_p = na := by dsimp only [m_p]; rw [ha₀_eq, ← heq]; simp [n_of, ha, na]
          dsimp only; rw [hmeq, Nat.sub_self, pow_zero, one_mul]; exact hg_ne
        · dsimp only at hw ⊢; rw [hw, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
      · have hev0 : (fun w => s₁.val i ((A.chart i).invFun w) a) =ᶠ[𝓝 w₀] 0 := by
          by_contra hne; exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
        refine ⟨fun _ => 0, differentiableAt_const 0, fun heq => (ha (heq ▸ ha₀_mem)).elim,
          hev0.mono fun w hw => by simp [hw]⟩
    choose q_i hqi_da hqi_a0 hqi_ev using hqi_ex
    have hqi_ne : (fun a => q_i a w₀) ≠ 0 := fun h0 => hqi_a0 a₀ rfl (congrFun h0 a₀)
    have hchart_j : ∀ (j : A.ι), p ∈ (A.chart j).source →
        ∃ (q : ℂ → (Fin r → ℂ)),
          (∀ a, DifferentiableAt ℂ (fun w => q w a) ((A.chart j).toFun p)) ∧
          q ((A.chart j).toFun p) ≠ 0 ∧
          (fun w => s₁.val j ((A.chart j).invFun w)) =ᶠ[𝓝 ((A.chart j).toFun p)]
            fun w => (w - (A.chart j).toFun p) ^ m_p • q w := by
      intro j hpj
      let ζ₀ := (A.chart j).toFun p
      let τ := transMap (A.chart j) (A.chart i)
      have hTd := isOpen_transDom (A.chart j) (A.chart i)
      have hζ₀T := mem_transDom_of_mem (A.chart j) (A.chart i) hpj hpi
      have hτ_an : AnalyticAt ℂ τ ζ₀ :=
        ((transMap_differentiableOn _ _).analyticOnNhd hTd) ζ₀ hζ₀T
      have hτ0 : τ ζ₀ = w₀ := transMap_eq _ _ hpj
      have hτ_d : HasDerivAt τ (deriv τ ζ₀) ζ₀ := hτ_an.differentiableAt.hasDerivAt
      have hder_ne : deriv τ ζ₀ ≠ 0 := transMap_deriv_ne_zero _ _ hpj hpi
      let q_τ : ℂ → ℂ := fun ζ => if ζ = ζ₀ then deriv τ ζ₀ else (τ ζ - w₀) / (ζ - ζ₀)
      have hqτ_da : DifferentiableAt ℂ q_τ ζ₀ := by
        have hhol_p : DifferentiableOn ℂ q_τ (transDom (A.chart j) (A.chart i) \ {ζ₀}) := by
          have h1 : DifferentiableOn ℂ (fun ζ => (τ ζ - w₀) / (ζ - ζ₀)) (transDom (A.chart j) (A.chart i) \ {ζ₀}) :=
            ((transMap_differentiableOn _ _).mono Set.sdiff_subset |>.sub (differentiableOn_const w₀)).div
              (differentiableOn_id.sub (differentiableOn_const ζ₀)) (fun ζ hζ => sub_ne_zero.mpr hζ.2)
          exact h1.congr fun ζ hζ => by dsimp only [q_τ]; rw [if_neg (show ζ ≠ ζ₀ from hζ.2)]
        have hcont : ContinuousAt q_τ ζ₀ := by
          refine continuousAt_of_tendsto_punctured ?_; simp only [q_τ, if_pos rfl]
          have hs : Tendsto (fun ζ => (τ ζ - w₀) / (ζ - ζ₀)) (𝓝[≠] ζ₀) (𝓝 (deriv τ ζ₀)) :=
            (hasDerivAt_iff_tendsto_slope.mp hτ_d).congr fun ζ => by rw [slope_def_field, hτ0]
          exact hs.congr' (by filter_upwards [self_mem_nhdsWithin] with ζ hζ; exact (if_neg (show ζ ≠ ζ₀ from hζ)).symm)
        exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (hTd.mem_nhds hζ₀T)).mp ⟨hhol_p, hcont⟩).differentiableAt (hTd.mem_nhds hζ₀T)
      let q_j : ℂ → (Fin r → ℂ) := fun ζ =>
        (q_τ ζ) ^ m_p • (E.g j i ((A.chart j).invFun ζ) *ᵥ fun b => q_i b (τ ζ))
      refine ⟨q_j, fun a => ?_, ?_, ?_⟩
      · change DifferentiableAt ℂ (fun ζ => q_τ ζ ^ m_p * ∑ b : Fin r, E.g j i ((A.chart j).invFun ζ) a b * q_i b (τ ζ)) ζ₀
        refine (hqτ_da.pow m_p).mul (DifferentiableAt.fun_sum fun b _ => ?_)
        exact ((E.holo j i a b).differentiableAt (hTd.mem_nhds hζ₀T)).mul
          ((hτ0 ▸ hqi_da b).comp ζ₀ hτ_an.differentiableAt)
      · intro h0
        have hqτ0 : (q_τ ζ₀) ^ m_p ≠ 0 := pow_ne_zero _ (by simpa [q_τ] using hder_ne)
        have hmv0 : E.g j i ((A.chart j).invFun ζ₀) *ᵥ (fun b => q_i b (τ ζ₀)) = 0 :=
          (smul_eq_zero.mp h0).resolve_left hqτ0
        rw [(A.chart j).left_inv hpj, hτ0] at hmv0
        have h1 := congrArg (fun v => E.g i j p *ᵥ v) hmv0
        rw [Matrix.mulVec_mulVec, E.cocycle i j i p hpi hpj hpi, E.diag i p hpi, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact hqi_ne h1
      · have hτ_cont : Tendsto τ (𝓝 ζ₀) (𝓝 w₀) := hτ0 ▸ hτ_an.continuousAt.tendsto
        have hall_qi : ∀ᶠ w in 𝓝 w₀, ∀ b : Fin r, s₁.val i ((A.chart i).invFun w) b = (w - w₀) ^ m_p * q_i b w :=
          Filter.eventually_all.mpr hqi_ev
        filter_upwards [hTd.mem_nhds hζ₀T, hτ_cont.eventually hall_qi] with ζ hζT hζq
        rcases hζT with ⟨x, ⟨hxi, hxj⟩, rfl⟩
        rw [(A.chart j).left_inv hxj, s₁.compat j i x (mem_univ x) hxj hxi]
        have hτx : τ ((A.chart j).toFun x) = (A.chart i).toFun x := transMap_eq _ _ hxj
        have hsi_eq : s₁.val i x = (τ ((A.chart j).toFun x) - w₀) ^ m_p • (fun b => q_i b (τ ((A.chart j).toFun x))) := by
          ext b; have hb := hζq b; simp only [hτx, (A.chart i).left_inv hxi] at hb ⊢; exact hb
        have hfac_τ : τ ((A.chart j).toFun x) - w₀ = ((A.chart j).toFun x - ζ₀) * q_τ ((A.chart j).toFun x) := by
          dsimp only [q_τ]; split_ifs with heq
          · rw [heq, hτ0, sub_self, sub_self, zero_mul]
          · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr heq)]
        rw [hsi_eq, Matrix.mulVec_smul, hfac_τ, mul_pow, mul_smul]
        dsimp only [q_j]; rw [(A.chart j).left_inv hxj]
    refine ⟨m_p, ⟨fun hpZ => ?_, fun hm_pos j hpj => ?_⟩, hchart_j⟩
    · by_contra h0; have hm0 : m_p = 0 := by omega
      obtain ⟨q, _, hqne, hqev⟩ := hchart_j i hpi
      have hself := hqev.self_of_nhds
      dsimp only at hself
      rw [(A.chart i).left_inv hpi, hm0, pow_zero, one_smul] at hself
      exact hqne (hself.symm.trans (hpZ i hpi))
    · obtain ⟨q, _, _, hqev⟩ := hchart_j j hpj
      have hself := hqev.self_of_nhds
      dsimp only at hself
      rw [(A.chart j).left_inv hpj, sub_self, zero_pow hm_pos.ne', zero_smul] at hself
      exact hself
  choose m_of hm_iff hm_fac using hord_at
  have hZ_fin : ∀ K : Set X, IsCompact K → (Z ∩ K).Finite := fun K hKc => by
    have hdisj : ∀ p : X, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, x ≠ p → x ∉ Z := fun p => by
      obtain ⟨i, hpi⟩ := A.cover p
      obtain ⟨q, hq_da, hq_ne, hq_ev⟩ := hm_fac p i hpi
      have hex_a : ∃ a : Fin r, q ((A.chart i).toFun p) a ≠ 0 := by
        by_contra hall; push Not at hall; exact hq_ne (funext hall)
      obtain ⟨a, ha_ne⟩ := hex_a
      have hq_nz : ∀ᶠ w in 𝓝 ((A.chart i).toFun p), q w a ≠ 0 :=
        (hq_da a).continuousAt.eventually_ne ha_ne
      obtain ⟨δ, hδ_pos, hδ_all⟩ := Metric.eventually_nhds_iff.mp
        ((hq_ev.and hq_nz).and (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)))
      let U := (A.chart i).source ∩ (A.chart i).toFun ⁻¹' Metric.ball ((A.chart i).toFun p) δ
      refine ⟨U, (A.chart i).continuousOn_toFun.isOpen_inter_preimage (A.chart i).isOpen_source Metric.isOpen_ball,
        ⟨hpi, Metric.mem_ball_self hδ_pos⟩, fun x ⟨hxi, hxb⟩ hxp hxZ => ?_⟩
      have h1 := hδ_all hxb
      have hEq := congrFun h1.1.1 a
      dsimp only at hEq
      rw [(A.chart i).left_inv hxi, hxZ i hxi] at hEq
      have hne_w : (A.chart i).toFun x - (A.chart i).toFun p ≠ 0 := sub_ne_zero.mpr fun h => hxp (by
        have := congrArg (A.chart i).invFun h; rwa [(A.chart i).left_inv hxi, (A.chart i).left_inv hpi] at this)
      exact mul_ne_zero (pow_ne_zero _ hne_w) h1.1.2 hEq.symm
    choose U hUo hpU hU_iso using hdisj
    obtain ⟨F, hF⟩ := hKc.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hpU x⟩)
    refine (F.finite_toSet).subset fun x ⟨hxZ, hxK⟩ => ?_
    obtain ⟨p, hpF, hxpU⟩ := mem_iUnion₂.mp (hF hxK)
    by_cases hxp : x = p
    · exact hxp ▸ hpF
    · exact (hU_iso p x hxpU hxp hxZ).elim
  obtain ⟨h, hh_hol, hh_nz, hh_fac⟩ := weierstrass_theorem hnc hMal A Z hZ_fin m_of (fun p hp => (hm_iff p).mp hp)
  let s_val : A.ι → X → (Fin r → ℂ) := fun i x =>
    if hxZ : x ∈ Z then
      if hxi : x ∈ (A.chart i).source then
        (Classical.choose (hh_fac x hxZ i hxi) ((A.chart i).toFun x))⁻¹ •
          Classical.choose (hm_fac x i hxi) ((A.chart i).toFun x)
      else 0
    else (h x)⁻¹ • s₁.val i x
  have hs_loc : ∀ (i : A.ι) (p : X), p ∈ (A.chart i).source →
      s_val i p ≠ 0 ∧
      Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w))
        (𝓝[≠] ((A.chart i).toFun p)) (𝓝 (s_val i p)) ∧
      DifferentiableAt ℂ (fun w => s_val i ((A.chart i).invFun w)) ((A.chart i).toFun p) := by
    intro i p hpi
    let w₀ := (A.chart i).toFun p
    have hZ_iso : ∀ᶠ w in 𝓝[≠] w₀, (A.chart i).invFun w ∉ Z ∧ w ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨q, hq_da, hq_ne, hq_ev⟩ := hm_fac p i hpi
      have hex_a : ∃ a : Fin r, q w₀ a ≠ 0 := by by_contra h; push Not at h; exact hq_ne (funext h)
      obtain ⟨a, ha_ne⟩ := hex_a
      filter_upwards [nhdsWithin_le_nhds hq_ev, nhdsWithin_le_nhds ((hq_da a).continuousAt.eventually_ne ha_ne),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi)), self_mem_nhdsWithin]
        with w h1 h2 h3 h4
      refine ⟨fun hwZ => ?_, h3⟩
      have hEq := congrFun h1 a
      rw [hwZ i ((A.chart i).mem_source_of_invFun h3)] at hEq
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h4)) h2 hEq.symm
    have hne_and_lim : s_val i p ≠ 0 ∧
        Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) (𝓝[≠] w₀) (𝓝 (s_val i p)) := by
      by_cases hpZ : p ∈ Z
      · let gh := Classical.choose (hh_fac p hpZ i hpi)
        obtain ⟨hgh_da, hgh_ne, hgh_ev⟩ := Classical.choose_spec (hh_fac p hpZ i hpi)
        let q := Classical.choose (hm_fac p i hpi)
        obtain ⟨hq_da, hq_ne, hq_ev⟩ := Classical.choose_spec (hm_fac p i hpi)
        have hval : s_val i p = (gh w₀)⁻¹ • q w₀ := by simp only [s_val, dif_pos hpZ, dif_pos hpi]; rfl
        rw [hval]
        refine ⟨smul_ne_zero (inv_ne_zero hgh_ne) hq_ne, ?_⟩
        have ht : Tendsto (fun w => (gh w)⁻¹ • q w) (𝓝[≠] w₀) (𝓝 ((gh w₀)⁻¹ • q w₀)) :=
          ((hgh_da.continuousAt.inv₀ hgh_ne).smul (continuousAt_pi.mpr fun a => (hq_da a).continuousAt)).tendsto.mono_left nhdsWithin_le_nhds
        refine ht.congr' ?_
        filter_upwards [nhdsWithin_le_nhds hgh_ev, nhdsWithin_le_nhds hq_ev, self_mem_nhdsWithin] with w h1 h2 hne
        rw [h1, h2, _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hne)), mul_one]
      · have hval : s_val i p = (h p)⁻¹ • s₁.val i p := by simp [s_val, hpZ]
        rw [hval]
        have hs1_ne : s₁.val i p ≠ 0 := by
          intro h0; exact hpZ fun j hpj => by rw [s₁.compat j i p (mem_univ _) hpj hpi, h0, Matrix.mulVec_zero]
        refine ⟨smul_ne_zero (inv_ne_zero (hh_nz p hpZ)) hs1_ne, ?_⟩
        have hc : ContinuousAt (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) w₀ :=
          (((hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds ((A.chart i).toFun_mem_ball hpi))).continuousAt.inv₀
            (by simpa [(A.chart i).left_inv hpi] using hh_nz p hpZ)).smul
            (continuousAt_pi.mpr fun a => ((s₁.holo i a).differentiableAt
              (((A.chart i).toFun_image_open isOpen_univ).mem_nhds ⟨p, ⟨mem_univ _, hpi⟩, rfl⟩)).continuousAt)
        have ht : Tendsto (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) (𝓝[≠] w₀)
            (𝓝 ((h ((A.chart i).invFun w₀))⁻¹ • s₁.val i ((A.chart i).invFun w₀))) := hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa [w₀, (A.chart i).left_inv hpi] using ht
    refine ⟨hne_and_lim.1, hne_and_lim.2, ?_⟩
    rw [differentiableAt_pi]; intro a
    have hZ_iso' := hZ_iso
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hZ_iso'
    obtain ⟨δ, hδ_pos, hδ_all⟩ := hZ_iso'
    have hhol_p : DifferentiableOn ℂ (fun w => s_val i ((A.chart i).invFun w) a) (Metric.ball w₀ δ \ {w₀}) := by
      have h1 : DifferentiableOn ℂ (fun w => (h ((A.chart i).invFun w))⁻¹ * s₁.val i ((A.chart i).invFun w) a) (Metric.ball w₀ δ \ {w₀}) := by
        intro w ⟨hwb, hwne⟩
        have hprop := hδ_all (Metric.mem_ball.mp hwb) hwne
        have hda_h := (hh_hol i).differentiableAt (Metric.isOpen_ball.mem_nhds hprop.2)
        have hda_s := (s₁.holo i a).differentiableAt (((A.chart i).toFun_image_open isOpen_univ).mem_nhds
          ⟨(A.chart i).invFun w, ⟨mem_univ _, (A.chart i).mem_source_of_invFun hprop.2⟩, (A.chart i).right_inv hprop.2⟩)
        exact ((hda_h.inv (hh_nz _ hprop.1)).mul hda_s).differentiableWithinAt
      exact h1.congr fun w ⟨hwb, hwne⟩ => by simp [s_val, (hδ_all (Metric.mem_ball.mp hwb) hwne).1]
    have hcont_w₀ : ContinuousAt (fun w => s_val i ((A.chart i).invFun w) a) w₀ := by
      refine continuousAt_of_tendsto_punctured ?_
      rw [(A.chart i).left_inv hpi]
      refine ((tendsto_pi_nhds.mp hne_and_lim.2) a).congr' ?_
      filter_upwards [hZ_iso] with w hw; simp [s_val, hw.1]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))).mp ⟨hhol_p, hcont_w₀⟩).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))
  refine ⟨{ val := s_val, holo := fun i a w hw => ?_, compat := fun i j x _ hxi hxj => ?_ },
    fun i x hxi => (hs_loc i x hxi).1⟩
  · rcases hw with ⟨p, ⟨_, hpi⟩, rfl⟩
    exact ((differentiableAt_pi.mp (hs_loc i p hpi).2.2) a).differentiableWithinAt
  ·
    let w₀ := (A.chart i).toFun x
    let τ := transMap (A.chart i) (A.chart j)
    have hTd := isOpen_transDom (A.chart i) (A.chart j)
    have hwT := mem_transDom_of_mem (A.chart i) (A.chart j) hxi hxj
    have hτ_to : Tendsto τ (𝓝[≠] w₀) (𝓝[≠] ((A.chart j).toFun x)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc := ((transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)).continuousAt
        simpa [τ, transMap_eq _ _ hxi] using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [nhdsWithin_le_nhds (hTd.mem_nhds hwT), self_mem_nhdsWithin] with w hw hne
        rcases hw with ⟨q, ⟨hqj, hqi⟩, rfl⟩
        dsimp only [τ]; rw [transMap_eq _ _ hqi]; intro heq
        exact hne (by
          have hqx : q = x := by have := congrArg (A.chart j).invFun heq; rwa [(A.chart j).left_inv hqj, (A.chart j).left_inv hxj] at this
          rw [hqx]; rfl)
    have ht1 := (hs_loc i x hxi).2.1
    have ht2 : Tendsto (fun w => E.g i j ((A.chart i).invFun w) *ᵥ ((h ((A.chart j).invFun (τ w)))⁻¹ • s₁.val j ((A.chart j).invFun (τ w))))
        (𝓝[≠] w₀) (𝓝 (E.g i j x *ᵥ s_val j x)) := by
      have hg_t : ∀ a b : Fin r, Tendsto (fun w => E.g i j ((A.chart i).invFun w) a b) (𝓝[≠] w₀) (𝓝 (E.g i j x a b)) := fun a b => by
        have hc := ((E.holo i j a b).continuousOn.continuousAt (hTd.mem_nhds hwT))
        simpa [(A.chart i).left_inv hxi] using hc.tendsto.mono_left nhdsWithin_le_nhds
      rw [tendsto_pi_nhds]; intro a
      exact tendsto_finset_sum Finset.univ fun b _ => (hg_t a b).mul ((tendsto_pi_nhds.mp ((hs_loc j x hxj).2.1.comp hτ_to)) b)
    have hev : (fun w => (h ((A.chart i).invFun w))⁻¹ • s₁.val i ((A.chart i).invFun w)) =ᶠ[𝓝[≠] w₀]
        fun w => E.g i j ((A.chart i).invFun w) *ᵥ ((h ((A.chart j).invFun (τ w)))⁻¹ • s₁.val j ((A.chart j).invFun (τ w))) := by
      filter_upwards [nhdsWithin_le_nhds (hTd.mem_nhds hwT)] with w hw
      rcases hw with ⟨q, ⟨hqj, hqi⟩, rfl⟩
      dsimp only [τ]
      rw [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (A.chart j).left_inv hqj,
        Matrix.mulVec_smul, ← s₁.compat i j q (mem_univ q) hqi hqj]
    exact tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
def frameMat {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  Matrix.of fun a b => if b = 0 then v a else if σ a = b then 1 else 0
def frameMatInv {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  Matrix.of fun a b =>
    if σ b = 0 then (if a = 0 then (v a₀)⁻¹ else -v (σ a) * (v a₀)⁻¹)
    else if a = σ b then 1 else 0
lemma frameMat_mul_inv {k : ℕ} (a₀ : Fin (k + 1)) {v : Fin (k + 1) → ℂ} (hv : v a₀ ≠ 0) :
    frameMat a₀ v * frameMatInv a₀ v = 1 := by
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  have hσ_def : Equiv.swap (0 : Fin (k + 1)) a₀ = σ := rfl
  ext a b; simp only [Matrix.mul_apply, frameMat, frameMatInv, Matrix.of_apply, Matrix.one_apply, hσ_def]
  rw [Fin.sum_univ_succ]
  by_cases hσb : σ b = 0
  · have hb : b = a₀ := by simpa [σ] using congrArg σ hσb
    rw [hb] at hσb ⊢
    simp only [hσb, ↓reduceIte, Fin.succ_ne_zero]
    have hsum : ∑ i : Fin k, (if σ a = i.succ then (1 : ℂ) else 0) * (-v (σ i.succ) * (v a₀)⁻¹) =
        if σ a = 0 then 0 else -v a * (v a₀)⁻¹ := by
      by_cases hσa : σ a = 0
      · rw [if_pos hσa]; exact Finset.sum_eq_zero fun i _ => by rw [hσa, if_neg (Fin.succ_ne_zero i).symm, zero_mul]
      · rw [if_neg hσa]
        obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hσa
        rw [Finset.sum_eq_single i₀]
        · rw [← hi₀, if_pos rfl, one_mul, hi₀]; simp [σ]
        · intro i _ hne; rw [if_neg (fun h => hne (Fin.succ_injective _ (h.symm.trans hi₀.symm))), zero_mul]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
    rw [hsum]; by_cases ha : a = a₀
    · rw [ha]; have hσa : σ a₀ = 0 := Equiv.swap_apply_right 0 a₀
      rw [if_pos hσa, if_pos rfl, add_zero, mul_inv_cancel₀ hv]
    · have hσa : σ a ≠ 0 := fun h => ha (by simpa [σ] using congrArg σ h)
      rw [if_neg hσa, if_neg ha]; ring
  · simp only [hσb, ↓reduceIte, Fin.succ_ne_zero]
    obtain ⟨i₀, hi₀⟩ := Fin.exists_succ_eq.mpr hσb
    have h0 : (if (0 : Fin (k + 1)) = σ b then (1 : ℂ) else 0) = 0 := if_neg (Ne.symm hσb)
    rw [h0, mul_zero, zero_add, Finset.sum_eq_single i₀]
    · rw [hi₀, if_pos rfl, mul_one]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hab, if_neg (fun h => hab (σ.injective h))]
    · intro i _ hne
      have hi_ne : i.succ ≠ σ b := fun h => hne (Fin.succ_injective _ (h.trans hi₀.symm))
      simp [hi_ne]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
lemma frameMatInv_mul {k : ℕ} (a₀ : Fin (k + 1)) {v : Fin (k + 1) → ℂ} (hv : v a₀ ≠ 0) :
    frameMatInv a₀ v * frameMat a₀ v = 1 := by
  let σ := Equiv.swap (0 : Fin (k + 1)) a₀
  have hσ_def : Equiv.swap (0 : Fin (k + 1)) a₀ = σ := rfl
  ext a b; simp only [Matrix.mul_apply, frameMat, frameMatInv, Matrix.of_apply, Matrix.one_apply, hσ_def]
  by_cases hb0 : b = 0
  · subst hb0; simp only [↓reduceIte]
    have hsum : ∑ c : Fin (k + 1), (if σ c = 0 then (if a = 0 then (v a₀)⁻¹ else -v (σ a) * (v a₀)⁻¹)
        else if a = σ c then 1 else 0) * v c = if a = 0 then 1 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)]
      have hσa0 : σ a₀ = 0 := Equiv.swap_apply_right 0 a₀
      rw [if_pos hσa0]
      by_cases ha0 : a = 0
      · subst ha0; rw [if_pos rfl, if_pos rfl, inv_mul_cancel₀ hv]
        have hrest : ∑ c ∈ Finset.univ.erase a₀, (if σ c = 0 then (v a₀)⁻¹ else if (0 : Fin (k + 1)) = σ c then 1 else 0) * v c = 0 :=
          Finset.sum_eq_zero fun c hc => by
            have hne : c ≠ a₀ := (Finset.mem_erase.mp hc).1
            have hσc : σ c ≠ 0 := fun h => hne (by simpa [σ] using congrArg σ h)
            simp [hσc, Ne.symm hσc]
        rw [hrest, add_zero]
      · rw [if_neg ha0, if_neg ha0]
        have hσa_ne : σ a ≠ a₀ := fun h => ha0 (by simpa [σ] using congrArg σ h)
        have hmem : σ a ∈ Finset.univ.erase a₀ := Finset.mem_erase.mpr ⟨hσa_ne, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (σ a)]
        · have hσ2 : σ (σ a) = a := Equiv.swap_apply_self ..
          rw [hσ2, if_neg ha0, if_pos rfl, one_mul]; field_simp [hv]; ring
        · intro c hc hne
          have hc_ne : c ≠ a₀ := (Finset.mem_erase.mp hc).1
          have hσc : σ c ≠ 0 := fun h => hc_ne (by simpa [σ] using congrArg σ h)
          rw [if_neg hσc, if_neg (fun h => hne (by simpa [σ] using congrArg σ h.symm)), zero_mul]
        · intro h; exact (h hmem).elim
    exact hsum
  · simp only [hb0, ↓reduceIte]
    rw [Finset.sum_eq_single (σ b)]
    · have hσ2 : σ (σ b) = b := Equiv.swap_apply_self ..
      rw [hσ2, if_neg hb0, if_pos rfl, mul_one]
    · intro c _ hne
      have hσcb : σ c ≠ b := fun h => hne (by simpa [σ] using congrArg σ h)
      simp [hσcb]
    · intro h; exact (h (Finset.mem_univ _)).elim
lemma frameMat_mulVec_single_zero {k : ℕ} (a₀ : Fin (k + 1)) (v : Fin (k + 1) → ℂ) :
    frameMat a₀ v *ᵥ Pi.single 0 (1 : ℂ) = v := by
  ext a; simp [frameMat, Matrix.mulVec, dotProduct, Pi.single_apply]
theorem exists_holoCocycle_trivialization (hnc : ¬ IsCompact (Set.univ : Set X)) (hMal : MalgrangeHyp X) :
    ∀ (r : ℕ) (A : HoloAtlas X) (E : HoloCocycle A r),
      ∃ H : A.ι → X → Matrix (Fin r) (Fin r) ℂ,
        (∀ i a b, DifferentiableOn ℂ (fun z => H i ((A.chart i).invFun z) a b) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ i x, x ∈ (A.chart i).source → IsUnit (H i x)) ∧
        (∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → H i x = E.g i j x * H j x) := by
  intro r
  induction r with
  | zero =>
    intro A E
    refine ⟨fun _ _ => 1, fun _ a => Fin.elim0 a, fun _ _ _ => isUnit_one, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    intro A E
    classical
    obtain ⟨s, hs_nz⟩ := exists_nowhere_vanishing_holoSec hnc hMal (Nat.succ_pos k) E
    have href : ∀ x : X, ∃ (i_x : A.ι) (a_x : Fin (k + 1)) (c_x : DiscChart X),
        x ∈ c_x.source ∧ c_x.source ⊆ (A.chart i_x).source ∧
        ∀ y ∈ c_x.source, s.val i_x y a_x ≠ 0 := fun x => by
      obtain ⟨i_x, hxi⟩ := A.cover x
      have hex_a : ∃ a : Fin (k + 1), s.val i_x x a ≠ 0 := by
        by_contra h; push Not at h; exact hs_nz i_x x hxi (funext h)
      obtain ⟨a_x, ha_ne⟩ := hex_a
      have hcont : ContinuousOn (fun y => s.val i_x y a_x) (A.chart i_x).source := by
        have h1 := ((s.holo i_x a_x).continuousOn).comp (A.chart i_x).continuousOn_toFun
          (fun y hy => ⟨y, ⟨mem_univ y, hy⟩, rfl⟩)
        exact h1.congr fun y hy => by dsimp only [Function.comp_apply]; rw [(A.chart i_x).left_inv hy]
      have hOo : IsOpen ((A.chart i_x).source ∩ (fun y => s.val i_x y a_x) ⁻¹' {0}ᶜ) :=
        hcont.isOpen_inter_preimage (A.chart i_x).isOpen_source isClosed_singleton.isOpen_compl
      obtain ⟨c_x, hxc, _, hcl⟩ := exists_discChart_subset hOo ⟨hxi, ha_ne⟩
      exact ⟨i_x, a_x, c_x, hxc, subset_closure.trans (hcl.trans inter_subset_left),
        fun y hy => (hcl (subset_closure hy)).2⟩
    choose iOf aOf cOf hc_mem hc_sub hs_coord_ne using href
    obtain ⟨S, hSc, hScov⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : X => (cOf x).source) (fun x => (cOf x).isOpen_source)
    let A' : HoloAtlas X :=
      { ι := S
        countable_ι := hSc.to_subtype
        chart := fun x => cOf x.1
        cover := fun p => by
          have hp : p ∈ ⋃ x ∈ S, (cOf x).source := hScov ▸ mem_iUnion.mpr ⟨p, hc_mem p⟩
          rcases mem_iUnion₂.mp hp with ⟨x, hxS, hpx⟩
          exact ⟨⟨x, hxS⟩, hpx⟩ }
    let P : X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y => frameMat (aOf x) (s.val (iOf x) y)
    let Pinv : X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y => frameMatInv (aOf x) (s.val (iOf x) y)
    have hP_hol : ∀ (x : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => P x ((cOf x).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      dsimp only [P, frameMat, Matrix.of_apply]
      split_ifs
      · have hsub : Metric.ball (0 : ℂ) 1 ⊆ transDom (cOf x) (A.chart (iOf x)) := fun w hw => by
          have hys := (cOf x).mem_source_of_invFun hw
          exact ⟨(cOf x).invFun w, ⟨hc_sub x hys, hys⟩, (cOf x).right_inv hw⟩
        have hmaps : MapsTo (transMap (cOf x) (A.chart (iOf x))) (Metric.ball (0 : ℂ) 1)
            ((A.chart (iOf x)).toFun '' (Set.univ ∩ (A.chart (iOf x)).source)) := fun w hw => by
          have hys := (cOf x).mem_source_of_invFun hw
          exact ⟨(cOf x).invFun w, ⟨mem_univ _, hc_sub x hys⟩, rfl⟩
        exact ((s.holo (iOf x) a).comp ((transMap_differentiableOn _ _).mono hsub) hmaps).congr fun w hw => by
          simp [transMap, (A.chart (iOf x)).left_inv (hc_sub x ((cOf x).mem_source_of_invFun hw))]
      · exact differentiableOn_const 1
      · exact differentiableOn_const 0
    have hPinv_hol : ∀ (x : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => Pinv x ((cOf x).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      dsimp only [Pinv, frameMatInv, Matrix.of_apply]
      have hs_c : ∀ c : Fin (k + 1), DifferentiableOn ℂ (fun w => s.val (iOf x) ((cOf x).invFun w) c) (Metric.ball (0 : ℂ) 1) :=
        fun c => by simpa [P, frameMat] using hP_hol x c 0
      split_ifs
      · exact (hs_c (aOf x)).inv fun w hw => hs_coord_ne x _ ((cOf x).mem_source_of_invFun hw)
      · exact (hs_c _).neg.mul ((hs_c (aOf x)).inv fun w hw => hs_coord_ne x _ ((cOf x).mem_source_of_invFun hw))
      · exact differentiableOn_const 1
      · exact differentiableOn_const 0
    let g' : X → X → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x y z =>
      Pinv x z * E.g (iOf x) (iOf y) z * P y z
    have hg'_hol : ∀ (x y : X) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => g' x y ((cOf x).invFun w) a b) (transDom (cOf x) (cOf y)) := fun x y a b => by
      have hdom_ball : transDom (cOf x) (cOf y) ⊆ Metric.ball (0 : ℂ) 1 := by
        rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact (cOf x).toFun_mem_ball hqx
      have hE_hol : ∀ c d : Fin (k + 1),
          DifferentiableOn ℂ (fun w => E.g (iOf x) (iOf y) ((cOf x).invFun w) c d) (transDom (cOf x) (cOf y)) := fun c d => by
        have h1 : transDom (cOf x) (cOf y) ⊆ transDom (cOf x) (A.chart (iOf x)) := by
          rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact mem_transDom_of_mem _ _ hqx (hc_sub x hqx)
        have hm : MapsTo (transMap (cOf x) (A.chart (iOf x))) (transDom (cOf x) (cOf y))
            (transDom (A.chart (iOf x)) (A.chart (iOf y))) := by
          rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩
          rw [transMap_eq _ _ hqx]; exact mem_transDom_of_mem _ _ (hc_sub x hqx) (hc_sub y hqy)
        exact ((E.holo (iOf x) (iOf y) c d).comp ((transMap_differentiableOn _ _).mono h1) hm).congr fun w hw => by
          rcases hw with ⟨q, ⟨_, hqx⟩, rfl⟩
          simp [(cOf x).left_inv hqx, transMap_eq _ _ hqx, (A.chart (iOf x)).left_inv (hc_sub x hqx)]
      have hPy_hol : ∀ d : Fin (k + 1),
          DifferentiableOn ℂ (fun w => P y ((cOf x).invFun w) d b) (transDom (cOf x) (cOf y)) := fun d => by
        have hm : MapsTo (transMap (cOf x) (cOf y)) (transDom (cOf x) (cOf y)) (Metric.ball (0 : ℂ) 1) := by
          rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩; rw [transMap_eq _ _ hqx]; exact (cOf y).toFun_mem_ball hqy
        exact ((hP_hol y d b).comp (transMap_differentiableOn _ _) hm).congr fun w hw => by
          rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
          simp [(cOf x).left_inv hqx, transMap_eq _ _ hqx, (cOf y).left_inv hqy]
      change DifferentiableOn ℂ (fun w => ∑ d : Fin (k + 1),
        (∑ c : Fin (k + 1), Pinv x ((cOf x).invFun w) a c * E.g (iOf x) (iOf y) ((cOf x).invFun w) c d) *
          P y ((cOf x).invFun w) d b) (transDom (cOf x) (cOf y))
      refine DifferentiableOn.fun_sum fun d _ => (DifferentiableOn.fun_sum fun c _ =>
        ((hPinv_hol x a c).mono hdom_ball).mul (hE_hol c d)).mul (hPy_hol d)
    have hg'_col0 : ∀ (x y z : X), z ∈ (cOf x).source → z ∈ (cOf y).source →
        ∀ a : Fin (k + 1), g' x y z a 0 = if a = 0 then 1 else 0 := fun x y z hzx hzy a => by
      have hmv : g' x y z *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 (1 : ℂ) := by
        dsimp only [g']
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, frameMat_mulVec_single_zero,
          ← s.compat (iOf x) (iOf y) z (mem_univ z) (hc_sub x hzx) (hc_sub y hzy),
          ← frameMat_mulVec_single_zero (aOf x) (s.val (iOf x) z),
          Matrix.mulVec_mulVec, frameMatInv_mul (aOf x) (hs_coord_ne x z hzx), Matrix.one_mulVec]
      have h1 := congrFun hmv a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h1
    have hg'_diag : ∀ x z, z ∈ (cOf x).source → g' x x z = 1 := fun x z hzx => by
      dsimp only [g']
      rw [E.diag (iOf x) z (hc_sub x hzx), Matrix.mul_one, frameMatInv_mul (aOf x) (hs_coord_ne x z hzx)]
    have hg'_cocycle : ∀ x y w z, z ∈ (cOf x).source → z ∈ (cOf y).source → z ∈ (cOf w).source →
        g' x y z * g' y w z = g' x w z := fun x y w z hzx hzy hzw => by
      dsimp only [g']
      calc Pinv x z * E.g (iOf x) (iOf y) z * P y z * (Pinv y z * E.g (iOf y) (iOf w) z * P w z)
          = Pinv x z * E.g (iOf x) (iOf y) z * (P y z * Pinv y z) * E.g (iOf y) (iOf w) z * P w z := by
            simp only [Matrix.mul_assoc]
        _ = Pinv x z * (E.g (iOf x) (iOf y) z * E.g (iOf y) (iOf w) z) * P w z := by
            rw [frameMat_mul_inv (aOf y) (hs_coord_ne y z hzy), Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Pinv x z * E.g (iOf x) (iOf w) z * P w z := by
            rw [E.cocycle (iOf x) (iOf y) (iOf w) z (hc_sub x hzx) (hc_sub y hzy) (hc_sub w hzw)]
    let G : HoloCocycle A' k :=
      { g := fun x y z => Matrix.of fun a b => g' x.1 y.1 z a.succ b.succ
        holo := fun x y a b => hg'_hol x.1 y.1 a.succ b.succ
        diag := fun x z hzx => by ext a b; simp [hg'_diag x.1 z hzx, Matrix.one_apply]
        cocycle := fun x y w z hzx hzy hzw => by
          ext a b
          have hc := congrFun (congrFun (hg'_cocycle x.1 y.1 w.1 z hzx hzy hzw) a.succ) b.succ
          rw [Matrix.mul_apply, Fin.sum_univ_succ, hg'_col0 x.1 y.1 z hzx hzy a.succ, if_neg (Fin.succ_ne_zero a),
            zero_mul, zero_add] at hc
          exact hc }
    obtain ⟨H_sub, hHsub_hol, hHsub_unit, hHsub_compat⟩ := ih A' G
    let c_coc : S → S → X → Fin k → ℂ := fun x y z b =>
      ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * H_sub y z d b
    have hc_hol : ∀ (x y : S) (b : Fin k),
        DifferentiableOn ℂ (fun w => c_coc x y ((cOf x.1).invFun w) b) (transDom (cOf x.1) (cOf y.1)) := fun x y b => by
      refine DifferentiableOn.fun_sum fun d _ => (hg'_hol x.1 y.1 0 d.succ).mul ?_
      have hm : MapsTo (transMap (cOf x.1) (cOf y.1)) (transDom (cOf x.1) (cOf y.1)) (Metric.ball (0 : ℂ) 1) := by
        rintro _ ⟨q, ⟨hqy, hqx⟩, rfl⟩; rw [transMap_eq _ _ hqx]; exact (cOf y.1).toFun_mem_ball hqy
      exact ((hHsub_hol y d b).comp (transMap_differentiableOn _ _) hm).congr fun w hw => by
        rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
        dsimp only [Function.comp_apply]
        rw [(cOf x.1).left_inv hqx, transMap_eq _ _ hqx]
        exact congrArg (fun p => H_sub y p d b) ((cOf y.1).left_inv hqy).symm
    have hc_add : ∀ (x y w : S) (z : X) (b : Fin k),
        z ∈ (cOf x.1).source → z ∈ (cOf y.1).source → z ∈ (cOf w.1).source →
        c_coc x y z b + c_coc y w z b = c_coc x w z b := fun x y w z b hzx hzy hzw => by
      dsimp only [c_coc]
      have hrow0 : ∀ e : Fin k, g' x.1 w.1 z 0 e.succ = g' y.1 w.1 z 0 e.succ + ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * G.g y w z d e := fun e => by
        have hc := congrFun (congrFun (hg'_cocycle x.1 y.1 w.1 z hzx hzy hzw) 0) e.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, hg'_col0 x.1 y.1 z hzx hzy 0, if_pos rfl, one_mul] at hc
        exact hc.symm
      calc ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * H_sub y z d b + ∑ e : Fin k, g' y.1 w.1 z 0 e.succ * H_sub w z e b
          = ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * (∑ e : Fin k, G.g y w z d e * H_sub w z e b) +
              ∑ e : Fin k, g' y.1 w.1 z 0 e.succ * H_sub w z e b := by
            congr 1; refine Finset.sum_congr rfl fun d _ => ?_
            rw [congrFun (congrFun (hHsub_compat y w z hzy hzw) d) b, Matrix.mul_apply]
        _ = ∑ e : Fin k, (g' y.1 w.1 z 0 e.succ + ∑ d : Fin k, g' x.1 y.1 z 0 d.succ * G.g y w z d e) * H_sub w z e b := by
            simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [add_comm]; congr 1; exact Finset.sum_comm
        _ = ∑ e : Fin k, g' x.1 w.1 z 0 e.succ * H_sub w z e b :=
            Finset.sum_congr rfl fun e _ => by rw [hrow0 e]
    obtain ⟨N_idx, _, idx_p, ψ_p, _, hψ_ts, hψ_cd, hψ_loc, hψ_sum1⟩ := exists_global_pou A'
    let f_split : S → X → Fin k → ℂ := fun x z b =>
      ∑' n : N_idx, if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc x (idx_p n) z b else 0
    have hf_diff : ∀ (x y : S) (z : X) (b : Fin k), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        f_split x z b - f_split y z b = c_coc x y z b := fun x y z b hzx hzy => by
      let F := (hψ_loc {z} isCompact_singleton).toFinset
      have h0_out : ∀ (u : S) (n : N_idx), n ∉ F →
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc u (idx_p n) z b else 0) = 0 := fun u n hn => by
        have hψ0 : ψ_p n z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hn ((hψ_loc {z} isCompact_singleton).mem_toFinset.mpr ⟨z, h, rfl⟩)
        simp [hψ0]
      dsimp only [f_split]
      rw [tsum_eq_sum (h0_out x), tsum_eq_sum (h0_out y), ← Finset.sum_sub_distrib]
      have hterm : ∀ n ∈ F,
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc x (idx_p n) z b else 0) -
          (if z ∈ (cOf (idx_p n).1).source then (ψ_p n z : ℂ) * c_coc y (idx_p n) z b else 0) =
          (ψ_p n z : ℂ) * c_coc x y z b := fun n _ => by
        by_cases hzn : z ∈ (cOf (idx_p n).1).source
        · rw [if_pos hzn, if_pos hzn, ← mul_sub]
          have h1 := hc_add x y (idx_p n) z b hzx hzy hzn
          have : c_coc x (idx_p n) z b - c_coc y (idx_p n) z b = c_coc x y z b := by linear_combination -h1
          rw [this]
        · rw [if_neg hzn, if_neg hzn, sub_self]
          have hψ0 : ψ_p n z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzn (hψ_ts n h)
          simp [hψ0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hsumF : ∑ n ∈ F, ψ_p n z = 1 := by
        have hts : ∑' n : N_idx, ψ_p n z = ∑ n ∈ F, ψ_p n z :=
          tsum_eq_sum (s := F) fun n hn => image_eq_zero_of_notMem_tsupport fun h =>
            hn ((hψ_loc {z} isCompact_singleton).mem_toFinset.mpr ⟨z, h, Set.mem_singleton z⟩)
        rw [← hts]; exact hψ_sum1 z
      have hsumC : ∑ n ∈ F, (ψ_p n z : ℂ) = 1 := by rw [← Complex.ofReal_sum, hsumF, Complex.ofReal_one]
      rw [hsumC, one_mul]
    have hf_cd : ∀ (x : S) (b : Fin k),
        ContDiffOn ℝ ∞ (fun w => f_split x ((cOf x.1).invFun w) b) (Metric.ball (0 : ℂ) 1) := fun x b => by
      intro w hw
      let z := (cOf x.1).invFun w
      have hzx := (cOf x.1).mem_source_of_invFun hw
      obtain ⟨d_z, hzd, _, hd_cl⟩ := exists_discChart_subset (cOf x.1).isOpen_source hzx
      have hK_c : IsCompact (closure d_z.source) := d_z.isCompact_closure_source
      let F := (hψ_loc (closure d_z.source) hK_c).toFinset
      have hO_im := (cOf x.1).toFun_image_open d_z.isOpen_source
      have hev : (fun ζ => f_split x ((cOf x.1).invFun ζ) b) =ᶠ[𝓝 w]
          fun ζ => ∑ n ∈ F, if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
            (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0 := by
        filter_upwards [hO_im.mem_nhds ⟨z, ⟨hzd, hzx⟩, (cOf x.1).right_inv hw⟩] with ζ hζ
        rcases hζ with ⟨q, ⟨hqd, hqx⟩, rfl⟩
        rw [(cOf x.1).left_inv hqx]; dsimp only [f_split]
        refine tsum_eq_sum fun n hnF => ?_
        have hψ0 : ψ_p n q = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hnF ((hψ_loc (closure d_z.source) hK_c).mem_toFinset.mpr ⟨q, h, subset_closure hqd⟩)
        simp [hψ0]
      have hterm_cd : ∀ n ∈ F, ContDiffAt ℝ ∞ (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
          (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) w := fun n _ => by
        by_cases hzn : z ∈ (cOf (idx_p n).1).source
        · have hTd := isOpen_transDom (cOf x.1) (cOf (idx_p n).1)
          have hwT : w ∈ transDom (cOf x.1) (cOf (idx_p n).1) := by
            simpa [(cOf x.1).right_inv hw] using mem_transDom_of_mem (cOf x.1) (cOf (idx_p n).1) hzx hzn
          have hev_n : (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
              (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) =ᶠ[𝓝 w]
              fun ζ => (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b := by
            filter_upwards [hTd.mem_nhds hwT] with ζ hζ
            rcases hζ with ⟨q, ⟨hqn, hqx⟩, rfl⟩; simp [(cOf x.1).left_inv hqx, hqn]
          have hψ_at : ContDiffAt ℝ ∞ (fun ζ => (ψ_p n ((cOf x.1).invFun ζ) : ℂ)) w :=
            Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hψ_cd n x).contDiffAt (Metric.isOpen_ball.mem_nhds hw))
          have hc_at : ContDiffAt ℝ ∞ (fun ζ => c_coc x (idx_p n) ((cOf x.1).invFun ζ) b) w :=
            ((((hc_hol x (idx_p n) b).analyticOnNhd hTd).contDiffOn (n := ∞) hTd.uniqueDiffOn).restrict_scalars ℝ).contDiffAt (hTd.mem_nhds hwT)
          exact (hψ_at.mul hc_at).congr_of_eventuallyEq hev_n
        · have hznot : z ∉ tsupport (ψ_p n) := fun h => hzn (hψ_ts n h)
          have hOc := (cOf x.1).toFun_image_open (isClosed_tsupport (ψ_p n)).isOpen_compl
          have hev_n : (fun ζ => if (cOf x.1).invFun ζ ∈ (cOf (idx_p n).1).source then
              (ψ_p n ((cOf x.1).invFun ζ) : ℂ) * c_coc x (idx_p n) ((cOf x.1).invFun ζ) b else 0) =ᶠ[𝓝 w] fun _ => 0 := by
            filter_upwards [hOc.mem_nhds ⟨z, ⟨hznot, hzx⟩, (cOf x.1).right_inv hw⟩] with ζ hζ
            rcases hζ with ⟨q, ⟨hqnot, hqx⟩, rfl⟩
            simp [(cOf x.1).left_inv hqx, image_eq_zero_of_notMem_tsupport hqnot]
          exact contDiffAt_const.congr_of_eventuallyEq hev_n
      exact ((ContDiffAt.sum hterm_cd).congr_of_eventuallyEq hev).contDiffWithinAt
    have hsplit_b : ∀ b : Fin k, ∃ h_b : S → X → ℂ,
        (∀ x : S, DifferentiableOn ℂ (fun w => h_b x ((cOf x.1).invFun w)) (Metric.ball (0 : ℂ) 1)) ∧
        (∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source → h_b x z - h_b y z = c_coc x y z b) := fun b => by
      let α_b : Form01 (HoloCocycle.trivial A') Set.univ :=
        { val := fun x z _ => dbarC (fun w => f_split x ((cOf x.1).invFun w) b) ((cOf x.1).toFun z)
          smooth := fun x _ =>
            (dbar_contDiffOn_of_contDiffOn Metric.isOpen_ball (hf_cd x b)).mono (by
              rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; exact (cOf x.1).toFun_mem_ball hqx) |>.congr (by
              rintro _ ⟨q, ⟨_, hqx⟩, rfl⟩; change _ = _; rw [(cOf x.1).left_inv hqx])
          compat := fun x y z _ hzx hzy => by
            ext _; simp only [HoloCocycle.trivial, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
            have hTd := isOpen_transDom (cOf x.1) (cOf y.1)
            have hwT := mem_transDom_of_mem (cOf x.1) (cOf y.1) hzx hzy
            have hev : (fun w => f_split x ((cOf x.1).invFun w) b) =ᶠ[𝓝 ((cOf x.1).toFun z)]
                fun w => f_split y ((cOf y.1).invFun (transMap (cOf x.1) (cOf y.1) w)) b + c_coc x y ((cOf x.1).invFun w) b := by
              filter_upwards [hTd.mem_nhds hwT] with w hw
              rcases hw with ⟨q, ⟨hqy, hqx⟩, rfl⟩
              rw [(cOf x.1).left_inv hqx, transMap_eq _ _ hqx, (cOf y.1).left_inv hqy]
              linear_combination hf_diff x y q b hqx hqy
            have htr_hol : DifferentiableAt ℂ (transMap (cOf x.1) (cOf y.1)) ((cOf x.1).toFun z) :=
              (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
            have hfy_da : DifferentiableAt ℝ (fun ζ => f_split y ((cOf y.1).invFun ζ) b) ((cOf y.1).toFun z) :=
              ((hf_cd y b).contDiffAt (Metric.isOpen_ball.mem_nhds ((cOf y.1).toFun_mem_ball hzy))).differentiableAt (by simp)
            have hc_hol_at : DifferentiableAt ℂ (fun w => c_coc x y ((cOf x.1).invFun w) b) ((cOf x.1).toFun z) :=
              (hc_hol x y b).differentiableAt (hTd.mem_nhds hwT)
            have htr_val : transMap (cOf x.1) (cOf y.1) ((cOf x.1).toFun z) = (cOf y.1).toFun z := transMap_eq _ _ hzx
            have hfy_tr : DifferentiableAt ℝ (fun ζ => f_split y ((cOf y.1).invFun ζ) b)
                (transMap (cOf x.1) (cOf y.1) ((cOf x.1).toFun z)) := htr_val ▸ hfy_da
            rw [dbar_congr_nhds hev,
              show (fun w => f_split y ((cOf y.1).invFun (transMap (cOf x.1) (cOf y.1) w)) b + c_coc x y ((cOf x.1).invFun w) b) =
                fun w => ((fun ζ => f_split y ((cOf y.1).invFun ζ) b) ∘ transMap (cOf x.1) (cOf y.1)) w + c_coc x y ((cOf x.1).invFun w) b from rfl,
              dbar_add (hfy_tr.comp _ (htr_hol.restrictScalars ℝ)) (hc_hol_at.restrictScalars ℝ),
              dbar_eq_zero_of_differentiableAt hc_hol_at, add_zero,
              dbar_comp_holomorphic hfy_tr htr_hol, htr_val] }
      obtain ⟨w_sol, hw_dbar⟩ := hMal A' 1 (HoloCocycle.trivial A') α_b
      let w_fn : X → ℂ := fun z => w_sol.val (A'.cover z).choose z 0
      have hw_eq : ∀ (x : S) (z : X), z ∈ (cOf x.1).source → w_fn z = w_sol.val x z 0 := fun x z hzx => by
        have hc := w_sol.compat (A'.cover z).choose x z (mem_univ z) (A'.cover z).choose_spec hzx
        simpa [HoloCocycle.trivial, w_fn] using congrFun hc 0
      refine ⟨fun x z => f_split x z b - w_fn z, fun x w hw => ?_, fun x y z hzx hzy => ?_⟩
      · have hzx := (cOf x.1).mem_source_of_invFun hw
        have hev : (fun ζ => f_split x ((cOf x.1).invFun ζ) b - w_fn ((cOf x.1).invFun ζ)) =ᶠ[𝓝 w]
            fun ζ => f_split x ((cOf x.1).invFun ζ) b - w_sol.val x ((cOf x.1).invFun ζ) 0 := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with ζ hζ
          rw [hw_eq x _ ((cOf x.1).mem_source_of_invFun hζ)]
        have hda1 : DifferentiableAt ℝ (fun ζ => f_split x ((cOf x.1).invFun ζ) b) w :=
          ((hf_cd x b).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
        have hda2 : DifferentiableAt ℝ (fun ζ => w_sol.val x ((cOf x.1).invFun ζ) 0) w :=
          ((w_sol.smooth x 0).contDiffAt (((cOf x.1).toFun_image_open isOpen_univ).mem_nhds
            ⟨(cOf x.1).invFun w, ⟨mem_univ _, hzx⟩, (cOf x.1).right_inv hw⟩)).differentiableAt (by simp)
        refine (differentiableAt_complex_iff_dbar_eq_zero.mpr ⟨(hda1.sub hda2).congr_of_eventuallyEq hev, ?_⟩).differentiableWithinAt
        rw [dbar_congr_nhds hev, dbar_sub hda1 hda2]
        have hdb := congrFun (hw_dbar x ((cOf x.1).invFun w) hzx) 0
        dsimp only [dbarSec, α_b] at hdb
        rw [(cOf x.1).right_inv hw] at hdb; rw [hdb, sub_self]
      · rw [sub_sub_sub_cancel_right]; exact hf_diff x y z b hzx hzy
    choose h_b hh_hol hh_diff using hsplit_b
    let UT : S → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x z =>
      Matrix.of fun a b =>
        Fin.cases (Fin.cases (1 : ℂ) (fun b' => h_b b' x z) b)
          (fun a' => Fin.cases (0 : ℂ) (fun b' => H_sub x z a' b') b) a
    have hUT_hol : ∀ (x : S) (a b : Fin (k + 1)),
        DifferentiableOn ℂ (fun w => UT x ((cOf x.1).invFun w) a b) (Metric.ball (0 : ℂ) 1) := fun x a b => by
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simpa [UT] using differentiableOn_const (1 : ℂ)
      · simpa [UT] using hh_hol b' x
      · simpa [UT] using differentiableOn_const (0 : ℂ)
      · simpa [UT] using hHsub_hol x a' b'
    have hUT_unit : ∀ (x : S) (z : X), z ∈ (cOf x.1).source → IsUnit (UT x z) := fun x z hzx => by
      obtain ⟨u_sub, hu_sub⟩ := hHsub_unit x z hzx
      let inv_sub : Matrix (Fin k) (Fin k) ℂ := ↑u_sub⁻¹
      have hmul_sub : H_sub x z * inv_sub = 1 := by rw [← hu_sub]; exact u_sub.mul_inv
      have hinv_mul : inv_sub * H_sub x z = 1 := by rw [← hu_sub]; exact u_sub.inv_mul
      let UT_inv : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.of fun a b =>
        Fin.cases (Fin.cases (1 : ℂ) (fun b' => -∑ c : Fin k, h_b c x z * inv_sub c b') b)
          (fun a' => Fin.cases (0 : ℂ) (fun b' => inv_sub a' b') b) a
      have h1 : UT x z * UT_inv = 1 := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · simp [UT, UT_inv]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
            (Fin.succ_ne_zero b').symm, ↓reduceIte, one_mul, neg_add_cancel]
        · simp [UT, UT_inv, Fin.succ_ne_zero]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun (congrFun hmul_sub a') b'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      have h2 : UT_inv * UT x z = 1 := by
        ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
        · simp [UT, UT_inv]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
            (Fin.succ_ne_zero b').symm, ↓reduceIte, one_mul]
          have hsum : ∑ c : Fin k, (∑ d : Fin k, h_b d x z * inv_sub d c) * H_sub x z c b' = h_b b' x z := by
            simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
            have hinner : ∀ d : Fin k, ∑ c : Fin k, h_b d x z * (inv_sub d c * H_sub x z c b') =
                h_b d x z * (if d = b' then 1 else 0) := fun d => by
              rw [← Finset.mul_sum]; congr 1
              have := congrFun (congrFun hinv_mul d) b'
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp_rw [hinner]; simp
          simp only [neg_mul, Finset.sum_neg_distrib, hsum, add_neg_cancel]
        · simp [UT, UT_inv, Fin.succ_ne_zero]
        · simp only [UT, UT_inv, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
          have := congrFun (congrFun hinv_mul a') b'
          simpa [Matrix.mul_apply, Matrix.one_apply] using this
      exact isUnit_iff_exists.mpr ⟨UT_inv, h1, h2⟩
    have hUT_compat : ∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        g' x.1 y.1 z * UT y z = UT x z := fun x y z hzx hzy => by
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [UT, hg'_col0 x.1 y.1 z hzx hzy 0]
      · simp only [UT, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hg'_col0 x.1 y.1 z hzx hzy 0, ↓reduceIte, one_mul]
        have hd := hh_diff b' x y z hzx hzy
        dsimp only [c_coc] at hd; linear_combination -hd
      · simp [UT, hg'_col0 x.1 y.1 z hzx hzy a'.succ, Fin.succ_ne_zero]
      · simp only [UT, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hg'_col0 x.1 y.1 z hzx hzy a'.succ,
          Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add]
        have := congrFun (congrFun (hHsub_compat x y z hzx hzy) a') b'
        simpa [G, Matrix.mul_apply] using this.symm
    let H' : S → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x z => P x.1 z * UT x z
    have hH'_compat : ∀ (x y : S) (z : X), z ∈ (cOf x.1).source → z ∈ (cOf y.1).source →
        E.g (iOf x.1) (iOf y.1) z * H' y z = H' x z := fun x y z hzx hzy => by
      dsimp only [H']
      have h1 : P x.1 z * g' x.1 y.1 z = E.g (iOf x.1) (iOf y.1) z * P y.1 z := by
        dsimp only [g']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
          frameMat_mul_inv (aOf x.1) (hs_coord_ne x.1 z hzx), Matrix.one_mul]
      calc E.g (iOf x.1) (iOf y.1) z * (P y.1 z * UT y z)
          = (E.g (iOf x.1) (iOf y.1) z * P y.1 z) * UT y z := (Matrix.mul_assoc ..).symm
        _ = P x.1 z * (g' x.1 y.1 z * UT y z) := by rw [← h1, Matrix.mul_assoc]
        _ = P x.1 z * UT x z := by rw [hUT_compat x y z hzx hzy]
    let sOf : X → S := fun z => (A'.cover z).choose
    have hsOf_mem : ∀ z : X, z ∈ (cOf (sOf z).1).source := fun z => (A'.cover z).choose_spec
    let H : A.ι → X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun i z => E.g i (iOf (sOf z).1) z * H' (sOf z) z
    have hH_indep : ∀ (i : A.ι) (x : S) (z : X), z ∈ (A.chart i).source → z ∈ (cOf x.1).source →
        H i z = E.g i (iOf x.1) z * H' x z := fun i x z hzi hzx => by
      dsimp only [H]
      rw [← hH'_compat (sOf z) x z (hsOf_mem z) hzx, ← Matrix.mul_assoc,
        E.cocycle i (iOf (sOf z).1) (iOf x.1) z hzi (hc_sub _ (hsOf_mem z)) (hc_sub x.1 hzx)]
    refine ⟨H, fun i a b => ?_, fun i z hzi => ?_, fun i j z hzi hzj => ?_⟩
    · intro w hw
      let x₀ := (A.chart i).invFun w
      have hx₀i := (A.chart i).mem_source_of_invFun hw
      let sx₀ := sOf x₀
      have hsx₀ : x₀ ∈ (cOf sx₀.1).source := hsOf_mem x₀
      have hTd := isOpen_transDom (A.chart i) (cOf sx₀.1)
      have hwT : w ∈ transDom (A.chart i) (cOf sx₀.1) := by
        simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (cOf sx₀.1) hx₀i hsx₀
      have hev : (fun ζ => H i ((A.chart i).invFun ζ) a b) =ᶠ[𝓝 w]
          fun ζ => (E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) * (P sx₀.1 ((A.chart i).invFun ζ) * UT sx₀ ((A.chart i).invFun ζ))) a b := by
        filter_upwards [hTd.mem_nhds hwT] with ζ hζ
        rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩
        rw [(A.chart i).left_inv hqi, hH_indep i sx₀ q hqi hqx₀]
      have htr_da : DifferentiableAt ℂ (transMap (A.chart i) (cOf sx₀.1)) w :=
        (transMap_differentiableOn _ _).differentiableAt (hTd.mem_nhds hwT)
      have htr_w : transMap (A.chart i) (cOf sx₀.1) w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [transMap]; exact (cOf sx₀.1).toFun_mem_ball hsx₀
      have hP_at : ∀ c d, DifferentiableAt ℂ (fun ζ => P sx₀.1 ((A.chart i).invFun ζ) c d) w := fun c d => by
        have hevP : (fun ζ => P sx₀.1 ((A.chart i).invFun ζ) c d) =ᶠ[𝓝 w]
            fun ζ => P sx₀.1 ((cOf sx₀.1).invFun (transMap (A.chart i) (cOf sx₀.1) ζ)) c d := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩; simp [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (cOf sx₀.1).left_inv hqx₀]
        exact (((hP_hol sx₀.1 c d).differentiableAt (Metric.isOpen_ball.mem_nhds htr_w)).comp w htr_da).congr_of_eventuallyEq hevP
      have hUT_at : ∀ c d, DifferentiableAt ℂ (fun ζ => UT sx₀ ((A.chart i).invFun ζ) c d) w := fun c d => by
        have hevU : (fun ζ => UT sx₀ ((A.chart i).invFun ζ) c d) =ᶠ[𝓝 w]
            fun ζ => UT sx₀ ((cOf sx₀.1).invFun (transMap (A.chart i) (cOf sx₀.1) ζ)) c d := by
          filter_upwards [hTd.mem_nhds hwT] with ζ hζ
          rcases hζ with ⟨q, ⟨hqx₀, hqi⟩, rfl⟩; simp [(A.chart i).left_inv hqi, transMap_eq _ _ hqi, (cOf sx₀.1).left_inv hqx₀]
        exact (((hUT_hol sx₀ c d).differentiableAt (Metric.isOpen_ball.mem_nhds htr_w)).comp w htr_da).congr_of_eventuallyEq hevU
      have hE_at : ∀ c, DifferentiableAt ℂ (fun ζ => E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) a c) w := fun c =>
        (E.holo i (iOf sx₀.1) a c).differentiableAt ((isOpen_transDom _ _).mem_nhds
          (by simpa [(A.chart i).right_inv hw] using mem_transDom_of_mem (A.chart i) (A.chart (iOf sx₀.1)) hx₀i (hc_sub sx₀.1 hsx₀)))
      have hprod_da : DifferentiableAt ℂ (fun ζ => (E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) *
          (P sx₀.1 ((A.chart i).invFun ζ) * UT sx₀ ((A.chart i).invFun ζ))) a b) w := by
        change DifferentiableAt ℂ (fun ζ => ∑ c : Fin (k + 1), E.g i (iOf sx₀.1) ((A.chart i).invFun ζ) a c *
          ∑ d : Fin (k + 1), P sx₀.1 ((A.chart i).invFun ζ) c d * UT sx₀ ((A.chart i).invFun ζ) d b) w
        exact DifferentiableAt.fun_sum fun c _ => (hE_at c).mul (DifferentiableAt.fun_sum fun d _ => (hP_at c d).mul (hUT_at d b))
      exact (hprod_da.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hEu : IsUnit (E.g i (iOf (sOf z).1) z) := isUnit_iff_exists.mpr
        ⟨E.g (iOf (sOf z).1) i z,
          by rw [E.cocycle i (iOf (sOf z).1) i z hzi (hc_sub _ (hsOf_mem z)) hzi, E.diag i z hzi],
          by rw [E.cocycle (iOf (sOf z).1) i (iOf (sOf z).1) z (hc_sub _ (hsOf_mem z)) hzi (hc_sub _ (hsOf_mem z)),
            E.diag (iOf (sOf z).1) z (hc_sub _ (hsOf_mem z))]⟩
      have hPu : IsUnit (P (sOf z).1 z) := isUnit_iff_exists.mpr
        ⟨Pinv (sOf z).1 z, frameMat_mul_inv (aOf (sOf z).1) (hs_coord_ne _ z (hsOf_mem z)),
          frameMatInv_mul (aOf (sOf z).1) (hs_coord_ne _ z (hsOf_mem z))⟩
      exact hEu.mul (hPu.mul (hUT_unit (sOf z) z (hsOf_mem z)))
    · dsimp only [H]
      rw [← Matrix.mul_assoc (E.g i j z), E.cocycle i j (iOf (sOf z).1) z hzi hzj (hc_sub _ (hsOf_mem z))]
end
end MO259966.GrauertRohrl
end GRSec
section FinalH2
open Matrix
open scoped ContDiff Manifold
private lemma toFun_image_univ_inter {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    (c : MO259966.RiemannAtlas.DiscChart X) :
    c.toFun '' (Set.univ ∩ c.source) = Metric.ball (0 : ℂ) 1 := by
  ext z; constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact c.toFun_mem_ball hx
  · intro hz; exact ⟨c.invFun z, ⟨Set.mem_univ _, c.mem_source_of_invFun hz⟩, c.right_inv hz⟩
theorem mo_259966_r1_h2 : OMA.R_mo_259966_R1.H2 := by
  dsimp only [OMA.R_mo_259966_R1.H2]
  intro X _ _ _ _ _ _ hnc hMalRaw ι _ r b c ρ g hP
  rcases hP with ⟨hb_at, hρ_pos, hcb_tgt, hcov, hg_holo, hg_diag, hg_coc⟩
  have hMal : MO259966.Malgrange.MalgrangeHyp X := by
    intro A r' E α
    have hP' : (∀ i, (A.chart i).base ∈ atlas ℂ X) ∧ (∀ i, 0 < (A.chart i).radius) ∧
        (∀ i, Metric.closedBall (A.chart i).center (A.chart i).radius ⊆ (A.chart i).base.target) ∧
        (∀ x, ∃ i, x ∈ (A.chart i).source) ∧
        (∀ i j a d, DifferentiableOn ℂ (fun z => E.g i j ((A.chart i).invFun z) a d)
          (MO259966.RiemannAtlas.DiscChart.transDom (A.chart i) (A.chart j))) ∧
        (∀ i x, x ∈ (A.chart i).source → E.g i i x = 1) ∧
        (∀ i j k x, x ∈ (A.chart i).source → x ∈ (A.chart j).source → x ∈ (A.chart k).source →
          E.g i j x * E.g j k x = E.g i k x) :=
      ⟨fun i => (A.chart i).hbase, fun i => (A.chart i).hradius, fun i => (A.chart i).hball,
        A.cover, E.holo, E.diag, E.cocycle⟩
    have hα_sm : ∀ i a, ContDiffOn ℝ ∞ (fun z => α.val i ((A.chart i).invFun z) a) (Metric.ball 0 1) := by
      intro i a; rw [← toFun_image_univ_inter (A.chart i)]; exact α.smooth i a
    have hα_compat : ∀ i j x, x ∈ (A.chart i).source → x ∈ (A.chart j).source →
        α.val i x = star (deriv (fun z => (A.chart j).toFun ((A.chart i).invFun z)) ((A.chart i).toFun x)) •
          (E.g i j x *ᵥ α.val j x) :=
      fun i j x hxi hxj => α.compat i j x (Set.mem_univ x) hxi hxj
    obtain ⟨u, hu_sm, hu_compat, hu_dbar⟩ := @hMalRaw A.ι A.countable_ι r'
      (fun i => (A.chart i).base) (fun i => (A.chart i).center) (fun i => (A.chart i).radius)
      E.g hP' α.val hα_sm hα_compat
    refine ⟨{
      val := u
      smooth := fun i a => by rw [toFun_image_univ_inter (A.chart i)]; exact hu_sm i a
      compat := fun i j x _ hxi hxj => hu_compat i j x hxi hxj
    }, fun i x hxi => funext fun a => hu_dbar i x a hxi⟩
  let A : MO259966.RiemannAtlas.HoloAtlas X :=
    { ι := ι
      countable_ι := inferInstance
      chart := fun i =>
        { base := b i, hbase := hb_at i, center := c i, radius := ρ i,
          hradius := hρ_pos i, hball := hcb_tgt i }
      cover := hcov }
  let E : MO259966.RiemannAtlas.HoloCocycle A r :=
    { g := g, holo := hg_holo, diag := hg_diag, cocycle := hg_coc }
  exact MO259966.GrauertRohrl.exists_holoCocycle_trivialization hnc hMal r A E
end FinalH2

end

theorem OMA.solution : type_of% @OMA.S_mo_259966.main :=
  OMA.R_mo_259966_R1.main mo_259966_r1_h1 mo_259966_r1_h2
