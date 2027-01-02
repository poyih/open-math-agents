import OMAStatements.S_mo_473763

-- Assembled & deduplicated from closed R1 tree of mo-473763 (PR lane)
-- Exact dedup: H1[2:1646]==H3[2:1646], 6 verbatim H3/H1 blocks (329 L), 42 H2/Shared decls

-- === R1 (reductions/mo-473763.R1.lean) ===
section OMAWrap_R1
noncomputable section

section

open scoped Manifold ContDiff Bundle Topology ENNReal Classical
open Metric Set Filter
namespace TaghaviUniverseAudit

/- Adapted from lefttosolve2/open-math-agents PR #24487 (Apache-2.0).
The proof uses a second-countable model space and the intrinsic Riemannian emetric. -/
private lemma small_of_countable {α : Type*} [Countable α] : Small.{0} α :=
  small_of_injective (Countable.exists_injective_nat α).choose_spec

private lemma small_of_secondCountable_t2 {α : Type*} [TopologicalSpace α] [T2Space α]
    [SecondCountableTopology α] : Small.{0} α := by
  let b := TopologicalSpace.countableBasis α
  have hb_cnt : b.Countable := TopologicalSpace.countable_countableBasis α
  have hb_basis : TopologicalSpace.IsTopologicalBasis b :=
    TopologicalSpace.isBasis_countableBasis α
  have : Countable b := hb_cnt.to_subtype
  have : Small.{0} b := small_of_countable
  let f : α → Set b := fun x => {u : b | x ∈ u.1}
  have hf : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hopen : IsOpen ({y}ᶜ : Set α) := isClosed_singleton.isOpen_compl
    obtain ⟨u, hub, hxu, huy⟩ := hb_basis.isOpen_iff.mp hopen x hne
    have hmem : (⟨u, hub⟩ : b) ∈ f x := hxu
    rw [hxy] at hmem
    exact huy hmem rfl
  exact small_of_injective hf

private lemma small_of_connected_locally_second_countable {H X : Type*}
    [TopologicalSpace H] [SecondCountableTopology H] [EMetricSpace X]
    [ConnectedSpace X] [ChartedSpace H X] :
    Small.{0} X := by
  let P (x : X) (r : ℝ) : Prop :=
    0 ≤ r ∧ r ≤ 1 ∧ SecondCountableTopology (Metric.eball x (ENNReal.ofReal r))
  let rad (x : X) : ℝ := sSup {r : ℝ | P x r}
  have hP_bdd (x : X) : BddAbove {r : ℝ | P x r} := ⟨1, fun r hr => hr.2.1⟩
  have hP_pos (x : X) : ∃ r₀ : ℝ, 0 < r₀ ∧ P x r₀ := by
    have hmem : (chartAt H x).source ∈ 𝓝 x :=
      chart_source_mem_nhds H x
    obtain ⟨ε, hε_pos, hε_sub⟩ := EMetric.mem_nhds_iff.mp hmem
    obtain ⟨r, -, hr_pos_e, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε_pos
    have hr_pos : 0 < r := ENNReal.ofReal_pos.mp hr_pos_e
    let r₀ : ℝ := min 1 r
    have hr₀_pos : 0 < r₀ := lt_min zero_lt_one hr_pos
    have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
    have hsub : Metric.eball x (ENNReal.ofReal r₀) ⊆
        (chartAt H x).source := by
      refine (Metric.eball_subset_eball ?_).trans hε_sub
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans hr_lt.le
    let f : Metric.eball x (ENNReal.ofReal r₀) → H :=
      fun y => chartAt H x y.1
    have hf_ind : Topology.IsInducing f := by
      have h1 : Topology.IsInducing
          (fun y : (chartAt H x).source =>
            chartAt H x y.1) :=
        ((chartAt H x).isOpenEmbedding_restrict).isInducing
      have h2 : Topology.IsInducing (Set.inclusion hsub) :=
        (Topology.IsEmbedding.inclusion hsub).isInducing
      exact h1.comp h2
    have hsc : SecondCountableTopology (Metric.eball x (ENNReal.ofReal r₀)) :=
      hf_ind.secondCountableTopology
    exact ⟨r₀, hr₀_pos, hr₀_pos.le, hr₀_le1, hsc⟩
  have hrad_pos (x : X) : 0 < rad x := by
    obtain ⟨r₀, hr₀_pos, hr₀P⟩ := hP_pos x
    exact hr₀_pos.trans_le (le_csSup (hP_bdd x) hr₀P)
  have hP_mono (x : X) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (hP2 : P x r₂) : P x r₁ := by
    refine ⟨h1, h12.trans hP2.2.1, ?_⟩
    have hsub : Metric.eball x (ENNReal.ofReal r₁) ⊆ Metric.eball x (ENNReal.ofReal r₂) :=
      Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal h12)
    have : SecondCountableTopology (Metric.eball x (ENNReal.ofReal r₂)) := hP2.2.2
    exact (Topology.IsEmbedding.inclusion hsub).isInducing.secondCountableTopology
  let B (x : X) : Set X := Metric.eball x (ENNReal.ofReal (rad x / 2))
  have hB_sc (x : X) : SecondCountableTopology (B x) := by
    have hlt : rad x / 2 < rad x := half_lt_self (hrad_pos x)
    obtain ⟨r₀, -, hr₀P⟩ := hP_pos x
    obtain ⟨r, hrP, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀P⟩ hlt
    exact (hP_mono x (by linarith [hrad_pos x]) hr_gt.le hrP).2.2
  have hB_dense (x : X) :
      ∃ D : Set X, D ⊆ B x ∧ D.Countable ∧
        ∀ W : Set X, IsOpen W → (W ∩ B x).Nonempty → (D ∩ W).Nonempty := by
    have : SecondCountableTopology (B x) := hB_sc x
    obtain ⟨t, ht_cnt, ht_dense⟩ := TopologicalSpace.exists_countable_dense (B x)
    refine ⟨Subtype.val '' t, Subtype.coe_image_subset _ _, ht_cnt.image _, ?_⟩
    intro W hW ⟨w, hwW, hwB⟩
    have hW_open : IsOpen (Subtype.val ⁻¹' W : Set (B x)) :=
      hW.preimage continuous_subtype_val
    obtain ⟨⟨z, hzB⟩, hzt, hzW⟩ :=
      ht_dense.exists_mem_open hW_open ⟨⟨w, hwB⟩, hwW⟩
    exact ⟨z, ⟨⟨z, hzB⟩, hzt, rfl⟩, hzW⟩
  choose D hD_sub hD_cnt hD_dense using hB_dense
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  let C : ℕ → Set X := Nat.rec {x₀} (fun _ s => s ∪ ⋃ x ∈ s, D x)
  have hC_cnt (k : ℕ) : (C k).Countable := by
    induction k with
    | zero => exact Set.countable_singleton x₀
    | succ k ih => exact ih.union (ih.biUnion fun x _ => hD_cnt x)
  let Cinf : Set X := ⋃ k : ℕ, C k
  have hCinf_cnt : Cinf.Countable := Set.countable_iUnion hC_cnt
  let U : Set X := ⋃ x ∈ Cinf, B x
  have hU_open : IsOpen U :=
    isOpen_biUnion fun x _ => Metric.isOpen_eball
  have hU_ne : U.Nonempty := by
    refine ⟨x₀, Set.mem_biUnion (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton x₀⟩) ?_⟩
    exact Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (half_pos (hrad_pos x₀)))
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    let W : Set X := Metric.eball y (ENNReal.ofReal (rad y / 4))
    have hW_open : IsOpen W := Metric.isOpen_eball
    have hyW : y ∈ W :=
      Metric.mem_eball_self (ENNReal.ofReal_pos.mpr (by linarith [hrad_pos y]))
    obtain ⟨u, huW, huU⟩ := mem_closure_iff.mp hy W hW_open hyW
    obtain ⟨x, hxCinf, huBx⟩ := Set.mem_iUnion₂.mp huU
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxCinf
    obtain ⟨z, hzDx, hzW⟩ := hD_dense x W hW_open ⟨u, huW, huBx⟩
    have hzCinf : z ∈ Cinf := by
      refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
      exact Set.mem_biUnion hxk hzDx
    have hzy : edist z y < ENNReal.ofReal (rad y / 4) := Metric.mem_eball.mp hzW
    have hlt34 : 3 * rad y / 4 < rad y := by linarith [hrad_pos y]
    obtain ⟨r₀, -, hr₀P⟩ := hP_pos y
    obtain ⟨r, hrP, hr_gt⟩ := exists_lt_of_lt_csSup ⟨r₀, hr₀P⟩ hlt34
    let r' : ℝ := r - rad y / 4
    have hr'_gt : rad y / 2 < r' := by dsimp [r']; linarith
    have hr'_pos : 0 < r' := by linarith [hrad_pos y]
    have hr'_le1 : r' ≤ 1 := by dsimp [r']; linarith [hrP.2.1, hrad_pos y]
    have hball_sub : Metric.eball z (ENNReal.ofReal r') ⊆ Metric.eball y (ENNReal.ofReal r) := by
      intro w hw
      have hwz : edist w z < ENNReal.ofReal r' := Metric.mem_eball.mp hw
      have htri : edist w y ≤ edist w z + edist z y := edist_triangle w z y
      have hsum : edist w z + edist z y < ENNReal.ofReal r' + ENNReal.ofReal (rad y / 4) :=
        ENNReal.add_lt_add hwz hzy
      have heq : ENNReal.ofReal r' + ENNReal.ofReal (rad y / 4) = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add hr'_pos.le (by linarith [hrad_pos y])]
        congr 1; dsimp [r']; ring
      rw [heq] at hsum
      exact lt_of_le_of_lt htri hsum
    have hPz : P z r' := by
      refine ⟨hr'_pos.le, hr'_le1, ?_⟩
      have : SecondCountableTopology (Metric.eball y (ENNReal.ofReal r)) := hrP.2.2
      exact (Topology.IsEmbedding.inclusion hball_sub).isInducing.secondCountableTopology
    have hrad_z : r' ≤ rad z := le_csSup (hP_bdd z) hPz
    have hyBz : y ∈ B z := by
      have h1 : edist y z < ENNReal.ofReal (rad y / 4) := by rwa [edist_comm]
      have h2 : ENNReal.ofReal (rad y / 4) < ENNReal.ofReal (rad z / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (half_pos (hrad_pos z))).mpr (by linarith)
      exact lt_trans h1 h2
    exact Set.mem_biUnion hzCinf hyBz
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  have : Countable Cinf := hCinf_cnt.to_subtype
  have hCinf_small : Small.{0} Cinf := small_of_countable
  have hB_small : ∀ x : X, x ∈ Cinf → Small.{0} (B x) := by
    intro x _
    have : SecondCountableTopology (B x) := hB_sc x
    exact small_of_secondCountable_t2
  have hU_small : Small.{0} U :=
    @small_biUnion.{0} _ _ Cinf hCinf_small (fun x _ => B x) hB_small
  rw [hU_univ] at hU_small
  exact small_of_surjective (f := fun x : (Set.univ : Set X) => x.1)
    (fun x => ⟨⟨x, Set.mem_univ x⟩, rfl⟩)


theorem small_of_connected_riemannian_manifold
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [ConnectedSpace M]
    [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    Small.{0} E ∧ Small.{0} H ∧ Small.{0} M := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  letI : SecondCountableTopology E := e.toHomeomorph.isInducing.secondCountableTopology
  letI : SecondCountableTopology H := I.toHomeomorph.isInducing.secondCountableTopology
  letI : LocallyCompactSpace E := e.toHomeomorph.locallyCompactSpace_iff.mpr inferInstance
  letI : LocallyCompactSpace H := I.locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    obtain ⟨g, hg, hinner⟩ :=
      (inferInstance : IsContMDiffRiemannianBundle I ∞ E
        (fun x : M => TangentSpace I x)).exists_contMDiff
    exact ⟨g, hg.continuous, hinner⟩
  have hConnected : ConnectedSpace M := inferInstance
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  letI : ConnectedSpace M := hConnected
  refine ⟨small_of_injective e.injective, ?_, ?_⟩
  · exact small_of_injective (e.injective.comp I.toHomeomorph.injective)
  · exact small_of_connected_locally_second_countable (H := H)

end TaghaviUniverseAudit

end

section

open scoped Manifold ContDiff Topology
open Set Filter

namespace TaghaviTransport

/-- Transfer a boundaryless atlas along homeomorphisms of its base and its model.
Both coordinate identities hold on the entire types, including off the chart domains. -/
theorem exists_transported_atlas
    {E W H N N0 : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [TopologicalSpace N0] (L : E ≃L[ℝ] W) (b : N0 ≃ₜ N) :
    ∃ cs : ChartedSpace W N0, letI := cs
      IsManifold (𝓘(ℝ, W)) ∞ N0 ∧
      (∀ x y : N0, extChartAt (𝓘(ℝ, W)) x y = L (extChartAt I (b x) (b y))) ∧
      (∀ (x : N0) (v : W), (extChartAt (𝓘(ℝ, W)) x).symm v =
        b.symm ((extChartAt I (b x)).symm (L.symm v))) ∧
      (∀ x y : N0, y ∈ (extChartAt (𝓘(ℝ, W)) x).source ↔
        b y ∈ (extChartAt I (b x)).source) := by
  let m := I.toHomeomorph.trans L.toHomeomorph
  let T (c : OpenPartialHomeomorph N H) : OpenPartialHomeomorph N0 W :=
    (b.toOpenPartialHomeomorph.trans c).trans m.toOpenPartialHomeomorph
  let cs : ChartedSpace W N0 :=
    { atlas := T '' atlas H N
      chartAt := fun x => T (chartAt H (b x))
      mem_chart_source := fun x => by simp [T]
      chart_mem_atlas := fun x => ⟨_, chart_mem_atlas H (b x), rfl⟩ }
  refine ⟨cs, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  case refine_2 =>
    intro x y
    rw [extChartAt_source, extChartAt_source]
    change y ∈ (T (chartAt H (b x))).source ↔ b y ∈ (chartAt H (b x)).source
    simp [T]
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, preimage_id, range_id, inter_univ]
  have h := ((contDiffGroupoid ∞ I).compatible hc hd).1
  change ContDiffOn ℝ ∞ (I ∘ (c.symm.trans d) ∘ I.symm)
    (I.symm ⁻¹' (c.symm.trans d).source ∩ range I) at h
  have maps : MapsTo L.symm ((T c).symm.trans (T d)).source
      (I.symm ⁻¹' (c.symm.trans d).source ∩ range I) := by
    intro w hw
    refine ⟨?_, I.range_eq_univ.symm ▸ mem_univ _⟩
    simpa [T, m, ModelWithCorners.toHomeomorph] using hw
  refine (L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn maps)).congr ?_
  intro w _
  simp [T, m, ModelWithCorners.toHomeomorph, Function.comp_def]

/-- A fixed linear coordinate formula determines smoothness and the full tangent map. -/
theorem regular_of_linear_chart_formula
    {E E' H H' M M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] (J : ModelWithCorners ℝ E' H')
    [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H' M']
    (f : M → M') (hf : Continuous f) (P : E →L[ℝ] E')
    (h : ∀ x y, extChartAt J (f x) (f y) = P (extChartAt I x y)) :
    ContMDiff I J ∞ f ∧ ∀ x, mfderiv I J f x = P := by
  have eq_near (x : M) : writtenInExtChartAt I J x f =ᶠ[𝓝 (extChartAt I x x)] P := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) x] with z hz
    change extChartAt J (f x) (f ((extChartAt I x).symm z)) = P z
    rw [h, (extChartAt I x).right_inv hz]
  have hs : ContMDiff I J ∞ f := by
    intro x
    exact contMDiffAt_iff.mpr ⟨hf.continuousAt,
      (P.contDiff.contDiffAt.congr_of_eventuallyEq (eq_near x)).contDiffWithinAt⟩
  refine ⟨hs, fun x => ?_⟩
  have hd := (hs x).mdifferentiableAt (by simp)
  simp only [mfderiv, hd, ↓reduceIte, I.range_eq_univ, fderivWithin_univ]
  rw [(eq_near x).fderiv_eq, P.fderiv]

end TaghaviTransport

end

section

open Bundle FiberBundle Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Bundle Topology

namespace TaghaviMetricTransport

variable {E W H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ W K}
  [IsManifold I ∞ M] [IsManifold J ∞ N]

set_option synthInstance.maxHeartbeats 80000 in
/-- Comparison of the inner products in transported tangent coordinates. -/
theorem exists_transported_metric
    (e : N ≃ₜ M) (L : W ≃L[ℝ] E)
    (he : ContMDiff J I ∞ e)
    (hsource : ∀ a x : N, x ∈ (extChartAt J a).source ↔ e x ∈ (extChartAt I (e a)).source)
    (htriv : ∀ a x : N, x ∈ (extChartAt J a).source → ∀ u : W,
      L ((trivializationAt W (TangentSpace J) a).symmL ℝ x u) =
      (trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e x) (L u))
    [g : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hSmooth : IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    ∃ r : RiemannianBundle (fun x : N => TangentSpace J x),
      letI := r
      IsContMDiffRiemannianBundle J ∞ W (fun x : N => TangentSpace J x) ∧
        ∀ (x : N) (u v : TangentSpace J x),
          inner ℝ u v = g.g.inner (e x) (L u) (L v) := by
  let B : (E →L[ℝ] E →L[ℝ] ℝ) ≃L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    L.symm.arrowCongr (L.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  have hB (A : E →L[ℝ] E →L[ℝ] ℝ) (u v : W) : B A u v = A (L u) (L v) := by
    simp [B]
  obtain ⟨gX, hgX, hInner⟩ := hSmooth.exists_contMDiff
  let gN (x : N) : TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ :=
    B (gX (e x))
  have hSmoothN : ContMDiff J (J.prod 𝓘(ℝ, W →L[ℝ] W →L[ℝ] ℝ)) ∞
      (fun x : N => TotalSpace.mk' (W →L[ℝ] W →L[ℝ] ℝ) x (gN x)) := by
    intro a
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    have hgChart := ((contMDiffAt_hom_bundle _).mp (hgX (e a))).2
    let pre : (E →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ) :=
      L.toContinuousLinearMap.precomp ℝ
    have hPre : ContMDiffAt J 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] (W →L[ℝ] ℝ)) ∞
        (fun _ : N => pre) a := contMDiffAt_const
    have hL : ContMDiffAt J 𝓘(ℝ, W →L[ℝ] E) ∞
        (fun _ : N => L.toContinuousLinearMap) a := contMDiffAt_const
    have hcomp := hPre.clm_comp ((hgChart.comp a (he a)).clm_comp hL)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [chart_source_mem_nhds K a] with x hx
    have hx' : e x ∈ (chartAt H (e a)).source := by
      simpa only [extChartAt_source] using
        (hsource a x).mp (by simpa only [extChartAt_source] using hx)
    have hN : x ∈ (trivializationAt W (TangentSpace J) a).baseSet := hx
    have hM : e x ∈ (trivializationAt E (TangentSpace I) (e a)).baseSet := hx'
    symm
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun p : M => TangentSpace I p →L[ℝ] ℝ) (e a) (e x) (e a) (e x) (gX (e x)) (L u) (L v) =
        inCoordinates W (TangentSpace J) (W →L[ℝ] ℝ)
          (fun p : N => TangentSpace J p →L[ℝ] ℝ) a x a x (gN x) u v
    rw [inCoordinates_apply_eq₂ hM hM (by simp), inCoordinates_apply_eq₂ hN hN (by simp)]
    simp
    have hu := htriv a x (by simpa only [extChartAt_source] using hx) u
    have hv := htriv a x (by simpa only [extChartAt_source] using hx) v
    have hh := (congrArg₂ (fun s t : E => gX (e x) s t) hu.symm hv.symm).trans
      (hB (gX (e x))
        ((trivializationAt W (TangentSpace J) a).symmL ℝ x u)
        ((trivializationAt W (TangentSpace J) a).symmL ℝ x v)).symm
    simpa only [gN, Trivialization.symmL_apply (R := ℝ) _ hN,
      Trivialization.symmL_apply (R := ℝ) _ hM] using! hh
  have hpair (x : N) (u v : TangentSpace J x) :
      gN x u v = g.g.inner (e x) (L u) (L v) :=
    (hB _ _ _).trans (hInner (e x) (L u) (L v)).symm
  let m : ContMDiffRiemannianMetric J ∞ W (fun x : N => TangentSpace J x) :=
    { inner := gN
      symm := fun x u v => (hpair x u v).trans ((g.g.symm (e x) (L u) (L v)).trans (hpair x v u).symm)
      pos := fun x u hu => (hpair x u u).symm ▸ g.g.pos (e x) (L u) (by
        intro heq
        apply hu
        exact L.injective (heq.trans (L.map_zero).symm))
      isVonNBounded := by
        intro x
        have hOld := g.g.isVonNBounded (e x)
        change Bornology.IsVonNBounded ℝ {v : E | g.g.inner (e x) v v < 1} at hOld
        change Bornology.IsVonNBounded ℝ {v : W | gN x v v < 1}
        rw [NormedSpace.isVonNBounded_iff] at hOld ⊢
        convert L.antilipschitz.isBounded_preimage hOld using 1
        ext u
        change gN x u u < 1 ↔ g.g.inner (e x) (L u) (L u) < 1
        exact Iff.of_eq (congrArg (fun r : ℝ => r < 1)
          (hpair x (show TangentSpace J x from u) (show TangentSpace J x from u)))
      contMDiff := hSmoothN }
  let r : RiemannianBundle (fun x : N => TangentSpace J x) := ⟨m.toRiemannianMetric⟩
  let _ := r
  refine ⟨r, ?_, ?_⟩
  · exact ⟨gN, hSmoothN, fun _ _ _ => rfl⟩
  · intro x u v
    exact (hB _ _ _).trans (hInner (e x) (L u) (L v)).symm

end TaghaviMetricTransport

end

section

open _root_ renaming TangentSpace → Tan
open _root_ renaming NormedAddCommGroup → NormedAdd
open _root_ renaming NormedSpace → NSpace
open _root_ renaming ModelWithCorners → CornerModel
open _root_ renaming T2Space → Hausdorff
open _root_ renaming TopologicalSpace → TopSpace
open _root_ renaming FiniteDimensional → FinDim
open _root_ renaming IsContMDiffRiemannianBundle → SmoothMetric
open _root_ renaming Bundle.RiemannianBundle → MetricBundle
open _root_ renaming EuclideanSpace → Euclidean
open _root_ renaming MDifferentiableAt → MfDiffAt
open _root_ renaming HasFDerivAt → HasFDeriv
open _root_ renaming DifferentiableAt → DiffAt
open _root_ renaming ContinuousAt → ContAt
open _root_ renaming Module.finrank → finRank
open _root_ renaming ContinuousLinearMap.id → clId
open _root_ renaming ContinuousLinearMap.ext → clExt
open _root_ renaming ContinuousMap.const → cConst
open _root_ renaming FiniteDimensional.complete → finComplete
open _root_ renaming Ring.inverse → ringInv
open _root_ renaming Filter.Eventually.of_forall → always
open _root_ renaming Function.comp_apply → compApply

namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
variable [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem mdifferentiableAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    MDiffAt (fun p => inner ℝ (X p) (Y p)) q := by
  exact @MDifferentiableAt.inner_bundle
    E _ _ H _ I M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem koszul_tensorial_right {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun Z => koszul I X Y Z q) q where
  smul {f Z} hf hZ := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    simp only [koszul, Pi.smul_apply', real_inner_smul_right, real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hYZ, mvfderiv_fun_mul hf hZX,
      mlieBracket_smul_right hf hZ, mlieBracket_smul_left hf hZ]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Z q) (X q)]
    ring
  add {Z W} hZ hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hYZ : MDiffAt (fun p => inner ℝ (Y p) (Z p)) q := mdifferentiableAt_inner_vector I hY hZ
    have hYW : MDiffAt (fun p => inner ℝ (Y p) (W p)) q := mdifferentiableAt_inner_vector I hY hW
    have hZX : MDiffAt (fun p => inner ℝ (Z p) (X p)) q := mdifferentiableAt_inner_vector I hZ hX
    have hWX : MDiffAt (fun p => inner ℝ (W p) (X p)) q := mdifferentiableAt_inner_vector I hW hX
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hYZ hYW, mvfderiv_fun_add hZX hWX,
      mlieBracket_add_right hZ hW, mlieBracket_add_left hZ hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem inner_connection_eq_koszul {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    inner ℝ (connection I X Y q) (Z q) = koszul I X Y Z q := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  let b := stdOrthonormalBasis ℝ (Tan I q)
  let K := TensorialAt.mkHom (fun Z => koszul I X Y Z q) q (koszul_tensorial_right I hX hY)
  calc
    inner ℝ (connection I X Y q) (Z q) =
        ∑ i, K (b i) * inner ℝ (b i) (Z q) := by
          change inner ℝ (∑ i, K (b i) • b i) (Z q) = _
          simp only [sum_inner, real_inner_smul_left]
    _ = K (∑ i, inner ℝ (b i) (Z q) • b i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = K (Z q) := by rw [b.sum_repr']
    _ = koszul I X Y Z q := TensorialAt.mkHom_apply _ hZ
theorem koszul_add_swap_right (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q + koszul I X Z Y q =
      mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  ring
theorem koszul_sub_swap_left (X Y Z : Vector I M) (q : M) :
    koszul I X Y Z q - koszul I Y X Z q =
      inner ℝ (mlieBracket I X Y q) (Z q) := by
  have hZY : (fun p => inner ℝ (Z p) (Y p)) = (fun p => inner ℝ (Y p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hZX : (fun p => inner ℝ (Z p) (X p)) = (fun p => inner ℝ (X p) (Z p)) :=
    funext fun p => real_inner_comm _ _
  have hYX : (fun p => inner ℝ (Y p) (X p)) = (fun p => inner ℝ (X p) (Y p)) :=
    funext fun p => real_inner_comm _ _
  simp only [koszul, hZY, hZX, hYX]
  rw [mlieBracket_swap_apply (V := Y) (W := X),
    mlieBracket_swap_apply (V := Z) (W := X),
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [inner_neg_right]
  rw [real_inner_comm (mlieBracket I X Y q) (Z q)]
  ring
theorem connection_metric_compatible {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    mvfderiv I (fun p => inner ℝ (Y p) (Z p)) q (X q) =
      inner ℝ (connection I X Y q) (Z q) +
      inner ℝ (Y q) (connection I X Z q) := by
  rw [real_inner_comm (connection I X Z q) (Y q),
    inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hX hZ hY]
  exact (koszul_add_swap_right I X Y Z q).symm
theorem connection_torsion_free {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X Y q - connection I Y X q = mlieBracket I X Y q := by
  apply ext_inner_right ℝ
  intro z
  let Z := extend E z
  have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
  have hz : Z q = z := extend_apply_self E z
  rw [← hz, inner_sub_left, inner_connection_eq_koszul I hX hY hZ,
    inner_connection_eq_koszul I hY hX hZ]
  exact koszul_sub_swap_left I X Y Z q
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_tensorial_left {Y Z : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) (hZ : MDiffAt (T% Z) q) :
    TensorialAt I E (fun X => koszul I X Y Z q) q where
  smul {f X} hf hX := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hXY := mdifferentiableAt_inner_vector I hX hY
    simp only [koszul, Pi.smul_apply', real_inner_smul_right,
      real_inner_smul_left, smul_eq_mul]
    rw [mvfderiv_fun_mul hf hZX, mvfderiv_fun_mul hf hXY,
      mlieBracket_smul_left hf hX, mlieBracket_smul_right hf hX]
    simp only [map_smul, add_apply, smul_apply, inner_add_right,
      real_inner_smul_right, smul_eq_mul]
    rw [real_inner_comm (Y q) (X q)]
    ring
  add {X W} hX hW := by
    letI : CompleteSpace E := finComplete ℝ E
    have hZX := mdifferentiableAt_inner_vector I hZ hX
    have hZW := mdifferentiableAt_inner_vector I hZ hW
    have hXY := mdifferentiableAt_inner_vector I hX hY
    have hWY := mdifferentiableAt_inner_vector I hW hY
    simp only [koszul, Pi.add_apply, inner_add_right, inner_add_left]
    rw [mvfderiv_fun_add hZX hZW, mvfderiv_fun_add hXY hWY,
      mlieBracket_add_left hX hW, mlieBracket_add_right hX hW]
    simp only [map_add, add_apply, inner_add_right]
    ring
theorem connection_tensorial_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) :
    TensorialAt I E (fun X => connection I X Y q) q where
  smul {f X} hf hX := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, real_inner_smul_left,
      inner_connection_eq_koszul I (hf.smul_section hX) hY hZ,
      inner_connection_eq_koszul I hX hY hZ]
    exact (koszul_tensorial_left I hY hZ).smul hf hX
  add {X W} hX hW := by
    apply ext_inner_right ℝ
    intro z
    let Z : Vector I M := extend E z
    have hZ : MDiffAt (T% Z) q := mdifferentiableAt_extend I E z
    have hz : Z q = z := extend_apply_self E z
    rw [← hz, inner_add_left,
      inner_connection_eq_koszul I (mdifferentiableAt_add_section hX hW) hY hZ,
      inner_connection_eq_koszul I hX hY hZ,
      inner_connection_eq_koszul I hW hY hZ]
    exact (koszul_tensorial_left I hY hZ).add hX hW
theorem connection_congr_left {X X' Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hX' : MDiffAt (T% X') q)
    (hY : MDiffAt (T% Y) q) (h : X q = X' q) :
    connection I X Y q = connection I X' Y q :=
  (connection_tensorial_left I hY).pointwise hX hX' h
theorem connection_add_right {X Y Z : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    connection I X (Y + Z) q = connection I X Y q + connection I X Z q := by
  have hYZ := mdifferentiableAt_add_section hY hZ
  have h1 := connection_torsion_free I hX hYZ
  have h2 := connection_torsion_free I hX hY
  have h3 := connection_torsion_free I hX hZ
  have h4 := (connection_tensorial_left I hX).add hY hZ
  have h5 := mlieBracket_add_right (V := X) hY hZ
  rw [h4, h5] at h1
  rw [← h2, ← h3] at h1
  have h : connection I X (Y + Z) q - (connection I Y X q + connection I Z X q) =
      (connection I X Y q + connection I X Z q) -
        (connection I Y X q + connection I Z X q) := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_smul_right {X Y : Vector I M} {q : M} {f : M → ℝ}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q)
    (hf : MDiffAt f q) :
    connection I X (f • Y) q =
      f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q := by
  letI : CompleteSpace E := finComplete ℝ E
  have h1 := connection_torsion_free I hX (hf.smul_section hY)
  have h2 := connection_torsion_free I hX hY
  have h3 := (connection_tensorial_left I hX).smul hf hY
  have h4 := mlieBracket_smul_right (V := X) hf hY
  rw [h3, h4] at h1
  rw [← h2, smul_sub] at h1
  have h : connection I X (f • Y) q - f q • connection I Y X q =
      (f q • connection I X Y q + (mvfderiv I f q (X q)) • Y q) -
        f q • connection I Y X q := by
    rw [h1]
    abel
  exact sub_left_inj.mp h
theorem connection_zero_left {Y : Vector I M} {q : M}
    (hY : MDiffAt (T% Y) q) : connection I 0 Y q = 0 :=
  (connection_tensorial_left I hY).zero
theorem connection_neg_left {X Y : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (-X) Y q = -connection I X Y q := by
  have he : (fun _ : M => (-1 : ℝ)) • X = -X := by ext x; simp
  have h := (connection_tensorial_left I hY).smul
    (f := fun _ : M => (-1 : ℝ)) mdifferentiableAt_const hX
  simpa only [he, neg_one_smul] using h
theorem connection_zero_right {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q) : connection I X 0 q = 0 := by
  have h := connection_torsion_free I hX (mdifferentiableAt_zeroSection ..)
  change connection I X 0 q - connection I 0 X q = mlieBracket I X 0 q at h
  simpa only [connection_zero_left I hX, mlieBracket_zero_right, Pi.zero_apply,
    sub_zero] using h
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_inner_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (fun p => inner ℝ (X p) (Y p)) q := by
  exact @ContMDiffAt.inner_bundle
    E _ _ H _ I ∞ M _ _ E _ _ (fun x : M => Tan I x) _
    (fun x => inferInstance) (fun x => inferInstance) _ _
    E _ _ H _ I M _ _ _ (fun x : M => x) X Y q hX hY
theorem contMDiffAt_mvfderiv_apply_vector {f : M → ℝ} {X : Vector I M} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q) :
    CMDiffAt ∞ (fun p => mvfderiv I f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem contMDiffAt_koszul {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (fun p => koszul I X Y Z p) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hYZ := contMDiffAt_inner_vector I hY hZ
  have hZX := contMDiffAt_inner_vector I hZ hX
  have hXY := contMDiffAt_inner_vector I hX hY
  have hXZ := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hZ (by simp)
  have hYX := hY.mlieBracket_vectorField (m := ⊤) (n := ⊤) hX (by simp)
  have hZY := hZ.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hnum := (((((contMDiffAt_mvfderiv_apply_vector I hYZ hX).add
    (contMDiffAt_mvfderiv_apply_vector I hZX hY)).sub
    (contMDiffAt_mvfderiv_apply_vector I hXY hZ)).sub
    (contMDiffAt_inner_vector I hY hXZ)).sub
    (contMDiffAt_inner_vector I hZ hYX)).add
    (contMDiffAt_inner_vector I hX hZY)
  convert! hnum.div₀ (contMDiffAt_const (c := (2 : ℝ))) (by norm_num) using 1
end OMA.S_mo_473763.Type0Ricci
namespace OMA.Type0GramRegularity
open scoped BigOperators Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  {I : CornerModel ℝ E H} [TopSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {q : M} {n : ℕ∞ω}
theorem contMDiffAt_det {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) :
    CMDiffAt n (fun p => (A p).det) q := by
  simp only [Matrix.det_apply']
  exact ContMDiffAt.sum fun σ _ =>
    contMDiffAt_const.mul (ContMDiffAt.prod fun i _ => hA (σ i) i)
theorem contMDiffAt_adjugate {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q) (i j : ι) :
    CMDiffAt n (fun p => (A p).adjugate i j) q := by
  simp only [Matrix.adjugate_apply]
  apply contMDiffAt_det
  intro k l
  by_cases hk : k = j
  · subst k
    simpa using (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : ι → ℝ) l)
      (I := I) (n := n))
  · simpa [Matrix.updateRow_apply, hk] using hA k l
theorem contMDiffAt_inverse {A : M → Matrix ι ι ℝ}
    (hA : ∀ i j, CMDiffAt n (fun p => A p i j) q)
    (hdet : (A q).det ≠ 0) (i j : ι) :
    CMDiffAt n (fun p => (A p)⁻¹ i j) q := by
  convert! ((contMDiffAt_det hA).inv₀ hdet).mul (contMDiffAt_adjugate hA i j) using 1
  ext p
  simp [Matrix.inv_def, Ring.inverse_eq_inv]
theorem gram_inv_mul_pairings {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
    (b : Module.Basis ι ℝ V) (v : V) :
    (Matrix.gram ℝ b)⁻¹ *ᵥ (fun i => inner ℝ v (b i)) = b.repr v := by
  have hdet : (Matrix.gram ℝ b).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr b.linearIndependent
  have hp : (fun i => inner ℝ v (b i)) = Matrix.gram ℝ b *ᵥ (b.repr v) := by
    funext i
    conv_lhs => rw [← b.sum_repr v]
    simp only [sum_inner, real_inner_smul_left, Matrix.mulVec, dotProduct, Matrix.gram_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (b i) (b j), mul_comm]
  rw [hp, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec]
end OMA.Type0GramRegularity
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_contMDiffAt {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (connection I X Y)) q := by
  classical
  let e := trivializationAt E (Tan I : M → Type _) q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := e.localFrame b
  let G := fun p : M => Matrix.gram ℝ (fun i => S i p)
  let K := fun p : M => fun i => koszul I X Y (S i) p
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hS : ∀ j, CMDiffAt ∞ (T% (S j)) q := fun j =>
    contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hq
  have hG : ∀ i j, CMDiffAt ∞ (fun p => G p i j) q := fun i j =>
    contMDiffAt_inner_vector I (hS i) (hS j)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q := fun j =>
    contMDiffAt_koszul I hX hY (hS j)
  have hframe (p : M) (hp : p ∈ e.baseSet) :
      (fun i => S i p) = (e.basisAt b hp) := by
    funext i
    exact e.localFrame_apply_of_mem_baseSet b hp
  have hdet : (G q).det ≠ 0 := by
    change (Matrix.gram ℝ (fun i => S i q)).det ≠ 0
    rw [hframe q hq]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (e.basisAt b hq).linearIndependent
  have hsol : ∀ i, CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    intro i
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (Type0GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  have hXnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hX.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hYnear : ∀ᶠ p in 𝓝 q, MDiffAt (T% Y) p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hY.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  apply (contMDiffAt_iff_localFrameCoeff (I := I) (e := e) b hq).mpr
  intro i
  apply (hsol i).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hq, hXnear, hYnear] with p hp hXp hYp
  change e.localFrameCoeff I b i p (connection I X Y p) = ((G p)⁻¹ *ᵥ K p) i
  rw [e.localFrameCoeff_apply_of_mem_baseSet b hp]
  have hpair : K p = fun j => inner ℝ (connection I X Y p) ((e.basisAt b hp) j) := by
    funext j
    rw [← e.localFrame_apply_of_mem_baseSet b hp]
    exact (inner_connection_eq_koszul I hXp hYp
      ((contMDiffAt_localFrame_of_mem (I := I) ∞ e b j hp).mdifferentiableAt (by simp))).symm
  change _ = ((Matrix.gram ℝ (fun j => S j p))⁻¹ *ᵥ K p) i
  rw [hframe p hp, hpair, Type0GramRegularity.gram_inv_mul_pairings]
theorem curvature_contMDiffAt {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    CMDiffAt ∞ (T% (curvature I X Y Z)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hXY := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  exact ((connection_contMDiffAt I hX (connection_contMDiffAt I hY hZ)).sub_section
    (connection_contMDiffAt I hY (connection_contMDiffAt I hX hZ))).sub_section
    (connection_contMDiffAt I hXY hZ)
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem contMDiffAt_mlieBracket_vector {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    CMDiffAt ∞ (T% (mlieBracket I X Y)) q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
theorem eventually_mdiffAt_vector {X : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) :
    ∀ᶠ p in 𝓝 q, MDiffAt (T% X) p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hX.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mdiffAt_scalar {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) : ∀ᶠ p in 𝓝 q, MDiffAt f p := by
  have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
    (hf.of_le (by simp))
  exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
theorem eventually_mlieBracket_smul_right {X Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (f • Z) =ᶠ[𝓝 q]
      ((fun p => mvfderiv I f p (X p)) • Z + f • mlieBracket I X Z) := by
  letI : CompleteSpace E := finComplete ℝ E
  filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hZ]
    with p hfp hZp
  exact mlieBracket_smul_right hfp hZp
theorem mlieBracket_nested_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y (f • Z)) q =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q) • Z q
      + mvfderiv I f q (Y q) • mlieBracket I X Z q
      + mvfderiv I f q (X q) • mlieBracket I Y Z q
      + f q • mlieBracket I X (mlieBracket I Y Z) q := by
  letI : CompleteSpace E := finComplete ℝ E
  have hDY := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hYZ := contMDiffAt_mlieBracket_vector I hY hZ
  have he := eventually_mlieBracket_smul_right (X := Y) I hf hZ
  rw [EventuallyEq.rfl.mlieBracket_vectorField_eq he,
    mlieBracket_add_right
      ((hDY.smul_section hZ).mdifferentiableAt (by simp))
      ((hf.smul_section hYZ).mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hDY.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hYZ.mdifferentiableAt (by simp))]
  abel
theorem mvfderiv_mlieBracket_smul {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    (mvfderiv I f q (mlieBracket I X Y q)) • Z q =
      (mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
       - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q)) • Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  haveI : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hJac := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) ((hf.smul_section hZ).of_le h2)
  have hJacZ := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  rw [mlieBracket_nested_smul I hf hY hZ,
    mlieBracket_nested_smul I hf hX hZ,
    mlieBracket_smul_right (hf.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
      at hJac
  rw [hJacZ, smul_add] at hJac
  rw [sub_smul]
  linear_combination (norm := abel) -hJac
theorem mvfderiv_mlieBracket {X Y : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) :
    mvfderiv I f q (mlieBracket I X Y q) =
      mvfderiv I (fun p => mvfderiv I f p (Y p)) q (X q)
      - mvfderiv I (fun p => mvfderiv I f p (X p)) q (Y q) := by
  by_cases h : Subsingleton (Tan I q)
  · letI := h
    simp only [Subsingleton.elim (mlieBracket I X Y q) 0,
      Subsingleton.elim (X q) 0, Subsingleton.elim (Y q) 0, map_zero, sub_self]
  · haveI : Nontrivial (Tan I q) := not_subsingleton_iff_nontrivial.mp h
    obtain ⟨v, hv⟩ := exists_ne (0 : Tan I q)
    have he := mvfderiv_mlieBracket_smul I hf hX hY
      (FiberBundle.contMDiffAt_extend I E (k := ∞) v)
    rw [FiberBundle.extend_apply_self] at he
    exact (smul_left_injective ℝ hv) he
theorem mvfderiv_eq_of_eventuallyEq {f g : M → ℝ} {q : M}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv I f q = mvfderiv I g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mvfderiv_inner {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q (X q) =
      inner ℝ (connection I X (connection I Y Z) q) (W q)
      + inner ℝ (connection I Y Z q) (connection I X W q)
      + inner ℝ (connection I X Z q) (connection I Y W q)
      + inner ℝ (Z q) (connection I X (connection I Y W) q) := by
  have hYZ := connection_contMDiffAt I hY hZ
  have hYW := connection_contMDiffAt I hY hW
  have hpair₁ := (contMDiffAt_inner_vector I hYZ hW).mdifferentiableAt (by simp)
  have hpair₂ := (contMDiffAt_inner_vector I hZ hYW).mdifferentiableAt (by simp)
  have he : (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (connection I Y Z p) (W p) + inner ℝ (Z p) (connection I Y W p)) := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hYp hZp hWp
    exact connection_metric_compatible I hYp hZp hWp
  have heq : mvfderiv I (fun p => mvfderiv I (fun r => inner ℝ (Z r) (W r)) p (Y p)) q =
      mvfderiv I (fun p => inner ℝ (connection I Y Z p) (W p) +
        inner ℝ (Z p) (connection I Y W p)) q := by
    exact mvfderiv_eq_of_eventuallyEq I he
  rw [heq, mvfderiv_fun_add hpair₁ hpair₂, add_apply,
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hYZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    connection_metric_compatible I (hX.mdifferentiableAt (by simp))
      (hZ.mdifferentiableAt (by simp)) (hYW.mdifferentiableAt (by simp))]
  ring
theorem curvature_inner_skew_last {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    inner ℝ (curvature I X Y Z q) (W q) =
      -inner ℝ (Z q) (curvature I X Y W q) := by
  have hXY := contMDiffAt_mlieBracket_vector I hX hY
  have hcomm := mvfderiv_mlieBracket I (contMDiffAt_inner_vector I hZ hW) hX hY
  rw [connection_metric_compatible I (hXY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)),
    mvfderiv_mvfderiv_inner I hX hY hZ hW,
    mvfderiv_mvfderiv_inner I hY hX hZ hW] at hcomm
  simp only [curvature, inner_sub_left, inner_sub_right]
  linear_combination -hcomm
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem koszul_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    koszul I X Y Z q = koszul I X' Y' Z' q := by
  have hYZ : (fun p => inner ℝ (Y p) (Z p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Y' p) (Z' p)) := by
    filter_upwards [hY, hZ] with p hp hq
    rw [hp, hq]
  have hZX : (fun p => inner ℝ (Z p) (X p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (Z' p) (X' p)) := by
    filter_upwards [hZ, hX] with p hp hq
    rw [hp, hq]
  have hXY : (fun p => inner ℝ (X p) (Y p)) =ᶠ[𝓝 q]
      (fun p => inner ℝ (X' p) (Y' p)) := by
    filter_upwards [hX, hY] with p hp hq
    rw [hp, hq]
  simp only [koszul, mvfderiv, hYZ.mfderiv_eq, hZX.mfderiv_eq, hXY.mfderiv_eq,
    hX.self_of_nhds, hY.self_of_nhds, hZ.self_of_nhds,
    hX.mlieBracket_vectorField_eq hZ, hY.mlieBracket_vectorField_eq hX,
    hZ.mlieBracket_vectorField_eq hY]
  rfl
theorem connection_congr_of_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y q = connection I X' Y' q := by
  unfold connection
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact koszul_congr_of_eventuallyEq I hX hY (Filter.EventuallyEq.refl _ _)
theorem connection_eventuallyEq {X X' Y Y' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') :
    connection I X Y =ᶠ[𝓝 q] connection I X' Y' := by
  filter_upwards [hX.eventuallyEq_nhds, hY.eventuallyEq_nhds] with p hp hq
  exact connection_congr_of_eventuallyEq I hp hq
theorem curvature_congr_of_eventuallyEq
    {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : X =ᶠ[𝓝 q] X') (hY : Y =ᶠ[𝓝 q] Y') (hZ : Z =ᶠ[𝓝 q] Z') :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  simp only [curvature,
    connection_congr_of_eventuallyEq I hX (connection_eventuallyEq I hY hZ),
    connection_congr_of_eventuallyEq I hY (connection_eventuallyEq I hX hZ),
    connection_congr_of_eventuallyEq I (hX.mlieBracket_vectorField hY) hZ]
theorem curvature_skew_left {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : MDiffAt (T% Z) q) :
    curvature I X Y Z q = -curvature I Y X Z q := by
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  have hb := hX.mlieBracket_vectorField (m := ⊤) (n := ⊤) hY (by simp)
  have hswap : mlieBracket I Y X = -mlieBracket I X Y := mlieBracket_swap
  unfold curvature
  rw [hswap, connection_neg_left I (hb.mdifferentiableAt (by simp)) hZ]
  abel
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_const_smul_left {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I (a • X) Y q = a • connection I X Y q :=
  (connection_tensorial_left I hY).smul (f := fun _ => a) mdifferentiableAt_const hX
theorem connection_const_smul_right {X Y : Vector I M} {q : M} (a : ℝ)
    (hX : MDiffAt (T% X) q) (hY : MDiffAt (T% Y) q) :
    connection I X (a • Y) q = a • connection I X Y q := by
  have he : ((fun _ : M => a) • Y : Vector I M) = a • Y := by ext x; rfl
  simpa only [he, mvfderiv_const, zero_apply, zero_smul, add_zero] using
    (connection_smul_right I hX hY (f := fun _ => a) mdifferentiableAt_const)
theorem curvature_add_first {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I (X + W) Y Z q = curvature I X Y Z q + curvature I W Y Z q := by
  have hC : connection I (X + W) Z =ᶠ[𝓝 q] connection I X Z + connection I W Z := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW,
      eventually_mdiffAt_vector I hZ] with p hpX hpW hpZ
    exact (connection_tensorial_left I hpZ).add hpX hpW
  have hB : mlieBracket I (X + W) Y =ᶠ[𝓝 q] mlieBracket I X Y + mlieBracket I W Y := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hW] with p hpX hpW
    exact mlieBracket_add_left hpX hpW
  have hbX := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hbW := (contMDiffAt_mlieBracket_vector I hW hY).mdifferentiableAt (by simp)
  have hcX := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcW := (connection_contMDiffAt I hW hZ).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [(connection_tensorial_left I hcYZ).add hx hw,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hC,
    connection_add_right I hy hcX hcW,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (Filter.EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add hbX hbW]
  abel
theorem curvature_smul_first {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I (f • X) Y Z q = f q • curvature I X Y Z q := by
  letI : CompleteSpace E := finComplete ℝ E
  let D : M → ℝ := fun p => mvfderiv I f p (Y p)
  have hD : CMDiffAt ∞ D q := contMDiffAt_mvfderiv_apply_vector I hf hY
  have hC : connection I (f • X) Z =ᶠ[𝓝 q] f • connection I X Z := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX,
      eventually_mdiffAt_vector I hZ] with p hfp hpX hpZ
    exact (connection_tensorial_left I hpZ).smul hfp hpX
  have hB : mlieBracket I (f • X) Y =ᶠ[𝓝 q]
      (-D) • X + f • mlieBracket I X Y := by
    filter_upwards [eventually_mdiffAt_scalar I hf, eventually_mdiffAt_vector I hX]
      with p hfp hpX
    exact mlieBracket_smul_left hfp hpX
  have hb := contMDiffAt_mlieBracket_vector I hX hY
  have hcXZ := connection_contMDiffAt I hX hZ
  have hcYZ := connection_contMDiffAt I hY hZ
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hff := hf.mdifferentiableAt (by simp)
  have hd : MDiffAt (-D) q := by
    convert! hD.neg.mdifferentiableAt (by simp) using 1
  unfold curvature
  rw [(connection_tensorial_left I (hcYZ.mdifferentiableAt (by simp))).smul hff hx,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (EventuallyEq.refl _ _) hC,
    connection_smul_right I hy (hcXZ.mdifferentiableAt (by simp)) hff,
    connection_congr_of_eventuallyEq I (Y := Z) (Y' := Z) hB (EventuallyEq.refl _ _),
    (connection_tensorial_left I hz).add (hd.smul_section hx)
      (hff.smul_section (hb.mdifferentiableAt (by simp))),
    (connection_tensorial_left I hz).smul hd hx,
    (connection_tensorial_left I hz).smul hff (hb.mdifferentiableAt (by simp))]
  simp only [Pi.neg_apply, D, neg_smul, smul_sub]
  abel
theorem curvature_smul_second {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X (f • Y) Z q = f q • curvature I X Y Z q := by
  rw [curvature_skew_left I hX (hf.smul_section hY) (hZ.mdifferentiableAt (by simp)),
    curvature_smul_first I hf hY hX hZ,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp))]
  simp
theorem curvature_smul_third {X Y Z : Vector I M} {f : M → ℝ} {q : M}
    (hf : CMDiffAt ∞ f q) (hX : CMDiffAt ∞ (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y (f • Z) q = f q • curvature I X Y Z q := by
  apply ext_inner_right ℝ
  intro w
  let W : Vector I M := extend E w
  have hw : W q = w := extend_apply_self E w
  have hW : CMDiffAt ∞ (T% W) q := contMDiffAt_extend I E w
  rw [← hw, curvature_inner_skew_last I hX hY (hf.smul_section hZ) hW,
    real_inner_smul_left, curvature_inner_skew_last I hX hY hZ hW]
  simp only [Pi.smul_apply', real_inner_smul_left]
  ring
theorem curvature_add_second {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X (Y + W) Z q = curvature I X Y Z q + curvature I X W Z q := by
  rw [curvature_skew_left I hX (hY.add_section hW) (hZ.mdifferentiableAt (by simp)),
    curvature_add_first I hY hX hZ hW,
    curvature_skew_left I hY hX (hZ.mdifferentiableAt (by simp)),
    curvature_skew_left I hW hX (hZ.mdifferentiableAt (by simp))]
  abel
theorem curvature_add_third {X Y Z W : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hW : CMDiffAt ∞ (T% W) q) :
    curvature I X Y (Z + W) q = curvature I X Y Z q + curvature I X Y W q := by
  have hCX : connection I X (Z + W) =ᶠ[𝓝 q] connection I X Z + connection I X W := by
    filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpX hpZ hpW
    exact connection_add_right I hpX hpZ hpW
  have hCY : connection I Y (Z + W) =ᶠ[𝓝 q] connection I Y Z + connection I Y W := by
    filter_upwards [eventually_mdiffAt_vector I hY, eventually_mdiffAt_vector I hZ,
      eventually_mdiffAt_vector I hW] with p hpY hpZ hpW
    exact connection_add_right I hpY hpZ hpW
  have hb := (contMDiffAt_mlieBracket_vector I hX hY).mdifferentiableAt (by simp)
  have hcXZ := (connection_contMDiffAt I hX hZ).mdifferentiableAt (by simp)
  have hcXW := (connection_contMDiffAt I hX hW).mdifferentiableAt (by simp)
  have hcYZ := (connection_contMDiffAt I hY hZ).mdifferentiableAt (by simp)
  have hcYW := (connection_contMDiffAt I hY hW).mdifferentiableAt (by simp)
  have hx := hX.mdifferentiableAt (by simp)
  have hy := hY.mdifferentiableAt (by simp)
  have hz := hZ.mdifferentiableAt (by simp)
  have hw := hW.mdifferentiableAt (by simp)
  unfold curvature
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X) (Filter.EventuallyEq.refl _ _) hCY,
    connection_congr_of_eventuallyEq I (X := Y) (X' := Y) (Filter.EventuallyEq.refl _ _) hCX,
    connection_add_right I hx hcYZ hcYW,
    connection_add_right I hy hcXZ hcXW,
    connection_add_right I hb hz hw]
  abel
end OMA.S_mo_473763.Type0Ricci
namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem tangent_extend_add_eventually {q : M} (u v : Tan I q) :
    (extend E (u + v) : Vector I M) =ᶠ[𝓝 q]
      (extend E u : Vector I M) + (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (u + v)) =
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) u) +
    (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_add]
theorem tangent_extend_smul_eventually {q : M} (c : ℝ) (v : Tan I q) :
    (extend E (c • v) : Vector I M) =ᶠ[𝓝 q] c • (extend E v : Vector I M) := by
  let e := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  filter_upwards [e.open_baseSet.mem_nhds hq] with p hp
  change (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) (c • v)) =
    c • (e.linearEquivAt ℝ p hp).symm ((e.linearEquivAt ℝ q hq) v)
  simp only [map_smul]
end OMA.S_mo_473763.Type0Ricci

namespace OMA.S_mo_473763.Type0Ricci
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]

/-- Smooth scalar-linearity makes a smooth tensor depend only on a field's value. -/
theorem smooth_tensorial_pointwise {A : Type*} [AddCommGroup A] [Module ℝ A]
    (Φ : Vector I M → A) {q : M}
    (hsmul : ∀ {f : M → ℝ} {X : Vector I M},
      CMDiffAt ∞ f q → CMDiffAt ∞ (T% X) q → Φ (f • X) = f q • Φ X)
    (hadd : ∀ {X Y : Vector I M},
      CMDiffAt ∞ (T% X) q → CMDiffAt ∞ (T% Y) q → Φ (X + Y) = Φ X + Φ Y)
    {X Y : Vector I M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hXY : X q = Y q) : Φ X = Φ Y := by
  classical
  have hlocal {U V : Vector I M}
      (hU : CMDiffAt ∞ (T% U) q) (hV : CMDiffAt ∞ (T% V) q)
      (hUV : U =ᶠ[𝓝 q] V) : Φ U = Φ V := by
    let ψ : M → ℝ := fun p => if U p = V p then 1 else 0
    have hψq : ψ q = 1 := by simp [ψ, hUV.self_of_nhds]
    have hψ : CMDiffAt ∞ ψ q := by
      apply (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hUV] with p hp
      simp [ψ, hp]
    have he : ψ • U = ψ • V := by
      funext p
      simp only [Pi.smul_apply', ψ]
      split_ifs with hp <;> simp [hp]
    calc
      Φ U = Φ (ψ • U) := by rw [hsmul hψ hU, hψq, one_smul]
      _ = Φ (ψ • V) := by rw [he]
      _ = Φ V := by rw [hsmul hψ hV, hψq, one_smul]
  have hzero : Φ 0 = 0 := by
    have h0 : CMDiffAt ∞ (T% (0 : Vector I M)) q := contMDiffAt_zeroSection ..
    calc
      Φ 0 = Φ ((0 : M → ℝ) • (0 : Vector I M)) := by simp
      _ = (0 : M → ℝ) q • Φ 0 := hsmul contMDiffAt_const h0
      _ = 0 := by simp
  have hsum {s : Finset (Module.Basis.ofVectorSpaceIndex ℝ E)}
      (U : (Module.Basis.ofVectorSpaceIndex ℝ E) → Vector I M) (hU : ∀ i ∈ s, CMDiffAt ∞ (T% (U i)) q) :
      Φ (fun p => ∑ i ∈ s, U i p) = ∑ i ∈ s, Φ (U i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hzero
    | insert a s ha ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hU
      simp only [Finset.sum_insert ha, ← ih hU.2]
      exact hadd hU.1 (ContMDiffAt.sum_section hU.2)
  let t := trivializationAt E (Tan I : M → Type _) q
  have hq : q ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  let b := Module.Basis.ofVectorSpace ℝ E
  let S := t.localFrame b
  let c := t.localFrameCoeff I b
  have hS (i) : CMDiffAt ∞ (T% (S i)) q :=
    contMDiffAt_localFrame_of_mem ∞ t b i hq
  have hc {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) (i) :
      CMDiffAt ∞ (LinearMap.piApply (c i) Z) q :=
    contMDiffAt_localFrameCoeff b hq hZ i
  have hΦeq {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ Z = Φ (fun p => ∑ i, c i p (Z p) • S i p) :=
    hlocal hZ
      (ContMDiffAt.sum_section fun i _ => (hc hZ i).smul_section (hS i))
      (t.eventually_eq_localFrame_sum_coeff_smul b hq)
  have hframeSum {Z : Vector I M} (hZ : CMDiffAt ∞ (T% Z) q) :
      Φ (fun p => ∑ i, c i p (Z p) • S i p) =
        ∑ i, Φ ((LinearMap.piApply (c i) Z) • S i) := by
    simpa using hsum (s := Finset.univ)
      (fun i => (LinearMap.piApply (c i) Z) • S i)
      (fun i _ => (hc hZ i).smul_section (hS i))
  rw [hΦeq hX, hΦeq hY, hframeSum hX, hframeSum hY]
  apply Finset.sum_congr rfl
  intro i hi
  calc
    Φ ((LinearMap.piApply (c i) X) • S i) = c i q (X q) • Φ (S i) :=
      hsmul (hc hX i) (hS i)
    _ = c i q (Y q) • Φ (S i) := by rw [hXY]
    _ = Φ ((LinearMap.piApply (c i) Y) • S i) :=
      (hsmul (hc hY i) (hS i)).symm

theorem curvature_congr_pointwise {X X' Y Y' Z Z' : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hX' : CMDiffAt ∞ (T% X') q)
    (hY : CMDiffAt ∞ (T% Y) q) (hY' : CMDiffAt ∞ (T% Y') q)
    (hZ : CMDiffAt ∞ (T% Z) q) (hZ' : CMDiffAt ∞ (T% Z') q)
    (heX : X q = X' q) (heY : Y q = Y' q) (heZ : Z q = Z' q) :
    curvature I X Y Z q = curvature I X' Y' Z' q := by
  trans curvature I X' Y Z q
  · exact smooth_tensorial_pointwise I (fun U => curvature I U Y Z q)
      (fun hf hU => curvature_smul_first I hf hU hY hZ)
      (fun hU hV => curvature_add_first I hU hY hZ hV) hX hX' heX
  trans curvature I X' Y' Z q
  · exact smooth_tensorial_pointwise I (fun U => curvature I X' U Z q)
      (fun hf hU => curvature_smul_second I hf hX' hU hZ)
      (fun hU hV => curvature_add_second I hX' hU hZ hV) hY hY' heY
  · exact smooth_tensorial_pointwise I (fun U => curvature I X' Y' U q)
      (fun hf hU => curvature_smul_third I hf hX' hY' hU)
      (fun hU hV => curvature_add_third I hX' hY' hU hV) hZ hZ' heZ

theorem curvature_eq_extend {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      curvature I (extend E (X q)) (extend E (Y q)) (extend E (Z q)) q := by
  apply curvature_congr_pointwise I hX (contMDiffAt_extend I E (X q))
    hY (contMDiffAt_extend I E (Y q)) hZ (contMDiffAt_extend I E (Z q)) <;>
    simp only [extend_apply_self]

/-- Ricci is the trace of the curvature contraction, without naming an auxiliary definition. -/
theorem exists_ricci_endomorphism (q : M) (u v : Tan I q) :
    ∃ R : Tan I q →ₗ[ℝ] Tan I q,
      (∀ w, R w = curvature I (extend E w) (extend E u) (extend E v) q) ∧
      ricci I q u v = LinearMap.trace ℝ (Tan I q) R := by
  let R : Tan I q →ₗ[ℝ] Tan I q :=
    { toFun := fun w => curvature I (extend E w) (extend E u) (extend E v) q
      map_add' := by
        intro w w'
        trans curvature I ((extend E w : Vector I M) + extend E w') (extend E u) (extend E v) q
        · exact curvature_congr_of_eventuallyEq I (tangent_extend_add_eventually I w w')
            (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
        · exact curvature_add_first I (contMDiffAt_extend I E w) (contMDiffAt_extend I E u)
            (contMDiffAt_extend I E v) (contMDiffAt_extend I E w')
      map_smul' := by
        intro c w
        change curvature I (extend E (c • w)) (extend E u) (extend E v) q = _
        trans curvature I (c • (extend E w : Vector I M)) (extend E u) (extend E v) q
        · exact curvature_congr_of_eventuallyEq I (tangent_extend_smul_eventually I c w)
            (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
        · exact curvature_smul_first I (f := fun _ => c) contMDiffAt_const
            (contMDiffAt_extend I E w) (contMDiffAt_extend I E u) (contMDiffAt_extend I E v) }
  refine ⟨R, fun _ => rfl, ?_⟩
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (Tan I q))]
  rfl

end OMA.S_mo_473763.Type0Ricci

end

section

namespace HamiltonianTransport
open OMA.S_mo_473763 Bundle FiberBundle VectorField Filter Topology
open scoped Manifold ContDiff Bundle

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : N ↦ TangentSpace J x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun x : N ↦ TangentSpace J x)]

open OMA.S_mo_473763.Type0Ricci
variable {d : M ≃ₘ⟮I, J⟯ N} {A : ∀ q : M, TangentSpace I q ≃L[ℝ] TangentSpace J (d q)}
  (hd : ∀ q : M, mfderiv I J d q = (A q).toContinuousLinearMap)
  (hi : ∀ (q : M) (u v : TangentSpace I q), inner ℝ (A q u) (A q v) = inner ℝ u v)

include hd in
theorem pull_apply (X : Vector J N) (q : M) : mpullback I J d X q = (A q).symm (X (d q)) := by
  rw [mpullback_apply, hd, ContinuousLinearMap.inverse_equiv]
  rfl

include hd in
theorem map_pull (X : Vector J N) (q : M) : A q (mpullback I J d X q) = X (d q) := by
  rw [(pull_apply hd), ContinuousLinearEquiv.apply_symm_apply]

include hd hi in
theorem inner_pull (X Y : Vector J N) (q : M) :
    inner ℝ (mpullback I J d X q) (mpullback I J d Y q) = inner ℝ (X (d q)) (Y (d q)) := by
  rw [← hi q (mpullback I J d X q) (mpullback I J d Y q), map_pull hd, map_pull hd]

include hd in
theorem pull_mdiff {X : Vector J N} {q : M} (hX : MDiffAt (T% X) (d q)) :
    MDiffAt (T% (mpullback I J d X)) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hX.mpullback_vectorField (f := d) (x₀ := q) d.contMDiffAt ⟨A q, (hd q).symm⟩
    (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))

include hd in
theorem pull_smooth {X : Vector J N} {q : M} (hX : CMDiffAt ∞ (T% X) (d q)) :
    CMDiffAt ∞ (T% (mpullback I J d X)) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact hX.mpullback_vectorField_preimage (f := d) (x₀ := q) d.contMDiffAt ⟨A q, (hd q).symm⟩ (by simp)

include hd hi in
theorem deriv_inner {Y Z : Vector J N} (X : Vector J N) {q : M}
    (hY : MDiffAt (T% Y) (d q)) (hZ : MDiffAt (T% Z) (d q)) :
    mvfderiv I (fun p ↦ inner ℝ (mpullback I J d Y p) (mpullback I J d Z p)) q (mpullback I J d X q) =
      mvfderiv J (fun p ↦ inner ℝ (Y p) (Z p)) (d q) (X (d q)) := by
  have he : (fun p ↦ inner ℝ (mpullback I J d Y p) (mpullback I J d Z p)) = (fun p ↦ inner ℝ (Y p) (Z p)) ∘ d :=
    funext ((inner_pull hd hi) Y Z)
  rw [he, mvfderiv_comp_apply q (mdifferentiableAt_inner_vector J hY hZ)
    (d.mdifferentiable (by simp) q), hd]
  exact congrArg _ ((map_pull hd) X q)

theorem lie_pull {X Y : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q)) :
    mlieBracket I (mpullback I J d X) (mpullback I J d Y) q = mpullback I J d (mlieBracket J X Y) q := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : IsManifold I (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 2 M)
  haveI : IsManifold J (minSmoothness ℝ 2) N := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold J 2 N)
  exact (mpullback_mlieBracket (f := d) (x₀ := q) hX hY d.contMDiffAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).symm

include hd hi in
theorem koszul_pull {X Y Z : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q))
    (hZ : MDiffAt (T% Z) (d q)) :
    koszul I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q = koszul J X Y Z (d q) := by
  unfold koszul
  rw [deriv_inner hd hi X hY hZ, deriv_inner hd hi Y hZ hX, deriv_inner hd hi Z hX hY]
  simp only [lie_pull hX hZ, lie_pull hY hX, lie_pull hZ hY, inner_pull hd hi]

include hd hi in
theorem connection_pull {X Y : Vector J N} {q : M}
    (hX : MDiffAt (T% X) (d q)) (hY : MDiffAt (T% Y) (d q)) :
    connection I (mpullback I J d X) (mpullback I J d Y) q = mpullback I J d (connection J X Y) q := by
  apply (A q).injective
  rw [(map_pull hd)]
  apply ext_inner_right ℝ
  intro w
  let Z : Vector J N := extend F w
  have hZ : MDiffAt (T% Z) (d q) :=
    (contMDiffAt_extend (k := ∞) J F w).mdifferentiableAt (by simp)
  have hw : A q (mpullback I J d Z q) = w := ((map_pull hd) Z q).trans (extend_apply_self ..)
  calc
    inner ℝ (A q (connection I (mpullback I J d X) (mpullback I J d Y) q)) w =
        inner ℝ (connection I (mpullback I J d X) (mpullback I J d Y) q) (mpullback I J d Z q) := by rw [← hw, hi]
    _ = koszul I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q :=
      inner_connection_eq_koszul I ((pull_mdiff hd) hX) ((pull_mdiff hd) hY) ((pull_mdiff hd) hZ)
    _ = koszul J X Y Z (d q) := (koszul_pull hd hi) hX hY hZ
    _ = inner ℝ (connection J X Y (d q)) (Z (d q)) := (inner_connection_eq_koszul J hX hY hZ).symm
    _ = inner ℝ (connection J X Y (d q)) w := by rw [show Z (d q) = w from extend_apply_self ..]

include hd hi in
theorem connection_pull_germ {X Y : Vector J N} {q : M}
    (hX : CMDiffAt ∞ (T% X) (d q)) (hY : CMDiffAt ∞ (T% Y) (d q)) :
    connection I (mpullback I J d X) (mpullback I J d Y) =ᶠ[𝓝 q] mpullback I J d (connection J X Y) := by
  filter_upwards [(d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hX),
    (d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hY)] with p hp hp'
  exact (connection_pull hd hi) hp hp'

include hd hi in
theorem curvature_pull {X Y Z : Vector J N} {q : M}
    (hX : CMDiffAt ∞ (T% X) (d q)) (hY : CMDiffAt ∞ (T% Y) (d q))
    (hZ : CMDiffAt ∞ (T% Z) (d q)) :
    curvature I (mpullback I J d X) (mpullback I J d Y) (mpullback I J d Z) q = mpullback I J d (curvature J X Y Z) q := by
  have hbr : mlieBracket I (mpullback I J d X) (mpullback I J d Y) =ᶠ[𝓝 q] mpullback I J d (mlieBracket J X Y) := by
    filter_upwards [(d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hX),
      (d.continuous.tendsto q).eventually (eventually_mdiffAt_vector J hY)] with p hp hp'
    exact lie_pull hp hp'
  have hx : mpullback I J d X =ᶠ[𝓝 q] mpullback I J d X := EventuallyEq.rfl
  have hy : mpullback I J d Y =ᶠ[𝓝 q] mpullback I J d Y := EventuallyEq.rfl
  have hz : mpullback I J d Z =ᶠ[𝓝 q] mpullback I J d Z := EventuallyEq.rfl
  rw [curvature,
    connection_congr_of_eventuallyEq I hx ((connection_pull_germ hd hi) hY hZ),
    connection_congr_of_eventuallyEq I hy ((connection_pull_germ hd hi) hX hZ),
    connection_congr_of_eventuallyEq I hbr hz,
    (connection_pull hd hi) (hX.mdifferentiableAt (by simp)) ((connection_contMDiffAt J hY hZ).mdifferentiableAt (by simp)),
    (connection_pull hd hi) (hY.mdifferentiableAt (by simp)) ((connection_contMDiffAt J hX hZ).mdifferentiableAt (by simp)),
    (connection_pull hd hi) ((contMDiffAt_mlieBracket_vector J hX hY).mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp))]
  simp only [(pull_apply hd), curvature, map_sub]

include hd hi in
theorem curvature_tensor {q : M} (u v w : TangentSpace I q) :
    A q (curvature I (extend E u) (extend E v) (extend E w) q) =
      curvature J (extend F (A q u)) (extend F (A q v)) (extend F (A q w)) (d q) := by
  let X : Vector J N := extend F (A q u)
  let Y : Vector J N := extend F (A q v)
  let Z : Vector J N := extend F (A q w)
  have hx : mpullback I J d X q = u := (A q).injective (((map_pull hd) X q).trans (extend_apply_self ..))
  have hy : mpullback I J d Y q = v := (A q).injective (((map_pull hd) Y q).trans (extend_apply_self ..))
  have hz : mpullback I J d Z q = w := (A q).injective (((map_pull hd) Z q).trans (extend_apply_self ..))
  have hsX : CMDiffAt ∞ (T% X) (d q) := contMDiffAt_extend J F (A q u)
  have hsY : CMDiffAt ∞ (T% Y) (d q) := contMDiffAt_extend J F (A q v)
  have hsZ : CMDiffAt ∞ (T% Z) (d q) := contMDiffAt_extend J F (A q w)
  have he := curvature_eq_extend I ((pull_smooth hd) hsX) ((pull_smooth hd) hsY) ((pull_smooth hd) hsZ)
  rw [hx, hy, hz] at he
  rw [← he, (curvature_pull hd hi) hsX hsY hsZ, (map_pull hd)]

include hd hi in
theorem ricci_map (q : M) (u v : TangentSpace I q) :
    ricci J (d q) (A q u) (A q v) = ricci I q u v := by
  obtain ⟨Rm, hem, htm⟩ := exists_ricci_endomorphism I q u v
  obtain ⟨Rn, hen, htn⟩ := exists_ricci_endomorphism J (d q) (A q u) (A q v)
  have he : (A q).toLinearEquiv.conj Rm = Rn := by
    apply LinearMap.ext
    intro z
    obtain ⟨w, rfl⟩ := (A q).surjective z
    change A q (Rm ((A q).symm (A q w))) = Rn (A q w)
    rw [ContinuousLinearEquiv.symm_apply_apply, hem, hen]
    exact curvature_tensor hd hi w u v
  rw [htn, htm, ← he, LinearMap.trace_conj']

include hd hi in
theorem einstein_iff : einstein I (M := M) ↔ einstein J (M := N) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro z u v
    obtain ⟨q, rfl⟩ := d.surjective z
    obtain ⟨u, rfl⟩ := (A q).surjective u
    obtain ⟨v, rfl⟩ := (A q).surjective v
    change ricci J (d q) (A q u) (A q v) = c * inner ℝ (A q u) (A q v)
    rw [ricci_map hd hi q u v, hi q u v, hc q u v]
  · rintro ⟨c, hc⟩
    exact ⟨c, fun q u v ↦ by rw [← (ricci_map hd hi) q, hc, hi]⟩

include hd hi in
/-- The Hamiltonian is preserved by the cotangent lift of an isometry. -/
theorem hamiltonian_lift (z : Cotangent I M) :
    hamiltonian J (M := N) ⟨d z.1, z.2.comp (A z.1).symm.toContinuousLinearMap⟩ = hamiltonian I z := by
  letI : FiniteDimensional ℝ (TangentSpace I z.1) := inferInstanceAs (FiniteDimensional ℝ E)
  letI : CompleteSpace (TangentSpace I z.1) := FiniteDimensional.complete ℝ _
  letI : FiniteDimensional ℝ (TangentSpace J (d z.1)) := inferInstanceAs (FiniteDimensional ℝ F)
  letI : CompleteSpace (TangentSpace J (d z.1)) := FiniteDimensional.complete ℝ _
  let u := (InnerProductSpace.toDual ℝ (TangentSpace I z.1)).symm z.2
  let α : TangentSpace J (d z.1) →L[ℝ] ℝ := z.2.comp (A z.1).symm.toContinuousLinearMap
  let v := (InnerProductSpace.toDual ℝ (TangentSpace J (d z.1))).symm α
  have huv : A z.1 u = v := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨w, rfl⟩ := (A z.1).surjective w
    rw [hi]
    change inner ℝ ((InnerProductSpace.toDual ℝ _).symm z.2) w =
      inner ℝ ((InnerProductSpace.toDual ℝ _).symm α) (A z.1 w)
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    change z.2 w = z.2 ((A z.1).symm (A z.1 w))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  change ricci J (d z.1) v v / inner ℝ v v = ricci I z.1 u u / inner ℝ u u
  rw [← huv, ricci_map hd hi, hi]

end HamiltonianTransport

end

section

namespace HamiltonianDescent.FaseRiduzione

open OMA.S_mo_473763 Bundle FiberBundle Set Filter
open scoped Manifold Bundle ContDiff Topology

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (L : W ≃L[ℝ] E)

theorem omega_invariant (v w : Phase W) :
    omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v) ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) w) = omega v w := by
  change w.2 (L.symm (L v.1)) - v.2 (L.symm (L w.1)) = w.2 v.1 - v.2 w.1
  simp

theorem omega_pullback (v : Phase W) :
    (omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v)).comp ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))).toContinuousLinearMap = omega v := by
  exact ContinuousLinearMap.ext (omega_invariant L v)

theorem hasFDerivAt_phase_pullback {H : Phase E → ℝ} {x v : Phase W}
    (h : HasFDerivAt H (omega ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) v)) ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) x)) :
    HasFDerivAt (H ∘ (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))) (omega v) x := by
  rw [← omega_pullback L v]
  exact h.comp x ((L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))).hasFDerivAt

variable {K H N M : Type*} [TopologicalSpace K] [TopologicalSpace H]
  (J : ModelWithCorners ℝ W K) (I : ModelWithCorners ℝ E H)
  [TopologicalSpace N] [ChartedSpace K N] [TopologicalSpace M] [ChartedSpace H M]
  (e : N ≃ₜ M)

theorem cotangent_ne_zero (z : Cotangent J N) :
    (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M).2 ≠ 0 ↔ z.2 ≠ 0 := by
  apply not_congr
  let p : W →L[ℝ] ℝ := z.2
  change p.comp L.symm.toContinuousLinearMap = 0 ↔ p = 0
  constructor
  · intro h
    ext x
    have := congrArg (fun T : E →L[ℝ] ℝ => T (L x)) h
    simpa using this
  · intro h
    exact h ▸ rfl

variable [IsManifold J ∞ N] [IsManifold I ∞ M]

theorem cotangent_chart_fst (a z : Cotangent J N) :
    (extChartAt (cotangentModel J) a z).1 = extChartAt J a.1 z.1 := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]

theorem cotangent_chart_snd (a z : Cotangent J N) :
    (extChartAt (cotangentModel J) a z).2 =
      z.2.comp ((trivializationAt W (TangentSpace J) a.1).symmL ℝ z.1) := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]

theorem cotangent_chart_source (a z : Cotangent J N) :
    z ∈ (extChartAt (cotangentModel J) a).source ↔ z.1 ∈ (chartAt K a.1).source := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]

variable [J.Boundaryless] [I.Boundaryless]
variable (hchart : ∀ a q, extChartAt I (e a) (e q) = L (extChartAt J a q))
  (hinv : ∀ a w, (extChartAt I (e a)).symm (L w) = e ((extChartAt J a).symm w))
  (hsource : ∀ a q, e q ∈ (chartAt H (e a)).source ↔ q ∈ (chartAt K a).source)

include hchart hinv in
theorem tangent_change (a b q : N) (v : W) :
    tangentCoordChange I (e a) (e b) (e q) (L v) = L (tangentCoordChange J a b q v) := by
  let f := extChartAt J b ∘ (extChartAt J a).symm
  have heq : extChartAt I (e b) ∘ (extChartAt I (e a)).symm = L ∘ f ∘ L.symm := by
    funext y
    obtain ⟨w, rfl⟩ := L.surjective y
    simp only [Function.comp_apply, hinv, hchart, ContinuousLinearEquiv.symm_apply_apply, f]
  simp only [tangentCoordChange, tangentBundleCore_coordChange_achart,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  rw [heq, hchart, L.comp_fderiv, L.symm.comp_right_fderiv]
  simp [f]

include hchart hinv hsource in
theorem symmL_map (a q : N) (hq : q ∈ (chartAt K a).source) (v : W) :
    L (((trivializationAt W (TangentSpace J) a).symmL ℝ q) v) =
      ((trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e q)) (L v) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hq,
      TangentBundle.symmL_trivializationAt_eq_core ((hsource a q).mpr hq)]
  exact (tangent_change L J I e hchart hinv a q q v).symm

include hchart hinv hsource in
theorem cotangent_chart_map (a z : Cotangent J N) (hz : z.1 ∈ (chartAt K a.1).source) :
    extChartAt (cotangentModel I) (⟨e a.1, a.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M) (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M) =
      (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z) := by
  apply Prod.ext
  · exact (cotangent_chart_fst I _ _).trans ((hchart a.1 z.1).trans
      (congrArg L (cotangent_chart_fst J a z).symm))
  · ext y
    obtain ⟨w, rfl⟩ := L.surjective y
    change (extChartAt (cotangentModel I) _ _).2 (L w) =
      (extChartAt (cotangentModel J) a z).2 (L.symm (L w))
    rw [cotangent_chart_snd I, cotangent_chart_snd J, L.symm_apply_apply]
    change z.2 (L.symm (((trivializationAt E (TangentSpace I) (e a.1)).symmL ℝ (e z.1)) (L w))) =
      z.2 (((trivializationAt W (TangentSpace J) a.1).symmL ℝ z.1) w)
    exact congrArg z.2 ((congrArg L.symm (symmL_map L J I e hchart hinv hsource a.1 z.1 hz w).symm).trans
      (L.symm_apply_apply _))


theorem contMDiff_of_chart_map (P : W ≃L[ℝ] E) (f : N → M)
    (hs : ∀ a z, z ∈ (extChartAt J a).source → f z ∈ (extChartAt I (f a)).source)
    (hc : ∀ a z, z ∈ (extChartAt J a).source →
      extChartAt I (f a) (f z) = P (extChartAt J a z)) : ContMDiff J I ∞ f := by
  intro a
  let c := extChartAt J a
  let d := extChartAt I (f a)
  have he : f =ᶠ[𝓝 a] d.symm ∘ P ∘ c := by
    filter_upwards [(isOpen_extChartAt_source (I := J) a).mem_nhds (mem_extChartAt_source a)] with z hz
    change f z = d.symm (P (c z))
    rw [← hc a z hz]
    exact (d.left_inv (hs a z hz)).symm
  have ht : P (c a) ∈ d.target := by
    rw [← hc a a (mem_extChartAt_source a)]
    exact d.map_source (mem_extChartAt_source _)
  have hsmooth : ContMDiffAt 𝓘(ℝ, E) I ∞ d.symm (P (c a)) :=
    (contMDiffOn_extChartAt_symm _).contMDiffAt ((isOpen_extChartAt_target _).mem_nhds ht)
  exact (hsmooth.comp a (P.contDiff.contMDiff.contMDiffAt.comp a contMDiffAt_extChartAt)).congr_of_eventuallyEq he

include hchart hinv hsource in
theorem exists_cotangentDiffeomorph :
    ∃ d : Cotangent J N ≃ₘ⟮cotangentModel J, cotangentModel I⟯ Cotangent I M,
      (∀ z, d z = (⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩ : Cotangent I M)) ∧
      (∀ a z, d z ∈ (extChartAt (cotangentModel I) (d a)).source ↔
        z ∈ (extChartAt (cotangentModel J) a).source) ∧
      (∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
        extChartAt (cotangentModel I) (d a) (d z) =
          (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z)) ∧
      (∀ z, (d z).2 ≠ 0 ↔ z.2 ≠ 0) := by
  let f : Cotangent J N ≃ Cotangent I M := {
    toFun z := ⟨e z.1, z.2.comp L.symm.toContinuousLinearMap⟩
    invFun z := ⟨e.symm z.1, z.2.comp L.toContinuousLinearMap⟩
    left_inv := by
      rintro ⟨q, p⟩
      apply Bundle.TotalSpace.ext (e.symm_apply_apply q)
      change HEq (((p : W →L[ℝ] ℝ).comp L.symm.toContinuousLinearMap).comp L.toContinuousLinearMap) (p : W →L[ℝ] ℝ)
      apply heq_of_eq
      ext x
      exact congrArg p (L.symm_apply_apply x)
    right_inv := by
      rintro ⟨q, p⟩
      apply Bundle.TotalSpace.ext (e.apply_symm_apply q)
      change HEq (((p : E →L[ℝ] ℝ).comp L.toContinuousLinearMap).comp L.symm.toContinuousLinearMap) (p : E →L[ℝ] ℝ)
      apply heq_of_eq
      ext x
      exact congrArg p (L.apply_symm_apply x) }
  let P := (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
  have hs (a z : Cotangent J N) :
      f z ∈ (extChartAt (cotangentModel I) (f a)).source ↔
      z ∈ (extChartAt (cotangentModel J) a).source := by
    rw [cotangent_chart_source I, cotangent_chart_source J]
    exact hsource _ _
  have hc (a z : Cotangent J N) (hz : z ∈ (extChartAt (cotangentModel J) a).source) :
      extChartAt (cotangentModel I) (f a) (f z) = P (extChartAt (cotangentModel J) a z) :=
    cotangent_chart_map L J I e hchart hinv hsource a z ((cotangent_chart_source J a z).mp hz)
  refine ⟨{toEquiv := f, contMDiff_toFun := ?_, contMDiff_invFun := ?_},
    fun _ => rfl, hs, hc, cotangent_ne_zero L J I e⟩
  · exact contMDiff_of_chart_map (cotangentModel J) (cotangentModel I) P f (fun a z => (hs a z).mpr) hc
  · apply contMDiff_of_chart_map (cotangentModel I) (cotangentModel J) P.symm f.symm
    · intro a z
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨z, rfl⟩ := f.surjective z
      simpa only [Equiv.symm_apply_apply] using (hs a z).mp
    · intro a z
      obtain ⟨a, rfl⟩ := f.surjective a
      obtain ⟨z, rfl⟩ := f.surjective z
      intro hz
      simp only [Equiv.symm_apply_apply, hc a z ((hs a z).mp hz), ContinuousLinearEquiv.symm_apply_apply]

theorem obeys_of_cotangent_chart_map
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun q : N => TangentSpace J q)]
    [RiemannianBundle (fun q : M => TangentSpace I q)]
    (f : Cotangent J N ≃ₘ⟮cotangentModel J, cotangentModel I⟯ Cotangent I M)
    (hs : ∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
      f z ∈ (extChartAt (cotangentModel I) (f a)).source)
    (hc : ∀ a z, z ∈ (extChartAt (cotangentModel J) a).source →
      extChartAt (cotangentModel I) (f a) (f z) = (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (extChartAt (cotangentModel J) a z))
    (hH : ∀ z, hamiltonian I (f z) = hamiltonian J z)
    (hn : ∀ z, (f z).2 ≠ 0 ↔ z.2 ≠ 0)
    (X : Vector (cotangentModel J) (Cotangent J N)) (Y : Vector (cotangentModel I) (Cotangent I M))
    (hrel : ∀ z, mfderiv (cotangentModel J) (cotangentModel I) f z (X z) = Y (f z))
    (hy : obeysHamiltonianEquation I Y) : obeysHamiltonianEquation J X := by
  intro a z hnz hz
  let c := extChartAt (cotangentModel J) a
  let d := extChartAt (cotangentModel I) (f a)
  let P := (L.prodCongr (L.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)))
  have he : (d ∘ f) =ᶠ[𝓝 z] P ∘ c := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hz] with w hw
    exact hc a w hw
  have hv := he.mfderiv_eq (I := cotangentModel J) (I' := 𝓘(ℝ, Phase E))
  have hd' : MDifferentiableAt (cotangentModel I) 𝓘(ℝ, Phase E) d (f z) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hs a z hz)
  have hc' : MDifferentiableAt (cotangentModel J) 𝓘(ℝ, Phase W) c z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  rw [mfderiv_comp z (I' := cotangentModel I) hd'
    (f.mdifferentiable (by simp) z),
    mfderiv_comp z (I' := 𝓘(ℝ, Phase W)) P.mdifferentiableAt
      hc', P.mfderiv_eq] at hv
  have hv' := DFunLike.congr_fun hv (X z)
  simp only [ContinuousLinearMap.comp_apply, hrel] at hv'
  have h := hy (f a) (f z) ((hn z).mpr hnz) (hs a z hz)
  change HasFDerivAt (hamiltonian I ∘ d.symm) (omega _) (d (f z)) at h
  rw [hv', hc a z hz] at h
  apply (hasFDerivAt_phase_pullback L h).congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' (I := cotangentModel J) (c.map_source hz)] with w hw
  change hamiltonian J (c.symm w) = hamiltonian I (d.symm (P w))
  have hcs := c.map_target hw
  have hd : d (f (c.symm w)) = P w := (hc a (c.symm w) hcs).trans (congrArg P (c.right_inv hw))
  rw [← hd, d.left_inv (hs a _ hcs), hH]


end HamiltonianDescent.FaseRiduzione

end

section

namespace OMA.S_mo_473763

open Set
open scoped ContDiff Manifold

section IntegralCurve

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]

/-- Composing with a differentiable map takes integral curves to integral curves
of the related vector field, with the original time parameter. -/
theorem isMIntegralCurveAt_comp_of_related
    {f : M → N} (hf : MDifferentiable I J f) {X : Vector I M} {Y : Vector J N}
    (hrelated : ∀ z, mfderiv I J f z (X z) = Y (f z))
    {γ : ℝ → M} {t₀ : ℝ} (hγ : IsMIntegralCurveAt (I := I) γ X t₀) :
    IsMIntegralCurveAt (I := J) (f ∘ γ) Y t₀ := by
  refine hγ.mono (fun t ht ↦ ?_)
  have hcomp := (hf (γ t)).hasMFDerivAt.comp t ht
  refine hcomp.congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro a
  change mfderiv I J f (γ t) (SMul.smul (M := ℝ) a (X (γ t))) =
    SMul.smul (M := ℝ) a (Y (f (γ t)))
  exact ((mfderiv I J f (γ t)).map_smul a (X (γ t))).trans
    (congrArg (SMul.smul (M := ℝ) a) (hrelated (γ t)))

end IntegralCurve

section Cotangent

variable {E F H K M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

variable (e : Cotangent I M ≃ₘ^∞⟮cotangentModel I, cotangentModel J⟯ Cotangent J N)

/-- Evaluating the pushed-forward field at `e z` uses the derivative of `e` at `z`. -/
theorem transportCotangentField_related (X : Vector (cotangentModel I) (Cotangent I M))
    (z : Cotangent I M) :
    mfderiv (cotangentModel I) (cotangentModel J) e z (X z) =
      mfderiv (cotangentModel I) (cotangentModel J) e (e.symm (e z)) (X (e.symm (e z))) :=
  congrArg (fun w : Cotangent I M ↦
    (mfderiv (cotangentModel I) (cotangentModel J) e w (X w) : Phase F))
    (e.symm_apply_apply z).symm

/-- A cotangent diffeomorphism preserving the punctured bundle maps trajectories
of related vector fields to trajectories on the same set of times. -/
theorem isTrajectoryOn_comp_of_related
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {Y : Vector (cotangentModel J) (Cotangent J N)}
    (hrelated : ∀ z, mfderiv (cotangentModel I) (cotangentModel J) e z (X z) = Y (e z))
    {γ : ℝ → Cotangent I M} {S : Set ℝ} (hγ : isTrajectoryOn I X γ S) :
    isTrajectoryOn J Y (e ∘ γ) S := by
  intro t ht
  obtain ⟨hnt, hcurve⟩ := hγ t ht
  exact ⟨(hnonzero (γ t)).2 hnt,
    isMIntegralCurveAt_comp_of_related (e.mdifferentiable (by simp)) hrelated hcurve⟩

/-- Related fields on diffeomorphic cotangent bundles inherit stationarity or a
return trajectory at every point off the zero section. -/
theorem periodicOrStationary_of_related
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {Y : Vector (cotangentModel J) (Cotangent J N)}
    (hrelated : ∀ z, mfderiv (cotangentModel I) (cotangentModel J) e z (X z) = Y (e z))
    (hX : periodicOrStationary I X) : periodicOrStationary J Y := by
  intro w hw
  have he : Function.Surjective (e : Cotangent I M → Cotangent J N) := e.toEquiv.surjective
  obtain ⟨z, rfl⟩ := he w
  rcases hX z ((hnonzero z).1 hw) with hzero | ⟨T, hT, γ, hfirst, hlast, hγ⟩
  · left
    rw [← hrelated z, hzero, map_zero]
  · right
    exact ⟨T, hT, e ∘ γ, congrArg e hfirst, congrArg e hlast,
      isTrajectoryOn_comp_of_related e hnonzero hrelated hγ⟩

/-- The explicit pushed-forward field has the periodic-or-stationary property. -/
theorem periodicOrStationary_transportCotangentField
    (hnonzero : ∀ z, (e z).2 ≠ 0 ↔ z.2 ≠ 0)
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : periodicOrStationary I X) :
    periodicOrStationary J (fun w ↦
      mfderiv (cotangentModel I) (cotangentModel J) e (e.symm w) (X (e.symm w))) := by
  apply periodicOrStationary_of_related e hnonzero ?_ hX
  exact transportCotangentField_related e X

end Cotangent

end OMA.S_mo_473763

end

section

open Bundle FiberBundle Metric OMA.S_mo_473763
open scoped Bundle ContDiff Manifold

namespace TaghaviTransport

universe u v w

theorem periodicExample_to_type0 : periodicExample.{u, v, w} → periodicExample.{0, 0, 0} := by
  rintro ⟨E, H, M, gE, nE, fE, tH, I, bI, tM, cM, mM, sM, kM, h⟩
  letI := gE
  letI := nE
  letI := fE
  letI := tH
  letI := bI
  letI := tM
  letI := cM
  letI := mM
  letI := sM
  letI := kM
  rcases h with ⟨hNo, gM, hgM, X, hX, hP⟩
  letI := gM
  letI := hgM
  letI : Small.{0} M := (TaghaviUniverseAudit.small_of_connected_riemannian_manifold I).2.2
  let N := Shrink.{0} M
  let e : N ≃ₜ M := (Shrink.homeomorph M).symm
  letI : T2Space N := e.symm.t2Space
  letI : ConnectedSpace N := e.connectedSpace_iff.mpr inferInstance
  let W := Fin (Module.finrank ℝ E) → ℝ
  let L : W ≃L[ℝ] E :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      E ≃L[ℝ] W).symm
  obtain ⟨cN, hN, hcharts, hinverse, hsources⟩ := exists_transported_atlas I L.symm e
  letI := cN
  letI := hN
  let J := 𝓘(ℝ, W)
  have hforward (a q : N) : extChartAt I (e a) (e q) = L (extChartAt J a q) := by
    rw [hcharts a q, L.apply_symm_apply]
  have hbackward (a q : M) : extChartAt J (e.symm a) (e.symm q) = L.symm (extChartAt I a q) := by
    simpa only [e.apply_symm_apply] using hcharts (e.symm a) (e.symm q)
  have hinv (a : N) (v : W) :
      (extChartAt I (e a)).symm (L v) = e ((extChartAt J a).symm v) := by
    simpa only [e.apply_symm_apply, L.symm_symm] using (congrArg e (hinverse a v)).symm
  have hsrc (a q : N) : e q ∈ (chartAt H (e a)).source ↔ q ∈ (chartAt W a).source :=
    (by simpa only [extChartAt_source] using (hsources a q).symm)
  obtain ⟨hs, hd⟩ := regular_of_linear_chart_formula J I e e.continuous L.toContinuousLinearMap hforward
  obtain ⟨hs', hd'⟩ :=
    regular_of_linear_chart_formula I J e.symm e.symm.continuous L.symm.toContinuousLinearMap hbackward
  let d : N ≃ₘ⟮J, I⟯ M := ⟨e.toEquiv, hs, hs'⟩
  have htriv (a q : N) (hq : q ∈ (extChartAt J a).source) (v : W) :
      L ((trivializationAt W (TangentSpace J) a).symmL ℝ q v) =
        (trivializationAt E (TangentSpace I) (e a)).symmL ℝ (e q) (L v) :=
    HamiltonianDescent.FaseRiduzione.symmL_map L J I e hforward hinv hsrc a q
      (by simpa only [extChartAt_source] using hq) v
  have htriv' (a q : M) (hq : q ∈ (extChartAt I a).source) (v : E) :
      L.symm ((trivializationAt E (TangentSpace I) a).symmL ℝ q v) =
        (trivializationAt W (TangentSpace J) (e.symm a)).symmL ℝ (e.symm q) (L.symm v) := by
    have hinv' (p : M) (w : E) :
        (extChartAt J (e.symm p)).symm (L.symm w) = e.symm ((extChartAt I p).symm w) := by
      simpa only [e.apply_symm_apply, L.symm_symm, L.apply_symm_apply] using
        hinverse (e.symm p) (L.symm w)
    have hsrc' (p r : M) : e.symm r ∈ (chartAt W (e.symm p)).source ↔ r ∈ (chartAt H p).source := by
      simpa only [e.apply_symm_apply] using (hsrc (e.symm p) (e.symm r)).symm
    exact HamiltonianDescent.FaseRiduzione.symmL_map L.symm I J e.symm hbackward hinv' hsrc' a q
      (by simpa only [extChartAt_source] using hq) v
  refine ⟨W, W, N, inferInstance, inferInstance, inferInstance, inferInstance, J, inferInstance,
    inferInstance, cN, hN, inferInstance, inferInstance, ?_, ?_⟩
  · rintro ⟨gN, hgN, hEinstein⟩
    letI := gN
    letI := hgN
    have hsources' (a q : M) : q ∈ (extChartAt I a).source ↔
        e.symm q ∈ (extChartAt J (e.symm a)).source := by
      simpa only [e.apply_symm_apply] using (hsources (e.symm a) (e.symm q)).symm
    obtain ⟨gM', hgM', hInner'⟩ :=
      TaghaviMetricTransport.exists_transported_metric e.symm L.symm hs' hsources' htriv'
    letI := gM'
    letI := hgM'
    exact hNo ⟨gM', hgM', (HamiltonianTransport.einstein_iff (d := d.symm)
      (A := fun _ => L.symm) hd' (fun q u v => (hInner' q u v).symm)).mpr hEinstein⟩
  · obtain ⟨gN, hgN, hInner⟩ :=
      TaghaviMetricTransport.exists_transported_metric e L hs hsources htriv
    letI := gN
    letI := hgN
    obtain ⟨f, hf, hfs, hfc, hfn⟩ :=
      HamiltonianDescent.FaseRiduzione.exists_cotangentDiffeomorph L J I e hforward hinv hsrc
    have hHam (z : Cotangent J N) : hamiltonian I (f z) = hamiltonian J z := by
      rw [hf]
      exact HamiltonianTransport.hamiltonian_lift (d := d)
        (A := fun _ => L) hd (fun q u v => (hInner q u v).symm) z
    let Y : Vector (cotangentModel J) (Cotangent J N) := fun z =>
      mfderiv (cotangentModel I) (cotangentModel J) f.symm (f z) (X (f z))
    have hY (z : Cotangent J N) :
        mfderiv (cotangentModel J) (cotangentModel I) f z (Y z) = X (f z) := by
      have h := mfderiv_comp (f z) (f.mdifferentiable (by simp) (f.symm (f z)))
        (f.symm.mdifferentiable (by simp) (f z))
      rw [show (f : Cotangent J N → Cotangent I M) ∘ f.symm = id from funext f.apply_symm_apply,
        mfderiv_id, f.symm_apply_apply] at h
      exact (DFunLike.congr_fun h (X (f z))).symm
    have hfn' (z : Cotangent I M) : (f.symm z).2 ≠ 0 ↔ z.2 ≠ 0 := by
      exact (hfn (f.symm z)).symm.trans
        (Iff.of_eq (congrArg (fun w : Cotangent I M => w.2 ≠ 0) (f.apply_symm_apply z)))
    exact ⟨gN, hgN, Y, HamiltonianDescent.FaseRiduzione.obeys_of_cotangent_chart_map L J I f
      (fun a z hz => (hfs a z).mpr hz) hfc hHam hfn Y X hY hX,
      periodicOrStationary_transportCotangentField f.symm hfn' hP⟩

end TaghaviTransport

end

open Bundle Metric OMA.S_mo_473763
open scoped ContDiff Manifold

namespace OMA.R_mo_473763_R1

def H1 : Prop := ¬ periodicExample.{0, 0, 0}

def H2 : Prop :=
  ¬ admitsEinsteinMetric ((𝓡 2).prod (𝓡 1))
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)

def H3 : Prop :=
  let J := (𝓡 2).prod (𝓡 1)
  let M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  ∃ _g : RiemannianBundle (fun q : M ↦ TangentSpace J q),
    ∃ _ : IsContMDiffRiemannianBundle J ∞
        (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) (fun q : M ↦ TangentSpace J q),
      ∃ X : Vector (cotangentModel J) (Cotangent J M),
        obeysHamiltonianEquation J X ∧ compactOrbits J X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_473763.main := by
  intro hperiodic hnoEinstein hcompact
  refine ⟨fun h => hperiodic (TaghaviTransport.periodicExample_to_type0 h), ?_⟩
  letI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  letI : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  refine ⟨EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
    ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)),
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
    inferInstance, inferInstance, inferInstance, inferInstance, (𝓡 2).prod (𝓡 1),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  exact ⟨hnoEinstein, hcompact⟩

end OMA.R_mo_473763_R1

end

end OMAWrap_R1

-- === Shared H1/H3 prefix (H1[2:1646] == H3[2:1646]) + H1 + H3 ===
section OMAWrap_H1H3_Shared
open _root_ renaming TangentSpace → Tan
open _root_ renaming NormedAddCommGroup → NormedAdd
open _root_ renaming NormedSpace → NSpace
open _root_ renaming ModelWithCorners → CornerModel
open _root_ renaming T2Space → Hausdorff
open _root_ renaming TopologicalSpace → TopSpace
open _root_ renaming FiniteDimensional → FinDim
open _root_ renaming IsContMDiffRiemannianBundle → SmoothMetric
open _root_ renaming Bundle.RiemannianBundle → MetricBundle
open _root_ renaming EuclideanSpace → Euclidean
open _root_ renaming MDifferentiableAt → MfDiffAt
open _root_ renaming HasFDerivAt → HasFDeriv
open _root_ renaming DifferentiableAt → DiffAt
open _root_ renaming ContinuousAt → ContAt
open _root_ renaming Module.finrank → finRank
open _root_ renaming ContinuousLinearMap.id → clId
open _root_ renaming ContinuousLinearMap.ext → clExt
open _root_ renaming ContinuousMap.const → cConst
open _root_ renaming FiniteDimensional.complete → finComplete
open _root_ renaming Ring.inverse → ringInv
open _root_ renaming Filter.Eventually.of_forall → always
open _root_ renaming Function.comp_apply → compApply
section
open OMA.S_mo_473763.Type0Ricci
section
section
section
noncomputable section
noncomputable section
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Bundle
noncomputable section
noncomputable section
namespace OMA.CurvatureAlgebra3
open scoped BigOperators
set_option maxHeartbeats 1600000 in
theorem einstein_components
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (hfirst : ∀ i j k l, R i j k l = -R j i k l)
    (hlast : ∀ i j k l, R i j k l = -R i j l k)
    (hricci : ∀ j k, (∑ i : Fin 3, R i j k i) =
      c * (if j = k then 1 else 0)) :
    ∀ i j k l, R i j k l = (c / 2) *
      ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
       (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  have zero₁ (i k l : Fin 3) : R i i k l = 0 := by linarith [hfirst i i k l]
  have zero₂ (i j k : Fin 3) : R i j k k = 0 := by linarith [hlast i j k k]
  have f10 (k l) := hfirst 1 0 k l
  have f20 (k l) := hfirst 2 0 k l
  have f21 (k l) := hfirst 2 1 k l
  have g10 (i j) := hlast i j 1 0
  have g20 (i j) := hlast i j 2 0
  have g21 (i j) := hlast i j 2 1
  have h00 := hricci 0 0
  have h01 := hricci 0 1
  have h02 := hricci 0 2
  have h10 := hricci 1 0
  have h11 := hricci 1 1
  have h12 := hricci 1 2
  have h20 := hricci 2 0
  have h21 := hricci 2 1
  have h22 := hricci 2 2
  have hn02 : (0 : Fin 3) ≠ 2 := by decide
  have hn12 : (1 : Fin 3) ≠ 2 := by decide
  have hn20 : (2 : Fin 3) ≠ 0 := by decide
  have hn21 : (2 : Fin 3) ≠ 1 := by decide
  norm_num [Fin.sum_univ_three, hn02, hn12, hn20, hn21, zero₁, zero₂,
    f10, f20, f21, g10, g20, g21] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  have finTwo : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [finTwo] <;>
    norm_num [Fin.reduceFinMk, Fin.reduceOfNat, Fin.reduceEq, hn02, hn12, hn20, hn21,
      zero₁, zero₂, f10, f20, f21, g10, g20, g21] <;>
    linarith only [h00, h01, h02, h10, h11, h12, h20, h21, h22]
end OMA.CurvatureAlgebra3
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle VectorField
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
def HasConstantCurvatureTensor (kappa : ℝ) : Prop :=
  ∀ (q : M) (u v w : Tan I q),
    curvature I (extend E u) (extend E v) (extend E w) q =
      kappa • (inner ℝ v w • u - inner ℝ u w • v)
end OMA.S_mo_473763
noncomputable section
noncomputable section
noncomputable section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
section Tangent
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
def curvatureAt (q : M) (u v w : Tan I q) : Tan I q :=
  curvature I (extend E u) (extend E v) (extend E w) q
theorem curvatureAt_add_first {q : M} (u u' v w : Tan I q) :
    curvatureAt I q (u + u') v w = curvatureAt I q u v w + curvatureAt I q u' v w := by
  unfold curvatureAt
  trans curvature I ((extend E u : Vector I M) + extend E u') (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_add_eventually I u u')
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_add_first I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E u')
theorem curvatureAt_smul_first {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q (c • u) v w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (c • (extend E u : Vector I M)) (extend E v) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (tangent_extend_smul_eventually I c u)
      (EventuallyEq.refl _ _) (EventuallyEq.refl _ _)
  · exact curvature_smul_first I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_second {q : M} (u v v' w : Tan I q) :
    curvatureAt I q u (v + v') w = curvatureAt I q u v w + curvatureAt I q u v' w := by
  unfold curvatureAt
  trans curvature I (extend E u) ((extend E v : Vector I M) + extend E v') (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_add_eventually I v v') (EventuallyEq.refl _ _)
  · exact curvature_add_second I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E v')
theorem curvatureAt_smul_second {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q u (c • v) w = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (c • (extend E v : Vector I M)) (extend E w) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (tangent_extend_smul_eventually I c v) (EventuallyEq.refl _ _)
  · exact curvature_smul_second I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
theorem curvatureAt_add_third {q : M} (u v w w' : Tan I q) :
    curvatureAt I q u v (w + w') = curvatureAt I q u v w + curvatureAt I q u v w' := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) ((extend E w : Vector I M) + extend E w') q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_add_eventually I w w')
  · exact curvature_add_third I (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
      (contMDiffAt_extend I E w) (contMDiffAt_extend I E w')
theorem curvatureAt_smul_third {q : M} (c : ℝ) (u v w : Tan I q) :
    curvatureAt I q u v (c • w) = c • curvatureAt I q u v w := by
  unfold curvatureAt
  trans curvature I (extend E u) (extend E v) (c • (extend E w : Vector I M)) q
  · exact curvature_congr_of_eventuallyEq I (EventuallyEq.refl _ _)
      (EventuallyEq.refl _ _) (tangent_extend_smul_eventually I c w)
  · exact curvature_smul_third I (f := fun _ => c) contMDiffAt_const (contMDiffAt_extend I E u)
      (contMDiffAt_extend I E v) (contMDiffAt_extend I E w)
def curvatureAtLinear (q : M) :
    Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] Tan I q where
  toFun u :=
    { toFun := fun v =>
        { toFun := curvatureAt I q u v
          map_add' := curvatureAt_add_third I u v
          map_smul' := fun c w => curvatureAt_smul_third I c u v w }
      map_add' := by intro v v'; ext w; exact curvatureAt_add_second I u v v' w
      map_smul' := by intro c v; ext w; exact curvatureAt_smul_second I c u v w }
  map_add' := by intro u u'; ext v w; exact curvatureAt_add_first I u u' v w
  map_smul' := by intro c u; ext v w; exact curvatureAt_smul_first I c u v w
@[simp]
theorem curvatureAtLinear_apply (q : M) (u v w : Tan I q) :
    curvatureAtLinear I q u v w = curvature I (extend E u) (extend E v) (extend E w) q := rfl
end Tangent
section LinearAlgebra
variable {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
def spaceFormCurvatureLinear (κ : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V where
  toFun u :=
    { toFun := fun v =>
        { toFun := fun w => κ • (inner ℝ v w • u - inner ℝ u w • v)
          map_add' := by intro w w'; simp [inner_add_right, add_smul, smul_add] <;> module
          map_smul' := by intro c w; simp [real_inner_smul_right, smul_sub, mul_smul] <;> module }
      map_add' := by intro v v'; ext w; simp [inner_add_left, add_smul, smul_add] <;> module
      map_smul' := by intro c v; ext w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module }
  map_add' := by intro u u'; ext v w; simp [inner_add_left, add_smul, smul_add] <;> module
  map_smul' := by intro c u; ext v w; simp [real_inner_smul_left, smul_sub, mul_smul] <;> module
@[simp]
theorem spaceFormCurvatureLinear_apply (κ : ℝ) (u v w : V) :
    spaceFormCurvatureLinear κ u v w = κ • (inner ℝ v w • u - inner ℝ u w • v) := rfl
theorem trilinear_eq_of_orthonormal_components {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V)
    {R S : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V}
    (h : ∀ i j k l, inner ℝ (R (b i) (b j) (b k)) (b l) =
      inner ℝ (S (b i) (b j) (b k)) (b l)) : R = S := by
  apply b.toBasis.ext
  intro i
  apply b.toBasis.ext
  intro j
  apply b.toBasis.ext
  intro k
  apply b.repr.injective
  ext l
  simpa only [OrthonormalBasis.repr_apply_apply, real_inner_comm,
    OrthonormalBasis.coe_toBasis] using h i j k l
theorem spaceFormCurvatureLinear_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) (κ : ℝ) (i j k l : ι) :
    inner ℝ (spaceFormCurvatureLinear κ (b i) (b j) (b k)) (b l) =
      κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
        - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)) := by
  simp only [spaceFormCurvatureLinear_apply, inner_sub_left, real_inner_smul_left,
    b.inner_eq_ite]
end LinearAlgebra
section TangentConsequence
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem curvature_eq_spaceForm_of_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : M) (b : OrthonormalBasis ι ℝ (Tan I q)) (κ : ℝ)
    (h : ∀ i j k l,
      inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l) =
        κ * ((if j = k then (1 : ℝ) else 0) * (if i = l then (1 : ℝ) else 0)
          - (if i = k then (1 : ℝ) else 0) * (if j = l then (1 : ℝ) else 0)))
    (u v w : Tan I q) :
    curvature I (extend E u) (extend E v) (extend E w) q =
      κ • (inner ℝ v w • u - inner ℝ u w • v) := by
  have he : curvatureAtLinear I q = spaceFormCurvatureLinear κ := by
    apply trilinear_eq_of_orthonormal_components b
    intro i j k l
    rw [curvatureAtLinear_apply, spaceFormCurvatureLinear_components]
    exact h i j k l
  change curvatureAtLinear I q u v w = spaceFormCurvatureLinear κ u v w
  rw [he]
end TangentConsequence
end OMA.S_mo_473763
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
def stdOrthonormalBasisThree (hdim : finRank ℝ E = 3) (q : M) :
    OrthonormalBasis (Fin 3) ℝ (Tan I q) :=
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  (stdOrthonormalBasis ℝ (Tan I q)).reindex
    (finCongr (show finRank ℝ (Tan I q) = 3 from hdim))
theorem ricci_eq_sum_std_three (hdim : finRank ℝ E = 3)
    (q : M) (u v : Tan I q) :
    ricci I q u v = ∑ i : Fin 3,
      inner ℝ (stdOrthonormalBasisThree I hdim q i)
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E u) (extend E v) q) := by
  classical
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  unfold ricci stdOrthonormalBasisThree
  simp only [OrthonormalBasis.reindex_apply]
  exact ((finCongr (show finRank ℝ (Tan I q) = 3 from hdim)).symm.sum_comp
    (fun i => inner ℝ (stdOrthonormalBasis ℝ (Tan I q) i)
      (curvature I (extend E (stdOrthonormalBasis ℝ (Tan I q) i))
        (extend E u) (extend E v) q))).symm
theorem einstein_components_std_three (hdim : finRank ℝ E = 3)
    (c : ℝ)
    (hc : ∀ (q : M) (u v : Tan I q), ricci I q u v = c * inner ℝ u v)
    (q : M) :
    ∀ i j k l : Fin 3,
      inner ℝ
        (curvature I (extend E (stdOrthonormalBasisThree I hdim q i))
          (extend E (stdOrthonormalBasisThree I hdim q j))
          (extend E (stdOrthonormalBasisThree I hdim q k)) q)
        (stdOrthonormalBasisThree I hdim q l) = (c / 2) *
          ((if j = k then 1 else 0) * (if i = l then 1 else 0) -
           (if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
  let b := stdOrthonormalBasisThree I hdim q
  let R := fun i j k l : Fin 3 =>
    inner ℝ (curvature I (extend E (b i)) (extend E (b j)) (extend E (b k)) q) (b l)
  have hs (i : Fin 3) : CMDiffAt ∞ (T% (extend E (b i))) q :=
    FiberBundle.contMDiffAt_extend I E (k := ∞) (b i)
  have hfirst : ∀ i j k l, R i j k l = -R j i k l := by
    intro i j k l
    dsimp only [R]
    rw [curvature_skew_left I (hs i) (hs j) ((hs k).mdifferentiableAt (by simp)),
      inner_neg_left]
  have hlast : ∀ i j k l, R i j k l = -R i j l k := by
    intro i j k l
    have h := curvature_inner_skew_last I (hs i) (hs j) (hs k) (hs l)
    rw [FiberBundle.extend_apply_self, FiberBundle.extend_apply_self] at h
    exact h.trans (congrArg Neg.neg (real_inner_comm _ _))
  have hr : ∀ j k, (∑ i : Fin 3, R i j k i) = c * (if j = k then 1 else 0) := by
    intro j k
    calc
      (∑ i : Fin 3, R i j k i) = ricci I q (b j) (b k) := by
        rw [ricci_eq_sum_std_three I hdim]
        apply Finset.sum_congr rfl
        intro i hi
        exact real_inner_comm _ _
      _ = c * inner ℝ (b j) (b k) := hc q (b j) (b k)
      _ = c * (if j = k then 1 else 0) := by rw [b.inner_eq_ite]
  exact OMA.CurvatureAlgebra3.einstein_components R c hfirst hlast hr
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem hasConstantCurvatureTensor_of_ricci_eq
    (hdim : finRank ℝ E = 3) (c : ℝ)
    (hc : ∀ (q : M) (u v : Tan I q),
      ricci I q u v = c * inner ℝ u v) :
    HasConstantCurvatureTensor (M := M) I (c / 2) := by
  intro q u v w
  exact curvature_eq_spaceForm_of_components I q
    (stdOrthonormalBasisThree I hdim q) (c / 2)
    (einstein_components_std_three I hdim c hc q) u v w
end OMA.S_mo_473763
end
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem HasConstantCurvatureTensor.apply_fields {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := M) I κ)
    {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q =
      κ • (inner ℝ (Y q) (Z q) • X q - inner ℝ (X q) (Z q) • Y q) := by
  rw [curvature_eq_extend I hX hY hZ]
  exact hκ q (X q) (Y q) (Z q)
end OMA.S_mo_473763
end
end
end
end
end
end
end
end
end
end
end
section
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle Manifold ContDiff Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
  {ι : Type*} [Fintype ι]
  {S : ι → Vector I M} {Y : Vector I M} {U : Set M} {q : M}
theorem contMDiffAt_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (hY : CMDiffAt ∞ (T% Y) q) (i : ι) :
    CMDiffAt ∞ (fun p => hS.coeff i p (Y p)) q := by
  classical
  let G : M → Matrix ι ι ℝ := fun p => Matrix.gram ℝ (fun j => S j p)
  let K : M → ι → ℝ := fun p j => inner ℝ (Y p) (S j p)
  have hSq (j : ι) : CMDiffAt ∞ (T% (S j)) q := hS.contMDiffAt hU hq j
  have hG : ∀ j k, CMDiffAt ∞ (fun p => G p j k) q :=
    fun j k => contMDiffAt_inner_vector I (hSq j) (hSq k)
  have hK : ∀ j, CMDiffAt ∞ (fun p => K p j) q :=
    fun j => contMDiffAt_inner_vector I hY (hSq j)
  have hdet : (G q).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hS.linearIndependent hq)
  have hsol : CMDiffAt ∞ (fun p => ((G p)⁻¹ *ᵥ K p) i) q := by
    change CMDiffAt ∞ (fun p => ∑ j, (G p)⁻¹ i j * K p j) q
    exact ContMDiffAt.sum fun j _ =>
      (Type0GramRegularity.contMDiffAt_inverse hG hdet i j).mul (hK j)
  apply hsol.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  rw [hS.coeff_apply_of_mem hp Y i]
  have hpair := Type0GramRegularity.gram_inv_mul_pairings (hS.toBasisAt hp) (Y p)
  simpa only [G, K, Matrix.gram, IsLocalFrameOn.toBasisAt_coe] using (congrFun hpair i).symm
theorem contMDiffAt_connection_coeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) (hq : q ∈ U)
    (i j k : ι) :
    CMDiffAt ∞ (fun p => hS.coeff k p (connection I (S i) (S j) p)) q :=
  contMDiffAt_coeff I hS hU hq
    (connection_contMDiffAt I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)) k
variable {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem contDiff_connection_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j k : ι) :
    ContDiff ℝ ∞ (fun x => hS.coeff k (q x) (connection I (S i) (S j) (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_connection_coeff I hS hU (himage x) i j k).comp x (hq x)).contDiffAt
theorem contDiff_metric_coeff_comp
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    (q : C → M) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himage : ∀ x, q x ∈ U) (i j : ι) :
    ContDiff ℝ ∞ (fun x => inner ℝ (S i (q x)) (S j (q x))) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contMDiffAt_inner_vector I (hS.contMDiffAt hU (himage x) i)
    (hS.contMDiffAt hU (himage x) j)).comp x (hq x)).contDiffAt
end OMA.LocalFrameRegularity
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_sum_right {ι : Type*} (s : Finset ι)
    (Y : ι → Vector I M) {X : Vector I M} {q : M}
    (hX : MDiffAt (T% X) q)
    (hY : ∀ i ∈ s, MDiffAt (T% (Y i)) q) :
    connection I X (fun p => ∑ i ∈ s, Y i p) q =
      ∑ i ∈ s, connection I X (Y i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def] using connection_zero_right I hX
  | insert i s hi ih =>
      have hYi := hY i (Finset.mem_insert_self i s)
      have hYs : ∀ j ∈ s, MDiffAt (T% (Y j)) q :=
        fun j hj => hY j (Finset.mem_insert_of_mem hj)
      have hsum : MDiffAt (T% (fun p => ∑ j ∈ s, Y j p)) q :=
        MDifferentiableAt.sum_section hYs
      simp only [Finset.sum_insert hi]
      simpa only [Pi.add_def, ih hYs] using connection_add_right I hX hYi hsum
variable {ι : Type*} [Fintype ι]
theorem connection_eq_sum_frame_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) :
    connection I X Y q = ∑ i, (
      (hS.coeff i q (Y q)) • connection I X (S i) q +
        (mvfderiv I (fun p => hS.coeff i p (Y p)) q (X q)) • S i q) := by
  let c : ι → M → ℝ := fun i p => hS.coeff i p (Y p)
  have hSd : ∀ i, MDiffAt (T% (S i)) q :=
    fun i => (hS.contMDiffAt hU hq i).mdifferentiableAt (by simp)
  have hc : ∀ i, MDiffAt (c i) q := hcoeff
  have hsmul : ∀ i, MDiffAt (T% (c i • S i)) q :=
    fun i => (hc i).smul_section (hSd i)
  have hdecomp : Y =ᶠ[𝓝 q] (fun p => ∑ i, c i p • S i p) :=
    hS.eventually_eq_sum_coeff_smul Y (hU.mem_nhds hq)
  calc
    connection I X Y q = connection I X (fun p => ∑ i, c i p • S i p) q :=
      connection_congr_of_eventuallyEq I (Filter.EventuallyEq.refl _ _) hdecomp
    _ = ∑ i, connection I X (c i • S i) q :=
      connection_sum_right I Finset.univ (fun i => c i • S i) hX
        (fun i _ => hsmul i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact connection_smul_right I hX (hSd i) (hc i)
open scoped Classical in
theorem localFrame_coeff_self
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    {q : M} (hq : q ∈ U) (k j : ι) :
    hS.coeff k q (S j q) = if j = k then 1 else 0 := by
  classical
  rw [hS.coeff_apply_of_mem hq (S j) k, ← hS.toBasisAt_coe hq j,
    Module.Basis.repr_self]
  exact Finsupp.single_apply
theorem connection_coeff_of_coeff_differentiable
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hcoeff : ∀ i, MDiffAt (fun p => hS.coeff i p (Y p)) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  classical
  rw [connection_eq_sum_frame_of_coeff_differentiable I hS hU hq hX hcoeff,
    map_sum]
  simp only [map_add, map_smul, smul_eq_mul, localFrame_coeff_self I hS hq,
    Finset.sum_add_distrib]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _
theorem connection_coeff_in_localFrame
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {X Y : Vector I M} (hX : MDiffAt (T% X) q)
    (hY : CMDiffAt ∞ (T% Y) q) (k : ι) :
    hS.coeff k q (connection I X Y q) =
      mvfderiv I (fun p => hS.coeff k p (Y p)) q (X q) +
        ∑ j, hS.coeff k q (connection I X (S j) q) * hS.coeff j q (Y q) := by
  apply connection_coeff_of_coeff_differentiable I hS hU hq hX
  intro i
  exact (OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hq hY i).mdifferentiableAt
    (by simp)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M => Tan I x)]
  [SmoothMetric I ∞ E (fun x : M => Tan I x)]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']
theorem contMDiffAt_localFrame_transition
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V) (a : ι) (j : ι') :
    CMDiffAt ∞ (fun p => hS.coeff a p (T j p)) q :=
  OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hqU
    (hT.contMDiffAt hV hqV j) a
theorem connection_coeff_change_of_localFrame
    {S : ι → Vector I M} {T : ι' → Vector I M} {U V : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
    (hU : IsOpen U) (hV : IsOpen V) {q : M}
    (hqU : q ∈ U) (hqV : q ∈ V)
    {X : Vector I M} (hX : MDiffAt (T% X) q) (a : ι) (j : ι') :
    mvfderiv I (fun p => hS.coeff a p (T j p)) q (X q) +
        (∑ b, hS.coeff a q (connection I X (S b) q) *
          hS.coeff b q (T j q)) =
      ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
  calc
    _ = hS.coeff a q (connection I X (T j) q) :=
      (connection_coeff_in_localFrame I hS hU hqU hX
        (hT.contMDiffAt hV hqV j) a).symm
    _ = ∑ b, hS.coeff a q (T b q) *
        hT.coeff b q (connection I X (T j) q) := by
      have h := congrArg (hS.coeff a q)
        (hT.coeff_sum_eq (connection I X (T j)) hqV)
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.LocalFrameRegularity
open Bundle FiberBundle Set Filter Topology
open scoped Bundle Manifold ContDiff
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem fderiv_scalar_comp
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MfDiffAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MfDiffAt 𝓘(ℝ, C) I q x) (u : C) :
    fderiv ℝ (fun y => f (q y)) x u =
      mvfderiv I f (q x) (mfderiv 𝓘(ℝ, C) I q x u) := by
  have h := mvfderiv_comp_apply x hf hq u
  have hm : mvfderiv 𝓘(ℝ, C) (fun y => f (q y)) x u =
      fderiv ℝ (fun y => f (q y)) x u := by
    change mfderiv 𝓘(ℝ, C) 𝓘(ℝ, ℝ) (fun y => f (q y)) x u = _
    rw [mfderiv_eq_fderiv]
    rfl
  exact hm.symm.trans h
theorem fderiv_scalar_comp_of_mfderiv_eq
    {f : M → ℝ} {q : C → M} {x : C}
    (hf : MfDiffAt I 𝓘(ℝ, ℝ) f (q x))
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (u : C) (v : Tan I (q x))
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = v) :
    fderiv ℝ (fun y => f (q y)) x u = mvfderiv I f (q x) v := by
  rw [fderiv_scalar_comp I hf hq u, hdir]
end OMA.LocalFrameRegularity
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M => Tan I x)]
  [SmoothMetric I ∞ E (fun x : M => Tan I x)]
  {ι : Type*} [Fintype ι]
theorem connection_coeff_symm_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (connection I (S i) (S j) q) =
      hS.coeff k q (connection I (S j) (S i) q) := by
  have h := connection_torsion_free I
    ((hS.contMDiffAt hU hq i).mdifferentiableAt (by simp))
    ((hS.contMDiffAt hU hq j).mdifferentiableAt (by simp))
  rw [hcomm] at h
  rw [sub_eq_zero.mp h]
theorem metric_coeff_deriv
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l : ι) :
    mvfderiv I (fun p => inner ℝ (S j p) (S l p)) q (S i q) =
      (∑ m, hS.coeff m q (connection I (S i) (S j) q) *
        inner ℝ (S m q) (S l q)) +
      ∑ m, hS.coeff m q (connection I (S i) (S l) q) *
        inner ℝ (S j q) (S m q) := by
  have hd (a : ι) := (hS.contMDiffAt hU hq a).mdifferentiableAt (by simp)
  rw [connection_metric_compatible I (hd i) (hd j) (hd l)]
  conv_lhs =>
    rw [hS.coeff_sum_eq (connection I (S i) (S j)) hq,
      hS.coeff_sum_eq (connection I (S i) (S l)) hq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
theorem curvature_coeff_of_commuting
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0) :
    hS.coeff k q (curvature I (S i) (S j) (S l) q) =
      mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      ∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q) := by
  have hs (a : ι) := hS.contMDiffAt hU hq a
  have hd (a : ι) := (hs a).mdifferentiableAt (by simp)
  have hcoeff (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) q :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hq a b c).mdifferentiableAt
      (by simp)
  have hbr := (contMDiffAt_mlieBracket_vector I (hs i) (hs j)).mdifferentiableAt (by simp)
  have hzero : connection I (mlieBracket I (S i) (S j)) (S l) q = 0 := by
    exact (connection_congr_left I (X' := 0) hbr
      (mdifferentiableAt_zeroSection ..) (hd l) hcomm).trans (connection_zero_left I (hd l))
  rw [curvature, hzero, sub_zero, map_sub,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd i) (hcoeff j l) k,
    connection_coeff_of_coeff_differentiable I hS hU hq (hd j) (hcoeff i l) k]
  ring
open scoped Classical in
theorem connection_coeff_curvature_eq_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : M} (hq : q ∈ U) (i j l k : ι)
    (hcomm : mlieBracket I (S i) (S j) q = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    mvfderiv I (fun p => hS.coeff k p (connection I (S j) (S l) p)) q (S i q) -
      mvfderiv I (fun p => hS.coeff k p (connection I (S i) (S l) p)) q (S j q) +
      (∑ m, hS.coeff k q (connection I (S i) (S m) q) *
        hS.coeff m q (connection I (S j) (S l) q)) -
      (∑ m, hS.coeff k q (connection I (S j) (S m) q) *
        hS.coeff m q (connection I (S i) (S l) q)) =
      κ * (inner ℝ (S j q) (S l q) * (if i = k then 1 else 0) -
        inner ℝ (S i q) (S l q) * (if j = k then 1 else 0)) := by
  classical
  rw [← curvature_coeff_of_commuting I hS hU hq i j l k hcomm,
    hκ.apply_fields I (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)
      (hS.contMDiffAt hU hq l)]
  simp only [map_smul, map_sub, smul_eq_mul, localFrame_coeff_self I hS hq]
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun p : M => Tan I p)]
  [SmoothMetric I ∞ E (fun p : M => Tan I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAdd C] [NSpace ℝ C]
theorem metric_coeff_deriv_comp
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (i j l : ι) (u : C)
    (hdir : mfderiv 𝓘(ℝ, C) I q x u = S i (q x)) :
    fderiv ℝ (fun y => inner ℝ (S j (q y)) (S l (q y))) x u =
      (∑ m, hS.coeff m (q x) (connection I (S i) (S j) (q x)) *
        inner ℝ (S m (q x)) (S l (q x))) +
      ∑ m, hS.coeff m (q x) (connection I (S i) (S l) (q x)) *
        inner ℝ (S j (q x)) (S m (q x)) := by
  have hf := (contMDiffAt_inner_vector I (hS.contMDiffAt hU hx j)
    (hS.contMDiffAt hU hx l)).mdifferentiableAt (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I hf hq u
    (S i (q x)) hdir]
  exact metric_coeff_deriv I hS hU hx i j l
open scoped Classical in
theorem connection_coeff_curvature_comp_of_constant
    {S : ι → Vector I M} {U : Set M} (hS : IsLocalFrameOn I E ∞ S U)
    (hU : IsOpen U) {q : C → M} {x : C} (hx : q x ∈ U)
    (hq : MfDiffAt 𝓘(ℝ, C) I q x)
    (i j l k : ι) (u v : C)
    (hu : mfderiv 𝓘(ℝ, C) I q x u = S i (q x))
    (hv : mfderiv 𝓘(ℝ, C) I q x v = S j (q x))
    (hcomm : mlieBracket I (S i) (S j) (q x) = 0)
    {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S j) (S l) (q y))) x u -
      fderiv ℝ (fun y => hS.coeff k (q y) (connection I (S i) (S l) (q y))) x v +
      (∑ m, hS.coeff k (q x) (connection I (S i) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S j) (S l) (q x))) -
      (∑ m, hS.coeff k (q x) (connection I (S j) (S m) (q x)) *
        hS.coeff m (q x) (connection I (S i) (S l) (q x))) =
      κ * (inner ℝ (S j (q x)) (S l (q x)) * (if i = k then 1 else 0) -
        inner ℝ (S i (q x)) (S l (q x)) * (if j = k then 1 else 0)) := by
  have hf (a b c : ι) : MDiffAt
      (fun p => hS.coeff c p (connection I (S a) (S b) p)) (q x) :=
    (OMA.LocalFrameRegularity.contMDiffAt_connection_coeff I hS hU hx a b c).mdifferentiableAt
      (by simp)
  rw [OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf j l k) hq u
      (S i (q x)) hu,
    OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I (hf i l k) hq v
      (S j (q x)) hv]
  exact connection_coeff_curvature_eq_of_constant I hS hU hx i j l k hcomm hκ
end OMA.S_mo_473763
end
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun p : M => Tan I p)]
  [SmoothMetric I ∞ E (fun p : M => Tan I p)]
  {ι : Type*} [Fintype ι]
theorem connection_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) :
    connection I X Y p =
      ∑ i, hS.coeff i p (X p) • connection I (S i) Y p := by
  let L := TensorialAt.mkHom (fun Z => connection I Z Y p) p
    (connection_tensorial_left I hY)
  have hLX : L (X p) = connection I X Y p :=
    (connection_tensorial_left I hY).mkHom_apply hX
  have hLS (i : ι) : L (S i p) = connection I (S i) Y p :=
    (connection_tensorial_left I hY).mkHom_apply
      ((hS.contMDiffAt hU hp i).mdifferentiableAt (by simp))
  have h := congrArg L (hS.coeff_sum_eq X hp)
  simpa only [map_sum, map_smul, hLX, hLS] using h
theorem connection_coeff_direction_expansion
    {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {p : M} (hp : p ∈ U) {X Y : Vector I M}
    (hX : MDiffAt (T% X) p) (hY : MDiffAt (T% Y) p) (k : ι) :
    hS.coeff k p (connection I X Y p) =
      ∑ i, hS.coeff i p (X p) * hS.coeff k p (connection I (S i) Y p) := by
  rw [connection_direction_expansion I hS hU hp hX hY, map_sum]
  simp only [map_smul, smul_eq_mul]
end OMA.S_mo_473763
end
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem ricci_smul_left (q : M) (r : ℝ) (u v : Tan I q) :
    ricci I q (r • u) v = r * ricci I q u v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    Finset.mul_sum]
theorem ricci_smul_right (q : M) (r : ℝ) (u v : Tan I q) :
    ricci I q u (r • v) = r * ricci I q u v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_smul, LinearMap.smul_apply, real_inner_smul_right,
    Finset.mul_sum]
theorem ricci_add_left (q : M) (u u' v : Tan I q) :
    ricci I q (u + u') v = ricci I q u v + ricci I q u' v := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_add, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]
theorem ricci_add_right (q : M) (u v v' : Tan I q) :
    ricci I q u (v + v') = ricci I q u v + ricci I q u v' := by
  unfold ricci
  simp only [← curvatureAtLinear_apply, map_add, LinearMap.add_apply, inner_add_right,
    Finset.sum_add_distrib]
def cotangentScale (r : ℝ) (z : Cotangent I M) : Cotangent I M :=
  ⟨z.1, r • z.2⟩
@[simp] theorem cotangentScale_base (r : ℝ) (z : Cotangent I M) :
    (cotangentScale I r z).1 = z.1 := rfl
@[simp] theorem cotangentScale_covector (r : ℝ) (z : Cotangent I M) :
    (cotangentScale I r z).2 = r • z.2 := rfl
theorem hamiltonian_cotangentScale (r : ℝ) (hr : r ≠ 0) (z : Cotangent I M) :
    hamiltonian I (cotangentScale I r z) = hamiltonian I z := by
  unfold cotangentScale hamiltonian
  simp only [map_smul, ricci_smul_left, ricci_smul_right,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero hr hr)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.CoordinateEuler
open OMA.S_mo_473763 Filter
open scoped Topology
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def liouville (z v : Phase E) : ℝ := z.2 v.1
@[simp] theorem omega_apply (v w : Phase E) :
    omega v w = w.2 v.1 - v.2 w.1 := rfl
@[simp] theorem omega_zero : omega (0 : Phase E) = 0 := by
  apply clExt
  intro v
  simp [omega_apply]
theorem omega_injective : Function.Injective (omega : Phase E → Phase E →L[ℝ] ℝ) := by
  intro v w h
  have hf (p : E →L[ℝ] ℝ) : p v.1 = p w.1 := by
    have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L (0, p)) h
    simpa only [omega_apply, map_zero, sub_zero] using he
  have hfst : v.1 = w.1 := by
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro p
    simp only [map_sub, hf p, sub_self]
  have hsnd : v.2 = w.2 := by
    apply clExt
    intro u
    have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L (u, 0)) h
    simpa only [omega_apply, zero_apply, zero_sub, neg_inj] using he
  exact Prod.ext hfst hsnd
theorem radial_derivative_zero {H : Phase E → ℝ} {z : Phase E}
    {L : Phase E →L[ℝ] ℝ} (hH : HasFDeriv H L z)
    (hhom : ∀ r : ℝ, 0 < r → H (z.1, r • z.2) = H z) :
    L (0, z.2) = 0 := by
  have hc : HasDerivAt (fun r : ℝ => (z.1, r • z.2)) (0, z.2) 1 := by
    convert (hasDerivAt_const (1 : ℝ) z.1).prodMk
      ((hasDerivAt_id (1 : ℝ)).smul_const z.2) using 1 <;> simp
  have hd : HasDerivAt (fun r : ℝ => H (z.1, r • z.2)) (L (0, z.2)) 1 := by
    have h := hH.comp_hasDerivAt_of_eq 1 hc (by simp)
    simpa only [Function.comp_def] using h
  have he : (fun r : ℝ => H z) =ᶠ[𝓝 (1 : ℝ)] (fun r => H (z.1, r • z.2)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact (hhom r hr).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const (1 : ℝ) (H z))
theorem liouville_hamiltonian_vector_zero {H : Phase E → ℝ} {z v : Phase E}
    (hH : HasFDeriv H (omega v) z)
    (hhom : ∀ r : ℝ, 0 < r → H (z.1, r • z.2) = H z) :
    liouville z v = 0 := by
  have h := radial_derivative_zero hH hhom
  simpa only [omega_apply, map_zero, sub_zero, liouville] using h
end OMA.CoordinateEuler
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_snd (a z : Cotangent I M) :
    (extChartAt (cotangentModel I) a z).2 =
      z.2.comp ((trivializationAt E (Tan I) a.1).symmL ℝ z.1) := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates]
theorem cotangent_extChartAt_eval (a z : Cotangent I M)
    (hz : z.1 ∈ (chartAt H a.1).source) (v : Tan I z.1) :
    (extChartAt (cotangentModel I) a z).2
      (mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1 v) = z.2 v := by
  rw [cotangent_extChartAt_snd]
  change z.2 ((trivializationAt E (Tan I) a.1).symmL ℝ z.1
    ((mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1 : Tan I z.1 →L[ℝ] E) v)) = z.2 v
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hz]
  exact congrArg z.2 (Trivialization.symmL_continuousLinearMapAt
    (trivializationAt E (Tan I) a.1) hz v)
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
abbrev baseProj : Cotangent I M → M := Bundle.TotalSpace.proj
def liouville (z : Cotangent I M)
    (V : Tan (cotangentModel I) z) : ℝ :=
  z.2 (mfderiv (cotangentModel I) I (baseProj I) z V)
theorem cotangent_extChartAt_fst (a z : Cotangent I M) :
    (extChartAt (cotangentModel I) a z).1 = extChartAt I a.1 z.1 := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]
theorem cotangent_extChartAt_source (a z : Cotangent I M) :
    z ∈ (extChartAt (cotangentModel I) a).source ↔
      z.1 ∈ (chartAt H a.1).source := by
  rw [FiberBundle.extChartAt]
  simp [hom_trivializationAt_apply]
theorem mfderiv_cotangent_extChartAt_fst (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source)
    (V : Tan (cotangentModel I) z) :
    (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) z V).1 =
    mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1
      (mfderiv (cotangentModel I) I (baseProj I) z V) := by
  have hzbase := (cotangent_extChartAt_source I a z).mp hz
  have hbase := mdifferentiableAt_extChartAt (I := I) hzbase
  have hchart : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) z :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hz)
  have hproj : MfDiffAt (cotangentModel I) I (baseProj I) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 1)).mdifferentiableAt one_ne_zero
  have heq : Prod.fst ∘ (extChartAt (cotangentModel I) a) =
      (extChartAt I a.1) ∘ baseProj I := funext (cotangent_extChartAt_fst I a)
  have hfst : MfDiffAt 𝓘(ℝ, Phase E) 𝓘(ℝ, E)
      (Prod.fst : Phase E → E) (extChartAt (cotangentModel I) a z) :=
    differentiableAt_fst.mdifferentiableAt
  let Dc : Tan (cotangentModel I) z →L[ℝ] Phase E :=
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a) z
  let Db : Tan I z.1 →L[ℝ] E :=
    mfderiv I 𝓘(ℝ, E) (extChartAt I a.1) z.1
  let Dp : Tan (cotangentModel I) z →L[ℝ] Tan I z.1 :=
    mfderiv (cotangentModel I) I (baseProj I) z
  change (Dc V).1 = Db (Dp V)
  have hleft :
      (mfderiv (cotangentModel I) 𝓘(ℝ, E)
        (Prod.fst ∘ extChartAt (cotangentModel I) a) z :
        Tan (cotangentModel I) z →L[ℝ] E) =
      (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).comp Dc := by
    have h := mfderiv_comp (I := cotangentModel I) (I' := 𝓘(ℝ, Phase E))
      (I'' := 𝓘(ℝ, E)) z hfst hchart
    simpa only [Dc, mfderiv_eq_fderiv, fderiv_fst] using! h
  have hright :
      (mfderiv (cotangentModel I) 𝓘(ℝ, E)
        ((extChartAt I a.1) ∘ baseProj I) z :
        Tan (cotangentModel I) z →L[ℝ] E) = Db.comp Dp :=
    mfderiv_comp z hbase hproj
  rw [heq] at hleft
  rw [hright] at hleft
  exact congrArg (fun D : Tan (cotangentModel I) z →L[ℝ] E => D V)
    hleft.symm
theorem liouville_eq_coordinate (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source)
    (V : Tan (cotangentModel I) z) :
    liouville I z V =
      (extChartAt (cotangentModel I) a z).2
        (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
          (extChartAt (cotangentModel I) a) z V).1 := by
  rw [mfderiv_cotangent_extChartAt_fst I a z hz V,
    cotangent_extChartAt_eval I a z ((cotangent_extChartAt_source I a z).mp hz)]
  rfl
theorem cotangent_extChartAt_smul (a z : Cotangent I M) (r : ℝ) :
    extChartAt (cotangentModel I) a (⟨z.1, r • z.2⟩ : Cotangent I M) =
      ((extChartAt (cotangentModel I) a z).1,
        r • (extChartAt (cotangentModel I) a z).2) := by
  apply Prod.ext
  · simp only [cotangent_extChartAt_fst]
  · simp only [cotangent_extChartAt_snd, ContinuousLinearMap.smul_comp]
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_target_smul (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (r : ℝ) :
    (w.1, r • w.2) ∈ (extChartAt (cotangentModel I) a).target := by
  rw [FiberBundle.extChartAt_target] at hw ⊢
  exact ⟨hw.1, Set.mem_univ _⟩
theorem cotangent_extChartAt_symm_smul (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (r : ℝ) :
    (extChartAt (cotangentModel I) a).symm (w.1, r • w.2) =
      (⟨((extChartAt (cotangentModel I) a).symm w).1,
        r • ((extChartAt (cotangentModel I) a).symm w).2⟩ : Cotangent I M) := by
  have hscaled := cotangent_extChartAt_target_smul I a w hw r
  have hsource := (extChartAt (cotangentModel I) a).map_target hw
  have hsourceScaled :
      (⟨((extChartAt (cotangentModel I) a).symm w).1,
        r • ((extChartAt (cotangentModel I) a).symm w).2⟩ : Cotangent I M) ∈
      (extChartAt (cotangentModel I) a).source := by
    rw [cotangent_extChartAt_source] at hsource ⊢
    exact hsource
  apply (extChartAt (cotangentModel I) a).injOn
    ((extChartAt (cotangentModel I) a).map_target hscaled) hsourceScaled
  rw [(extChartAt (cotangentModel I) a).right_inv hscaled,
    cotangent_extChartAt_smul,
    (extChartAt (cotangentModel I) a).right_inv hw]
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set
open scoped Manifold Bundle ContDiff
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem original_hamiltonian_liouville_zero
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (z : Cotangent I M) (hz : z.2 ≠ 0) : liouville I z (X z) = 0 := by
  have hsource : z ∈ (extChartAt (cotangentModel I) z).source := mem_extChartAt_source z
  have htarget := (extChartAt (cotangentModel I) z).map_source hsource
  rw [liouville_eq_coordinate I z z hsource (X z)]
  change CoordinateEuler.liouville (extChartAt (cotangentModel I) z z)
    (mfderiv (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) z) z (X z)) = 0
  apply CoordinateEuler.liouville_hamiltonian_vector_zero (hX z z hz hsource)
  intro r hr
  simp only [compApply]
  rw [cotangent_extChartAt_symm_smul I z _ htarget r]
  exact hamiltonian_cotangentScale I r (ne_of_gt hr)
    ((extChartAt (cotangentModel I) z).symm (extChartAt (cotangentModel I) z z))
end OMA.CotangentChartAudit
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E] [TopSpace H]
  (I : CornerModel ℝ E H) [TopSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [FinDim ℝ E]
  [MetricBundle (fun x : M ↦ Tan I x)]
  [SmoothMetric I ∞ E (fun x : M ↦ Tan I x)]
theorem connection_torsion_eventually {X Y : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q) :
    connection I X Y =ᶠ[𝓝 q] connection I Y X + mlieBracket I X Y := by
  filter_upwards [eventually_mdiffAt_vector I hX, eventually_mdiffAt_vector I hY]
    with p hpX hpY
  have h := connection_torsion_free I hpX hpY
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
theorem connection_torsion_nested {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    connection I X (connection I Y Z) q - connection I X (connection I Z Y) q -
      connection I (mlieBracket I Y Z) X q = mlieBracket I X (mlieBracket I Y Z) q := by
  have hx := hX.mdifferentiableAt (by simp)
  have hc := (connection_contMDiffAt I hZ hY).mdifferentiableAt (by simp)
  have hb := (contMDiffAt_mlieBracket_vector I hY hZ).mdifferentiableAt (by simp)
  rw [connection_congr_of_eventuallyEq I (X := X) (X' := X)
    (Filter.EventuallyEq.refl _ _) (connection_torsion_eventually I hY hZ),
    connection_add_right I hx hc hb]
  have h := connection_torsion_free I hx hb
  linear_combination (norm := abel) h
theorem mlieBracket_cyclic_sum_zero {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    mlieBracket I X (mlieBracket I Y Z) q +
      mlieBracket I Y (mlieBracket I Z X) q +
      mlieBracket I Z (mlieBracket I X Y) q = 0 := by
  let : CompleteSpace E := finComplete ℝ E
  have : IsManifold I (minSmoothness ℝ 3) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I 3 M)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hj := leibniz_identity_mlieBracket_apply
    (hX.of_le h2) (hY.of_le h2) (hZ.of_le h2)
  have hxz := (contMDiffAt_mlieBracket_vector I hX hZ).mdifferentiableAt (by simp)
  have hn : mlieBracket I Y (-mlieBracket I X Z) q =
      -mlieBracket I Y (mlieBracket I X Z) q := by
    have he : (-1 : ℝ) • mlieBracket I X Z = -mlieBracket I X Z := by
      ext p
      simp
    simpa only [he, neg_one_smul] using
      (mlieBracket_const_smul_right (I := I) (V := Y) (c := (-1 : ℝ)) hxz)
  rw [mlieBracket_swap (I := I) (V := Z) (W := X), hn,
    mlieBracket_swap_apply (I := I) (V := Z) (W := mlieBracket I X Y)]
  linear_combination (norm := abel) hj
theorem curvature_first_bianchi {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    curvature I X Y Z q + curvature I Y Z X q + curvature I Z X Y q = 0 := by
  have h1 := connection_torsion_nested I hX hY hZ
  have h2 := connection_torsion_nested I hY hZ hX
  have h3 := connection_torsion_nested I hZ hX hY
  have hj := mlieBracket_cyclic_sum_zero I hX hY hZ
  unfold curvature
  linear_combination (norm := abel) h1 + h2 + h3 + hj
theorem curvature_diagonal_contraction_symm {X Y Z : Vector I M} {q : M}
    (hX : CMDiffAt ∞ (T% X) q) (hY : CMDiffAt ∞ (T% Y) q)
    (hZ : CMDiffAt ∞ (T% Z) q) :
    inner ℝ (X q) (curvature I X Y Z q) =
      inner ℝ (X q) (curvature I X Z Y q) := by
  have hzero : inner ℝ (X q) (curvature I Y Z X q) = 0 := by
    have h := curvature_inner_skew_last I hY hZ hX hX
    have hc := real_inner_comm (X q) (curvature I Y Z X q)
    linarith only [h, hc]
  have h := congrArg (fun v => inner ℝ (X q) v) (curvature_first_bianchi I hX hY hZ)
  rw [inner_add_right, inner_add_right, inner_zero_right, hzero,
    curvature_skew_left I hZ hX (hY.mdifferentiableAt (by simp)), inner_neg_right] at h
  linarith
theorem ricci_symm (q : M) (u v : Tan I q) :
    ricci I q u v = ricci I q v u := by
  let : FinDim ℝ (Tan I q) :=
    inferInstanceAs (FinDim ℝ E)
  unfold ricci
  apply Finset.sum_congr rfl
  intro i hi
  have h := curvature_diagonal_contraction_symm I
    (contMDiffAt_extend I E ((stdOrthonormalBasis ℝ (Tan I q)) i))
    (contMDiffAt_extend I E u) (contMDiffAt_extend I E v)
  simpa only [extend_apply_self] using h
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem ricci_eq_of_diagonal {q : M} {c : ℝ}
    (hdiag : ∀ u : Tan I q, ricci I q u u = c * inner ℝ u u)
    (u v : Tan I q) :
    ricci I q u v = c * inner ℝ u v := by
  have h := hdiag (u + v)
  simp only [ricci_add_left, ricci_add_right, inner_add_left, inner_add_right] at h
  rw [ricci_symm I q v u, real_inner_comm u v, hdiag u, hdiag v] at h
  nlinarith only [h]
theorem einstein_of_ricci_diagonal (c : ℝ)
    (hdiag : ∀ (q : M) (u : Tan I q), ricci I q u u = c * inner ℝ u u) :
    einstein I (M := M) :=
  ⟨c, fun q u v => ricci_eq_of_diagonal I (hdiag q) u v⟩
theorem einstein_of_hamiltonian_const (c : ℝ)
    (hH : ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c) :
    einstein I (M := M) := by
  apply einstein_of_ricci_diagonal I c
  intro q u
  by_cases hu : u = 0
  · subst u
    have hzero := ricci_smul_left I q 0 (0 : Tan I q) (0 : Tan I q)
    simpa only [zero_smul, zero_mul, inner_zero_left, mul_zero] using hzero
  · let : FinDim ℝ (Tan I q) :=
      inferInstanceAs (FinDim ℝ E)
    let : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
    let p := InnerProductSpace.toDual ℝ (Tan I q) u
    have hp : p ≠ 0 := by
      intro hp0
      apply hu
      apply (InnerProductSpace.toDual ℝ (Tan I q)).injective
      rw [map_zero]
      exact hp0
    let z : Cotangent I M := ⟨q, p⟩
    have hc := hH z hp
    change ricci I q
      ((InnerProductSpace.toDual ℝ (Tan I q)).symm
        (InnerProductSpace.toDual ℝ (Tan I q) u))
      ((InnerProductSpace.toDual ℝ (Tan I q)).symm
        (InnerProductSpace.toDual ℝ (Tan I q) u)) /
      inner ℝ
        ((InnerProductSpace.toDual ℝ (Tan I q)).symm
          (InnerProductSpace.toDual ℝ (Tan I q) u))
        ((InnerProductSpace.toDual ℝ (Tan I q)).symm
          (InnerProductSpace.toDual ℝ (Tan I q) u)) = c at hc
    simp only [LinearIsometryEquiv.symm_apply_apply] at hc
    exact (div_eq_iff (inner_self_ne_zero.mpr hu)).mp hc
theorem admitsEinsteinMetric_of_hamiltonian_const (c : ℝ)
    (hH : ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c) :
    admitsEinsteinMetric I (M := M) := by
  exact ⟨inferInstance, inferInstance, einstein_of_hamiltonian_const I c hH⟩
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.S_mo_473763
open Bundle FiberBundle Set VectorField Filter Topology
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def ricciEndomorphism (q : M) (u v : Tan I q) :
    Tan I q →ₗ[ℝ] Tan I q where
  toFun w := curvatureAtLinear I q w u v
  map_add' w w' := by simp only [map_add, LinearMap.add_apply]
  map_smul' c w := by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]
theorem ricci_eq_trace (q : M) (u v : Tan I q) :
    ricci I q u v = LinearMap.trace ℝ (Tan I q) (ricciEndomorphism I q u v) := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ (Tan I q))]
  rfl
theorem ricci_eq_sum_basis {ι : Type*} [Fintype ι]
    (q : M) (b : Module.Basis ι ℝ (Tan I q)) (u v : Tan I q) :
    ricci I q u v = ∑ i, b.repr (curvatureAtLinear I q (b i) u v) i := by
  classical
  rw [ricci_eq_trace I q u v, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, ricciEndomorphism]
  rfl
variable {ι : Type*} [Fintype ι] {S : ι → Vector I M} {U : Set M}
theorem ricci_fields_eq_sum_localFrameCoeff
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) {q : M} (hq : q ∈ U)
    {Y Z : Vector I M} (hY : CMDiffAt ∞ (T% Y) q) (hZ : CMDiffAt ∞ (T% Z) q) :
    ricci I q (Y q) (Z q) =
      ∑ i, hS.coeff i q (curvature I (S i) Y Z q) := by
  rw [ricci_eq_sum_basis I q (hS.toBasisAt hq)]
  apply Finset.sum_congr rfl
  intro i _
  rw [hS.coeff_apply_of_mem hq (curvature I (S i) Y Z) i]
  rw [curvature_eq_extend I (hS.contMDiffAt hU hq i) hY hZ]
  simp only [IsLocalFrameOn.toBasisAt_coe, curvatureAtLinear_apply]
theorem contMDiffAt_ricci_localFrame
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U) {q : M} (hq : q ∈ U)
    (i j : ι) : CMDiffAt ∞ (fun p => ricci I p (S i p) (S j p)) q := by
  have hcurv (k : ι) := curvature_contMDiffAt I (hS.contMDiffAt hU hq k)
    (hS.contMDiffAt hU hq i) (hS.contMDiffAt hU hq j)
  have hsum : CMDiffAt ∞
      (fun p => ∑ k, hS.coeff k p (curvature I (S k) (S i) (S j) p)) q :=
    ContMDiffAt.sum fun k _ =>
      OMA.LocalFrameRegularity.contMDiffAt_coeff I hS hU hq (hcurv k) k
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hq] with p hp
  exact ricci_fields_eq_sum_localFrameCoeff I hS hU hp
    (hS.contMDiffAt hU hp i) (hS.contMDiffAt hU hp j)
end OMA.S_mo_473763
end
end
section
noncomputable section
namespace OMA.RicciRegularity
open Bundle FiberBundle Set VectorField Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contMDiffAt_covector_eval {V : Vector I M} {z : Cotangent I M}
    (hV : CMDiffAt ∞ (T% V) z.1) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (fun w : Cotangent I M => w.2 (V w.1)) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  have hv : ContMDiffAt (cotangentModel I) I.tangent ∞
      (fun w : Cotangent I M => (⟨w.1, V w.1⟩ : TangentBundle I M)) z :=
    hV.comp z hproj
  have heval := (show ContMDiffAt (cotangentModel I) (cotangentModel I) ∞
      (fun w : Cotangent I M => w) z from contMDiffAt_id).clm_bundle_apply hv
  have hs := (contMDiffAt_totalSpace.mp heval).2
  convert! hs using 1
def metricDual (z : Cotangent I M) : Tan I z.1 :=
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  (InnerProductSpace.toDual ℝ (Tan I z.1)).symm z.2
@[simp] theorem metricDual_inner (z : Cotangent I M) (v : Tan I z.1) :
    inner ℝ (metricDual I z) v = z.2 v := by
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  unfold metricDual
  exact InnerProductSpace.toDual_symm_apply
@[simp] theorem metricDual_ne_zero_iff (z : Cotangent I M) :
    metricDual I z ≠ 0 ↔ z.2 ≠ 0 := by
  letI : FinDim ℝ (Tan I z.1) := inferInstanceAs (FinDim ℝ E)
  letI := finComplete ℝ (Tan I z.1)
  unfold metricDual
  simp only [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def metricDualCoeff (S : ι → Vector I M) (z : Cotangent I M) (i : ι) : ℝ :=
  ∑ j, (Matrix.gram ℝ (fun k => S k z.1))⁻¹ i j * z.2 (S j z.1)
theorem contMDiffAt_metricDualCoeff {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) (i : ι) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (metricDualCoeff I S · i) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  have hG (j k : ι) : CMDiffAt ∞
      (fun q => Matrix.gram ℝ (fun l => S l q) j k) z.1 :=
    contMDiffAt_inner_vector I (hS.contMDiffAt hU hz j) (hS.contMDiffAt hU hz k)
  have hdet : (Matrix.gram ℝ (fun k => S k z.1)).det ≠ 0 :=
    Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hS.linearIndependent hz)
  apply ContMDiffAt.sum
  intro j _
  exact ((OMA.Type0GramRegularity.contMDiffAt_inverse hG hdet i j).comp z hproj).mul
    (contMDiffAt_covector_eval I (hS.contMDiffAt hU hz j))
theorem metricDualCoeff_eq_repr {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) (i : ι) :
    metricDualCoeff I S z i = (hS.toBasisAt hz).repr (metricDual I z) i := by
  have h := OMA.Type0GramRegularity.gram_inv_mul_pairings (hS.toBasisAt hz) (metricDual I z)
  have hb : (hS.toBasisAt hz : ι → Tan I z.1) = fun k => S k z.1 :=
    funext fun k => hS.toBasisAt_coe hz k
  rw [hb] at h
  have hi := congrFun h i
  simpa only [Matrix.mulVec, dotProduct, IsLocalFrameOn.toBasisAt_coe,
    metricDual_inner, metricDualCoeff] using hi
theorem metricDual_eq_sum {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    metricDual I z = ∑ i, metricDualCoeff I S z i • S i z.1 := by
  simp_rw [metricDualCoeff_eq_repr I hS hz]
  simpa only [IsLocalFrameOn.toBasisAt_coe] using
    ((hS.toBasisAt hz).sum_repr (metricDual I z)).symm
end OMA.RicciRegularity
end
end
section
noncomputable section
namespace OMA.RicciRegularity
open Bundle FiberBundle Set VectorField Filter Topology
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold Matrix
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def ricciBilin (q : M) : Tan I q →ₗ[ℝ] Tan I q →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun v := ricci I q u v
      map_add' v v' := ricci_add_right I q u v v'
      map_smul' c v := by simpa only [smul_eq_mul, RingHom.id_apply] using ricci_smul_right I q c u v }
  map_add' u u' := by
    ext v
    exact ricci_add_left I q u u' v
  map_smul' c u := by
    ext v
    simpa only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] using! ricci_smul_left I q c u v
@[simp] theorem ricciBilin_apply (q : M) (u v : Tan I q) :
    ricciBilin I q u v = ricci I q u v := rfl
theorem ricci_sum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (q : M) (S : ι → Tan I q) (T : κ → Tan I q)
    (a : ι → ℝ) (b : κ → ℝ) :
    ricci I q (∑ i, a i • S i) (∑ j, b j • T j) =
      ∑ i, ∑ j, a i * b j * ricci I q (S i) (T j) := by
  change ricciBilin I q (∑ i, a i • S i) (∑ j, b j • T j) = _
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ricciBilin_apply, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def localRicciNumerator (S : ι → Vector I M) (z : Cotangent I M) : ℝ :=
  ∑ i, ∑ j, metricDualCoeff I S z i * metricDualCoeff I S z j *
    ricci I z.1 (S i z.1) (S j z.1)
def localMetricDenominator (S : ι → Vector I M) (z : Cotangent I M) : ℝ :=
  ∑ i, ∑ j, metricDualCoeff I S z i * metricDualCoeff I S z j *
    inner ℝ (S i z.1) (S j z.1)
theorem metricDual_inner_self_eq {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    inner ℝ (metricDual I z) (metricDual I z) = localMetricDenominator I S z := by
  rw [metricDual_eq_sum I hS hz]
  simp only [localMetricDenominator, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_comm (S j z.1) (S i z.1)]
theorem hamiltonian_eq_local_quotient {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) {z : Cotangent I M} (hz : z.1 ∈ U) :
    hamiltonian I z = localRicciNumerator I S z / localMetricDenominator I S z := by
  change ricci I z.1 (metricDual I z) (metricDual I z) /
    inner ℝ (metricDual I z) (metricDual I z) = _
  rw [metricDual_inner_self_eq I hS hz, metricDual_eq_sum I hS hz,
    ricci_sum_smul I]
  rfl
theorem contMDiffAt_localRicciNumerator {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (localRicciNumerator I S) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((contMDiffAt_metricDualCoeff I hS hU hz i).mul
      (contMDiffAt_metricDualCoeff I hS hU hz j)).mul
      ((contMDiffAt_ricci_localFrame I hS hU hz i j).comp z hproj)
theorem contMDiffAt_localMetricDenominator {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (localMetricDenominator I S) z := by
  have hproj : ContMDiffAt (cotangentModel I) I ∞
      (fun w : Cotangent I M => w.1) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := ∞)).contMDiffAt
  exact ContMDiffAt.sum fun i _ => ContMDiffAt.sum fun j _ =>
    ((contMDiffAt_metricDualCoeff I hS hU hz i).mul
      (contMDiffAt_metricDualCoeff I hS hU hz j)).mul
      ((contMDiffAt_inner_vector I (hS.contMDiffAt hU hz i)
        (hS.contMDiffAt hU hz j)).comp z hproj)
theorem contMDiffAt_hamiltonian_of_frame {S : ι → Vector I M} {U : Set M}
    (hS : IsLocalFrameOn I E ∞ S U) (hU : IsOpen U)
    {z : Cotangent I M} (hz : z.1 ∈ U) (hz0 : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (hamiltonian I) z := by
  have hden : localMetricDenominator I S z ≠ 0 := by
    rw [← metricDual_inner_self_eq I hS hz]
    exact inner_self_ne_zero.mpr ((metricDual_ne_zero_iff I z).mpr hz0)
  have hquot := (contMDiffAt_localRicciNumerator I hS hU hz).div₀
    (contMDiffAt_localMetricDenominator I hS hU hz) hden
  apply hquot.congr_of_eventuallyEq
  have hproj : ContAt (fun w : Cotangent I M => w.1) z :=
    (FiberBundle.continuous_proj (E →L[ℝ] ℝ)
      (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)).continuousAt
  filter_upwards [hproj.preimage_mem_nhds (hU.mem_nhds hz)] with w hw
  exact hamiltonian_eq_local_quotient I hS hw
theorem contMDiffAt_hamiltonian {z : Cotangent I M} (hz : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) 𝓘(ℝ, ℝ) ∞ (hamiltonian I) z := by
  classical
  let e := trivializationAt E (Tan I : M → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ E
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  exact contMDiffAt_hamiltonian_of_frame I (e.isLocalFrameOn_localFrame_baseSet I ∞ b)
    e.open_baseSet hq hz
end OMA.RicciRegularity
end
end
section
noncomputable section
namespace OMA.CoordinateEuler
open OMA.S_mo_473763
open scoped ContDiff
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def omegaLinear : Phase E →ₗ[ℝ] (Phase E →L[ℝ] ℝ) where
  toFun := omega
  map_add' v w := by
    apply clExt
    intro u
    change u.2 (v.1 + w.1) - (v.2 + w.2) u.1 =
      (u.2 v.1 - v.2 u.1) + (u.2 w.1 - w.2 u.1)
    simp only [map_add, ContinuousLinearMap.add_apply]
    ring
  map_smul' c v := by
    apply clExt
    intro u
    change u.2 (c • v.1) - (c • v.2) u.1 = c * (u.2 v.1 - v.2 u.1)
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
@[simp] theorem omegaLinear_apply (v : Phase E) : omegaLinear v = omega v := rfl
variable [FinDim ℝ E]
theorem phase_finrank_eq_dual :
    finRank ℝ (Phase E) = finRank ℝ (Phase E →L[ℝ] ℝ) := by
  calc
    finRank ℝ (Phase E) = finRank ℝ (Module.Dual ℝ (Phase E)) :=
      Subspace.dual_finrank_eq.symm
    _ = finRank ℝ (Phase E →L[ℝ] ℝ) :=
      (LinearMap.toContinuousLinearMap :
        (Module.Dual ℝ (Phase E)) ≃ₗ[ℝ] (Phase E →L[ℝ] ℝ)).finrank_eq
def omegaEquiv : Phase E ≃L[ℝ] (Phase E →L[ℝ] ℝ) := by
  have hi : Function.Injective (omegaLinear (E := E)) := by
    intro v w hvw
    exact omega_injective (E := E) hvw
  have hs : Function.Surjective (omegaLinear (E := E)) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := ℝ) (V := Phase E) (V₂ := Phase E →L[ℝ] ℝ)
      (f := omegaLinear (E := E)) (phase_finrank_eq_dual (E := E))).mp
    exact hi
  let e : Phase E ≃ₗ[ℝ] (Phase E →L[ℝ] ℝ) :=
    LinearEquiv.ofBijective (omegaLinear (E := E)) ⟨hi, hs⟩
  exact LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := Phase E)
    (F := Phase E →L[ℝ] ℝ) e
@[simp] theorem omegaEquiv_apply (v : Phase E) : omegaEquiv v = omega v := rfl
def modelHamiltonianField (H : Phase E → ℝ) : Phase E → Phase E :=
  omegaEquiv.symm ∘ fderiv ℝ H
theorem modelHamiltonianField_eq {H : Phase E → ℝ} {z v : Phase E}
    (hH : HasFDeriv H (omega v) z) : modelHamiltonianField H z = v := by
  simp only [modelHamiltonianField, compApply, hH.fderiv]
  exact omegaEquiv.symm_apply_apply v
theorem contDiffAt_modelHamiltonianField {H : Phase E → ℝ} {z : Phase E}
    (hH : ContDiffAt ℝ ∞ H z) : ContDiffAt ℝ ∞ (modelHamiltonianField H) z := by
  exact omegaEquiv.symm.toContinuousLinearMap.contDiff.contDiffAt.comp z
    (hH.fderiv_right (m := ∞) (by simp))
end OMA.CoordinateEuler
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Topology
open scoped Bundle ContDiff Manifold
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
theorem cotangent_extChartAt_snd_eq_zero_iff (a z : Cotangent I M)
    (hz : z ∈ (extChartAt (cotangentModel I) a).source) :
    (extChartAt (cotangentModel I) a z).2 = 0 ↔ z.2 = 0 := by
  constructor
  · intro h
    apply clExt
    intro v
    have he := cotangent_extChartAt_eval I a z
      ((cotangent_extChartAt_source I a z).mp hz) v
    rw [h] at he
    exact he.symm
  · intro h
    rw [cotangent_extChartAt_snd, h]
    rfl
theorem cotangent_extChartAt_symm_ne_zero_iff (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) :
    ((extChartAt (cotangentModel I) a).symm w).2 ≠ 0 ↔ w.2 ≠ 0 := by
  have h := cotangent_extChartAt_snd_eq_zero_iff I a
    ((extChartAt (cotangentModel I) a).symm w)
    ((extChartAt (cotangentModel I) a).map_target hw)
  rw [(extChartAt (cotangentModel I) a).right_inv hw] at h
  exact not_congr h.symm
def coordinateField (a : Cotangent I M)
    (X : Vector (cotangentModel I) (Cotangent I M)) (w : Phase E) : Phase E :=
  mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a)
    ((extChartAt (cotangentModel I) a).symm w)
    (X ((extChartAt (cotangentModel I) a).symm w))
variable [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contDiffAt_chartHamiltonian (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w := by
  have hz0 := (cotangent_extChartAt_symm_ne_zero_iff I a w hw).mpr hw0
  have hH := OMA.RicciRegularity.contMDiffAt_hamiltonian I hz0
  have hc := (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := ∞) a).contMDiffAt
    (extChartAt_target_mem_nhds' hw)
  exact (hH.comp w hc).contDiffAt
theorem modelHamiltonianField_eq_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    CoordinateEuler.modelHamiltonianField
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w = coordinateField I a X w := by
  have hz0 := (cotangent_extChartAt_symm_ne_zero_iff I a w hw).mpr hw0
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w) hz0
    ((extChartAt (cotangentModel I) a).map_target hw)
  rw [(extChartAt (cotangentModel I) a).right_inv hw] at hd
  exact CoordinateEuler.modelHamiltonianField_eq hd
theorem contDiffAt_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E}
    (hw : w ∈ (extChartAt (cotangentModel I) a).target) (hw0 : w.2 ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateField I a X) w := by
  have hmodel := CoordinateEuler.contDiffAt_modelHamiltonianField
    (contDiffAt_chartHamiltonian I a hw hw0)
  apply hmodel.congr_of_eventuallyEq
  filter_upwards [extChartAt_target_mem_nhds' hw,
    (continuousAt_snd : ContAt (Prod.snd : Phase E → (E →L[ℝ] ℝ)) w).eventually_ne hw0]
      with v hv hv0
  exact (modelHamiltonianField_eq_coordinateField I hX a hv hv0).symm
def puncturedChartDomain (a : Cotangent I M) : Set (Phase E) :=
  (extChartAt (cotangentModel I) a).target ∩ {w | w.2 ≠ 0}
theorem isOpen_puncturedChartDomain (a : Cotangent I M) :
    IsOpen (puncturedChartDomain I a) :=
  (isOpen_extChartAt_target a).inter (isOpen_ne_fun continuous_snd continuous_const)
theorem contDiffOn_coordinateField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) :
    ContDiffOn ℝ ∞ (coordinateField I a X) (puncturedChartDomain I a) := by
  intro w hw
  exact (contDiffAt_coordinateField I hX a hw.1 hw.2).contDiffWithinAt
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Topology
open scoped Bundle ContDiff Manifold
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem contMDiffAt_originalHamiltonianField
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (z : Cotangent I M) (hz0 : z.2 ≠ 0) :
    ContMDiffAt (cotangentModel I) (cotangentModel I).tangent ∞
      (fun w => (⟨w, X w⟩ : TangentBundle (cotangentModel I) (Cotangent I M))) z := by
  have hz : z ∈ (extChartAt (cotangentModel I) z).source := mem_extChartAt_source z
  have hp0 : (extChartAt (cotangentModel I) z z).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I z z hz).mp hz0
  have hF := (contDiffAt_coordinateField I hX z
    ((extChartAt (cotangentModel I) z).map_source hz) hp0).contMDiffAt
  have hc : ContMDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) ∞
      (extChartAt (cotangentModel I) z) z := contMDiffAt_extChartAt
  have hcomp := hF.comp z hc
  apply (contMDiffAt_section (F := Phase E)
    (E := Tan (cotangentModel I)) z).mpr
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source (I := cotangentModel I) z).mem_nhds hz] with w hw
  change (trivializationAt (Phase E) (Tan (cotangentModel I)) z
    (⟨w, X w⟩ : TangentBundle (cotangentModel I) (Cotangent I M))).2 =
      coordinateField I z X (extChartAt (cotangentModel I) z w)
  unfold coordinateField
  rw [(extChartAt (cotangentModel I) z).left_inv hw]
  have hwchart := hw
  rw [extChartAt_source] at hwchart
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hwchart]
  exact (Trivialization.continuousLinearMapAt_apply_of_mem ℝ
    (trivializationAt (Phase E) (Tan (cotangentModel I)) z) hwchart (X w)).symm
end OMA.CotangentChartAudit
end
end

-- --- H1 body (H1[1647:4756]) ---
section
noncomputable section
open Set Filter Function
open scoped Topology
namespace OMA.PeriodicObstruction
theorem injective_two_columns_of_separating_form
    {V : Type*} [NormedAdd V] [NSpace ℝ V]
    (w X : V) (ell : V →L[ℝ] ℝ)
    (hw : ell w ≠ 0) (hXe : ell X = 0) (hX : X ≠ 0) :
    Injective (fun z : ℝ × ℝ => z.1 • w + z.2 • X) := by
  let L : (ℝ × ℝ) →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight w +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight X
  change Injective L
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨a, b⟩ hab
  have he : a • w + b • X = 0 := hab
  have hell := congrArg ell he
  simp only [map_add, map_smul, hXe, smul_eq_mul, mul_zero, add_zero, map_zero] at hell
  have ha : a = 0 := (mul_eq_zero.mp hell).resolve_right hw
  have hb : b = 0 := by
    rw [ha, zero_smul, zero_add] at he
    exact (smul_eq_zero.mp he).resolve_right hX
  exact Prod.ext ha hb
variable {E F : Type*}
  [NormedAdd E] [NSpace ℝ E] [FinDim ℝ E]
  [NormedAdd F] [NSpace ℝ F]
theorem eventually_ne_of_injective_fderiv {f : E → F} {x : E} {c : F}
    (hf : DiffAt ℝ f x)
    (hinj : Injective (fderiv ℝ f x)) :
    ∀ᶠ y in 𝓝[≠] x, f y ≠ c := by
  obtain ⟨K, _, hK⟩ :=
    (fderiv ℝ f x).toLinearMap.injective_iff_antilipschitz.mp hinj
  exact hf.hasFDerivAt.eventually_ne ⟨K, hK⟩
theorem exists_open_inter_fiber_singleton {f : E → F} {x : E}
    (hf : DiffAt ℝ f x)
    (hinj : Injective (fderiv ℝ f x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ∩ f ⁻¹' {f x} = {x} := by
  have he : ∀ᶠ y in 𝓝 x, y ≠ x → f y ≠ f x := by
    simpa only [mem_compl_iff, mem_singleton_iff] using
      (eventually_nhdsWithin_iff.mp
        (eventually_ne_of_injective_fderiv (c := f x) hf hinj))
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.mp he
  refine ⟨U, hUo, hxU, ?_⟩
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    by_contra hyx
    exact hU hy.1 hyx hy.2
  · rintro rfl
    exact ⟨hxU, rfl⟩
end OMA.PeriodicObstruction
namespace OMA.PeriodicObstruction
theorem exists_parameter_without_return_of_countable
    {R : Set (ℝ × ℝ)} (hR : R.Countable) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Ioo a b, ∀ t : ℝ, (s, t) ∉ R := by
  by_contra h
  have hcover : Ioo a b ⊆ Prod.fst '' R := by
    intro s hs
    have hex : ∃ t : ℝ, (s, t) ∈ R := by
      by_contra hnone
      exact h ⟨s, hs, fun t ht => hnone ⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := hex
    exact ⟨(s, t), ht, rfl⟩
  have hc : (Ioo a b).Countable := (hR.image Prod.fst).mono hcover
  exact (not_le_of_gt hab) (Cardinal.Real.Ioo_countable_iff.mp hc)
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Topology
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
def theta (z v : Phase E) : ℝ := z.2 v.1
theorem linearized_euler_identity
    {X : Phase E → Phase E} {z : Phase E}
    (hX : DiffAt ℝ X z)
    (hEuler : ∀ᶠ y in 𝓝 z, theta y (X y) = 0) (v : Phase E) :
    v.2 (X z).1 + z.2 (fderiv ℝ X z v).1 = 0 := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_apply hX.hasFDerivAt.fst
  have hzero : HasFDeriv (fun y : Phase E => y.2 (X y).1) 0 z :=
    (hasFDerivAt_const (𝕜 := ℝ) (x := z) (c := (0 : ℝ))).congr_of_eventuallyEq hEuler
  have he := congrArg (fun L : Phase E →L[ℝ] ℝ => L v) (hd.unique hzero)
  change z.2 (fderiv ℝ X z v).1 + v.2 (X z).1 = 0 at he
  linarith
theorem hasDerivAt_theta_variation
    {X : Phase E → Phase E} {H : Phase E → ℝ}
    {γ J : ℝ → Phase E} {t : ℝ}
    (hγ : HasDerivAt γ (X (γ t)) t)
    (hJ : HasDerivAt J (fderiv ℝ X (γ t) (J t)) t)
    (hX : DiffAt ℝ X (γ t))
    (hEuler : ∀ᶠ y in 𝓝 (γ t), theta y (X y) = 0)
    (hHam : fderiv ℝ H (γ t) = omega (X (γ t))) :
    HasDerivAt (fun s => theta (γ s) (J s))
      (-(fderiv ℝ H (γ t) (J t))) t := by
  have hp : HasDerivAt (fun s => (γ s).2) (X (γ t)).2 t :=
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t hγ
  have hq : HasDerivAt (fun s => (J s).1) (fderiv ℝ X (γ t) (J t)).1 t :=
    (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivAt t hJ
  have hd := hp.clm_apply hq
  have he := linearized_euler_identity hX hEuler (J t)
  have hval : (X (γ t)).2 (J t).1 +
      (γ t).2 (fderiv ℝ X (γ t) (J t)).1 = -(fderiv ℝ H (γ t) (J t)) := by
    rw [hHam]
    change (X (γ t)).2 (J t).1 + (γ t).2 (fderiv ℝ X (γ t) (J t)).1 =
      -((J t).2 (X (γ t)).1 - (X (γ t)).2 (J t).1)
    linarith
  rw [hval] at hd
  exact hd
theorem theta_variation_affine
    {X : Phase E → Phase E} {H : Phase E → ℝ}
    {γ J : ℝ → Phase E} {U : Set ℝ} {t c : ℝ}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hγ : ∀ s ∈ U, HasDerivAt γ (X (γ s)) s)
    (hJ : ∀ s ∈ U, HasDerivAt J (fderiv ℝ X (γ s) (J s)) s)
    (hX : ∀ s ∈ U, DiffAt ℝ X (γ s))
    (hEuler : ∀ s ∈ U, ∀ᶠ y in 𝓝 (γ s), theta y (X y) = 0)
    (hHam : ∀ s ∈ U, fderiv ℝ H (γ s) = omega (X (γ s)))
    (henergy : ∀ s ∈ U, fderiv ℝ H (γ s) (J s) = c)
    (h0 : 0 ∈ U) (ht : t ∈ U) :
    theta (γ t) (J t) = theta (γ 0) (J 0) - t * c := by
  let f : ℝ → ℝ := fun s => theta (γ s) (J s) + s * c
  have hd : ∀ s ∈ U, HasDerivAt f 0 s := by
    intro s hs
    have h := hasDerivAt_theta_variation (hγ s hs) (hJ s hs)
      (hX s hs) (hEuler s hs) (hHam s hs)
    rw [henergy s hs] at h
    have hid : HasDerivAt (fun r : ℝ => r * c) c s := by
      exact hasDerivAt_mul_const c
    convert h.add hid using 1 <;> first | rfl | simp
  have heq := hU.is_const_of_deriv_eq_zero hUc
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h0
  simp only [f, zero_mul, add_zero] at heq
  linarith
theorem hasDerivAt_energy_zero
    {X : Phase E → Phase E} {H : Phase E → ℝ} {γ : ℝ → Phase E} {t : ℝ}
    (hγ : HasDerivAt γ (X (γ t)) t)
    (hH : DiffAt ℝ H (γ t))
    (hHam : fderiv ℝ H (γ t) = omega (X (γ t))) :
    HasDerivAt (fun s => H (γ s)) 0 t := by
  have hd := hH.hasFDerivAt.comp_hasDerivAt t hγ
  have hz : fderiv ℝ H (γ t) (X (γ t)) = 0 := by
    rw [hHam]
    change (X (γ t)).2 (X (γ t)).1 - (X (γ t)).2 (X (γ t)).1 = 0
    exact sub_self _
  rw [hz] at hd
  exact hd
theorem energy_constant_on
    {X : Phase E → Phase E} {H : Phase E → ℝ} {γ : ℝ → Phase E}
    {U : Set ℝ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hγ : ∀ s ∈ U, HasDerivAt γ (X (γ s)) s)
    (hH : ∀ s ∈ U, DiffAt ℝ H (γ s))
    (hHam : ∀ s ∈ U, fderiv ℝ H (γ s) = omega (X (γ s)))
    {s t : ℝ} (hs : s ∈ U) (ht : t ∈ U) :
    H (γ s) = H (γ t) := by
  have hd : ∀ r ∈ U, HasDerivAt (fun s => H (γ s)) 0 r :=
    fun r hr => hasDerivAt_energy_zero (hγ r hr) (hH r hr) (hHam r hr)
  exact hU.is_const_of_deriv_eq_zero hUc
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht
theorem linearized_energy_conservation
    {H : Phase E → ℝ} {φ : Phase E → Phase E} {x : Phase E}
    (hφ : DiffAt ℝ φ x)
    (hHφ : DiffAt ℝ H (φ x)) (hHx : DiffAt ℝ H x)
    (henergy : ∀ᶠ y in 𝓝 x, H (φ y) = H y) (v : Phase E) :
    fderiv ℝ H (φ x) (fderiv ℝ φ x v) = fderiv ℝ H x v := by
  have hd := hHφ.hasFDerivAt.comp x hφ.hasFDerivAt
  have heq := hd.unique (hHx.hasFDerivAt.congr_of_eventuallyEq henergy)
  exact congrArg (fun L : Phase E →L[ℝ] ℝ => L v) heq
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Metric Filter Asymptotics
open scoped Topology
namespace OMA.SmoothFlow
variable {K E F : Type*} [TopSpace K] [CompactSpace K]
  [NormedAdd E] [NSpace ℝ E]
  [NormedAdd F] [NSpace ℝ F]
theorem hasFDerivAt_uniform_of_pointwise
    {f : E → C(K, F)} {f' : E → E →L[ℝ] C(K, F)} {x : E}
    (hder : ∀ᶠ y in 𝓝 x, ∀ k : K,
      HasFDeriv (fun z => f z k) ((ContinuousMap.evalCLM ℝ k).comp (f' y)) y)
    (hcont : ContAt f' x) : HasFDeriv f (f' x) x := by
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hder (hcont (ball_mem_nhds _ hc)))
  filter_upwards [ball_mem_nhds x hεpos] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro k
  have bound : ∀ z ∈ ball x ε,
      ‖(ContinuousMap.evalCLM ℝ k).comp (f' z) -
        (ContinuousMap.evalCLM ℝ k).comp (f' x)‖ ≤ c := by
    intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ hc.le
    intro v
    calc
      ‖((ContinuousMap.evalCLM ℝ k).comp (f' z) -
          (ContinuousMap.evalCLM ℝ k).comp (f' x)) v‖
          = ‖((f' z - f' x) v) k‖ := rfl
      _ ≤ ‖(f' z - f' x) v‖ := ContinuousMap.norm_coe_le_norm _ k
      _ ≤ ‖f' z - f' x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
      _ ≤ c * ‖v‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact le_of_lt (by
          simpa only [Set.mem_preimage, mem_ball, dist_eq_norm] using (hε hz).2)
  exact (convex_ball x ε).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => ((hε hz).1 k).hasFDerivWithinAt) bound (mem_ball_self hεpos) hy
def multiplier (g : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E) →ₗ[ℝ] C(K, F) :=
    { toFun := fun u => ⟨fun k => g k (u k), by fun_prop⟩
      map_add' := by intro u v; ext k; simp
      map_smul' := by intro a u; ext k; simp }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, E)) (F := C(K, F)) L ‖g‖ ?_
  intro u
  apply (ContinuousMap.norm_le (L u)
    (mul_nonneg (norm_nonneg g) (norm_nonneg u))).2
  intro k
  change ‖g k (u k)‖ ≤ ‖g‖ * ‖u‖
  calc
    ‖g k (u k)‖ ≤ ‖g k‖ * ‖u k‖ := (g k).le_opNorm _
    _ ≤ ‖g‖ * ‖u‖ :=
      mul_le_mul (g.norm_coe_le_norm _) (u.norm_coe_le_norm _)
        (norm_nonneg (u k)) (norm_nonneg g)
@[simp] theorem multiplier_apply (g : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    multiplier g u k = g k (u k) := rfl
theorem norm_multiplier_le (g : C(K, E →L[ℝ] F)) :
    ‖multiplier g‖ ≤ ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g)
  intro u
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
  intro k
  change ‖g k (u k)‖ ≤ ‖g‖ * ‖u‖
  exact ((g k).le_opNorm _).trans
    (mul_le_mul (g.norm_coe_le_norm _) (u.norm_coe_le_norm _)
      (norm_nonneg (u k)) (norm_nonneg g))
def multiplierCLM : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →L[ℝ] C(K, F) :=
    { toFun := multiplier
      map_add' := by intro g h; ext u k; simp
      map_smul' := by intro a g; ext u k; simp }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E) →L[ℝ] C(K, F)) L 1 ?_
  intro g
  change ‖multiplier g‖ ≤ 1 * ‖g‖
  simpa only [one_mul] using norm_multiplier_le g
@[simp] theorem multiplierCLM_apply (g : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    multiplierCLM g u k = g k (u k) := rfl
theorem hasFDerivAt_postcomp
    {X : E → F} (hX : ContDiff ℝ 1 X) (u : C(K, E)) :
    HasFDeriv (fun v : C(K, E) => (⟨X, hX.continuous⟩ : C(E, F)).comp v)
      (multiplierCLM
        ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
          C(E, E →L[ℝ] F)).comp u)) u := by
  let D : C(E, E →L[ℝ] F) :=
    ⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩
  let f' : C(K, E) → C(K, E) →L[ℝ] C(K, F) :=
    fun v => multiplierCLM (D.comp v)
  have hc : Continuous f' :=
    multiplierCLM.continuous.comp D.continuous_postcomp
  apply hasFDerivAt_uniform_of_pointwise (f' := f')
  · apply always
    intro v k
    have hd := ((contDiff_one_iff_fderiv.mp hX).1 (v k)).hasFDerivAt.comp v
      (ContinuousMap.evalCLM ℝ k).hasFDerivAt
    convert hd using 1
    · rfl
    · apply clExt
      intro w
      rfl
  · exact hc.continuousAt
theorem contDiff_one_postcomp
    {X : E → F} (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1
      (fun u : C(K, E) => (⟨X, hX.continuous⟩ : C(E, F)).comp u) := by
  apply contDiff_one_iff_hasFDerivAt.2
  refine ⟨fun u => multiplierCLM
    ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
      C(E, E →L[ℝ] F)).comp u), ?_, ?_⟩
  · exact multiplierCLM.continuous.comp
      (⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] F)).continuous_postcomp
  · exact hasFDerivAt_postcomp hX
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
abbrev TimeInterval := Set.Icc (0 : ℝ) 1
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
def extendTime (f : C(TimeInterval, E)) : C(ℝ, E) :=
  f.comp ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩
@[simp] theorem extendTime_coe (f : C(TimeInterval, E)) (t : TimeInterval) :
    extendTime f (t : ℝ) = f t := by simp [extendTime]
def primitiveTime (f : C(TimeInterval, E)) : C(TimeInterval, E) where
  toFun t := ∫ s in 0..(t : ℝ), extendTime f s
  continuous_toFun :=
    (intervalIntegral.differentiable_integral_of_continuous
      (extendTime f).continuous).continuous.comp continuous_subtype_val
@[simp] theorem primitiveTime_apply (f : C(TimeInterval, E)) (t : TimeInterval) :
    primitiveTime f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
theorem norm_primitiveTime_le (f : C(TimeInterval, E)) : ‖primitiveTime f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).2
  intro t
  calc
    ‖primitiveTime f t‖ ≤ ‖f‖ * |(t : ℝ) - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      exact f.norm_coe_le_norm _
    _ ≤ ‖f‖ := by
      rw [sub_zero, abs_of_nonneg t.property.1]
      exact mul_le_of_le_one_right (norm_nonneg f) t.property.2
def primitiveTimeCLM : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) := by
  let L : C(TimeInterval, E) →ₗ[ℝ] C(TimeInterval, E) :=
    { toFun := primitiveTime
      map_add' := by
        intro f g
        ext t
        exact intervalIntegral.integral_add
          ((extendTime f).continuous.intervalIntegrable _ _)
          ((extendTime g).continuous.intervalIntegrable _ _)
      map_smul' := by
        intro a f
        ext t
        exact intervalIntegral.integral_smul a (extendTime f) }
  refine LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := C(TimeInterval, E)) (F := C(TimeInterval, E)) L 1 ?_
  intro f
  change ‖primitiveTime f‖ ≤ 1 * ‖f‖
  simpa only [one_mul] using norm_primitiveTime_le f
@[simp] theorem primitiveTimeCLM_apply (f : C(TimeInterval, E)) (t : TimeInterval) :
    primitiveTimeCLM f t = ∫ s in 0..(t : ℝ), extendTime f s := rfl
def picardResidual (X : C(E, E)) (z : (E × ℝ) × C(TimeInterval, E)) :
    C(TimeInterval, E) :=
  z.2 - cConst TimeInterval z.1.1 -
    z.1.2 • primitiveTimeCLM (X.comp z.2)
theorem contDiff_one_picardResidual {X : E → E} (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (picardResidual (⟨X, hX.continuous⟩ : C(E, E))) := by
  have hx : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.1.1) :=
    contDiff_fst.fst
  have hh : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.1.2) :=
    contDiff_fst.snd
  have hu : ContDiff ℝ 1
      (fun z : (E × ℝ) × C(TimeInterval, E) => z.2) :=
    contDiff_snd
  have hc := (ContinuousLinearMap.const ℝ TimeInterval :
    E →L[ℝ] C(TimeInterval, E)).contDiff.comp hx
  have hN := (contDiff_one_postcomp (K := TimeInterval) hX).comp hu
  have hV := (primitiveTimeCLM : C(TimeInterval, E) →L[ℝ]
    C(TimeInterval, E)).contDiff.comp hN
  exact (hu.sub hc).sub (hh.smul hV)
@[simp] theorem picardResidual_zero_scale (X : C(E, E)) (x : E)
    (u : C(TimeInterval, E)) :
    picardResidual X ((x, 0), u) = u - cConst TimeInterval x := by
  simp [picardResidual]
theorem picardResidual_partial_curve_eq_id {X : E → E}
    (hX : ContDiff ℝ 1 X) (x : E) :
    (fderiv ℝ (picardResidual (⟨X, hX.continuous⟩ : C(E, E)))
      ((x, 0), cConst TimeInterval x)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) =
      clId ℝ C(TimeInterval, E) := by
  let u := cConst TimeInterval x
  have hi : HasFDeriv
      (fun v : C(TimeInterval, E) => ((x, (0 : ℝ)), v))
      (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) u := by
    convert (hasFDerivAt_const (x, (0 : ℝ)) u).prodMk (hasFDerivAt_id u) using 1 <;> rfl
  have hg := ((contDiff_one_picardResidual hX).differentiable
    (by norm_num) ((x, 0), u)).hasFDerivAt.comp u hi
  have hid : HasFDeriv
      (fun v : C(TimeInterval, E) =>
        picardResidual (⟨X, hX.continuous⟩ : C(E, E)) ((x, 0), v))
      (clId ℝ C(TimeInterval, E)) u := by
    simpa only [picardResidual_zero_scale, id_eq] using!
      (hasFDerivAt_id u).sub_const (cConst TimeInterval x)
  exact hg.unique hid
theorem exists_contDiff_picard_family_unique {X : E → E}
    (hX : ContDiff ℝ 1 X) (x₀ : E) :
    ∃ U : E × ℝ → C(TimeInterval, E),
      ContDiffAt ℝ 1 U (x₀, 0) ∧
      U (x₀, 0) = cConst TimeInterval x₀ ∧
      (∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
        U z = cConst TimeInterval z.1 +
          z.2 • primitiveTimeCLM
            ((⟨X, hX.continuous⟩ : C(E, E)).comp (U z))) ∧
      ∀ᶠ w in 𝓝 ((x₀, (0 : ℝ)), cConst TimeInterval x₀),
        (w.2 = cConst TimeInterval w.1.1 +
          w.1.2 • primitiveTimeCLM
            ((⟨X, hX.continuous⟩ : C(E, E)).comp w.2)) ↔ U w.1 = w.2 := by
  let G := picardResidual (⟨X, hX.continuous⟩ : C(E, E))
  let u₀ := cConst TimeInterval x₀
  have hG : ContDiffAt ℝ 1 G ((x₀, 0), u₀) :=
    (contDiff_one_picardResidual hX).contDiffAt
  have hinv :
      ((fderiv ℝ G ((x₀, 0), u₀)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E))).IsInvertible := by
    rw [show (fderiv ℝ G ((x₀, 0), u₀)).comp
        (ContinuousLinearMap.inr ℝ (E × ℝ) C(TimeInterval, E)) =
        clId ℝ C(TimeInterval, E) from
          picardResidual_partial_curve_eq_id hX x₀]
    exact ⟨ContinuousLinearEquiv.refl ℝ C(TimeInterval, E), rfl⟩
  let U := hG.implicitFunction (by norm_num) hinv
  refine ⟨U, hG.contDiffAt_implicitFunction (by norm_num) hinv,
    hG.implicitFunction_apply_self (by norm_num) hinv, ?_, ?_⟩
  have hzero : G ((x₀, 0), u₀) = 0 := by simp [G, u₀]
  · filter_upwards [hG.eventually_apply_implicitFunction (by norm_num) hinv] with z hz
    change G (z, U z) = G ((x₀, 0), u₀) at hz
    rw [hzero] at hz
    exact sub_eq_zero.mp (by
      simpa only [G, picardResidual, sub_sub] using hz)
  · filter_upwards [hG.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv] with w hw
    have hzero : G ((x₀, 0), u₀) = 0 := by simp [G, u₀]
    change G w = G ((x₀, 0), u₀) ↔ U w.1 = w.2 at hw
    simpa only [hzero, G, picardResidual, sub_sub, sub_eq_zero] using hw
end OMA.SmoothFlow
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
theorem hasDerivWithinAt_of_integral_equation
    {f g : C(TimeInterval, E)} {c : E} {h : ℝ}
    (heq : f = cConst TimeInterval c + h • primitiveTimeCLM g)
    (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime f s)
      (h • g t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
  have hc := (extendTime g).continuous
  have hd := ((intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 (t : ℝ))
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_smul h).const_add c
  have hd' : HasDerivWithinAt
      (fun u => c + h • ∫ s in 0..u, extendTime g s)
      (h • g t) (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
    simpa only [extendTime_coe, Pi.smul_apply] using hd.hasDerivWithinAt
  apply hd'.congr_of_mem _ t.property
  intro u hu
  have hu' : extendTime f u = f ⟨u, hu⟩ := by
    simp only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hu]
  rw [hu']
  exact congrArg (fun w : C(TimeInterval, E) => w ⟨u, hu⟩) heq
theorem picard_equation_hasDerivWithinAt
    (X : C(E, E)) {u : C(TimeInterval, E)} {x : E} {h : ℝ}
    (heq : u = cConst TimeInterval x +
      h • primitiveTimeCLM (X.comp u)) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime u s)
      (h • X (u t)) (Set.Icc (0 : ℝ) 1) (t : ℝ) :=
  hasDerivWithinAt_of_integral_equation heq t
theorem picard_first_variation_integral
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : E → C(TimeInterval, E)} {x : E}
    {U' : E →L[ℝ] C(TimeInterval, E)} (hU : HasFDeriv U U' x)
    {h : ℝ}
    (heq : ∀ᶠ y in 𝓝 x, U y = cConst TimeInterval y +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U y)))
    (v : E) :
    U' v = cConst TimeInterval v +
      h • primitiveTimeCLM
        (multiplier
          ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
            C(E, E →L[ℝ] E)).comp (U x)) (U' v)) := by
  let C : E →L[ℝ] C(TimeInterval, E) := ContinuousLinearMap.const ℝ TimeInterval
  let V : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) := primitiveTimeCLM
  let D : C(TimeInterval, E) →L[ℝ] C(TimeInterval, E) :=
    multiplierCLM
      ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] E)).comp (U x))
  have hN := (hasFDerivAt_postcomp (K := TimeInterval) hX (U x)).comp x hU
  have hV := V.hasFDerivAt.comp x hN
  have hrhs := C.hasFDerivAt.add (hV.const_smul h)
  have hd : C + h • (V.comp (D.comp U')) = U' := by
    exact (hrhs.congr_of_eventuallyEq heq).unique hU
  have hv := congrArg (fun L : E →L[ℝ] C(TimeInterval, E) => L v) hd
  exact hv.symm
theorem picard_first_variation_hasDerivWithinAt
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : E → C(TimeInterval, E)} {x : E}
    {U' : E →L[ℝ] C(TimeInterval, E)} (hU : HasFDeriv U U' x)
    {h : ℝ}
    (heq : ∀ᶠ y in 𝓝 x, U y = cConst TimeInterval y +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U y)))
    (v : E) (t : TimeInterval) :
    HasDerivWithinAt (fun s => extendTime (U' v) s)
      (h • (fderiv ℝ X (U x t) (U' v t)))
      (Set.Icc (0 : ℝ) 1) (t : ℝ) := by
  exact hasDerivWithinAt_of_integral_equation
    (picard_first_variation_integral hX hU heq v) t
theorem picard_time_derivative_at_zero
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : ℝ → C(TimeInterval, E)} {U' : C(TimeInterval, E)}
    (hU : HasDerivAt U U' 0) {x : E}
    (heq : ∀ᶠ h in 𝓝 (0 : ℝ), U h = cConst TimeInterval x +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U h))) :
    U' = primitiveTimeCLM
      ((⟨X, hX.continuous⟩ : C(E, E)).comp (cConst TimeInterval x)) := by
  have hzero : U 0 = cConst TimeInterval x := by
    simpa only [zero_smul, add_zero] using heq.self_of_nhds
  have hN := (hasFDerivAt_postcomp (K := TimeInterval) hX (U 0)).comp_hasDerivAt 0 hU
  have hV := (primitiveTimeCLM : C(TimeInterval, E) →L[ℝ]
    C(TimeInterval, E)).hasFDerivAt.comp_hasDerivAt 0 hN
  have hrhs := ((hasDerivAt_id (0 : ℝ)).smul hV).const_add
    (cConst TimeInterval x)
  have he := hU.unique (hrhs.congr_of_eventuallyEq heq)
  simpa only [id_eq, compApply, one_smul, zero_smul, zero_add, add_zero, hzero] using he
theorem picard_endpoint_hasDerivAt_zero
    {X : E → E} (hX : ContDiff ℝ 1 X)
    {U : ℝ → C(TimeInterval, E)} {U' : C(TimeInterval, E)}
    (hU : HasDerivAt U U' 0) {x : E}
    (heq : ∀ᶠ h in 𝓝 (0 : ℝ), U h = cConst TimeInterval x +
      h • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U h))) :
    HasDerivAt (fun h => U h ⟨1, by constructor <;> norm_num⟩) (X x) 0 := by
  let t₁ : TimeInterval := ⟨1, by constructor <;> norm_num⟩
  have hd := (ContinuousMap.evalCLM ℝ t₁).hasFDerivAt.comp_hasDerivAt 0 hU
  have hU' := picard_time_derivative_at_zero hX hU heq
  convert hd using 1 <;> try rfl
  simp [hU', t₁, primitiveTimeCLM_apply, extendTime]
end OMA.SmoothFlow
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
def timeRescale (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : C(TimeInterval, TimeInterval) where
  toFun t := ⟨r * (t : ℝ), mul_nonneg hr.1 t.property.1,
    (mul_le_of_le_one_left t.property.1 hr.2).trans t.property.2⟩
  continuous_toFun := by fun_prop
@[simp] theorem timeRescale_coe (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (t : TimeInterval) :
    (timeRescale r hr t : ℝ) = r * (t : ℝ) := rfl
theorem norm_rescale_sub_const_le (u : C(TimeInterval, E)) (x : E)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖u.comp (timeRescale r hr) - cConst TimeInterval x‖ ≤
      ‖u - cConst TimeInterval x‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg (u - cConst TimeInterval x))).2
  intro t
  exact (u - cConst TimeInterval x).norm_coe_le_norm (timeRescale r hr t)
theorem picard_equation_rescale (X : C(E, E))
    {u : C(TimeInterval, E)} {x : E} {h : ℝ}
    (heq : u = cConst TimeInterval x +
      h • primitiveTimeCLM (X.comp u))
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    u.comp (timeRescale r hr) =
      cConst TimeInterval x +
        (h * r) • primitiveTimeCLM (X.comp (u.comp (timeRescale r hr))) := by
  apply ContinuousMap.ext
  intro t
  have hi :
      (∫ s in 0..(t : ℝ), extendTime (X.comp (u.comp (timeRescale r hr))) s) =
        ∫ s in 0..(t : ℝ), extendTime (X.comp u) (r * s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le t.property.1] at hs
      exact ⟨hs.1, hs.2.trans t.property.2⟩
    have hrs : r * s ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hr.1 hs'.1, (mul_le_of_le_one_left hs'.1 hr.2).trans hs'.2⟩
    simp only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hs', Set.projIcc_of_mem zero_le_one hrs]
    rfl
  have hi' :
      r • (∫ s in 0..(t : ℝ), extendTime (X.comp (u.comp (timeRescale r hr))) s) =
        ∫ s in 0..(r * (t : ℝ)), extendTime (X.comp u) s := by
    rw [hi]
    simpa only [mul_zero] using
      (intervalIntegral.smul_integral_comp_mul_left
        (fun s => extendTime (X.comp u) s) (a := 0) (b := (t : ℝ)) r)
  have hu := congrArg (fun v : C(TimeInterval, E) => v (timeRescale r hr t)) heq
  change u (timeRescale r hr t) =
    x + (h * r) • (∫ s in 0..(t : ℝ),
      extendTime (X.comp (u.comp (timeRescale r hr))) s)
  rw [mul_smul, hi']
  exact hu
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
structure LocalPicardData (X : C(E, E)) (x₀ : E) where
  radius : ℝ
  radius_pos : 0 < radius
  curveRadius : ℝ
  curveRadius_pos : 0 < curveRadius
  curves : E × ℝ → C(TimeInterval, E)
  contDiff_at : ∀ z ∈ ball (x₀, (0 : ℝ)) radius, ContDiffAt ℝ 1 curves z
  equation : ∀ z ∈ ball (x₀, (0 : ℝ)) radius,
    curves z = cConst TimeInterval z.1 +
      z.2 • primitiveTimeCLM (X.comp (curves z))
  curve_close : ∀ z ∈ ball (x₀, (0 : ℝ)) radius,
    ‖curves z - cConst TimeInterval x₀‖ < curveRadius
  unique : ∀ z ∈ ball (x₀, (0 : ℝ)) radius, ∀ v : C(TimeInterval, E),
    ‖v - cConst TimeInterval x₀‖ < curveRadius →
    v = cConst TimeInterval z.1 + z.2 • primitiveTimeCLM (X.comp v) →
    curves z = v
theorem exists_localPicardData {X : E → E} (hX : ContDiff ℝ 1 X) (x₀ : E) :
    Nonempty (LocalPicardData (⟨X, hX.continuous⟩ : C(E, E)) x₀) := by
  obtain ⟨U, hU, hzero, heq, huniq⟩ := exists_contDiff_picard_family_unique hX x₀
  let u₀ := cConst TimeInterval x₀
  obtain ⟨δ, hδ, hδuniq⟩ := Metric.mem_nhds_iff.mp huniq
  have hclose : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), ‖U z - u₀‖ < δ := by
    filter_upwards [hU.continuousAt (ball_mem_nhds (U (x₀, 0)) hδ)] with z hz
    simpa only [Set.mem_preimage, mem_ball, hzero, dist_eq_norm, u₀] using hz
  have hall : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)),
      ContDiffAt ℝ 1 U z ∧
      (U z = cConst TimeInterval z.1 +
        z.2 • primitiveTimeCLM ((⟨X, hX.continuous⟩ : C(E, E)).comp (U z))) ∧
      ‖U z - u₀‖ < δ := by
    filter_upwards [hU.eventually (by decide), heq, hclose] with z hc he hn
    exact ⟨hc, he, hn⟩
  obtain ⟨ε, hε, hεall⟩ := Metric.mem_nhds_iff.mp hall
  refine ⟨{
    radius := min ε δ
    radius_pos := lt_min hε hδ
    curveRadius := δ
    curveRadius_pos := hδ
    curves := U
    contDiff_at := ?_
    equation := ?_
    curve_close := ?_
    unique := ?_
  }⟩
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).1
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).2.1
  · intro z hz
    exact (hεall ((ball_subset_ball (min_le_left ε δ)) hz)).2.2
  · intro z hz v hv he
    apply (hδuniq (a := (z, v)) ?_).mp he
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le (min_le_right ε δ),
      by simpa only [dist_eq_norm] using hv⟩
namespace LocalPicardData
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
@[simp] theorem curves_zero {x : E} (hx : dist x x₀ < d.radius) :
    d.curves (x, 0) = cConst TimeInterval x := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  simpa only [zero_smul, add_zero] using d.equation _ hz
theorem rescaled_mem {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (x, h * r) ∈ ball (x₀, (0 : ℝ)) d.radius := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right] at hz ⊢
  refine ⟨hz.1, lt_of_le_of_lt ?_ hz.2⟩
  rw [norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg h)
  simpa only [Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
theorem curves_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    d.curves (x, h * r) = (d.curves (x, h)).comp (timeRescale r hr) := by
  apply d.unique (x, h * r) (d.rescaled_mem hz hr)
  · exact (norm_rescale_sub_const_le _ _ r hr).trans_lt (d.curve_close _ hz)
  · exact picard_equation_rescale X (d.equation _ hz) r hr
end LocalPicardData
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow.LocalPicardData
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
def endpoint (z : E × ℝ) : E :=
  d.curves z ⟨1, by constructor <;> norm_num⟩
theorem contDiffAt_endpoint {z : E × ℝ} (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) :
    ContDiffAt ℝ 1 d.endpoint z := by
  exact (ContinuousMap.evalCLM ℝ (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).contDiff.contDiffAt.comp
    z (d.contDiff_at z hz)
theorem endpoint_zero {x : E} (hx : dist x x₀ < d.radius) :
    d.endpoint (x, 0) = x := by
  simp only [endpoint, d.curves_zero hx, ContinuousMap.const_apply]
theorem endpoint_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    d.endpoint (x, h * r) = extendTime (d.curves (x, h)) r := by
  simp only [endpoint, d.curves_rescale hz r hr, ContinuousMap.comp_apply,
    extendTime, ContinuousMap.coe_mk, Set.projIcc_of_mem zero_le_one hr]
  congr 1
  apply Subtype.ext
  simp only [timeRescale_coe, mul_one]
theorem endpoint_hasDerivAt_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) :
    HasDerivAt (fun t => d.endpoint (x, t)) (X x) 0 := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  have hi : HasDerivAt (fun t : ℝ => (x, t)) (0, (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) x).prodMk (hasDerivAt_id (0 : ℝ))
  have hu := ((d.contDiff_at _ hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 hi
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
      d.curves (x, t) = cConst TimeInterval x +
        t • primitiveTimeCLM (X.comp (d.curves (x, t))) := by
    filter_upwards [hi.continuousAt (isOpen_ball.mem_nhds hz)] with t ht
    exact d.equation _ ht
  exact picard_endpoint_hasDerivAt_zero hX hu heq
theorem endpoint_hasDerivAt_of_ratio
    {x : E} {h t : ℝ} (hh : h ≠ 0)
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (ht : t / h ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => d.endpoint (x, s)) (X (d.endpoint (x, t))) t := by
  let u := d.curves (x, h)
  let r : TimeInterval := ⟨t / h, ht.1.le, ht.2.le⟩
  have hdw := picard_equation_hasDerivWithinAt X (d.equation _ hz) r
  have hd : HasDerivAt (fun s => extendTime u s)
      (h • X (extendTime u (t / h))) (t / h) := by
    change HasDerivAt (fun s => extendTime (d.curves (x, h)) s)
      (h • X (extendTime (d.curves (x, h)) (r : ℝ))) (r : ℝ)
    simpa only [extendTime_coe] using
      hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hratio : HasDerivAt (fun s : ℝ => s / h) (1 / h) t :=
    (hasDerivAt_id t).div_const h
  have heq : (fun s => d.endpoint (x, s)) =ᶠ[𝓝 t]
      (fun s => extendTime u (s / h)) := by
    filter_upwards [hratio.continuousAt (isOpen_Ioo.mem_nhds ht)] with s hs
    have hs' : h * (s / h) = s := by field_simp
    simpa only [hs'] using d.endpoint_rescale hz (s / h) ⟨hs.1.le, hs.2.le⟩
  have heval : d.endpoint (x, t) = extendTime u (t / h) := heq.self_of_nhds
  have hcomp := hd.scomp t hratio
  have hcomp' : HasDerivAt (fun s => extendTime u (s / h))
      (X (d.endpoint (x, t))) t := by
    simpa only [Function.comp_def, one_div, smul_smul, inv_mul_cancel₀ hh, one_smul, ← heval] using hcomp
  exact hcomp'.congr_of_eventuallyEq heq
theorem endpoint_hasDerivAt (hX : ContDiff ℝ 1 X)
    {x : E} {t : ℝ}
    (hx : dist x x₀ < d.radius / 3)
    (ht : t ∈ Ioo (-(d.radius / 3)) (d.radius / 3)) :
    HasDerivAt (fun s => d.endpoint (x, s)) (X (d.endpoint (x, t))) t := by
  by_cases ht0 : t = 0
  · subst t
    have hx' : dist x x₀ < d.radius := by linarith [d.radius_pos]
    simpa only [d.endpoint_zero hx'] using d.endpoint_hasDerivAt_zero hX hx'
  · apply d.endpoint_hasDerivAt_of_ratio (h := 2 * t) (mul_ne_zero (by norm_num) ht0)
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      refine ⟨by dsimp; linarith [d.radius_pos], ?_⟩
      have hta : |t| < d.radius / 3 := abs_lt.mpr ht
      dsimp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change 2 * |t| < d.radius
      linarith [d.radius_pos]
    · have hr : t / (2 * t) = (1 / 2 : ℝ) := by field_simp
      rw [hr]
      constructor <;> norm_num
end OMA.SmoothFlow.LocalPicardData
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow.LocalPicardData
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
variable {X : C(E, E)} {x₀ : E} (d : LocalPicardData X x₀)
def initialDerivative (z : E × ℝ) : E →L[ℝ] C(TimeInterval, E) :=
  (fderiv ℝ d.curves z).comp (ContinuousLinearMap.inl ℝ E ℝ)
theorem hasFDerivAt_curves_initial {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) :
    HasFDeriv (fun y => d.curves (y, h)) (d.initialDerivative (x, h)) x := by
  have hi : HasFDeriv (fun y : E => (y, h)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const h x)
  exact ((d.contDiff_at _ hz).differentiableAt (by norm_num)).hasFDerivAt.comp x hi
theorem initialDerivative_continuousAt {z : E × ℝ}
    (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) :
    ContAt d.initialDerivative z := by
  exact ((d.contDiff_at _ hz).continuousAt_fderiv (by norm_num)).clm_comp continuousAt_const
theorem fderiv_endpoint_initial {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h)) x v =
      d.initialDerivative (x, h) v ⟨1, by constructor <;> norm_num⟩ := by
  have hd := (ContinuousMap.evalCLM ℝ
    (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).hasFDerivAt.comp x
      (d.hasFDerivAt_curves_initial hz)
  exact congrArg (fun L : E →L[ℝ] E => L v) hd.fderiv
theorem first_variation_integral (hX : ContDiff ℝ 1 X)
    {x : E} {h : ℝ} (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    d.initialDerivative (x, h) v = cConst TimeInterval v +
      h • primitiveTimeCLM
        (multiplier
          ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
            C(E, E →L[ℝ] E)).comp (d.curves (x, h)))
          (d.initialDerivative (x, h) v)) := by
  apply picard_first_variation_integral hX (d.hasFDerivAt_curves_initial hz)
  have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
  filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
  exact d.equation _ hy
theorem initialDerivative_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    d.initialDerivative (x, 0) v = cConst TimeInterval v := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  simpa only [zero_smul, add_zero] using d.first_variation_integral hX hz v
theorem fderiv_endpoint_initial_rescale {x : E} {h : ℝ}
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h * r)) x v =
      extendTime (d.initialDerivative (x, h) v) r := by
  let tr : TimeInterval := ⟨r, hr⟩
  have hd := (ContinuousMap.evalCLM ℝ tr).hasFDerivAt.comp x
    (d.hasFDerivAt_curves_initial hz)
  have heq : (fun y => d.endpoint (y, h * r)) =ᶠ[𝓝 x]
      (fun y => d.curves (y, h) tr) := by
    have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
    simpa only [extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one hr, tr] using d.endpoint_rescale hy r hr
  have he := congrArg (fun L : E →L[ℝ] E => L v)
    (hd.congr_of_eventuallyEq heq).fderiv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply,
    extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    Set.projIcc_of_mem zero_le_one hr, tr] using he
theorem endpoint_first_variation_of_ratio (hX : ContDiff ℝ 1 X)
    {x : E} {h t : ℝ} (hh : h ≠ 0)
    (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius)
    (ht : t / h ∈ Ioo (0 : ℝ) 1) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
  let A := d.initialDerivative (x, h) v
  let r : TimeInterval := ⟨t / h, ht.1.le, ht.2.le⟩
  have hU := d.hasFDerivAt_curves_initial hz
  have heqU : ∀ᶠ y in 𝓝 x, d.curves (y, h) = cConst TimeInterval y +
      h • primitiveTimeCLM (X.comp (d.curves (y, h))) := by
    have hi : ContAt (fun y : E => (y, h)) x := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with y hy
    exact d.equation _ hy
  have hdw := picard_first_variation_hasDerivWithinAt hX hU heqU v r
  have hd : HasDerivAt (fun s => extendTime A s)
      (h • fderiv ℝ X (extendTime (d.curves (x, h)) (t / h))
        (extendTime A (t / h))) (t / h) := by
    simpa only [A, r, extendTime, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Set.projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩] using
      hdw.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hratio : HasDerivAt (fun s : ℝ => s / h) (1 / h) t :=
    (hasDerivAt_id t).div_const h
  have heq : (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v) =ᶠ[𝓝 t]
      (fun s => extendTime A (s / h)) := by
    filter_upwards [hratio.continuousAt (isOpen_Ioo.mem_nhds ht)] with s hs
    have hs' : h * (s / h) = s := by field_simp
    simpa only [hs', A] using
      d.fderiv_endpoint_initial_rescale hz (s / h) ⟨hs.1.le, hs.2.le⟩ v
  have heval := heq.self_of_nhds
  have hbase : d.endpoint (x, t) = extendTime (d.curves (x, h)) (t / h) := by
    have ht' : h * (t / h) = t := by field_simp
    simpa only [ht'] using d.endpoint_rescale hz (t / h) ⟨ht.1.le, ht.2.le⟩
  have hcomp := hd.scomp t hratio
  have hcomp' : HasDerivAt (fun s => extendTime A (s / h))
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
    simpa only [Function.comp_def, one_div, smul_smul, inv_mul_cancel₀ hh,
      one_smul, ← heval, ← hbase] using hcomp
  exact hcomp'.congr_of_eventuallyEq heq
omit [CompleteSpace E] in
theorem hasDerivAt_zero_of_eventually_eq_add_smul
    {f g : ℝ → E} {v : E} (hg : ContAt g 0)
    (heq : ∀ᶠ t in 𝓝 (0 : ℝ), f t = v + t • g t) :
    HasDerivAt f (g 0) 0 := by
  have hf0 : f 0 = v := by
    simpa only [zero_smul, add_zero] using heq.self_of_nhds
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have hslope : (fun t : ℝ => t⁻¹ • (f (0 + t) - f 0)) =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
    have htn : t ≠ 0 := ht0
    simp only [zero_add, ht, hf0, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htn, one_smul]
  exact (tendsto_congr' hslope).mpr (hg.mono_left nhdsWithin_le_nhds)
def variationKernel (hX : ContDiff ℝ 1 X) (z : E × ℝ) (v : E) : E :=
  primitiveTimeCLM
    (multiplier
      ((⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩ :
        C(E, E →L[ℝ] E)).comp (d.curves z))
      (d.initialDerivative z v)) ⟨1, by constructor <;> norm_num⟩
theorem variationKernel_continuousAt (hX : ContDiff ℝ 1 X)
    {z : E × ℝ} (hz : z ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    ContAt (fun z => d.variationKernel hX z v) z := by
  let D : C(E, E →L[ℝ] E) := ⟨fderiv ℝ X, (contDiff_one_iff_fderiv.mp hX).2⟩
  have hN := D.continuous_postcomp.continuousAt.comp (d.contDiff_at _ hz).continuousAt
  have hM := multiplierCLM.continuous.continuousAt.comp hN
  have hV := (d.initialDerivative_continuousAt hz).clm_apply (continuousAt_const (y := v))
  have hP := primitiveTimeCLM.continuous.continuousAt.comp (hM.clm_apply hV)
  exact (ContinuousMap.evalCLM ℝ
    (⟨1, by constructor <;> norm_num⟩ : TimeInterval)).continuous.continuousAt.comp hP
theorem variationKernel_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    d.variationKernel hX (x, 0) v = fderiv ℝ X x v := by
  unfold variationKernel
  rw [d.curves_zero hx, d.initialDerivative_zero hX hx v]
  simp [primitiveTimeCLM_apply, extendTime]
theorem endpoint_initial_integral (hX : ContDiff ℝ 1 X)
    {x : E} {h : ℝ} (hz : (x, h) ∈ ball (x₀, (0 : ℝ)) d.radius) (v : E) :
    fderiv ℝ (fun y => d.endpoint (y, h)) x v =
      v + h • d.variationKernel hX (x, h) v := by
  rw [d.fderiv_endpoint_initial hz]
  exact congrArg (fun u : C(TimeInterval, E) => u ⟨1, by constructor <;> norm_num⟩)
    (d.first_variation_integral hX hz v)
theorem endpoint_first_variation_zero (hX : ContDiff ℝ 1 X)
    {x : E} (hx : dist x x₀ < d.radius) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X x v) 0 := by
  have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
    simpa only [mem_ball, dist_prod_same_right] using hx
  have hi : ContAt (fun t : ℝ => (x, t)) 0 := continuousAt_const.prodMk continuousAt_id
  have hc := (d.variationKernel_continuousAt hX hz v).comp hi
  have heq : ∀ᶠ t in 𝓝 (0 : ℝ),
      fderiv ℝ (fun y => d.endpoint (y, t)) x v =
        v + t • d.variationKernel hX (x, t) v := by
    filter_upwards [hi (isOpen_ball.mem_nhds hz)] with t ht
    exact d.endpoint_initial_integral hX ht v
  have hd := hasDerivAt_zero_of_eventually_eq_add_smul hc heq
  simpa only [compApply, d.variationKernel_zero hX hx v] using hd
theorem endpoint_first_variation (hX : ContDiff ℝ 1 X)
    {x : E} {t : ℝ}
    (hx : dist x x₀ < d.radius / 3)
    (ht : t ∈ Ioo (-(d.radius / 3)) (d.radius / 3)) (v : E) :
    HasDerivAt (fun s => fderiv ℝ (fun y => d.endpoint (y, s)) x v)
      (fderiv ℝ X (d.endpoint (x, t))
        (fderiv ℝ (fun y => d.endpoint (y, t)) x v)) t := by
  by_cases ht0 : t = 0
  · subst t
    have hx' : dist x x₀ < d.radius := by linarith [d.radius_pos]
    have hz : (x, (0 : ℝ)) ∈ ball (x₀, (0 : ℝ)) d.radius := by
      simpa only [mem_ball, dist_prod_same_right] using hx'
    simpa only [d.endpoint_zero hx', d.fderiv_endpoint_initial hz v,
      d.initialDerivative_zero hX hx' v, ContinuousMap.const_apply] using
      d.endpoint_first_variation_zero hX hx' v
  · apply d.endpoint_first_variation_of_ratio hX (h := 2 * t)
      (mul_ne_zero (by norm_num) ht0) ?_ ?_ v
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
      refine ⟨by dsimp; linarith [d.radius_pos], ?_⟩
      have hta : |t| < d.radius / 3 := abs_lt.mpr ht
      dsimp
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      change 2 * |t| < d.radius
      linarith [d.radius_pos]
    · have hr : t / (2 * t) = (1 / 2 : ℝ) := by field_simp
      rw [hr]
      constructor <;> norm_num
end OMA.SmoothFlow.LocalPicardData
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E] [CompleteSpace E]
theorem exists_contDiff_local_flow_with_variation {X : E → E}
    (hX : ContDiff ℝ 1 X) (x₀ : E) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ 1 Φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ x ∈ ball x₀ r, Φ (x, 0) = x) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => Φ (x, s)) (X (Φ (x, t))) t) ∧
      ∀ x ∈ ball x₀ r, ∀ v : E, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => fderiv ℝ (fun y => Φ (y, s)) x v)
          (fderiv ℝ X (Φ (x, t)) (fderiv ℝ (fun y => Φ (y, t)) x v)) t := by
  obtain ⟨d⟩ := exists_localPicardData hX x₀
  refine ⟨d.radius / 3, div_pos d.radius_pos (by norm_num), d.endpoint, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply (d.contDiffAt_endpoint ?_).contDiffWithinAt
    rcases hz with ⟨hx, ht⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨?_, ?_⟩
    · have hx' := mem_ball.mp hx
      linarith [d.radius_pos]
    · have ht' := abs_lt.mpr ht
      rw [Real.norm_eq_abs]
      linarith [d.radius_pos]
  · intro x hx
    apply d.endpoint_zero
    have hx' := mem_ball.mp hx
    linarith [d.radius_pos]
  · intro x hx t ht
    exact d.endpoint_hasDerivAt hX (mem_ball.mp hx) ht
  · intro x hx v t ht
    exact d.endpoint_first_variation hX (mem_ball.mp hx) ht v
end OMA.SmoothFlow
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  [FinDim ℝ E]
theorem exists_global_contDiff_extension
    {X : E → E} {V : Set E} (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V)
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ Y : E → E, ContDiff ℝ 1 Y ∧ Y =ᶠ[𝓝 x₀] X := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx₀)
  let b : ContDiffBump x₀ :=
    { rIn := ε / 4
      rOut := ε / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupp : tsupport b ⊆ V := by
    intro y hy
    rw [b.tsupport_eq] at hy
    apply hball
    rw [mem_ball]
    have hy' := mem_closedBall.mp hy
    dsimp [b] at hy'
    linarith
  let Y : E → E := fun y => b y • X y
  refine ⟨Y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ V
    · exact b.contDiffAt.smul ((hX y hy).contDiffAt (hV.mem_nhds hy))
    · have hb : y ∉ tsupport b := fun h => hy (hsupp h)
      have he : Y =ᶠ[𝓝 y] (fun _ => (0 : E)) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hb] with z hz
        simp only [Y, hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [Y, hy, Pi.one_apply, one_smul]
end OMA.SmoothFlow
end
noncomputable section
open Set
open scoped ContDiff
namespace OMA.PeriodicObstruction
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
structure LocalFlowVariationData (X : E → E) (V : Set E) (x₀ : E) where
  timeRadius : ℝ
  timeRadius_pos : 0 < timeRadius
  initialDomain : Set E
  isOpen_initialDomain : IsOpen initialDomain
  initial_mem : x₀ ∈ initialDomain
  initialDomain_subset : initialDomain ⊆ V
  flow : E → ℝ → E
  jointly_contDiff : ContDiffOn ℝ 1 (fun z : E × ℝ => flow z.1 z.2)
    (initialDomain ×ˢ Ioo (-timeRadius) timeRadius)
  at_zero : ∀ x ∈ initialDomain, flow x 0 = x
  stays_in_chart : ∀ x ∈ initialDomain, ∀ t ∈ Ioo (-timeRadius) timeRadius,
    flow x t ∈ V
  equation : ∀ x ∈ initialDomain, ∀ t ∈ Ioo (-timeRadius) timeRadius,
    HasDerivAt (flow x) (X (flow x t)) t
  first_variation : ∀ x ∈ initialDomain, ∀ v : E,
    ∀ t ∈ Ioo (-timeRadius) timeRadius,
      HasDerivAt (fun s => fderiv ℝ (fun y => flow y s) x v)
        (fderiv ℝ X (flow x t) (fderiv ℝ (fun y => flow y t) x v)) t
def LocalFlowVariationExistenceClaim [FinDim ℝ E] : Prop :=
  ∀ (X : E → E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ X V →
    ∀ x₀ ∈ V, Nonempty (LocalFlowVariationData X V x₀)
end OMA.PeriodicObstruction
end
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OMA.SmoothFlow
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  [FinDim ℝ E]
theorem exists_contDiff_local_flow_on_open_with_variation
    {X : E → E} {V : Set E} (hV : IsOpen V) (hX : ContDiffOn ℝ 1 X V)
    {x₀ : E} (hx₀ : x₀ ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ V ∧ ∃ Φ : E × ℝ → E,
      ContDiffOn ℝ 1 Φ (ball x₀ r ×ˢ Ioo (-r) r) ∧
      (∀ x ∈ ball x₀ r, Φ (x, 0) = x) ∧
      (∀ z ∈ ball x₀ r ×ˢ Ioo (-r) r, Φ z ∈ V) ∧
      (∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => Φ (x, s)) (X (Φ (x, t))) t) ∧
      ∀ x ∈ ball x₀ r, ∀ v : E, ∀ t ∈ Ioo (-r) r,
        HasDerivAt (fun s => fderiv ℝ (fun y => Φ (y, s)) x v)
          (fderiv ℝ X (Φ (x, t)) (fderiv ℝ (fun y => Φ (y, t)) x v)) t := by
  letI : CompleteSpace E := finComplete ℝ E
  obtain ⟨Y, hY, hYX⟩ := exists_global_contDiff_extension hV hX hx₀
  obtain ⟨R, hR, Φ, hΦ, hzero, hode, hvar⟩ := exists_contDiff_local_flow_with_variation hY x₀
  have hbase : (x₀, (0 : ℝ)) ∈ ball x₀ R ×ˢ Ioo (-R) R := by
    exact ⟨mem_ball_self hR, by constructor <;> linarith⟩
  have hcont : ContAt Φ (x₀, (0 : ℝ)) :=
    ((hΦ _ hbase).contDiffAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds hbase)).continuousAt
  have htend : Tendsto Φ (𝓝 (x₀, (0 : ℝ))) (𝓝 x₀) := by
    simpa only [hzero x₀ (mem_ball_self hR)] using hcont.tendsto
  have hgood₀ : ∀ᶠ y in 𝓝 x₀, y ∈ V ∧ Y =ᶠ[𝓝 y] X := by
    filter_upwards [hV.mem_nhds hx₀, hYX.eventuallyEq_nhds] with y hy he
    exact ⟨hy, he⟩
  have hgood : ∀ᶠ z in 𝓝 (x₀, (0 : ℝ)), Φ z ∈ V ∧ Y =ᶠ[𝓝 (Φ z)] X :=
    htend.eventually hgood₀
  obtain ⟨δ, hδ, hδgood⟩ := Metric.mem_nhds_iff.mp hgood
  let r := min R δ / 2
  have hr : 0 < r := div_pos (lt_min hR hδ) (by norm_num)
  have hrR : r ≤ R := by dsimp [r]; linarith [min_le_left R δ]
  have hrδ : r ≤ δ := by dsimp [r]; linarith [min_le_right R δ]
  have hsub : ball x₀ r ×ˢ Ioo (-r) r ⊆ ball x₀ R ×ˢ Ioo (-R) R := by
    intro z hz
    exact ⟨ball_subset_ball hrR hz.1, by
      rcases hz.2 with ⟨ha, hb⟩
      constructor <;> linarith⟩
  have hsubδ : ball x₀ r ×ˢ Ioo (-r) r ⊆ ball (x₀, (0 : ℝ)) δ := by
    intro z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    refine ⟨(mem_ball.mp hz.1).trans_le hrδ, ?_⟩
    simpa only [Real.norm_eq_abs] using (abs_lt.mpr hz.2).trans_le hrδ
  have hxV : ball x₀ r ⊆ V := by
    intro x hx
    have hz : (x, (0 : ℝ)) ∈ ball x₀ r ×ˢ Ioo (-r) r :=
      ⟨hx, by constructor <;> linarith⟩
    have h := (hδgood (hsubδ hz)).1
    simpa only [hzero x (ball_subset_ball hrR hx)] using h
  refine ⟨r, hr, hxV, Φ, hΦ.mono hsub, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hzero x (ball_subset_ball hrR hx)
  · intro z hz
    exact (hδgood (hsubδ hz)).1
  · intro x hx t ht
    have hz := hsub (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩)
    have hd := hode x hz.1 t hz.2
    rwa [(hδgood (hsubδ (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩))).2.self_of_nhds] at hd
  · intro x hx v t ht
    have hz := hsub (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩)
    have hd := hvar x hz.1 v t hz.2
    have he := (hδgood (hsubδ (show (x, t) ∈ ball x₀ r ×ˢ Ioo (-r) r from ⟨hx, ht⟩))).2
    rwa [he.fderiv_eq] at hd
theorem localFlowVariationExistenceClaim_proved :
    OMA.PeriodicObstruction.LocalFlowVariationExistenceClaim (E := E) := by
  intro X V hV hX x₀ hx₀
  obtain ⟨r, hr, hsub, Φ, hΦ, hzero, hstay, hode, hvar⟩ :=
    exists_contDiff_local_flow_on_open_with_variation hV
      (hX.of_le (by simp)) hx₀
  exact ⟨{
    timeRadius := r
    timeRadius_pos := hr
    initialDomain := ball x₀ r
    isOpen_initialDomain := isOpen_ball
    initial_mem := mem_ball_self hr
    initialDomain_subset := hsub
    flow := fun x t => Φ (x, t)
    jointly_contDiff := hΦ
    at_zero := hzero
    stays_in_chart := fun x hx t ht => hstay (x, t) ⟨hx, ht⟩
    equation := hode
    first_variation := hvar
  }⟩
end OMA.SmoothFlow
end
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open scoped ContDiff InnerProductSpace
variable {V : Type*} [NormedAdd V] [InnerProductSpace ℝ V]
theorem rayleigh_vertical_identity
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    {u : V} (hu : u ≠ 0) (w : V)
    (hzero : HasDerivAt (fun t : ℝ =>
      B (u + t • w) (u + t • w) / inner ℝ (u + t • w) (u + t • w)) 0 0) :
    B u w = (B u u / inner ℝ u u) * inner ℝ u w := by
  have hnum : HasDerivAt (fun t : ℝ => B (u + t • w) (u + t • w))
      (2 * B u w) 0 := by
    have hpoly := (((hasDerivAt_const (0 : ℝ) (B u u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B w u))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (B u w))).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (B w w))
    convert! hpoly using 1
    · ext t
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    · rw [hB w u]
      simp only [id_eq]
      ring
  have hden : HasDerivAt (fun t : ℝ => inner ℝ (u + t • w) (u + t • w))
      (2 * inner ℝ u w) 0 := by
    have hpoly := (((hasDerivAt_const (0 : ℝ) (inner ℝ u u)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ w u))).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u w))).add
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).mul_const (inner ℝ w w))
    convert! hpoly using 1
    · ext t
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, Pi.add_apply, Pi.mul_apply, id_eq]
      ring
    · rw [real_inner_comm w u]
      simp only [id_eq]
      ring
  have hD : inner ℝ u u ≠ 0 := inner_self_ne_zero.mpr hu
  have hquot := hnum.div hden (by simpa using hD)
  have heq := hquot.unique hzero
  simp only [zero_smul, add_zero] at heq
  have hn := (div_eq_iff (pow_ne_zero 2 hD)).mp heq
  have hmul : B u w * inner ℝ u u = B u u * inner ℝ u w := by
    nlinarith only [hn]
  calc
    B u w = (B u w * inner ℝ u u) / inner ℝ u u :=
      (mul_div_cancel_right₀ _ hD).symm
    _ = (B u u * inner ℝ u w) / inner ℝ u u := by rw [hmul]
    _ = (B u u / inner ℝ u u) * inner ℝ u w := by ring
theorem exists_scalar_diagonal_of_vertical_identity [Nontrivial V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ u v, B u v = B v u)
    (hcrit : ∀ u : V, u ≠ 0 → ∀ w : V,
      B u w = (B u u / inner ℝ u u) * inner ℝ u w) :
    ∃ c : ℝ, ∀ u : V, B u u = c * inner ℝ u u := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  let c := B e e / inner ℝ e e
  have hEe (w : V) : B e w = c * inner ℝ e w := hcrit e he w
  refine ⟨c, fun u => ?_⟩
  by_cases hu : u = 0
  · subst u
    simp
  by_cases hue : inner ℝ u e = 0
  · have heu : inner ℝ e u = 0 := by rwa [real_inner_comm]
    have hsum : u + e ≠ 0 := by
      intro h
      have hi := congrArg (fun v : V => inner ℝ v e) h
      simp only [inner_add_left, hue, zero_add, inner_zero_left] at hi
      exact (inner_self_ne_zero.mpr he) hi
    have hv := hcrit (u + e) hsum e
    have hUe : B u e = 0 := by rw [hB u e, hEe u, heu, mul_zero]
    have hpair : B (u + e) e = c * inner ℝ e e := by
      rw [map_add, LinearMap.add_apply, hUe, hEe e, zero_add]
    have hinner : inner ℝ (u + e) e = inner ℝ e e := by
      rw [inner_add_left, hue, zero_add]
    rw [hpair, hinner] at hv
    have hc : B (u + e) (u + e) / inner ℝ (u + e) (u + e) = c :=
      (mul_right_cancel₀ (inner_self_ne_zero.mpr he)) hv.symm
    have hw := hcrit (u + e) hsum u
    rw [hc] at hw
    simpa only [map_add, LinearMap.add_apply, inner_add_left, hEe u, heu,
      mul_zero, add_zero] using hw
  · have hv := hcrit u hu e
    rw [hB u e, hEe u, real_inner_comm u e] at hv
    have hc : B u u / inner ℝ u u = c := (mul_right_cancel₀ hue) hv.symm
    exact (div_eq_iff (inner_self_ne_zero.mpr hu)).mp hc
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def HasZeroHamiltonianDifferential : Prop :=
  ∀ (a : Cotangent I M) (w : Phase E), w ∈ puncturedChartDomain I a →
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w = 0
theorem rayleigh_line_hasDerivAt_zero
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (q : M) (u w : Tan I q) (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      ricci I q (u + t • w) (u + t • w) /
        inner ℝ (u + t • w) (u + t • w)) 0 0 := by
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  letI : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
  let D := InnerProductSpace.toDual ℝ (Tan I q)
  let a : Cotangent I M := ⟨q, D u⟩
  let b : Cotangent I M := ⟨q, D w⟩
  let c := extChartAt (cotangentModel I) a
  let β : ℝ → Cotangent I M := fun t => ⟨q, D (u + t • w)⟩
  let η : ℝ → Phase E := fun t => c a + t • (0, (c b).2)
  have ha : a.2 ≠ 0 := by
    change D u ≠ 0
    intro h
    apply hu
    apply D.injective
    simpa only [map_zero] using h
  have has : a ∈ c.source := mem_extChartAt_source a
  have hw : c a ∈ puncturedChartDomain I a :=
    ⟨c.map_source has, mt (cotangent_extChartAt_snd_eq_zero_iff I a a has).mp ha⟩
  have hβsource (t : ℝ) : β t ∈ c.source := by
    rw [cotangent_extChartAt_source]
    exact mem_chart_source H q
  have hchartline (t : ℝ) : c (β t) = η t := by
    apply Prod.ext
    · change (extChartAt (cotangentModel I) a (β t)).1 =
        (extChartAt (cotangentModel I) a a).1 + t • (0 : E)
      rw [cotangent_extChartAt_fst, cotangent_extChartAt_fst]
      simp only [β, a, smul_zero, add_zero]
    · change (extChartAt (cotangentModel I) a (β t)).2 =
        (extChartAt (cotangentModel I) a a).2 + t •
          (extChartAt (cotangentModel I) a b).2
      rw [cotangent_extChartAt_snd, cotangent_extChartAt_snd, cotangent_extChartAt_snd]
      dsimp only [β, a, b]
      simp only [map_add, map_smul, ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp]
  have hFd : HasFDeriv (hamiltonian I ∘ c.symm) (0 : Phase E →L[ℝ] ℝ) (c a) := by
    rw [← hzero a (c a) hw]
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).differentiableAt (by simp)).hasFDerivAt
  have hη : HasDerivAt η (0, (c b).2) 0 := by
    simpa only [η, zero_add, one_smul, Pi.add_apply, id_eq] using!
      (hasDerivAt_const (0 : ℝ) (c a)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (0, (c b).2))
  have hline : HasDerivAt (fun t => hamiltonian I (c.symm (η t))) 0 0 := by
    have h := hFd.comp_hasDerivAt_of_eq 0 hη (by simp [η])
    simpa only [compApply, ContinuousLinearMap.zero_apply] using! h
  have heq : (fun t => hamiltonian I (c.symm (η t))) =
      (fun t : ℝ => ricci I q (u + t • w) (u + t • w) /
        inner ℝ (u + t • w) (u + t • w)) := by
    funext t
    rw [← hchartline t, c.left_inv (hβsource t)]
    simp only [hamiltonian, β, D, LinearIsometryEquiv.symm_apply_apply]
  rwa [heq] at hline
theorem ricci_vertical_identity
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (q : M) (u w : Tan I q) (hu : u ≠ 0) :
    ricci I q u w = (ricci I q u u / inner ℝ u u) * inner ℝ u w := by
  exact rayleigh_vertical_identity (OMA.RicciRegularity.ricciBilin I q)
    (fun u v => ricci_symm I q u v) hu w
    (rayleigh_line_hasDerivAt_zero I hzero q u w hu)
theorem exists_ricci_factor_at [Nontrivial E]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) (q : M) :
    ∃ c : ℝ, ∀ u v : Tan I q, ricci I q u v = c * inner ℝ u v := by
  letI : Nontrivial (Tan I q) := inferInstanceAs (Nontrivial E)
  obtain ⟨c, hc⟩ := exists_scalar_diagonal_of_vertical_identity
    (OMA.RicciRegularity.ricciBilin I q) (fun u v => ricci_symm I q u v)
    (fun u hu w => ricci_vertical_identity I hzero q u w hu)
  exact ⟨c, fun u v => ricci_eq_of_diagonal I hc u v⟩
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem exists_open_hamiltonian_const_neighborhood
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (a : Cotangent I M) (ha : a.2 ≠ 0) :
    ∃ U : Set (Cotangent I M), IsOpen U ∧ a ∈ U ∧
      (∀ z ∈ U, z.2 ≠ 0) ∧ (∀ z ∈ U, hamiltonian I z = hamiltonian I a) := by
  let c := extChartAt (cotangentModel I) a
  let ξ : Phase E := c a
  let F : Phase E → ℝ := hamiltonian I ∘ c.symm
  have has : a ∈ c.source := mem_extChartAt_source a
  have hξ : ξ ∈ puncturedChartDomain I a :=
    ⟨c.map_source has, mt (cotangent_extChartAt_snd_eq_zero_iff I a a has).mp ha⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_puncturedChartDomain I a) ξ hξ
  have hdiff : DifferentiableOn ℝ F (Metric.ball ξ r) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a (hball hw).1 (hball hw).2).differentiableAt
      (by simp)).differentiableWithinAt
  have hder : EqOn (fderiv ℝ F) 0 (Metric.ball ξ r) :=
    fun w hw => hzero a w (hball hw)
  have hconst (w : Phase E) (hw : w ∈ Metric.ball ξ r) : F w = F ξ :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball ξ r).isPreconnected
      hdiff hder hw (Metric.mem_ball_self hr)
  let U := c.source ∩ c ⁻¹' Metric.ball ξ r
  have hU : IsOpen U :=
    isOpen_extChartAt_preimage' (I := cotangentModel I) a Metric.isOpen_ball
  refine ⟨U, hU, ⟨has, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · intro z hz
    exact mt (cotangent_extChartAt_snd_eq_zero_iff I a z hz.1).mpr (hball hz.2).2
  · intro z hz
    have h := hconst (c z) hz.2
    simpa only [F, ξ, compApply, c.left_inv hz.1, c.left_inv has] using h
theorem hamiltonian_eq_factor (factor : M → ℝ)
    (hfactor : ∀ q : M, ∀ u v : Tan I q, ricci I q u v = factor q * inner ℝ u v)
    (z : Cotangent I M) (hz : z.2 ≠ 0) : hamiltonian I z = factor z.1 := by
  change ricci I z.1 (OMA.RicciRegularity.metricDual I z) (OMA.RicciRegularity.metricDual I z) /
    inner ℝ (OMA.RicciRegularity.metricDual I z) (OMA.RicciRegularity.metricDual I z) = factor z.1
  rw [hfactor]
  exact mul_div_cancel_right₀ _
    (inner_self_ne_zero.mpr ((OMA.RicciRegularity.metricDual_ne_zero_iff I z).mpr hz))
theorem isLocallyConstant_factor [Nontrivial E]
    (hzero : HasZeroHamiltonianDifferential I (M := M))
    (factor : M → ℝ)
    (hfactor : ∀ q : M, ∀ u v : Tan I q, ricci I q u v = factor q * inner ℝ u v) :
    IsLocallyConstant factor := by
  classical
  apply (IsLocallyConstant.iff_exists_open factor).mpr
  intro q
  letI : Nontrivial (Tan I q) := inferInstanceAs (Nontrivial E)
  letI : FinDim ℝ (Tan I q) := inferInstanceAs (FinDim ℝ E)
  letI : CompleteSpace (Tan I q) := finComplete ℝ (Tan I q)
  obtain ⟨u, hu⟩ := exists_ne (0 : Tan I q)
  let D := InnerProductSpace.toDual ℝ (Tan I q)
  let a : Cotangent I M := ⟨q, D u⟩
  have ha : a.2 ≠ 0 := by
    change D u ≠ 0
    intro h
    apply hu
    apply D.injective
    simpa only [map_zero] using h
  obtain ⟨U, hU, haU, hUnz, hUc⟩ := exists_open_hamiltonian_const_neighborhood I hzero a ha
  have hπ : IsOpenMap (fun z : Cotangent I M => z.1) :=
    FiberBundle.isOpenMap_proj (E →L[ℝ] ℝ)
      (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
  refine ⟨(fun z : Cotangent I M => z.1) '' U, hπ U hU, ⟨a, haU, rfl⟩, ?_⟩
  rintro q' ⟨z, hz, rfl⟩
  exact (hamiltonian_eq_factor I factor hfactor z (hUnz z hz)).symm.trans
    ((hUc z hz).trans (hamiltonian_eq_factor I factor hfactor a ha))
theorem exists_hamiltonian_const_of_zero_differential [ConnectedSpace M]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) :
    ∃ c : ℝ, ∀ z : Cotangent I M, z.2 ≠ 0 → hamiltonian I z = c := by
  classical
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI := hE
    refine ⟨0, fun z hz => ?_⟩
    letI : Subsingleton (Tan I z.1) := inferInstanceAs (Subsingleton E)
    have hp : z.2 = 0 := by
      apply clExt
      intro v
      have hv : v = 0 := Subsingleton.elim _ _
      simp only [hv, map_zero, ContinuousLinearMap.zero_apply]
    exact (hz hp).elim
  · letI := hE
    choose factor hfactor using (fun q : M => exists_ricci_factor_at I hzero q)
    obtain ⟨c, hc⟩ := (isLocallyConstant_factor I hzero factor hfactor).exists_eq_const
    refine ⟨c, fun z hz => ?_⟩
    rw [hamiltonian_eq_factor I factor hfactor z hz, hc]
    rfl
theorem admitsEinsteinMetric_of_zero_hamiltonian_differential [ConnectedSpace M]
    (hzero : HasZeroHamiltonianDifferential I (M := M)) :
    admitsEinsteinMetric I (M := M) := by
  obtain ⟨c, hc⟩ := exists_hamiltonian_const_of_zero_differential I hzero
  exact admitsEinsteinMetric_of_hamiltonian_const I c hc
theorem exists_nonzero_chart_differential_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M)) :
    ∃ (a : Cotangent I M) (w : Phase E), w ∈ puncturedChartDomain I a ∧
      fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0 := by
  classical
  by_contra h
  apply hno
  apply admitsEinsteinMetric_of_zero_hamiltonian_differential I
  intro a w hw
  by_contra hder
  exact h ⟨a, w, hw, hder⟩
end OMA.HamiltonianCritical
end
end
section
noncomputable section
namespace OMA.HamiltonianCritical
open Bundle FiberBundle Set Filter Topology
open OMA.S_mo_473763 OMA.CotangentChartAudit
open scoped Bundle ContDiff Manifold
theorem exists_transverse_affine_interval
    {V : Type*} [NormedAdd V] [NSpace ℝ V]
    {F : V → ℝ} {U : Set V} {w : V}
    (hU : IsOpen U) (hw : w ∈ U)
    (hF : ∀ x ∈ U, ContDiffAt ℝ ∞ F x) (hcrit : fderiv ℝ F w ≠ 0) :
    ∃ (v : V) (ε : ℝ), 0 < ε ∧ v ≠ 0 ∧
      ∀ s ∈ Ioo (-ε) ε,
        w + s • v ∈ U ∧
        HasDerivAt (fun t : ℝ => F (w + t • v))
          (fderiv ℝ F (w + s • v) v) s ∧
        fderiv ℝ F (w + s • v) v ≠ 0 := by
  classical
  have hex : ∃ v : V, fderiv ℝ F w v ≠ 0 := by
    by_contra h
    apply hcrit
    ext v
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  have hv0 : v ≠ 0 := by
    intro h
    exact hv (by simp only [h, map_zero])
  let η : ℝ → V := fun s => w + s • v
  have hη : ContDiff ℝ ∞ η :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hη0 : η 0 = w := by simp [η]
  have hstay : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ U := by
    apply (hη.continuous.continuousAt (x := 0)).preimage_mem_nhds
    rw [hη0]
    exact hU.mem_nhds hw
  have hDF : ContAt (fderiv ℝ F) w :=
    ((hF w hw).fderiv_right (m := 0) (by simp)).continuousAt
  have hD : ContAt (fun s : ℝ => fderiv ℝ F (η s) v) 0 := by
    exact (hDF.comp_of_eq hη.continuous.continuousAt hη0).clm_apply continuousAt_const
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ F (η s) v ≠ 0 :=
    hD.eventually_ne (by simpa only [hη0] using hv)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hstay.and hne)
  refine ⟨v, ε, hε, hv0, ?_⟩
  intro s hs
  have hsball : s ∈ Metric.ball 0 ε := by rwa [Real.ball_zero_eq_Ioo]
  obtain ⟨hsU, hsne⟩ := hball hsball
  refine ⟨hsU, ?_, hsne⟩
  have hηd : HasDerivAt η v s := by
    simpa only [η, zero_add, one_smul, Pi.add_apply, id_eq] using!
      (hasDerivAt_const s w).add ((hasDerivAt_id s).smul_const v)
  exact ((hF (η s) hsU).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hηd
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def chartAffineArc (a : Cotangent I M) (w v : Phase E) (s : ℝ) : Cotangent I M :=
  (extChartAt (cotangentModel I) a).symm (w + s • v)
@[simp] theorem chartAffineArc_zero (a : Cotangent I M) (w v : Phase E) :
    chartAffineArc I a w v 0 = (extChartAt (cotangentModel I) a).symm w := by
  simp only [chartAffineArc, zero_smul, add_zero]
theorem exists_transverse_chart_arc (a : Cotangent I M) (w : Phase E)
    (hw : w ∈ puncturedChartDomain I a)
    (hcrit : fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0) :
    ∃ (v : Phase E) (ε : ℝ), 0 < ε ∧ v ≠ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, w + s • v ∈ puncturedChartDomain I a) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) ∞ (chartAffineArc I a w v)
        (Ioo (-ε) ε) ∧
      (∀ s ∈ Ioo (-ε) ε, (chartAffineArc I a w v s).2 ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        HasDerivAt (hamiltonian I ∘ chartAffineArc I a w v)
          (fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
            (w + s • v) v) s ∧
        deriv (hamiltonian I ∘ chartAffineArc I a w v) s ≠ 0) := by
  obtain ⟨v, ε, hε, hv, hline⟩ := exists_transverse_affine_interval
    (isOpen_puncturedChartDomain I a) hw
    (fun x hx => contDiffAt_chartHamiltonian I a hx.1 hx.2) hcrit
  have hdomain (s : ℝ) (hs : s ∈ Ioo (-ε) ε) := (hline s hs).1
  refine ⟨v, ε, hε, hv, hdomain, ?_, ?_, ?_⟩
  · have hη : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Phase E) ∞
        (fun s : ℝ => w + s • v) :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff
    exact (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := ∞) a).comp
      hη.contMDiffOn (fun s hs => (hdomain s hs).1)
  · intro s hs
    exact (cotangent_extChartAt_symm_ne_zero_iff I a (w + s • v)
      (hdomain s hs).1).mpr (hdomain s hs).2
  · intro s hs
    have hd := (hline s hs).2.1
    refine ⟨hd, ?_⟩
    change deriv (fun t : ℝ =>
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) (w + t • v)) s ≠ 0
    rw [hd.deriv]
    exact (hline s hs).2.2
theorem original_field_ne_zero_of_chart_differential
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) (w : Phase E) (hw : w ∈ puncturedChartDomain I a)
    (hcrit : fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w ≠ 0) :
    X ((extChartAt (cotangentModel I) a).symm w) ≠ 0 := by
  intro hzero
  apply hcrit
  have hz := (cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w) hz
    ((extChartAt (cotangentModel I) a).map_target hw.1)
  let L : Tan (cotangentModel I) ((extChartAt (cotangentModel I) a).symm w)
      →L[ℝ] Phase E :=
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a)
      ((extChartAt (cotangentModel I) a).symm w)
  have hL : L (X ((extChartAt (cotangentModel I) a).symm w)) = 0 := by
    rw [hzero]
    exact map_zero L
  change HasFDeriv (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
    (omega (L (X ((extChartAt (cotangentModel I) a).symm w))))
    (extChartAt (cotangentModel I) a ((extChartAt (cotangentModel I) a).symm w)) at hd
  rw [hL, OMA.CoordinateEuler.omega_zero,
    (extChartAt (cotangentModel I) a).right_inv hw.1] at hd
  exact hd.fderiv
theorem exists_original_transverse_arc_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) :
    ∃ (σ : ℝ → Cotangent I M) (ε : ℝ), 0 < ε ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) ∞ σ (Ioo (-ε) ε) ∧
      ∀ s ∈ Ioo (-ε) ε, (σ s).2 ≠ 0 ∧ X (σ s) ≠ 0 ∧
        DiffAt ℝ (hamiltonian I ∘ σ) s ∧
        deriv (hamiltonian I ∘ σ) s ≠ 0 := by
  obtain ⟨a, w, hw, hcrit⟩ := exists_nonzero_chart_differential_of_not_admits I hno
  obtain ⟨v, ε, hε, _, hdomain, hsmooth, hnonzero, henergy⟩ :=
    exists_transverse_chart_arc I a w hw hcrit
  refine ⟨chartAffineArc I a w v, ε, hε, hsmooth, ?_⟩
  intro s hs
  obtain ⟨hd, hdne⟩ := henergy s hs
  refine ⟨hnonzero s hs, ?_, hd.differentiableAt, hdne⟩
  apply original_field_ne_zero_of_chart_differential I hX a (w + s • v) (hdomain s hs)
  intro hzero
  apply hdne
  rw [hd.deriv, hzero]
  rfl
end OMA.HamiltonianCritical
end
end
section
noncomputable section
open Set Filter
open scoped Manifold Topology
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] {I : CornerModel ℝ E H}
  [TopSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [I.Boundaryless] [Hausdorff M]
theorem integralCurve_eqOn_of_preconnected
    {X : (x : M) → Tan I x} {γ η : ℝ → M}
    {S : Set ℝ} (hS : IsPreconnected S)
    (hreg : ∀ t ∈ S, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) (γ t))
    (hγ : ∀ t ∈ S, IsMIntegralCurveAt γ X t)
    (hη : ∀ t ∈ S, IsMIntegralCurveAt η X t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) (heq : γ t₀ = η t₀) :
    EqOn γ η S := by
  letI : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let A : Set S := {t | γ t = η t}
  have hγc : Continuous (fun t : S => γ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hγ t t.property).continuousAt.comp continuousAt_subtype_val
  have hηc : Continuous (fun t : S => η t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (hη t t.property).continuousAt.comp continuousAt_subtype_val
  have hAc : IsClosed A := isClosed_eq hγc hηc
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hloc : γ =ᶠ[𝓝 (t : ℝ)] η :=
      isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
        (hreg t t.property) (hγ t t.property) (hη t t.property) ht
    exact continuousAt_subtype_val.eventually hloc
  have hAu : A = univ := (show IsClopen A from ⟨hAc, hAo⟩).eq_univ
    ⟨⟨t₀, ht₀⟩, heq⟩
  intro t ht
  have hm : (⟨t, ht⟩ : S) ∈ A := hAu.symm ▸ mem_univ _
  exact hm
theorem integralCurve_eqOn_Icc
    {X : (x : M) → Tan I x} {γ η : ℝ → M} {a b : ℝ}
    (hab : a ≤ b)
    (hreg : ∀ t ∈ Icc a b, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) (γ t))
    (hγ : ∀ t ∈ Icc a b, IsMIntegralCurveAt γ X t)
    (hη : ∀ t ∈ Icc a b, IsMIntegralCurveAt η X t)
    (heq : γ a = η a) : EqOn γ η (Icc a b) :=
  integralCurve_eqOn_of_preconnected isPreconnected_Icc hreg hγ hη
    (left_mem_Icc.mpr hab) heq
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold Topology ContDiff Bundle
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
def chartVectorField (a : M) (X : (x : M) → Tan I x) (y : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I a) ((extChartAt I a).symm y)
    (X ((extChartAt I a).symm y))
theorem inverse_chart_pushforward (a : M) (X : (x : M) → Tan I x)
    {y : E} (hy : y ∈ (extChartAt I a).target) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm y (chartVectorField (E := E) I a X y) =
      X ((extChartAt I a).symm y) := by
  have hi := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := a) hy
  rw [I.range_eq_univ, mfderivWithin_univ] at hi
  exact congrArg (fun L => L (X ((extChartAt I a).symm y))) hi
theorem hasMFDerivAt_inverse_chart_curve
    (a : M) (X : (x : M) → Tan I x) {u : ℝ → E} {t : ℝ}
    (hy : u t ∈ (extChartAt I a).target)
    (hu : HasDerivAt u (chartVectorField (E := E) I a X (u t)) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => (extChartAt I a).symm (u s)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X ((extChartAt I a).symm (u t)))) := by
  have hc : ContMDiffAt 𝓘(ℝ, E) I 1 (extChartAt I a).symm (u t) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hy)
  have huM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) u t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chartVectorField (E := E) I a X (u t))) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr hu.hasFDerivAt
  have hd := (hc.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp t huM
  apply hd.congr_mfderiv
  apply clExt
  intro r
  change ℝ at r
  change mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (u t)
      (r • chartVectorField (E := E) I a X (u t)) =
    r • X ((extChartAt I a).symm (u t))
  exact ((mfderiv 𝓘(ℝ, E) I (extChartAt I a).symm (u t)).map_smul r
    (chartVectorField (E := E) I a X (u t))).trans
      (congrArg (fun v : Tan I ((extChartAt I a).symm (u t)) => r • v)
        (inverse_chart_pushforward I a X hy))
theorem inverse_chart_isMIntegralCurveAt
    (a : M) (X : (x : M) → Tan I x) {u : ℝ → E} {t : ℝ}
    (hstay : ∀ᶠ s in 𝓝 t, u s ∈ (extChartAt I a).target)
    (hu : ∀ᶠ s in 𝓝 t, HasDerivAt u (chartVectorField (E := E) I a X (u s)) s) :
    IsMIntegralCurveAt (I := I) (fun s => (extChartAt I a).symm (u s)) X t := by
  filter_upwards [hstay, hu] with s hs hds
  exact hasMFDerivAt_inverse_chart_curve I a X hs hds
structure LocalManifoldFlowData (V : Set M) (X : (x : M) → Tan I x)
    (p : M) where
  domain : Set M
  isOpen_domain : IsOpen domain
  initial_mem : p ∈ domain
  domain_subset : domain ⊆ V
  radius : ℝ
  radius_pos : 0 < radius
  flow : M → ℝ → M
  smooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I 1
    (fun z : M × ℝ => flow z.1 z.2) (domain ×ˢ Ioo (-radius) radius)
  initial : ∀ x ∈ domain, flow x 0 = x
  stays : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius, flow x t ∈ V
  equation : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius,
    IsMIntegralCurveAt (I := I) (flow x) X t
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function Metric
open scoped Manifold Topology ContDiff Bundle
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]
def localManifoldFlowData_of_coordinateFlow
    (V : Set M) (X : (x : M) → Tan I x) (p : M)
    (W : Set E) (hWt : W ⊆ (extChartAt I p).target)
    (hWV : MapsTo (extChartAt I p).symm W V)
    (d : OMA.PeriodicObstruction.LocalFlowVariationData
      (chartVectorField (E := E) I p X) W (extChartAt I p p)) :
    LocalManifoldFlowData I V X p := by
  let c := extChartAt I p
  let U : Set M := c.source ∩ c ⁻¹' d.initialDomain
  let Ψ : M → ℝ → M := fun x t => c.symm (d.flow (c x) t)
  have hcc : ContinuousOn c c.source := by
    simpa only [c, extChartAt_source] using
      (contMDiffOn_extChartAt (I := I) (n := 1) (x := p)).continuousOn
  have hU : IsOpen U :=
    hcc.isOpen_inter_preimage (isOpen_extChartAt_source p) d.isOpen_initialDomain
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, d.initial_mem⟩
  have hUV : U ⊆ V := by
    intro x hx
    have h := hWV (d.initialDomain_subset hx.2)
    change c.symm (c x) ∈ V at h
    simpa only [c.left_inv hx.1] using h
  have hs : ∀ x ∈ U, ∀ t ∈ Ioo (-d.timeRadius) d.timeRadius, d.flow (c x) t ∈ W := by
    intro x hx t ht
    exact d.stays_in_chart (c x) hx.2 t ht
  have hΨ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I 1
      (fun z : M × ℝ => Ψ z.1 z.2) (U ×ˢ Ioo (-d.timeRadius) d.timeRadius) := by
    intro z hz
    have hzsrc : z.1 ∈ (extChartAt I p).source := hz.1.1
    have hc : ContMDiffAt I 𝓘(ℝ, E) 1 c z.1 :=
      contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hzsrc)
    have hpair : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) 1
        (fun z : M × ℝ => (c z.1, z.2)) z :=
      (hc.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have hinput : (c z.1, z.2) ∈ d.initialDomain ×ˢ Ioo (-d.timeRadius) d.timeRadius :=
      ⟨hz.1.2, hz.2⟩
    have hP : ContMDiffAt 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) 1
        (fun y : E × ℝ => d.flow y.1 y.2) (c z.1, z.2) :=
      ((d.jointly_contDiff _ hinput).contDiffAt
        ((d.isOpen_initialDomain.prod isOpen_Ioo).mem_nhds hinput)).contMDiffAt
    have hci : ContMDiffAt 𝓘(ℝ, E) I 1 c.symm (d.flow (c z.1) z.2) :=
      (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).contMDiffAt
        (extChartAt_target_mem_nhds' (hWt (hs z.1 hz.1 z.2 hz.2)))
    have hciP : ContMDiffAt 𝓘(ℝ, E × ℝ) I 1
        (fun w : E × ℝ => c.symm (d.flow w.1 w.2)) (c z.1, z.2) :=
      hci.comp (c z.1, z.2) hP
    exact (hciP.comp z hpair).contMDiffWithinAt
  refine {
    domain := U
    isOpen_domain := hU
    initial_mem := hpU
    domain_subset := hUV
    radius := d.timeRadius
    radius_pos := d.timeRadius_pos
    flow := Ψ
    smooth := hΨ
    initial := ?_
    stays := ?_
    equation := ?_
  }
  · intro x hx
    dsimp [Ψ]
    rw [d.at_zero (c x) hx.2]
    exact c.left_inv hx.1
  · intro x hx t ht
    exact hWV (hs x hx t ht)
  · intro x hx t ht
    apply inverse_chart_isMIntegralCurveAt I p X
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact hWt (hs x hx s hs')
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact d.equation (c x) hx.2 s hs'
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
variable {E : Type*} [NormedAdd E] [NSpace ℝ E]
  {X : Phase E → Phase E} {H : Phase E → ℝ} {V : Set (Phase E)} {x₀ : Phase E}
theorem localFlow_energy
    (d : LocalFlowVariationData X V x₀) (hV : IsOpen V)
    (hH : ContDiffOn ℝ 1 H V)
    (hHam : ∀ y ∈ V, fderiv ℝ H y = omega (X y))
    {x : Phase E} (hx : x ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    H (d.flow x t) = H x := by
  have h0 : (0 : ℝ) ∈ Ioo (-d.timeRadius) d.timeRadius :=
    ⟨neg_neg_of_pos d.timeRadius_pos, d.timeRadius_pos⟩
  have he := energy_constant_on isOpen_Ioo isPreconnected_Ioo
    (fun s hs => d.equation x hx s hs)
    (fun s hs => ((hH _ (d.stays_in_chart x hx s hs)).contDiffAt
      (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero)
    (fun s hs => hHam _ (d.stays_in_chart x hx s hs)) ht h0
  simpa only [d.at_zero x hx] using he
theorem localFlow_differentiable_initial
    (d : LocalFlowVariationData X V x₀) {x : Phase E}
    (hx : x ∈ d.initialDomain) {t : ℝ}
    (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    DiffAt ℝ (fun y => d.flow y t) x := by
  have h := (d.jointly_contDiff (x, t) ⟨hx, ht⟩).contDiffAt
    ((d.isOpen_initialDomain.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
  exact (h.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
theorem localFlow_differential_initial_zero
    (d : LocalFlowVariationData X V x₀) {x : Phase E}
    (hx : x ∈ d.initialDomain) :
    fderiv ℝ (fun y => d.flow y 0) x = clId ℝ (Phase E) := by
  apply HasFDerivAt.fderiv
  apply (hasFDerivAt_id x).congr_of_eventuallyEq
  filter_upwards [d.isOpen_initialDomain.mem_nhds hx] with y hy
  exact d.at_zero y hy
theorem localFlow_liouville
    (d : LocalFlowVariationData X V x₀) (hV : IsOpen V)
    (hX : ContDiffOn ℝ 1 X V) (hH : ContDiffOn ℝ 1 H V)
    (hHam : ∀ y ∈ V, fderiv ℝ H y = omega (X y))
    (hEuler : ∀ y ∈ V, theta y (X y) = 0)
    {x : Phase E} (hx : x ∈ d.initialDomain) (v : Phase E)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    theta (d.flow x t) (fderiv ℝ (fun y => d.flow y t) x v) =
      theta x v - t * fderiv ℝ H x v := by
  have h0 : (0 : ℝ) ∈ Ioo (-d.timeRadius) d.timeRadius :=
    ⟨neg_neg_of_pos d.timeRadius_pos, d.timeRadius_pos⟩
  have hxV : x ∈ V := d.initialDomain_subset hx
  have hHx : DiffAt ℝ H x :=
    ((hH x hxV).contDiffAt (hV.mem_nhds hxV)).differentiableAt one_ne_zero
  have henergy : ∀ s ∈ Ioo (-d.timeRadius) d.timeRadius,
      fderiv ℝ H (d.flow x s) (fderiv ℝ (fun y => d.flow y s) x v) =
        fderiv ℝ H x v := by
    intro s hs
    apply linearized_energy_conservation
      (localFlow_differentiable_initial d hx hs)
      (((hH _ (d.stays_in_chart x hx s hs)).contDiffAt
        (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero) hHx
    filter_upwards [d.isOpen_initialDomain.mem_nhds hx] with y hy
    exact localFlow_energy d hV hH hHam hy hs
  have he := theta_variation_affine isOpen_Ioo isPreconnected_Ioo
    (fun s hs => d.equation x hx s hs)
    (fun s hs => d.first_variation x hx v s hs)
    (fun s hs => ((hX _ (d.stays_in_chart x hx s hs)).contDiffAt
      (hV.mem_nhds (d.stays_in_chart x hx s hs))).differentiableAt one_ne_zero)
    (fun s hs => ?_)
    (fun s hs => hHam _ (d.stays_in_chart x hx s hs))
    henergy h0 ht
  · simpa only [d.at_zero x hx, localFlow_differential_initial_zero d hx,
      ContinuousLinearMap.id_apply] using he
  · filter_upwards [hV.mem_nhds (d.stays_in_chart x hx s hs)] with y hy
    exact hEuler y hy
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
def curveLiouville (P : ℝ → Cotangent I M) : ℝ :=
  liouville I (P 0) (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) P 0 1)
theorem curveLiouville_eq_coordinate
    (a : Cotangent I M) {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source) :
    curveLiouville I P =
      PeriodicObstruction.theta (extChartAt (cotangentModel I) a (P 0))
        (deriv (extChartAt (cotangentModel I) a ∘ P) 0) := by
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E)
      (extChartAt (cotangentModel I) a) (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := cotangentModel I)
    (I'' := 𝓘(ℝ, Phase E)) 0 hc hP
  have he := congrArg (fun L => L (1 : ℝ)) hd
  rw [mfderiv_eq_fderiv] at he
  change deriv (extChartAt (cotangentModel I) a ∘ P) 0 =
    mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) (extChartAt (cotangentModel I) a) (P 0)
      (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) P 0 1) at he
  unfold curveLiouville
  rw [liouville_eq_coordinate I a (P 0) ha]
  unfold PeriodicObstruction.theta
  exact congrArg (fun v : Phase E => (extChartAt (cotangentModel I) a (P 0)).2 v.1) he.symm
variable [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem chartHamiltonian_curve_derivative
    (a : Cotangent I M) {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source) (hp : (P 0).2 ≠ 0) :
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
      (extChartAt (cotangentModel I) a (P 0))
      (deriv (extChartAt (cotangentModel I) a ∘ P) 0) =
        deriv (hamiltonian I ∘ P) 0 := by
  let c := extChartAt (cotangentModel I) a
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hPc : DiffAt ℝ (c ∘ P) 0 := (hc.comp 0 hP).differentiableAt
  have hcnz : (c (P 0)).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I a (P 0) ha).mp hp
  have hHc : DiffAt ℝ (hamiltonian I ∘ c.symm) (c (P 0)) :=
    (contDiffAt_chartHamiltonian I a (c.map_source ha) hcnz).differentiableAt (by simp)
  have hd := hHc.hasFDerivAt.comp_hasDerivAt 0 hPc.hasDerivAt
  have heq : (hamiltonian I ∘ c.symm) ∘ (c ∘ P) =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ P := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source a).mem_nhds ha)] with s hs
    simp only [compApply, c.left_inv hs]
  exact (hd.congr_of_eventuallyEq heq.symm).deriv.symm
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem chartHamiltonian_differential_eq_omega
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E} (hw : w ∈ puncturedChartDomain I a) :
    fderiv ℝ (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm) w =
      omega (coordinateField I a X w) := by
  have hd := hX a ((extChartAt (cotangentModel I) a).symm w)
    ((cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2)
    ((extChartAt (cotangentModel I) a).map_target hw.1)
  rw [(extChartAt (cotangentModel I) a).right_inv hw.1] at hd
  exact hd.fderiv
theorem coordinateField_theta_zero
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M) {w : Phase E} (hw : w ∈ puncturedChartDomain I a) :
    PeriodicObstruction.theta w (coordinateField I a X w) = 0 := by
  have hz := (cotangent_extChartAt_symm_ne_zero_iff I a w hw.1).mpr hw.2
  have he := original_hamiltonian_liouville_zero I hX
    ((extChartAt (cotangentModel I) a).symm w) hz
  rw [liouville_eq_coordinate I a _ ((extChartAt (cotangentModel I) a).map_target hw.1),
    (extChartAt (cotangentModel I) a).right_inv hw.1] at he
  exact he
theorem coordinateLift_energy
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M)
    (d : PeriodicObstruction.LocalFlowVariationData (coordinateField I a X)
      (puncturedChartDomain I a) (extChartAt (cotangentModel I) a a))
    {x : Cotangent I M} (hx : x ∈ (extChartAt (cotangentModel I) a).source)
    (hxD : extChartAt (cotangentModel I) a x ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    hamiltonian I ((extChartAt (cotangentModel I) a).symm
      (d.flow (extChartAt (cotangentModel I) a x) t)) = hamiltonian I x := by
  have hH : ContDiffOn ℝ 1
      (hamiltonian I ∘ (extChartAt (cotangentModel I) a).symm)
      (puncturedChartDomain I a) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).of_le (by simp)).contDiffWithinAt
  have he := PeriodicObstruction.localFlow_energy d (isOpen_puncturedChartDomain I a)
    hH (fun w hw => chartHamiltonian_differential_eq_omega I hX a hw) hxD ht
  simpa only [compApply, (extChartAt (cotangentModel I) a).left_inv hx] using he
theorem coordinateLift_curveLiouville
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (a : Cotangent I M)
    (d : PeriodicObstruction.LocalFlowVariationData (coordinateField I a X)
      (puncturedChartDomain I a) (extChartAt (cotangentModel I) a a))
    {P : ℝ → Cotangent I M}
    (hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0)
    (ha : P 0 ∈ (extChartAt (cotangentModel I) a).source)
    (hD : extChartAt (cotangentModel I) a (P 0) ∈ d.initialDomain)
    {t : ℝ} (ht : t ∈ Ioo (-d.timeRadius) d.timeRadius) :
    curveLiouville I (fun s => (extChartAt (cotangentModel I) a).symm
      (d.flow (extChartAt (cotangentModel I) a (P s)) t)) =
      curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0 := by
  let c := extChartAt (cotangentModel I) a
  let f : ℝ → Phase E := fun s => d.flow (c (P s)) t
  let Q : ℝ → Cotangent I M := fun s => c.symm (f s)
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (P 0) :=
    mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using ha)
  have hPc : DiffAt ℝ (c ∘ P) 0 := (hc.comp 0 hP).differentiableAt
  have hft := PeriodicObstruction.localFlow_differentiable_initial d hD ht
  have hf : HasDerivAt f
      (fderiv ℝ (fun y => d.flow y t) (c (P 0)) (deriv (c ∘ P) 0)) 0 := by
    simpa only [f, Function.comp_def] using
      hft.hasFDerivAt.comp_hasDerivAt 0 hPc.hasDerivAt
  have hfW : f 0 ∈ puncturedChartDomain I a := d.stays_in_chart _ hD t ht
  have hci : MfDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) c.symm (f 0) :=
    ((contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hfW.1)).mdifferentiableAt one_ne_zero
  have hQ : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) Q 0 :=
    hci.comp 0 hf.differentiableAt.mdifferentiableAt
  have hQa : Q 0 ∈ c.source := c.map_target hfW.1
  have hconj : c ∘ Q =ᶠ[𝓝 (0 : ℝ)] f := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target a).mem_nhds hfW.1)] with s hs
    exact c.right_inv hs
  have hQc := hf.congr_of_eventuallyEq hconj
  have hP0 : (P 0).2 ≠ 0 :=
    mt (cotangent_extChartAt_snd_eq_zero_iff I a (P 0) ha).mpr
      (d.initialDomain_subset hD).2
  have hH : ContDiffOn ℝ 1 (hamiltonian I ∘ c.symm) (puncturedChartDomain I a) := by
    intro w hw
    exact ((contDiffAt_chartHamiltonian I a hw.1 hw.2).of_le (by simp)).contDiffWithinAt
  change curveLiouville I Q = _
  calc
    curveLiouville I Q = PeriodicObstruction.theta (c (Q 0)) (deriv (c ∘ Q) 0) :=
      curveLiouville_eq_coordinate I a hQ hQa
    _ = PeriodicObstruction.theta (d.flow (c (P 0)) t)
        (fderiv ℝ (fun y => d.flow y t) (c (P 0)) (deriv (c ∘ P) 0)) := by
      rw [hQc.deriv]
      congr 1
      exact c.right_inv hfW.1
    _ = PeriodicObstruction.theta (c (P 0)) (deriv (c ∘ P) 0) -
        t * fderiv ℝ (hamiltonian I ∘ c.symm) (c (P 0)) (deriv (c ∘ P) 0) :=
      PeriodicObstruction.localFlow_liouville d (isOpen_puncturedChartDomain I a)
        ((contDiffOn_coordinateField I hX a).of_le (by simp)) hH
        (fun w hw => chartHamiltonian_differential_eq_omega I hX a hw)
        (fun w hw => coordinateField_theta_zero I hX a hw) hD _ ht
    _ = curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0 := by
      rw [← curveLiouville_eq_coordinate I a hP ha,
        chartHamiltonian_curve_derivative I a hP ha hP0]
structure LocalHamiltonianFlowData
    (X : Vector (cotangentModel I) (Cotangent I M)) (p : Cotangent I M)
    extends FlowContinuation.LocalManifoldFlowData (cotangentModel I)
      {z : Cotangent I M | z.2 ≠ 0} X p where
  energy : ∀ x ∈ domain, ∀ t ∈ Ioo (-radius) radius,
    hamiltonian I (flow x t) = hamiltonian I x
  liouville : ∀ P : ℝ → Cotangent I M,
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 P 0 → P 0 ∈ domain →
    ∀ t ∈ Ioo (-radius) radius,
      curveLiouville I (fun s => flow (P s) t) =
        curveLiouville I P - t * deriv (hamiltonian I ∘ P) 0
theorem original_localHamiltonianFlow_exists
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    (p : Cotangent I M) (hp : p.2 ≠ 0) :
    Nonempty (LocalHamiltonianFlowData I X p) := by
  have hpc : extChartAt (cotangentModel I) p p ∈ puncturedChartDomain I p := by
    refine ⟨(extChartAt (cotangentModel I) p).map_source (mem_extChartAt_source p), ?_⟩
    exact mt (cotangent_extChartAt_snd_eq_zero_iff I p p (mem_extChartAt_source p)).mp hp
  obtain ⟨d⟩ := OMA.SmoothFlow.localFlowVariationExistenceClaim_proved
    (coordinateField I p X) (puncturedChartDomain I p)
    (isOpen_puncturedChartDomain I p) (contDiffOn_coordinateField I hX p)
    (extChartAt (cotangentModel I) p p) hpc
  let m := FlowContinuation.localManifoldFlowData_of_coordinateFlow (cotangentModel I)
    {z : Cotangent I M | z.2 ≠ 0} X p (puncturedChartDomain I p)
    (fun _ h => h.1)
    (fun w hw => (cotangent_extChartAt_symm_ne_zero_iff I p w hw.1).mpr hw.2) d
  refine ⟨{ toLocalManifoldFlowData := m, energy := ?_, liouville := ?_ }⟩
  · intro x hx t ht
    exact coordinateLift_energy I hX p d hx.1 hx.2 ht
  · intro P hP hpD t ht
    exact coordinateLift_curveLiouville I hX p d
      (hP.mdifferentiableAt one_ne_zero) hpD.1 hpD.2 ht
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set
namespace OMA.FlowContinuation
theorem mem_of_local_forward_steps {R : Set ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hzero : 0 ∈ R)
    (hstep : ∀ t ∈ Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ R, a ∈ Icc (0 : ℝ) t → t - ε < a →
        ∀ b ∈ Icc a T, b < t + ε → b ∈ R) :
    T ∈ R := by
  let S : Set ℝ := R ∩ Icc (0 : ℝ) T
  have h0S : 0 ∈ S := ⟨hzero, ⟨le_rfl, hT⟩⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := ⟨T, fun _ hs => hs.2.2⟩
  have hs0 : 0 ≤ sSup S := le_csSup hbdd h0S
  have hsT : sSup S ≤ T := csSup_le hne (fun _ hs => hs.2.2)
  obtain ⟨ε, hε, hεstep⟩ := hstep (sSup S) ⟨hs0, hsT⟩
  obtain ⟨a, ha, has⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have haS : a ≤ sSup S := le_csSup hbdd ha
  have ha0 : 0 ≤ a := ha.2.1
  by_cases hs : sSup S = T
  · exact hεstep a ha.1 ⟨ha0, haS⟩ has T ⟨ha.2.2, le_rfl⟩ (by linarith)
  · have hslt : sSup S < T := lt_of_le_of_ne hsT hs
    let b : ℝ := min T (sSup S + ε / 2)
    have hsb : sSup S < b := lt_min hslt (by linarith)
    have hbT : b ≤ T := min_le_left _ _
    have hbε : b < sSup S + ε := by
      have hb' : b ≤ sSup S + ε / 2 := min_le_right _ _
      linarith
    have hbR : b ∈ R := hεstep a ha.1 ⟨ha0, haS⟩ has b
      ⟨haS.trans hsb.le, hbT⟩ hbε
    have hbS : b ∈ S := ⟨hbR, ⟨hs0.trans hsb.le, hbT⟩⟩
    exact False.elim ((not_lt_of_ge (le_csSup hbdd hbS)) hsb)
theorem Icc_subset_of_local_forward_steps {R : Set ℝ} {T : ℝ}
    (hzero : 0 ∈ R)
    (hstep : ∀ t ∈ Icc (0 : ℝ) T, ∃ ε : ℝ, 0 < ε ∧
      ∀ a ∈ R, a ∈ Icc (0 : ℝ) t → t - ε < a →
        ∀ b ∈ Icc a T, b < t + ε → b ∈ R) :
    Icc (0 : ℝ) T ⊆ R := by
  intro t ht
  apply mem_of_local_forward_steps ht.1 hzero
  intro u hu
  obtain ⟨ε, hε, he⟩ := hstep u ⟨hu.1, hu.2.trans ht.2⟩
  refine ⟨ε, hε, ?_⟩
  intro a ha hau hclose b hb hbε
  exact he a ha hau hclose b ⟨hb.1, hb.2.trans ht.2⟩ hbε
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold Topology
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] {I : CornerModel ℝ E H}
  [TopSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [I.Boundaryless] [Hausdorff M]
def RepresentsIntegralEndpoint (V : Set M) (X : (x : M) → Tan I x)
    (σ P : ℝ → M) (A : Set ℝ) (a : ℝ) : Prop :=
  ∀ s ∈ A, ∀ η : ℝ → M, η 0 = σ s →
    (∀ t ∈ Icc (0 : ℝ) a, η t ∈ V ∧ IsMIntegralCurveAt (I := I) η X t) →
      η a = P s
omit [IsManifold I 1 M] [I.Boundaryless] [Hausdorff M] in
theorem representsIntegralEndpoint_zero (V : Set M)
    (X : (x : M) → Tan I x) (σ : ℝ → M) (A : Set ℝ) :
    RepresentsIntegralEndpoint V X σ σ A 0 := by
  intro s hs η hη hcurve
  exact hη
omit [IsManifold I 1 M] [I.Boundaryless] [Hausdorff M] in
theorem RepresentsIntegralEndpoint.mono
    {V : Set M} {X : (x : M) → Tan I x}
    {σ P : ℝ → M} {A B : Set ℝ} {a : ℝ}
    (hP : RepresentsIntegralEndpoint V X σ P A a) (hBA : B ⊆ A) :
    RepresentsIntegralEndpoint V X σ P B a :=
  fun s hs η hη hcurve => hP s (hBA hs) η hη hcurve
theorem RepresentsIntegralEndpoint.comp_positive
    {V : Set M} {X : (x : M) → Tan I x}
    {σ P : ℝ → M} {A : Set ℝ} {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hP : RepresentsIntegralEndpoint V X σ P A a)
    (ψ : M → ℝ → M)
    (hψ0 : ∀ s ∈ A, ψ (P s) 0 = P s)
    (hψreg : ∀ s ∈ A, ∀ t ∈ Icc (0 : ℝ) h,
      ContMDiffAt I I.tangent 1
        (fun x => (⟨x, X x⟩ : TangentBundle I M)) (ψ (P s) t))
    (hψeq : ∀ s ∈ A, ∀ t ∈ Icc (0 : ℝ) h,
      IsMIntegralCurveAt (I := I) (ψ (P s)) X t) :
    RepresentsIntegralEndpoint V X σ (fun s => ψ (P s) h) A (a + h) := by
  intro s hs η hη0 hη
  have haend : a ≤ a + h := le_add_of_nonneg_right hh
  have hPa : η a = P s := hP s hs η hη0 (fun t ht =>
    hη t ⟨ht.1, ht.2.trans haend⟩)
  have hshift : ∀ t ∈ Icc (0 : ℝ) h,
      IsMIntegralCurveAt (I := I) (fun u => η (u + a)) X t := by
    intro t ht
    have ht' : t + a ∈ Icc (0 : ℝ) (a + h) := by
      constructor <;> linarith [ht.1, ht.2]
    simpa only [Function.comp_def, add_sub_cancel_right] using
      (hη (t + a) ht').2.comp_add a
  have heq0 : ψ (P s) 0 = (fun u => η (u + a)) 0 := by
    change ψ (P s) 0 = η (0 + a)
    rw [hψ0 s hs, zero_add, hPa]
  have heq := integralCurve_eqOn_Icc hh (hψreg s hs) (hψeq s hs) hshift heq0
  simpa only [add_comm] using (heq (right_mem_Icc.mpr hh)).symm
end OMA.FlowContinuation
end
end
section
noncomputable section
open Set Metric Filter Function
open scoped Manifold Topology ContDiff
namespace OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [Hausdorff M]
structure IntegralEndpointGerm (V : Set M) (X : (x : M) → Tan I x)
    (σ : ℝ → M) (a : ℝ) where
  domain : Set ℝ
  isOpen_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  endpoint : ℝ → M
  smooth : ContMDiffAt 𝓘(ℝ, ℝ) I 1 endpoint 0
  represents : RepresentsIntegralEndpoint V X σ endpoint domain a
variable {I} {V : Set M} {X : (x : M) → Tan I x} {σ : ℝ → M}
def IntegralEndpointGerm.initial (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ 0) :
    IntegralEndpointGerm I V X σ 0 where
  domain := univ
  isOpen_domain := isOpen_univ
  zero_mem := mem_univ _
  endpoint := σ
  smooth := hσ
  represents := representsIntegralEndpoint_zero V X σ univ
omit [IsManifold I ∞ M] [I.Boundaryless] [Hausdorff M] in
theorem IntegralEndpointGerm.eq_reference {a : ℝ}
    (g : IntegralEndpointGerm I V X σ a) {γ : ℝ → M}
    (hγ0 : γ 0 = σ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) a, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t) :
    g.endpoint 0 = γ a :=
  (g.represents 0 g.zero_mem γ hγ0 hγ).symm
theorem IntegralEndpointGerm.exists_append {a h : ℝ}
    (g : IntegralEndpointGerm I V X σ a) (ha : 0 ≤ a) (hh : 0 ≤ h)
    {p : M} (d : LocalManifoldFlowData I V X p)
    (hsmall : h < d.radius) (hbase : g.endpoint 0 ∈ d.domain)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q) :
    ∃ g' : IntegralEndpointGerm I V X σ (a + h),
      g'.endpoint = fun s => d.flow (g.endpoint s) h := by
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ g.domain ∧ g.endpoint s ∈ d.domain := by
    filter_upwards [g.isOpen_domain.mem_nhds g.zero_mem,
      g.smooth.continuousAt (d.isOpen_domain.mem_nhds hbase)] with s hs hp
    exact ⟨hs, hp⟩
  obtain ⟨A, hA, hAo, h0A⟩ := _root_.mem_nhds_iff.mp hevent
  have htime : ∀ t ∈ Icc (0 : ℝ) h, t ∈ Ioo (-d.radius) d.radius := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr d.radius_pos).trans_le ht.1, ht.2.trans_lt hsmall⟩
  have hmem : (g.endpoint 0, h) ∈ d.domain ×ˢ Ioo (-d.radius) d.radius :=
    ⟨hbase, htime h (right_mem_Icc.mpr hh)⟩
  have hflow : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I 1
      (fun z : M × ℝ => d.flow z.1 z.2) (g.endpoint 0, h) :=
    d.smooth.contMDiffAt ((d.isOpen_domain.prod isOpen_Ioo).mem_nhds hmem)
  refine ⟨{
    domain := A
    isOpen_domain := hAo
    zero_mem := h0A
    endpoint := fun s => d.flow (g.endpoint s) h
    smooth := hflow.comp 0 (g.smooth.prodMk contMDiffAt_const)
    represents := ?_
  }, rfl⟩
  apply (g.represents.mono (fun s hs => (hA hs).1)).comp_positive ha hh d.flow
  · intro s hs
    exact d.initial _ (hA hs).2
  · intro s hs t ht
    exact hreg _ (d.stays _ (hA hs).2 t (htime t ht))
  · intro s hs t ht
    exact d.equation _ (hA hs).2 t (htime t ht)
theorem endpoint_germs_on_Icc
    {γ : ℝ → M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 σ 0) (hσ0 : σ 0 = γ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q)
    (Q : ℝ → (ℝ → M) → Prop) (hQzero : Q 0 σ)
    (hloc : ∀ p ∈ V, ∃ d : LocalManifoldFlowData I V X p,
      ∀ (a : ℝ) (g : IntegralEndpointGerm I V X σ a),
        0 ≤ a → Q a g.endpoint → ∀ h : ℝ, 0 ≤ h → h < d.radius →
          g.endpoint 0 ∈ d.domain → Q (a + h) (fun s => d.flow (g.endpoint s) h)) :
    ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint := by
  let R : Set ℝ := {a | ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint}
  change Icc (0 : ℝ) T ⊆ R
  apply Icc_subset_of_local_forward_steps
  · exact ⟨IntegralEndpointGerm.initial hσ, hQzero⟩
  · intro t ht
    obtain ⟨d, hQd⟩ := hloc (γ t) (hγ t ht).1
    have hn : ∀ᶠ u in 𝓝 t, γ u ∈ d.domain :=
      (hγ t ht).2.continuousAt (d.isOpen_domain.mem_nhds d.initial_mem)
    obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hn
    let ε : ℝ := min η (d.radius / 3)
    have hεpos : 0 < ε := lt_min hηpos (div_pos d.radius_pos (by norm_num))
    refine ⟨ε, hεpos, ?_⟩
    intro a ha hat hclose b hab hbε
    obtain ⟨g, hQg⟩ := ha
    have haη : |a - t| < η := by
      rw [abs_of_nonpos (sub_nonpos.mpr hat.2)]
      have hεη : ε ≤ η := min_le_left _ _
      linarith
    have haD : γ a ∈ d.domain := hη (by simpa only [mem_ball, Real.dist_eq] using haη)
    have hbase : g.endpoint 0 ∈ d.domain := by
      rw [g.eq_reference hσ0.symm
        (fun u hu => hγ u ⟨hu.1, hu.2.trans (hat.2.trans ht.2)⟩)]
      exact haD
    have hnonneg : 0 ≤ b - a := sub_nonneg.mpr hab.1
    have hsmall : b - a < d.radius := by
      have hεr : ε ≤ d.radius / 3 := min_le_right _ _
      linarith [d.radius_pos]
    have hreach : a + (b - a) ∈ R := by
      obtain ⟨g', hg'⟩ := g.exists_append hat.1 hnonneg d hsmall hbase hreg
      refine ⟨g', ?_⟩
      rw [hg']
      exact hQd a g hat.1 hQg (b - a) hnonneg hsmall hbase
    have htime : a + (b - a) = b := by ring
    simpa only [htime] using hreach
omit [IsManifold I ∞ M] [I.Boundaryless] [Hausdorff M] in
theorem endpoint_germ_before_time
    {γ : ℝ → M} {T : ℝ} (hT : 0 < T) (hσ0 : σ 0 = γ 0)
    (hγ : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ V ∧ IsMIntegralCurveAt (I := I) γ X t)
    (Q : ℝ → (ℝ → M) → Prop)
    (hreach : ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm I V X σ a, Q a g.endpoint)
    (d : LocalManifoldFlowData I V X (γ T)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < T ∧
      ∃ g : IntegralEndpointGerm I V X σ a,
        Q a g.endpoint ∧ g.endpoint 0 ∈ d.domain ∧ T - a < d.radius := by
  have hn : ∀ᶠ u in 𝓝 T, γ u ∈ d.domain :=
    (hγ T (right_mem_Icc.mpr hT.le)).2.continuousAt
      (d.isOpen_domain.mem_nhds d.initial_mem)
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.mp hn
  let ε : ℝ := min η (min d.radius T)
  have hεpos : 0 < ε := lt_min hηpos (lt_min d.radius_pos hT)
  have hεη : ε ≤ η := min_le_left _ _
  have hεr : ε ≤ d.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hεT : ε ≤ T := (min_le_right _ _).trans (min_le_right _ _)
  let a : ℝ := T - ε / 2
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have haT : a < T := by dsimp [a]; linarith
  obtain ⟨g, hQg⟩ := hreach a ⟨ha0, haT.le⟩
  have haη : |a - T| < η := by
    rw [abs_of_nonpos (sub_nonpos.mpr haT.le)]
    dsimp [a]
    linarith
  have haD : γ a ∈ d.domain := hη (by simpa only [mem_ball, Real.dist_eq] using haη)
  refine ⟨a, ha0, haT, g, hQg, ?_, ?_⟩
  · rw [g.eq_reference hσ0.symm (fun t ht => hγ t ⟨ht.1, ht.2.trans haT.le⟩)]
    exact haD
  · dsimp [a]
    linarith
theorem IntegralEndpointGerm.exists_return_germ {a T : ℝ}
    (g : IntegralEndpointGerm I V X σ a) (ha : 0 ≤ a) (haT : a < T)
    {p : M} (d : LocalManifoldFlowData I V X p)
    (hbase : g.endpoint 0 ∈ d.domain) (hsmall : T - a < d.radius)
    (hreg : ∀ q ∈ V, ContMDiffAt I I.tangent 1
      (fun x => (⟨x, X x⟩ : TangentBundle I M)) q) :
    ∃ (A : Set ℝ) (ε : ℝ), IsOpen A ∧ 0 ∈ A ∧ 0 < ε ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I 1
        (fun z : ℝ × ℝ => d.flow (g.endpoint z.1) (z.2 - a))
        (A ×ˢ Ioo (T - ε) (T + ε)) ∧
      (∀ t ∈ Ioo (T - ε) (T + ε), a < t ∧
        RepresentsIntegralEndpoint V X σ
          (fun s => d.flow (g.endpoint s) (t - a)) A t) ∧
      (∀ s ∈ A, ∀ t ∈ Ioo (T - ε) (T + ε), d.flow (g.endpoint s) (t - a) ∈ V) ∧
      ∀ s ∈ A, ∀ t ∈ Ioo (T - ε) (T + ε),
        IsMIntegralCurveAt (I := I) (fun u => d.flow (g.endpoint s) (u - a)) X t := by
  have hsmooth : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) I 1 g.endpoint s :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp g.smooth
  have hevent : ∀ᶠ s in 𝓝 (0 : ℝ),
      s ∈ g.domain ∧ g.endpoint s ∈ d.domain ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 1 g.endpoint s := by
    filter_upwards [g.isOpen_domain.mem_nhds g.zero_mem,
      g.smooth.continuousAt (d.isOpen_domain.mem_nhds hbase), hsmooth] with s hs hp hc
    exact ⟨hs, hp, hc⟩
  obtain ⟨A, hA, hAo, h0A⟩ := _root_.mem_nhds_iff.mp hevent
  let ε : ℝ := min ((T - a) / 2) ((d.radius - (T - a)) / 2)
  have hεpos : 0 < ε := lt_min (div_pos (sub_pos.mpr haT) (by norm_num))
    (div_pos (sub_pos.mpr hsmall) (by norm_num))
  have htime : ∀ t ∈ Ioo (T - ε) (T + ε), 0 < t - a ∧ t - a < d.radius := by
    intro t ht
    have he1 : ε ≤ (T - a) / 2 := min_le_left _ _
    have he2 : ε ≤ (d.radius - (T - a)) / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have htime' : ∀ t ∈ Ioo (T - ε) (T + ε),
      ∀ u ∈ Icc (0 : ℝ) (t - a), u ∈ Ioo (-d.radius) d.radius := by
    intro t ht u hu
    exact ⟨(neg_lt_zero.mpr d.radius_pos).trans_le hu.1, hu.2.trans_lt (htime t ht).2⟩
  refine ⟨A, ε, hAo, h0A, hεpos, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, ℝ)) 1 (fun w : ℝ × ℝ => (g.endpoint w.1, w.2 - a)) z :=
      ((hA hz.1).2.2.comp z contMDiffAt_fst).prodMk
        (contMDiffAt_snd.sub contMDiffAt_const)
    have hmem : (g.endpoint z.1, z.2 - a) ∈ d.domain ×ˢ Ioo (-d.radius) d.radius :=
      ⟨(hA hz.1).2.1, htime' z.2 hz.2 (z.2 - a)
        (right_mem_Icc.mpr (htime z.2 hz.2).1.le)⟩
    have hflow : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I 1
        (fun w : M × ℝ => d.flow w.1 w.2) (g.endpoint z.1, z.2 - a) :=
      d.smooth.contMDiffAt ((d.isOpen_domain.prod isOpen_Ioo).mem_nhds hmem)
    exact (hflow.comp z hpair).contMDiffWithinAt
  · intro t ht
    refine ⟨by linarith [(htime t ht).1], ?_⟩
    have he := (g.represents.mono (fun s hs => (hA hs).1)).comp_positive ha
      (htime t ht).1.le d.flow
      (fun s hs => d.initial _ (hA hs).2.1)
      (fun s hs u hu => hreg _ (d.stays _ (hA hs).2.1 u (htime' t ht u hu)))
      (fun s hs u hu => d.equation _ (hA hs).2.1 u (htime' t ht u hu))
    have hind : a + (t - a) = t := by ring
    simpa only [hind] using he
  · intro s hs t ht
    exact d.stays _ (hA hs).2.1 (t - a)
      (htime' t ht (t - a) (right_mem_Icc.mpr (htime t ht).1.le))
  · intro s hs t ht
    have he := d.equation _ (hA hs).2.1 (t - a)
      (htime' t ht (t - a) (right_mem_Icc.mpr (htime t ht).1.le))
    simpa only [Function.comp_def, sub_add_cancel] using
      (isMIntegralCurveAt_comp_sub (dt := a)).mpr he
end OMA.FlowContinuation
end
end
section
noncomputable section
open Bundle FiberBundle Filter
open scoped Topology
namespace OMA.BundleTopology
theorem totalSpace_t2Space
    {B F : Type*} {V : B → Type*}
    [TopSpace B] [TopSpace F] [∀ b, TopSpace (V b)]
    [TopSpace (TotalSpace F V)] [FiberBundle F V]
    [Hausdorff B] [Hausdorff F] : Hausdorff (TotalSpace F V) := by
  apply t2_iff_nhds.mpr
  intro x y h
  letI : NeBot (𝓝 x ⊓ 𝓝 y) := h
  have hx : Tendsto (Bundle.TotalSpace.proj : TotalSpace F V → B)
      (𝓝 x ⊓ 𝓝 y) (𝓝 x.proj) :=
    (FiberBundle.continuous_proj F V).continuousAt.mono_left inf_le_left
  have hy : Tendsto (Bundle.TotalSpace.proj : TotalSpace F V → B)
      (𝓝 x ⊓ 𝓝 y) (𝓝 y.proj) :=
    (FiberBundle.continuous_proj F V).continuousAt.mono_left inf_le_right
  have hbase : x.proj = y.proj := tendsto_nhds_unique hx hy
  let e := trivializationAt F V x.proj
  have hxs : x ∈ e.source := mem_trivializationAt_proj_source
  have hys : y ∈ e.source := by
    rw [Trivialization.mem_source]
    rw [← hbase]
    exact mem_baseSet_trivializationAt F V x.proj
  have hx' : Tendsto e (𝓝 x ⊓ 𝓝 y) (𝓝 (e x)) :=
    (e.toOpenPartialHomeomorph.continuousAt hxs).mono_left inf_le_left
  have hy' : Tendsto e (𝓝 x ⊓ 𝓝 y) (𝓝 (e y)) :=
    (e.toOpenPartialHomeomorph.continuousAt hys).mono_left inf_le_right
  exact e.injOn hxs hys (tendsto_nhds_unique hx' hy')
end OMA.BundleTopology
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763 OMA.FlowContinuation
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def HamiltonianEndpointInvariant (σ : ℝ → Cotangent I M) (a : ℝ)
    (P : ℝ → Cotangent I M) : Prop :=
  (hamiltonian I ∘ P =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ σ) ∧
    curveLiouville I P = curveLiouville I σ - a * deriv (hamiltonian I ∘ σ) 0
theorem hamiltonianEndpointInvariant_initial (σ : ℝ → Cotangent I M) :
    HamiltonianEndpointInvariant I σ 0 σ := by
  exact ⟨Filter.EventuallyEq.rfl, by simp⟩
theorem hamiltonianEndpointInvariant_append
    {X : Vector (cotangentModel I) (Cotangent I M)} {p : Cotangent I M}
    (d : LocalHamiltonianFlowData I X p) {σ P : ℝ → Cotangent I M} {a h : ℝ}
    (hP : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 P 0)
    (hQ : HamiltonianEndpointInvariant I σ a P)
    (hbase : P 0 ∈ d.domain) (hh : 0 ≤ h) (hsmall : h < d.radius) :
    HamiltonianEndpointInvariant I σ (a + h) (fun s => d.flow (P s) h) := by
  have htime : h ∈ Ioo (-d.radius) d.radius :=
    ⟨(neg_lt_zero.mpr d.radius_pos).trans_le hh, hsmall⟩
  have henergy : hamiltonian I ∘ (fun s => d.flow (P s) h) =ᶠ[𝓝 (0 : ℝ)] hamiltonian I ∘ P := by
    filter_upwards [hP.continuousAt.preimage_mem_nhds
      (d.isOpen_domain.mem_nhds hbase)] with s hs
    exact d.energy (P s) hs h htime
  refine ⟨henergy.trans hQ.1, ?_⟩
  rw [d.liouville P hP hbase h htime, hQ.2, hQ.1.deriv_eq]
  ring
theorem original_endpoint_germs_on_Icc
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0) (hσ0 : σ 0 = γ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    ∀ a ∈ Icc (0 : ℝ) T,
      ∃ g : IntegralEndpointGerm (cotangentModel I) {z : Cotangent I M | z.2 ≠ 0} X σ a,
        HamiltonianEndpointInvariant I σ a g.endpoint := by
  letI : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  have hγ' : ∀ t ∈ Icc (0 : ℝ) T,
      γ t ∈ {z : Cotangent I M | z.2 ≠ 0} ∧
        IsMIntegralCurveAt (I := cotangentModel I) γ X t := hγ
  apply endpoint_germs_on_Icc hσ hσ0 hγ'
    (fun q hq => (contMDiffAt_originalHamiltonianField I hX q hq).of_le (by simp))
    (HamiltonianEndpointInvariant I σ) (hamiltonianEndpointInvariant_initial I σ)
  intro p hp
  obtain ⟨d⟩ := original_localHamiltonianFlow_exists I hX p hp
  refine ⟨d.toLocalManifoldFlowData, ?_⟩
  intro a g _ha hQg h hh hsmall hbase
  exact hamiltonianEndpointInvariant_append I d g.smooth hQg hbase hh hsmall
structure HamiltonianReturnGerm
    (X : Vector (cotangentModel I) (Cotangent I M)) (σ : ℝ → Cotangent I M) (T : ℝ) where
  parameterDomain : Set ℝ
  isOpen_parameterDomain : IsOpen parameterDomain
  zero_mem : 0 ∈ parameterDomain
  radius : ℝ
  radius_pos : 0 < radius
  family : ℝ → ℝ → Cotangent I M
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (cotangentModel I) 1
    (fun z : ℝ × ℝ => family z.1 z.2)
    (parameterDomain ×ˢ Ioo (T - radius) (T + radius))
  at_return : family 0 T = σ 0
  represents : ∀ t ∈ Ioo (T - radius) (T + radius),
    RepresentsIntegralEndpoint {z : Cotangent I M | z.2 ≠ 0} X σ
      (fun s => family s t) parameterDomain t
  stays : ∀ s ∈ parameterDomain, ∀ t ∈ Ioo (T - radius) (T + radius),
    (family s t).2 ≠ 0
  equation : ∀ s ∈ parameterDomain, ∀ t ∈ Ioo (T - radius) (T + radius),
    IsMIntegralCurveAt (I := cotangentModel I) (family s) X t
  liouville : curveLiouville I (fun s => family s T) =
    curveLiouville I σ - T * deriv (hamiltonian I ∘ σ) 0
theorem original_returnGerm_exists
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ} (hT : 0 < T)
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0)
    (hγ0 : γ 0 = σ 0) (hγT : γ T = σ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    Nonempty (HamiltonianReturnGerm I X σ T) := by
  letI : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  have hγ' : ∀ t ∈ Icc (0 : ℝ) T,
      γ t ∈ {z : Cotangent I M | z.2 ≠ 0} ∧
        IsMIntegralCurveAt (I := cotangentModel I) γ X t := hγ
  have hreg : ∀ q ∈ {z : Cotangent I M | z.2 ≠ 0},
      ContMDiffAt (cotangentModel I) (cotangentModel I).tangent 1
        (fun x => (⟨x, X x⟩ : TangentBundle (cotangentModel I) (Cotangent I M))) q :=
    fun q hq => (contMDiffAt_originalHamiltonianField I hX q hq).of_le (by simp)
  have hreach := original_endpoint_germs_on_Icc I hX hσ hγ0.symm hγ
  obtain ⟨d⟩ := original_localHamiltonianFlow_exists I hX (γ T)
    (hγ T (right_mem_Icc.mpr hT.le)).1
  obtain ⟨a, ha, haT, g, hQg, hbase, hsmall⟩ :=
    endpoint_germ_before_time hT hγ0.symm hγ' (HamiltonianEndpointInvariant I σ)
      hreach d.toLocalManifoldFlowData
  obtain ⟨A, ε, hAo, h0A, hε, hF, hrep, hstay, hode⟩ :=
    g.exists_return_germ ha haT d.toLocalManifoldFlowData hbase hsmall hreg
  have htime : T ∈ Ioo (T - ε) (T + ε) := by constructor <;> linarith
  have hQlast := hamiltonianEndpointInvariant_append I d g.smooth hQg hbase
    (sub_nonneg.mpr haT.le) hsmall
  have hQfinal : HamiltonianEndpointInvariant I σ T
      (fun s => d.flow (g.endpoint s) (T - a)) := by
    convert hQlast using 1 <;> ring
  refine ⟨{
    parameterDomain := A
    isOpen_parameterDomain := hAo
    zero_mem := h0A
    radius := ε
    radius_pos := hε
    family := fun s t => d.flow (g.endpoint s) (t - a)
    smooth := hF
    at_return := ?_
    represents := fun t ht => (hrep t ht).2
    stays := hstay
    equation := hode
    liouville := hQfinal.2
  }⟩
  exact ((hrep T htime).2 0 h0A γ hγ0 hγ).symm.trans hγT
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function
open scoped Topology
namespace OMA.PeriodicObstruction
variable {F : Type*} [NormedAdd F] [NSpace ℝ F]
theorem fderiv_apply_eq_partial_columns
    {f : (ℝ × ℝ) → F} {s t : ℝ} {w X : F}
    (hf : DiffAt ℝ f (s, t))
    (hs : HasDerivAt (fun r => f (r, t)) w s)
    (ht : HasDerivAt (fun r => f (s, r)) X t)
    (z : ℝ × ℝ) :
    fderiv ℝ f (s, t) z = z.1 • w + z.2 • X := by
  have his : HasDerivAt (fun r : ℝ => (r, t)) (1, (0 : ℝ)) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have hit : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hw : fderiv ℝ f (s, t) (1, 0) = w :=
    (hf.hasFDerivAt.comp_hasDerivAt s his).unique hs
  have hX : fderiv ℝ f (s, t) (0, 1) = X :=
    (hf.hasFDerivAt.comp_hasDerivAt t hit).unique ht
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  calc
    fderiv ℝ f (s, t) z =
        fderiv ℝ f (s, t) (z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ))) :=
      congrArg (fderiv ℝ f (s, t)) hz
    _ = z.1 • w + z.2 • X := by rw [map_add, map_smul, map_smul, hw, hX]
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.CotangentChartAudit
open OMA.S_mo_473763 OMA.PeriodicObstruction
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
theorem original_return_isolated
    {X : Vector (cotangentModel I) (Cotangent I M)} (hX : obeysHamiltonianEquation I X)
    {σ γ : ℝ → Cotangent I M} {T : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0)
    (hE : deriv (hamiltonian I ∘ σ) 0 ≠ 0) (hstat : X (σ 0) ≠ 0)
    (hT : 0 < T) (hγ0 : γ 0 = σ 0) (hγT : γ T = σ 0)
    (hγ : isTrajectoryOn I X γ (Icc (0 : ℝ) T)) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
      ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
        (∃ η : ℝ → Cotangent I M, η 0 = σ s ∧ η t = σ s ∧
          isTrajectoryOn I X η (Icc (0 : ℝ) t)) → (s, t) = (0, T) := by
  let : Hausdorff (Cotangent I M) := OMA.BundleTopology.totalSpace_t2Space
  obtain ⟨g⟩ := original_returnGerm_exists I hX hT hσ hγ0 hγT hγ
  let z : Cotangent I M := σ 0
  let c := extChartAt (cotangentModel I) z
  let P : ℝ → Cotangent I M := fun s => g.family s T
  let A : (ℝ × ℝ) → Phase E := fun y => c (g.family y.1 y.2)
  let B : (ℝ × ℝ) → Phase E := fun y => c (σ y.1)
  let F : (ℝ × ℝ) → Phase E := fun y => A y - B y
  let w : Phase E := deriv (c ∘ P) 0 - deriv (c ∘ σ) 0
  let v : Phase E := mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c z (X z)
  let ell : Phase E →L[ℝ] ℝ := (c z).2.comp (ContinuousLinearMap.fst ℝ E (E →L[ℝ] ℝ))
  have htime : T ∈ Ioo (T - g.radius) (T + g.radius) := by
    constructor <;> linarith [g.radius_pos]
  have hmem : (0, T) ∈ g.parameterDomain ×ˢ Ioo (T - g.radius) (T + g.radius) :=
    ⟨g.zero_mem, htime⟩
  have hGprod := g.smooth.contMDiffAt
    ((g.isOpen_parameterDomain.prod isOpen_Ioo).mem_nhds hmem)
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (cotangentModel I) 1
      (fun y : ℝ × ℝ => g.family y.1 y.2) (0, T) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hGprod
  have hsrc : z ∈ c.source := mem_extChartAt_source z
  have hc : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c z :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hcG : MfDiffAt (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T) := by
    simpa only [g.at_return, z] using hc
  have hA : DiffAt ℝ A (0, T) :=
    (hcG.comp (0, T) (hG.mdifferentiableAt one_ne_zero)).differentiableAt
  have hσM := hσ.mdifferentiableAt one_ne_zero
  have hσc : DiffAt ℝ (c ∘ σ) 0 := (hc.comp 0 hσM).differentiableAt
  have hB : DiffAt ℝ B (0, T) := by
    simpa only [B, Function.comp_def] using hσc.comp (0, T)
      (show DiffAt ℝ (Prod.fst : ℝ × ℝ → ℝ) (0, T) from differentiableAt_fst)
  have hF : DiffAt ℝ F (0, T) := hA.sub hB
  have hins : DiffAt ℝ (fun s : ℝ => (s, T)) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const T)
  have hP : MfDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) P 0 :=
    (hG.mdifferentiableAt one_ne_zero).comp 0 hins.mdifferentiableAt
  have hPc : DiffAt ℝ (c ∘ P) 0 := by
    simpa only [P, A, Function.comp_def] using hA.comp 0 hins
  have hs : HasDerivAt (fun s => F (s, T)) w 0 := hPc.hasDerivAt.sub hσc.hasDerivAt
  have hcurve := g.equation 0 g.zero_mem T htime
  have hvtime : HasDerivAt (c ∘ g.family 0) v T := by
    have htc := hcurve.hasMFDerivAt.mdifferentiableAt
    have hd := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := cotangentModel I)
      (I'' := 𝓘(ℝ, Phase E)) T hcG htc
    have he := congrArg (fun L => L (1 : ℝ)) hd
    rw [mfderiv_eq_fderiv] at he
    change deriv (c ∘ g.family 0) T =
      mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T)
        (mfderiv 𝓘(ℝ, ℝ) (cotangentModel I) (g.family 0) T 1) at he
    rw [hcurve.hasMFDerivAt.mfderiv] at he
    change deriv (c ∘ g.family 0) T =
      mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c (g.family 0 T)
        ((1 : ℝ) • X (g.family 0 T)) at he
    rw [one_smul] at he
    have hv : deriv (c ∘ g.family 0) T = v := he.trans
      (congrArg (fun q : Cotangent I M =>
        mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c q (X q)) g.at_return)
    exact hv ▸ (hcG.comp T htc).differentiableAt.hasDerivAt
  have ht : HasDerivAt (fun t => F (0, t)) v T := hvtime.sub_const (c (σ 0))
  have hP0 : P 0 = z := g.at_return
  have hPa : P 0 ∈ c.source := hP0.symm ▸ hsrc
  have hL := g.liouville
  change curveLiouville I P = curveLiouville I σ - T * deriv (hamiltonian I ∘ σ) 0 at hL
  rw [curveLiouville_eq_coordinate I z hP hPa,
    curveLiouville_eq_coordinate I z hσM hsrc, hP0] at hL
  have hellw : ell w = -(T * deriv (hamiltonian I ∘ σ) 0) := by
    change (c z).2 ((deriv (c ∘ P) 0).1 - (deriv (c ∘ σ) 0).1) = _
    rw [map_sub]
    change theta (c z) (deriv (c ∘ P) 0) - theta (c z) (deriv (c ∘ σ) 0) = _
    linarith only [hL]
  have hwne : ell w ≠ 0 := by
    rw [hellw]
    exact neg_ne_zero.mpr (mul_ne_zero hT.ne' hE)
  have hz : z.2 ≠ 0 := by
    have hn := (hγ 0 (left_mem_Icc.mpr hT.le)).1
    change (σ 0).2 ≠ 0
    exact hγ0 ▸ hn
  have hzer : ell v = 0 := by
    have he := original_hamiltonian_liouville_zero I hX z hz
    rw [liouville_eq_coordinate I z z hsrc] at he
    exact he
  have hvne : v ≠ 0 := by
    intro hv
    apply hstat
    dsimp only [v, c] at hv
    rw [mfderiv_extChartAt_self] at hv
    change X (σ 0) = 0 at hv
    exact hv
  have hcol := fderiv_apply_eq_partial_columns hF hs ht
  have hinj : Injective (fderiv ℝ F (0, T)) := by
    intro u u' hu
    apply injective_two_columns_of_separating_form w v ell hwne hzer hvne
    exact (hcol u).symm.trans (hu.trans (hcol u'))
  have hFzero : F (0, T) = 0 := by
    dsimp only [F, A, B]
    rw [g.at_return, sub_self]
  have hcap : ∀ᶠ y in 𝓝 ((0 : ℝ), T),
      (∃ η : ℝ → Cotangent I M, η 0 = σ y.1 ∧ η y.2 = σ y.1 ∧
        isTrajectoryOn I X η (Icc (0 : ℝ) y.2)) → F y = F (0, T) := by
    filter_upwards [(g.isOpen_parameterDomain.prod isOpen_Ioo).mem_nhds hmem]
      with y hy hret
    obtain ⟨η, hη0, hηT, hη⟩ := hret
    have he := (g.represents y.2 hy.2 y.1 hy.1 η hη0 hη).symm.trans hηT
    change g.family y.1 y.2 = σ y.1 at he
    dsimp only [F, A, B]
    simp only [he, g.at_return, sub_self]
  obtain ⟨W, hWo, h0W, hWF⟩ := exists_open_inter_fiber_singleton hF hinj
  obtain ⟨N, hN, hNo, h0N⟩ := _root_.mem_nhds_iff.mp hcap
  refine ⟨W ∩ N, hWo.inter hNo, ⟨h0W, h0N⟩, ?_⟩
  intro s t hst _ht hret
  have hfiber : (s, t) ∈ W ∩ F ⁻¹' {F (0, T)} := ⟨hst.1, hN hst.2 hret⟩
  rw [hWF] at hfiber
  exact hfiber
end OMA.CotangentChartAudit
end
end
section
noncomputable section
open Set Filter Function Bundle
open scoped Manifold Topology ContDiff Bundle
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763 OMA.CotangentChartAudit OMA.HamiltonianCritical
variable {E H M : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [FinDim ℝ E] [Hausdorff M]
  [MetricBundle (fun q : M => Tan I q)]
  [SmoothMetric I ∞ E (fun q : M => Tan I q)]
def originalPositiveReturnSet
    (X : Vector (cotangentModel I) (Cotangent I M))
    (σ : ℝ → Cotangent I M) (U : Set ℝ) : Set (ℝ × ℝ) :=
  {y | y.1 ∈ U ∧ 0 < y.2 ∧ ∃ γ : ℝ → Cotangent I M,
    γ 0 = σ y.1 ∧ γ y.2 = σ y.1 ∧ isTrajectoryOn I X γ (Icc 0 y.2)}
theorem isDiscrete_originalPositiveReturnSet_of_centered_isolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {σ : ℝ → Cotangent I M} {U : Set ℝ}
    (hlocal : ∀ s₀ ∈ U, ∀ T : ℝ, 0 < T →
      (∃ γ : ℝ → Cotangent I M,
        γ 0 = σ s₀ ∧ γ T = σ s₀ ∧ isTrajectoryOn I X γ (Icc 0 T)) →
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
        ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
          (∃ η : ℝ → Cotangent I M,
            η 0 = σ (s₀ + s) ∧ η t = σ (s₀ + s) ∧
              isTrajectoryOn I X η (Icc 0 t)) → (s, t) = (0, T)) :
    IsDiscrete (originalPositiveReturnSet I X σ U) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨s₀, T⟩ ⟨hs₀, hT, hreturn⟩
  obtain ⟨W, hWo, hTW, hW⟩ := hlocal s₀ hs₀ T hT hreturn
  let shift : (ℝ × ℝ) → (ℝ × ℝ) := fun y => (y.1 - s₀, y.2)
  have hshift : Continuous shift :=
    (continuous_fst.sub continuous_const).prodMk continuous_snd
  refine ⟨shift ⁻¹' W, hWo.preimage hshift, ?_⟩
  ext y
  constructor
  · rintro ⟨hyW, hyU, hyt, γ, hγ0, hγt, hγ⟩
    have hbase : s₀ + (y.1 - s₀) = y.1 := by ring
    have hyiso := hW (y.1 - s₀) y.2 hyW hyt
      ⟨γ, by simpa only [hbase] using hγ0, by simpa only [hbase] using hγt, hγ⟩
    apply mem_singleton_iff.mpr
    apply Prod.ext
    · exact sub_eq_zero.mp (congrArg Prod.fst hyiso)
    · have hsecond := congrArg (fun z : ℝ × ℝ => z.2) hyiso
      exact hsecond
  · rintro rfl
    refine ⟨?_, hs₀, hT, hreturn⟩
    change (s₀ - s₀, T) ∈ W
    simpa only [sub_self] using hTW
theorem not_periodicOrStationary_of_countable_returns
    {X : Vector (cotangentModel I) (Cotangent I M)}
    {σ : ℝ → Cotangent I M} {a b : ℝ} (hab : a < b)
    (hnz : ∀ s ∈ Ioo a b, (σ s).2 ≠ 0)
    (hstat : ∀ s ∈ Ioo a b, X (σ s) ≠ 0)
    (hcount : (originalPositiveReturnSet I X σ (Ioo a b)).Countable) :
    ¬ periodicOrStationary I X := by
  obtain ⟨s, hs, hnoreturn⟩ := exists_parameter_without_return_of_countable hcount hab
  intro hperiodic
  rcases hperiodic (σ s) (hnz s hs) with hzero | ⟨T, hT, γ, hγ0, hγT, hγ⟩
  · exact hstat s hs hzero
  · exact hnoreturn T ⟨hs, hT, γ, hγ0, hγT, hγ⟩
theorem contMDiffAt_shifted_arc
    {σ : ℝ → Cotangent I M} {s₀ : ℝ}
    (hσ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ s₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 (fun s => σ (s₀ + s)) 0 := by
  have hshift : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun s : ℝ => s₀ + s) 0 :=
    (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
  exact hσ.comp_of_eq hshift (by simp)
theorem deriv_hamiltonian_shifted_arc (σ : ℝ → Cotangent I M) (s₀ : ℝ) :
    deriv (hamiltonian I ∘ (fun s : ℝ => σ (s₀ + s))) 0 =
      deriv (hamiltonian I ∘ σ) s₀ := by
  change deriv (fun s : ℝ => (hamiltonian I ∘ σ) (s₀ + s)) 0 = _
  simpa only [add_zero] using deriv_comp_const_add (hamiltonian I ∘ σ) s₀ (0 : ℝ)
def HasCenteredReturnIsolation
    (X : Vector (cotangentModel I) (Cotangent I M)) : Prop :=
  ∀ (σ γ : ℝ → Cotangent I M) (T : ℝ),
    ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ 0 →
    deriv (hamiltonian I ∘ σ) 0 ≠ 0 → X (σ 0) ≠ 0 → 0 < T →
    γ 0 = σ 0 → γ T = σ 0 → isTrajectoryOn I X γ (Icc 0 T) →
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ (0, T) ∈ W ∧
      ∀ s t : ℝ, (s, t) ∈ W → 0 < t →
        (∃ η : ℝ → Cotangent I M,
          η 0 = σ s ∧ η t = σ s ∧ isTrajectoryOn I X η (Icc 0 t)) →
        (s, t) = (0, T)
theorem countable_originalPositiveReturnSet_of_centered_isolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hisolate : HasCenteredReturnIsolation I X)
    {σ : ℝ → Cotangent I M} {U : Set ℝ} (hU : IsOpen U)
    (hσ : ContMDiffOn 𝓘(ℝ, ℝ) (cotangentModel I) 1 σ U)
    (henergy : ∀ s ∈ U, deriv (hamiltonian I ∘ σ) s ≠ 0)
    (hstat : ∀ s ∈ U, X (σ s) ≠ 0) :
    (originalPositiveReturnSet I X σ U).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  apply isDiscrete_originalPositiveReturnSet_of_centered_isolation I
  intro s₀ hs₀ T hT hreturn
  obtain ⟨γ, hγ0, hγT, hγ⟩ := hreturn
  let τ : ℝ → Cotangent I M := fun s => σ (s₀ + s)
  have hτ : ContMDiffAt 𝓘(ℝ, ℝ) (cotangentModel I) 1 τ 0 :=
    contMDiffAt_shifted_arc I (hσ.contMDiffAt (hU.mem_nhds hs₀))
  have hτenergy : deriv (hamiltonian I ∘ τ) 0 ≠ 0 := by
    rw [deriv_hamiltonian_shifted_arc]
    exact henergy s₀ hs₀
  have hτstat : X (τ 0) ≠ 0 := by
    have transport (q : Cotangent I M) (heq : q = σ s₀) : X q ≠ 0 := by
      subst q
      exact hstat s₀ hs₀
    exact transport (τ 0) (by simp only [τ, add_zero])
  exact hisolate τ γ T hτ hτenergy hτstat hT
    (by simpa only [τ, add_zero] using hγ0)
    (by simpa only [τ, add_zero] using hγT) hγ
theorem not_periodicOrStationary_of_not_admits_and_centered_isolation
    [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X)
    (hisolate : HasCenteredReturnIsolation I X) :
    ¬ periodicOrStationary I X := by
  obtain ⟨σ, ε, hε, hσ, hregular⟩ :=
    exists_original_transverse_arc_of_not_admits I hno hX
  have hcount : (originalPositiveReturnSet I X σ (Ioo (-ε) ε)).Countable :=
    countable_originalPositiveReturnSet_of_centered_isolation I hisolate isOpen_Ioo
      (hσ.of_le (by simp)) (fun s hs => (hregular s hs).2.2.2)
      (fun s hs => (hregular s hs).2.1)
  exact not_periodicOrStationary_of_countable_returns I (by linarith)
    (fun s hs => (hregular s hs).1) (fun s hs => (hregular s hs).2.1) hcount
theorem original_hasCenteredReturnIsolation
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) : HasCenteredReturnIsolation I X := by
  intro σ γ T hσ hE hstat hT hγ0 hγT hγ
  exact original_return_isolated I hX hσ hE hstat hT hγ0 hγT hγ
theorem not_periodicOrStationary_of_not_admits [ConnectedSpace M]
    (hno : ¬ admitsEinsteinMetric I (M := M))
    {X : Vector (cotangentModel I) (Cotangent I M)}
    (hX : obeysHamiltonianEquation I X) : ¬ periodicOrStationary I X :=
  not_periodicOrStationary_of_not_admits_and_centered_isolation I hno hX
    (original_hasCenteredReturnIsolation I hX)
omit [MetricBundle (fun q : M => Tan I q)]
    [SmoothMetric I ∞ E (fun q : M => Tan I q)] in
theorem not_hasPeriodicOrbitPropertyWithoutEinsteinMetric [ConnectedSpace M] :
    ¬ hasOrbitPropertyWithoutEinsteinMetric I (periodicOrStationary I (M := M)) := by
  rintro ⟨hno, g, hg, X, hX, hperiodic⟩
  letI : MetricBundle (fun q : M => Tan I q) := g
  letI : SmoothMetric I ∞ E (fun q : M => Tan I q) := hg
  exact not_periodicOrStationary_of_not_admits I hno hX hperiodic
end OMA.PeriodicObstruction
namespace OMA.PeriodicObstruction
open OMA.S_mo_473763
universe u v w
theorem not_periodicExample : ¬ periodicExample.{u, v, w} := by
  rintro ⟨F, K, N, hAdd, hSpace, hFinite, hTopK, J, hBoundary, hTopN,
    hChart, hManifold, hHausdorff, hConnected, hProperty⟩
  letI : NormedAdd F := hAdd
  letI : NSpace ℝ F := hSpace
  letI : FinDim ℝ F := hFinite
  letI : TopSpace K := hTopK
  letI : J.Boundaryless := hBoundary
  letI : TopSpace N := hTopN
  letI : ChartedSpace K N := hChart
  letI : IsManifold J ∞ N := hManifold
  letI : Hausdorff N := hHausdorff
  letI : ConnectedSpace N := hConnected
  exact not_hasPeriodicOrbitPropertyWithoutEinsteinMetric J (M := N) hProperty
end OMA.PeriodicObstruction
end
end
section
noncomputable section
open Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace OMA.CanonicalImmersion
open OMA.S_mo_473763
variable {E F G : Type*}
  [NormedAdd E] [NSpace ℝ E]
  [NormedAdd F] [NSpace ℝ F]
  [NormedAdd G] [NSpace ℝ G]
theorem omega_of_liouville_pairing
    (B : G →L[ℝ] F →L[ℝ] ℝ)
    {f : Phase E → F} {g : Phase E → G} {x : Phase E}
    (hf : ContDiffAt ℝ 2 f x) (hg : DiffAt ℝ g x)
    (hθ : ∀ᶠ y in 𝓝 x, ∀ v : Phase E,
      B (g y) (fderiv ℝ f y v) = y.2 v.1)
    (u v : Phase E) :
    B (fderiv ℝ g x v) (fderiv ℝ f x u) -
        B (fderiv ℝ g x u) (fderiv ℝ f x v) = omega u v := by
  have hdf : DiffAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hid (a b : Phase E) :
      B (g x) (fderiv ℝ (fderiv ℝ f) x a b) +
        B (fderiv ℝ g x a) (fderiv ℝ f x b) = a.2 b.1 := by
    have hfun : (fun y => B (g y) (fderiv ℝ f y b)) =ᶠ[𝓝 x]
        (fun y : Phase E => y.2 b.1) :=
      hθ.mono (fun y hy => hy b)
    have hleft := B.hasFDerivAt_of_bilinear hg.hasFDerivAt
      (hdf.hasFDerivAt.clm_apply (hasFDerivAt_const b x))
    let ell : Phase E →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ b.1).comp
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))
    have hright : HasFDeriv (fun y : Phase E => y.2 b.1) ell x :=
      ell.hasFDerivAt
    have heq := (hleft.congr_of_eventuallyEq hfun.symm).unique hright
    have heval := congrArg (fun L : Phase E →L[ℝ] ℝ => L a) heq
    simpa [ell] using heval
  have hsym := (hf.isSymmSndFDerivAt (by norm_num)).eq u v
  have huv := hid u v
  have hvu := hid v u
  rw [← hsym] at hvu
  change _ = v.2 u.1 - u.2 v.1
  linarith
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Bundle FiberBundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace OMA.CanonicalImmersion
open OMA.S_mo_473763 OMA.CotangentChartAudit
variable {E H M F G : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
  [NormedAdd G] [NSpace ℝ G]
theorem fderiv_comp_mvfderiv
    {k : G → M} {f : M → F} {x : G}
    (hf : MfDiffAt I 𝓘(ℝ, F) f (k x))
    (hk : MfDiffAt 𝓘(ℝ, G) I k x) (v : G) :
    fderiv ℝ (f ∘ k) x v =
      mvfderiv I f (k x) (mfderiv 𝓘(ℝ, G) I k x v) := by
  have hd := mfderiv_comp x hf hk
  have he := congrArg
    (fun L : Tan 𝓘(ℝ, G) x →L[ℝ] Tan 𝓘(ℝ, F) (f (k x)) =>
      NormedSpace.fromTangentSpace (f (k x)) (L v)) hd
  rw [mfderiv_eq_fderiv] at he
  exact he
theorem liouville_pairing_in_chart
    (B : G →L[ℝ] F →L[ℝ] ℝ) {f : M → F} {g : Cotangent I M → G}
    (hf : MDifferentiable I 𝓘(ℝ, F) f)
    (hpair : ∀ (z : Cotangent I M) (v : Tan I z.1),
      B (g z) (mvfderiv I f z.1 v) = z.2 v)
    (a : Cotangent I M) {x : Phase E}
    (hx : x ∈ (extChartAt (cotangentModel I) a).target) (v : Phase E) :
    B (g ((extChartAt (cotangentModel I) a).symm x))
      (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x v) =
        x.2 v.1 := by
  let c := extChartAt (cotangentModel I) a
  let z := c.symm x
  have hci : MfDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x :=
    ((contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx)).mdifferentiableAt one_ne_zero
  have hp : MfDiffAt (cotangentModel I) I (baseProj I) z :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 1)).mdifferentiableAt one_ne_zero
  have hcomp := fderiv_comp_mvfderiv I (k := baseProj I ∘ c.symm)
    (x := x) (hf z.1) (hp.comp x hci) v
  have hproj := mfderiv_comp x hp hci
  change B (g z) (fderiv ℝ (f ∘ (baseProj I ∘ c.symm)) x v) = _
  rw [hcomp, hproj]
  change B (g z) (mvfderiv I f z.1
    (mfderiv (cotangentModel I) I (baseProj I) z
      (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v))) = _
  rw [hpair]
  have hθ := liouville_eq_coordinate I a z (c.map_target hx)
    (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v)
  have hinv := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := cotangentModel I) (x := a) hx
  rw [(cotangentModel I).range_eq_univ, mfderivWithin_univ] at hinv
  have hinvv := congrArg (fun L => L v) hinv
  change mfderiv (cotangentModel I) 𝓘(ℝ, Phase E) c z
      (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v) = v at hinvv
  change z.2 (mfderiv (cotangentModel I) I (baseProj I) z
    (mfderiv 𝓘(ℝ, Phase E) (cotangentModel I) c.symm x v)) = _ at hθ
  rw [hinvv, c.right_inv hx] at hθ
  exact hθ
theorem omega_in_chart
    (B : G →L[ℝ] F →L[ℝ] ℝ) {f : M → F} {g : Cotangent I M → G}
    (hf : ContMDiff I 𝓘(ℝ, F) 2 f)
    (hg : ContMDiff (cotangentModel I) 𝓘(ℝ, G) 1 g)
    (hpair : ∀ (z : Cotangent I M) (v : Tan I z.1),
      B (g z) (mvfderiv I f z.1 v) = z.2 v)
    (a : Cotangent I M) {x : Phase E}
    (hx : x ∈ (extChartAt (cotangentModel I) a).target) (u v : Phase E) :
    B (fderiv ℝ (g ∘ (extChartAt (cotangentModel I) a).symm) x v)
        (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x u) -
      B (fderiv ℝ (g ∘ (extChartAt (cotangentModel I) a).symm) x u)
        (fderiv ℝ (fun y => f (((extChartAt (cotangentModel I) a).symm y).1)) x v) =
      omega u v := by
  let c := extChartAt (cotangentModel I) a
  have hci : ContMDiffAt 𝓘(ℝ, Phase E) (cotangentModel I) 2 c.symm x :=
    (contMDiffOn_extChartAt_symm (I := cotangentModel I) (n := 2) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx)
  have hp : ContMDiffAt (cotangentModel I) I 2 (baseProj I) (c.symm x) :=
    (contMDiff_proj (fun q : M => Tan I q →L[ℝ] Bundle.Trivial M ℝ q)
      (IB := I) (n := 2)).contMDiffAt
  have hf' : ContDiffAt ℝ 2 (fun y => f ((c.symm y).1)) x :=
    ((hf _).comp x (hp.comp x hci)).contDiffAt
  have hg' : DiffAt ℝ (g ∘ c.symm) x :=
    (((hg _).comp x (hci.of_le (by norm_num))).mdifferentiableAt one_ne_zero).differentiableAt
  apply omega_of_liouville_pairing B hf' hg'
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hx] with y hy
  exact liouville_pairing_in_chart I B (hf.mdifferentiable (by norm_num)) hpair a hy
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Set Function ContinuousLinearMap
open scoped Manifold Topology ContDiff
namespace OMA.CanonicalImmersion
variable {E H M F : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
theorem fderiv_inverse_chart_apply
    {f : M → F} (a z : M) (hz : z ∈ (extChartAt I a).source)
    (hf : MfDiffAt I 𝓘(ℝ, F) f z) (v : Tan I z) :
    fderiv ℝ (f ∘ (extChartAt I a).symm) (extChartAt I a z)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I a) z v) = mvfderiv I f z v := by
  let c := extChartAt I a
  have ht : c z ∈ c.target := c.map_source hz
  have hi : MfDiffAt 𝓘(ℝ, E) I c.symm (c z) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' ht)).mdifferentiableAt one_ne_zero
  have hf' : MfDiffAt I 𝓘(ℝ, F) f (c.symm (c z)) := by
    simpa only [c.left_inv hz] using hf
  have hd := fderiv_comp_mvfderiv I (k := c.symm) (x := c z) hf' hi
    (mfderiv I 𝓘(ℝ, E) c z v)
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt
    (I := I) (x := a) ht
  rw [I.range_eq_univ, mfderivWithin_univ] at hinv
  change (mfderiv 𝓘(ℝ, E) I c.symm (c z)).comp
      (mfderiv I 𝓘(ℝ, E) c (c.symm (c z))) = clId ℝ _ at hinv
  rw [c.left_inv hz] at hd hinv
  have he := congrArg (fun L : Tan I z →L[ℝ] Tan I z => L v) hinv
  change mfderiv 𝓘(ℝ, E) I c.symm (c z) (mfderiv I 𝓘(ℝ, E) c z v) = v at he
  exact hd.trans (congrArg (fun w : Tan I z => mvfderiv I f z w) he)
end OMA.CanonicalImmersion
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.CanonicalImmersion
variable {E H M F : Type*} [NormedAdd E] [NSpace ℝ E]
  [TopSpace H] (I : CornerModel ℝ E H)
  [TopSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [NormedAdd F] [NSpace ℝ F]
theorem deriv_comp_eq_mvfderiv
    {e : M → F} {γ : ℝ → M} {t : ℝ}
    (he : MfDiffAt I 𝓘(ℝ, F) e (γ t))
    (hγ : MfDiffAt 𝓘(ℝ, ℝ) I γ t) :
    deriv (e ∘ γ) t = mvfderiv I e (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  exact fderiv_comp_mvfderiv I he hγ (1 : ℝ)
theorem mvfderiv_apply_transport {e : M → F} {p q : M}
    (h : p = q) (v : Tan I p) :
    mvfderiv I e q (h ▸ v) = mvfderiv I e p v := by
  cases h
  rfl
theorem isMIntegralCurve_of_injective_mvfderiv
    {e : M → F} {γ : ℝ → M}
    {X : (q : M) → Tan I q} {Y : F → F}
    (he : ∀ t, MfDiffAt I 𝓘(ℝ, F) e (γ t))
    (hγ : ∀ t, MfDiffAt 𝓘(ℝ, ℝ) I γ t)
    (hinj : ∀ t, Injective (mvfderiv I e (γ t)))
    (hX : ∀ t, mvfderiv I e (γ t) (X (γ t)) = Y (e (γ t)))
    (hODE : ∀ t, HasDerivAt (e ∘ γ) (Y (e (γ t))) t) :
    IsMIntegralCurve (I := I) γ X := by
  intro t
  have hv : mfderiv 𝓘(ℝ, ℝ) I γ t 1 = X (γ t) := by
    apply hinj t
    exact (deriv_comp_eq_mvfderiv I (he t) (hγ t)).symm.trans
      ((hODE t).deriv.trans (hX t).symm)
  apply (hγ t).hasMFDerivAt.congr_mfderiv
  apply clExt
  intro r
  change ℝ at r
  change mfderiv 𝓘(ℝ, ℝ) I γ t r = r • X (γ t)
  calc
    mfderiv 𝓘(ℝ, ℝ) I γ t r = mfderiv 𝓘(ℝ, ℝ) I γ t (r • (1 : ℝ)) := by
      rw [smul_eq_mul, mul_one]
    _ = r • mfderiv 𝓘(ℝ, ℝ) I γ t 1 :=
      (mfderiv 𝓘(ℝ, ℝ) I γ t).map_smul r 1
    _ = r • X (γ t) := congrArg (fun w : Tan I (γ t) => r • w) hv
end OMA.CanonicalImmersion
end
end
end

theorem mo473763_sol_h1 : OMA.R_mo_473763_R1.H1 :=
  OMA.PeriodicObstruction.not_periodicExample


-- --- H3 body (H3[1647:4071], 6 verbatim shared blocks removed) ---
section
open OMA.S_mo_473763.Type0Ricci
section
section
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
def speedSq (v : E) : ℝ := ⟪v, v⟫
def energy (v : E) (b : ℝ) : ℝ := speedSq v + b ^ 2
def hamiltonian (v : E) (b : ℝ) : ℝ := speedSq v / energy v b
def sphereCoefficient (v : E) (b : ℝ) : ℝ := 2 * b ^ 2 / (energy v b) ^ 2
def circleCoefficient (v : E) (b : ℝ) : ℝ := -2 * speedSq v * b / (energy v b) ^ 2
@[simp] theorem speedSq_eq_norm_sq (v : E) : speedSq v = ‖v‖ ^ 2 :=
  real_inner_self_eq_norm_sq v
theorem energy_pos {v : E} {b : ℝ} (h : v ≠ 0 ∨ b ≠ 0) : 0 < energy v b := by
  rw [energy, speedSq_eq_norm_sq]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_ne_zero h)
theorem hasDerivAt_hamiltonian
    {v : ℝ → E} {b : ℝ → ℝ} {v' : E} {b' t : ℝ}
    (hv : HasDerivAt v v' t) (hb : HasDerivAt b b' t)
    (hE : energy (v t) (b t) ≠ 0) :
    HasDerivAt (fun s => hamiltonian (v s) (b s))
      (sphereCoefficient (v t) (b t) * ⟪v t, v'⟫ +
        circleCoefficient (v t) (b t) * b') t := by
  have hA := hv.inner ℝ hv
  have hB := hb.pow 2
  have h := hA.div (hA.add hB) hE
  convert! h using 1
  dsimp [sphereCoefficient, circleCoefficient, energy, speedSq]
  rw [real_inner_comm v' (v t)]
  field_simp [hE]
  ring
theorem hasDerivAt_energy
    {v : ℝ → E} {b : ℝ → ℝ} {v' : E} {b' t : ℝ}
    (hv : HasDerivAt v v' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => energy (v s) (b s))
      (2 * ⟪v t, v'⟫ + 2 * b t * b') t := by
  convert! (hv.inner ℝ hv).add (hb.pow 2) using 1
  rw [real_inner_comm v' (v t)]
  ring
theorem hamiltonian_pairing (q v dq dv : E) (b db dθ : ℝ)
    (htangent : ⟪q, dq⟫ = 0) :
    ⟪sphereCoefficient v b • v, dv⟫ -
        ⟪(-(sphereCoefficient v b * speedSq v)) • q, dq⟫ +
        circleCoefficient v b * db - 0 * dθ =
      sphereCoefficient v b * ⟪v, dv⟫ + circleCoefficient v b * db := by
  simp [inner_smul_left, htangent]
theorem hasDerivAt_energy_zero
    {q v : ℝ → E} {b : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt v
      ((-(sphereCoefficient (v t) (b t) * speedSq (v t))) • q t) t)
    (hb : HasDerivAt b 0 t)
    (htangent : ⟪q t, v t⟫ = 0) :
    HasDerivAt (fun s => energy (v s) (b s)) 0 t := by
  have h := hasDerivAt_energy hv hb
  have hvq : ⟪v t, q t⟫ = 0 := by rw [real_inner_comm]; exact htangent
  simpa [inner_smul_right, hvq] using h
def position (α r : ℝ) (q v : E) (t : ℝ) : E :=
  Real.cos (α * r * t) • q + (Real.sin (α * r * t) / r) • v
def velocity (α r : ℝ) (q v : E) (t : ℝ) : E :=
  (-(r * Real.sin (α * r * t))) • q + Real.cos (α * r * t) • v
@[simp] theorem position_zero (α r : ℝ) (q v : E) : position α r q v 0 = q := by
  simp [position]
@[simp] theorem velocity_zero (α r : ℝ) (q v : E) : velocity α r q v 0 = v := by
  simp [velocity]
theorem hasDerivAt_position (α r : ℝ) (q v : E) (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (position α r q v) (α • velocity α r q v t) t := by
  have hlin : HasDerivAt (fun s : ℝ => α * r * s) (α * r) t :=
    by simpa using (hasDerivAt_id t).const_mul (α * r)
  have h := (hlin.cos.smul_const q).add ((hlin.sin.div_const r).smul_const v)
  convert h using 1
  · rfl
  · dsimp [velocity]
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
theorem hasDerivAt_velocity (α r : ℝ) (q v : E) (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (velocity α r q v) ((-(α * r ^ 2)) • position α r q v t) t := by
  have hlin : HasDerivAt (fun s : ℝ => α * r * s) (α * r) t :=
    by simpa using (hasDerivAt_id t).const_mul (α * r)
  have h := (((hlin.sin.const_mul r).neg).smul_const q).add (hlin.cos.smul_const v)
  convert h using 1
  · rfl
  · dsimp [position]
    rw [smul_add, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> field_simp
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
theorem position_inner_self (α r : ℝ) (q v : E) (hr : r ≠ 0)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪position α r q v t, position α r q v t⟫ = 1 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  have he : ⟪position α r q v t, position α r q v t⟫ =
      Real.cos (α * r * t) ^ 2 + Real.sin (α * r * t) ^ 2 := by
    simp only [position, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
    field_simp
    ring
  rw [he, Real.cos_sq_add_sin_sq]
theorem velocity_inner_self (α r : ℝ) (q v : E)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪velocity α r q v t, velocity α r q v t⟫ = r ^ 2 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  have he : ⟪velocity α r q v t, velocity α r q v t⟫ =
      r ^ 2 * (Real.sin (α * r * t) ^ 2 + Real.cos (α * r * t) ^ 2) := by
    simp only [velocity, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
    ring
  rw [he, Real.sin_sq_add_cos_sq, mul_one]
theorem position_inner_velocity (α r : ℝ) (q v : E) (hr : r ≠ 0)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (hvv : ⟪v, v⟫ = r ^ 2) (t : ℝ) :
    ⟪position α r q v t, velocity α r q v t⟫ = 0 := by
  have hvq : ⟪v, q⟫ = 0 := by rw [real_inner_comm]; exact hqv
  simp only [position, velocity, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, hqq, hqv, hvq, hvv]
  field_simp
  ring
abbrev LiftedState (E : Type*) := (E × E) × (ℝ × ℝ)
def liftedCurve (q v : E) (θ b : ℝ) (t : ℝ) : LiftedState E :=
  ((position (sphereCoefficient v b) ‖v‖ q v t,
    velocity (sphereCoefficient v b) ‖v‖ q v t),
    (θ + circleCoefficient v b * t, b))
@[simp] theorem liftedCurve_zero (q v : E) (θ b : ℝ) :
    liftedCurve q v θ b 0 = ((q, v), (θ, b)) := by simp [liftedCurve]
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
abbrev AmbientState (E : Type*) := (E × E) × (ℂ × ℝ)
end OMA.ProductHamiltonianODE
open Set
open scoped RealInnerProductSpace
namespace OMA.ProductHamiltonianODE
variable {E : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
def circlePosition (β : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Real.cos (β * t) • z + Real.sin (β * t) • (Complex.I * z)
@[simp] theorem circlePosition_zero (β : ℝ) (z : ℂ) : circlePosition β z 0 = z := by
  simp [circlePosition]
def ambientCurve (q v : E) (z : ℂ) (b : ℝ) (t : ℝ) : AmbientState E :=
  ((position (sphereCoefficient v b) ‖v‖ q v t,
    velocity (sphereCoefficient v b) ‖v‖ q v t),
    (circlePosition (circleCoefficient v b) z t, b))
@[simp] theorem ambientCurve_zero (q v : E) (z : ℂ) (b : ℝ) :
    ambientCurve q v z b 0 = ((q, v), (z, b)) := by simp [ambientCurve]
end OMA.ProductHamiltonianODE
end
end
section
noncomputable section
open Bundle Bornology Metric
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace OMA.SphereInducedMetric
abbrev Ambient (n : ℕ) := Euclidean ℝ (Fin (n + 1))
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1
abbrev ModelVector (n : ℕ) := Euclidean ℝ (Fin n)
def inclusionDerivative (n : ℕ) (q : Sphere n) : Tan (𝓡 n) q →L[ℝ] Ambient n :=
  mvfderiv (𝓡 n) (Subtype.val : Sphere n → Ambient n) q
theorem inclusionDerivative_injective (n : ℕ) (q : Sphere n) :
    Function.Injective (inclusionDerivative n q) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact injective_mvfderiv_subtypeVal_sphere q
def metricInner (n : ℕ) (q : Sphere n) :
    Tan (𝓡 n) q →L[ℝ] Tan (𝓡 n) q →L[ℝ] ℝ := by
  letI : NormedAdd (Tan (𝓡 n) q) :=
    inferInstanceAs (NormedAdd (ModelVector n))
  letI : NSpace ℝ (Tan (𝓡 n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector n))
  exact (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
    (inclusionDerivative n q) (inclusionDerivative n q)
@[simp] theorem metricInner_apply (n : ℕ) (q : Sphere n) (v w : Tan (𝓡 n) q) :
    metricInner n q v w = ⟪inclusionDerivative n q v, inclusionDerivative n q w⟫ := rfl
end OMA.SphereInducedMetric
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
open Bundle Metric ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace OMA.SphereInducedMetric
theorem inclusionDerivative_orthogonal (n : ℕ) (q : Sphere n)
    (u : Tan (𝓡 n) q) : ⟪(q : Ambient n), inclusionDerivative n q u⟫ = 0 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := n) q]
  exact ⟨u, rfl⟩
end OMA.SphereInducedMetric
end
end
end
section
noncomputable section
open Bundle Bornology Metric ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace
namespace OMA.ProductInducedMetric
abbrev Sphere := SphereInducedMetric.Sphere
abbrev Ambient := SphereInducedMetric.Ambient
abbrev Base (m n : ℕ) := Sphere m × Sphere n
abbrev ModelVector (m n : ℕ) := SphereInducedMetric.ModelVector m × SphereInducedMetric.ModelVector n
abbrev model (m n : ℕ) := (𝓡 m).prod (𝓡 n)
def inclusion₁ (m n : ℕ) : Base m n → Ambient m := fun q => q.1
def inclusion₂ (m n : ℕ) : Base m n → Ambient n := fun q => q.2
theorem inclusion₁_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient m) ω (inclusion₁ m n) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  exact contMDiff_coe_sphere.comp contMDiff_fst
theorem inclusion₂_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient n) ω (inclusion₂ m n) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact contMDiff_coe_sphere.comp contMDiff_snd
def inclusionDerivative₁ (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient m := mvfderiv (model m n) (inclusion₁ m n) q
def inclusionDerivative₂ (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient n := mvfderiv (model m n) (inclusion₂ m n) q
theorem inclusionDerivative₁_apply (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    inclusionDerivative₁ m n q v = SphereInducedMetric.inclusionDerivative m q.1 v.1 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  have hi := (contMDiff_coe_sphere (n := m) (m := ∞) q.1).mdifferentiableAt (by simp)
  have h := hi.hasMFDerivAt.comp q
    (mdifferentiableAt_fst (I := 𝓡 m) (I' := 𝓡 n)).hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ]
      Tan 𝓘(ℝ, Ambient m) (q.1 : Ambient m) =>
    NormedSpace.fromTangentSpace (q.1 : Ambient m) (D v)) h.mfderiv
  simp only [mfderiv_fst] at he
  convert! he using 1
theorem inclusionDerivative₂_apply (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    inclusionDerivative₂ m n q v = SphereInducedMetric.inclusionDerivative n q.2 v.2 := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hi := (contMDiff_coe_sphere (n := n) (m := ∞) q.2).mdifferentiableAt (by simp)
  have h := hi.hasMFDerivAt.comp q
    (mdifferentiableAt_snd (I := 𝓡 m) (I' := 𝓡 n)).hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ]
      Tan 𝓘(ℝ, Ambient n) (q.2 : Ambient n) =>
    NormedSpace.fromTangentSpace (q.2 : Ambient n) (D v)) h.mfderiv
  simp only [mfderiv_snd] at he
  convert! he using 1
def inclusionDerivative (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Ambient m × Ambient n :=
  (inclusionDerivative₁ m n q).prod (inclusionDerivative₂ m n q)
theorem inclusionDerivative_injective (m n : ℕ) (q : Base m n) :
    Function.Injective (inclusionDerivative m n q) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [inclusionDerivative, ContinuousLinearMap.prod_apply,
    inclusionDerivative₁_apply, inclusionDerivative₂_apply] at h₁ h₂
  exact Prod.ext (SphereInducedMetric.inclusionDerivative_injective m q.1 h₁)
    (SphereInducedMetric.inclusionDerivative_injective n q.2 h₂)
def metricInner (m n : ℕ) (q : Base m n) :
    Tan (model m n) q →L[ℝ] Tan (model m n) q →L[ℝ] ℝ := by
  let : NormedAdd (Tan (model m n) q) :=
    inferInstanceAs (NormedAdd (ModelVector m n))
  let : NSpace ℝ (Tan (model m n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector m n))
  exact (innerSL ℝ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ).bilinearComp
      (inclusionDerivative₁ m n q) (inclusionDerivative₁ m n q) +
    (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
      (inclusionDerivative₂ m n q) (inclusionDerivative₂ m n q)
@[simp] theorem metricInner_apply (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    metricInner m n q v w =
      ⟪inclusionDerivative₁ m n q v, inclusionDerivative₁ m n q w⟫ +
      ⟪inclusionDerivative₂ m n q v, inclusionDerivative₂ m n q w⟫ := rfl
theorem metricInner_eq_sum (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    metricInner m n q v w = SphereInducedMetric.metricInner m q.1 v.1 w.1 +
      SphereInducedMetric.metricInner n q.2 v.2 w.2 := by
  simp only [metricInner_apply, inclusionDerivative₁_apply, inclusionDerivative₂_apply]
  rfl
theorem metricInner_pos (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) (hv : v ≠ 0) : 0 < metricInner m n q v v := by
  have hne : inclusionDerivative m n q v ≠ 0 := by
    intro h
    apply hv
    apply inclusionDerivative_injective m n q
    simpa using h
  rw [metricInner_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  by_contra h
  have h₁ : inclusionDerivative₁ m n q v = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖inclusionDerivative₂ m n q v‖,
      norm_nonneg (inclusionDerivative₁ m n q v)])
  have h₂ : inclusionDerivative₂ m n q v = 0 := norm_eq_zero.mp (by
    nlinarith [sq_nonneg ‖inclusionDerivative₁ m n q v‖,
      norm_nonneg (inclusionDerivative₂ m n q v)])
  apply hne
  simp [inclusionDerivative, h₁, h₂]
theorem metricInner_isVonNBounded (m n : ℕ) (q : Base m n) :
    IsVonNBounded ℝ {v : Tan (model m n) q | metricInner m n q v v < 1} := by
  let : NormedAdd (Tan (model m n) q) :=
    inferInstanceAs (NormedAdd (ModelVector m n))
  let : NSpace ℝ (Tan (model m n) q) :=
    inferInstanceAs (NSpace ℝ (ModelVector m n))
  let : FinDim ℝ (Tan (model m n) q) :=
    inferInstanceAs (FinDim ℝ (ModelVector m n))
  obtain ⟨K, hKpos, hK⟩ := (inclusionDerivative m n q).toLinearMap.injective_iff_antilipschitz.mp
    (inclusionDerivative_injective m n q)
  apply NormedSpace.isVonNBounded_of_isBounded ℝ
  apply (hK.isBounded_preimage (Metric.isBounded_ball
    (x := (0 : Ambient m × Ambient n)) (r := 1))).subset
  intro v hv
  change dist (inclusionDerivative m n q v) 0 < 1
  rw [dist_zero_right, Prod.norm_def, max_lt_iff]
  have hsum : ‖inclusionDerivative₁ m n q v‖ ^ 2 +
      ‖inclusionDerivative₂ m n q v‖ ^ 2 < 1 := by
    simpa only [Set.mem_ofPred_eq, metricInner_apply, real_inner_self_eq_norm_sq] using hv
  change ‖inclusionDerivative₁ m n q v‖ < 1 ∧ ‖inclusionDerivative₂ m n q v‖ < 1
  constructor
  · nlinarith [sq_nonneg ‖inclusionDerivative₂ m n q v‖]
  · nlinarith [sq_nonneg ‖inclusionDerivative₁ m n q v‖]
def productRiemannianMetric (m n : ℕ) :
    RiemannianMetric (fun q : Base m n => Tan (model m n) q) where
  inner := metricInner m n
  symm q v w := by simp only [metricInner_apply, real_inner_comm]
  pos := metricInner_pos m n
  continuousAt q := by
    change ContAt (fun v =>
      ⟪inclusionDerivative₁ m n q v, inclusionDerivative₁ m n q v⟫ +
      ⟪inclusionDerivative₂ m n q v, inclusionDerivative₂ m n q v⟫) 0
    exact (((inclusionDerivative₁ m n q).continuous.inner (inclusionDerivative₁ m n q).continuous).add
      ((inclusionDerivative₂ m n q).continuous.inner (inclusionDerivative₂ m n q).continuous)).continuousAt
  isVonNBounded := metricInner_isVonNBounded m n
abbrev productRiemannianBundle (m n : ℕ) :
    MetricBundle (fun q : Base m n => Tan (model m n) q) :=
  ⟨productRiemannianMetric m n⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Bornology Metric ContinuousLinearMap Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def derivativeCoordinates₁ (m n : ℕ) (q : Base m n) :
    Base m n → ModelVector m n →L[ℝ] Ambient m :=
  inTangentCoordinates (model m n) 𝓘(ℝ, Ambient m) id (inclusion₁ m n)
    (mfderiv (model m n) 𝓘(ℝ, Ambient m) (inclusion₁ m n)) q
def derivativeCoordinates₂ (m n : ℕ) (q : Base m n) :
    Base m n → ModelVector m n →L[ℝ] Ambient n :=
  inTangentCoordinates (model m n) 𝓘(ℝ, Ambient n) id (inclusion₂ m n)
    (mfderiv (model m n) 𝓘(ℝ, Ambient n) (inclusion₂ m n)) q
theorem derivativeCoordinates₁_smooth (m n : ℕ) (q : Base m n) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] Ambient m) ∞
      (derivativeCoordinates₁ m n q) q := by
  exact (inclusion₁_contMDiff m n q).mfderiv_const (m := ∞) (by simp)
theorem derivativeCoordinates₂_smooth (m n : ℕ) (q : Base m n) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] Ambient n) ∞
      (derivativeCoordinates₂ m n q) q := by
  exact (inclusion₂_contMDiff m n q).mfderiv_const (m := ∞) (by simp)
theorem derivativeCoordinates₁_apply (m n : ℕ) (q p : Base m n) (v : ModelVector m n) :
    derivativeCoordinates₁ m n q p v = inclusionDerivative₁ m n p
      ((trivializationAt (ModelVector m n) (Tan (model m n)) q).symmL ℝ p v) := by
  simp [derivativeCoordinates₁, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    inclusionDerivative₁, mvfderiv]
  rfl
theorem derivativeCoordinates₂_apply (m n : ℕ) (q p : Base m n) (v : ModelVector m n) :
    derivativeCoordinates₂ m n q p v = inclusionDerivative₂ m n p
      ((trivializationAt (ModelVector m n) (Tan (model m n)) q).symmL ℝ p v) := by
  simp [derivativeCoordinates₂, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
    inclusionDerivative₂, mvfderiv]
  rfl
def gram {E F : Type*} [NormedAdd E] [NSpace ℝ E]
    [NormedAdd F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) :
    E →L[ℝ] E →L[ℝ] ℝ := (L.precomp ℝ).comp ((innerSL ℝ).comp L)
@[simp] theorem gram_apply {E F : Type*} [NormedAdd E] [NSpace ℝ E]
    [NormedAdd F] [InnerProductSpace ℝ F] (L : E →L[ℝ] F) (v w : E) :
    gram L v w = ⟪L v, L w⟫ := rfl
theorem gram_contMDiffAt {m n : ℕ} {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
    {q : Base m n} {L : Base m n → ModelVector m n →L[ℝ] F}
    (hL : ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] F) ∞ L q) :
    ContMDiffAt (model m n) 𝓘(ℝ, ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ) ∞
      (fun p => gram (L p)) q := by
  let Linner : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hP : ContMDiffAt (model m n)
      𝓘(ℝ, (F →L[ℝ] ℝ) →L[ℝ] (ModelVector m n →L[ℝ] ℝ)) ∞
      (fun p => (L p).precomp ℝ) q := hL.clm_precomp
  have hI : ContMDiffAt (model m n) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun _ : Base m n => Linner) q := contMDiffAt_const
  exact hP.clm_comp (hI.clm_comp hL)
theorem metricInner_coordinates (m n : ℕ) (q p : Base m n)
    (hp : p ∈ (trivializationAt (ModelVector m n) (Tan (model m n)) q).baseSet) :
    inCoordinates (ModelVector m n) (Tan (model m n))
      (ModelVector m n →L[ℝ] ℝ) (fun x => Tan (model m n) x →L[ℝ] ℝ)
      q p q p (metricInner m n p) =
      gram (derivativeCoordinates₁ m n q p) + gram (derivativeCoordinates₂ m n q p) := by
  apply clExt
  intro v
  apply clExt
  intro w
  rw [inCoordinates_apply_eq₂ hp hp (by simp)]
  simp only [ContinuousLinearMap.add_apply, metricInner_apply, gram_apply,
    derivativeCoordinates₁_apply, derivativeCoordinates₂_apply]
  simp
  have hv := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (ModelVector m n) (Tan (model m n)) q) hp v
  have hw := Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (ModelVector m n) (Tan (model m n)) q) hp w
  exact congrArg₂ (fun a b : Tan (model m n) p => metricInner m n p a b) hv.symm hw.symm
theorem metricInner_contMDiff (m n : ℕ) :
    ContMDiff (model m n)
      ((model m n).prod 𝓘(ℝ, ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ)) ∞
      (fun q : Base m n => TotalSpace.mk' (ModelVector m n →L[ℝ] ModelVector m n →L[ℝ] ℝ)
        q (metricInner m n q)) := by
  intro q
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h₁ := gram_contMDiffAt (derivativeCoordinates₁_smooth m n q)
  have h₂ := gram_contMDiffAt (derivativeCoordinates₂_smooth m n q)
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [(trivializationAt (ModelVector m n) (Tan (model m n)) q).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' q)] with p hp
  exact metricInner_coordinates m n q p hp
theorem productRiemannianBundle_smooth (m n : ℕ) :
    letI := productRiemannianBundle m n
    SmoothMetric (model m n) ∞ (ModelVector m n)
      (fun q : Base m n => Tan (model m n) q) := by
  let := productRiemannianBundle m n
  exact ⟨metricInner m n, metricInner_contMDiff m n, fun _ _ _ => rfl⟩
theorem product_inner_eq (m n : ℕ) (q : Base m n)
    (v w : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    inner ℝ v w = metricInner m n q v w := rfl
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
variable {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
theorem contMDiffAt_mvfderiv_apply_ambient (m n : ℕ)
    {f : Base m n → F} {X : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, F) ∞
      (fun p => mvfderiv (model m n) f p (X p)) q := by
  have hd := ContMDiffAt.clm_apply_of_inCoordinates
    (hf.mfderiv_const (m := ∞) (by simp)) hX hf
  have hs := (contMDiffAt_totalSpace.mp hd).2
  convert! hs using 1
  ext p
  simp [mvfderiv, NormedSpace.fromTangentSpace]
  rfl
theorem mvfderiv_clm_apply (m n : ℕ) (L : F →L[ℝ] ℝ)
    {f : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => L (f p)) q u = L (mvfderiv (model m n) f q u) := by
  have h := L.hasFDerivAt.hasMFDerivAt.comp q hf.hasMFDerivAt
  have he := congrArg (fun D : Tan (model m n) q →L[ℝ] Tan 𝓘(ℝ) (L (f q)) =>
    NormedSpace.fromTangentSpace (L (f q)) (D u)) h.mfderiv
  convert! he using 1
theorem mvfderiv_inner_apply (m n : ℕ) {f g : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (hg : MfDiffAt (model m n) 𝓘(ℝ, F) g q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => ⟪f p, g p⟫) q u =
      ⟪f q, mvfderiv (model m n) g q u⟫ + ⟪mvfderiv (model m n) f q u, g q⟫ := by
  have hinner := (hasFDerivAt_fst (𝕜 := ℝ) (p := (f q, g q))).inner ℝ
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (f q, g q)))
  have h := hinner.hasMFDerivAt.comp q (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)
  have he := congrArg (fun L : Tan (model m n) q →L[ℝ] Tan 𝓘(ℝ) ⟪f q, g q⟫ =>
    NormedSpace.fromTangentSpace ⟪f q, g q⟫ (L u)) h.mfderiv
  convert! he using 1
theorem contMDiffAt_inner_ambient (m n : ℕ) {f g : Base m n → F} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hg : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ g q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => ⟪f p, g p⟫) q := by
  have hi : ContDiff ℝ ∞ (fun v : F × F => ⟪v.1, v.2⟫) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact hi.contDiffAt.contMDiffAt.comp q (hf.prodMk_space hg)
theorem mvfderiv_eq_of_eventuallyEq_ambient (m n : ℕ)
    {f g : Base m n → F} {q : Base m n}
    (h : f =ᶠ[𝓝 q] g) : mvfderiv (model m n) f q = mvfderiv (model m n) g q := by
  unfold mvfderiv
  rw [h.eq_of_nhds, h.mfderiv_eq]
theorem mvfderiv_mlieBracket_ambient (m n : ℕ)
    {f : Base m n → F} {X Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hf : ContMDiffAt (model m n) 𝓘(ℝ, F) ∞ f q)
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    mvfderiv (model m n) f q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => mvfderiv (model m n) f p (Y p)) q (X q) -
        mvfderiv (model m n) (fun p => mvfderiv (model m n) f p (X p)) q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hfnear : ∀ᶠ p in 𝓝 q, MfDiffAt (model m n) 𝓘(ℝ, F) f p := by
    have h := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by norm_num)).mp
      (hf.of_le (by simp))
    exact h.mono fun p hp => hp.mdifferentiableAt (by norm_num)
  have hDX := contMDiffAt_mvfderiv_apply_ambient m n hf hX
  have hDY := contMDiffAt_mvfderiv_apply_ambient m n hf hY
  apply ext_inner_left ℝ
  intro w
  let L : F →L[ℝ] ℝ := innerSL ℝ w
  have hscalar := mvfderiv_mlieBracket (model m n)
    (L.contMDiffAt.comp q hf) hX hY
  simp only [Function.comp_def] at hscalar
  have heX : (fun p => mvfderiv (model m n) (fun r => L (f r)) p (X p)) =ᶠ[𝓝 q]
      (fun p => L (mvfderiv (model m n) f p (X p))) := by
    filter_upwards [hfnear] with p hp
    exact mvfderiv_clm_apply m n L hp (X p)
  have heY : (fun p => mvfderiv (model m n) (fun r => L (f r)) p (Y p)) =ᶠ[𝓝 q]
      (fun p => L (mvfderiv (model m n) f p (Y p))) := by
    filter_upwards [hfnear] with p hp
    exact mvfderiv_clm_apply m n L hp (Y p)
  rw [mvfderiv_eq_of_eventuallyEq (model m n) heX,
    mvfderiv_eq_of_eventuallyEq (model m n) heY,
    mvfderiv_clm_apply m n L (hf.mdifferentiableAt (by simp)),
    mvfderiv_clm_apply m n L (hDY.mdifferentiableAt (by simp)),
    mvfderiv_clm_apply m n L (hDX.mdifferentiableAt (by simp))] at hscalar
  simpa only [L, innerSL_apply_apply, inner_sub_right] using hscalar
theorem ambientLift₁_contMDiffAt (m n : ℕ)
    {Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, Ambient m) ∞
      (fun p => inclusionDerivative₁ m n p (Y p)) q :=
  contMDiffAt_mvfderiv_apply_ambient m n ((inclusion₁_contMDiff m n q).of_le le_top) hY
theorem ambientLift₂_contMDiffAt (m n : ℕ)
    {Y : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ, Ambient n) ∞
      (fun p => inclusionDerivative₂ m n p (Y p)) q :=
  contMDiffAt_mvfderiv_apply_ambient m n ((inclusion₂_contMDiff m n q).of_le le_top) hY
theorem inclusionDerivative₁_orthogonal (m n : ℕ) (q : Base m n)
    (u : Tan (model m n) q) : ⟪(q.1 : Ambient m), inclusionDerivative₁ m n q u⟫ = 0 := by
  rw [inclusionDerivative₁_apply]
  exact SphereInducedMetric.inclusionDerivative_orthogonal m q.1 u.1
theorem inclusionDerivative₂_orthogonal (m n : ℕ) (q : Base m n)
    (u : Tan (model m n) q) : ⟪(q.2 : Ambient n), inclusionDerivative₂ m n q u⟫ = 0 := by
  rw [inclusionDerivative₂_apply]
  exact SphereInducedMetric.inclusionDerivative_orthogonal n q.2 u.2
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology BigOperators
namespace OMA.ProductInducedMetric
abbrev AmbientPhase (m n : ℕ) := (Ambient m × Ambient m) × (Ambient n × Ambient n)
def sharp (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    Tan (model m n) z.1 := by
  let := productRiemannianBundle m n
  exact RicciRegularity.metricDual (model m n) z
def momentum₁ (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) : Ambient m :=
  inclusionDerivative₁ m n z.1 (sharp m n z)
def momentum₂ (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) : Ambient n :=
  inclusionDerivative₂ m n z.1 (sharp m n z)
def cotangentEmbedding (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    AmbientPhase m n :=
  (((z.1.1 : Ambient m), momentum₁ m n z), ((z.1.2 : Ambient n), momentum₂ m n z))
theorem sharp_inner (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n))
    (v : Tan (model m n) z.1) :
    letI := productRiemannianBundle m n
    inner ℝ (sharp m n z) v = z.2 v := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  exact RicciRegularity.metricDual_inner (model m n) z v
theorem sharp_ne_zero_iff (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    sharp m n z ≠ 0 ↔ z.2 ≠ 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  exact RicciRegularity.metricDual_ne_zero_iff (model m n) z
theorem covector_eq_ambient_pairing (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n))
    (v : Tan (model m n) z.1) :
    z.2 v = ⟪momentum₁ m n z, inclusionDerivative₁ m n z.1 v⟫ +
      ⟪momentum₂ m n z, inclusionDerivative₂ m n z.1 v⟫ := by
  let := productRiemannianBundle m n
  rw [← sharp_inner m n z v, product_inner_eq]
  rfl
theorem momentum₁_contMDiffAt (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient m) ∞
      (momentum₁ m n) z := by
  classical
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let e := trivializationAt (ModelVector m n) (Tan (model m n) : Base m n → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ (ModelVector m n)
  let S := e.localFrame b
  have hS : IsLocalFrameOn (model m n) (ModelVector m n) ∞ S e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet (model m n) ∞ b
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have hs : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient m) ∞
      (fun w => ∑ i, RicciRegularity.metricDualCoeff (model m n) S w i •
        inclusionDerivative₁ m n w.1 (S i w.1)) z := by
    apply ContMDiffAt.sum
    intro i _
    exact (RicciRegularity.contMDiffAt_metricDualCoeff (model m n) hS e.open_baseSet hq i).smul
      ((ambientLift₁_contMDiffAt m n (hS.contMDiffAt e.open_baseSet hq i)).comp z hproj)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)] with w hw
  change inclusionDerivative₁ m n w.1 (RicciRegularity.metricDual (model m n) w) = _
  rw [RicciRegularity.metricDual_eq_sum (model m n) hS hw]
  simp only [map_sum, map_smul]
theorem momentum₂_contMDiffAt (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient n) ∞
      (momentum₂ m n) z := by
  classical
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let e := trivializationAt (ModelVector m n) (Tan (model m n) : Base m n → Type _) z.1
  let b := Module.Basis.ofVectorSpace ℝ (ModelVector m n)
  let S := e.localFrame b
  have hS : IsLocalFrameOn (model m n) (ModelVector m n) ∞ S e.baseSet :=
    e.isLocalFrameOn_localFrame_baseSet (model m n) ∞ b
  have hq : z.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z.1
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have hs : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, Ambient n) ∞
      (fun w => ∑ i, RicciRegularity.metricDualCoeff (model m n) S w i •
        inclusionDerivative₂ m n w.1 (S i w.1)) z := by
    apply ContMDiffAt.sum
    intro i _
    exact (RicciRegularity.contMDiffAt_metricDualCoeff (model m n) hS e.open_baseSet hq i).smul
      ((ambientLift₂_contMDiffAt m n (hS.contMDiffAt e.open_baseSet hq i)).comp z hproj)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hq)] with w hw
  change inclusionDerivative₂ m n w.1 (RicciRegularity.metricDual (model m n) w) = _
  rw [RicciRegularity.metricDual_eq_sum (model m n) hS hw]
  simp only [map_sum, map_smul]
theorem cotangentEmbedding_contMDiff (m n : ℕ) :
    ContMDiff (S_mo_473763.cotangentModel (model m n)) 𝓘(ℝ, AmbientPhase m n) ∞
      (cotangentEmbedding m n) := by
  intro z
  have hproj : ContMDiffAt (S_mo_473763.cotangentModel (model m n)) (model m n) ∞
      (fun w : S_mo_473763.Cotangent (model m n) (Base m n) => w.1) z :=
    (contMDiff_proj (fun q : Base m n =>
      Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q)
      (IB := model m n) (n := ∞)).contMDiffAt
  have h₁ := ((inclusion₁_contMDiff m n z.1).of_le (show ∞ ≤ ω from le_top)).comp z hproj
  have h₂ := ((inclusion₂_contMDiff m n z.1).of_le (show ∞ ≤ ω from le_top)).comp z hproj
  exact (h₁.prodMk_space (momentum₁_contMDiffAt m n z)).prodMk_space
    (h₂.prodMk_space (momentum₂_contMDiffAt m n z))
theorem cotangentEmbedding_constraints (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ‖(cotangentEmbedding m n z).1.1‖ = 1 ∧
    ⟪(cotangentEmbedding m n z).1.1, (cotangentEmbedding m n z).1.2⟫ = 0 ∧
    ‖(cotangentEmbedding m n z).2.1‖ = 1 ∧
    ⟪(cotangentEmbedding m n z).2.1, (cotangentEmbedding m n z).2.2⟫ = 0 := by
  exact ⟨norm_eq_of_mem_sphere z.1.1, inclusionDerivative₁_orthogonal m n z.1 (sharp m n z),
    norm_eq_of_mem_sphere z.1.2, inclusionDerivative₂_orthogonal m n z.1 (sharp m n z)⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
def baseEmbedding (m n : ℕ) (q : Base m n) : Ambient m × Ambient n :=
  (inclusion₁ m n q, inclusion₂ m n q)
def momentum (m n : ℕ) (z : Cotangent (model m n) (Base m n)) : Ambient m × Ambient n :=
  (momentum₁ m n z, momentum₂ m n z)
def sumPairing (m n : ℕ) :
    (Ambient m × Ambient n) →L[ℝ] (Ambient m × Ambient n) →L[ℝ] ℝ :=
  (innerSL ℝ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n))
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n)) +
  (innerSL ℝ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ).bilinearComp
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n))
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n))
def positionsProjection (m n : ℕ) : AmbientPhase m n →L[ℝ] (Ambient m × Ambient n) :=
  ((ContinuousLinearMap.fst ℝ (Ambient m) (Ambient m)).comp
    (ContinuousLinearMap.fst ℝ (Ambient m × Ambient m) (Ambient n × Ambient n))).prod
  ((ContinuousLinearMap.fst ℝ (Ambient n) (Ambient n)).comp
    (ContinuousLinearMap.snd ℝ (Ambient m × Ambient m) (Ambient n × Ambient n)))
def momentaProjection (m n : ℕ) : AmbientPhase m n →L[ℝ] (Ambient m × Ambient n) :=
  ((ContinuousLinearMap.snd ℝ (Ambient m) (Ambient m)).comp
    (ContinuousLinearMap.fst ℝ (Ambient m × Ambient m) (Ambient n × Ambient n))).prod
  ((ContinuousLinearMap.snd ℝ (Ambient n) (Ambient n)).comp
    (ContinuousLinearMap.snd ℝ (Ambient m × Ambient m) (Ambient n × Ambient n)))
def ambientOmega (m n : ℕ) (u v : AmbientPhase m n) : ℝ :=
  ⟪u.1.1, v.1.2⟫ - ⟪u.1.2, v.1.1⟫ +
    ⟪u.2.1, v.2.2⟫ - ⟪u.2.2, v.2.1⟫
theorem baseEmbedding_contMDiff (m n : ℕ) :
    ContMDiff (model m n) 𝓘(ℝ, Ambient m × Ambient n) 2 (baseEmbedding m n) :=
  fun q => ((inclusion₁_contMDiff m n q).of_le (by simp)).prodMk_space
    ((inclusion₂_contMDiff m n q).of_le (by simp))
theorem mvfderiv_baseEmbedding (m n : ℕ) (q : Base m n)
    (v : Tan (model m n) q) :
    mvfderiv (model m n) (baseEmbedding m n) q v = inclusionDerivative m n q v := by
  have hf := (baseEmbedding_contMDiff m n q).mdifferentiableAt (by norm_num)
  apply Prod.ext
  · have h := mfderiv_comp q
      (show MfDiffAt 𝓘(ℝ, Ambient m × Ambient n) 𝓘(ℝ, Ambient m)
        Prod.fst (baseEmbedding m n q) from differentiableAt_fst.mdifferentiableAt) hf
    have he := congrArg
      (fun L : Tan (model m n) q →L[ℝ]
          Tan 𝓘(ℝ, Ambient m) (inclusion₁ m n q) =>
        NormedSpace.fromTangentSpace (inclusion₁ m n q) (L v)) h
    rw [mfderiv_eq_fderiv, fderiv_fst] at he
    exact he.symm
  · have h := mfderiv_comp q
      (show MfDiffAt 𝓘(ℝ, Ambient m × Ambient n) 𝓘(ℝ, Ambient n)
        Prod.snd (baseEmbedding m n q) from differentiableAt_snd.mdifferentiableAt) hf
    have he := congrArg
      (fun L : Tan (model m n) q →L[ℝ]
          Tan 𝓘(ℝ, Ambient n) (inclusion₂ m n q) =>
        NormedSpace.fromTangentSpace (inclusion₂ m n q) (L v)) h
    rw [mfderiv_eq_fderiv, fderiv_snd] at he
    exact he.symm
theorem momentum_contMDiff (m n : ℕ) :
    ContMDiff (cotangentModel (model m n)) 𝓘(ℝ, Ambient m × Ambient n) 1 (momentum m n) :=
  fun z => ((momentum₁_contMDiffAt m n z).of_le (by simp)).prodMk_space
    ((momentum₂_contMDiffAt m n z).of_le (by simp))
theorem cotangentEmbedding_omega_in_chart (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target)
    (u v : Phase (ModelVector m n)) :
    ambientOmega m n
      (fderiv ℝ (cotangentEmbedding m n ∘
        (extChartAt (cotangentModel (model m n)) a).symm) x u)
      (fderiv ℝ (cotangentEmbedding m n ∘
        (extChartAt (cotangentModel (model m n)) a).symm) x v) = omega u v := by
  let c := extChartAt (cotangentModel (model m n)) a
  let J := cotangentEmbedding m n ∘ c.symm
  have hJ : DiffAt ℝ J x :=
    (((cotangentEmbedding_contMDiff m n (c.symm x)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp x
      ((contMDiffOn_extChartAt_symm (I := cotangentModel (model m n)) (n := 1) a).contMDiffAt
        (extChartAt_target_mem_nhds' hx))).mdifferentiableAt one_ne_zero |>.differentiableAt
  have hpos : fderiv ℝ (fun y => baseEmbedding m n ((c.symm y).1)) x =
      (positionsProjection m n).comp (fderiv ℝ J x) :=
    ((positionsProjection m n).hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  have hmom : fderiv ℝ (momentum m n ∘ c.symm) x =
      (momentaProjection m n).comp (fderiv ℝ J x) :=
    ((momentaProjection m n).hasFDerivAt.comp x hJ.hasFDerivAt).fderiv
  have hp : ∀ (z : Cotangent (model m n) (Base m n)) (w : Tan (model m n) z.1),
      sumPairing m n (momentum m n z) (mvfderiv (model m n) (baseEmbedding m n) z.1 w) = z.2 w := by
    intro z w
    rw [mvfderiv_baseEmbedding]
    exact (covector_eq_ambient_pairing m n z w).symm
  have h := CanonicalImmersion.omega_in_chart (model m n) (sumPairing m n)
    (baseEmbedding_contMDiff m n) (momentum_contMDiff m n) hp a hx u v
  rw [hpos, hmom] at h
  change
    (⟪(fderiv ℝ J x v).1.2, (fderiv ℝ J x u).1.1⟫ +
      ⟪(fderiv ℝ J x v).2.2, (fderiv ℝ J x u).2.1⟫) -
    (⟪(fderiv ℝ J x u).1.2, (fderiv ℝ J x v).1.1⟫ +
      ⟪(fderiv ℝ J x u).2.2, (fderiv ℝ J x v).2.1⟫) = omega u v at h
  rw [real_inner_comm (fderiv ℝ J x u).1.1 (fderiv ℝ J x v).1.2,
    real_inner_comm (fderiv ℝ J x u).2.1 (fderiv ℝ J x v).2.2] at h
  change ambientOmega m n (fderiv ℝ J x u) (fderiv ℝ J x v) = _
  unfold ambientOmega
  linarith
theorem cotangentEmbedding_chart_derivative_injective (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target) :
    Function.Injective (fderiv ℝ (cotangentEmbedding m n ∘
      (extChartAt (cotangentModel (model m n)) a).symm) x) := by
  intro u v huv
  apply CoordinateEuler.omega_injective
  apply clExt
  intro w
  rw [← cotangentEmbedding_omega_in_chart m n a hx u w,
    ← cotangentEmbedding_omega_in_chart m n a hx v w, huv]
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Function ContinuousLinearMap
open scoped Manifold ContDiff
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem cotangentEmbedding_mvfderiv_injective (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    Function.Injective (mvfderiv (cotangentModel (model m n)) (cotangentEmbedding m n) z) := by
  let c := extChartAt (cotangentModel (model m n)) z
  have hz : z ∈ c.source := mem_extChartAt_source z
  intro u v huv
  apply (isInvertible_mfderiv_extChartAt hz).injective
  apply cotangentEmbedding_chart_derivative_injective m n z (c.map_source hz)
  rw [CanonicalImmersion.fderiv_inverse_chart_apply _ z z hz
      ((cotangentEmbedding_contMDiff m n z).mdifferentiableAt (by simp)) u,
    CanonicalImmersion.fderiv_inverse_chart_apply _ z z hz
      ((cotangentEmbedding_contMDiff m n z).mdifferentiableAt (by simp)) v]
  exact huv
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def factorInner₁ (m n : ℕ) (q : Base m n) (u v : Tan (model m n) q) : ℝ :=
  ⟪inclusionDerivative₁ m n q u, inclusionDerivative₁ m n q v⟫
def factorInner₂ (m n : ℕ) (q : Base m n) (u v : Tan (model m n) q) : ℝ :=
  ⟪inclusionDerivative₂ m n q u, inclusionDerivative₂ m n q v⟫
def ambientConnection₁ (m n : ℕ) (X Y : ∀ q : Base m n, Tan (model m n) q)
    (q : Base m n) : Ambient m :=
  mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q (X q) +
    factorInner₁ m n q (X q) (Y q) • (q.1 : Ambient m)
def ambientConnection₂ (m n : ℕ) (X Y : ∀ q : Base m n, Tan (model m n) q)
    (q : Base m n) : Ambient n :=
  mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q (X q) +
    factorInner₂ m n q (X q) (Y q) • (q.2 : Ambient n)
theorem normal_derivative (m n : ℕ) {F : Type*} [NormedAdd F] [InnerProductSpace ℝ F]
    {f Y : Base m n → F} {q : Base m n}
    (hf : MfDiffAt (model m n) 𝓘(ℝ, F) f q)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, F) Y q)
    (htangent : ∀ p : Base m n, ⟪f p, Y p⟫ = 0)
    (u : Tan (model m n) q) :
    ⟪f q, mvfderiv (model m n) Y q u⟫ = -⟪mvfderiv (model m n) f q u, Y q⟫ := by
  have hd := mvfderiv_inner_apply m n hf hY u
  have he : (fun p : Base m n => ⟪f p, Y p⟫) = fun _ => (0 : ℝ) := funext htangent
  rw [he, mvfderiv_const] at hd
  change 0 = _ at hd
  linarith
theorem ambientConnection₁_tangent (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, Ambient m)
      (fun p => inclusionDerivative₁ m n p (Y p)) q) :
    ⟪(q.1 : Ambient m), ambientConnection₁ m n X Y q⟫ = 0 := by
  have hd := normal_derivative m n ((inclusion₁_contMDiff m n q).mdifferentiableAt (by simp)) hY
    (fun p => inclusionDerivative₁_orthogonal m n p (Y p)) (X q)
  have hq : ⟪(q.1 : Ambient m), (q.1 : Ambient m)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q.1]
    norm_num
  simp only [ambientConnection₁, inner_add_right, inner_smul_right, hq, mul_one, factorInner₁]
  exact add_eq_zero_iff_eq_neg.mpr hd
theorem ambientConnection₂_tangent (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY : MfDiffAt (model m n) 𝓘(ℝ, Ambient n)
      (fun p => inclusionDerivative₂ m n p (Y p)) q) :
    ⟪(q.2 : Ambient n), ambientConnection₂ m n X Y q⟫ = 0 := by
  have hd := normal_derivative m n ((inclusion₂_contMDiff m n q).mdifferentiableAt (by simp)) hY
    (fun p => inclusionDerivative₂_orthogonal m n p (Y p)) (X q)
  have hq : ⟪(q.2 : Ambient n), (q.2 : Ambient n)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q.2]
    norm_num
  simp only [ambientConnection₂, inner_add_right, inner_smul_right, hq, mul_one, factorInner₂]
  exact add_eq_zero_iff_eq_neg.mpr hd
theorem existsUnique_inducedConnection_value (m n : ℕ)
    (X Y : ∀ q : Base m n, Tan (model m n) q) (q : Base m n)
    (hY₁ : MfDiffAt (model m n) 𝓘(ℝ, Ambient m)
      (fun p => inclusionDerivative₁ m n p (Y p)) q)
    (hY₂ : MfDiffAt (model m n) 𝓘(ℝ, Ambient n)
      (fun p => inclusionDerivative₂ m n p (Y p)) q) :
    ∃! u : Tan (model m n) q,
      inclusionDerivative m n q u = (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have ha₁ : ambientConnection₁ m n X Y q ∈ (SphereInducedMetric.inclusionDerivative m q.1).range := by
    change ambientConnection₁ m n X Y q ∈ (mvfderiv (𝓡 m) Subtype.val q.1).range
    rw [range_mvfderiv_subtypeVal (n := m) q.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (ambientConnection₁_tangent m n X Y q hY₁)
  have ha₂ : ambientConnection₂ m n X Y q ∈ (SphereInducedMetric.inclusionDerivative n q.2).range := by
    change ambientConnection₂ m n X Y q ∈ (mvfderiv (𝓡 n) Subtype.val q.2).range
    rw [range_mvfderiv_subtypeVal (n := n) q.2]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (ambientConnection₂_tangent m n X Y q hY₂)
  obtain ⟨u₁, hu₁⟩ := ha₁
  obtain ⟨u₂, hu₂⟩ := ha₂
  have hu : inclusionDerivative m n q (u₁, u₂) =
      (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
    apply Prod.ext
    · convert! (inclusionDerivative₁_apply m n q (u₁, u₂)).trans hu₁ using 1
    · convert! (inclusionDerivative₂_apply m n q (u₁, u₂)).trans hu₂ using 1
  exact ⟨(u₁, u₂), hu, fun v hv => inclusionDerivative_injective m n q (hv.trans hu.symm)⟩
theorem inclusionDerivative₁_mlieBracket (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    inclusionDerivative₁ m n q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q (X q) -
      mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (X p)) q (Y q) :=
  mvfderiv_mlieBracket_ambient m n ((inclusion₁_contMDiff m n q).of_le le_top) hX hY
theorem inclusionDerivative₂_mlieBracket (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    inclusionDerivative₂ m n q (mlieBracket (model m n) X Y q) =
      mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q (X q) -
      mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (X p)) q (Y q) :=
  mvfderiv_mlieBracket_ambient m n ((inclusion₂_contMDiff m n q).of_le le_top) hX hY
theorem mvfderiv_metricInner_apply (m n : ℕ)
    {Y Z : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q)
    (u : Tan (model m n) q) :
    mvfderiv (model m n) (fun p => metricInner m n p (Y p) (Z p)) q u =
      ⟪inclusionDerivative₁ m n q (Y q), mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Z p)) q u⟫ +
      ⟪mvfderiv (model m n) (fun p => inclusionDerivative₁ m n p (Y p)) q u, inclusionDerivative₁ m n q (Z q)⟫ +
      (⟪inclusionDerivative₂ m n q (Y q), mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Z p)) q u⟫ +
      ⟪mvfderiv (model m n) (fun p => inclusionDerivative₂ m n p (Y p)) q u, inclusionDerivative₂ m n q (Z q)⟫) := by
  have hY₁ := ambientLift₁_contMDiffAt m n hY
  have hY₂ := ambientLift₂_contMDiffAt m n hY
  have hZ₁ := ambientLift₁_contMDiffAt m n hZ
  have hZ₂ := ambientLift₂_contMDiffAt m n hZ
  have hi₁ := (contMDiffAt_inner_ambient m n hY₁ hZ₁).mdifferentiableAt (by simp)
  have hi₂ := (contMDiffAt_inner_ambient m n hY₂ hZ₂).mdifferentiableAt (by simp)
  simp only [metricInner_apply]
  rw [mvfderiv_fun_add hi₁ hi₂, ContinuousLinearMap.add_apply,
    mvfderiv_inner_apply m n (hY₁.mdifferentiableAt (by simp)) (hZ₁.mdifferentiableAt (by simp)),
    mvfderiv_inner_apply m n (hY₂.mdifferentiableAt (by simp)) (hZ₂.mdifferentiableAt (by simp))]
theorem koszul_eq_ambient_pairing (m n : ℕ)
    {X Y Z : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.koszul (model m n) X Y Z q =
      ⟪ambientConnection₁ m n X Y q, inclusionDerivative₁ m n q (Z q)⟫ +
      ⟪ambientConnection₂ m n X Y q, inclusionDerivative₂ m n q (Z q)⟫ := by
  let := productRiemannianBundle m n
  unfold S_mo_473763.koszul
  simp only [product_inner_eq]
  rw [mvfderiv_metricInner_apply m n hY hZ, mvfderiv_metricInner_apply m n hZ hX,
    mvfderiv_metricInner_apply m n hX hY]
  simp only [metricInner_apply]
  rw [inclusionDerivative₁_mlieBracket m n hX hZ,
    inclusionDerivative₁_mlieBracket m n hY hX,
    inclusionDerivative₁_mlieBracket m n hZ hY,
    inclusionDerivative₂_mlieBracket m n hX hZ,
    inclusionDerivative₂_mlieBracket m n hY hX,
    inclusionDerivative₂_mlieBracket m n hZ hY]
  simp only [ambientConnection₁, ambientConnection₂, inner_sub_right, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, inclusionDerivative₁_orthogonal, inclusionDerivative₂_orthogonal,
    mul_zero, add_zero]
  simp only [real_inner_comm (inclusionDerivative₁ m n q (X q)),
    real_inner_comm (inclusionDerivative₁ m n q (Y q)),
    real_inner_comm (inclusionDerivative₁ m n q (Z q)),
    real_inner_comm (inclusionDerivative₂ m n q (X q)),
    real_inner_comm (inclusionDerivative₂ m n q (Y q)),
    real_inner_comm (inclusionDerivative₂ m n q (Z q))]
  ring
theorem inclusionDerivative_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative m n q (S_mo_473763.connection (model m n) X Y q) =
      (ambientConnection₁ m n X Y q, ambientConnection₂ m n X Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  obtain ⟨u, hu, _⟩ := existsUnique_inducedConnection_value m n X Y q
    ((ambientLift₁_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₂_contMDiffAt m n hY).mdifferentiableAt (by simp))
  have hu₁ : inclusionDerivative₁ m n q u = ambientConnection₁ m n X Y q := congrArg Prod.fst hu
  have hu₂ : inclusionDerivative₂ m n q u = ambientConnection₂ m n X Y q := congrArg Prod.snd hu
  rw [← hu]
  congr 1
  apply ext_inner_right ℝ
  intro v
  have hZ := FiberBundle.contMDiffAt_extend (model m n) (ModelVector m n) (k := ∞) v
  have hk := inner_connection_eq_koszul (model m n)
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (hZ.mdifferentiableAt (by simp))
  rw [FiberBundle.extend_apply_self, koszul_eq_ambient_pairing m n hX hY hZ,
    FiberBundle.extend_apply_self, ← hu₁, ← hu₂] at hk
  simpa only [product_inner_eq, metricInner_apply] using hk
theorem inclusionDerivative₁_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative₁ m n q (S_mo_473763.connection (model m n) X Y q) =
      ambientConnection₁ m n X Y q :=
  congrArg Prod.fst (inclusionDerivative_connection m n hX hY)
theorem inclusionDerivative₂_connection (m n : ℕ)
    {X Y : ∀ q : Base m n, Tan (model m n) q} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q) :
    letI := productRiemannianBundle m n
    inclusionDerivative₂ m n q (S_mo_473763.connection (model m n) X Y q) =
      ambientConnection₂ m n X Y q :=
  congrArg Prod.snd (inclusionDerivative_connection m n hX hY)
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem factorInner₁_contMDiffAt (m n : ℕ)
    {Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => factorInner₁ m n p (Y p) (Z p)) q :=
  contMDiffAt_inner_ambient m n (ambientLift₁_contMDiffAt m n hY)
    (ambientLift₁_contMDiffAt m n hZ)
theorem factorInner₁_connection_metric_compatible (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q (X q) =
      factorInner₁ m n q (S_mo_473763.connection (model m n) X Y q) (Z q) +
      factorInner₁ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) := by
  let := productRiemannianBundle m n
  have hd := mvfderiv_inner_apply m n
    ((ambientLift₁_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₁_contMDiffAt m n hZ).mdifferentiableAt (by simp)) (X q)
  have hYq : ⟪inclusionDerivative₁ m n q (Y q), (q.1 : Ambient m)⟫ = 0 := by
    rw [real_inner_comm]
    exact inclusionDerivative₁_orthogonal m n q (Y q)
  simp only [factorInner₁]
  rw [hd, inclusionDerivative₁_connection m n hX hY,
    inclusionDerivative₁_connection m n hX hZ]
  simp only [ambientConnection₁, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inclusionDerivative₁_orthogonal,
    hYq, mul_zero, add_zero]
  ring
theorem normal_curvature_coefficient₁_zero (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q (X q) -
      mvfderiv (model m n) (fun p => factorInner₁ m n p (X p) (Z p)) q (Y q) +
      factorInner₁ m n q (X q) (S_mo_473763.connection (model m n) Y Z q) -
      factorInner₁ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) -
      factorInner₁ m n q (mlieBracket (model m n) X Y q) (Z q) = 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have h1 := factorInner₁_connection_metric_compatible m n hX hY hZ
  have h2 := factorInner₁_connection_metric_compatible m n hY hX hZ
  have ht := congrArg (fun v : Tan (model m n) q => factorInner₁ m n q v (Z q))
    (connection_torsion_free (model m n)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)))
  simp only [factorInner₁, map_sub, inner_sub_left] at h1 h2 ht ⊢
  linarith
theorem mvfderiv_lift_connection₁_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) (u : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n)
      (fun p => inclusionDerivative₁ m n p (S_mo_473763.connection (model m n) Y Z p)) q u =
      mvfderiv (model m n) (fun p => mvfderiv (model m n)
        (fun r => inclusionDerivative₁ m n r (Z r)) p (Y p)) q u +
      factorInner₁ m n q (Y q) (Z q) • inclusionDerivative₁ m n q u +
      mvfderiv (model m n) (fun p => factorInner₁ m n p (Y p) (Z p)) q u • (q.1 : Ambient m) := by
  let := productRiemannianBundle m n
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have he : (fun p => inclusionDerivative₁ m n p (S_mo_473763.connection (model m n) Y Z p)) =ᶠ[𝓝 q]
      ambientConnection₁ m n Y Z := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact inclusionDerivative₁_connection m n
      ((hY p hp).contMDiffAt (hU.mem_nhds hp)) ((hZ p hp).contMDiffAt (hU.mem_nhds hp))
  have hD := (contMDiffAt_mvfderiv_apply_ambient m n
    (ambientLift₁_contMDiffAt m n hZq) hYq).mdifferentiableAt (by simp)
  have hm := (factorInner₁_contMDiffAt m n hYq hZq).mdifferentiableAt (by simp)
  have hi := (inclusion₁_contMDiff m n q).mdifferentiableAt (by simp)
  rw [mvfderiv_eq_of_eventuallyEq_ambient m n he]
  unfold ambientConnection₁
  have hadd := mvfderiv_fun_add hD (hm.smul hi)
  simp only [Pi.smul_apply', inclusion₁] at hadd
  rw [hadd, mvfderiv_smul hm hi]
  simp [inclusionDerivative₁, inclusion₁, add_assoc]
theorem gauss₁_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hX : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) U)
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) :
    letI := productRiemannianBundle m n
    inclusionDerivative₁ m n q (S_mo_473763.curvature (model m n) X Y Z q) =
      factorInner₁ m n q (Y q) (Z q) • inclusionDerivative₁ m n q (X q) -
      factorInner₁ m n q (X q) (Z q) • inclusionDerivative₁ m n q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hXq := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have hYZ := connection_contMDiffAt (model m n) hYq hZq
  have hXZ := connection_contMDiffAt (model m n) hXq hZq
  have hbr := contMDiffAt_mlieBracket_vector (model m n) hXq hYq
  have hc := mvfderiv_mlieBracket_ambient m n (ambientLift₁_contMDiffAt m n hZq) hXq hYq
  have hn := normal_curvature_coefficient₁_zero m n hXq hYq hZq
  unfold S_mo_473763.curvature
  rw [map_sub, map_sub, inclusionDerivative₁_connection m n hXq hYZ,
    inclusionDerivative₁_connection m n hYq hXZ, inclusionDerivative₁_connection m n hbr hZq]
  unfold ambientConnection₁
  rw [mvfderiv_lift_connection₁_on m n hU hY hZ hq (X q),
    mvfderiv_lift_connection₁_on m n hU hX hZ hq (Y q)]
  rw [hc]
  have hnq := congrArg (fun a : ℝ => a • (q.1 : Ambient m)) hn
  simp only [sub_smul, add_smul, zero_smul] at hnq
  linear_combination (norm := module) hnq
theorem factorInner₂_contMDiffAt (m n : ℕ)
    {Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    ContMDiffAt (model m n) 𝓘(ℝ) ∞ (fun p => factorInner₂ m n p (Y p) (Z p)) q :=
  contMDiffAt_inner_ambient m n (ambientLift₂_contMDiffAt m n hY)
    (ambientLift₂_contMDiffAt m n hZ)
theorem factorInner₂_connection_metric_compatible (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q (X q) =
      factorInner₂ m n q (S_mo_473763.connection (model m n) X Y q) (Z q) +
      factorInner₂ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) := by
  let := productRiemannianBundle m n
  have hd := mvfderiv_inner_apply m n
    ((ambientLift₂_contMDiffAt m n hY).mdifferentiableAt (by simp))
    ((ambientLift₂_contMDiffAt m n hZ).mdifferentiableAt (by simp)) (X q)
  have hYq : ⟪inclusionDerivative₂ m n q (Y q), (q.2 : Ambient n)⟫ = 0 := by
    rw [real_inner_comm]
    exact inclusionDerivative₂_orthogonal m n q (Y q)
  simp only [factorInner₂]
  rw [hd, inclusionDerivative₂_connection m n hX hY,
    inclusionDerivative₂_connection m n hX hZ]
  simp only [ambientConnection₂, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inclusionDerivative₂_orthogonal,
    hYq, mul_zero, add_zero]
  ring
theorem normal_curvature_coefficient₂_zero (m n : ℕ)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p} {q : Base m n}
    (hX : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) q)
    (hY : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) q)
    (hZ : ContMDiffAt (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q (X q) -
      mvfderiv (model m n) (fun p => factorInner₂ m n p (X p) (Z p)) q (Y q) +
      factorInner₂ m n q (X q) (S_mo_473763.connection (model m n) Y Z q) -
      factorInner₂ m n q (Y q) (S_mo_473763.connection (model m n) X Z q) -
      factorInner₂ m n q (mlieBracket (model m n) X Y q) (Z q) = 0 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have h1 := factorInner₂_connection_metric_compatible m n hX hY hZ
  have h2 := factorInner₂_connection_metric_compatible m n hY hX hZ
  have ht := congrArg (fun v : Tan (model m n) q => factorInner₂ m n q v (Z q))
    (connection_torsion_free (model m n)
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp)))
  simp only [factorInner₂, map_sub, inner_sub_left] at h1 h2 ht ⊢
  linarith
theorem mvfderiv_lift_connection₂_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) (u : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    mvfderiv (model m n)
      (fun p => inclusionDerivative₂ m n p (S_mo_473763.connection (model m n) Y Z p)) q u =
      mvfderiv (model m n) (fun p => mvfderiv (model m n)
        (fun r => inclusionDerivative₂ m n r (Z r)) p (Y p)) q u +
      factorInner₂ m n q (Y q) (Z q) • inclusionDerivative₂ m n q u +
      mvfderiv (model m n) (fun p => factorInner₂ m n p (Y p) (Z p)) q u • (q.2 : Ambient n) := by
  let := productRiemannianBundle m n
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have he : (fun p => inclusionDerivative₂ m n p (S_mo_473763.connection (model m n) Y Z p)) =ᶠ[𝓝 q]
      ambientConnection₂ m n Y Z := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact inclusionDerivative₂_connection m n
      ((hY p hp).contMDiffAt (hU.mem_nhds hp)) ((hZ p hp).contMDiffAt (hU.mem_nhds hp))
  have hD := (contMDiffAt_mvfderiv_apply_ambient m n
    (ambientLift₂_contMDiffAt m n hZq) hYq).mdifferentiableAt (by simp)
  have hm := (factorInner₂_contMDiffAt m n hYq hZq).mdifferentiableAt (by simp)
  have hi := (inclusion₂_contMDiff m n q).mdifferentiableAt (by simp)
  rw [mvfderiv_eq_of_eventuallyEq_ambient m n he]
  unfold ambientConnection₂
  have hadd := mvfderiv_fun_add hD (hm.smul hi)
  simp only [Pi.smul_apply', inclusion₂] at hadd
  rw [hadd, mvfderiv_smul hm hi]
  simp [inclusionDerivative₂, inclusion₂, add_assoc]
theorem gauss₂_on (m n : ℕ)
    {U : Set (Base m n)} (hU : IsOpen U)
    {X Y Z : ∀ p : Base m n, Tan (model m n) p}
    (hX : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (X p)) U)
    (hY : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Y p)) U)
    (hZ : ContMDiffOn (model m n) ((model m n).prod 𝓘(ℝ, ModelVector m n)) ∞
      (fun p => TotalSpace.mk' (ModelVector m n) p (Z p)) U)
    {q : Base m n} (hq : q ∈ U) :
    letI := productRiemannianBundle m n
    inclusionDerivative₂ m n q (S_mo_473763.curvature (model m n) X Y Z q) =
      factorInner₂ m n q (Y q) (Z q) • inclusionDerivative₂ m n q (X q) -
      factorInner₂ m n q (X q) (Z q) • inclusionDerivative₂ m n q (Y q) := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  have hXq := (hX q hq).contMDiffAt (hU.mem_nhds hq)
  have hYq := (hY q hq).contMDiffAt (hU.mem_nhds hq)
  have hZq := (hZ q hq).contMDiffAt (hU.mem_nhds hq)
  have hYZ := connection_contMDiffAt (model m n) hYq hZq
  have hXZ := connection_contMDiffAt (model m n) hXq hZq
  have hbr := contMDiffAt_mlieBracket_vector (model m n) hXq hYq
  have hc := mvfderiv_mlieBracket_ambient m n (ambientLift₂_contMDiffAt m n hZq) hXq hYq
  have hn := normal_curvature_coefficient₂_zero m n hXq hYq hZq
  unfold S_mo_473763.curvature
  rw [map_sub, map_sub, inclusionDerivative₂_connection m n hXq hYZ,
    inclusionDerivative₂_connection m n hYq hXZ, inclusionDerivative₂_connection m n hbr hZq]
  unfold ambientConnection₂
  rw [mvfderiv_lift_connection₂_on m n hU hY hZ hq (X q),
    mvfderiv_lift_connection₂_on m n hU hX hZ hq (Y q)]
  rw [hc]
  have hnq := congrArg (fun a : ℝ => a • (q.2 : Ambient n)) hn
  simp only [sub_smul, add_smul, zero_smul] at hnq
  linear_combination (norm := module) hnq
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem factorInner₁_eq_round (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    factorInner₁ m n q u v = SphereInducedMetric.metricInner m q.1 u.1 v.1 := by
  unfold factorInner₁
  rw [inclusionDerivative₁_apply, inclusionDerivative₁_apply]
  rfl
theorem factorInner₂_eq_round (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    factorInner₂ m n q u v = SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
  unfold factorInner₂
  rw [inclusionDerivative₂_apply, inclusionDerivative₂_apply]
  rfl
theorem curvature_extend_eq_round_product (m n : ℕ) (q : Base m n)
    (u v w : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.curvature (model m n) (extend (ModelVector m n) u)
      (extend (ModelVector m n) v) (extend (ModelVector m n) w) q =
      (factorInner₁ m n q v w • u.1 - factorInner₁ m n q u w • v.1,
       factorInner₂ m n q v w • u.2 - factorInner₂ m n q u w • v.2) := by
  let := productRiemannianBundle m n
  obtain ⟨s₁, hs₁, hu⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) u
  obtain ⟨s₂, hs₂, hv⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) v
  obtain ⟨s₃, hs₃, hw⟩ := exists_contMDiffOn_extend (model m n) (ModelVector m n) (k := ∞) w
  obtain ⟨U, hUs, hU, hqU⟩ := _root_.mem_nhds_iff.mp (inter_mem hs₁ (inter_mem hs₂ hs₃))
  have hcu := hu.mono (fun p hp => (hUs hp).1)
  have hcv := hv.mono (fun p hp => (hUs hp).2.1)
  have hcw := hw.mono (fun p hp => (hUs hp).2.2)
  apply Prod.ext
  · apply SphereInducedMetric.inclusionDerivative_injective m q.1
    have h := gauss₁_on m n hU hcu hcv hcw hqU
    simp only [extend_apply_self, inclusionDerivative₁_apply] at h
    convert! h using 1
    exact ((SphereInducedMetric.inclusionDerivative m q.1).map_sub _ _).trans
      (congrArg₂ (fun a b : Ambient m => a - b)
        ((SphereInducedMetric.inclusionDerivative m q.1).map_smul _ _)
        ((SphereInducedMetric.inclusionDerivative m q.1).map_smul _ _))
  · apply SphereInducedMetric.inclusionDerivative_injective n q.2
    have h := gauss₂_on m n hU hcu hcv hcw hqU
    simp only [extend_apply_self, inclusionDerivative₂_apply] at h
    convert! h using 1
    exact ((SphereInducedMetric.inclusionDerivative n q.2).map_sub _ _).trans
      (congrArg₂ (fun a b : Ambient n => a - b)
        ((SphereInducedMetric.inclusionDerivative n q.2).map_smul _ _)
        ((SphereInducedMetric.inclusionDerivative n q.2).map_smul _ _))
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def roundCurvatureMap (c : ℝ) (dual : E →ₗ[ℝ] ℝ) (u : E) : E →ₗ[ℝ] E :=
  c • LinearMap.id - dual.smulRight u

theorem trace_roundCurvatureMap [FinDim ℝ E]
    (c : ℝ) (dual : E →ₗ[ℝ] ℝ) (u : E) :
    LinearMap.trace ℝ E (roundCurvatureMap c dual u) =
      (finRank ℝ E : ℝ) * c - dual u := by
  simp [roundCurvatureMap, LinearMap.trace_id, mul_comm]

set_option maxHeartbeats 1600000 in
theorem ricci_product_formula (m n : ℕ) (q : Base m n)
    (u v : Tan (model m n) q) :
    letI := productRiemannianBundle m n
    S_mo_473763.ricci (model m n) q u v =
      ((m : ℝ) - 1) * SphereInducedMetric.metricInner m q.1 u.1 v.1 +
      ((n : ℝ) - 1) * SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
  let := productRiemannianBundle m n
  let := productRiemannianBundle_smooth m n
  let : FinDim ℝ (Tan (𝓡 m) q.1) :=
    inferInstanceAs (FinDim ℝ (SphereInducedMetric.ModelVector m))
  let : FinDim ℝ (Tan (𝓡 n) q.2) :=
    inferInstanceAs (FinDim ℝ (SphereInducedMetric.ModelVector n))
  have dim₁ : finRank ℝ (Tan (𝓡 m) q.1) = m := by
    change finRank ℝ (SphereInducedMetric.ModelVector m) = m
    simp
  have dim₂ : finRank ℝ (Tan (𝓡 n) q.2) = n := by
    change finRank ℝ (SphereInducedMetric.ModelVector n) = n
    simp
  let B₁ := SphereInducedMetric.metricInner m q.1
  let B₂ := SphereInducedMetric.metricInner n q.2
  have sym₁ (a b : Tan (𝓡 m) q.1) : B₁ a b = B₁ b a := by
    simp only [B₁, SphereInducedMetric.metricInner_apply]
    exact real_inner_comm _ _
  have sym₂ (a b : Tan (𝓡 n) q.2) : B₂ a b = B₂ b a := by
    simp only [B₂, SphereInducedMetric.metricInner_apply]
    exact real_inner_comm _ _
  let L₁ : Tan (𝓡 m) q.1 →ₗ[ℝ] Tan (𝓡 m) q.1 :=
    roundCurvatureMap (B₁ u.1 v.1) (B₁ v.1).toLinearMap u.1
  let L₂ : Tan (𝓡 n) q.2 →ₗ[ℝ] Tan (𝓡 n) q.2 :=
    roundCurvatureMap (B₂ u.2 v.2) (B₂ v.2).toLinearMap u.2
  have hEnd : S_mo_473763.ricciEndomorphism (model m n) q u v =
      LinearMap.prodMap L₁ L₂ := by
    apply LinearMap.ext
    intro w
    change S_mo_473763.curvature (model m n) (extend (ModelVector m n) w)
      (extend (ModelVector m n) u) (extend (ModelVector m n) v) q = _
    refine (curvature_extend_eq_round_product m n q w u v).trans ?_
    simp only [factorInner₁_eq_round, factorInner₂_eq_round]
    change (B₁ u.1 v.1 • w.1 - B₁ w.1 v.1 • u.1, B₂ u.2 v.2 • w.2 - B₂ w.2 v.2 • u.2) =
      (B₁ u.1 v.1 • w.1 - B₁ v.1 w.1 • u.1, B₂ u.2 v.2 • w.2 - B₂ v.2 w.2 • u.2)
    rw [sym₁ v.1 w.1, sym₂ v.2 w.2]
  have h₁ : LinearMap.trace ℝ (Tan (𝓡 m) q.1) L₁ =
      ((m : ℝ) - 1) * SphereInducedMetric.metricInner m q.1 u.1 v.1 := by
    refine (trace_roundCurvatureMap (B₁ u.1 v.1) (B₁ v.1).toLinearMap u.1).trans ?_
    change (finRank ℝ (Tan (𝓡 m) q.1) : ℝ) * B₁ u.1 v.1 - B₁ v.1 u.1 =
      ((m : ℝ) - 1) * B₁ u.1 v.1
    rw [dim₁, sym₁ v.1 u.1]
    ring
  have h₂ : LinearMap.trace ℝ (Tan (𝓡 n) q.2) L₂ =
      ((n : ℝ) - 1) * SphereInducedMetric.metricInner n q.2 u.2 v.2 := by
    refine (trace_roundCurvatureMap (B₂ u.2 v.2) (B₂ v.2).toLinearMap u.2).trans ?_
    change (finRank ℝ (Tan (𝓡 n) q.2) : ℝ) * B₂ u.2 v.2 - B₂ v.2 u.2 =
      ((n : ℝ) - 1) * B₂ u.2 v.2
    rw [dim₂, sym₂ v.2 u.2]
    ring
  exact (S_mo_473763.ricci_eq_trace (model m n) q u v).trans
    ((congrArg (fun L : Tan (model m n) q →ₗ[ℝ] Tan (model m n) q =>
      LinearMap.trace ℝ (Tan (model m n) q) L) hEnd).trans
      ((LinearMap.trace_prodMap' L₁ L₂).trans
        (congrArg₂ (fun a b : ℝ => a + b) h₁ h₂)))

theorem ricci_sphere_two_circle (q : Base 2 1) (u v : Tan (model 2 1) q) :
    letI := productRiemannianBundle 2 1
    S_mo_473763.ricci (model 2 1) q u v = SphereInducedMetric.metricInner 2 q.1 u.1 v.1 := by
  have h := ricci_product_formula 2 1 q u v
  norm_num at h
  exact h
theorem hamiltonian_sphere_two_circle (z : S_mo_473763.Cotangent (model 2 1) (Base 2 1)) :
    letI := productRiemannianBundle 2 1
    S_mo_473763.hamiltonian (model 2 1) z =
      factorInner₁ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z) /
      (factorInner₁ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z) +
       factorInner₂ 2 1 z.1 (sharp 2 1 z) (sharp 2 1 z)) := by
  let := productRiemannianBundle 2 1
  change S_mo_473763.ricci (model 2 1) z.1 (sharp 2 1 z) (sharp 2 1 z) /
    inner ℝ (sharp 2 1 z) (sharp 2 1 z) = _
  rw [ricci_sphere_two_circle, product_inner_eq, metricInner_eq_sum]
  simp only [factorInner₁_eq_round, factorInner₂_eq_round]
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Set ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.SpherePairFlow
variable {E F : Type*} [NormedAdd E] [InnerProductSpace ℝ E]
  [NormedAdd F] [InnerProductSpace ℝ F]
abbrev State (E F : Type*) := (E × E) × (F × F)
def speedSq (v : E) : ℝ := ⟪v, v⟫
def energy (v : E) (w : F) : ℝ := speedSq v + speedSq w
def hamiltonian (v : E) (w : F) : ℝ := speedSq v / energy v w
def coefficient₁ (v : E) (w : F) : ℝ := 2 * speedSq w / (energy v w) ^ 2
def coefficient₂ (v : E) (w : F) : ℝ := -2 * speedSq v / (energy v w) ^ 2
def field (z : State E F) : State E F :=
  ((coefficient₁ z.1.2 z.2.2 • z.1.2,
    (-(coefficient₁ z.1.2 z.2.2 * speedSq z.1.2)) • z.1.1),
   (coefficient₂ z.1.2 z.2.2 • z.2.2,
    (-(coefficient₂ z.1.2 z.2.2 * speedSq z.2.2)) • z.2.1))
def sphereCurve (a : ℝ) (q v : E) (t : ℝ) : E × E :=
  (ProductHamiltonianODE.position a ‖v‖ q v t, ProductHamiltonianODE.velocity a ‖v‖ q v t)
def curve (z : State E F) (t : ℝ) : State E F :=
  (sphereCurve (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 t,
   sphereCurve (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 t)
@[simp] theorem sphereCurve_zero (a : ℝ) (q v : E) : sphereCurve a q v 0 = (q, v) := by
  simp [sphereCurve]
@[simp] theorem curve_zero (z : State E F) : curve z 0 = z := by simp [curve]
theorem energy_pos {v : E} {w : F} (h : v ≠ 0 ∨ w ≠ 0) : 0 < energy v w := by
  simp only [energy, speedSq, real_inner_self_eq_norm_sq]
  rcases h with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg ‖w‖)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg ‖v‖) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
theorem hasDerivAt_sphereCurve (a : ℝ) (q v : E) (t : ℝ) :
    HasDerivAt (sphereCurve a q v)
      (a • (sphereCurve a q v t).2, (-(a * speedSq v)) • (sphereCurve a q v t).1) t := by
  by_cases hv : v = 0
  · subst v
    have he : sphereCurve a q 0 = fun _ => ((q, 0) : E × E) := by
      funext s
      simp [sphereCurve, ProductHamiltonianODE.position, ProductHamiltonianODE.velocity]
    rw [he]
    convert! (hasDerivAt_const t ((q, 0) : E × E)) using 1 <;> simp [speedSq]
  · have hr := norm_ne_zero_iff.mpr hv
    have h := (ProductHamiltonianODE.hasDerivAt_position a ‖v‖ q v hr t).prodMk
      (ProductHamiltonianODE.hasDerivAt_velocity a ‖v‖ q v hr t)
    convert! h using 1 <;> simp only [sphereCurve, speedSq, real_inner_self_eq_norm_sq]
theorem sphereCurve_constraints (a : ℝ) (q v : E)
    (hqq : ⟪q, q⟫ = 1) (hqv : ⟪q, v⟫ = 0) (t : ℝ) :
    ⟪(sphereCurve a q v t).1, (sphereCurve a q v t).1⟫ = 1 ∧
    ⟪(sphereCurve a q v t).1, (sphereCurve a q v t).2⟫ = 0 ∧
    speedSq (sphereCurve a q v t).2 = speedSq v := by
  by_cases hv : v = 0
  · subst v
    simpa [sphereCurve, ProductHamiltonianODE.position, ProductHamiltonianODE.velocity, speedSq] using hqq
  · have hr := norm_ne_zero_iff.mpr hv
    exact ⟨ProductHamiltonianODE.position_inner_self a ‖v‖ q v hr hqq hqv
      (real_inner_self_eq_norm_sq v) t,
      ProductHamiltonianODE.position_inner_velocity a ‖v‖ q v hr hqq hqv
        (real_inner_self_eq_norm_sq v) t,
      (ProductHamiltonianODE.velocity_inner_self a ‖v‖ q v hqq hqv
        (real_inner_self_eq_norm_sq v) t).trans (real_inner_self_eq_norm_sq v).symm⟩
def constraints (z : State E F) : Prop :=
  ⟪z.1.1, z.1.1⟫ = 1 ∧ ⟪z.1.1, z.1.2⟫ = 0 ∧
  ⟪z.2.1, z.2.1⟫ = 1 ∧ ⟪z.2.1, z.2.2⟫ = 0
theorem curve_constraints {z : State E F} (hz : constraints z) (t : ℝ) : constraints (curve z t) := by
  have h₁ := sphereCurve_constraints (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 hz.1 hz.2.1 t
  have h₂ := sphereCurve_constraints (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 t
  exact ⟨h₁.1, h₁.2.1, h₂.1, h₂.2.1⟩
theorem curve_speeds {z : State E F} (hz : constraints z) (t : ℝ) :
    speedSq (curve z t).1.2 = speedSq z.1.2 ∧ speedSq (curve z t).2.2 = speedSq z.2.2 := by
  exact ⟨(sphereCurve_constraints _ z.1.1 z.1.2 hz.1 hz.2.1 t).2.2,
    (sphereCurve_constraints _ z.2.1 z.2.2 hz.2.2.1 hz.2.2.2 t).2.2⟩
theorem curve_energy {z : State E F} (hz : constraints z) (t : ℝ) :
    energy (curve z t).1.2 (curve z t).2.2 = energy z.1.2 z.2.2 := by
  simp only [energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
theorem isIntegralCurve_curve {z : State E F} (hz : constraints z) :
    IsIntegralCurve (curve z) (fun _ => field) := by
  intro t
  have h := (hasDerivAt_sphereCurve (coefficient₁ z.1.2 z.2.2) z.1.1 z.1.2 t).prodMk
    (hasDerivAt_sphereCurve (coefficient₂ z.1.2 z.2.2) z.2.1 z.2.2 t)
  have h₁ : coefficient₁ (curve z t).1.2 (curve z t).2.2 = coefficient₁ z.1.2 z.2.2 := by
    simp only [coefficient₁, energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
  have h₂ : coefficient₂ (curve z t).1.2 (curve z t).2.2 = coefficient₂ z.1.2 z.2.2 := by
    simp only [coefficient₂, energy, (curve_speeds hz t).1, (curve_speeds hz t).2]
  convert! h using 1
  change field (curve z t) = _
  simp only [field, h₁, h₂, (curve_speeds hz t).1, (curve_speeds hz t).2]
  rfl
theorem hasDerivAt_hamiltonian {v : ℝ → E} {w : ℝ → F} {v' : E} {w' : F} {t : ℝ}
    (hv : HasDerivAt v v' t) (hw : HasDerivAt w w' t)
    (hE : energy (v t) (w t) ≠ 0) :
    HasDerivAt (fun s => hamiltonian (v s) (w s))
      (coefficient₁ (v t) (w t) * ⟪v t, v'⟫ + coefficient₂ (v t) (w t) * ⟪w t, w'⟫) t := by
  have hA := hv.inner ℝ hv
  have hB := hw.inner ℝ hw
  have h := hA.div (hA.add hB) hE
  convert! h using 1
  dsimp [coefficient₁, coefficient₂, energy, speedSq]
  rw [real_inner_comm v' (v t), real_inner_comm w' (w t)]
  field_simp [hE]
  ring
theorem hamiltonian_pairing (z dz : State E F)
    (h₁ : ⟪z.1.1, dz.1.1⟫ = 0) (h₂ : ⟪z.2.1, dz.2.1⟫ = 0) :
    ⟪(field z).1.1, dz.1.2⟫ - ⟪(field z).1.2, dz.1.1⟫ +
      (⟪(field z).2.1, dz.2.2⟫ - ⟪(field z).2.2, dz.2.1⟫) =
      coefficient₁ z.1.2 z.2.2 * ⟪z.1.2, dz.1.2⟫ +
      coefficient₂ z.1.2 z.2.2 * ⟪z.2.2, dz.2.2⟫ := by
  simp [field, inner_smul_left, h₁, h₂]
theorem hasDerivAt_energy_zero {γ : ℝ → State E F} {t : ℝ}
    (hγ : HasDerivAt γ (field (γ t)) t) (htangent : constraints (γ t)) :
    HasDerivAt (fun s => energy (γ s).1.2 (γ s).2.2) 0 t := by
  have hv := hγ.hasFDerivAt.fst.snd.hasDerivAt
  have hw := hγ.hasFDerivAt.snd.snd.hasDerivAt
  have h := (hv.inner ℝ hv).add (hw.inner ℝ hw)
  have h₁ : ⟪(γ t).1.2, (γ t).1.1⟫ = 0 := by rw [real_inner_comm]; exact htangent.2.1
  have h₂ : ⟪(γ t).2.2, (γ t).2.1⟫ = 0 := by rw [real_inner_comm]; exact htangent.2.2.2
  convert! h using 1 <;> simp [field, energy, speedSq, inner_smul_left, inner_smul_right,
    htangent.2.1, htangent.2.2.2, h₁, h₂]
end OMA.SpherePairFlow
end
end
section
noncomputable section
open Bundle Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem original_hamiltonian_eq_ambient (z : Cotangent (model 2 1) (Base 2 1)) :
    letI := productRiemannianBundle 2 1
    hamiltonian (model 2 1) z = SpherePairFlow.hamiltonian (momentum₁ 2 1 z) (momentum₂ 2 1 z) := by
  letI := productRiemannianBundle 2 1
  rw [hamiltonian_sphere_two_circle]
  rfl
theorem momentum_energy_pos (m n : ℕ) (z : Cotangent (model m n) (Base m n))
    (hz : z.2 ≠ 0) : 0 < SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
  have h := metricInner_pos m n z.1 (sharp m n z) ((sharp_ne_zero_iff m n z).mpr hz)
  exact h
theorem embedding_chart_differentiableAt (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target) :
    DiffAt ℝ (cotangentEmbedding m n ∘
      (extChartAt (cotangentModel (model m n)) a).symm) x := by
  exact (((cotangentEmbedding_contMDiff m n _).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp x
    ((contMDiffOn_extChartAt_symm (I := cotangentModel (model m n)) (n := 1) a).contMDiffAt
      (extChartAt_target_mem_nhds' hx))).mdifferentiableAt one_ne_zero |>.differentiableAt
theorem embedding_chart_position_derivatives_tangent (m n : ℕ)
    (a : Cotangent (model m n) (Base m n)) {x : Phase (ModelVector m n)}
    (hx : x ∈ (extChartAt (cotangentModel (model m n)) a).target)
    (v : Phase (ModelVector m n)) :
    let J := cotangentEmbedding m n ∘ (extChartAt (cotangentModel (model m n)) a).symm
    ⟪(J x).1.1, (fderiv ℝ J x v).1.1⟫ = 0 ∧
      ⟪(J x).2.1, (fderiv ℝ J x v).2.1⟫ = 0 := by
  let J := cotangentEmbedding m n ∘ (extChartAt (cotangentModel (model m n)) a).symm
  have hJ := embedding_chart_differentiableAt m n a hx
  have h₁ : (fun y => ⟪(J y).1.1, (J y).1.1⟫) = fun _ => (1 : ℝ) := by
    funext y
    have h := (cotangentEmbedding_constraints m n
      ((extChartAt (cotangentModel (model m n)) a).symm y)).1
    rw [real_inner_self_eq_norm_sq]
    change ‖(cotangentEmbedding m n ((extChartAt (cotangentModel (model m n)) a).symm y)).1.1‖ ^ 2 = 1
    rw [h, one_pow]
  have h₂ : (fun y => ⟪(J y).2.1, (J y).2.1⟫) = fun _ => (1 : ℝ) := by
    funext y
    have h := (cotangentEmbedding_constraints m n
      ((extChartAt (cotangentModel (model m n)) a).symm y)).2.2.1
    rw [real_inner_self_eq_norm_sq]
    change ‖(cotangentEmbedding m n ((extChartAt (cotangentModel (model m n)) a).symm y)).2.1‖ ^ 2 = 1
    rw [h, one_pow]
  have hd₁ := hJ.hasFDerivAt.fst.fst.inner ℝ hJ.hasFDerivAt.fst.fst
  have hd₂ := hJ.hasFDerivAt.snd.fst.inner ℝ hJ.hasFDerivAt.snd.fst
  change HasFDeriv (fun y => ⟪(J y).1.1, (J y).1.1⟫) _ x at hd₁
  change HasFDeriv (fun y => ⟪(J y).2.1, (J y).2.1⟫) _ x at hd₂
  rw [h₁] at hd₁
  rw [h₂] at hd₂
  have he₁ := congrArg (fun L : Phase (ModelVector m n) →L[ℝ] ℝ => L v)
    (hd₁.unique (hasFDerivAt_const (1 : ℝ) x))
  have he₂ := congrArg (fun L : Phase (ModelVector m n) →L[ℝ] ℝ => L v)
    (hd₂.unique (hasFDerivAt_const (1 : ℝ) x))
  change ⟪(J x).1.1, (fderiv ℝ J x v).1.1⟫ + ⟪(fderiv ℝ J x v).1.1, (J x).1.1⟫ = 0 at he₁
  change ⟪(J x).2.1, (fderiv ℝ J x v).2.1⟫ + ⟪(fderiv ℝ J x v).2.1, (J x).2.1⟫ = 0 at he₂
  rw [real_inner_comm (J x).1.1 (fderiv ℝ J x v).1.1] at he₁
  rw [real_inner_comm (J x).2.1 (fderiv ℝ J x v).2.1] at he₂
  constructor <;> linarith
theorem original_chart_hamiltonian_derivative
    (a : Cotangent (model 2 1) (Base 2 1)) {x : Phase (ModelVector 2 1)}
    (hx : x ∈ (extChartAt (cotangentModel (model 2 1)) a).target)
    (hz : ((extChartAt (cotangentModel (model 2 1)) a).symm x).2 ≠ 0)
    (v : Phase (ModelVector 2 1)) :
    letI := productRiemannianBundle 2 1
    let J := cotangentEmbedding 2 1 ∘ (extChartAt (cotangentModel (model 2 1)) a).symm
    fderiv ℝ (hamiltonian (model 2 1) ∘ (extChartAt (cotangentModel (model 2 1)) a).symm) x v =
      SpherePairFlow.coefficient₁ (J x).1.2 (J x).2.2 * ⟪(J x).1.2, (fderiv ℝ J x v).1.2⟫ +
      SpherePairFlow.coefficient₂ (J x).1.2 (J x).2.2 * ⟪(J x).2.2, (fderiv ℝ J x v).2.2⟫ := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  let c := extChartAt (cotangentModel (model 2 1)) a
  let J := cotangentEmbedding 2 1 ∘ c.symm
  have hJ := embedding_chart_differentiableAt 2 1 a hx
  have hη : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    convert! (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const v) using 1 <;> simp
  have hline : HasDerivAt (fun t : ℝ => J (x + t • v)) (fderiv ℝ J x v) 0 := by
    convert! hJ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη (by simp) using 1
  have hE : SpherePairFlow.energy (J x).1.2 (J x).2.2 ≠ 0 :=
    ne_of_gt (momentum_energy_pos 2 1 (c.symm x) hz)
  have hconcrete := SpherePairFlow.hasDerivAt_hamiltonian hline.fst.snd hline.snd.snd
    (show SpherePairFlow.energy (J (x + (0 : ℝ) • v)).1.2
      (J (x + (0 : ℝ) • v)).2.2 ≠ 0 by simpa using hE)
  simp only [zero_smul, add_zero] at hconcrete
  have hp : x.2 ≠ 0 := (CotangentChartAudit.cotangent_extChartAt_symm_ne_zero_iff
    (model 2 1) a x hx).mp hz
  have hH := (CotangentChartAudit.contDiffAt_chartHamiltonian (model 2 1) a hx hp).differentiableAt
    (by simp)
  have horiginal := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hη (by simp)
  have heq : ((hamiltonian (model 2 1) ∘ c.symm) ∘ (fun t : ℝ => x + t • v)) =
      (fun t => SpherePairFlow.hamiltonian (J (x + t • v)).1.2 (J (x + t • v)).2.2) := by
    funext t
    exact original_hamiltonian_eq_ambient (c.symm (x + t • v))
  rw [heq] at horiginal
  exact horiginal.unique hconcrete
theorem obeysHamiltonianEquation_of_ambient_field
    (X : Vector (cotangentModel (model 2 1)) (Cotangent (model 2 1) (Base 2 1)))
    (hfield : ∀ z : Cotangent (model 2 1) (Base 2 1), z.2 ≠ 0 →
      mvfderiv (cotangentModel (model 2 1)) (cotangentEmbedding 2 1) z (X z) =
        SpherePairFlow.field (cotangentEmbedding 2 1 z)) :
    letI := productRiemannianBundle 2 1
    obeysHamiltonianEquation (model 2 1) X := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  intro a z hz hsrc
  let c := extChartAt (cotangentModel (model 2 1)) a
  have hx : c z ∈ c.target := c.map_source hsrc
  have hp : (c z).2 ≠ 0 :=
    mt (CotangentChartAudit.cotangent_extChartAt_snd_eq_zero_iff
      (model 2 1) a z hsrc).mp hz
  have hH := (CotangentChartAudit.contDiffAt_chartHamiltonian (model 2 1) a hx hp).differentiableAt
    (by simp)
  apply hH.hasFDerivAt.congr_fderiv
  apply clExt
  intro v
  let J := cotangentEmbedding 2 1 ∘ c.symm
  have hcan := cotangentEmbedding_omega_in_chart 2 1 a hx
    (mfderiv (cotangentModel (model 2 1)) 𝓘(ℝ, Phase (ModelVector 2 1)) c z (X z)) v
  have hpush := CanonicalImmersion.fderiv_inverse_chart_apply
    (cotangentModel (model 2 1)) a z hsrc
    ((cotangentEmbedding_contMDiff 2 1 z).mdifferentiableAt (by simp)) (X z)
  have hfield' : fderiv ℝ J (c z)
      (mfderiv (cotangentModel (model 2 1)) 𝓘(ℝ, Phase (ModelVector 2 1)) c z (X z)) =
      SpherePairFlow.field (cotangentEmbedding 2 1 z) := hpush.trans (hfield z hz)
  rw [hfield'] at hcan
  have htan := embedding_chart_position_derivatives_tangent 2 1 a hx v
  have hpai := SpherePairFlow.hamiltonian_pairing (J (c z)) (fderiv ℝ J (c z) v) htan.1 htan.2
  have hz' : (c.symm (c z)).2 ≠ 0 := by
    have transport (w : Cotangent (model 2 1) (Base 2 1)) (heq : w = z) : w.2 ≠ 0 := by
      subst w
      exact hz
    exact transport _ (c.left_inv hsrc)
  have hder := original_chart_hamiltonian_derivative a hx
    hz' v
  dsimp only at hder
  change fderiv ℝ (hamiltonian (model 2 1) ∘ c.symm) (c z) v =
    SpherePairFlow.coefficient₁ (J (c z)).1.2 (J (c z)).2.2 *
      ⟪(J (c z)).1.2, (fderiv ℝ J (c z) v).1.2⟫ +
    SpherePairFlow.coefficient₂ (J (c z)).1.2 (J (c z)).2.2 *
      ⟪(J (c z)).2.2, (fderiv ℝ J (c z) v).2.2⟫ at hder
  have hJz : J (c z) = cotangentEmbedding 2 1 z := by
    simp only [J, compApply, c.left_inv hsrc]
  rw [hJz] at hpai hder
  change _ = omega _ v
  rw [hder]
  change ambientOmega 2 1 (SpherePairFlow.field (cotangentEmbedding 2 1 z))
    (fderiv ℝ J (c z) v) = _ at hcan
  unfold ambientOmega at hcan
  linarith
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
abbrev LowerDomain (m n : ℕ) := Base m n × (Ambient m × Ambient n)
abbrev lowerModel (m n : ℕ) := (model m n).prod 𝓘(ℝ, Ambient m × Ambient n)
def lowerCovector (m n : ℕ) (q : Base m n) (v : Ambient m) (w : Ambient n) :
    Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q :=
  (innerSL ℝ v).comp (inclusionDerivative₁ m n q) +
  (innerSL ℝ w).comp (inclusionDerivative₂ m n q)
def lower (m n : ℕ) (z : LowerDomain m n) : S_mo_473763.Cotangent (model m n) (Base m n) :=
  ⟨z.1, lowerCovector m n z.1 z.2.1 z.2.2⟩
theorem lowerCovector_coordinates (m n : ℕ) (q p : Base m n) (v : Ambient m) (w : Ambient n) :
    inCoordinates (ModelVector m n) (Tan (model m n))
      ℝ (Bundle.Trivial (Base m n) ℝ) q p q p (lowerCovector m n p v w) =
      (innerSL ℝ v).comp (derivativeCoordinates₁ m n q p) +
      (innerSL ℝ w).comp (derivativeCoordinates₂ m n q p) := by
  apply clExt
  intro u
  simp [inCoordinates, lowerCovector, derivativeCoordinates₁_apply, derivativeCoordinates₂_apply]
theorem lowerCoordinates_contMDiffAt (m n : ℕ) (z : LowerDomain m n) :
    ContMDiffAt (lowerModel m n) 𝓘(ℝ, ModelVector m n →L[ℝ] ℝ) ∞
      (fun p => (innerSL ℝ p.2.1).comp (derivativeCoordinates₁ m n z.1 p.1) +
        (innerSL ℝ p.2.2).comp (derivativeCoordinates₂ m n z.1 p.1)) z := by
  have hbase : ContMDiffAt (lowerModel m n) (model m n) ∞ (fun p : LowerDomain m n => p.1) z :=
    contMDiffAt_fst
  have hmom : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient m × Ambient n) ∞
      (fun p : LowerDomain m n => p.2) z := contMDiffAt_snd
  have hv : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient m) ∞ (fun p : LowerDomain m n => p.2.1) z :=
    (ContinuousLinearMap.fst ℝ (Ambient m) (Ambient n)).contMDiffAt.comp z hmom
  have hw : ContMDiffAt (lowerModel m n) 𝓘(ℝ, Ambient n) ∞ (fun p : LowerDomain m n => p.2.2) z :=
    (ContinuousLinearMap.snd ℝ (Ambient m) (Ambient n)).contMDiffAt.comp z hmom
  let B₁ : Ambient m →L[ℝ] Ambient m →L[ℝ] ℝ := innerSL ℝ
  let B₂ : Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ := innerSL ℝ
  exact ((B₁.contMDiffAt.comp z hv).clm_comp ((derivativeCoordinates₁_smooth m n z.1).comp z hbase)).add
    ((B₂.contMDiffAt.comp z hw).clm_comp ((derivativeCoordinates₂_smooth m n z.1).comp z hbase))
theorem lower_contMDiff (m n : ℕ) :
    ContMDiff (lowerModel m n) (S_mo_473763.cotangentModel (model m n)) ∞ (lower m n) := by
  intro z
  change ContMDiffAt (lowerModel m n) (S_mo_473763.cotangentModel (model m n)) ∞
    (fun p : LowerDomain m n => (⟨p.1, lowerCovector m n p.1 p.2.1 p.2.2⟩ :
      S_mo_473763.Cotangent (model m n) (Base m n))) z
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_fst, ?_⟩
  apply (lowerCoordinates_contMDiffAt m n z).congr_of_eventuallyEq
  filter_upwards [] with p
  exact lowerCovector_coordinates m n z.1 p.1 p.2.1 p.2.2
theorem lower_momenta (m n : ℕ) (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    lower m n (z.1, (momentum₁ m n z, momentum₂ m n z)) = z := by
  cases z with
  | mk q p =>
    have hp : lowerCovector m n q (momentum₁ m n ⟨q, p⟩) (momentum₂ m n ⟨q, p⟩) = p := by
      apply clExt
      intro v
      exact (covector_eq_ambient_pairing m n ⟨q, p⟩ v).symm
    exact congrArg (fun a : Tan (model m n) q →L[ℝ] Bundle.Trivial (Base m n) ℝ q =>
      (⟨q, a⟩ : S_mo_473763.Cotangent (model m n) (Base m n))) hp
theorem cotangentEmbedding_lower_of_tangent (m n : ℕ) (q : Base m n)
    (v : Ambient m) (w : Ambient n)
    (hv : ⟪(q.1 : Ambient m), v⟫ = 0) (hw : ⟪(q.2 : Ambient n), w⟫ = 0) :
    cotangentEmbedding m n (lower m n (q, (v, w))) = (((q.1 : Ambient m), v), ((q.2 : Ambient n), w)) := by
  let := productRiemannianBundle m n
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hv' : v ∈ (SphereInducedMetric.inclusionDerivative m q.1).range := by
    change v ∈ (mvfderiv (𝓡 m) Subtype.val q.1).range
    rw [range_mvfderiv_subtypeVal (n := m) q.1]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
  have hw' : w ∈ (SphereInducedMetric.inclusionDerivative n q.2).range := by
    change w ∈ (mvfderiv (𝓡 n) Subtype.val q.2).range
    rw [range_mvfderiv_subtypeVal (n := n) q.2]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw
  obtain ⟨u₁, hu₁⟩ := hv'
  obtain ⟨u₂, hu₂⟩ := hw'
  let u : Tan (model m n) q := (u₁, u₂)
  have h₁ : inclusionDerivative₁ m n q u = v := by
    convert! (inclusionDerivative₁_apply m n q u).trans hu₁ using 1
  have h₂ : inclusionDerivative₂ m n q u = w := by
    convert! (inclusionDerivative₂_apply m n q u).trans hu₂ using 1
  have hsharp : sharp m n (lower m n (q, (v, w))) = u := by
    apply ext_inner_right ℝ
    intro a
    change Tan (model m n) q at a
    have hp : metricInner m n q u a = lowerCovector m n q v w a := by
      rw [metricInner_apply, h₁, h₂]
      rfl
    exact (sharp_inner m n (lower m n (q, (v, w))) a).trans
      ((product_inner_eq m n q u a).trans hp).symm
  change (((q.1 : Ambient m), inclusionDerivative₁ m n q (sharp m n (lower m n (q, (v, w))))),
    ((q.2 : Ambient n), inclusionDerivative₂ m n q (sharp m n (lower m n (q, (v, w)))))) = _
  rw [hsharp, h₁, h₂]
theorem cotangentEmbedding_injective (m n : ℕ) : Function.Injective (cotangentEmbedding m n) := by
  intro z w h
  have hq : z.1 = w.1 := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p : AmbientPhase m n => p.1.1) h
    · apply Subtype.ext
      exact congrArg (fun p : AmbientPhase m n => p.2.1) h
  have hv : momentum₁ m n z = momentum₁ m n w := congrArg (fun p : AmbientPhase m n => p.1.2) h
  have hw : momentum₂ m n z = momentum₂ m n w := congrArg (fun p : AmbientPhase m n => p.2.2) h
  calc
    z = lower m n (z.1, (momentum₁ m n z, momentum₂ m n z)) := (lower_momenta m n z).symm
    _ = lower m n (w.1, (momentum₁ m n w, momentum₂ m n w)) := by rw [hq, hv, hw]
    _ = w := lower_momenta m n w
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap VectorField Filter
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
theorem cotangentEmbedding_flowConstraints (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    SpherePairFlow.constraints (cotangentEmbedding m n z) := by
  have h := cotangentEmbedding_constraints m n z
  refine ⟨?_, h.2.1, ?_, h.2.2.2⟩
  · rw [real_inner_self_eq_norm_sq, h.1]
    norm_num
  · rw [real_inner_self_eq_norm_sq, h.2.2.1]
    norm_num
theorem ambientCurve_contDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContDiff ℝ ∞ (SpherePairFlow.curve (cotangentEmbedding m n z)) := by
  unfold SpherePairFlow.curve SpherePairFlow.sphereCurve
    ProductHamiltonianODE.position ProductHamiltonianODE.velocity
  fun_prop
theorem curve_position₁_mem (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1 ∈ Sphere m := by
  have h := (SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t).1
  rw [real_inner_self_eq_norm_sq] at h
  have hn : ‖(SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1‖ = 1 := by
    nlinarith [norm_nonneg (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1]
  simpa only [Sphere, SphereInducedMetric.Sphere, Metric.mem_sphere, dist_zero_right] using hn
theorem curve_position₂_mem (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1 ∈ Sphere n := by
  have h := (SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t).2.2.1
  rw [real_inner_self_eq_norm_sq] at h
  have hn : ‖(SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1‖ = 1 := by
    nlinarith [norm_nonneg (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1]
  simpa only [Sphere, SphereInducedMetric.Sphere, Metric.mem_sphere, dist_zero_right] using hn
def firstPositionCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ → Sphere m :=
  Set.codRestrict (fun t => (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.1) (Sphere m)
    (curve_position₁_mem m n z)
def secondPositionCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ → Sphere n :=
  Set.codRestrict (fun t => (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.1) (Sphere n)
    (curve_position₂_mem m n z)
def baseCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) : Base m n :=
  (firstPositionCurve m n z t, secondPositionCurve m n z t)
def curveData (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) : LowerDomain m n :=
  (baseCurve m n z t, ((SpherePairFlow.curve (cotangentEmbedding m n z) t).1.2,
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.2))
def cotangentCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    S_mo_473763.Cotangent (model m n) (Base m n) := lower m n (curveData m n z t)
theorem baseCurve_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (model m n) ∞ (baseCurve m n z) := by
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (m + 1))
  let := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h := ambientCurve_contDiff m n z
  have h₁ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 m) ∞ (firstPositionCurve m n z) :=
    h.fst.fst.contMDiff.codRestrict_sphere (n := m) (curve_position₁_mem m n z)
  have h₂ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (secondPositionCurve m n z) :=
    h.snd.fst.contMDiff.codRestrict_sphere (n := n) (curve_position₂_mem m n z)
  exact h₁.prodMk h₂
theorem curveData_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (lowerModel m n) ∞ (curveData m n z) := by
  have h := ambientCurve_contDiff m n z
  exact (baseCurve_contMDiff m n z).prodMk
    (h.fst.snd.contMDiff.prodMk_space h.snd.snd.contMDiff)
theorem cotangentCurve_contMDiff (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    ContMDiff 𝓘(ℝ, ℝ) (S_mo_473763.cotangentModel (model m n)) ∞ (cotangentCurve m n z) :=
  (lower_contMDiff m n).comp (curveData_contMDiff m n z)
theorem cotangentEmbedding_cotangentCurve (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    cotangentEmbedding m n (cotangentCurve m n z t) = SpherePairFlow.curve (cotangentEmbedding m n z) t := by
  have h := SpherePairFlow.curve_constraints (cotangentEmbedding_flowConstraints m n z) t
  exact cotangentEmbedding_lower_of_tangent m n (baseCurve m n z t)
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).1.2
    (SpherePairFlow.curve (cotangentEmbedding m n z) t).2.2 h.2.1 h.2.2.2
theorem cotangentCurve_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : cotangentCurve m n z 0 = z := by
  apply cotangentEmbedding_injective m n
  rw [cotangentEmbedding_cotangentCurve, SpherePairFlow.curve_zero]
theorem cotangentCurve_energy (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (t : ℝ) :
    SpherePairFlow.energy (momentum₁ m n (cotangentCurve m n z t)) (momentum₂ m n (cotangentCurve m n z t)) =
      SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
  have h := congrArg (fun s : AmbientPhase m n => SpherePairFlow.energy s.1.2 s.2.2)
    (cotangentEmbedding_cotangentCurve m n z t)
  exact h.trans (SpherePairFlow.curve_energy (cotangentEmbedding_flowConstraints m n z) t)
theorem cotangentCurve_nonzero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) (t : ℝ) :
    (cotangentCurve m n z t).2 ≠ 0 := by
  have hpos : 0 < SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z) := by
    have h := metricInner_pos m n z.1 (sharp m n z) ((sharp_ne_zero_iff m n z).mpr hz)
    exact h
  intro ht
  have hs : sharp m n (cotangentCurve m n z t) = 0 := by
    by_contra hs
    exact (sharp_ne_zero_iff m n (cotangentCurve m n z t)).mp hs ht
  have he := cotangentCurve_energy m n z t
  have he0 : SpherePairFlow.energy (momentum₁ m n (cotangentCurve m n z t))
      (momentum₂ m n (cotangentCurve m n z t)) = 0 := by
    simp [momentum₁, momentum₂, hs, SpherePairFlow.energy, SpherePairFlow.speedSq]
  rw [he0] at he
  exact hpos.ne' he.symm
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped Manifold Topology ContDiff RealInnerProductSpace
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
def cotangentField (m n : ℕ) (z : Cotangent (model m n) (Base m n)) :
    Tan (cotangentModel (model m n)) z :=
  cotangentCurve_zero m n z ▸
    (mfderiv 𝓘(ℝ, ℝ) (cotangentModel (model m n)) (cotangentCurve m n z) 0 1)
theorem cotangentField_pushforward (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    mvfderiv (cotangentModel (model m n)) (cotangentEmbedding m n) z
      (cotangentField m n z) = SpherePairFlow.field (cotangentEmbedding m n z) := by
  have hcurve := (cotangentCurve_contMDiff m n z 0).mdifferentiableAt (by simp)
  have he := (cotangentEmbedding_contMDiff m n (cotangentCurve m n z 0)).mdifferentiableAt
    (by simp)
  have hd := CanonicalImmersion.deriv_comp_eq_mvfderiv
    (cotangentModel (model m n)) he hcurve
  have hfun : cotangentEmbedding m n ∘ cotangentCurve m n z =
      SpherePairFlow.curve (cotangentEmbedding m n z) :=
    funext (cotangentEmbedding_cotangentCurve m n z)
  rw [hfun] at hd
  have hODE := SpherePairFlow.isIntegralCurve_curve
    (cotangentEmbedding_flowConstraints m n z) 0
  have hvel : deriv (SpherePairFlow.curve (cotangentEmbedding m n z)) 0 =
      SpherePairFlow.field (cotangentEmbedding m n z) := by
    simpa only [SpherePairFlow.curve_zero] using hODE.deriv
  unfold cotangentField
  rw [CanonicalImmersion.mvfderiv_apply_transport]
  exact hd.symm.trans hvel
theorem isMIntegralCurve_cotangentCurve (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) :
    IsMIntegralCurve (I := cotangentModel (model m n))
      (cotangentCurve m n z) (cotangentField m n) := by
  apply CanonicalImmersion.isMIntegralCurve_of_injective_mvfderiv
    (cotangentModel (model m n))
    (e := cotangentEmbedding m n) (Y := SpherePairFlow.field)
    (fun t => (cotangentEmbedding_contMDiff m n (cotangentCurve m n z t)).mdifferentiableAt
      (by simp))
    (fun t => (cotangentCurve_contMDiff m n z t).mdifferentiableAt (by simp))
    (fun t => cotangentEmbedding_mvfderiv_injective m n (cotangentCurve m n z t))
    (fun t => cotangentField_pushforward m n (cotangentCurve m n z t))
  intro t
  have hfun : cotangentEmbedding m n ∘ cotangentCurve m n z =
      SpherePairFlow.curve (cotangentEmbedding m n z) :=
    funext (cotangentEmbedding_cotangentCurve m n z)
  rw [hfun, cotangentEmbedding_cotangentCurve]
  exact SpherePairFlow.isIntegralCurve_curve (cotangentEmbedding_flowConstraints m n z) t
theorem isTrajectoryOn_cotangentCurve (m n : ℕ)
    (z : Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    isTrajectoryOn (model m n) (cotangentField m n) (cotangentCurve m n z) univ := by
  intro t _
  exact ⟨cotangentCurve_nonzero m n z hz t,
    (isMIntegralCurve_cotangentCurve m n z).isMIntegralCurveAt t⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle FiberBundle Metric Set ContinuousLinearMap
open scoped Manifold ContDiff Bundle RealInnerProductSpace Topology
namespace OMA.ProductInducedMetric
def cotangentEnergy (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) : ℝ :=
  SpherePairFlow.energy (momentum₁ m n z) (momentum₂ m n z)
def cotangentEnergyLevel (m n : ℕ) (C : ℝ) :
    Set (S_mo_473763.Cotangent (model m n) (Base m n)) :=
  {z | cotangentEnergy m n z = C}
theorem cotangentEnergy_eq_norm_sq (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    cotangentEnergy m n z = ‖momentum₁ m n z‖ ^ 2 + ‖momentum₂ m n z‖ ^ 2 := by
  simp only [cotangentEnergy, SpherePairFlow.energy, SpherePairFlow.speedSq,
    real_inner_self_eq_norm_sq]
theorem cotangentEnergy_continuous (m n : ℕ) : Continuous (cotangentEnergy m n) := by
  have h₁ : Continuous (momentum₁ m n) :=
    continuous_iff_continuousAt.mpr (fun z => (momentum₁_contMDiffAt m n z).continuousAt)
  have h₂ : Continuous (momentum₂ m n) :=
    continuous_iff_continuousAt.mpr (fun z => (momentum₂_contMDiffAt m n z).continuousAt)
  exact (h₁.inner h₁).add (h₂.inner h₂)
theorem momenta_zero_iff_covector_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) :
    (momentum₁ m n z = 0 ∧ momentum₂ m n z = 0) ↔ z.2 = 0 := by
  classical
  constructor
  · rintro ⟨h₁, h₂⟩
    apply clExt
    intro v
    rw [covector_eq_ambient_pairing m n z v, h₁, h₂]
    simp only [inner_zero_left, add_zero, ContinuousLinearMap.zero_apply]
  · intro hz
    have hsharp : sharp m n z = 0 := by
      by_contra h
      exact ((sharp_ne_zero_iff m n z).mp h) hz
    constructor
    · simp only [momentum₁, hsharp, map_zero]
    · simp only [momentum₂, hsharp, map_zero]
theorem cotangentEnergy_eq_zero_of_covector_zero (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 = 0) :
    cotangentEnergy m n z = 0 := by
  obtain ⟨h₁, h₂⟩ := (momenta_zero_iff_covector_zero m n z).mpr hz
  simp only [cotangentEnergy_eq_norm_sq, h₁, h₂, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero]
theorem cotangentEnergy_pos (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    0 < cotangentEnergy m n z := by
  have hm : momentum₁ m n z ≠ 0 ∨ momentum₂ m n z ≠ 0 := by
    by_cases h₁ : momentum₁ m n z = 0
    · right
      intro h₂
      exact hz ((momenta_zero_iff_covector_zero m n z).mp ⟨h₁, h₂⟩)
    · exact Or.inl h₁
  exact SpherePairFlow.energy_pos hm
theorem cotangentEnergy_momentum_bounds (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) {C : ℝ}
    (hz : cotangentEnergy m n z = C) :
    ‖momentum₁ m n z‖ ≤ C + 1 ∧ ‖momentum₂ m n z‖ ≤ C + 1 := by
  rw [cotangentEnergy_eq_norm_sq] at hz
  constructor
  · nlinarith [norm_nonneg (momentum₁ m n z), sq_nonneg (‖momentum₁ m n z‖ - 1),
      sq_nonneg ‖momentum₂ m n z‖]
  · nlinarith [norm_nonneg (momentum₂ m n z), sq_nonneg (‖momentum₂ m n z‖ - 1),
      sq_nonneg ‖momentum₁ m n z‖]
theorem isCompact_cotangentEnergyLevel (m n : ℕ) (C : ℝ) :
    IsCompact (cotangentEnergyLevel m n C) := by
  let A : Set (LowerDomain m n) :=
    univ ×ˢ (closedBall (0 : Ambient m) (C + 1) ×ˢ closedBall (0 : Ambient n) (C + 1))
  have hA : IsCompact A :=
    isCompact_univ.prod ((isCompact_closedBall (0 : Ambient m) (C + 1)).prod
      (isCompact_closedBall (0 : Ambient n) (C + 1)))
  have hclosed : IsClosed (cotangentEnergyLevel m n C) :=
    isClosed_eq (cotangentEnergy_continuous m n) continuous_const
  apply (hA.image (lower_contMDiff m n).continuous).of_isClosed_subset hclosed
  intro z hz
  obtain ⟨h₁, h₂⟩ := cotangentEnergy_momentum_bounds m n z hz
  refine ⟨(z.1, (momentum₁ m n z, momentum₂ m n z)), ?_, lower_momenta m n z⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.mpr h₁, mem_closedBall_zero_iff.mpr h₂⟩
theorem cotangentEnergyLevel_subset_punctured (m n : ℕ) {C : ℝ} (hC : 0 < C) :
    cotangentEnergyLevel m n C ⊆
      {z : S_mo_473763.Cotangent (model m n) (Base m n) | z.2 ≠ 0} := by
  intro z hz hzero
  exact (ne_of_gt hC) (hz.symm.trans (cotangentEnergy_eq_zero_of_covector_zero m n z hzero))
theorem compact_energy_level_through (m n : ℕ)
    (z : S_mo_473763.Cotangent (model m n) (Base m n)) (hz : z.2 ≠ 0) :
    IsCompact (cotangentEnergyLevel m n (cotangentEnergy m n z)) ∧
      cotangentEnergyLevel m n (cotangentEnergy m n z) ⊆
        {w : S_mo_473763.Cotangent (model m n) (Base m n) | w.2 ≠ 0} ∧
      z ∈ cotangentEnergyLevel m n (cotangentEnergy m n z) :=
  ⟨isCompact_cotangentEnergyLevel m n _,
    cotangentEnergyLevel_subset_punctured m n (cotangentEnergy_pos m n z hz), rfl⟩
end OMA.ProductInducedMetric
end
end
section
noncomputable section
open Bundle Set Filter Function
open scoped Manifold Topology ContDiff
namespace OMA.ProductInducedMetric
open OMA.S_mo_473763
theorem cotangentField_obeysHamiltonianEquation :
    letI := productRiemannianBundle 2 1
    obeysHamiltonianEquation (model 2 1) (cotangentField 2 1) :=
  obeysHamiltonianEquation_of_ambient_field (cotangentField 2 1)
    (fun z _hz => cotangentField_pushforward 2 1 z)
theorem compactOrbits_cotangentField :
    compactOrbits (model 2 1) (cotangentField 2 1) := by
  letI := productRiemannianBundle 2 1
  letI := productRiemannianBundle_smooth 2 1
  letI : Hausdorff (Cotangent (model 2 1) (Base 2 1)) := BundleTopology.totalSpace_t2Space
  intro z hz
  obtain ⟨hcompact, hsubset, hzK⟩ := compact_energy_level_through 2 1 z hz
  refine ⟨cotangentEnergyLevel 2 1 (cotangentEnergy 2 1 z), hcompact, hsubset, hzK,
    ⟨cotangentCurve 2 1 z, cotangentCurve_zero 2 1 z, isTrajectoryOn_cotangentCurve 2 1 z hz⟩, ?_⟩
  intro γ J _hJo hJ hzero hγ0 hγ
  have hκ := isTrajectoryOn_cotangentCurve 2 1 z hz
  have heq : EqOn (cotangentCurve 2 1 z) γ J :=
    FlowContinuation.integralCurve_eqOn_of_preconnected hJ
      (fun t _ht =>
        (CotangentChartAudit.contMDiffAt_originalHamiltonianField (model 2 1)
          cotangentField_obeysHamiltonianEquation (cotangentCurve 2 1 z t)
          (hκ t (mem_univ t)).1).of_le (by simp))
      (fun t _ht => (hκ t (mem_univ t)).2)
      (fun t ht => (hγ t ht).2) hzero
      ((cotangentCurve_zero 2 1 z).trans hγ0.symm)
  intro t ht
  rw [← heq ht]
  exact cotangentCurve_energy 2 1 z t
end OMA.ProductInducedMetric
end
end

end

theorem mo473763_sol_h3 : OMA.R_mo_473763_R1.H3 :=
  ⟨OMA.ProductInducedMetric.productRiemannianBundle 2 1,
    OMA.ProductInducedMetric.productRiemannianBundle_smooth 2 1,
    OMA.ProductInducedMetric.cotangentField 2 1,
    OMA.ProductInducedMetric.cotangentField_obeysHamiltonianEquation,
    OMA.ProductInducedMetric.compactOrbits_cotangentField⟩

end OMAWrap_H1H3_Shared

-- === H2 body (H2[2:6886], 42 duplicate decls removed -> reuses Shared H1[2:1646]) ===
section OMAWrap_H2
noncomputable section
namespace Taghavi.NoEinsteinRoute
open Set Metric Bundle
open scoped Manifold ContDiff Topology
def circleToSphere : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z, by simpa using Circle.norm_coe z⟩
  invFun w := ⟨Complex.orthonormalBasisOneI.repr.symm w, mem_sphere_zero_iff_norm.mpr
    (by rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp w.2)⟩
  left_inv z := Circle.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z)
  right_inv w := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply w.1)
  continuous_toFun :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk
      fun z => by simpa using mem_sphere_zero_iff_norm.mp z.2
  continuous_invFun :=
    (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk
      fun w => mem_sphere_zero_iff_norm.mpr
        (by rw [Function.comp_apply, LinearIsometryEquiv.norm_map]
            exact mem_sphere_zero_iff_norm.mp w.2)
abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev S2S1 := S2 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
def angle : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := circleToSphere ∘ Circle.exp
theorem rank_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num
instance : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
instance : ConnectedSpace S2 :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere rank_three 0 zero_le_one)
theorem not_compactSpace_sphere_prod_real : ¬ CompactSpace (S2 × ℝ) := by
  intro h
  have hc := (isCompact_univ (X := S2 × ℝ)).image continuous_snd
  rw [image_univ_of_surjective (fun t => ⟨(Classical.arbitrary S2, t), rfl⟩)] at hc
  exact noncompact_univ ℝ hc
def prodRealHomotopyEquiv (S : Type*) [TopologicalSpace S] :
    ContinuousMap.HomotopyEquiv (S × ℝ) S where
  toFun := ⟨Prod.fst, continuous_fst⟩
  invFun := ⟨fun s => (s, 0), by fun_prop⟩
  left_inv := ⟨{ toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
                 continuous_toFun := by fun_prop
                 map_zero_left := fun _ => by simp
                 map_one_left := fun _ => by simp }⟩
  right_inv := ContinuousMap.Homotopic.refl _
theorem simplyConnected_prod_real {S : Type*} [TopologicalSpace S] [SimplyConnectedSpace S] :
    SimplyConnectedSpace (S × ℝ) :=
  (prodRealHomotopyEquiv S).simplyConnectedSpace
end Taghavi.NoEinsteinRoute
namespace Taghavi.Sphere
open Set Metric Polynomial Module
open scoped unitInterval RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
omit [InnerProductSpace ℝ E] in
theorem norm_coe_sphere (x : (sphere (0 : E) 1)) : ‖(x : E)‖ = 1 := by simp
theorem norm_inv_smul_mem {v : E} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ (sphere (0 : E) 1) := by
  simp [norm_smul, hv]
theorem isSimplyConnected_compl_singleton (z : (sphere (0 : E) 1)) : IsSimplyConnected ({z}ᶜ : Set (sphere (0 : E) 1)) := by
  have hv : ‖(z : E)‖ = 1 := norm_coe_sphere z
  let φ := stereographic hv
  have ht : SimplyConnectedSpace φ.target := by
    rw [stereographic_target hv]
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have hs : SimplyConnectedSpace φ.source :=
    φ.toHomeomorphSourceTarget.toHomotopyEquiv.simplyConnectedSpace
  rw [stereographic_source hv] at hs
  exact hs
def normPath {x y : (sphere (0 : E) 1)} (P : I → E) (hP : Continuous P) (hne : ∀ t, P t ≠ 0)
    (h0 : P 0 = x) (h1 : P 1 = y) : Path x y where
  toFun t := ⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem (hne t)⟩
  continuous_toFun :=
    ((hP.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne t)).smul hP).subtype_mk _
  source' := Subtype.ext (by simp [h0])
  target' := Subtype.ext (by simp [h1])
theorem ne_zero_of_near {a d : E} (ha : ‖a‖ = 1) (hd : ‖d‖ < 1) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) : a + τ • d ≠ 0 := by
  intro h
  have : ‖a‖ ≤ τ * ‖d‖ := by
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_smul, Real.norm_of_nonneg h0]
  nlinarith [norm_nonneg d]
theorem homotopic_normPath {x y : (sphere (0 : E) 1)} (γ : Path x y) (P : I → E) (hP : Continuous P)
    (h0 : P 0 = x) (h1 : P 1 = y) (hnear : ∀ t, ‖P t - γ t‖ < 1) :
    ∃ hne : ∀ t, P t ≠ 0, γ.Homotopic (normPath P hP hne h0 h1) := by
  have hne' : ∀ τ t : I, (γ t : E) + (τ : ℝ) • (P t - γ t) ≠ 0 := fun τ t =>
    ne_zero_of_near (norm_coe_sphere _) (hnear t) τ.2.1 τ.2.2
  have hne : ∀ t, P t ≠ 0 := fun t => by
    simpa using hne' 1 t
  refine ⟨hne, ⟨?_⟩⟩
  have hc : Continuous fun p : I × I => (γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2) := by fun_prop
  exact
    { toFun := fun p => ⟨‖(γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)‖⁻¹ •
          ((γ p.2 : E) + (p.1 : ℝ) • (P p.2 - γ p.2)), norm_inv_smul_mem (hne' p.1 p.2)⟩
      continuous_toFun :=
        ((hc.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hne' p.1 p.2)).smul hc).subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp [normPath])
      prop' := by
        rintro τ t (rfl | rfl)
        · exact Subtype.ext (by simp [h0])
        · exact Subtype.ext (by simp [h1]) }
variable [FiniteDimensional ℝ E]
theorem exists_avoid (hE : 2 < finrank ℝ E) (P : ℝ → E) (hP : ContDiff ℝ 1 P) :
    ∃ z : (sphere (0 : E) 1), ∀ t, (hP0 : P t ≠ 0) → (⟨‖P t‖⁻¹ • P t, norm_inv_smul_mem hP0⟩ : (sphere (0 : E) 1)) ≠ z := by
  let f : ℝ × ℝ → E := fun p => p.1 • P p.2
  have hf : ContDiff ℝ 1 f := contDiff_fst.smul (hP.comp contDiff_snd)
  have hdim : finrank ℝ (ℝ × ℝ) < finrank ℝ E := by
    rw [finrank_prod, finrank_self]; omega
  obtain ⟨w, hw⟩ := (hf.dense_compl_range_of_finrank_lt_finrank hdim).nonempty
  have hw0 : w ≠ 0 := fun h => hw ⟨(0, 0), by simp [f, h]⟩
  refine ⟨⟨‖w‖⁻¹ • w, norm_inv_smul_mem hw0⟩, fun t hP0 h => hw ⟨(‖w‖ * ‖P t‖⁻¹, t), ?_⟩⟩
  have h' : ‖P t‖⁻¹ • P t = ‖w‖⁻¹ • w := congrArg Subtype.val h
  simp only [f]
  rw [mul_smul, h', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0), one_smul]
theorem exists_near (hE : 0 < finrank ℝ E) {x y : (sphere (0 : E) 1)} (γ : Path x y) :
    ∃ P : ℝ → E, ContDiff ℝ 1 P ∧ P 0 = x ∧ P 1 = y ∧ ∀ t : I, ‖P t - γ t‖ < 1 := by
  let b := stdOrthonormalBasis ℝ E
  let n := finrank ℝ E
  set ε : ℝ := 1 / (4 * n) with hε
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hE
  have hε0 : 0 < ε := by positivity
  let g : ℝ → E := fun t => γ.extend t
  have hg : Continuous g := continuous_subtype_val.comp γ.continuous_extend
  choose p hp using fun i => exists_polynomial_near_of_continuousOn 0 1
    (fun t => ⟪b i, g t⟫) (continuous_const.inner hg).continuousOn ε hε0
  let Q : ℝ → E := fun t => ∑ i, (p i).eval t • b i
  have hPoly (q : Polynomial ℝ) : ContDiff ℝ 1 q.eval := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simpa only [Polynomial.eval_add] using hf.add hg
    | monomial k a =>
        simpa only [Polynomial.eval_monomial] using
          (contDiff_const.mul (contDiff_id.pow k) : ContDiff ℝ 1 (fun t : ℝ => a * t ^ k))
  have hQ : ContDiff ℝ 1 Q :=
    ContDiff.sum fun i _ => (hPoly (p i)).smul contDiff_const
  have hQg : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t - g t‖ < n * ε := by
    intro t ht
    have e : Q t - g t = ∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i := by
      conv_lhs => rw [← b.sum_repr' (g t)]
      simp only [Q, sub_smul, Finset.sum_sub_distrib]
    rw [e]
    calc ‖∑ i, ((p i).eval t - ⟪b i, g t⟫) • b i‖
        ≤ ∑ i, ‖((p i).eval t - ⟪b i, g t⟫) • b i‖ := norm_sum_le _ _
      _ < ∑ _i : Fin n, ε := by
        apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hE⟩⟩)
        intro i _
        rw [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs]
        exact hp i t ht
      _ = n * ε := by simp
  let P : ℝ → E := fun t => Q t + (1 - t) • ((x : E) - Q 0) + t • ((y : E) - Q 1)
  have g0 : g 0 = x := by simp [g]
  have g1 : g 1 = y := by simp [g]
  have hPd : ContDiff ℝ 1 P :=
    (hQ.add ((contDiff_const.sub contDiff_id).smul contDiff_const)).add
      (contDiff_id.smul contDiff_const)
  refine ⟨P, hPd, by simp [P], by simp [P], fun t => ?_⟩
  have ht := t.2
  have e : P t - γ t = (Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1) := by
    simp only [P, g0, g1, g, Path.extend_extends']
    abel
  rw [e]
  have h0 := hQg 0 (by simp)
  have h1 := hQg 1 (by simp)
  rw [← norm_neg, neg_sub] at h0 h1
  have ht0 : 0 ≤ (t : ℝ) := ht.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [ht.2]
  calc ‖(Q t - g t) + (1 - (t : ℝ)) • (g 0 - Q 0) + (t : ℝ) • (g 1 - Q 1)‖
      ≤ ‖Q t - g t‖ + (1 - (t : ℝ)) * ‖g 0 - Q 0‖ + (t : ℝ) * ‖g 1 - Q 1‖ := by
        refine (norm_add₃_le).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht1]
    _ < n * ε + (1 - (t : ℝ)) * (n * ε) + (t : ℝ) * (n * ε) := by
        have := hQg t ht
        nlinarith [norm_nonneg (g 0 - Q 0), norm_nonneg (g 1 - Q 1)]
    _ = 1 / 2 := by rw [hε]; field_simp; ring
    _ < 1 := by norm_num
theorem simplyConnectedSpace_sphere (hE : 2 < finrank ℝ E) : SimplyConnectedSpace (sphere (0 : E) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one),
    fun x γ => ?_⟩
  · rw [← finrank_eq_rank]; exact_mod_cast (by omega : 1 < finrank ℝ E)
  obtain ⟨P, hPd, h0, h1, hnear⟩ := exists_near (by omega) γ
  obtain ⟨hne, hγ⟩ := homotopic_normPath γ (fun t : I => P t) (hPd.continuous.comp
    continuous_subtype_val) h0 h1 hnear
  obtain ⟨z, hz⟩ := exists_avoid hE P hPd
  obtain ⟨-, h⟩ := isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp
    (isSimplyConnected_compl_singleton z)
  obtain ⟨F, -⟩ := h x (normPath _ _ hne h0 h1) fun t => hz t (hne t)
  exact hγ.trans ⟨F⟩
theorem simplyConnectedSpace_sphere_three :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  simplyConnectedSpace_sphere (by simp)
end Taghavi.Sphere
namespace Taghavi.CoverBridge
theorem exists_homeomorph_of_simplyConnectedCovers
    {B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → B} {q : Y → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x₀ : X} {y₀ : Y} (hbase : q y₀ = p x₀) :
    Nonempty (X ≃ₜ Y) := by
  let pcont : C(X, B) := ⟨p, hp.continuous⟩
  let qcont : C(Y, B) := ⟨q, hq.continuous⟩
  obtain ⟨f, ⟨hf₀, hf⟩, _⟩ := hq.existsUnique_continuousMap_lifts pcont x₀ y₀ hbase
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts qcont y₀ x₀ hbase.symm
  have hleft : (g : Y → X) ∘ f = id := hp.eq_of_comp_eq
    (g.continuous.comp f.continuous) continuous_id (by
      funext x
      change p (g (f x)) = p x
      exact (congrFun hg (f x)).trans (congrFun hf x)) x₀ (by simpa only [Function.comp_apply, id_eq, hf₀] using hg₀)
  have hright : (f : X → Y) ∘ g = id := hq.eq_of_comp_eq
    (f.continuous.comp g.continuous) continuous_id (by
      funext y
      change q (f (g y)) = q y
      exact (congrFun hf (g y)).trans (congrFun hg y)) y₀ (by simpa only [Function.comp_apply, id_eq, hg₀] using hf₀)
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := congrFun hleft
    right_inv := congrFun hright
    continuous_toFun := f.continuous
    continuous_invFun := g.continuous
  }⟩
end Taghavi.CoverBridge
noncomputable section
namespace OMA.CyclicDevelopingObstruction
open Set Function
theorem exists_global_max_of_periodic
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {period : ℝ} (hperiod : 0 < period) {u : S × ℝ → ℝ}
    (hu : Continuous u)
    (hp : ∀ s : S, Function.Periodic (fun t : ℝ => u (s, t)) period) :
    ∃ p : S × ℝ, ∀ q : S × ℝ, u q ≤ u p := by
  let K : Set (S × ℝ) := univ ×ˢ Icc 0 period
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hne : K.Nonempty :=
    ⟨(Classical.arbitrary S, 0), trivial, le_rfl, hperiod.le⟩
  obtain ⟨p, hpK, hmax⟩ := hK.exists_isMaxOn hne hu.continuousOn
  refine ⟨p, ?_⟩
  rintro ⟨s, t⟩
  let r := toIcoMod hperiod 0 t
  have hr : r ∈ Ico (0 : ℝ) period := toIcoMod_mem_Ico' hperiod t
  have heq : u (s, r) = u (s, t) := by
    exact (hp s).sub_zsmul_eq (toIcoDiv hperiod 0 t)
  rw [← heq]
  exact hmax ⟨trivial, hr.1, hr.2.le⟩
theorem no_open_map_with_periodic_potential
    {S X : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → X} (hdev : IsOpenMap dev)
    {potential : X → ℝ} (hcont : Continuous (potential ∘ dev))
    (hperiodic : ∀ s : S,
      Function.Periodic (fun t : ℝ => potential (dev (s, t))) period)
    (hnoMax : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ U, potential x < potential y) : False := by
  obtain ⟨p, hmax⟩ := exists_global_max_of_periodic hperiod hcont hperiodic
  obtain ⟨y, hy, hlt⟩ := hnoMax (dev p) (range dev) hdev.isOpen_range ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := hy
  exact (not_lt_of_ge (hmax q)) hlt
theorem no_equivariant_local_homeomorph
    {S X : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [TopologicalSpace X]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → X} (hdev : IsLocalHomeomorph dev)
    (holonomy : X → X)
    (hequiv : ∀ s t, dev (s, t + period) = holonomy (dev (s, t)))
    {potential : X → ℝ} (hcont : Continuous potential)
    (hinvariant : ∀ x, potential (holonomy x) = potential x)
    (hnoMax : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ y ∈ U, potential x < potential y) : False := by
  apply no_open_map_with_periodic_potential hperiod hdev.isOpenMap
    (hcont.comp hdev.continuous) ?_ hnoMax
  intro s t
  change potential (dev (s, t + period)) = potential (dev (s, t))
  rw [hequiv, hinvariant]
end OMA.CyclicDevelopingObstruction
namespace OMA.FlatSpaceForm
open Set Filter
open scoped Topology
open scoped RealInnerProductSpace
theorem second_derivative_nonpos_at_local_max {f : ℝ → ℝ} {x : ℝ}
    (hmax : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra h
  have hpos : 0 < deriv (deriv f) x := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 x] (fun _ => f x) := by
    filter_upwards [hmax, hmin] with y hymax hymin
    exact le_antisymm hymax hymin
  have hsecond : deriv (deriv f) x = 0 := by
    simpa using heq.deriv.deriv_eq
  exact (ne_of_gt hpos) hsecond
theorem second_derivative_norm_sq_affine
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w z : E) :
    deriv (deriv (fun t : ℝ => ‖w + t • z‖ ^ 2)) 0 = 2 * ‖z‖ ^ 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => w + s • z) z t := by
    simpa using ((hasDerivAt_id t).smul_const z).const_add w
  have hfirst : deriv (fun t : ℝ => ‖w + t • z‖ ^ 2) =
      (fun t => 2 * ⟪w + t • z, z⟫) := by
    funext t
    exact (hline t).norm_sq.deriv
  rw [hfirst]
  have hsecond := ((hline 0).inner ℝ (hasDerivAt_const 0 z)).const_mul 2
  simpa only [inner_zero_right, zero_add, add_zero, real_inner_self_eq_norm_sq] using hsecond.deriv
theorem not_isLocalMax_norm_sq_linear
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (v : E) (hv : L v ≠ 0) (x₀ p : E) :
    ¬ IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) p := by
  intro hmax
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have hcurve : IsLocalMax (fun t : ℝ => ‖L ((p + t • v) - x₀)‖ ^ 2) 0 := by
    have hmax' : IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) (p + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hmax
    have h := hmax'.comp_continuous (g := fun t : ℝ => p + t • v)
      (b := 0) (by simpa using (hline 0).continuousAt)
    simpa only [Function.comp_def] using h
  have heq : (fun t : ℝ => ‖L ((p + t • v) - x₀)‖ ^ 2) =
      (fun t : ℝ => ‖L (p - x₀) + t • L v‖ ^ 2) := by
    funext t
    rw [add_sub_right_comm, map_add, map_smul]
  rw [heq] at hcurve
  have hcont : ContinuousAt (fun t : ℝ => ‖L (p - x₀) + t • L v‖ ^ 2) 0 := by
    exact (((continuous_const.add (continuous_id.smul continuous_const)).norm).pow 2).continuousAt
  have hnonpos := second_derivative_nonpos_at_local_max hcurve hcont
  rw [second_derivative_norm_sq_affine] at hnonpos
  exact (not_le_of_gt (mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hv) 2))) hnonpos
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem range_id_sub_orthogonal_eq_fixed (A : E ≃ₗᵢ[ℝ] E) :
    (LinearMap.range (LinearMap.id - A.toLinearEquiv.toLinearMap))ᗮ =
      A.toLinearEquiv.toLinearMap.fixedSubmodule := by
  ext x
  rw [Submodule.mem_orthogonal, LinearMap.mem_fixedSubmodule_iff]
  constructor
  · intro h
    have hx := h (x - A x) ⟨x, rfl⟩
    have hi : ⟪A x, x⟫ = ‖x‖ ^ 2 := by
      have hi' : ‖x‖ ^ 2 = ⟪A x, x⟫ := by
        simpa only [inner_sub_left, real_inner_self_eq_norm_sq, sub_eq_zero] using hx
      exact hi'.symm
    exact eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ) (by simp) hi
  · intro h y hy
    change A x = x at h
    obtain ⟨z, rfl⟩ := hy
    change ⟪z - A z, x⟫ = 0
    have hi : ⟪A z, x⟫ = ⟪z, x⟫ := by
      conv_lhs => rw [← h, A.inner_map_map]
    rw [inner_sub_left, hi, sub_self]
theorem exists_translation_fixed_remainder [FiniteDimensional ℝ E]
    (A : E ≃ₗᵢ[ℝ] E) (b : E) :
    ∃ x₀ b₀ : E, A b₀ = b₀ ∧ b = x₀ - A x₀ + b₀ := by
  let L : E →ₗ[ℝ] E := LinearMap.id - A.toLinearEquiv.toLinearMap
  obtain ⟨y, hy, b₀, hb₀, hb⟩ := L.range.exists_add_mem_mem_orthogonal b
  obtain ⟨x₀, hx₀⟩ := hy
  refine ⟨x₀, b₀, ?_, ?_⟩
  · have hmem : b₀ ∈ A.toLinearEquiv.toLinearMap.fixedSubmodule := by
      simpa only [L, range_id_sub_orthogonal_eq_fixed] using hb₀
    exact LinearMap.mem_fixedSubmodule_iff.mp hmem
  · rw [← hx₀] at hb
    exact hb
theorem displacement_norm_sq_invariant (A : E ≃ₗᵢ[ℝ] E)
    (b x₀ b₀ : E) (hb₀ : A b₀ = b₀) (hb : b = x₀ - A x₀ + b₀)
    (x : E) :
    ‖(A x + b - x₀) - A (A x + b - x₀)‖ ^ 2 =
      ‖(x - x₀) - A (x - x₀)‖ ^ 2 := by
  have hvector : (A x + b - x₀) - A (A x + b - x₀) =
      A ((x - x₀) - A (x - x₀)) := by
    simp only [hb, map_add, map_sub, hb₀]
    module
  rw [hvector, A.norm_map]
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open Set Filter
open scoped Topology RealInnerProductSpace
theorem exists_nonzero_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 1 < Module.finrank ℝ E) (b : E) :
    ∃ v : E, v ≠ 0 ∧ ⟪v, b⟫ = 0 := by
  let L : E →ₗ[ℝ] ℝ := (innerSL ℝ b).toLinearMap
  have hnot : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hone : Module.finrank ℝ ℝ = 1 := by simp
    rw [hone] at hle
    exact (not_le_of_gt hdim) hle
  rw [injective_iff_map_eq_zero] at hnot
  push Not at hnot
  obtain ⟨v, hv, hv0⟩ := hnot
  refine ⟨v, hv0, ?_⟩
  change ⟪b, v⟫ = 0 at hv
  rw [real_inner_comm]
  exact hv
theorem norm_sq_linear_no_local_max
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (v : E) (hv : L v ≠ 0) (x₀ p : E)
    (U : Set E) (hU : IsOpen U) (hp : p ∈ U) :
    ∃ q ∈ U, ‖L (p - x₀)‖ ^ 2 < ‖L (q - x₀)‖ ^ 2 := by
  by_contra h
  have hmax : IsLocalMax (fun x => ‖L (x - x₀)‖ ^ 2) p := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact le_of_not_gt (fun hlt => h ⟨q, hq, hlt⟩)
  exact not_isLocalMax_norm_sq_linear L v hv x₀ p hmax
theorem no_affine_euclidean_developing
    {S E : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 1 < Module.finrank ℝ E)
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → E} (hdev : IsLocalHomeomorph dev)
    (A : E ≃ₗᵢ[ℝ] E) (b : E)
    (hequiv : ∀ s t, dev (s, t + period) = A (dev (s, t)) + b) : False := by
  by_cases hA : A = LinearIsometryEquiv.refl ℝ E
  · obtain ⟨v, hv, hvb⟩ := exists_nonzero_orthogonal hdim b
    let L : E →L[ℝ] ℝ := innerSL ℝ v
    have hLv : L v ≠ 0 := by
      change ⟪v, v⟫ ≠ 0
      exact inner_self_ne_zero.mpr hv
    apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (fun x => A x + b) hequiv
      (potential := fun x => ‖L (x - 0)‖ ^ 2) (by fun_prop)
    · intro x
      simp only [hA, LinearIsometryEquiv.coe_refl, id_eq, sub_zero, map_add]
      change ‖L x + ⟪v, b⟫‖ ^ 2 = ‖L x‖ ^ 2
      rw [hvb, add_zero]
    · exact norm_sq_linear_no_local_max L v hLv 0
  · obtain ⟨x₀, b₀, hb₀, hb⟩ := exists_translation_fixed_remainder A b
    have hex : ∃ v : E, A v ≠ v := by
      by_contra h
      push Not at h
      apply hA
      ext v
      exact h v
    obtain ⟨v, hv⟩ := hex
    let L : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - A.toContinuousLinearEquiv.toContinuousLinearMap
    have hLv : L v ≠ 0 := by
      change v - A v ≠ 0
      exact sub_ne_zero.mpr hv.symm
    apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (fun x => A x + b) hequiv
      (potential := fun x => ‖L (x - x₀)‖ ^ 2) (by fun_prop)
    · intro x
      exact displacement_norm_sq_invariant A b x₀ b₀ hb₀ hb x
    · exact norm_sq_linear_no_local_max L v hLv x₀
end OMA.FlatSpaceForm
namespace OMA.FlatSpaceForm
open scoped BigOperators
def spatialMatrixGap (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) : ℝ :=
  ∑ i, ∑ j, (D i j - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2
theorem spatialMatrixGap_nonneg (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    0 ≤ spatialMatrixGap D a := by
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
theorem spatialMatrixGap_identity (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    spatialMatrixGap D a =
      (∑ i, ∑ j, (D i j) ^ 2) - 2 * a * Matrix.trace D + 3 * a ^ 2 := by
  simp [spatialMatrixGap, Matrix.trace, Matrix.diag, Fin.sum_univ_succ,
    Matrix.one_apply]
  ring
theorem spatialMatrixGap_eq_zero_iff (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) :
    spatialMatrixGap D a = 0 ↔ D = a • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  constructor
  · intro h
    apply Matrix.ext
    intro i j
    have hrows := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Finset.sum_nonneg (fun l _ => sq_nonneg
        (D k l - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l)))).mp h
    have hentry := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => sq_nonneg (D i l - a * (1 : Matrix (Fin 3) (Fin 3) ℝ) i l))).mp
      (hrows i (Finset.mem_univ _)) j (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hentry)
  · intro h
    simp [spatialMatrixGap, h]
theorem lorentz_spatial_trace_strict
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (ha : 1 ≤ a) (hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2)
    (hne : a ≠ 1 ∨ D ≠ 1) : Matrix.trace D < 3 * a := by
  by_contra h
  have htr : 3 * a ≤ Matrix.trace D := le_of_not_gt h
  have hmul : 0 ≤ a * (Matrix.trace D - 3 * a) :=
    mul_nonneg (by linarith) (by linarith)
  have hgap := spatialMatrixGap_nonneg D a
  have hgapformula := spatialMatrixGap_identity D a
  rw [hnorm] at hgapformula
  have haone : a = 1 := by nlinarith
  have hgapzero : spatialMatrixGap D a = 0 := by
    rw [haone] at hgapformula htr hgap ⊢
    nlinarith
  have hD : D = 1 := by
    have hD := (spatialMatrixGap_eq_zero_iff D a).mp hgapzero
    simpa only [haone, one_smul] using hD
  rcases hne with hne | hne
  · exact hne haone
  · exact hne hD
theorem exists_positive_lorentz_coordinate_gap
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ)
    (ha : 1 ≤ a) (hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2)
    (hne : a ≠ 1 ∨ D ≠ 1) : ∃ i : Fin 3, 0 < 2 * (a - D i i) := by
  have htr := lorentz_spatial_trace_strict D a ha hnorm hne
  by_contra h
  push Not at h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] at htr
  nlinarith
theorem vector_eq_zero_of_sum_sq_eq_zero (b : Fin 3 → ℝ)
    (h : (∑ i, (b i) ^ 2) = 0) : b = 0 := by
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (b j))).mp h i (Finset.mem_univ _))
theorem positive_gap_of_lorentz_block_norms
    (D : Matrix (Fin 3) (Fin 3) ℝ) (a : ℝ) (b c : Fin 3 → ℝ)
    (hapos : 0 < a)
    (hrow : a ^ 2 - (∑ i, (b i) ^ 2) = 1)
    (hcolumn : a ^ 2 - (∑ i, (c i) ^ 2) = 1)
    (hspatial : ∀ j, (∑ i, (D i j) ^ 2) - (b j) ^ 2 = 1)
    (hne : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ D = 1)) :
    ∃ i : Fin 3, 0 < 2 * (a - D i i) := by
  have hbnonneg : 0 ≤ ∑ i, (b i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (b i))
  have ha : 1 ≤ a := by nlinarith
  have hnorm : (∑ i, ∑ j, (D i j) ^ 2) = a ^ 2 + 2 := by
    calc
      (∑ i, ∑ j, (D i j) ^ 2) = ∑ j, ∑ i, (D i j) ^ 2 := Finset.sum_comm
      _ = ∑ j, (1 + (b j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        linarith [hspatial j]
      _ = 3 + ∑ j, (b j) ^ 2 := by simp [Finset.sum_add_distrib]
      _ = a ^ 2 + 2 := by linarith
  have hblock : a ≠ 1 ∨ D ≠ 1 := by
    by_contra h
    push Not at h
    obtain ⟨haone, hD⟩ := h
    have hbzero : b = 0 := vector_eq_zero_of_sum_sq_eq_zero b (by
      rw [haone] at hrow
      nlinarith)
    have hczero : c = 0 := vector_eq_zero_of_sum_sq_eq_zero c (by
      rw [haone] at hcolumn
      nlinarith)
    exact hne ⟨haone, hbzero, hczero, hD⟩
  exact exists_positive_lorentz_coordinate_gap D a ha hnorm hblock
noncomputable def hyperbolicQuadratic (a b c : ℝ) (t : ℝ) : ℝ :=
  a * Real.cosh t ^ 2 + b * Real.cosh t * Real.sinh t - c * Real.sinh t ^ 2
theorem second_derivative_hyperbolicQuadratic (a b c : ℝ) :
    deriv (deriv (hyperbolicQuadratic a b c)) 0 = 2 * (a - c) := by
  have hfirst (t : ℝ) : HasDerivAt (hyperbolicQuadratic a b c)
      (2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) t := by
    convert! ((((Real.hasDerivAt_cosh t).pow 2).const_mul a).add
      (((Real.hasDerivAt_cosh t).const_mul b).mul (Real.hasDerivAt_sinh t))).sub
      (((Real.hasDerivAt_sinh t).pow 2).const_mul c) using 1
    norm_num
    ring
  have heq : deriv (hyperbolicQuadratic a b c) =
      (fun t => 2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) := by
    funext t
    exact (hfirst t).deriv
  rw [heq]
  have hc := Real.hasDerivAt_cosh (0 : ℝ)
  have hs := Real.hasDerivAt_sinh (0 : ℝ)
  have hsecond := (((hc.const_mul (2 * a)).mul hs).add
    (((hs.pow 2).add (hc.pow 2)).const_mul b)).sub
      ((hs.const_mul (2 * c)).mul hc)
  have hsecond' : HasDerivAt
      (fun t => 2 * a * Real.cosh t * Real.sinh t +
        b * (Real.sinh t ^ 2 + Real.cosh t ^ 2) -
        2 * c * Real.sinh t * Real.cosh t) (2 * (a - c)) 0 := by
    convert! hsecond using 1
    simp
    ring
  exact hsecond'.deriv
theorem second_derivative_bilinear_hyperbolic_orbit
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H : LinearMap.BilinForm ℝ V) (A : V →ₗ[ℝ] V) (x v : V) :
    deriv (deriv (fun t : ℝ =>
      H (Real.cosh t • x + Real.sinh t • v)
        (A (Real.cosh t • x + Real.sinh t • v)))) 0 =
      2 * (H x (A x) + H v (A v)) := by
  have heq : (fun t : ℝ =>
      H (Real.cosh t • x + Real.sinh t • v)
        (A (Real.cosh t • x + Real.sinh t • v))) =
      hyperbolicQuadratic (H x (A x)) (H x (A v) + H v (A x)) (-H v (A v)) := by
    funext t
    simp only [hyperbolicQuadratic, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [heq, second_derivative_hyperbolicQuadratic]
  ring
end OMA.FlatSpaceForm
namespace OMA.HyperbolicDeveloping
open scoped RealInnerProductSpace
abbrev Spatial := EuclideanSpace ℝ (Fin 3)
abbrev Ambient := Spatial × ℝ
def H : LinearMap.BilinForm ℝ Ambient :=
  LinearMap.mk₂ ℝ (fun x y => x.2 * y.2 - ⟪x.1, y.1⟫)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, inner_add_left]; ring)
    (by
      intro r x y
      change (r * x.2) * y.2 - ⟪r • x.1, y.1⟫ = r * (x.2 * y.2 - ⟪x.1, y.1⟫)
      simp only [inner_smul_left, conj_trivial]
      ring)
    (by intro x y z; simp only [Prod.snd_add, Prod.fst_add, inner_add_right]; ring)
    (by
      intro r x y
      change x.2 * (r * y.2) - ⟪x.1, r • y.1⟫ = r * (x.2 * y.2 - ⟪x.1, y.1⟫)
      simp only [inner_smul_right]
      ring)
@[simp] theorem H_apply (x y : Ambient) : H x y = x.2 * y.2 - ⟪x.1, y.1⟫ := rfl
theorem H_symm (x y : Ambient) : H x y = H y x := by
  simp only [H_apply, real_inner_comm]
  ring
theorem H_self (x : Ambient) : H x x = x.2 ^ 2 - ‖x.1‖ ^ 2 := by
  rw [H_apply, real_inner_self_eq_norm_sq, pow_two]
  ring
abbrev Hyperboloid := {x : Ambient // H x x = 1 ∧ 0 < x.2}
def origin : Hyperboloid := ⟨(0, 1), by simp⟩
@[simp] theorem origin_val : (origin : Ambient) = (0, 1) := rfl
theorem spatial_norm_lt_time (x : Hyperboloid) : ‖x.val.1‖ < x.val.2 := by
  have hnorm := x.property.1
  rw [H_self] at hnorm
  have hnonneg := norm_nonneg x.val.1
  have htime := x.property.2
  nlinarith
theorem H_pos (x y : Hyperboloid) : 0 < H x y := by
  have hx := spatial_norm_lt_time x
  have hy := spatial_norm_lt_time y
  have hi := real_inner_le_norm x.val.1 y.val.1
  have hp : ‖x.val.1‖ * ‖y.val.1‖ < x.val.2 * y.val.2 :=
    mul_lt_mul' (le_of_lt hx) hy (norm_nonneg y.val.1) x.property.2
  rw [H_apply]
  linarith
theorem future_of_pairing_pos {z : Ambient} (hz : H z z = 1)
    (x : Hyperboloid) (hpos : 0 < H z x) : 0 < z.2 := by
  by_contra h
  have hzle : z.2 ≤ 0 := le_of_not_gt h
  have hzsq := hz
  rw [H_self] at hzsq
  have hzlt : z.2 < 0 := by nlinarith [sq_nonneg ‖z.1‖]
  have hneg : H (-z) (-z) = 1 := by
    simpa only [map_neg, LinearMap.neg_apply, neg_neg] using hz
  let y : Hyperboloid := ⟨-z, hneg, by simpa only [Prod.snd_neg] using neg_pos.mpr hzlt⟩
  have hp := H_pos y x
  change 0 < H (-z) x at hp
  simp only [map_neg, LinearMap.neg_apply] at hp
  linarith
end OMA.HyperbolicDeveloping
namespace OMA.HyperbolicDeveloping
def boostLinear (u : Spatial) (t : ℝ) : Ambient →ₗ[ℝ] Ambient where
  toFun y := (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u,
    inner ℝ u y.1 + y.2 * t)
  map_add' y z := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      module
    · simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
      ring
  map_smul' c y := by
    apply Prod.ext
    · change c • y.1 + (inner ℝ u (c • y.1) / (t + 1) + c * y.2) • u =
        c • (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u)
      rw [real_inner_smul_right]
      module
    · change inner ℝ u (c • y.1) + (c * y.2) * t =
        c * (inner ℝ u y.1 + y.2 * t)
      rw [real_inner_smul_right]
      ring
@[simp] theorem boostLinear_apply (u : Spatial) (t : ℝ) (y : Ambient) :
    boostLinear u t y =
      (y.1 + (inner ℝ u y.1 / (t + 1) + y.2) • u,
        inner ℝ u y.1 + y.2 * t) := rfl
theorem boostLinear_preserves_H (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y z : Ambient) :
    H (boostLinear u t y) (boostLinear u t z) = H y z := by
  have htne : t + 1 ≠ 0 := by linarith
  have hu : inner ℝ u u = t ^ 2 - 1 := by linarith
  simp only [boostLinear_apply, H_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm y.1 u, hu]
  field_simp
  <;> ring
theorem boostLinear_neg_left (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y : Ambient) :
    boostLinear (-u) t (boostLinear u t y) = y := by
  have htne : t + 1 ≠ 0 := by linarith
  have hu : inner ℝ u u = t ^ 2 - 1 := by linarith
  have hcoeff : -(inner ℝ u y.1 +
      (inner ℝ u y.1 / (t + 1) + y.2) * inner ℝ u u) / (t + 1) +
      (inner ℝ u y.1 + y.2 * t) = inner ℝ u y.1 / (t + 1) + y.2 := by
    rw [hu]
    field_simp
    <;> ring
  apply Prod.ext
  · simp only [boostLinear_apply, inner_neg_left, inner_add_right,
      real_inner_smul_right]
    rw [← neg_add, hcoeff]
    module
  · simp only [boostLinear_apply, inner_neg_left, inner_add_right,
      real_inner_smul_right]
    rw [hu]
    field_simp
    <;> ring
theorem boostLinear_neg_right (u : Spatial) (t : ℝ)
    (hnorm : t ^ 2 - inner ℝ u u = 1) (ht : 0 < t) (y : Ambient) :
    boostLinear u t (boostLinear (-u) t y) = y := by
  simpa only [neg_neg, inner_neg_left, inner_neg_right, neg_neg] using
    boostLinear_neg_left (-u) t (by simpa using hnorm) ht y
def boostLinearEquiv (x : Hyperboloid) : Ambient ≃ₗ[ℝ] Ambient :=
  { boostLinear x.1.1 x.1.2 with
    invFun := boostLinear (-x.1.1) x.1.2
    left_inv := boostLinear_neg_left x.1.1 x.1.2
      (by simpa only [H_apply, pow_two] using x.2.1) x.2.2
    right_inv := boostLinear_neg_right x.1.1 x.1.2
      (by simpa only [H_apply, pow_two] using x.2.1) x.2.2 }
def boostEquiv (x : Hyperboloid) : Ambient ≃L[ℝ] Ambient :=
  (boostLinearEquiv x).toContinuousLinearEquiv
@[simp] theorem boostEquiv_apply (x : Hyperboloid) (y : Ambient) :
    boostEquiv x y = boostLinear x.1.1 x.1.2 y := rfl
@[simp] theorem boostEquiv_symm_apply (x : Hyperboloid) (y : Ambient) :
    (boostEquiv x).symm y = boostLinear (-x.1.1) x.1.2 y := rfl
theorem boostEquiv_preserves_H (x : Hyperboloid) (y z : Ambient) :
    H (boostEquiv x y) (boostEquiv x z) = H y z :=
  boostLinear_preserves_H x.1.1 x.1.2
    (by simpa only [H_apply, pow_two] using x.2.1) x.2.2 y z
theorem boostEquiv_origin (x : Hyperboloid) :
    boostEquiv x origin.1 = x.1 := by
  simp [boostEquiv_apply, boostLinear_apply, origin]
theorem boostEquiv_future (x y : Hyperboloid) :
    0 < (boostEquiv x y.1).2 := by
  apply future_of_pairing_pos
    (by rw [boostEquiv_preserves_H]; exact y.2.1) x
  rw [← boostEquiv_origin x, boostEquiv_preserves_H]
  exact H_pos y origin
def reflectedHyperboloid (x : Hyperboloid) : Hyperboloid :=
  ⟨(-x.1.1, x.1.2), by
    constructor
    · simpa only [H_apply, inner_neg_left, inner_neg_right, neg_neg] using x.2.1
    · exact x.2.2⟩
theorem boostEquiv_symm_eq_reflected (x : Hyperboloid) :
    (boostEquiv x).symm = boostEquiv (reflectedHyperboloid x) := by
  apply ContinuousLinearEquiv.ext
  rfl
theorem boostEquiv_symm_future (x y : Hyperboloid) :
    0 < ((boostEquiv x).symm y.1).2 := by
  rw [boostEquiv_symm_eq_reflected]
  exact boostEquiv_future (reflectedHyperboloid x) y
theorem boostEquiv_symm_preserves_H (x : Hyperboloid) (y z : Ambient) :
    H ((boostEquiv x).symm y) ((boostEquiv x).symm z) = H y z := by
  rw [boostEquiv_symm_eq_reflected]
  exact boostEquiv_preserves_H (reflectedHyperboloid x) y z
end OMA.HyperbolicDeveloping
namespace OMA.HyperbolicDeveloping
open Set Filter
open scoped Topology RealInnerProductSpace BigOperators
def spatialBasis (i : Fin 3) : Ambient := (EuclideanSpace.single i 1, 0)
@[simp] theorem H_origin_left (y : Ambient) : H (origin : Ambient) y = y.2 := by
  simp [H_apply, origin]
@[simp] theorem H_origin_right (y : Ambient) : H y (origin : Ambient) = y.2 := by
  rw [H_symm, H_origin_left]
@[simp] theorem H_spatial_left (i : Fin 3) (y : Ambient) :
    H (spatialBasis i) y = -y.1 i := by
  simp [spatialBasis, H_apply, EuclideanSpace.inner_single_left]
@[simp] theorem H_spatial_self (i : Fin 3) : H (spatialBasis i) (spatialBasis i) = -1 := by
  simp [spatialBasis, H_apply, EuclideanSpace.inner_single_left]
theorem canonical_decomposition (y : Ambient) :
    y = y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i := by
  apply Prod.ext
  · ext j
    simp [origin, spatialBasis, Prod.fst_sum, Pi.single_apply, mul_ite]
  · simp [origin, spatialBasis, Prod.snd_sum]
def modelMap (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) : Hyperboloid → Hyperboloid :=
  fun y => ⟨A y, by rw [hH]; exact y.property.1, hTime y⟩
@[simp] theorem modelMap_val (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (y : Hyperboloid) :
    (modelMap A hH hTime y : Ambient) = A y := rfl
theorem continuous_modelMap (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) :
    Continuous (modelMap A hH hTime) := by
  apply Continuous.subtype_mk
  exact A.continuous.comp continuous_subtype_val
def potential (A : Ambient ≃L[ℝ] Ambient) (y : Hyperboloid) : ℝ := H y (A y)
theorem continuous_potential (A : Ambient ≃L[ℝ] Ambient) : Continuous (potential A) := by
  unfold potential
  simp only [H_apply]
  fun_prop
theorem potential_invariant (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (y : Hyperboloid) :
    potential A (modelMap A hH hTime y) = potential A y := by
  exact hH y (A y)
def hyperbolicCurve (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) (t : ℝ) : Hyperboloid := by
  let q : Ambient := Real.cosh t • (x : Ambient) + Real.sinh t • v
  have hvx : H v x = 0 := by rw [H_symm]; exact hxv
  have hnorm : H q q = 1 := by
    change H (Real.cosh t • (x : Ambient) + Real.sinh t • v)
      (Real.cosh t • (x : Ambient) + Real.sinh t • v) = 1
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, x.property.1, hxv, hvx, hv]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hpair : 0 < H q x := by
    change 0 < H (Real.cosh t • (x : Ambient) + Real.sinh t • v) (x : Ambient)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, x.property.1, hvx, mul_one, mul_zero, add_zero]
    exact Real.cosh_pos t
  exact ⟨q, hnorm, future_of_pairing_pos hnorm x hpair⟩
@[simp] theorem hyperbolicCurve_zero (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) : hyperbolicCurve x v hv hxv 0 = x := by
  apply Subtype.ext
  simp [hyperbolicCurve]
theorem continuous_hyperbolicCurve (x : Hyperboloid) (v : Ambient)
    (hv : H v v = -1) (hxv : H x v = 0) : Continuous (hyperbolicCurve x v hv hxv) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => Real.cosh t • (x : Ambient) + Real.sinh t • v)
  fun_prop
theorem H_inverse_right (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z) (y z : Ambient) :
    H y (A.symm z) = H (A y) z := by
  simpa only [A.apply_symm_apply] using (hH y (A.symm z)).symm
theorem positive_coordinate_gap_at_origin (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    ∃ i : Fin 3, 0 < 2 * (H (origin : Ambient) (A origin) +
      H (spatialBasis i) (A (spatialBasis i))) := by
  let a : ℝ := (A origin).2
  let b : Fin 3 → ℝ := fun i => (A (spatialBasis i)).2
  let c : Fin 3 → ℝ := fun i => (A origin).1 i
  let D : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (A (spatialBasis j)).1 i
  have hcolumn : a ^ 2 - (∑ i, (c i) ^ 2) = 1 := by
    have h := hH (origin : Ambient) origin
    rw [H_self (A origin), origin.property.1, EuclideanSpace.real_norm_sq_eq] at h
    exact h
  have hspatial : ∀ j, (∑ i, (D i j) ^ 2) - (b j) ^ 2 = 1 := by
    intro j
    have h := hH (spatialBasis j) (spatialBasis j)
    rw [H_spatial_self, H_self, EuclideanSpace.real_norm_sq_eq] at h
    dsimp [D, b]
    linarith
  have hinvtime : (A.symm origin).2 = a := by
    simpa only [H_origin_left, H_origin_right] using H_inverse_right A hH origin origin
  have hinvspatial (i : Fin 3) : (A.symm origin).1 i = -(b i) := by
    have h := H_inverse_right A hH (spatialBasis i) origin
    simp only [H_spatial_left, H_origin_right] at h
    change (A.symm origin).1 i = -(A (spatialBasis i)).2
    linarith
  have hrow : a ^ 2 - (∑ i, (b i) ^ 2) = 1 := by
    have h := hH (A.symm origin) (A.symm origin)
    simp only [A.apply_symm_apply, H_origin_left] at h
    rw [H_self, EuclideanSpace.real_norm_sq_eq, hinvtime] at h
    simp only [hinvspatial, neg_sq] at h
    exact h.symm
  have hblock : ¬ (a = 1 ∧ b = 0 ∧ c = 0 ∧ D = 1) := by
    rintro ⟨ha, hb, hc, hD⟩
    have hzero : A (origin : Ambient) = origin := by
      apply Prod.ext
      · ext i
        exact congrFun hc i
      · exact ha
    have hbasis (i : Fin 3) : A (spatialBasis i) = spatialBasis i := by
      apply Prod.ext
      · ext j
        have h := congrFun (congrFun hD j) i
        simpa [D, spatialBasis, Matrix.one_apply, eq_comm] using h
      · exact congrFun hb i
    apply hne
    apply ContinuousLinearEquiv.ext
    funext y
    calc
      A y = A (y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i) :=
        congrArg A (canonical_decomposition y)
      _ = y.2 • (origin : Ambient) + ∑ i, y.1 i • spatialBasis i := by
        simp only [map_add, map_smul, map_sum, hzero, hbasis]
      _ = y := (canonical_decomposition y).symm
  obtain ⟨i, hi⟩ := OMA.FlatSpaceForm.positive_gap_of_lorentz_block_norms
    D a b c (hTime origin) hrow hcolumn hspatial hblock
  refine ⟨i, ?_⟩
  simpa only [a, D, H_origin_left, H_spatial_left, sub_eq_add_neg] using hi
theorem potential_not_isLocalMax_origin (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    ¬ IsLocalMax (potential A) origin := by
  intro hmax
  obtain ⟨i, hi⟩ := positive_coordinate_gap_at_origin A hH hTime hne
  have hxv : H (origin : Ambient) (spatialBasis i) = 0 := by simp [spatialBasis]
  let curve := hyperbolicCurve origin (spatialBasis i) (H_spatial_self i) hxv
  have hcurve0 : curve 0 = origin := hyperbolicCurve_zero ..
  have hc : Continuous curve := continuous_hyperbolicCurve ..
  have hmax' : IsLocalMax (potential A) (curve 0) := by rw [hcurve0]; exact hmax
  have hcompmax := hmax'.comp_continuous hc.continuousAt
  have hnonpos := OMA.FlatSpaceForm.second_derivative_nonpos_at_local_max hcompmax
    ((continuous_potential A).comp hc).continuousAt
  have hsecond : deriv (deriv (potential A ∘ curve)) 0 =
      2 * (H (origin : Ambient) (A origin) + H (spatialBasis i) (A (spatialBasis i))) := by
    exact OMA.FlatSpaceForm.second_derivative_bilinear_hyperbolic_orbit
      H A.toLinearEquiv.toLinearMap (origin : Ambient) (spatialBasis i)
  rw [hsecond] at hnonpos
  exact (not_le_of_gt hi) hnonpos
def boostMap (x : Hyperboloid) : Hyperboloid → Hyperboloid :=
  modelMap (boostEquiv x) (boostEquiv_preserves_H x) (boostEquiv_future x)
theorem continuous_boostMap (x : Hyperboloid) : Continuous (boostMap x) :=
  continuous_modelMap ..
@[simp] theorem boostMap_origin (x : Hyperboloid) : boostMap x origin = x := by
  apply Subtype.ext
  exact boostEquiv_origin x
def conjugate (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid) : Ambient ≃L[ℝ] Ambient :=
  (boostEquiv x).trans (A.trans (boostEquiv x).symm)
@[simp] theorem conjugate_apply (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid) (y : Ambient) :
    conjugate A x y = (boostEquiv x).symm (A (boostEquiv x y)) := rfl
theorem conjugate_preserves_H (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z) (x : Hyperboloid) (y z : Ambient) :
    H (conjugate A x y) (conjugate A x z) = H y z := by
  rw [conjugate_apply, conjugate_apply, boostEquiv_symm_preserves_H,
    hH, boostEquiv_preserves_H]
theorem conjugate_future (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2) (x y : Hyperboloid) :
    0 < (conjugate A x y).2 :=
  boostEquiv_symm_future x (modelMap A hH hTime (boostMap x y))
theorem conjugate_ne_refl (A : Ambient ≃L[ℝ] Ambient) (x : Hyperboloid)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) :
    conjugate A x ≠ ContinuousLinearEquiv.refl ℝ Ambient := by
  intro h
  apply hne
  apply ContinuousLinearEquiv.ext
  funext z
  change A z = z
  have heq := congrArg
    (fun C : Ambient ≃L[ℝ] Ambient => boostEquiv x (C ((boostEquiv x).symm z))) h
  change boostEquiv x ((boostEquiv x).symm (A (boostEquiv x ((boostEquiv x).symm z)))) =
    boostEquiv x ((boostEquiv x).symm z) at heq
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using heq
theorem potential_boost (A : Ambient ≃L[ℝ] Ambient) (x y : Hyperboloid) :
    potential A (boostMap x y) = potential (conjugate A x) y := by
  change H (boostEquiv x y) (A (boostEquiv x y)) =
    H y ((boostEquiv x).symm (A (boostEquiv x y)))
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    boostEquiv_preserves_H x y ((boostEquiv x).symm (A (boostEquiv x y)))
theorem potential_not_isLocalMax (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hTime : ∀ y : Hyperboloid, 0 < (A y).2)
    (hne : A ≠ ContinuousLinearEquiv.refl ℝ Ambient) (x : Hyperboloid) :
    ¬ IsLocalMax (potential A) x := by
  intro hmax
  have hmax' : IsLocalMax (potential A) (boostMap x origin) := by
    rw [boostMap_origin]
    exact hmax
  have hcomp := hmax'.comp_continuous (continuous_boostMap x).continuousAt
  have heq : potential A ∘ boostMap x = potential (conjugate A x) := by
    funext y
    exact potential_boost A x y
  rw [heq] at hcomp
  exact potential_not_isLocalMax_origin (conjugate A x) (conjugate_preserves_H A hH x)
    (conjugate_future A hH hTime x) (conjugate_ne_refl A x hne) hcomp
def height (x : Hyperboloid) : ℝ := x.val.2
theorem continuous_height : Continuous height := continuous_snd.comp continuous_subtype_val
theorem second_derivative_cosh_sinh (a b : ℝ) :
    deriv (deriv (fun t : ℝ => Real.cosh t * a + Real.sinh t * b)) 0 = a := by
  have heq : deriv (fun t : ℝ => Real.cosh t * a + Real.sinh t * b) =
      (fun t => Real.sinh t * a + Real.cosh t * b) := by
    funext t
    exact (((Real.hasDerivAt_cosh t).mul_const a).add
      ((Real.hasDerivAt_sinh t).mul_const b)).deriv
  rw [heq]
  simpa using (((Real.hasDerivAt_sinh 0).mul_const a).add
    ((Real.hasDerivAt_cosh 0).mul_const b)).deriv
theorem height_not_isLocalMax (x : Hyperboloid) : ¬ IsLocalMax height x := by
  intro hmax
  let v : Ambient := boostEquiv x (spatialBasis 0)
  have hv : H v v = -1 := by
    change H (boostEquiv x (spatialBasis 0)) (boostEquiv x (spatialBasis 0)) = -1
    rw [boostEquiv_preserves_H, H_spatial_self]
  have hxv : H x v = 0 := by
    have h := boostEquiv_preserves_H x (origin : Ambient) (spatialBasis 0)
    rw [boostEquiv_origin, H_origin_left] at h
    exact h
  let curve := hyperbolicCurve x v hv hxv
  have hcurve0 : curve 0 = x := hyperbolicCurve_zero ..
  have hc : Continuous curve := continuous_hyperbolicCurve ..
  have hmax' : IsLocalMax height (curve 0) := by rw [hcurve0]; exact hmax
  have hcompmax := hmax'.comp_continuous hc.continuousAt
  have hnonpos := OMA.FlatSpaceForm.second_derivative_nonpos_at_local_max hcompmax
    (continuous_height.comp hc).continuousAt
  have hsecond : deriv (deriv (height ∘ curve)) 0 = x.val.2 := by
    exact second_derivative_cosh_sinh x.val.2 v.2
  rw [hsecond] at hnonpos
  exact (not_le_of_gt x.property.2) hnonpos
theorem exists_gt_of_not_isLocalMax {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (x : X) (hnot : ¬ IsLocalMax f x)
    (U : Set X) (hU : IsOpen U) (hx : x ∈ U) : ∃ y ∈ U, f x < f y := by
  by_contra h
  apply hnot
  filter_upwards [hU.mem_nhds hx] with y hy
  exact le_of_not_gt (fun hlt => h ⟨y, hy, hlt⟩)
theorem no_lorentz_hyperbolic_developing
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {period : ℝ} (hperiod : 0 < period)
    {dev : S × ℝ → Hyperboloid} (hdev : IsLocalHomeomorph dev)
    (A : Ambient ≃L[ℝ] Ambient)
    (hH : ∀ y z, H (A y) (A z) = H y z)
    (hequiv : ∀ s t, (dev (s, t + period) : Ambient) = A (dev (s, t))) : False := by
  let s₀ : S := Classical.arbitrary S
  let x₀ : Hyperboloid := dev (s₀, 0)
  let x₁ : Hyperboloid := dev (s₀, period)
  have hx : A x₀ = x₁ := by
    simpa only [x₀, x₁, zero_add] using (hequiv s₀ 0).symm
  have hTime : ∀ y : Hyperboloid, 0 < (A y).2 := by
    intro y
    apply future_of_pairing_pos (by rw [hH]; exact y.property.1) x₁
    rw [← hx, hH]
    exact H_pos y x₀
  have heq : ∀ s t, dev (s, t + period) = modelMap A hH hTime (dev (s, t)) := by
    intro s t
    apply Subtype.ext
    exact hequiv s t
  by_cases hA : A = ContinuousLinearEquiv.refl ℝ Ambient
  · apply OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (modelMap A hH hTime) heq continuous_height
    · intro x
      change (A x).2 = x.val.2
      rw [hA]
      rfl
    · intro x
      exact exists_gt_of_not_isLocalMax height x (height_not_isLocalMax x)
  · exact OMA.CyclicDevelopingObstruction.no_equivariant_local_homeomorph
      hperiod hdev (modelMap A hH hTime) heq (continuous_potential A)
      (potential_invariant A hH hTime)
      (fun x => exists_gt_of_not_isLocalMax (potential A) x
        (potential_not_isLocalMax A hH hTime hA x))
end OMA.HyperbolicDeveloping
namespace OMA.UniformDeveloping
open Set
theorem uniform_inverse_radius_on_compact
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f)
    {K : Set E} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ K,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  refine IsCompact.induction_on (p := fun L : Set E =>
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ L,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target)
    hK ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (Set.notMem_empty p hp)⟩
  · intro U V hUV hV
    obtain ⟨r, hr, hcharts⟩ := hV
    exact ⟨r, hr, fun p hp => hcharts p (hUV hp)⟩
  · intro U V hU hV
    obtain ⟨r, hr, hUr⟩ := hU
    obtain ⟨s, hs, hVs⟩ := hV
    refine ⟨min r s, lt_min hr hs, ?_⟩
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨e, hpe, hef, hball⟩ := hUr p hp
      exact ⟨e, hpe, hef, (Metric.ball_subset_ball (min_le_left r s)).trans hball⟩
    · obtain ⟨e, hpe, hef, hball⟩ := hVs p hp
      exact ⟨e, hpe, hef, (Metric.ball_subset_ball (min_le_right r s)).trans hball⟩
  · intro p hpK
    obtain ⟨e, hpe, hfe⟩ := hf p
    have hfpe : f p ∈ e.target := by
      rw [hfe]
      exact e.map_source hpe
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds hfpe)
    let U : Set E := e.source ∩ f ⁻¹' Metric.ball (f p) (ε / 2)
    have hU : IsOpen U :=
      e.open_source.inter (Metric.isOpen_ball.preimage hf.continuous)
    have hpU : p ∈ U := ⟨hpe, by simp [Metric.mem_ball, half_pos hε]⟩
    refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU), ε / 2, half_pos hε, ?_⟩
    intro q hq
    refine ⟨e, hq.1, hfe.symm, ?_⟩
    apply Set.Subset.trans ?_ hball
    apply Metric.ball_subset_ball'
    have hdist : dist (f q) (f p) < ε / 2 := hq.2
    linarith
theorem uniform_inverse_radius_of_compact_isometric_symmetries
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f)
    {K : Set E} (hK : IsCompact K)
    (hOrbit : ∀ p : E, ∃ q ∈ K, ∃ T : E ≃ₜ E, ∃ A : Y ≃ᵢ Y,
      T q = p ∧ ∀ x : E, f (T x) = A (f x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : E,
      ∃ e : OpenPartialHomeomorph E Y,
        p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  obtain ⟨r, hr, hcharts⟩ := uniform_inverse_radius_on_compact hf hK
  refine ⟨r, hr, ?_⟩
  intro p
  obtain ⟨q, hqK, T, A, hT, hEquiv⟩ := hOrbit p
  obtain ⟨e, hqe, hef, hball⟩ := hcharts q hqK
  let e' := (T.symm.transOpenPartialHomeomorph e).transHomeomorph A.toHomeomorph
  refine ⟨e', ?_, ?_, ?_⟩
  · change T.symm p ∈ e.source
    simpa [← hT] using hqe
  · funext x
    change A (e (T.symm x)) = f x
    rw [hef, ← hEquiv, T.apply_symm_apply]
  · intro y hy
    change A.symm y ∈ e.target
    apply hball
    change dist (A.symm y) (f q) < r
    have hfp : f p = A (f q) := by rw [← hT, hEquiv]
    calc
      dist (A.symm y) (f q) = dist (A (A.symm y)) (A (f q)) :=
        (A.isometry.dist_eq _ _).symm
      _ = dist y (f p) := by rw [A.apply_symm_apply, ← hfp]
      _ < r := hy
theorem isClosed_range_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [PseudoMetricSpace Y]
    {f : E → Y} {r : ℝ} (hr : 0 < r)
    (hCharts : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target) :
    IsClosed (Set.range f) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hy r hr
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨e, hpe, hef, hball⟩ := hCharts p
  refine ⟨e.symm y, ?_⟩
  rw [← hef]
  exact e.right_inv (hball hdist)
theorem surjective_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [Nonempty E]
    [PseudoMetricSpace Y] [PreconnectedSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f) {r : ℝ} (hr : 0 < r)
    (hCharts : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ Metric.ball (f p) r ⊆ e.target) :
    Function.Surjective f := by
  have hclopen : IsClopen (Set.range f) :=
    ⟨isClosed_range_of_uniform_inverse_radius hr hCharts, hf.isOpenMap.isOpen_range⟩
  exact Set.range_eq_univ.mp (hclopen.eq_univ (Set.range_nonempty f))
theorem isometric_symmetries_of_periodic_equivariance
    {S Y : Type*} [TopologicalSpace S] [PseudoMetricSpace Y]
    {f : S × ℝ → Y} {period : ℝ} (hperiod : 0 < period)
    (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    ∀ p : S × ℝ, ∃ q ∈ (Set.univ ×ˢ Set.Icc 0 period),
      ∃ T : (S × ℝ) ≃ₜ (S × ℝ), ∃ B : Y ≃ᵢ Y,
        T q = p ∧ ∀ x : S × ℝ, f (T x) = B (f x) := by
  have hinv : ∀ s t, f (s, t - period) = A.symm (f (s, t)) := by
    intro s t
    apply A.injective
    rw [A.apply_symm_apply]
    simpa using (hequiv s (t - period)).symm
  have hshift : ∀ n : ℤ, ∃ B : Y ≃ᵢ Y,
      ∀ s t, f (s, t + n • period) = B (f (s, t)) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      refine ⟨IsometryEquiv.refl Y, ?_⟩
      intro s t
      simp only [zero_zsmul, add_zero]
      rfl
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B.trans A, ?_⟩
      intro s t
      calc
        f (s, t + ((n : ℤ) + 1) • period) =
            f (s, (t + (n : ℤ) • period) + period) := by
          simp [add_mul, add_assoc]
        _ = A (f (s, t + (n : ℤ) • period)) := hequiv _ _
        _ = (B.trans A) (f (s, t)) := by rw [hB]; rfl
    | pred n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B.trans A.symm, ?_⟩
      intro s t
      calc
        f (s, t + (-(n : ℤ) - 1) • period) =
            f (s, (t + (-(n : ℤ)) • period) - period) := by
          simp [sub_eq_add_neg, add_mul, add_assoc]
        _ = A.symm (f (s, t + (-(n : ℤ)) • period)) := hinv _ _
        _ = (B.trans A.symm) (f (s, t)) := by rw [hB]; rfl
  rintro ⟨s, t⟩
  let n : ℤ := toIcoDiv hperiod 0 t
  have ht : t - n • period ∈ Set.Ico (0 : ℝ) period :=
    toIcoMod_mem_Ico' hperiod t
  obtain ⟨B, hB⟩ := hshift n
  let T : (S × ℝ) ≃ₜ (S × ℝ) :=
    (Homeomorph.refl S).prodCongr (Homeomorph.addRight (n • period))
  refine ⟨(s, t - n • period), ⟨trivial, ht.1, ht.2.le⟩, T, B, ?_, ?_⟩
  · ext <;> simp [T]
  · rintro ⟨u, v⟩
    exact hB u v
theorem uniform_inverse_radius_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [CompactSpace S] [PseudoMetricSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : S × ℝ,
      ∃ e : OpenPartialHomeomorph (S × ℝ) Y,
        p ∈ e.source ∧ (e : S × ℝ → Y) = f ∧ Metric.ball (f p) r ⊆ e.target := by
  exact uniform_inverse_radius_of_compact_isometric_symmetries hf
    (isCompact_univ.prod isCompact_Icc)
    (isometric_symmetries_of_periodic_equivariance hperiod A hequiv)
theorem surjective_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    [PseudoMetricSpace Y] [PreconnectedSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    Function.Surjective f := by
  obtain ⟨r, hr, hCharts⟩ :=
    uniform_inverse_radius_of_cyclic_equivariance hf hperiod A hequiv
  exact surjective_of_uniform_inverse_radius hf hr hCharts
end OMA.UniformDeveloping
namespace OMA.UniformDeveloping
open Set Topology Metric Function
theorem isCoveringMap_of_uniform_inverse_radius
    {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [MetricSpace Y] [LocallyConnectedSpace Y]
    {f : E → Y} (hf : IsLocalHomeomorph f) (hsurj : Function.Surjective f)
    {r : ℝ} (hr : 0 < r)
    (hbranch : ∀ p : E, ∃ e : OpenPartialHomeomorph E Y,
      p ∈ e.source ∧ (e : E → Y) = f ∧ ball (f p) r ⊆ e.target) :
    IsCoveringMap f := by
  classical
  intro y
  obtain ⟨p₀, hp₀⟩ := hsurj y
  letI : Nonempty E := ⟨p₀⟩
  letI : Nonempty (f ⁻¹' {y}) := ⟨⟨p₀, hp₀⟩⟩
  letI : DiscreteTopology (f ⁻¹' {y}) :=
    (IsDiscrete.of_openPartialHomeomorph f subset_rfl
      (fun p _ => by
        obtain ⟨e, hp, he, _⟩ := hbranch p
        exact ⟨e, hp, he⟩)).1
  obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVball⟩ :=
    (LocallyConnectedSpace.open_connected_basis y).mem_iff.mp
      (ball_mem_nhds y (half_pos hr))
  choose e ep ef eb using (fun p => hbranch p)
  have hcenter (i : f ⁻¹' {y}) : f i = y := i.2
  have hVtarget (i : f ⁻¹' {y}) : V ⊆ (e i).target := by
    intro z hz
    apply eb i
    rw [hcenter i]
    exact lt_trans (hVball hz) (by linarith : r / 2 < r)
  have hright (p : E) {z : Y} (hz : z ∈ (e p).target) :
      f ((e p).symm z) = z := by
    rw [← ef p]
    exact (e p).right_inv hz
  have hleft (p : E) {q : E} (hq : q ∈ (e p).source) :
      (e p).symm (f q) = q := by
    rw [← ef p]
    exact (e p).left_inv hq
  have hbase (i : f ⁻¹' {y}) : (e i).symm y = i := by
    simpa only [hcenter i] using hleft i (ep i)
  let U : (f ⁻¹' {y}) → Set E := fun i => (e i).source ∩ f ⁻¹' V
  have hUopen (i : f ⁻¹' {y}) : IsOpen (U i) :=
    (e i).open_source.inter (hVo.preimage hf.continuous)
  have hdisjoint : Pairwise (Disjoint on U) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro q hqi hqj
    have hEq : EqOn (e i).symm (e j).symm V :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
        hVc.isPreconnected
        ((e i).continuousOn_invFun.mono (hVtarget i))
        ((e j).continuousOn_invFun.mono (hVtarget j))
        (fun z hz => (hright i (hVtarget i hz)).trans
          (hright j (hVtarget j hz)).symm)
        hqi.2 ((hleft i hqi.1).trans (hleft j hqj.1).symm)
    apply hij
    apply Subtype.ext
    simpa only [hbase] using hEq hyV
  have hexhaustive : f ⁻¹' V ⊆ ⋃ i, U i := by
    intro q hq
    have hVq : V ⊆ (e q).target := by
      intro z hz
      apply eb q
      have hz' : dist z y < r / 2 := hVball hz
      have hq' : dist y (f q) < r / 2 := by
        simpa only [mem_ball, dist_comm] using hVball hq
      exact lt_of_le_of_lt (dist_triangle z y (f q)) (by linarith)
    let i : f ⁻¹' {y} := ⟨(e q).symm y, hright q (hVq hyV)⟩
    have hEq : EqOn (e i).symm (e q).symm V :=
      (T2Space.isSeparatedMap f).eqOn_of_comp_eqOn hf.isLocallyInjective
        hVc.isPreconnected
        ((e i).continuousOn_invFun.mono (hVtarget i))
        ((e q).continuousOn_invFun.mono hVq)
        (fun z hz => (hright i (hVtarget i hz)).trans (hright q (hVq hz)).symm)
        hyV (hbase i)
    have heq : (e i).symm (f q) = q := (hEq hq).trans (hleft q (ep q))
    apply mem_iUnion.mpr
    refine ⟨i, ?_, hq⟩
    rw [← heq]
    exact (e i).map_target (hVtarget i hq)
  refine IsEvenlyCovered.of_trivialization
    (t := hVo.trivializationDiscrete U V ?_ ?_ ?_ hdisjoint hexhaustive) hyV
  · intro i W hWV
    constructor
    · intro hW
      exact (hW.preimage hf.continuous).inter (hUopen i)
    · intro hW
      have himage : f '' (f ⁻¹' W ∩ U i) = W := by
        apply Subset.antisymm
        · rintro _ ⟨q, hq, rfl⟩
          exact hq.1
        · intro z hz
          have hzt : z ∈ (e i).target := hVtarget i (hWV hz)
          refine ⟨(e i).symm z, ⟨?_, ?_, ?_⟩, hright i hzt⟩
          · simpa only [mem_preimage, hright i hzt] using hz
          · exact (e i).map_target hzt
          · simpa only [mem_preimage, hright i hzt] using hWV hz
      rw [← himage]
      exact hf.isOpenMap _ hW
  · intro i p hp q hq hpq
    apply (e i).injOn hp.1 hq.1
    simpa only [ef] using hpq
  · intro i z hz
    have hzt := hVtarget i hz
    refine ⟨(e i).symm z, ⟨(e i).map_target hzt, ?_⟩, hright i hzt⟩
    simpa only [mem_preimage, hright i hzt] using hz
end OMA.UniformDeveloping
namespace OMA.UniformDeveloping
open Set Metric Taghavi.NoEinsteinRoute
open scoped Manifold
theorem isCoveringMap_of_cyclic_equivariance
    {S Y : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S]
    [MetricSpace Y] [LocallyConnectedSpace Y] [PreconnectedSpace Y]
    {f : S × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) :
    IsCoveringMap f := by
  obtain ⟨r, hr, hbranch⟩ :=
    uniform_inverse_radius_of_cyclic_equivariance hf hperiod A hequiv
  exact isCoveringMap_of_uniform_inverse_radius hf
    (surjective_of_cyclic_equivariance hf hperiod A hequiv) hr hbranch
theorem no_compact_simply_connected_cyclic_developing
    {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : S2 × ℝ → Y} (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period) (A : Y ≃ᵢ Y)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) : False := by
  letI : SimplyConnectedSpace S2 := Taghavi.Sphere.simplyConnectedSpace_sphere_three
  letI : SimplyConnectedSpace (S2 × ℝ) := simplyConnected_prod_real
  letI : LocallyPathConnectedSpace S2 := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 2)) S2
  have hcover := isCoveringMap_of_cyclic_equivariance hf hperiod A hequiv
  have hid : IsCoveringMap (id : Y → Y) :=
    isLocalHomeomorph_iff_isCoveringMap.mp (Homeomorph.refl Y).isLocalHomeomorph
  let p : S2 × ℝ := (Classical.choice inferInstance, 0)
  obtain ⟨e⟩ := Taghavi.CoverBridge.exists_homeomorph_of_simplyConnectedCovers
    hcover hid (x₀ := p) (y₀ := f p) rfl
  exact not_compactSpace_sphere_prod_real e.symm.compactSpace
theorem no_spherical_cyclic_developing
    {f : S2 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : IsLocalHomeomorph f)
    {period : ℝ} (hperiod : 0 < period)
    (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ᵢ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hequiv : ∀ s t, f (s, t + period) = A (f (s, t))) : False := by
  letI : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Taghavi.Sphere.simplyConnectedSpace_sphere (by simp)
  letI : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  exact no_compact_simply_connected_cyclic_developing hf hperiod A hequiv
end OMA.UniformDeveloping
namespace OMA.ModelDevelopingBridges
open Bundle Metric Taghavi.NoEinsteinRoute
open scoped Bundle Manifold ContDiff
abbrev SphericalModel := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev EuclideanModel := EuclideanSpace ℝ (Fin 3)
def SphericalDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → SphericalModel, IsLocalHomeomorph dev ∧
      ∃ A : SphericalModel ≃ᵢ SphericalModel,
        ∀ s t, dev (s, t + period) = A (dev (s, t))
def EuclideanDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → EuclideanModel, IsLocalHomeomorph dev ∧
      ∃ (A : EuclideanModel ≃ₗᵢ[ℝ] EuclideanModel) (b : EuclideanModel),
        ∀ s t, dev (s, t + period) = A (dev (s, t)) + b
def HyperbolicDevelopingData : Prop :=
  ∃ period : ℝ, 0 < period ∧
    ∃ dev : S2 × ℝ → OMA.HyperbolicDeveloping.Hyperboloid,
      IsLocalHomeomorph dev ∧
      ∃ A : OMA.HyperbolicDeveloping.Ambient ≃L[ℝ] OMA.HyperbolicDeveloping.Ambient,
        (∀ y z, OMA.HyperbolicDeveloping.H (A y) (A z) =
          OMA.HyperbolicDeveloping.H y z) ∧
        ∀ s t, (dev (s, t + period) : OMA.HyperbolicDeveloping.Ambient) =
          A (dev (s, t))
theorem not_sphericalDevelopingData : ¬ SphericalDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, hequiv⟩
  exact OMA.UniformDeveloping.no_spherical_cyclic_developing hdev hperiod A hequiv
theorem not_euclideanDevelopingData : ¬ EuclideanDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, b, hequiv⟩
  exact OMA.FlatSpaceForm.no_affine_euclidean_developing
    (by simp [EuclideanModel]) hperiod hdev A b hequiv
theorem not_hyperbolicDevelopingData : ¬ HyperbolicDevelopingData := by
  rintro ⟨period, hperiod, dev, hdev, A, hH, hequiv⟩
  exact OMA.HyperbolicDeveloping.no_lorentz_hyperbolic_developing
    hperiod hdev A hH hequiv
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [ChartedSpace H S2S1] [IsManifold I ∞ S2S1]
section FixedMetric
variable [RiemannianBundle (fun q : S2S1 => TangentSpace I q)]
  [IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q)]
def ModelDevelopingClaim (_hdim : Module.finrank ℝ E = 3) : Prop :=
  (∀ κ : ℝ, 0 < κ →
    OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I κ →
    SphericalDevelopingData) ∧
  (OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I 0 →
    EuclideanDevelopingData) ∧
  (∀ κ : ℝ, κ < 0 →
    OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) I κ →
    HyperbolicDevelopingData)
theorem not_einstein_of_model_developing_claim
    (hdim : Module.finrank ℝ E = 3) (hdev : ModelDevelopingClaim I hdim) :
    ¬ OMA.S_mo_473763.einstein (M := S2S1) I := by
  rintro ⟨c, hc⟩
  have hκ := OMA.S_mo_473763.hasConstantCurvatureTensor_of_ricci_eq I hdim c hc
  rcases lt_trichotomy (c / 2) 0 with hneg | hzero | hpos
  · exact not_hyperbolicDevelopingData (hdev.2.2 (c / 2) hneg hκ)
  · exact not_euclideanDevelopingData (hdev.2.1 (by simpa only [hzero] using hκ))
  · exact not_sphericalDevelopingData (hdev.1 (c / 2) hpos hκ)
end FixedMetric
def ModelDevelopingBridges (hdim : Module.finrank ℝ E = 3) : Prop :=
  ∀ g : RiemannianBundle (fun q : S2S1 => TangentSpace I q),
    letI := g
    ∀ hg : IsContMDiffRiemannianBundle I ∞ E (fun q : S2S1 => TangentSpace I q),
      letI := hg
      ModelDevelopingClaim I hdim
theorem not_admitsEinsteinMetric_of_model_developing_bridges
    (hdim : Module.finrank ℝ E = 3) (hdev : ModelDevelopingBridges I hdim) :
    ¬ OMA.S_mo_473763.admitsEinsteinMetric (M := S2S1) I := by
  rintro ⟨g, hg, he⟩
  letI := g
  letI := hg
  exact not_einstein_of_model_developing_claim I hdim (hdev g hg) he
end OMA.ModelDevelopingBridges
end
end
noncomputable section
open scoped ContDiff
local instance (priority := 1001) {G : Type*} [NormedAddCommGroup G] :
    AddCommGroup G := NormedAddCommGroup.toAddCommGroup

local instance (priority := 1001) {G : Type*} [AddCommGroup G] :
    AddCommMonoid G := AddCommGroup.toAddCommMonoid
namespace OMA.FlatFrameAnalysis
variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem contDiff_parallelFrame [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] (V →L[ℝ] V)} {P : E → V →L[ℝ] V}
    (hA : ContDiff ℝ ∞ A) (hP : Differentiable ℝ P)
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x)) :
    ContDiff ℝ ∞ P := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hP.continuous
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one]
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨hP, by simp, ?_⟩
      intro u
      have heq : (fun x => fderiv ℝ P x u) =
          fun x => -(A x u).comp (P x) := funext fun x => hparallel x u
      rw [heq]
      exact (((contDiff_infty.mp hA n).clm_apply contDiff_const).clm_comp ih).neg
end OMA.FlatFrameAnalysis
end
noncomputable section
open Set
open scoped NNReal
namespace OMA.FlatFrameAnalysis
variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem linearODE_eq_zero_of_terminal_zero
    {B : ℝ → V →L[ℝ] V} {f : ℝ → V}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (B t (f t)) t)
    (hterminal : f 1 = 0) : f 0 = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Ioc (0 : ℝ) 1,
      LipschitzOnWith K (B t) univ := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := B t) (K := K)
      ((hC t (Ioc_subset_Icc_self ht)).trans (le_max_left C 0))).lipschitzOnWith
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have heq := ODE_solution_unique_of_mem_Icc_left
    (v := fun t v => B t v) (s := fun _ => univ) (K := K)
    (f := f) (g := fun _ => (0 : V)) hLip hcont
    (fun t ht => (hf t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : V)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hterminal
  exact heq (by simp)
theorem isUnit_of_normalized_linearODE [CompleteSpace V] [FiniteDimensional ℝ V]
    {B : ℝ → V →L[ℝ] V} {P : ℝ → V →L[ℝ] V}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1))
    (hP : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt P ((B t).comp (P t)) t)
    (hzero : P 0 = ContinuousLinearMap.id ℝ V) :
    IsUnit (P 1) := by
  have hker : ∀ v : V, P 1 v = 0 → v = 0 := by
    intro v hv
    have heq := linearODE_eq_zero_of_terminal_zero hB
      (f := fun t => P t v)
      (fun t ht => by
        simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
          (hP t ht).clm_apply (hasDerivAt_const t v)) hv
    simpa only [hzero, ContinuousLinearMap.id_apply] using heq
  have hinj : Function.Injective (P 1) := by
    intro u v huv
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, huv, sub_self]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
theorem isUnit_parallelFrame [CompleteSpace V] [FiniteDimensional ℝ V]
    {A : E → E →L[ℝ] (V →L[ℝ] V)} {P : E → V →L[ℝ] V}
    (hA : Continuous A) (hP : Differentiable ℝ P)
    (hzero : P 0 = ContinuousLinearMap.id ℝ V)
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (x : E) : IsUnit (P x) := by
  have hB : ContinuousOn (fun t : ℝ => -(A (t • x) x)) (Icc (0 : ℝ) 1) :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).neg.continuousOn
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => P (s • x))
        ((-(A (t • x) x)).comp (P (t • x))) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const x
    have hd := (hP (t • x)).hasFDerivAt.comp_hasDerivAt t ht
    simpa only [Function.comp_def, hparallel, ContinuousLinearMap.neg_comp] using hd
  have hz : (fun t : ℝ => P (t • x)) 0 = ContinuousLinearMap.id ℝ V := by
    simpa only [zero_smul] using hzero
  simpa only [one_smul] using isUnit_of_normalized_linearODE hB hD hz
end OMA.FlatFrameAnalysis
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace OMA.FlatFrameAnalysis
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem linearIntegral_eq_zero
    {B : ℝ → F →L[ℝ] F} {f : ℝ → F}
    (hB : Continuous B) (hf : Continuous f)
    (heq : ∀ t, f t = ∫ s in (0 : ℝ)..t, B s (f s)) :
    f 1 = 0 := by
  have hi : Continuous (fun s => B s (f s)) := hB.clm_apply hf
  have hd (t : ℝ) : HasDerivAt f (B t (f t)) t := by
    apply (intervalIntegral.integral_hasDerivAt_right
      (hi.intervalIntegrable 0 t)
      hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall heq
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hB.continuousOn : ContinuousOn B (Icc (0 : ℝ) 1))
  let K : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (B t) univ := by
    intro t ht
    exact (ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := B t) (K := K)
      ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left C 0))).lipschitzOnWith
  have hzero : f 0 = 0 := by simpa only [intervalIntegral.integral_same] using heq 0
  have hsame := ODE_solution_unique_of_mem_Icc_right
    (v := fun t v => B t v) (s := fun _ => univ) (K := K)
    (f := f) (g := fun _ => (0 : F)) hLip hf.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt) (fun _ _ => mem_univ _)
    continuousOn_const
    (fun t _ => by simpa only [map_zero] using
      (hasDerivAt_const t (0 : F)).hasDerivWithinAt)
    (fun _ _ => mem_univ _) hzero
  exact hsame (by simp)
theorem radialIntegral_eq_zero
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {Q : E → F}
    (hA : Continuous A) (hQ : Continuous Q)
    (heq : ∀ x, Q x = -∫ t in (0 : ℝ)..1,
      t • ((A (t • x) x) (Q (t • x)))) :
    ∀ x, Q x = 0 := by
  intro x
  let f : ℝ → F := fun s => s • Q (s • x)
  let B : ℝ → F →L[ℝ] F := fun s => -(A (s • x) x)
  let g : ℝ → F := fun s => A (s • x) x (s • Q (s • x))
  have hscale (s : ℝ) : f s = -∫ r in (0 : ℝ)..s, g r := by
    change s • Q (s • x) = _
    rw [heq (s • x), smul_neg]
    congr 1
    calc
      s • (∫ t in (0 : ℝ)..1,
          t • ((A (t • (s • x)) (s • x)) (Q (t • (s • x)))))
          = s • (∫ t in (0 : ℝ)..1, g (s * t)) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro t _
        simp [g, smul_smul, mul_comm]
      _ = ∫ r in (0 : ℝ)..s, g r := by
        simpa only [mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left g s (a := 0) (b := 1)
  have hf : Continuous f :=
    continuous_id.smul (hQ.comp (continuous_id.smul continuous_const))
  have hB : Continuous B :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).neg
  have hfEq (s : ℝ) : f s = ∫ r in (0 : ℝ)..s, B r (f r) := by
    rw [hscale s, ← intervalIntegral.integral_neg]
    rfl
  have hzero := linearIntegral_eq_zero hB hf hfEq
  simpa only [f, one_smul] using hzero
theorem radialFixedPoint_hasDerivAt
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {P : E → F} {c : F}
    (hA : Continuous A) (hP : Continuous P)
    (heq : ∀ x, P x = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (P (t • x))) (x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => P (s • x))
      (-(A (t • x) x) (P (t • x))) t := by
  let g : ℝ → F := fun r => A (r • x) x (P (r • x))
  have hg : Continuous g :=
    ((hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const).clm_apply
      (hP.comp (continuous_id.smul continuous_const))
  have hscale (s : ℝ) : P (s • x) = c - ∫ r in (0 : ℝ)..s, g r := by
    rw [heq (s • x)]
    congr 1
    calc
      (∫ r in (0 : ℝ)..1, (A (r • (s • x)) (s • x)) (P (r • (s • x))))
          = ∫ r in (0 : ℝ)..1, s • g (s * r) := by
        apply intervalIntegral.integral_congr
        intro r _
        simp [g, smul_smul, mul_comm]
      _ = s • ∫ r in (0 : ℝ)..1, g (s * r) :=
        intervalIntegral.integral_smul s _
      _ = ∫ r in (0 : ℝ)..s, g r := by
        simpa only [mul_zero, mul_one] using
          intervalIntegral.smul_integral_comp_mul_left g s (a := 0) (b := 1)
  have hd := (hasDerivAt_const t c).sub
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt)
  have hd' : HasDerivAt (fun s : ℝ => c - ∫ r in (0 : ℝ)..s, g r)
      (-(A (t • x) x) (P (t • x))) t := by
    simpa only [zero_sub, g, Pi.sub_def] using hd
  exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall hscale)
theorem radialFixedPoint_fderiv
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {P : E → F} {c : F}
    (hA : Continuous A) (hP : Differentiable ℝ P)
    (heq : ∀ x, P x = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (P (t • x))) (x : E) (t : ℝ) :
    fderiv ℝ P (t • x) x = -(A (t • x) x) (P (t • x)) := by
  have ht : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  exact ((hP (t • x)).hasFDerivAt.comp_hasDerivAt t ht).unique
    (radialFixedPoint_hasDerivAt hA hP.continuous heq x t)
end OMA.FlatFrameAnalysis
end
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace OMA.FlatFrameAnalysis
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
theorem hasSum_unitIntervalIntegral_of_bound
    {f : ℕ → ℝ → F} {g : ℝ → F} {b : ℕ → ℝ}
    (hf : ∀ n, Continuous (f n)) (hb : Summable b)
    (hbound : ∀ n t, t ∈ Icc (0 : ℝ) 1 → ‖f n t‖ ≤ b n)
    (hsum : ∀ t ∈ Icc (0 : ℝ) 1, HasSum (fun n => f n t) (g t)) :
    HasSum (fun n => ∫ t in (0 : ℝ)..1, f n t)
      (∫ t in (0 : ℝ)..1, g t) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => b n)
  · intro n
    exact (hf n).aestronglyMeasurable
  · intro n
    exact Filter.Eventually.of_forall fun t ht => hbound n t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        using Ioc_subset_Icc_self ht)
  · exact Filter.Eventually.of_forall fun _ _ => hb
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun t ht => hsum t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
        using Ioc_subset_Icc_self ht)
theorem radialSeries_fixedPoint
    {A : E → E →L[ℝ] (F →L[ℝ] F)} {p : ℕ → E → F} {c : F}
    (hA : Continuous A) (hp : ∀ n, Continuous (p n))
    (hzero : ∀ x, p 0 x = c)
    (hstep : ∀ n x, p (n + 1) x = -∫ t in (0 : ℝ)..1,
      (A (t • x) x) (p n (t • x)))
    (hbound : ∀ x, ∃ b : ℕ → ℝ, Summable b ∧
      ∀ n t, t ∈ Icc (0 : ℝ) 1 → ‖p n (t • x)‖ ≤ b n) :
    ∀ x, (∑' n, p n x) = c - ∫ t in (0 : ℝ)..1,
      (A (t • x) x) (∑' n, p n (t • x)) := by
  intro x
  obtain ⟨b, hb, hbnd⟩ := hbound x
  have hpath : Continuous (fun t : ℝ => A (t • x) x) :=
    (hA.comp (continuous_id.smul continuous_const)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hpath.continuousOn : ContinuousOn (fun t : ℝ => A (t • x) x) (Icc (0 : ℝ) 1))
  let K : ℝ := max C 0
  have hK : 0 ≤ K := le_max_right C 0
  have hKbnd : ∀ t ∈ Icc (0 : ℝ) 1, ‖A (t • x) x‖ ≤ K :=
    fun t ht => (hC t ht).trans (le_max_left C 0)
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Summable (fun n => p n (t • x)) :=
    hb.of_norm_bounded (fun n => hbnd n t ht)
  have hsx : Summable (fun n => p n x) := by
    simpa only [one_smul] using hs 1 (by simp)
  have hint : HasSum
      (fun n => ∫ t in (0 : ℝ)..1, A (t • x) x (p n (t • x)))
      (∫ t in (0 : ℝ)..1, A (t • x) x (∑' n, p n (t • x))) := by
    apply hasSum_unitIntervalIntegral_of_bound
      (b := fun n => K * b n)
      (fun n => hpath.clm_apply ((hp n).comp (continuous_id.smul continuous_const)))
      (hb.mul_left K)
    · intro n t ht
      exact ((A (t • x) x).le_opNorm (p n (t • x))).trans
        (mul_le_mul (hKbnd t ht) (hbnd n t ht) (norm_nonneg _) hK)
    · intro t ht
      exact (hs t ht).hasSum.mapL (A (t • x) x)
  have htail : HasSum (fun n => p (n + 1) x)
      (-(∫ t in (0 : ℝ)..1, A (t • x) x (∑' n, p n (t • x)))) := by
    simpa only [hstep] using hint.neg
  rw [hsx.tsum_eq_zero_add, hzero x, htail.tsum_eq, sub_eq_add_neg]
end OMA.FlatFrameAnalysis
end
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]
theorem exists_bound_closedBall_unitInterval (f : E × ℝ → F)
    (hf : Continuous f) (x : E) :
    ∃ C : ℝ, ∀ y ∈ closedBall x 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖f (y, t)‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod isCompact_Icc).exists_bound_of_continuousOn
      hf.continuousOn
  exact ⟨C, fun y hy t ht => hC (y, t) ⟨hy, ht⟩⟩
theorem continuous_unitIntervalIntegral (f : E × ℝ → F) (hf : Continuous f) :
    Continuous (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨C, hC⟩ := exists_bound_closedBall_unitInterval f hf x
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ => C)
  · exact Filter.Eventually.of_forall (fun y =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [closedBall_mem_nhds x (show (0 : ℝ) < 1 by exact zero_lt_one)]
      with y hy
    exact Filter.Eventually.of_forall (fun t ht => hC y hy t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
          using Ioc_subset_Icc_self ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ =>
      (hf.comp (continuous_id.prodMk continuous_const)).continuousAt)
theorem hasFDerivAt_unitIntervalIntegral
    (f : E × ℝ → F) (f' : E × ℝ → E →L[ℝ] F)
    (hf : Continuous f) (hf' : Continuous f')
    (hder : ∀ x t, HasFDerivAt (fun y => f (y, t)) (f' (x, t)) x)
    (x : E) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1, f' (x, t)) x := by
  obtain ⟨C, hC⟩ := exists_bound_closedBall_unitInterval f' hf' x
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := closedBall x 1) (F' := fun y t => f' (y, t)) (bound := fun _ => C)
  · exact closedBall_mem_nhds x zero_lt_one
  · exact Filter.Eventually.of_forall (fun y =>
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hf'.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t ht y hy => hC y hy t
      (by simpa only [min_eq_left zero_le_one, max_eq_right zero_le_one]
          using Ioc_subset_Icc_self ht))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t _ y _ => hder y t)
theorem contDiff_one_unitIntervalIntegral (f : E × ℝ → F)
    (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  let f' : E × ℝ → E →L[ℝ] F :=
    fun p => (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hf' : Continuous f' :=
    (hf.continuous_fderiv (by decide)).clm_comp continuous_const
  refine contDiff_one_iff_hasFDerivAt.mpr
    ⟨fun x => ∫ t in (0 : ℝ)..1, f' (x, t),
      continuous_unitIntervalIntegral f' hf', ?_⟩
  intro x
  apply hasFDerivAt_unitIntervalIntegral f f' hf.continuous hf'
  intro y t
  have hpair : HasFDerivAt (fun z : E => (z, t))
      (ContinuousLinearMap.inl ℝ E ℝ) y := by
    exact ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) t y)).congr_fderiv (by ext z <;> rfl)
  simpa only [f', Function.comp_def] using
    (((hf.differentiable (by decide)) (y, t)).hasFDerivAt.comp y hpair)
theorem contDiffOn_one_tsum {ι : Type*} {s : Set E}
    {f : ι → E → F} {f' : ι → E → E →L[ℝ] F} {b : ι → ℝ} {x₀ : E}
    (hs : IsOpen s) (hconn : IsPreconnected s) (hb : Summable b)
    (hder : ∀ n x, x ∈ s → HasFDerivAt (f n) (f' n x) x)
    (hcont : ∀ n, ContinuousOn (f' n) s)
    (hbound : ∀ n x, x ∈ s → ‖f' n x‖ ≤ b n)
    (hx₀ : x₀ ∈ s) (hbase : Summable (fun n => f n x₀)) :
    ContDiffOn ℝ 1 (fun x => ∑' n, f n x) s ∧
      ∀ x ∈ s, HasFDerivAt (fun y => ∑' n, f n y) (∑' n, f' n x) x := by
  have hd : ∀ x ∈ s,
      HasFDerivAt (fun y => ∑' n, f n y) (∑' n, f' n x) x :=
    fun x hx => hasFDerivAt_tsum_of_isPreconnected hb hs hconn
      hder hbound hx₀ hbase hx
  refine ⟨?_, hd⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs.uniqueDiffOn]
  refine ⟨by simp, (fun x => ∑' n, f' n x), ?_,
    fun x hx => (hd x hx).hasFDerivWithinAt⟩
  exact contDiffOn_zero.mpr (continuousOn_tsum hcont hb hbound)
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
abbrev End := V →L[ℝ] V
abbrev OneForm := E → E →L[ℝ] End (V := V)
def picardStep (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x : E) : End (V := V) :=
  -∫ t in (0 : ℝ)..1, (A (t • x) x).comp (p (t • x))
theorem contDiff_one_picardStep
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) :
    ContDiff ℝ 1 (picardStep A p) := by
  have hradial : ContDiff ℝ 1 (fun q : E × ℝ => q.2 • q.1) :=
    contDiff_snd.smul contDiff_fst
  have hInt : ContDiff ℝ 1
      (fun q : E × ℝ => (A (q.2 • q.1) q.1).comp (p (q.2 • q.1))) :=
    ((hA.comp hradial).clm_apply contDiff_fst).clm_comp (hp.comp hradial)
  exact (contDiff_one_unitIntervalIntegral _ hInt).neg
def coefficientDerivative (A : OneForm (E := E) (V := V)) (x : E) (t : ℝ) :
    E →L[ℝ] End (V := V) :=
  A (t • x) + t • (fderiv ℝ A (t • x)).flip x
def picardIntegrandDerivative (A : OneForm (E := E) (V := V))
    (p : E → End (V := V)) (x : E) (t : ℝ) : E →L[ℝ] End (V := V) :=
  (compL ℝ V V V (A (t • x) x)).comp (t • fderiv ℝ p (t • x)) +
    ((compL ℝ V V V).flip (p (t • x))).comp (coefficientDerivative A x t)
theorem hasFDerivAt_coefficient
    (A : OneForm (E := E) (V := V)) (hA : ContDiff ℝ 1 A) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => A (t • y) y) (coefficientDerivative A x t) x := by
  have hradial := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t
  have hcomp := (((hA.differentiable (by decide)) (t • x)).hasFDerivAt.comp x
    hradial).clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  apply hcomp.congr_fderiv
  ext u v
  simp [coefficientDerivative]
theorem hasFDerivAt_picardIntegrand
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) (t : ℝ) :
    HasFDerivAt (fun y => (A (t • y) y).comp (p (t • y)))
      (picardIntegrandDerivative A p x t) x := by
  have hpcomp := ((hp.differentiable (by decide)) (t • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t)
  have hpcomp' : HasFDerivAt (fun y => p (t • y))
      (t • fderiv ℝ p (t • x)) x := by
    apply hpcomp.congr_fderiv
    ext u v
    simp
  exact (hasFDerivAt_coefficient A hA x t).clm_comp hpcomp'
theorem hasFDerivAt_picardStep
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) :
    HasFDerivAt (picardStep A p)
      (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
  let integrand : E × ℝ → End (V := V) :=
    fun q => (A (q.2 • q.1) q.1).comp (p (q.2 • q.1))
  have hradial : ContDiff ℝ 1 (fun q : E × ℝ => q.2 • q.1) :=
    contDiff_snd.smul contDiff_fst
  have hInt : ContDiff ℝ 1 integrand :=
    ((hA.comp hradial).clm_apply contDiff_fst).clm_comp (hp.comp hradial)
  have hInt' : Continuous (fun q : E × ℝ => picardIntegrandDerivative A p q.1 q.2) := by
    have heq : (fun q : E × ℝ => picardIntegrandDerivative A p q.1 q.2) =
        (fun q => (fderiv ℝ integrand q).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
      funext q
      have hpair : HasFDerivAt (fun z : E => (z, q.2))
          (ContinuousLinearMap.inl ℝ E ℝ) q.1 := by
        exact ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1)).congr_fderiv (by ext z <;> rfl)
      have hpartial := (((hInt.differentiable (by decide)) q).hasFDerivAt.comp q.1 hpair)
      have hpartial' : HasFDerivAt
          (fun y => (A (q.2 • y) y).comp (p (q.2 • y)))
          ((fderiv ℝ integrand q).comp (ContinuousLinearMap.inl ℝ E ℝ)) q.1 := by
        simpa only [integrand, Function.comp_def] using hpartial
      exact (hasFDerivAt_picardIntegrand A p hA hp q.1 q.2).unique hpartial'
    rw [heq]
    exact (hInt.continuous_fderiv (by decide)).clm_comp continuous_const
  exact (hasFDerivAt_unitIntervalIntegral _ _ hInt.continuous hInt'
    (fun y t => hasFDerivAt_picardIntegrand A p hA hp y t) x).neg
theorem picardIntegrandDerivative_apply
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x u : E) (t : ℝ) :
    picardIntegrandDerivative A p x t u =
      (A (t • x) u + t • (fderiv ℝ A (t • x) u) x).comp (p (t • x)) +
        t • (A (t • x) x).comp (fderiv ℝ p (t • x) u) := by
  simp [picardIntegrandDerivative, coefficientDerivative, add_comm]
def picardTerm (A : OneForm (E := E) (V := V)) : ℕ → E → End (V := V)
  | 0 => fun _ => ContinuousLinearMap.id ℝ V
  | n + 1 => picardStep A (picardTerm A n)
theorem contDiff_one_picardTerm
    (A : OneForm (E := E) (V := V)) (hA : ContDiff ℝ 1 A) (n : ℕ) :
    ContDiff ℝ 1 (picardTerm A n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih => exact contDiff_one_picardStep A _ hA ih
@[simp] theorem picardTerm_succ_zero
    (A : OneForm (E := E) (V := V)) (n : ℕ) : picardTerm A (n + 1) 0 = 0 := by
  simp [picardTerm, picardStep]
theorem norm_picardTerm_le
    (A : OneForm (E := E) (V := V)) {M R : ℝ} (hM : 0 ≤ M)
    (hA : ∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M) (n : ℕ) :
    ∀ x : E, ‖x‖ ≤ R →
      ‖picardTerm A n x‖ ≤ (M * ‖x‖) ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro x hx
      simpa [picardTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))
  | succ n ih =>
      intro x hx
      let C : ℝ := (M * ‖x‖) ^ (n + 1) / (Nat.factorial n : ℝ)
      have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖(A (t • x) x).comp (picardTerm A n (t • x))‖ ≤ C * t ^ n := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have htx : ‖t • x‖ ≤ R := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
        have hcoef : ‖A (t • x) x‖ ≤ M * ‖x‖ :=
          ((A (t • x)).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hA (t • x) htx) (norm_nonneg x))
        calc
          ‖(A (t • x) x).comp (picardTerm A n (t • x))‖
              ≤ ‖A (t • x) x‖ * ‖picardTerm A n (t • x)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (M * ‖x‖) * ((M * ‖t • x‖) ^ n / (Nat.factorial n : ℝ)) :=
            mul_le_mul hcoef (ih (t • x) htx) (norm_nonneg _)
              (mul_nonneg hM (norm_nonneg x))
          _ = C * t ^ n := by
            simp only [C, norm_smul, Real.norm_of_nonneg ht0, mul_pow, pow_succ]
            ring
      calc
        ‖picardTerm A (n + 1) x‖
            = ‖∫ t in (0 : ℝ)..1,
                (A (t • x) x).comp (picardTerm A n (t • x))‖ := by
          simp only [picardTerm, picardStep, norm_neg]
        _ ≤ ∫ t in (0 : ℝ)..1, C * t ^ n :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hbound)
            ((continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _)
        _ = C / (n + 1) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp [div_eq_mul_inv]
        _ = (M * ‖x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          simp only [C, div_div, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one, mul_comm]
end Mo473763.RadialPicard
end
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local instance : NormedAddCommGroup (E →L[ℝ] (V →L[ℝ] V)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] (V →L[ℝ] V)) :=
  ContinuousLinearMap.toNormedSpace
theorem norm_picardIntegrandDerivative_le
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (p : E → V →L[ℝ] V)
    {M L R a b t : ℝ} (x : E)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hx : ‖x‖ ≤ R)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : ‖A (t • x)‖ ≤ M) (hdA : ‖fderiv ℝ A (t • x)‖ ≤ L)
    (hp : ‖p (t • x)‖ ≤ a) (hdp : ‖fderiv ℝ p (t • x)‖ ≤ b) :
    ‖picardIntegrandDerivative A p x t‖ ≤
      (M + R * L) * a + t * M * ‖x‖ * b := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have ha : 0 ≤ a := (norm_nonneg (p (t • x))).trans hp
  have hb : 0 ≤ b := (norm_nonneg (fderiv ℝ p (t • x))).trans hdp
  have hC : 0 ≤ M + R * L := add_nonneg hM (mul_nonneg hR hL)
  have hcoef : ‖A (t • x) x‖ ≤ M * ‖x‖ :=
    ((A (t • x)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hflip : ‖(fderiv ℝ A (t • x)).flip x‖ ≤ L * ‖x‖ := by
    apply ((fderiv ℝ A (t • x)).flip.le_opNorm x).trans
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right hdA (norm_nonneg x)
  have hcoefD : ‖coefficientDerivative A x t‖ ≤ M + R * L := by
    unfold coefficientDerivative
    apply (norm_add_le _ _).trans
    apply add_le_add hA
    rw [norm_smul, Real.norm_of_nonneg ht0]
    calc
      t * ‖(fderiv ℝ A (t • x)).flip x‖ ≤ t * (L * ‖x‖) :=
        mul_le_mul_of_nonneg_left hflip ht0
      _ ≤ L * ‖x‖ := by
        simpa using mul_le_mul_of_nonneg_right ht1 (mul_nonneg hL (norm_nonneg x))
      _ ≤ L * R := mul_le_mul_of_nonneg_left hx hL
      _ = R * L := mul_comm _ _
  have hleft : ‖compL ℝ V V V (A (t • x) x)‖ ≤ M * ‖x‖ := by
    apply ((compL ℝ V V V).le_opNorm (A (t • x) x)).trans
    exact ((mul_le_mul_of_nonneg_right (norm_compL_le (𝕜 := ℝ) (E := V)
      (Fₗ := V) (Gₗ := V)) (norm_nonneg _)).trans_eq (one_mul _)).trans hcoef
  have hright : ‖(compL ℝ V V V).flip (p (t • x))‖ ≤ a := by
    apply ((compL ℝ V V V).flip.le_opNorm (p (t • x))).trans
    rw [ContinuousLinearMap.opNorm_flip]
    exact ((mul_le_mul_of_nonneg_right (norm_compL_le (𝕜 := ℝ) (E := V)
      (Fₗ := V) (Gₗ := V)) (norm_nonneg _)).trans_eq (one_mul _)).trans hp
  have hderP : ‖t • fderiv ℝ p (t • x)‖ ≤ t * b := by
    rw [norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hdp ht0
  calc
    ‖picardIntegrandDerivative A p x t‖
        ≤ ‖(compL ℝ V V V (A (t • x) x)).comp (t • fderiv ℝ p (t • x))‖ +
            ‖((compL ℝ V V V).flip (p (t • x))).comp (coefficientDerivative A x t)‖ :=
      norm_add_le _ _
    _ ≤ ‖compL ℝ V V V (A (t • x) x)‖ * ‖t • fderiv ℝ p (t • x)‖ +
          ‖(compL ℝ V V V).flip (p (t • x))‖ * ‖coefficientDerivative A x t‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ ≤ (M * ‖x‖) * (t * b) + a * (M + R * L) :=
      add_le_add
        (mul_le_mul hleft hderP (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)))
        (mul_le_mul hright hcoefD (norm_nonneg _) ha)
    _ = (M + R * L) * a + t * M * ‖x‖ * b := by ring
theorem norm_fderiv_picardTerm_succ_le
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A)
    {M L R : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hAb : ∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M)
    (hdAb : ∀ y : E, ‖y‖ ≤ R → ‖fderiv ℝ A y‖ ≤ L)
    (n : ℕ) :
    ∀ x : E, ‖x‖ ≤ R →
      ‖fderiv ℝ (picardTerm A (n + 1)) x‖ ≤
        (M + R * L) * (M * ‖x‖) ^ n / (Nat.factorial n : ℝ) := by
  induction n with
  | zero =>
      intro x hx
      change ‖fderiv ℝ (picardStep A (picardTerm A 0)) x‖ ≤ _
      rw [(hasFDerivAt_picardStep A _ hA (contDiff_one_picardTerm A hA 0) x).fderiv,
        norm_neg]
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
      calc
        ‖∫ t in (0 : ℝ)..1, picardIntegrandDerivative A (picardTerm A 0) x t‖
            ≤ ∫ _t in (0 : ℝ)..1, M + R * L := by
          apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall ?_) intervalIntegrable_const
          intro t ht
          have htx : ‖t • x‖ ≤ R := by
            rw [norm_smul, Real.norm_of_nonneg ht.1.le]
            exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
          have hbound := norm_picardIntegrandDerivative_le A (picardTerm A 0) x
            hM hL hx ht.1.le ht.2 (hAb _ htx) (hdAb _ htx)
            (a := 1) (b := 0)
            (by simpa [picardTerm] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V)))
            (by simp [picardTerm])
          simpa using hbound
        _ = M + R * L := by simp
  | succ n ih =>
      intro x hx
      let C : ℝ := (M + R * L) * (M * ‖x‖) ^ (n + 1) * (n + 2) /
        (Nat.factorial (n + 1) : ℝ)
      have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖ ≤
            C * t ^ (n + 1) := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1.le
        have htx : ‖t • x‖ ≤ R := by
          rw [norm_smul, Real.norm_of_nonneg ht0]
          exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)).trans (by simpa using hx)
        calc
          ‖picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖
              ≤ (M + R * L) *
                  ((M * ‖t • x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) +
                t * M * ‖x‖ *
                  ((M + R * L) * (M * ‖t • x‖) ^ n / (Nat.factorial n : ℝ)) :=
            norm_picardIntegrandDerivative_le A _ x hM hL hx ht0 ht.2
              (hAb _ htx) (hdAb _ htx)
              (norm_picardTerm_le A hM hAb (n + 1) _ htx) (ih _ htx)
          _ = C * t ^ (n + 1) := by
            have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            simp only [C, norm_smul, Real.norm_of_nonneg ht0, mul_pow, pow_succ,
              Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp
            <;> ring
      change ‖fderiv ℝ (picardStep A (picardTerm A (n + 1))) x‖ ≤ _
      rw [(hasFDerivAt_picardStep A _ hA (contDiff_one_picardTerm A hA (n + 1)) x).fderiv,
        norm_neg]
      calc
        ‖∫ t in (0 : ℝ)..1, picardIntegrandDerivative A (picardTerm A (n + 1)) x t‖
            ≤ ∫ t in (0 : ℝ)..1, C * t ^ (n + 1) :=
          intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall hbound)
            ((continuous_const.mul (continuous_id.pow (n + 1))).intervalIntegrable _ _)
        _ = C / ((n : ℝ) + 2) := by
          rw [intervalIntegral.integral_const_mul, integral_pow]
          simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add, Nat.cast_one]
          ring
        _ = (M + R * L) * (M * ‖x‖) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          have hfn : (Nat.factorial (n + 1) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
          have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
          dsimp only [C]
          field_simp
theorem exists_nonneg_radial_bounds
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (R : ℝ) :
    ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧
      (∀ y : E, ‖y‖ ≤ R → ‖A y‖ ≤ M) ∧
      (∀ y : E, ‖y‖ ≤ R → ‖fderiv ℝ A y‖ ≤ L) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
    (hA.continuous_fderiv (by decide)).continuousOn
  refine ⟨max M 0, max L 0, le_max_right _ _, le_max_right _ _, ?_, ?_⟩
  · intro y hy
    exact (hM y (by simpa using hy)).trans (le_max_left _ _)
  · intro y hy
    exact (hL y (by simpa using hy)).trans (le_max_left _ _)
theorem summable_picardTerm
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (x : E) :
    Summable (fun n => picardTerm A n x) := by
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA ‖x‖
  exact Summable.of_norm_bounded (Real.summable_pow_div_factorial (M * ‖x‖))
    (fun n => norm_picardTerm_le A hM hAb n x le_rfl)
theorem exists_summable_picardTerm_radial_bound
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) (x : E) :
    ∃ b : ℕ → ℝ, Summable b ∧
      ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, ‖picardTerm A n (t • x)‖ ≤ b n := by
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA ‖x‖
  refine ⟨fun n => (M * ‖x‖) ^ n / (Nat.factorial n : ℝ),
    Real.summable_pow_div_factorial (M * ‖x‖), ?_⟩
  intro n t ht
  have htx : ‖t • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    simpa using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
  apply (norm_picardTerm_le A hM hAb n (t • x) htx).trans
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg _))
      (mul_le_mul_of_nonneg_left htx hM) n) (Nat.cast_nonneg _)
def radialSum (A : E → E →L[ℝ] (V →L[ℝ] V)) (x : E) : V →L[ℝ] V :=
  ∑' n, picardTerm A n x
@[simp] theorem radialSum_zero (A : E → E →L[ℝ] (V →L[ℝ] V)) :
    radialSum A 0 = ContinuousLinearMap.id ℝ V := by
  unfold radialSum
  rw [tsum_eq_single (0 : ℕ)]
  · rfl
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n => exact picardTerm_succ_zero A n
theorem contDiff_one_radialSum
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (radialSum A) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let R : ℝ := ‖x‖ + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨M, L, hM, hL, hAb, hdAb⟩ := exists_nonneg_radial_bounds A hA R
  let b : ℕ → ℝ
    | 0 => 0
    | n + 1 => (M + R * L) * (M * R) ^ n / (Nat.factorial n : ℝ)
  have hb : Summable b := by
    apply (summable_nat_add_iff 1).mp
    simpa only [b, mul_div_assoc] using
      (Real.summable_pow_div_factorial (M * R)).mul_left (M + R * L)
  have hbound : ∀ n y, y ∈ ball (0 : E) R → ‖fderiv ℝ (picardTerm A n) y‖ ≤ b n := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
    cases n with
    | zero => simp [picardTerm, b]
    | succ n =>
        apply (norm_fderiv_picardTerm_succ_le A hA hM hL hAb hdAb n y hyR).trans
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg hM (norm_nonneg y))
              (mul_le_mul_of_nonneg_left hyR hM) n)
            (add_nonneg hM (mul_nonneg hR.le hL))) (Nat.cast_nonneg _)
  have hlocal : ContDiffOn ℝ 1 (radialSum A) (ball (0 : E) R) :=
    (contDiffOn_one_tsum isOpen_ball (convex_ball (0 : E) R).isPreconnected hb
      (fun n y _ => ((contDiff_one_picardTerm A hA n).differentiable (by decide) y).hasFDerivAt)
      (fun n => ((contDiff_one_picardTerm A hA n).continuous_fderiv (by decide)).continuousOn)
      hbound (by simpa using hR) (summable_picardTerm A hA 0)).1
  exact hlocal.contDiffAt (isOpen_ball.mem_nhds
    (by simpa only [mem_ball, dist_zero_right, R] using lt_add_one ‖x‖))
end Mo473763.RadialPicard
end
noncomputable section
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped Topology Interval ContDiff
namespace Mo473763.RadialPicard
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]
def curvatureForm (A : OneForm (E := E) (V := V)) (x u v : E) : End (V := V) :=
  (fderiv ℝ A x u) v - (fderiv ℝ A x v) u +
    (A x u).comp (A x v) - (A x v).comp (A x u)
def parallelDefect (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (x u : E) : End (V := V) :=
  fderiv ℝ p x u + (A x u).comp (p x)
def radialBoundaryDerivative (A : OneForm (E := E) (V := V))
    (p : E → End (V := V)) (x u : E) (t : ℝ) : End (V := V) :=
  (A (t • x) u).comp (p (t • x)) +
    t • (((fderiv ℝ A (t • x) x) u).comp (p (t • x)) +
      (A (t • x) u).comp (fderiv ℝ p (t • x) x))
theorem hasDerivAt_radialBoundary
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x u : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • ((A (s • x) u).comp (p (s • x))))
      (radialBoundaryDerivative A p x u t) t := by
  have htx : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hAr : HasDerivAt (fun s : ℝ => A (s • x))
      (fderiv ℝ A (t • x) x) t :=
    HasFDerivAt.comp_hasDerivAt (l := A) (f := fun s : ℝ => s • x) t
      ((hA.differentiable (by decide)) (t • x)).hasFDerivAt htx
  have hAu : HasDerivAt (fun s : ℝ => A (s • x) u)
      ((fderiv ℝ A (t • x) x) u) t := by
    simpa only [map_zero, add_zero] using hAr.clm_apply (hasDerivAt_const t u)
  have hPr : HasDerivAt (fun s : ℝ => p (s • x))
      (fderiv ℝ p (t • x) x) t :=
    HasFDerivAt.comp_hasDerivAt (l := p) (f := fun s : ℝ => s • x) t
      ((hp.differentiable (by decide)) (t • x)).hasFDerivAt htx
  simpa only [radialBoundaryDerivative, id_eq, one_smul, add_comm] using
    HasDerivAt.fun_smul (𝕜 := ℝ) (𝕜' := ℝ) (F := End (V := V))
      (hasDerivAt_id t) (hAu.clm_comp hPr)
theorem continuous_radialBoundaryDerivative
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x u : E) :
    Continuous (radialBoundaryDerivative A p x u) := by
  have hr : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hAc := hA.continuous.comp hr
  have hpc := hp.continuous.comp hr
  have hAd := (hA.continuous_fderiv (by decide)).comp hr
  have hpd := (hp.continuous_fderiv (by decide)).comp hr
  exact ((hAc.clm_apply continuous_const).clm_comp hpc).add
    (continuous_id.smul
      ((((hAd.clm_apply continuous_const).clm_apply continuous_const).clm_comp hpc).add
        ((hAc.clm_apply continuous_const).clm_comp (hpd.clm_apply continuous_const))))
theorem continuous_picardIntegrandDerivative
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p) (x : E) :
    Continuous (picardIntegrandDerivative A p x) := by
  have hr : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
  have hAc := hA.continuous.comp hr
  have hpc := hp.continuous.comp hr
  have hAd := (hA.continuous_fderiv (by decide)).comp hr
  have hpd := (hp.continuous_fderiv (by decide)).comp hr
  have hflip : Continuous (fun t : ℝ => (fderiv ℝ A (t • x)).flip x) := by
    have heq : (fun t : ℝ => (fderiv ℝ A (t • x)).flip x) =
        (fun t => (ContinuousLinearMap.apply ℝ (End (V := V)) x).comp
          (fderiv ℝ A (t • x))) := by
      ext t u v
      rfl
    rw [heq]
    exact continuous_const.clm_comp hAd
  exact ((continuous_const.clm_apply (hAc.clm_apply continuous_const)).clm_comp
      (continuous_id.smul hpd)).add
    ((continuous_const.clm_apply hpc).clm_comp
      (hAc.add (continuous_id.smul hflip)))
theorem parallelDefect_integral
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p)
    (hfix : ∀ x, p x = ContinuousLinearMap.id ℝ V + picardStep A p x)
    (x u : E) :
    parallelDefect A p x u =
      ∫ t in (0 : ℝ)..1, t •
        ((curvatureForm A (t • x) x u).comp (p (t • x)) -
          (A (t • x) x).comp (parallelDefect A p (t • x) u)) := by
  let Al : E → E →L[ℝ] (End (V := V) →L[ℝ] End (V := V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hfix' : ∀ y, p y = ContinuousLinearMap.id ℝ V -
      ∫ t in (0 : ℝ)..1, Al (t • y) y (p (t • y)) := by
    intro y
    simpa only [Al, picardStep, sub_eq_add_neg, coe_comp, Function.comp_apply,
      compL_apply] using hfix y
  have hrad (t : ℝ) : fderiv ℝ p (t • x) x =
      -((A (t • x) x).comp (p (t • x))) :=
    OMA.FlatFrameAnalysis.radialFixedPoint_fderiv hAl
      (hp.differentiable (by decide)) hfix' x t
  have hD := continuous_radialBoundaryDerivative A p hA hp x u
  have hL := continuous_picardIntegrandDerivative A p hA hp x
  have hboundary : (∫ t in (0 : ℝ)..1, radialBoundaryDerivative A p x u t) =
      (A x u).comp (p x) := by
    simpa only [one_smul, zero_smul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_radialBoundary A p hA hp x u t)
        (hD.intervalIntegrable 0 1)
  have hfp : HasFDerivAt p
      (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
    have h := (hasFDerivAt_const (𝕜 := ℝ) (ContinuousLinearMap.id ℝ V) x).fun_add
      (hasFDerivAt_picardStep A p hA hp x)
    have h' : HasFDerivAt
        (fun y => ContinuousLinearMap.id ℝ V + picardStep A p y)
        (-∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t) x := by
      simpa only [zero_add] using h
    exact h'.congr_of_eventuallyEq (Filter.Eventually.of_forall hfix)
  have hfd : fderiv ℝ p x u =
      -(∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t u) := by
    rw [hfp.fderiv]
    rw [neg_apply, ContinuousLinearMap.intervalIntegral_apply (hL.intervalIntegrable 0 1)]
  calc
    parallelDefect A p x u =
        (∫ t in (0 : ℝ)..1, radialBoundaryDerivative A p x u t) -
          (∫ t in (0 : ℝ)..1, picardIntegrandDerivative A p x t u) := by
      rw [parallelDefect, hfd, hboundary]
      abel
    _ = ∫ t in (0 : ℝ)..1,
        radialBoundaryDerivative A p x u t - picardIntegrandDerivative A p x t u := by
      rw [intervalIntegral.integral_sub (hD.intervalIntegrable 0 1)
        ((hL.clm_apply continuous_const).intervalIntegrable 0 1)]
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      change radialBoundaryDerivative A p x u t - picardIntegrandDerivative A p x t u =
        t • ((curvatureForm A (t • x) x u).comp (p (t • x)) -
          (A (t • x) x).comp (parallelDefect A p (t • x) u))
      rw [picardIntegrandDerivative_apply, radialBoundaryDerivative, hrad t]
      ext v
      simp only [curvatureForm, parallelDefect, add_apply, sub_apply, neg_apply, smul_apply,
        ContinuousLinearMap.comp_apply, map_add, map_neg,
        smul_add, smul_sub, smul_neg]
      module
theorem parallel_of_picardFixedPoint
    (A : OneForm (E := E) (V := V)) (p : E → End (V := V))
    (hA : ContDiff ℝ 1 A) (hp : ContDiff ℝ 1 p)
    (hfix : ∀ x, p x = ContinuousLinearMap.id ℝ V + picardStep A p x)
    (hflat : ∀ x u v, curvatureForm A x u v = 0) :
    ∀ x u, fderiv ℝ p x u = -((A x u).comp (p x)) := by
  intro x u
  let Q : E → End (V := V) := fun y => parallelDefect A p y u
  let Al : E → E →L[ℝ] (End (V := V) →L[ℝ] End (V := V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hQ : Continuous Q :=
    ((hp.continuous_fderiv (by decide)).clm_apply continuous_const).add
      ((hA.continuous.clm_apply continuous_const).clm_comp hp.continuous)
  have heq : ∀ y, Q y = -∫ t in (0 : ℝ)..1,
      t • ((Al (t • y) y) (Q (t • y))) := by
    intro y
    change parallelDefect A p y u = -∫ t in (0 : ℝ)..1,
      t • ((A (t • y) y).comp (parallelDefect A p (t • y) u))
    simpa only [hflat, zero_comp, zero_sub, smul_neg, intervalIntegral.integral_neg]
      using parallelDefect_integral A p hA hp hfix y u
  have hzero : parallelDefect A p x u = 0 :=
    OMA.FlatFrameAnalysis.radialIntegral_eq_zero hAl hQ heq x
  exact eq_neg_iff_add_eq_zero.mpr hzero
end Mo473763.RadialPicard
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace Mo473763.RadialPicard
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]
theorem radialSum_fixedPoint
    (A : E → E →L[ℝ] (V →L[ℝ] V)) (hA : ContDiff ℝ 1 A) :
    ∀ x, radialSum A x = ContinuousLinearMap.id ℝ V +
      picardStep A (radialSum A) x := by
  let Al : E → E →L[ℝ] ((V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V)) :=
    fun y => (compL ℝ V V V).comp (A y)
  have hAl : Continuous Al := continuous_const.clm_comp hA.continuous
  have hstep : ∀ n x, picardTerm A (n + 1) x =
      -∫ t in (0 : ℝ)..1, (Al (t • x) x) (picardTerm A n (t • x)) := by
    intro n x
    rfl
  have hfix := OMA.FlatFrameAnalysis.radialSeries_fixedPoint (A := Al)
    (p := picardTerm A) (c := ContinuousLinearMap.id ℝ V)
    hAl (fun n => (contDiff_one_picardTerm A hA n).continuous)
    (fun _ => rfl) hstep (exists_summable_picardTerm_radial_bound A hA)
  intro x
  simpa only [radialSum, picardStep, Al, coe_comp, Function.comp_apply,
    compL_apply, sub_eq_add_neg] using hfix x
end Mo473763.RadialPicard
namespace OMA.FlatFrameAnalysis
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]
theorem exists_smooth_parallelFrame
    (A : E → E →L[ℝ] (V →L[ℝ] V))
    (hA : ContDiff ℝ ∞ A)
    (hflat : ∀ x u v, Mo473763.RadialPicard.curvatureForm A x u v = 0) :
    ∃ p : E → V →L[ℝ] V,
      ContDiff ℝ ∞ p ∧
      p 0 = ContinuousLinearMap.id ℝ V ∧
      (∀ x, IsUnit (p x)) ∧
      ∀ x u, fderiv ℝ p x u = -(A x u).comp (p x) := by
  have hA1 : ContDiff ℝ 1 A := contDiff_infty.mp hA 1
  let p : E → V →L[ℝ] V := Mo473763.RadialPicard.radialSum A
  have hp1 : ContDiff ℝ 1 p := Mo473763.RadialPicard.contDiff_one_radialSum A hA1
  have hpd : Differentiable ℝ p := hp1.differentiable (by decide)
  have hfix := Mo473763.RadialPicard.radialSum_fixedPoint A hA1
  have hparallel : ∀ x u, fderiv ℝ p x u = -(A x u).comp (p x) :=
    Mo473763.RadialPicard.parallel_of_picardFixedPoint A p hA1 hp1 hfix hflat
  have hzero : p 0 = ContinuousLinearMap.id ℝ V :=
    Mo473763.RadialPicard.radialSum_zero A
  exact ⟨p, contDiff_parallelFrame hA hpd hparallel, hzero,
    isUnit_parallelFrame hA.continuous hpd hzero hparallel, hparallel⟩
end OMA.FlatFrameAnalysis
end
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.FlatFrameAnalysis
variable {E R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
theorem exists_const_transition_of_parallel
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    {A : E → E →L[ℝ] R} {P Q : E → R}
    (hP : DifferentiableOn ℝ P U) (hQ : DifferentiableOn ℝ Q U)
    (hunit : ∀ x ∈ U, IsUnit (P x))
    (hparallelP : ∀ x ∈ U, ∀ u, fderiv ℝ P x u = -(A x u) * P x)
    (hparallelQ : ∀ x ∈ U, ∀ u, fderiv ℝ Q x u = -(A x u) * Q x) :
    ∃ C : R, ∀ x ∈ U, Q x = P x * C := by
  let T : E → R := fun x => Ring.inverse (P x) * Q x
  have hT : DifferentiableOn ℝ T U := (hP.inverse hunit).mul hQ
  have hPT : ∀ x ∈ U, P x * T x = Q x := by
    intro x hx
    exact Ring.mul_inverse_cancel_left (P x) (Q x) (hunit x hx)
  have hdT : U.EqOn (fderiv ℝ T) 0 := by
    intro x hx
    have hp := (hP x hx).differentiableAt (hU.mem_nhds hx)
    have hq := (hQ x hx).differentiableAt (hU.mem_nhds hx)
    have ht := (hT x hx).differentiableAt (hU.mem_nhds hx)
    have hprod := hp.hasFDerivAt.mul' ht.hasFDerivAt
    have heq : Q =ᶠ[𝓝 x] (fun y => P y * T y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hPT y hy).symm
    have hder := (hprod.congr_of_eventuallyEq heq).unique hq.hasFDerivAt
    ext u
    have hd := congrArg (fun L : E →L[ℝ] R => L u) hder
    change P x * fderiv ℝ T x u + fderiv ℝ P x u * T x = fderiv ℝ Q x u at hd
    rw [hparallelP x hx u, hparallelQ x hx u, ← hPT x hx] at hd
    simp only [neg_mul, mul_assoc] at hd
    have hz : P x * fderiv ℝ T x u = 0 := by
      exact add_right_cancel (show P x * fderiv ℝ T x u +
          -(A x u * (P x * T x)) = 0 + -(A x u * (P x * T x)) by
        simpa only [zero_add] using hd)
    change fderiv ℝ T x u = 0
    calc
      fderiv ℝ T x u = Ring.inverse (P x) * (P x * fderiv ℝ T x u) :=
        (Ring.inverse_mul_cancel_left (P x) _ (hunit x hx)).symm
      _ = 0 := by rw [hz, mul_zero]
  obtain ⟨C, hC⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn hT hdT
  refine ⟨C, fun x hx => ?_⟩
  rw [← hC x hx]
  exact (hPT x hx).symm
theorem exists_const_holonomy_of_periodic
    {A : E → E →L[ℝ] R} {P : E → R} (a : E)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u) * P x)
    (hperiod : ∀ x, A (x + a) = A x) :
    ∃ C : R, IsUnit C ∧ ∀ x, P (x + a) = P x * C := by
  let Q : E → R := fun x => P (x + a)
  have hQder (x : E) : HasFDerivAt Q (fderiv ℝ P (x + a)) x := by
    simpa only [Q, Function.comp_def, ContinuousLinearMap.comp_id, id_eq] using
      (hP (x + a)).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).add_const a)
  have hQ : Differentiable ℝ Q := fun x => (hQder x).differentiableAt
  have hparallelQ : ∀ x u, fderiv ℝ Q x u = -(A x u) * Q x := by
    intro x u
    rw [(hQder x).fderiv, hparallel, hperiod]
  obtain ⟨C, hC⟩ := exists_const_transition_of_parallel
    isOpen_univ isPreconnected_univ hP.differentiableOn hQ.differentiableOn
    (fun x _ => hunit x) (fun x _ => hparallel x) (fun x _ => hparallelQ x)
  have hC0 : P a = P 0 * C := by simpa only [Q, zero_add] using hC 0 (mem_univ _)
  have hCeq : C = Ring.inverse (P 0) * P a := by
    rw [hC0, Ring.inverse_mul_cancel_left _ _ (hunit 0)]
  refine ⟨C, ?_, fun x => hC x (mem_univ _)⟩
  rw [hCeq]
  exact (hunit 0).ringInverse.mul (hunit a)
end OMA.FlatFrameAnalysis
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.FlatFrameAnalysis
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
theorem contDiff_inverse_frame_apply
    {P : E → V →L[ℝ] V} {η : E → V} {n : WithTop ℕ∞}
    (hP : ContDiff ℝ n P) (hη : ContDiff ℝ n η)
    (hunit : ∀ x, IsUnit (P x)) :
    ContDiff ℝ n (fun x => Ring.inverse (P x) (η x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hInv : ContDiffAt ℝ n Ring.inverse (P x) := by
    simpa only [(hunit x).unit_spec] using
      (contDiffAt_ringInverse ℝ (hunit x).unit :
        ContDiffAt ℝ n Ring.inverse ((hunit x).unit : V →L[ℝ] V))
  exact (hInv.comp x hP.contDiffAt).clm_apply hη.contDiffAt
theorem fderiv_inverse_frame_apply
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} {η : E → V}
    (hP : Differentiable ℝ P) (hη : Differentiable ℝ η)
    (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (x u : E) :
    fderiv ℝ (fun y => Ring.inverse (P y) (η y)) x u =
      Ring.inverse (P x) (fderiv ℝ η x u + A x u (η x)) := by
  let F : E → V := fun y => Ring.inverse (P y) (η y)
  have hF : Differentiable ℝ F := (hP.inverse hunit).clm_apply hη
  have hPF (y : E) : P y (F y) = η y := by
    have h := congrArg (fun L : V →L[ℝ] V => L (η y))
      (Ring.mul_inverse_cancel (P y) (hunit y))
    exact h
  have hIP (v : V) : Ring.inverse (P x) (P x v) = v := by
    have h := congrArg (fun L : V →L[ℝ] V => L v)
      (Ring.inverse_mul_cancel (P x) (hunit x))
    exact h
  have hprod := (hP x).hasFDerivAt.clm_apply (hF x).hasFDerivAt
  have heq : (fun y => P y (F y)) = η := funext hPF
  rw [heq] at hprod
  have hd := congrArg (fun L : E →L[ℝ] V => L u)
    (hprod.unique (hη x).hasFDerivAt)
  change P x (fderiv ℝ F x u) + (fderiv ℝ P x u) (F x) = fderiv ℝ η x u at hd
  rw [hparallel] at hd
  simp only [neg_apply, coe_comp, Function.comp_apply, hPF] at hd
  have hval : P x (fderiv ℝ F x u) = fderiv ℝ η x u + A x u (η x) := by
    exact (sub_eq_iff_eq_add.mp (show
      P x (fderiv ℝ F x u) - A x u (η x) = fderiv ℝ η x u from
        by simpa only [sub_eq_add_neg] using hd))
  change fderiv ℝ F x u = _
  rw [← hval, hIP]
theorem fderiv_developing_of_solder
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} (e : V) (j : E →L[ℝ] V)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (hsolder : ∀ x u, A x u e = j u) (x u : E) :
    fderiv ℝ (fun y => Ring.inverse (P y) e) x u =
      Ring.inverse (P x) (j u) := by
  simpa only [fderiv_const_apply, zero_apply, zero_add, hsolder] using
    fderiv_inverse_frame_apply hP (differentiable_const e) hunit hparallel x u
theorem injective_fderiv_developing_of_solder
    {A : E → E →L[ℝ] (V →L[ℝ] V)}
    {P : E → V →L[ℝ] V} (e : V) (j : E →L[ℝ] V)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u, fderiv ℝ P x u = -(A x u).comp (P x))
    (hsolder : ∀ x u, A x u e = j u) (hj : Function.Injective j) (x : E) :
    Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) e) x) := by
  intro u v huv
  rw [fderiv_developing_of_solder e j hP hunit hparallel hsolder,
    fderiv_developing_of_solder e j hP hunit hparallel hsolder] at huv
  apply hj
  have hPI (w : V) : P x (Ring.inverse (P x) w) = w := by
    exact congrArg (fun L : V →L[ℝ] V => L w)
      (Ring.mul_inverse_cancel (P x) (hunit x))
  simpa only [hPI] using congrArg (P x) huv
end OMA.FlatFrameAnalysis
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def augmentedForm (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) :
    E →L[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ)) :=
  ({ toFun := fun u =>
       ((Γ x u).comp (fst ℝ E ℝ) + (snd ℝ E ℝ).smulRight u).prod
         ((-κ) • (G x u).comp (fst ℝ E ℝ))
     map_add' := by
       intro u v
       ext z <;> simp [smul_add]
     map_smul' := by
       intro c u
       ext z <;> simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
   } : E →ₗ[ℝ] ((E × ℝ) →L[ℝ] (E × ℝ))).toContinuousLinearMap
@[simp] theorem augmentedForm_apply (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x u : E) (z : E × ℝ) :
    augmentedForm κ Γ G x u z =
      (Γ x u z.1 + z.2 • u, -κ * G x u z.1) := rfl
@[simp] theorem augmentedForm_heightOne (κ : ℝ)
    (Γ : E → E →L[ℝ] (E →L[ℝ] E))
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x u : E) :
    augmentedForm κ Γ G x u (0, 1) = (u, 0) := by
  simp
theorem contDiff_augmentedForm {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {n : WithTop ℕ∞}
    (hΓ : ContDiff ℝ n Γ) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (augmentedForm κ Γ G) := by
  rw [contDiff_clm_apply_iff]
  intro u
  rw [contDiff_clm_apply_iff]
  intro z
  simp only [augmentedForm_apply]
  exact (((hΓ.clm_apply contDiff_const).clm_apply contDiff_const).add
      contDiff_const).prodMk
    (contDiff_const.mul ((hG.clm_apply contDiff_const).clm_apply contDiff_const))
theorem fderiv_augmentedForm_apply {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ 1 Γ) (hG : ContDiff ℝ 1 G)
    (x a u : E) (z : E × ℝ) :
    fderiv ℝ (augmentedForm κ Γ G) x a u z =
      (fderiv ℝ Γ x a u z.1, -κ * fderiv ℝ G x a u z.1) := by
  have hA := (contDiff_augmentedForm (κ := κ) hΓ hG).differentiable (by decide)
  have hd := ((hA x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z x)
  have hΓd := (((hΓ.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z.1 x)
  have hGd := (((hG.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const z.1 x)
  have hd' := (hΓd.add_const (z.2 • u)).prodMk (hGd.const_smul (-κ))
  simp only [augmentedForm_apply] at hd
  have heq := congrArg (fun L : E →L[ℝ] (E × ℝ) => L a) (hd.unique hd')
  simpa only [add_apply, comp_apply, zero_apply, map_zero, add_zero,
    flip_apply, prod_apply, smulRight_apply, mul_zero, zero_add,
    smul_apply, Pi.zero_apply, smul_eq_mul] using heq
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem flat_augmentedForm {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ 1 Γ) (hG : ContDiff ℝ 1 G)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (htorsion : ∀ x u v, Γ x u v = Γ x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hcurv : ∀ x u v w,
      fderiv ℝ Γ x u v w - fderiv ℝ Γ x v u w +
        Γ x u (Γ x v w) - Γ x v (Γ x u w) =
          κ • (G x v w • u - G x u w • v))
    (x u v : E) :
    (fderiv ℝ (augmentedForm κ Γ G) x u) v -
      (fderiv ℝ (augmentedForm κ Γ G) x v) u +
      (augmentedForm κ Γ G x u).comp (augmentedForm κ Γ G x v) -
      (augmentedForm κ Γ G x v).comp (augmentedForm κ Γ G x u) = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, add_apply, coe_comp, Function.comp_apply, zero_apply,
    fderiv_augmentedForm_apply hΓ hG, augmentedForm_apply]
  apply Prod.ext
  · change fderiv ℝ Γ x u v z.1 - fderiv ℝ Γ x v u z.1 +
      (Γ x u (Γ x v z.1 + z.2 • v) + (-κ * G x v z.1) • u) -
      (Γ x v (Γ x u z.1 + z.2 • u) + (-κ * G x u z.1) • v) = 0
    calc
      _ = (fderiv ℝ Γ x u v z.1 - fderiv ℝ Γ x v u z.1 +
          Γ x u (Γ x v z.1) - Γ x v (Γ x u z.1)) -
          κ • (G x v z.1 • u - G x u z.1 • v) +
          z.2 • (Γ x u v - Γ x v u) := by
        simp only [map_add, map_smul]
        module
      _ = 0 := by rw [hcurv, htorsion]; simp
  · change -κ * fderiv ℝ G x u v z.1 - -κ * fderiv ℝ G x v u z.1 +
      (-κ * G x u (Γ x v z.1 + z.2 • v)) -
      (-κ * G x v (Γ x u z.1 + z.2 • u)) = 0
    rw [hmetric, hmetric]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [htorsion x u v, hsymm x u v]
    ring
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem exists_smooth_augmented_developing {κ : ℝ}
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (hΓ : ContDiff ℝ ∞ Γ) (hG : ContDiff ℝ ∞ G)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (htorsion : ∀ x u v, Γ x u v = Γ x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hcurv : ∀ x u v w,
      fderiv ℝ Γ x u v w - fderiv ℝ Γ x v u w +
        Γ x u (Γ x v w) - Γ x v (Γ x u w) =
          κ • (G x v w • u - G x u w • v)) :
    ∃ P : E → (E × ℝ) →L[ℝ] (E × ℝ),
      ContDiff ℝ ∞ P ∧
      P 0 = ContinuousLinearMap.id ℝ (E × ℝ) ∧
      (∀ x, IsUnit (P x)) ∧
      (∀ x u, fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x)) ∧
      ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1)) ∧
      (∀ x u, fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u =
        Ring.inverse (P x) (u, 0)) ∧
      ∀ x, Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hA := contDiff_augmentedForm (κ := κ) hΓ hG
  have hflat : ∀ x u v,
      Mo473763.RadialPicard.curvatureForm (augmentedForm κ Γ G) x u v = 0 :=
    flat_augmentedForm (contDiff_infty.mp hΓ 1) (contDiff_infty.mp hG 1)
      hsymm htorsion hmetric hcurv
  obtain ⟨P, hP, hzero, hunit, hparallel⟩ :=
    OMA.FlatFrameAnalysis.exists_smooth_parallelFrame (augmentedForm κ Γ G) hA hflat
  have hPd : Differentiable ℝ P := hP.differentiable (by simp)
  have hsolder : ∀ x u, augmentedForm κ Γ G x u (0, 1) = (inl ℝ E ℝ) u :=
    augmentedForm_heightOne κ Γ G
  refine ⟨P, hP, hzero, hunit, hparallel,
    OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit,
    OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1)
      (inl ℝ E ℝ) hPd hunit hparallel hsolder, ?_⟩
  exact OMA.FlatFrameAnalysis.injective_fderiv_developing_of_solder (0, 1)
    (inl ℝ E ℝ) hPd hunit hparallel hsolder
    (fun _ _ h => congrArg Prod.fst h)
end OMA.CoordinateAugmented
end
noncomputable section
open Set Metric Function Manifold
open scoped ContDiff Manifold Topology
namespace Taghavi.NoEinsteinRoute
theorem contMDiff_circleToSphere {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) (𝓡 1) m circleToSphere := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) m
      (fun z : Circle => Complex.orthonormalBasisOneI.repr (z : ℂ)) :=
    Complex.orthonormalBasisOneI.repr.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact hf.codRestrict_sphere (fun z => by simpa using Circle.norm_coe z)
theorem contMDiff_circleToSphere_symm {m : WithTop ℕ∞} :
    ContMDiff (𝓡 1) (𝓡 1) m circleToSphere.symm := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) m
      (fun z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        Complex.orthonormalBasisOneI.repr.symm (z : EuclideanSpace ℝ (Fin 2))) :=
    Complex.orthonormalBasisOneI.repr.symm.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact hf.codRestrict_sphere (fun z => by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
    exact mem_sphere_zero_iff_norm.mp z.property)
theorem contMDiff_angle {m : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) m angle :=
  contMDiff_circleToSphere.comp contMDiff_circleExp
def circleToSphereDiffeomorph {m : WithTop ℕ∞} :
    Diffeomorph (𝓡 1) (𝓡 1) Circle (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) m where
  toEquiv := circleToSphere.toEquiv
  contMDiff_toFun := contMDiff_circleToSphere
  contMDiff_invFun := contMDiff_circleToSphere_symm
theorem mfderiv_circleExp_injective (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hd : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    simpa only [Circle.coe_exp, id_eq, one_mul] using
      (((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp).comp_ofReal
  have hn : Complex.exp ((t : ℂ) * Complex.I) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  have hi : Function.Injective (fderiv ℝ (fun s : ℝ => (Circle.exp s : ℂ)) t) := by
    rw [hd.hasFDerivAt.fderiv]
    exact smul_left_injective ℝ hn
  have hj : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ)
      (fun z : Circle => (z : ℂ)) (Circle.exp t) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := 1)).mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  have hc := mfderiv_comp t hj he
  intro u v huv
  apply hi
  rw [← mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t u =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘ Circle.exp) t v
  rw [hc]
  exact congrArg (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Circle.exp t)) huv
theorem mfderiv_circleExp_bijective (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) := by
  let : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ) t) :=
    inferInstanceAs (FiniteDimensional ℝ ℝ)
  let : FiniteDimensional ℝ (TangentSpace (𝓡 1) (Circle.exp t)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 1)))
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) t) =
      Module.finrank ℝ (TangentSpace (𝓡 1) (Circle.exp t)) := by
    change Module.finrank ℝ ℝ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))
    simp
  exact ⟨mfderiv_circleExp_injective t,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      (mfderiv_circleExp_injective t)⟩
theorem mfderiv_circleToSphere_bijective (z : Circle) :
    Function.Bijective (mfderiv (𝓡 1) (𝓡 1) circleToSphere z) :=
  ((circleToSphereDiffeomorph (m := 1)).mfderivToContinuousLinearEquiv one_ne_zero z).bijective
theorem mfderiv_angle_bijective (t : ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) angle t) := by
  have hc := mfderiv_comp t
    ((contMDiff_circleToSphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  change Function.Bijective
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleToSphere ∘ Circle.exp) t)
  rw [hc]
  exact (mfderiv_circleToSphere_bijective (Circle.exp t)).comp
    (mfderiv_circleExp_bijective t)
end Taghavi.NoEinsteinRoute
end
noncomputable section
open Set Metric Bundle FiberBundle VectorField
open scoped ContDiff Manifold Bundle
namespace OMA.ProductCoordinateGap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
abbrev Coordinates := EuclideanSpace ℝ (Fin 2) × ℝ
abbrev ProductModel := (𝓡 2).prod (𝓡 1)
def coordinateBasis : Module.Basis (Fin 3) ℝ Coordinates :=
  Module.finBasisOfFinrankEq ℝ Coordinates (by simp [Coordinates])
def chartMap (pole : S2) (x : Coordinates) : S2S1 :=
  ((stereographic' 2 pole).symm x.1, angle x.2)
def chartOpen (pole : S2) : Set S2S1 := {p | p.1 ≠ pole}
theorem range_chartMap (pole : S2) :
    Set.range (chartMap pole) = chartOpen pole := by
  let e := stereographic' 2 pole
  have heSource : e.source = {pole}ᶜ := stereographic'_source (n := 2) pole
  have heTarget : e.target = Set.univ := stereographic'_target (n := 2) pole
  have hangle : Function.Surjective angle :=
    circleToSphere.surjective.comp Circle.exp_surjective
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    change e.symm x.1 ≠ pole
    have h := e.map_target (show x.1 ∈ e.target by rw [heTarget]; trivial)
    simpa only [heSource, Set.mem_compl_iff, Set.mem_singleton_iff] using h
  · intro hp
    change p.1 ≠ pole at hp
    obtain ⟨t, ht⟩ := hangle p.2
    refine ⟨(e p.1, t), Prod.ext ?_ ht⟩
    exact e.left_inv (by simpa only [heSource, Set.mem_compl_iff,
      Set.mem_singleton_iff] using hp)
theorem contMDiff_chartMap (pole : S2) :
    ContMDiff 𝓘(ℝ, Coordinates) ProductModel ∞ (chartMap pole) := by
  have hmem : stereographic' 2 pole ∈
      atlas (EuclideanSpace ℝ (Fin 2)) S2 := ⟨pole, rfl⟩
  have hs : ContMDiff (𝓡 2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
    simpa only [stereographic'_target, contMDiffOn_univ] using
      (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hmem))
  exact (hs.comp contDiff_fst.contMDiff).prodMk
    (Taghavi.NoEinsteinRoute.contMDiff_angle.comp contDiff_snd.contMDiff)
theorem chartMap_periodic (pole : S2) (x : Coordinates) :
    chartMap pole (x + (0, 2 * Real.pi)) = chartMap pole x := by
  simp [chartMap, angle]
end OMA.ProductCoordinateGap
end
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
def coord (k : ι) : C →L[ℝ] ℝ := (b.coord k).toContinuousLinearMap
@[simp] theorem coord_apply (k : ι) (u : C) : coord b k u = b.repr u k := rfl
open scoped Classical in
@[simp] theorem coord_basis (k i : ι) :
    coord b k (b i) = if i = k then 1 else 0 :=
  b.repr_self_apply i k
theorem ext_coord {u v : C} (h : ∀ k, coord b k u = coord b k v) : u = v :=
  b.ext_elem_iff.mpr h
theorem clm_ext_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : C →L[ℝ] F} (h : ∀ i, f (b i) = g (b i)) : f = g :=
  ContinuousLinearMap.coe_injective (b.ext h)
@[simp] theorem constrL_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ι → F) (i : ι) : b.constrL f (b i) = f i :=
  b.constr_basis ℝ f i
theorem contDiff_constrL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f : C → ι → F}
    (hf : ∀ i, ContDiff ℝ n (fun x => f x i)) :
    ContDiff ℝ n (fun x => b.constrL (f x)) := by
  rw [contDiff_clm_apply_iff]
  intro u
  simp only [Module.Basis.constrL_apply]
  exact ContDiff.sum fun i _ => contDiff_const.smul (hf i)
def christoffel (γ : C → ι → ι → ι → ℝ) (x : C) : C →L[ℝ] (C →L[ℝ] C) :=
  b.constrL fun i => b.constrL fun j => ∑ k, γ x i j k • b k
def metric (g : C → ι → ι → ℝ) (x : C) : C →L[ℝ] (C →L[ℝ] ℝ) :=
  b.constrL fun i => b.constrL fun j => g x i j
@[simp] theorem christoffel_basis (γ : C → ι → ι → ι → ℝ) (x : C) (i j : ι) :
    christoffel b γ x (b i) (b j) = ∑ k, γ x i j k • b k := by
  simp only [christoffel, constrL_basis]
@[simp] theorem metric_basis (g : C → ι → ι → ℝ) (x : C) (i j : ι) :
    metric b g x (b i) (b j) = g x i j := by
  simp only [metric, constrL_basis]
@[simp] theorem coord_christoffel_basis (γ : C → ι → ι → ι → ℝ)
    (x : C) (i j k : ι) :
    coord b k (christoffel b γ x (b i) (b j)) = γ x i j k := by
  classical
  simp only [christoffel_basis, map_sum, map_smul, smul_eq_mul, coord_basis]
  simp
theorem contDiff_christoffel {γ : C → ι → ι → ι → ℝ} {n : WithTop ℕ∞}
    (hγ : ∀ i j k, ContDiff ℝ n (fun x => γ x i j k)) :
    ContDiff ℝ n (christoffel b γ) := by
  apply contDiff_constrL b
  intro i
  apply contDiff_constrL b
  intro j
  exact ContDiff.sum fun k _ => (hγ i j k).smul contDiff_const
theorem contDiff_metric {g : C → ι → ι → ℝ} {n : WithTop ℕ∞}
    (hg : ∀ i j, ContDiff ℝ n (fun x => g x i j)) :
    ContDiff ℝ n (metric b g) := by
  exact contDiff_constrL b fun i => contDiff_constrL b (hg i)
theorem coord_fderiv_christoffel_basis {γ : C → ι → ι → ι → ℝ}
    (hγ : ∀ i j k, ContDiff ℝ 1 (fun x => γ x i j k))
    (x u : C) (i j k : ι) :
    coord b k (fderiv ℝ (christoffel b γ) x u (b i) (b j)) =
      fderiv ℝ (fun y => γ y i j k) x u := by
  have hd := ((((contDiff_christoffel b hγ).differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (b i) x)).clm_apply (hasFDerivAt_const (b j) x)
  have hc := (coord b k).hasFDerivAt.comp x hd
  simp only [Function.comp_def] at hc
  have he : (fun y => coord b k (christoffel b γ y (b i) (b j))) =
      (fun y => γ y i j k) := funext fun y => coord_christoffel_basis b γ y i j k
  rw [he] at hc
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hc.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply] using h.symm
theorem fderiv_metric_basis {g : C → ι → ι → ℝ}
    (hg : ∀ i j, ContDiff ℝ 1 (fun x => g x i j)) (x u : C) (i j : ι) :
    fderiv ℝ (metric b g) x u (b i) (b j) =
      fderiv ℝ (fun y => g y i j) x u := by
  have hd := ((((contDiff_metric b hg).differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const (b i) x)).clm_apply (hasFDerivAt_const (b j) x)
  have he : (fun y => metric b g y (b i) (b j)) = (fun y => g y i j) :=
    funext fun y => metric_basis b g y i j
  rw [he] at hd
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hd.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply] using h.symm
end OMA.CoordinateAssembly
end
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
theorem bilinear_symm_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : C →L[ℝ] (C →L[ℝ] F))
    (h : ∀ i j, B (b i) (b j) = B (b j) (b i)) (u v : C) : B u v = B v u := by
  have he : B = B.flip := clm_ext_basis b fun i => clm_ext_basis b fun j => h i j
  exact congrArg (fun L : C →L[ℝ] (C →L[ℝ] F) => L u v) he
theorem metric_identity_of_basis
    (Γ : C →L[ℝ] (C →L[ℝ] C)) (G : C →L[ℝ] (C →L[ℝ] ℝ))
    (D : C →L[ℝ] (C →L[ℝ] (C →L[ℝ] ℝ)))
    (h : ∀ i j l, D (b i) (b j) (b l) =
      G (Γ (b i) (b j)) (b l) + G (b j) (Γ (b i) (b l))) (u v w : C) :
    D u v w = G (Γ u v) w + G v (Γ u w) := by
  have hu : ((D.flip v).flip w) =
      (G.flip w).comp (Γ.flip v) + (G v).comp (Γ.flip w) := by
    apply clm_ext_basis b
    intro i
    change D (b i) v w = G (Γ (b i) v) w + G v (Γ (b i) w)
    have hv : (D (b i)).flip w =
        (G.flip w).comp (Γ (b i)) + G.flip (Γ (b i) w) := by
      apply clm_ext_basis b
      intro j
      change D (b i) (b j) w = G (Γ (b i) (b j)) w + G (b j) (Γ (b i) w)
      have hw : D (b i) (b j) = G (Γ (b i) (b j)) + (G (b j)).comp (Γ (b i)) := by
        apply clm_ext_basis b
        intro l
        exact h i j l
      exact congrArg (fun L : C →L[ℝ] ℝ => L w) hw
    exact congrArg (fun L : C →L[ℝ] ℝ => L v) hv
  exact congrArg (fun L : C →L[ℝ] ℝ => L u) hu
theorem curvature_identity_of_basis
    (Γ : C →L[ℝ] (C →L[ℝ] C)) (G : C →L[ℝ] (C →L[ℝ] ℝ))
    (D : C →L[ℝ] (C →L[ℝ] (C →L[ℝ] C))) (κ : ℝ)
    (h : ∀ i j l,
      D (b i) (b j) (b l) - D (b j) (b i) (b l) +
        Γ (b i) (Γ (b j) (b l)) - Γ (b j) (Γ (b i) (b l)) =
      κ • (G (b j) (b l) • b i - G (b i) (b l) • b j)) (u v w : C) :
    D u v w - D v u w + Γ u (Γ v w) - Γ v (Γ u w) =
      κ • (G v w • u - G u w • v) := by
  have hu : ((D.flip v).flip w) - (D v).flip w + Γ.flip (Γ v w) -
      (Γ v).comp (Γ.flip w) =
      κ • ((G v w) • ContinuousLinearMap.id ℝ C - (G.flip w).smulRight v) := by
    apply clm_ext_basis b
    intro i
    change D (b i) v w - D v (b i) w + Γ (b i) (Γ v w) - Γ v (Γ (b i) w) =
      κ • (G v w • b i - G (b i) w • v)
    have hv : (D (b i)).flip w - ((D.flip (b i)).flip w) +
        (Γ (b i)).comp (Γ.flip w) - Γ.flip (Γ (b i) w) =
        κ • ((G.flip w).smulRight (b i) - (G (b i) w) • ContinuousLinearMap.id ℝ C) := by
      apply clm_ext_basis b
      intro j
      change D (b i) (b j) w - D (b j) (b i) w +
        Γ (b i) (Γ (b j) w) - Γ (b j) (Γ (b i) w) =
        κ • (G (b j) w • b i - G (b i) w • b j)
      have hw : D (b i) (b j) - D (b j) (b i) +
          (Γ (b i)).comp (Γ (b j)) - (Γ (b j)).comp (Γ (b i)) =
          κ • ((G (b j)).smulRight (b i) - (G (b i)).smulRight (b j)) := by
        apply clm_ext_basis b
        intro l
        exact h i j l
      exact congrArg (fun L : C →L[ℝ] C => L w) hw
    exact congrArg (fun L : C →L[ℝ] C => L v) hv
  exact congrArg (fun L : C →L[ℝ] C => L u) hu
end OMA.CoordinateAssembly
end
noncomputable section
namespace OMA.CoordinateAssembly
open ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
variable (b : Basis ι ℝ C)
theorem metric_symm {g : C → ι → ι → ℝ}
    (hg : ∀ x i j, g x i j = g x j i) (x u v : C) :
    metric b g x u v = metric b g x v u := by
  apply bilinear_symm_of_basis b
  intro i j
  simpa only [metric_basis] using hg x i j
theorem christoffel_symm {γ : C → ι → ι → ι → ℝ}
    (hγ : ∀ x i j k, γ x i j k = γ x j i k) (x u v : C) :
    christoffel b γ x u v = christoffel b γ x v u := by
  apply bilinear_symm_of_basis b
  intro i j
  apply ext_coord b
  intro k
  simpa only [coord_christoffel_basis] using hγ x i j k
theorem metric_christoffel_left_basis
    (γ : C → ι → ι → ι → ℝ) (g : C → ι → ι → ℝ)
    (x : C) (i j l : ι) :
    metric b g x (christoffel b γ x (b i) (b j)) (b l) =
      ∑ m, γ x i j m * g x m l := by
  rw [christoffel_basis]
  simp only [map_sum, map_smul, sum_apply, smul_apply, metric_basis, smul_eq_mul]
theorem metric_christoffel_right_basis
    (γ : C → ι → ι → ι → ℝ) (g : C → ι → ι → ℝ)
    (x : C) (i j l : ι) :
    metric b g x (b j) (christoffel b γ x (b i) (b l)) =
      ∑ m, γ x i l m * g x j m := by
  rw [christoffel_basis]
  simp only [map_sum, map_smul, metric_basis, smul_eq_mul]
theorem coord_christoffel_comp_basis
    (γ : C → ι → ι → ι → ℝ) (x : C) (i j l k : ι) :
    coord b k (christoffel b γ x (b i) (christoffel b γ x (b j) (b l))) =
      ∑ m, γ x i m k * γ x j l m := by
  rw [christoffel_basis b γ x j l]
  simp only [map_sum, map_smul, coord_christoffel_basis, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro m _
  exact mul_comm _ _
theorem metric_identity_of_scalars
    {γ : C → ι → ι → ι → ℝ} {g : C → ι → ι → ℝ}
    (hg : ∀ i j, ContDiff ℝ 1 (fun x => g x i j))
    (hmetric : ∀ x i j l,
      fderiv ℝ (fun y => g y j l) x (b i) =
        (∑ m, γ x i j m * g x m l) + ∑ m, γ x i l m * g x j m)
    (x u v w : C) :
    fderiv ℝ (metric b g) x u v w =
      metric b g x (christoffel b γ x u v) w +
      metric b g x v (christoffel b γ x u w) := by
  apply metric_identity_of_basis b
  intro i j l
  rw [fderiv_metric_basis b hg, metric_christoffel_left_basis,
    metric_christoffel_right_basis]
  exact hmetric x i j l
open scoped Classical in
theorem curvature_identity_of_scalars
    {γ : C → ι → ι → ι → ℝ} {g : C → ι → ι → ℝ} {κ : ℝ}
    (hγ : ∀ i j k, ContDiff ℝ 1 (fun x => γ x i j k))
    (hcurv : ∀ x i j l k,
      fderiv ℝ (fun y => γ y j l k) x (b i) -
      fderiv ℝ (fun y => γ y i l k) x (b j) +
      (∑ m, γ x i m k * γ x j l m) - (∑ m, γ x j m k * γ x i l m) =
      κ * (g x j l * (if i = k then 1 else 0) -
        g x i l * (if j = k then 1 else 0))) (x u v w : C) :
    fderiv ℝ (christoffel b γ) x u v w - fderiv ℝ (christoffel b γ) x v u w +
      christoffel b γ x u (christoffel b γ x v w) -
      christoffel b γ x v (christoffel b γ x u w) =
      κ • (metric b g x v w • u - metric b g x u w • v) := by
  apply curvature_identity_of_basis b
  intro i j l
  apply ext_coord b
  intro k
  simp only [map_sub, map_add, map_smul, smul_eq_mul,
    coord_fderiv_christoffel_basis b hγ, coord_christoffel_comp_basis,
    metric_basis, coord_basis]
  exact hcurv x i j l k
end OMA.CoordinateAssembly
end
noncomputable section
namespace OMA.CoordinateFromFrame
open Bundle FiberBundle Set VectorField Filter Topology Module
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (q : C → M)
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] C)) :=
  ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (C →L[ℝ] (C →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
def christoffel : C → C →L[ℝ] (C →L[ℝ] C) :=
  CoordinateAssembly.christoffel b
    (fun x i j k => hS.coeff k (q x) (connection I (S i) (S j) (q x)))
def metric (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
    (_hS : IsLocalFrameOn I E ∞ S U) (q : C → M) : C → C →L[ℝ] (C →L[ℝ] ℝ) :=
  CoordinateAssembly.metric b (fun x i j => inner ℝ (S i (q x)) (S j (q x)))
variable (hU : IsOpen U) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
  (himage : ∀ x, q x ∈ U)
include hU hq himage in
theorem contDiff_christoffel : ContDiff ℝ ∞ (christoffel I b hS q) :=
  CoordinateAssembly.contDiff_christoffel b fun i j k =>
    OMA.LocalFrameRegularity.contDiff_connection_coeff_comp I hS hU q hq himage i j k
include hU hq himage in
theorem contDiff_metric : ContDiff ℝ ∞ (metric I b hS q) :=
  CoordinateAssembly.contDiff_metric b fun i j =>
    OMA.LocalFrameRegularity.contDiff_metric_coeff_comp I hS hU q hq himage i j
theorem metric_symm (x u v : C) : metric I b hS q x u v = metric I b hS q x v u :=
  CoordinateAssembly.metric_symm b
    (g := fun y i j => inner ℝ (S i (q y)) (S j (q y)))
    (fun y i j => (real_inner_comm (S i (q y)) (S j (q y))).symm) x u v
variable (hcomm : ∀ i j p, p ∈ U → mlieBracket I (S i) (S j) p = 0)
  (hdir : ∀ x i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x))
include hU himage hcomm in
theorem christoffel_symm (x u v : C) :
    christoffel I b hS q x u v = christoffel I b hS q x v u := by
  apply CoordinateAssembly.christoffel_symm b
  intro y i j k
  exact connection_coeff_symm_of_commuting I hS hU (himage y) i j k
    (hcomm i j (q y) (himage y))
include hU hq himage hdir in
theorem metric_compatible (x u v w : C) :
    fderiv ℝ (metric I b hS q) x u v w =
      metric I b hS q x (christoffel I b hS q x u v) w +
      metric I b hS q x v (christoffel I b hS q x u w) := by
  apply CoordinateAssembly.metric_identity_of_scalars b
  · intro i j
    exact contDiff_infty.mp
      (OMA.LocalFrameRegularity.contDiff_metric_coeff_comp I hS hU q hq himage i j) 1
  · intro y i j l
    exact metric_coeff_deriv_comp I hS hU (himage y)
      ((hq y).mdifferentiableAt (by simp)) i j l (b i) (hdir y i)
include hU hq himage hcomm hdir in
theorem constant_curvature {κ : ℝ} (hκ : HasConstantCurvatureTensor (M := M) I κ)
    (x u v w : C) :
    fderiv ℝ (christoffel I b hS q) x u v w -
      fderiv ℝ (christoffel I b hS q) x v u w +
      christoffel I b hS q x u (christoffel I b hS q x v w) -
      christoffel I b hS q x v (christoffel I b hS q x u w) =
      κ • (metric I b hS q x v w • u - metric I b hS q x u w • v) := by
  apply CoordinateAssembly.curvature_identity_of_scalars b
  · intro i j k
    exact contDiff_infty.mp
      (OMA.LocalFrameRegularity.contDiff_connection_coeff_comp I hS hU q hq himage i j k) 1
  · intro y i j l k
    exact connection_coeff_curvature_comp_of_constant I hS hU (himage y)
      ((hq y).mdifferentiableAt (by simp)) i j l k (b i) (b j)
      (hdir y i) (hdir y j) (hcomm i j (q y) (himage y)) hκ
include hU hq himage hcomm hdir in
theorem exists_smooth_developing {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := M) I κ) :
    ∃ P : C → (C × ℝ) →L[ℝ] (C × ℝ),
      ContDiff ℝ ∞ P ∧
      P 0 = ContinuousLinearMap.id ℝ (C × ℝ) ∧
      (∀ x, IsUnit (P x)) ∧
      (∀ x u, fderiv ℝ P x u =
        -(OMA.CoordinateAugmented.augmentedForm κ
          (christoffel I b hS q) (metric I b hS q) x u).comp (P x)) ∧
      ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1)) ∧
      (∀ x u, fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u =
        Ring.inverse (P x) (u, 0)) ∧
      ∀ x, Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x) := by
  exact OMA.CoordinateAugmented.exists_smooth_augmented_developing
    (contDiff_christoffel I b hS q hU hq himage)
    (contDiff_metric I b hS q hU hq himage)
    (metric_symm I b hS q)
    (christoffel_symm I b hS q hU himage hcomm)
    (metric_compatible I b hS q hU hq himage hdir)
    (constant_curvature I b hS q hU hq himage hcomm hdir hκ)
end OMA.CoordinateFromFrame
end
noncomputable section
namespace OMA.CoordinateFromFrame
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open OMA.S_mo_473763
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S : ι → Vector I M} {U : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (q : C → M)
def frameEquiv (x : C) (hx : q x ∈ U) : C ≃L[ℝ] TangentSpace I (q x) :=
  (b.equiv (hS.toBasisAt hx) (Equiv.refl ι)).toContinuousLinearEquiv
@[simp] theorem frameEquiv_basis (x : C) (hx : q x ∈ U) (i : ι) :
    frameEquiv I b hS q x hx (b i) = S i (q x) := by
  change b.equiv (hS.toBasisAt hx) (Equiv.refl ι) (b i) = _
  simp only [Module.Basis.equiv_apply, Equiv.refl_apply, IsLocalFrameOn.toBasisAt_coe]
theorem frameEquiv_coeff (x : C) (hx : q x ∈ U) (u : C) (k : ι) :
    hS.coeff k (q x) (frameEquiv I b hS q x hx u) = b.repr u k := by
  classical
  have he : (hS.coeff k (q x)).comp
      (frameEquiv I b hS q x hx).toLinearEquiv.toLinearMap = b.coord k := by
    apply b.ext
    intro i
    change hS.coeff k (q x) (frameEquiv I b hS q x hx (b i)) = b.repr (b i) k
    simp only [frameEquiv_basis, localFrame_coeff_self I hS hx, Module.Basis.repr_self_apply]
  exact congrArg (fun L : C →ₗ[ℝ] ℝ => L u) he
theorem mfderiv_eq_frameEquiv (x : C) (hx : q x ∈ U)
    (hdir : ∀ i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x)) :
    mfderiv 𝓘(ℝ, C) I q x = (frameEquiv I b hS q x hx).toContinuousLinearMap := by
  apply CoordinateAssembly.clm_ext_basis b
  intro i
  change mfderiv 𝓘(ℝ, C) I q x (b i) = frameEquiv I b hS q x hx (b i)
  rw [frameEquiv_basis]
  exact hdir i
theorem metric_eq_inner_frameEquiv (x : C) (hx : q x ∈ U) (u v : C) :
    metric I b hS q x u v =
      inner ℝ (frameEquiv I b hS q x hx u) (frameEquiv I b hS q x hx v) := by
  conv_rhs => rw [← b.sum_repr u, ← b.sum_repr v]
  simp only [map_sum, map_smul, frameEquiv_basis, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  simp only [metric, CoordinateAssembly.metric, Module.Basis.constrL_apply,
    sum_apply, smul_apply, smul_eq_mul, Module.Basis.equivFun_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem exists_euclidean_normalization {n : ℕ} (hdim : finrank ℝ C = n)
    (hzero : q 0 ∈ U) :
    ∃ e : C ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ u v, inner ℝ (e u) (e v) = metric I b hS q 0 u v := by
  let t := frameEquiv I b hS q 0 hzero
  letI : FiniteDimensional ℝ (TangentSpace I (q 0)) := t.toLinearEquiv.finiteDimensional
  have hdimT : finrank ℝ (TangentSpace I (q 0)) = n :=
    t.toLinearEquiv.finrank_eq.symm.trans hdim
  let o : OrthonormalBasis (Fin n) ℝ (TangentSpace I (q 0)) :=
    (stdOrthonormalBasis ℝ (TangentSpace I (q 0))).reindex (finCongr hdimT)
  refine ⟨t.trans o.repr.toContinuousLinearEquiv, ?_⟩
  intro u v
  change inner ℝ (o.repr (t u)) (o.repr (t v)) = _
  rw [o.repr.inner_map_map]
  exact (metric_eq_inner_frameEquiv I b hS q 0 hzero u v).symm
end OMA.CoordinateFromFrame
end
noncomputable section
open Bundle Metric Set Manifold
open scoped ContDiff Manifold Bundle
namespace OMA.CircleAngularField
def tangentOne (t : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
def rotation (p : Circle × ℝ) : Circle := p.1 * Circle.exp p.2
def angular (z : Circle) : TangentSpace (𝓡 1) z :=
  mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotation (z, 0) (0, 1)
theorem contMDiff_rotation {m : WithTop ℕ∞} :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) m rotation :=
  contMDiff_fst.mul (contMDiff_circleExp.comp contMDiff_snd)
theorem contMDiff_angular :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun z : Circle => (⟨z, angular z⟩ : TangentBundle (𝓡 1) Circle)) := by
  let s : Circle → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
    fun z => ⟨(z, 0), (0, 1)⟩
  have hs : ContMDiff (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, ℝ)).tangent ∞ s := by
    exact contMDiff_equivTangentBundleProd_symm.comp
      ((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).prodMk
        (contMDiff_const (c := (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  have h := (contMDiff_rotation (m := ∞)).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  apply (h.comp hs).congr
  intro z
  apply TotalSpace.ext
  · simp [s, tangentMap, rotation]
  · rfl
theorem angular_eq_time_derivative (z : Circle) :
    angular z = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0
      (tangentOne 0) := by
  let D : (EuclideanSpace ℝ (Fin 1) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡 1) rotation (z, 0)
  let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0
  let J : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (z, t)) 0
  let C : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => z) 0
  let T : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0
  have hz : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => z) 0 :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 :=
    mdifferentiableAt_id
  have hK : K = D.comp J := mfderiv_comp 0
    ((contMDiff_rotation (m := 1)).mdifferentiableAt one_ne_zero) (hz.prodMk hi)
  have hJ : J = C.prod T := mfderiv_prodMk hz hi
  have hC : C = 0 := mfderiv_const
  have hT : T = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  change D (0, 1) = K 1
  rw [hK, hJ, hC, hT]
  rfl
theorem mfderiv_circleExp_one (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (tangentOne t) = angular (Circle.exp t) := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  let D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + 0)
  let K : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => Circle.exp t * Circle.exp s) 0
  let K' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ (fun s : ℝ => t + s)) 0
  let J : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0
  let C : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => t) 0
  let T : ℝ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => t) 0 :=
    mdifferentiableAt_const
  have hi : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) 0 :=
    mdifferentiableAt_id
  have hshift : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => t + s) 0 := ht.add hi
  have hK' : K' = D'.comp J := mfderiv_comp 0
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) hshift
  let d : ℝ → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp u
  have hD : D' = D := congrArg d (add_zero t)
  have heq : (fun s : ℝ => Circle.exp t * Circle.exp s) =
      Circle.exp ∘ (fun s : ℝ => t + s) := by
    funext s
    exact (Circle.exp_add t s).symm
  let deriv0 : (ℝ → Circle) → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    fun f => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f 0
  have hK : K = K' := congrArg deriv0 heq
  have hJ : J = C + T := mfderiv_add ht hi
  have hC : C = 0 := mfderiv_const
  have hT : T = ContinuousLinearMap.id ℝ ℝ := mfderiv_id
  have ha : angular (Circle.exp t) = K 1 := angular_eq_time_derivative (Circle.exp t)
  change D 1 = angular (Circle.exp t)
  rw [ha, hK, hK', hD, hJ, hC, hT]
  simp
end OMA.CircleAngularField
end
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology
namespace Taghavi.NoEinsteinRoute
def angularSphere (w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TangentSpace (𝓡 1) w :=
  mfderiv (𝓡 1) (𝓡 1) circleToSphere (circleToSphere.symm w)
    (OMA.CircleAngularField.angular (circleToSphere.symm w))
theorem contMDiff_angularSphere :
    ContMDiff (𝓡 1) (𝓡 1).tangent ∞
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
        (⟨w, angularSphere w⟩ : TangentBundle (𝓡 1) _)) := by
  have hD := (contMDiff_circleToSphere (m := ∞)).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have hS := OMA.CircleAngularField.contMDiff_angular.comp
    (contMDiff_circleToSphere_symm (m := ∞))
  apply (hD.comp hS).congr
  intro w
  apply TotalSpace.ext
  · simp [tangentMap]
  · rfl
def angleDerivative (t : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) angle t
theorem angleDerivative_one (t : ℝ) :
    angleDerivative t 1 = angularSphere (angle t) := by
  let C : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv (𝓡 1) (𝓡 1) circleToSphere (Circle.exp t)
  let E : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t
  have hD : angleDerivative t = C.comp E := mfderiv_comp t
    ((contMDiff_circleToSphere (m := 1)).mdifferentiableAt one_ne_zero)
    ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero)
  have hE : E 1 = OMA.CircleAngularField.angular (Circle.exp t) :=
    OMA.CircleAngularField.mfderiv_circleExp_one t
  let f : Circle → EuclideanSpace ℝ (Fin 1) := fun z =>
    mfderiv (𝓡 1) (𝓡 1) circleToSphere z (OMA.CircleAngularField.angular z)
  have hA : angularSphere (angle t) = C (OMA.CircleAngularField.angular (Circle.exp t)) :=
    congrArg f (circleToSphere.symm_apply_apply (Circle.exp t))
  rw [hD, ContinuousLinearMap.comp_apply, hE, hA]
theorem angleDerivative_apply (t v : ℝ) :
    angleDerivative t v = v • angularSphere (angle t) := by
  let w : EuclideanSpace ℝ (Fin 1) := angularSphere (angle t)
  have h : angleDerivative t 1 = w := angleDerivative_one t
  change angleDerivative t v = v • w
  rw [← h]
  simpa using (angleDerivative t).map_smul v (1 : ℝ)
end Taghavi.NoEinsteinRoute
namespace OMA.ProductCoordinateGap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E1 := EuclideanSpace ℝ (Fin 1)
abbrev ProductVector := E2 × E1
theorem stereo_mem_atlas (pole : S2) :
    stereographic' 2 pole ∈ atlas E2 S2 := ⟨pole, rfl⟩
theorem contMDiffOn_stereo (pole : S2) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, E2) ∞ (stereographic' 2 pole)
      (stereographic' 2 pole).source :=
  contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) (stereo_mem_atlas pole))
theorem contMDiff_stereo_symm (pole : S2) :
    ContMDiff 𝓘(ℝ, E2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
  simpa only [stereographic'_target, contMDiffOn_univ] using
    (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) (stereo_mem_atlas pole)))
def stereoDerivative (pole : S2) (x : E2) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) (𝓡 2) (stereographic' 2 pole).symm x
def stereoField (pole : S2) (u : E2) (p : S2) : TangentSpace (𝓡 2) p :=
  stereoDerivative pole (stereographic' 2 pole p) u
theorem contMDiffOn_stereoField (pole : S2) (u : E2) :
    ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun p => (⟨p, stereoField pole u p⟩ : TangentBundle (𝓡 2) S2))
      (stereographic' 2 pole).source := by
  have hU : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2).tangent ∞
      (fun x : E2 => (⟨x, u⟩ : TangentBundle 𝓘(ℝ, E2) E2)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hD := (contMDiff_stereo_symm pole).contMDiff_tangentMap
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have h := hD.comp_contMDiffOn (hU.comp_contMDiffOn (contMDiffOn_stereo pole))
  apply h.congr
  intro p hp
  apply TotalSpace.ext
  · exact ((stereographic' 2 pole).left_inv hp).symm
  · rfl
theorem stereoField_symm (pole : S2) (u x : E2) :
    stereoField pole u ((stereographic' 2 pole).symm x) = stereoDerivative pole x u := by
  have hx : x ∈ (stereographic' 2 pole).target := by rw [stereographic'_target]; trivial
  exact congrArg (fun y => stereoDerivative pole y u) ((stereographic' 2 pole).right_inv hx)
theorem stereoDerivative_bijective (pole : S2) (x : E2) :
    Bijective (stereoDerivative pole x) := by
  have he := mdifferentiable_of_mem_atlas (I := 𝓡 2) (stereo_mem_atlas pole)
  exact he.symm.mfderiv_bijective (by
    change x ∈ (stereographic' 2 pole).target
    rw [stereographic'_target]
    trivial)
def productField (pole : S2) (v : Coordinates) (p : S2S1) : TangentSpace ProductModel p :=
  (stereoField pole v.1 p.1, v.2 • angularSphere p.2)
theorem isOpen_chartOpen (pole : S2) : IsOpen (chartOpen pole) :=
  (isOpen_compl_singleton : IsOpen ({pole}ᶜ : Set S2)).preimage continuous_fst
theorem chartMap_mem_chartOpen (pole : S2) (x : Coordinates) :
    chartMap pole x ∈ chartOpen pole := by
  rw [← range_chartMap]
  exact mem_range_self x
theorem contMDiffOn_productField (pole : S2) (v : Coordinates) :
    ContMDiffOn ProductModel ProductModel.tangent ∞
      (fun p => (⟨p, productField pole v p⟩ : TangentBundle ProductModel S2S1))
      (chartOpen pole) := by
  have hX : ContMDiffOn ProductModel (𝓡 2).tangent ∞
      (fun p : S2S1 => (⟨p.1, stereoField pole v.1 p.1⟩ : TangentBundle (𝓡 2) S2))
      (chartOpen pole) :=
    (contMDiffOn_stereoField pole v.1).comp contMDiffOn_fst (by
      intro p hp
      simpa [chartOpen, stereographic'_source] using hp)
  have hY : ContMDiff ProductModel (𝓡 1).tangent ∞
      (fun p : S2S1 => (⟨p.2, v.2 • angularSphere p.2⟩ : TangentBundle (𝓡 1) _)) :=
    (contMDiff_angularSphere.const_smul_section (a := v.2)).comp contMDiff_snd
  exact contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn (hX.prodMk hY.contMDiffOn)
def chartDerivative (pole : S2) (x : Coordinates) : Coordinates →L[ℝ] ProductVector :=
  mfderiv 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) x
theorem chartDerivative_eq_prodMap (pole : S2) (x : Coordinates) :
    chartDerivative pole x = (stereoDerivative pole x.1).prodMap (angleDerivative x.2) := by
  let F : Coordinates →L[ℝ] E2 :=
    mfderiv 𝓘(ℝ, Coordinates) (𝓡 2) (fun y : Coordinates => (stereographic' 2 pole).symm y.1) x
  let G : Coordinates →L[ℝ] E1 :=
    mfderiv 𝓘(ℝ, Coordinates) (𝓡 1) (fun y : Coordinates => angle y.2) x
  let Pf : Coordinates →L[ℝ] E2 := mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, E2) Prod.fst x
  let Ps : Coordinates →L[ℝ] ℝ := mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) Prod.snd x
  have hs : MDifferentiableAt 𝓘(ℝ, E2) (𝓡 2) (stereographic' 2 pole).symm x.1 :=
    (contMDiff_stereo_symm pole).mdifferentiableAt (by simp)
  have ha : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) angle x.2 :=
    (contMDiff_angle (m := 1)).mdifferentiableAt one_ne_zero
  have hf : MDifferentiableAt 𝓘(ℝ, Coordinates) 𝓘(ℝ, E2) Prod.fst x :=
    (contDiff_fst : ContDiff ℝ 1 (Prod.fst : Coordinates → E2)).contMDiff.mdifferentiableAt one_ne_zero
  have hg : MDifferentiableAt 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) Prod.snd x :=
    (contDiff_snd : ContDiff ℝ 1 (Prod.snd : Coordinates → ℝ)).contMDiff.mdifferentiableAt one_ne_zero
  have hD : chartDerivative pole x = F.prod G := mfderiv_prodMk (hs.comp x hf) (ha.comp x hg)
  have hF : F = (stereoDerivative pole x.1).comp Pf := mfderiv_comp x hs hf
  have hG : G = (angleDerivative x.2).comp Ps := mfderiv_comp x ha hg
  have hPf : Pf = ContinuousLinearMap.fst ℝ E2 ℝ :=
    (mfderiv_eq_fderiv (f := (Prod.fst : Coordinates → E2)) (x := x)).trans fderiv_fst
  have hPs : Ps = ContinuousLinearMap.snd ℝ E2 ℝ :=
    (mfderiv_eq_fderiv (f := (Prod.snd : Coordinates → ℝ)) (x := x)).trans fderiv_snd
  rw [hD, hF, hG, hPf, hPs]
  rfl
theorem chartDerivative_apply (pole : S2) (x v : Coordinates) :
    chartDerivative pole x v = productField pole v (chartMap pole x) := by
  have h := congrArg (fun D : Coordinates →L[ℝ] ProductVector => D v)
    (chartDerivative_eq_prodMap pole x)
  refine h.trans ?_
  change (stereoDerivative pole x.1 v.1, angleDerivative x.2 v.2) =
    (stereoField pole v.1 ((stereographic' 2 pole).symm x.1),
      v.2 • angularSphere (angle x.2))
  exact Prod.ext (stereoField_symm pole v.1 x.1).symm (angleDerivative_apply x.2 v.2)
theorem chartDerivative_bijective (pole : S2) (x : Coordinates) :
    Bijective (chartDerivative pole x) := by
  rw [chartDerivative_eq_prodMap]
  exact (stereoDerivative_bijective pole x.1).prodMap (mfderiv_angle_bijective x.2)
def chartDerivativeEquiv (pole : S2) (x : Coordinates) : Coordinates ≃L[ℝ] ProductVector :=
  ContinuousLinearEquiv.ofBijective (chartDerivative pole x)
    (LinearMap.ker_eq_bot.mpr (chartDerivative_bijective pole x).1)
    (LinearMap.range_eq_top.mpr (chartDerivative_bijective pole x).2)
theorem chartDerivative_isInvertible (pole : S2) (x : Coordinates) :
    (chartDerivative pole x).IsInvertible := ⟨chartDerivativeEquiv pole x, rfl⟩
def productFrame (pole : S2) (i : Fin 3) : Vector ProductModel S2S1 :=
  productField pole (coordinateBasis i)
def productFrameBasis (pole : S2) (x : Coordinates) :
    Module.Basis (Fin 3) ℝ (TangentSpace ProductModel (chartMap pole x)) :=
  coordinateBasis.map (chartDerivativeEquiv pole x).toLinearEquiv
theorem productFrameBasis_apply (pole : S2) (x : Coordinates) (i : Fin 3) :
    productFrameBasis pole x i = productFrame pole i (chartMap pole x) := by
  exact chartDerivative_apply pole x (coordinateBasis i)
theorem isLocalFrameOn_productFrame (pole : S2) :
    IsLocalFrameOn ProductModel ProductVector ∞ (productFrame pole) (chartOpen pole) where
  linearIndependent := by
    intro p hp
    have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
    obtain ⟨x, rfl⟩ := hp'
    have hfun : (fun i => productFrame pole i (chartMap pole x)) = productFrameBasis pole x :=
      funext fun i => (productFrameBasis_apply pole x i).symm
    rw [hfun]
    exact (productFrameBasis pole x).linearIndependent
  generating := by
    intro p hp
    have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
    obtain ⟨x, rfl⟩ := hp'
    have hfun : (fun i => productFrame pole i (chartMap pole x)) = productFrameBasis pole x :=
      funext fun i => (productFrameBasis_apply pole x i).symm
    rw [hfun, (productFrameBasis pole x).span_eq]
  contMDiffOn i := contMDiffOn_productField pole (coordinateBasis i)
def coordinateConstant (v : Coordinates) (x : Coordinates) : TangentSpace 𝓘(ℝ, Coordinates) x := v
theorem mpullback_productField (pole : S2) (v : Coordinates) :
    mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productField pole v) =
      coordinateConstant v := by
  funext x
  change (chartDerivative pole x).inverse (productField pole v (chartMap pole x)) = v
  exact (chartDerivative_isInvertible pole x).inverse_apply_eq.mpr
    (chartDerivative_apply pole x v).symm
theorem mlieBracket_coordinateConstant (v w x : Coordinates) :
    mlieBracket 𝓘(ℝ, Coordinates) (coordinateConstant v) (coordinateConstant w) x = 0 := by
  have h := congrFun (mlieBracketWithin_eq_lieBracketWithin
    (𝕜 := ℝ) (V := coordinateConstant v) (W := coordinateConstant w) (s := Set.univ)) x
  have h0 : lieBracketWithin ℝ (fun _ : Coordinates => v) (fun _ => w) Set.univ x = 0 := by
    simp [lieBracketWithin]
  exact h.trans h0
theorem productFrame_commute_at_chartMap (pole : S2) (i j : Fin 3) (x : Coordinates) :
    mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x) = 0 := by
  have hU := isOpen_chartOpen pole
  have hx := chartMap_mem_chartOpen pole x
  have hi := ((isLocalFrameOn_productFrame pole).contMDiffAt hU hx i).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hj := ((isLocalFrameOn_productFrame pole).contMDiffAt hU hx j).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have h := mpullback_mlieBracket hi hj (contMDiff_chartMap pole).contMDiffAt
    (show minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) by
      simp only [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hpi : mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productFrame pole i) =
      coordinateConstant (coordinateBasis i) := mpullback_productField pole (coordinateBasis i)
  have hpj : mpullback 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) (productFrame pole j) =
      coordinateConstant (coordinateBasis j) := mpullback_productField pole (coordinateBasis j)
  rw [hpi, hpj] at h
  have h0 := h.trans (mlieBracket_coordinateConstant (coordinateBasis i) (coordinateBasis j) x)
  change (chartDerivative pole x).inverse
    (mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x)) = 0 at h0
  have hz := (chartDerivative_isInvertible pole x).inverse_apply_eq.mp h0
  change @Eq ProductVector
    (mlieBracket ProductModel (productFrame pole i) (productFrame pole j) (chartMap pole x)) 0
  simpa only [map_zero] using hz
theorem productFrame_commute (pole : S2) (i j : Fin 3) (p : S2S1) (hp : p ∈ chartOpen pole) :
    mlieBracket ProductModel (productFrame pole i) (productFrame pole j) p = 0 := by
  have hp' : p ∈ Set.range (chartMap pole) := by rw [range_chartMap]; exact hp
  obtain ⟨x, rfl⟩ := hp'
  exact productFrame_commute_at_chartMap pole i j x
end OMA.ProductCoordinateGap
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def coordinatePairing (κ : ℝ)
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) (z w : E × ℝ) : ℝ :=
  κ * G x z.1 w.1 + z.2 * w.2
@[simp] theorem coordinatePairing_heightOne (κ : ℝ)
    (G : E → E →L[ℝ] (E →L[ℝ] ℝ)) (x : E) :
    coordinatePairing κ G x (0, 1) (0, 1) = 1 := by
  simp [coordinatePairing]
theorem fderiv_metric_eval
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E} {x : E}
    (hG : DifferentiableAt ℝ G x) (hZ : DifferentiableAt ℝ Z x)
    (hW : DifferentiableAt ℝ W x) (u : E) :
    fderiv ℝ (fun y => G y (Z y) (W y)) x u =
      fderiv ℝ G x u (Z x) (W x) +
        G x (fderiv ℝ Z x u) (W x) + G x (Z x) (fderiv ℝ W x u) := by
  have h := (hG.hasFDerivAt.clm_apply hZ.hasFDerivAt).clm_apply hW.hasFDerivAt
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L u) h.fderiv
  simp only [add_apply, comp_apply, flip_apply] at hv
  rw [hv]
  ring
theorem fderiv_coordinatePairing
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ} {x : E}
    (hG : DifferentiableAt ℝ G x) (hZ : DifferentiableAt ℝ Z x)
    (hW : DifferentiableAt ℝ W x) (u : E) :
    fderiv ℝ (fun y => coordinatePairing κ G y (Z y) (W y)) x u =
      κ * (fderiv ℝ G x u (Z x).1 (W x).1 +
        G x (fderiv ℝ Z x u).1 (W x).1 +
          G x (Z x).1 (fderiv ℝ W x u).1) +
      (fderiv ℝ Z x u).2 * (W x).2 + (Z x).2 * (fderiv ℝ W x u).2 := by
  have hg := (hG.hasFDerivAt.clm_apply hZ.hasFDerivAt.fst).clm_apply
    hW.hasFDerivAt.fst
  have hh := hZ.hasFDerivAt.snd.fun_mul hW.hasFDerivAt.snd
  have hd := (hg.const_mul κ).fun_add hh
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L u) hd.fderiv
  change fderiv ℝ (fun y => coordinatePairing κ G y (Z y) (W y)) x u = _ at hv
  simp only [add_apply, comp_apply, flip_apply, smul_apply, smul_eq_mul,
    coe_fst', coe_snd'] at hv
  rw [hv]
  ring
theorem coordinatePairing_parallel_const
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ}
    (hG : Differentiable ℝ G) (hZ : Differentiable ℝ Z) (hW : Differentiable ℝ W)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm κ Γ G x u (Z x)))
    (hparallelW : ∀ x u,
      fderiv ℝ W x u = -(augmentedForm κ Γ G x u (W x)))
    (x y : E) :
    coordinatePairing κ G x (Z x) (W x) =
      coordinatePairing κ G y (Z y) (W y) := by
  have hd : Differentiable ℝ (fun x => coordinatePairing κ G x (Z x) (W x)) :=
    (differentiable_const κ |>.mul ((hG.clm_apply hZ.fst).clm_apply hW.fst)).add
      (hZ.snd.mul hW.snd)
  apply is_const_of_fderiv_eq_zero hd ?_ x y
  intro q
  ext u
  rw [fderiv_coordinatePairing (hG q) (hZ q) (hW q), hmetric,
    hparallelZ, hparallelW]
  simp only [augmentedForm_apply, Prod.fst_neg, Prod.snd_neg, map_neg, map_add,
    map_smul, neg_apply, add_apply, smul_apply, smul_eq_mul, zero_apply]
  rw [hsymm q (Z q).1 u]
  ring
theorem fderiv_parallelFrame_apply
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P)
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (a : E × ℝ) (x u : E) :
    fderiv ℝ (fun y => P y a) x u = -(augmentedForm κ Γ G x u (P x a)) := by
  have hd := (hP x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  have hv := congrArg (fun L : E →L[ℝ] (E × ℝ) => L u) hd.fderiv
  simpa only [add_apply, comp_apply, flip_apply, zero_apply, map_zero, zero_add,
    hparallel, neg_apply] using hv
theorem coordinatePairing_parallelFrame
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hG : Differentiable ℝ G) (hP : Differentiable ℝ P)
    (hsymm : ∀ x u v, G x u v = G x v u)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a b : E × ℝ) :
    coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b := by
  simpa only [hzero, id_apply] using
    coordinatePairing_parallel_const hG (hP.clm_apply (differentiable_const a))
      (hP.clm_apply (differentiable_const b)) hsymm hmetric
      (fderiv_parallelFrame_apply hP hparallel a)
      (fderiv_parallelFrame_apply hP hparallel b) x 0
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem frame_mul_inverse_apply
    (L : (E × ℝ) →L[ℝ] (E × ℝ)) (hL : IsUnit L) (z : E × ℝ) :
    L (Ring.inverse L z) = z := by
  exact congrArg (fun T : (E × ℝ) →L[ℝ] (E × ℝ) => T z)
    (Ring.mul_inverse_cancel L hL)
theorem frame_inverse_mul_apply
    (L : (E × ℝ) →L[ℝ] (E × ℝ)) (hL : IsUnit L) (z : E × ℝ) :
    Ring.inverse L (L z) = z := by
  exact congrArg (fun T : (E × ℝ) →L[ℝ] (E × ℝ) => T z)
    (Ring.inverse_mul_cancel L hL)
theorem coordinatePairing_inverseFrame
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x))
    (hpair : ∀ x a b,
      coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b)
    (x : E) (z w : E × ℝ) :
    coordinatePairing κ G 0 (Ring.inverse (P x) z) (Ring.inverse (P x) w) =
      coordinatePairing κ G x z w := by
  have h := hpair x (Ring.inverse (P x) z) (Ring.inverse (P x) w)
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact h.symm
theorem coordinatePairing_developing_quadric
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x))
    (hpair : ∀ x a b,
      coordinatePairing κ G x (P x a) (P x b) = coordinatePairing κ G 0 a b)
    (x : E) :
    coordinatePairing κ G 0 (Ring.inverse (P x) (0, 1))
      (Ring.inverse (P x) (0, 1)) = 1 := by
  rw [coordinatePairing_inverseFrame hunit hpair, coordinatePairing_heightOne]
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem height_parallel_zero_const
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z : E → E × ℝ}
    (hZ : Differentiable ℝ Z)
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm 0 Γ G x u (Z x)))
    (x y : E) : (Z x).2 = (Z y).2 := by
  apply is_const_of_fderiv_eq_zero hZ.snd ?_ x y
  intro q
  ext u
  rw [fderiv.snd (hZ q)]
  simp only [comp_apply, coe_snd', hparallelZ, augmentedForm_apply,
    Prod.snd_neg, neg_zero, zero_mul, zero_apply]
theorem height_parallelFrame_zero
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P)
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a : E × ℝ) : (P x a).2 = a.2 := by
  simpa only [hzero, id_apply] using
    height_parallel_zero_const (hP.clm_apply (differentiable_const a))
      (fderiv_parallelFrame_apply hP hparallel a) x 0
theorem metric_parallel_zeroHeight_const
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)} {Z W : E → E × ℝ}
    (hG : Differentiable ℝ G) (hZ : Differentiable ℝ Z) (hW : Differentiable ℝ W)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallelZ : ∀ x u,
      fderiv ℝ Z x u = -(augmentedForm 0 Γ G x u (Z x)))
    (hparallelW : ∀ x u,
      fderiv ℝ W x u = -(augmentedForm 0 Γ G x u (W x)))
    (hheightZ : ∀ x, (Z x).2 = 0) (hheightW : ∀ x, (W x).2 = 0)
    (x y : E) : G x (Z x).1 (W x).1 = G y (Z y).1 (W y).1 := by
  have hd : Differentiable ℝ (fun x => G x (Z x).1 (W x).1) :=
    (hG.clm_apply hZ.fst).clm_apply hW.fst
  apply is_const_of_fderiv_eq_zero hd ?_ x y
  intro q
  ext u
  rw [fderiv_metric_eval (hG q) (hZ q).fst (hW q).fst,
    fderiv.fst (hZ q), fderiv.fst (hW q), hmetric]
  simp only [comp_apply, coe_fst', hparallelZ, hparallelW, augmentedForm_apply,
    Prod.fst_neg, hheightZ, hheightW, zero_smul, add_zero, map_neg, neg_apply,
    zero_apply]
  ring
theorem metric_parallelFrame_zero_kernel
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hG : Differentiable ℝ G) (hP : Differentiable ℝ P)
    (hmetric : ∀ x u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (x : E) (a b : E × ℝ) (ha : a.2 = 0) (hb : b.2 = 0) :
    G x (P x a).1 (P x b).1 = G 0 a.1 b.1 := by
  simpa only [hzero, id_apply] using
    metric_parallel_zeroHeight_const hG
      (hP.clm_apply (differentiable_const a))
      (hP.clm_apply (differentiable_const b)) hmetric
      (fderiv_parallelFrame_apply hP hparallel a)
      (fderiv_parallelFrame_apply hP hparallel b)
      (fun y => (height_parallelFrame_zero hP hparallel hzero y a).trans ha)
      (fun y => (height_parallelFrame_zero hP hparallel hzero y b).trans hb) x 0
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem height_inverseFrame
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x)) (hheight : ∀ x z, (P x z).2 = z.2)
    (x : E) (z : E × ℝ) : (Ring.inverse (P x) z).2 = z.2 := by
  have h := hheight x (Ring.inverse (P x) z)
  rw [frame_mul_inverse_apply _ (hunit x)] at h
  exact h.symm
theorem height_flat_developing
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hunit : ∀ x, IsUnit (P x)) (hheight : ∀ x z, (P x z).2 = z.2)
    (x : E) : (Ring.inverse (P x) (0, 1)).2 = 1 :=
  height_inverseFrame hunit hheight x (0, 1)
theorem fderiv_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (x u : E) :
    fderiv ℝ (fun y => (Ring.inverse (P y) (0, 1)).1) x u =
      (Ring.inverse (P x) (u, 0)).1 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF : Differentiable ℝ (fun y => Ring.inverse (P y) (0, 1)) :=
    (hP.inverse hunit).clm_apply (differentiable_const (0, 1))
  have hsolder : ∀ y w, augmentedForm 0 Γ G y w (0, 1) = (inl ℝ E ℝ) w :=
    augmentedForm_heightOne 0 Γ G
  rw [fderiv.fst (hF x)]
  change (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u).1 = _
  rw [OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1) (inl ℝ E ℝ)
    hP hunit hparallel hsolder]
  rfl
theorem injective_fderiv_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x))
    (hheight : ∀ x z, (P x z).2 = z.2) (x : E) :
    Function.Injective (fderiv ℝ (fun y => (Ring.inverse (P y) (0, 1)).1) x) := by
  intro u v huv
  rw [fderiv_flatDeveloping hP hunit hparallel, fderiv_flatDeveloping hP hunit hparallel] at huv
  have heq : Ring.inverse (P x) (u, 0) = Ring.inverse (P x) (v, 0) := by
    apply Prod.ext huv
    rw [height_inverseFrame hunit hheight, height_inverseFrame hunit hheight]
  have h := congrArg (P x) heq
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact congrArg Prod.fst h
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem frame_holonomy_eq_value
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C) : P a = C := by
  have h := hshift 0
  rw [zero_add, hzero] at h
  exact h.trans (one_mul C)
theorem coordinatePairing_holonomy
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C)
    (hperiodG : G a = G 0)
    (hpair : ∀ x z w,
      coordinatePairing κ G x (P x z) (P x w) = coordinatePairing κ G 0 z w)
    (z w : E × ℝ) :
    coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w := by
  simpa only [frame_holonomy_eq_value hzero hshift, coordinatePairing, hperiodG]
    using hpair a z w
theorem coordinatePairing_inverse_holonomy
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hpair : ∀ z w,
      coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w)
    (z w : E × ℝ) :
    coordinatePairing κ G 0 (Ring.inverse C z) (Ring.inverse C w) =
      coordinatePairing κ G 0 z w := by
  have h := hpair (Ring.inverse C z) (Ring.inverse C w)
  rw [frame_mul_inverse_apply C hC, frame_mul_inverse_apply C hC] at h
  exact h.symm
theorem developing_holonomy_equivariant
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hunit : ∀ x, IsUnit (P x)) (hC : IsUnit C)
    (hshift : ∀ x, P (x + a) = P x * C) (x : E) (e : E × ℝ) :
    Ring.inverse (P (x + a)) e = Ring.inverse C (Ring.inverse (P x) e) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hC).1
  rw [frame_mul_inverse_apply C hC]
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp (hunit x)).1
  change (P x * C) (Ring.inverse (P (x + a)) e) = P x (Ring.inverse (P x) e)
  rw [← hshift x, frame_mul_inverse_apply _ (hunit (x + a)),
    frame_mul_inverse_apply _ (hunit x)]
theorem exists_pairing_holonomy_of_periodic
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} (a : E)
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (hperiodΓ : ∀ x, Γ (x + a) = Γ x) (hperiodG : ∀ x, G (x + a) = G x)
    (hpair : ∀ x z w,
      coordinatePairing κ G x (P x z) (P x w) = coordinatePairing κ G 0 z w) :
    ∃ C : (E × ℝ) →L[ℝ] (E × ℝ), IsUnit C ∧
      (∀ x, P (x + a) = P x * C) ∧
      (∀ z w, coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w) ∧
      ∀ x, Ring.inverse (P (x + a)) (0, 1) =
        Ring.inverse C (Ring.inverse (P x) (0, 1)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hperiodA : ∀ x, augmentedForm κ Γ G (x + a) = augmentedForm κ Γ G x := by
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro z
    rw [augmentedForm_apply, augmentedForm_apply, hperiodΓ, hperiodG]
  obtain ⟨C, hC, hshift⟩ := OMA.FlatFrameAnalysis.exists_const_holonomy_of_periodic
    (R := (E × ℝ) →L[ℝ] (E × ℝ)) a hP hunit hparallel hperiodA
  refine ⟨C, hC, hshift, ?_, ?_⟩
  · exact coordinatePairing_holonomy hzero hshift (by simpa using hperiodG 0) hpair
  · intro x
    exact developing_holonomy_equivariant hunit hC hshift x (0, 1)
theorem height_holonomy_zero
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C)
    (hheight : ∀ x z, (P x z).2 = z.2) (z : E × ℝ) : (C z).2 = z.2 := by
  rw [← frame_holonomy_eq_value hzero hshift]
  exact hheight a z
theorem metric_holonomy_zero_kernel
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)} {a : E}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hshift : ∀ x, P (x + a) = P x * C) (hperiodG : G a = G 0)
    (hkernel : ∀ x z w, z.2 = 0 → w.2 = 0 →
      G x (P x z).1 (P x w).1 = G 0 z.1 w.1)
    (z w : E × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    G 0 (C z).1 (C w).1 = G 0 z.1 w.1 := by
  simpa only [frame_holonomy_eq_value hzero hshift, hperiodG] using hkernel a z w hz hw
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def heightKernelMap (C : (E × ℝ) →L[ℝ] (E × ℝ)) : E →L[ℝ] E :=
  (fst ℝ E ℝ).comp (C.comp (inl ℝ E ℝ))
@[simp] theorem heightKernelMap_apply (C : (E × ℝ) →L[ℝ] (E × ℝ)) (u : E) :
    heightKernelMap C u = (C (u, 0)).1 := rfl
def heightTranslation (C : (E × ℝ) →L[ℝ] (E × ℝ)) : E := (C (0, 1)).1
theorem height_preserving_block
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hheight : ∀ z, (C z).2 = z.2)
    (z : E × ℝ) :
    C z = (heightKernelMap C z.1 + z.2 • heightTranslation C, z.2) := by
  apply Prod.ext
  · change (C z).1 = heightKernelMap C z.1 + z.2 • heightTranslation C
    rw [heightKernelMap_apply]
    have hz : z = (z.1, 0) + z.2 • (0, 1) := by ext <;> simp
    have h := congrArg (fun w => (C w).1) hz
    rw [map_add, map_smul] at h
    exact h
  · exact hheight z
theorem injective_heightKernelMap
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) : Function.Injective (heightKernelMap C) := by
  intro u v huv
  rw [heightKernelMap_apply, heightKernelMap_apply] at huv
  have heq : C (u, 0) = C (v, 0) := by
    apply Prod.ext huv
    rw [hheight, hheight]
  have h := congrArg (fun z : E × ℝ => Ring.inverse C z) heq
  rw [frame_inverse_mul_apply C hC, frame_inverse_mul_apply C hC] at h
  exact congrArg Prod.fst h
theorem isUnit_heightKernelMap
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) : IsUnit (heightKernelMap C) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hi := injective_heightKernelMap C hC hheight
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
theorem height_inverse_of_preserving
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2) (z : E × ℝ) :
    (Ring.inverse C z).2 = z.2 := by
  have h := hheight (Ring.inverse C z)
  rw [frame_mul_inverse_apply C hC] at h
  exact h.symm
theorem metric_kernel_inverse_of_preserving
    {G₀ : E →L[ℝ] (E →L[ℝ] ℝ)} {C : (E × ℝ) →L[ℝ] (E × ℝ)}
    (hC : IsUnit C) (hheight : ∀ z, (C z).2 = z.2)
    (hkernel : ∀ z w, z.2 = 0 → w.2 = 0 → G₀ (C z).1 (C w).1 = G₀ z.1 w.1)
    (z w : E × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    G₀ (Ring.inverse C z).1 (Ring.inverse C w).1 = G₀ z.1 w.1 := by
  have hz' := (height_inverse_of_preserving hC hheight z).trans hz
  have hw' := (height_inverse_of_preserving hC hheight w).trans hw
  have h := hkernel (Ring.inverse C z) (Ring.inverse C w) hz' hw'
  rw [frame_mul_inverse_apply C hC, frame_mul_inverse_apply C hC] at h
  exact h.symm
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem exists_affine_isometry_of_height_kernel
    (G₀ : E →L[ℝ] (E →L[ℝ] ℝ)) (e : E ≃L[ℝ] V)
    (he : ∀ u v, ⟪e u, e v⟫ = G₀ u v)
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hheight : ∀ z, (C z).2 = z.2)
    (hkernel : ∀ z w, z.2 = 0 → w.2 = 0 → G₀ (C z).1 (C w).1 = G₀ z.1 w.1) :
    ∃ A : V ≃ₗᵢ[ℝ] V, ∀ z : E × ℝ,
      e (C z).1 = A (e z.1) + z.2 • e (heightTranslation C) := by
  have hLu := isUnit_heightKernelMap C hC hheight
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hLu.unit
  have hL (u : E) : L u = heightKernelMap C u := by
    change (hLu.unit : E →L[ℝ] E) u = _
    rw [hLu.unit_spec]
  let A₀ : V ≃L[ℝ] V := e.symm.trans (L.trans e)
  have hinner (v w : V) : ⟪A₀ v, A₀ w⟫ = ⟪v, w⟫ := by
    change ⟪e (L (e.symm v)), e (L (e.symm w))⟫ = ⟪v, w⟫
    rw [he, hL, hL]
    change G₀ (C (e.symm v, 0)).1 (C (e.symm w, 0)).1 = ⟪v, w⟫
    rw [hkernel _ _ rfl rfl, ← he, e.apply_symm_apply, e.apply_symm_apply]
  let A : V ≃ₗᵢ[ℝ] V :=
    { A₀.toLinearEquiv with
      norm_map' := fun v => by
        change ‖A₀ v‖ = ‖v‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hinner] }
  have hA (u : E) : A (e u) = e (heightKernelMap C u) := by
    change e (L (e.symm (e u))) = _
    rw [e.symm_apply_apply, hL]
  refine ⟨A, fun z => ?_⟩
  have h := congrArg (fun w : E × ℝ => e w.1) (height_preserving_block C hheight z)
  simpa only [map_add, map_smul, hA] using h
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem isLocalHomeomorph_of_contDiff_injective_fderiv
    {f : E → E} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x)) : IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  have hu : IsUnit (fderiv ℝ f x) := ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj x, LinearMap.injective_iff_surjective.mp (hinj x)⟩
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hu.unit
  have hL : (L : E →L[ℝ] E) = fderiv ℝ f x := hu.unit_spec
  have hd : HasFDerivAt f (L : E →L[ℝ] E) x := by
    rw [hL]
    exact ((hf.differentiable (by decide)) x).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hd (by decide),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide), rfl⟩
theorem isLocalHomeomorph_flatDeveloping
    {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : ContDiff ℝ 1 P) (hunit : ∀ x, IsUnit (P x))
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm 0 Γ G x u).comp (P x)) :
    IsLocalHomeomorph (fun x => (Ring.inverse (P x) (0, 1)).1) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hPd : Differentiable ℝ P := hP.differentiable (by decide)
  have hF := OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit
    (η := fun _ => (0, 1))
  exact isLocalHomeomorph_of_contDiff_injective_fderiv hF.fst
    (injective_fderiv_flatDeveloping hPd hunit hparallel
      (height_parallelFrame_zero hPd hparallel hzero))
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
end OMA.CoordinateAugmented
end
noncomputable section
namespace OMA.ProductCoordinateData
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763 OMA.ProductCoordinateGap
open scoped BigOperators Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Augmented := Coordinates × ℝ
def deckVector : Coordinates := (0, 2 * Real.pi)
def christoffel (pole : S2) : Coordinates → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) :=
  OMA.CoordinateFromFrame.christoffel ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole)
def metric (pole : S2) : Coordinates → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) :=
  OMA.CoordinateFromFrame.metric ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole)
def augmented (κ : ℝ) (pole : S2) :
    Coordinates → Coordinates →L[ℝ] (Augmented →L[ℝ] Augmented) :=
  OMA.CoordinateAugmented.augmentedForm κ (christoffel pole) (metric pole)
theorem frame_direction (pole : S2) (x : Coordinates) (i : Fin 3) :
    mfderiv 𝓘(ℝ, Coordinates) ProductModel (chartMap pole) x (coordinateBasis i) =
      productFrame pole i (chartMap pole x) :=
  chartDerivative_apply pole x (coordinateBasis i)
theorem contDiff_christoffel (pole : S2) : ContDiff ℝ ∞ (christoffel pole) :=
  OMA.CoordinateFromFrame.contDiff_christoffel ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole)
theorem contDiff_metric (pole : S2) : ContDiff ℝ ∞ (metric pole) :=
  OMA.CoordinateFromFrame.contDiff_metric ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole)
theorem christoffel_periodic (pole : S2) (x : Coordinates) :
    christoffel pole (x + deckVector) = christoffel pole x := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      ∑ k, (isLocalFrameOn_productFrame pole).coeff k p
        (connection ProductModel (productFrame pole i) (productFrame pole j) p) •
          coordinateBasis k
  change F (chartMap pole (x + (0, 2 * Real.pi))) = F (chartMap pole x)
  exact congrArg F (chartMap_periodic pole x)
theorem metric_periodic (pole : S2) (x : Coordinates) :
    metric pole (x + deckVector) = metric pole x := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      inner ℝ (productFrame pole i p) (productFrame pole j p)
  change F (chartMap pole (x + (0, 2 * Real.pi))) = F (chartMap pole x)
  exact congrArg F (chartMap_periodic pole x)
theorem metric_symm (pole : S2) (x u v : Coordinates) :
    metric pole x u v = metric pole x v u :=
  OMA.CoordinateFromFrame.metric_symm ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) x u v
theorem christoffel_symm (pole : S2) (x u v : Coordinates) :
    christoffel pole x u v = christoffel pole x v u :=
  OMA.CoordinateFromFrame.christoffel_symm ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (chartMap_mem_chartOpen pole) (productFrame_commute pole) x u v
theorem metric_compatible (pole : S2) (x u v w : Coordinates) :
    fderiv ℝ (metric pole) x u v w =
      metric pole x (christoffel pole x u v) w +
      metric pole x v (christoffel pole x u w) :=
  OMA.CoordinateFromFrame.metric_compatible ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (frame_direction pole) x u v w
theorem constant_curvature {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := S2S1) ProductModel κ)
    (pole : S2) (x u v w : Coordinates) :
    fderiv ℝ (christoffel pole) x u v w - fderiv ℝ (christoffel pole) x v u w +
      christoffel pole x u (christoffel pole x v w) -
      christoffel pole x v (christoffel pole x u w) =
      κ • (metric pole x v w • u - metric pole x u w • v) :=
  OMA.CoordinateFromFrame.constant_curvature ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
    (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (productFrame_commute pole)
    (frame_direction pole) hκ x u v w
theorem exists_euclidean_normalization (pole : S2) :
    ∃ e : Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      ∀ u v, inner ℝ (e u) (e v) = metric pole 0 u v :=
  OMA.CoordinateFromFrame.exists_euclidean_normalization ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (chartMap pole) (by simp [Coordinates])
    (chartMap_mem_chartOpen pole 0)
structure DevelopmentData (κ : ℝ) (pole : S2) where
  P : Coordinates → Augmented →L[ℝ] Augmented
  e0 : Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3)
  holonomy : Augmented →L[ℝ] Augmented
  smooth_christoffel : ContDiff ℝ ∞ (christoffel pole)
  smooth_metric : ContDiff ℝ ∞ (metric pole)
  periodic_christoffel : ∀ x, christoffel pole (x + deckVector) = christoffel pole x
  periodic_metric : ∀ x, metric pole (x + deckVector) = metric pole x
  symmetric_metric : ∀ x u v, metric pole x u v = metric pole x v u
  torsion_free : ∀ x u v, christoffel pole x u v = christoffel pole x v u
  metric_compatible : ∀ x u v w, fderiv ℝ (metric pole) x u v w =
    metric pole x (christoffel pole x u v) w + metric pole x v (christoffel pole x u w)
  constant_curvature : ∀ x u v w,
    fderiv ℝ (christoffel pole) x u v w - fderiv ℝ (christoffel pole) x v u w +
      christoffel pole x u (christoffel pole x v w) -
      christoffel pole x v (christoffel pole x u w) =
      κ • (metric pole x v w • u - metric pole x u w • v)
  smooth_P : ContDiff ℝ ∞ P
  normalized_P : P 0 = ContinuousLinearMap.id ℝ Augmented
  unit_P : ∀ x, IsUnit (P x)
  parallel : ∀ x u, fderiv ℝ P x u = -(augmented κ pole x u).comp (P x)
  smooth_developing : ContDiff ℝ ∞ (fun x => Ring.inverse (P x) (0, 1))
  derivative_developing : ∀ x u,
    fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u = Ring.inverse (P x) (u, 0)
  injective_derivative : ∀ x,
    Function.Injective (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x)
  normalized_metric : ∀ u v, inner ℝ (e0 u) (e0 v) = metric pole 0 u v
  pairing_parallel : ∀ x z w,
    OMA.CoordinateAugmented.coordinatePairing κ (metric pole) x (P x z) (P x w) =
      OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 z w
  unit_holonomy : IsUnit holonomy
  deck_frame : ∀ x, P (x + deckVector) = P x * holonomy
  pairing_holonomy : ∀ z w,
    OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 (holonomy z) (holonomy w) =
      OMA.CoordinateAugmented.coordinatePairing κ (metric pole) 0 z w
  deck_developing : ∀ x, Ring.inverse (P (x + deckVector)) (0, 1) =
    Ring.inverse holonomy (Ring.inverse (P x) (0, 1))
theorem exists_developmentData {κ : ℝ}
    (hκ : HasConstantCurvatureTensor (M := S2S1) ProductModel κ) (pole : S2) :
    Nonempty (DevelopmentData κ pole) := by
  obtain ⟨P, hP, hzero, hunit, hparallel, hF, hDF, hinj⟩ :=
    OMA.CoordinateFromFrame.exists_smooth_developing ProductModel coordinateBasis
      (isLocalFrameOn_productFrame pole) (chartMap pole) (isOpen_chartOpen pole)
      (contMDiff_chartMap pole) (chartMap_mem_chartOpen pole) (productFrame_commute pole)
      (frame_direction pole) hκ
  obtain ⟨e0, he0⟩ := exists_euclidean_normalization pole
  have hpair := OMA.CoordinateAugmented.coordinatePairing_parallelFrame
    ((contDiff_metric pole).differentiable (by simp)) (hP.differentiable (by simp))
    (metric_symm pole) (metric_compatible pole) hparallel hzero
  obtain ⟨H, hH, hshift, hHpair, hFequiv⟩ :=
    OMA.CoordinateAugmented.exists_pairing_holonomy_of_periodic deckVector
      (hP.differentiable (by simp)) hunit hzero hparallel
      (christoffel_periodic pole) (metric_periodic pole) hpair
  exact ⟨{
    P := P, e0 := e0, holonomy := H
    smooth_christoffel := contDiff_christoffel pole
    smooth_metric := contDiff_metric pole
    periodic_christoffel := christoffel_periodic pole
    periodic_metric := metric_periodic pole
    symmetric_metric := metric_symm pole
    torsion_free := christoffel_symm pole
    metric_compatible := metric_compatible pole
    constant_curvature := constant_curvature hκ pole
    smooth_P := hP, normalized_P := hzero, unit_P := hunit, parallel := hparallel
    smooth_developing := hF, derivative_developing := hDF, injective_derivative := hinj
    normalized_metric := he0, pairing_parallel := hpair
    unit_holonomy := hH, deck_frame := hshift, pairing_holonomy := hHpair
    deck_developing := hFequiv
  }⟩
end OMA.ProductCoordinateData
end
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace OMA.ProductDevelopingAtlas
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩
abbrev Cover := S2 × ℝ
abbrev CoverModel := (𝓡 2).prod 𝓘(ℝ, ℝ)
def patch (pole : S2) : Set Cover := {p | p.1 ≠ pole}
def chart (pole : S2) : OpenPartialHomeomorph Cover Coordinates :=
  (stereographic' 2 pole).prod (Homeomorph.refl ℝ).toOpenPartialHomeomorph
@[simp] theorem chart_source (pole : S2) : (chart pole).source = patch pole := by
  ext p
  simp [chart, patch]
@[simp] theorem chart_target (pole : S2) : (chart pole).target = univ := by
  simp [chart]
@[simp] theorem chart_apply (pole : S2) (p : Cover) :
    chart pole p = ((stereographic' 2 pole) p.1, p.2) := rfl
@[simp] theorem chart_symm_apply (pole : S2) (x : Coordinates) :
    (chart pole).symm x = ((stereographic' 2 pole).symm x.1, x.2) := rfl
theorem isOpen_patch (pole : S2) : IsOpen (patch pole) := by
  rw [← chart_source]
  exact (chart pole).open_source
theorem patch_union (pole other : S2) (hne : pole ≠ other) :
    patch pole ∪ patch other = univ := by
  ext p
  simp only [patch, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  by_cases hp : p.1 = pole
  · right
    simpa only [hp] using hne
  · exact Or.inl hp
def overlap (pole other : S2) : Set Coordinates :=
  (chart pole).symm ⁻¹' patch other
theorem overlap_eq_compl_singleton_prod (pole other : S2) (hne : other ≠ pole) :
    overlap pole other =
      ({(stereographic' 2 pole) other}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ
        (univ : Set ℝ) := by
  have ho : other ∈ (stereographic' 2 pole).source := by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hne
  ext x
  change ((stereographic' 2 pole).symm x.1 ≠ other) ↔ (x.1 ≠ _ ∧ True)
  rw [and_true]
  constructor
  · intro hx hxe
    apply hx
    rw [hxe, (stereographic' 2 pole).left_inv ho]
  · intro hx hxe
    apply hx
    have he := congrArg (stereographic' 2 pole) hxe
    simpa only [(stereographic' 2 pole).right_inv
      (by rw [stereographic'_target]; trivial)] using he
theorem isConnected_overlap (pole other : S2) (hne : other ≠ pole) :
    IsConnected (overlap pole other) := by
  rw [overlap_eq_compl_singleton_prod pole other hne]
  apply IsConnected.prod _ isConnected_univ
  apply isConnected_compl_singleton_of_one_lt_rank
  rw [← Module.finrank_eq_rank]
  simp
theorem overlap_add_vertical_iff (pole other : S2) (x : Coordinates) (t : ℝ) :
    x + (0, t) ∈ overlap pole other ↔ x ∈ overlap pole other := by
  simp [overlap, patch]
def transition (pole other : S2) : OpenPartialHomeomorph Coordinates Coordinates :=
  (chart pole).symm.trans (chart other)
@[simp] theorem transition_apply (pole other : S2) (x : Coordinates) :
    transition pole other x =
      ((stereographic' 2 other) ((stereographic' 2 pole).symm x.1), x.2) := rfl
@[simp] theorem transition_source (pole other : S2) :
    (transition pole other).source = overlap pole other := by
  ext x
  simp [transition, overlap]
@[simp] theorem transition_target (pole other : S2) :
    (transition pole other).target = overlap other pole := by
  ext x
  simp [transition, overlap]
theorem transition_add_vertical (pole other : S2) (x : Coordinates) (t : ℝ) :
    transition pole other (x + (0, t)) = transition pole other x + (0, t) := by
  simp
theorem chartMap_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    chartMap other (transition pole other x) = chartMap pole x := by
  apply Prod.ext
  · change (stereographic' 2 other).symm
      ((stereographic' 2 other) ((stereographic' 2 pole).symm x.1)) =
        (stereographic' 2 pole).symm x.1
    apply (stereographic' 2 other).left_inv
    change (stereographic' 2 pole).symm x.1 ≠ other at hx
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hx
  · rfl
theorem contMDiffOn_chart (pole : S2) :
    ContMDiffOn CoverModel 𝓘(ℝ, Coordinates) ∞ (chart pole) (patch pole) := by
  have hp : stereographic' 2 pole ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 := ⟨pole, rfl⟩
  have hs := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hp)
  have hfst : ContMDiffOn CoverModel (𝓡 2) ∞
      (fun p : Cover => (stereographic' 2 pole) p.1) (patch pole) := by
    apply hs.comp contMDiff_fst.contMDiffOn
    intro p hp
    change p.1 ≠ pole at hp
    change p.1 ∈ (stereographic' 2 pole).source
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hp
  exact hfst.prodMk_space contMDiff_snd.contMDiffOn
theorem chart_add_vertical (pole : S2) (p : Cover) (t : ℝ) :
    chart pole (p.1, p.2 + t) = chart pole p + (0, t) := by
  simp
theorem contDiffOn_transition (pole other : S2) :
    ContDiffOn ℝ ∞ (transition pole other) (overlap pole other) := by
  have hp : stereographic' 2 pole ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 :=
    ⟨pole, rfl⟩
  have ho : stereographic' 2 other ∈ atlas (EuclideanSpace ℝ (Fin 2)) S2 :=
    ⟨other, rfl⟩
  have hi : ContMDiff (𝓡 2) (𝓡 2) ∞ (stereographic' 2 pole).symm := by
    simpa only [stereographic'_target, contMDiffOn_univ] using
      contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) hp)
  have hf := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓡 2) (n := ∞) ho)
  have hs : ContMDiffOn 𝓘(ℝ, Coordinates) (𝓡 2) ∞
      (fun x => (stereographic' 2 other) ((stereographic' 2 pole).symm x.1))
      (overlap pole other) := by
    apply hf.comp (hi.comp contDiff_fst.contMDiff).contMDiffOn
    intro x hx
    change (stereographic' 2 pole).symm x.1 ≠ other at hx
    change (stereographic' 2 pole).symm x.1 ∈ (stereographic' 2 other).source
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using hx
  have hprod := hs.prodMk_space
    (contDiff_snd.contMDiff.contMDiffOn :
      ContMDiffOn 𝓘(ℝ, Coordinates) 𝓘(ℝ, ℝ) ∞ Prod.snd (overlap pole other))
  exact contMDiffOn_iff_contDiffOn.mp hprod
end OMA.ProductDevelopingAtlas
end
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace OMA.TwoChartGluing
variable {X Y : Type*}
def glue (U : Set X) (f g : X → Y) : X → Y := by
  classical
  exact U.piecewise f g
theorem glue_eq_left {U : Set X} {f g : X → Y} {x : X} (hx : x ∈ U) :
    glue U f g x = f x := by
  classical
  simp [glue, hx]
theorem glue_eq_right {U V : Set X} {f g : X → Y}
    (hfg : EqOn f g (U ∩ V)) {x : X} (hx : x ∈ V) :
    glue U f g x = g x := by
  classical
  by_cases hxU : x ∈ U
  · rw [glue_eq_left hxU, hfg ⟨hxU, hx⟩]
  · simp [glue, hxU]
theorem glue_equivariant {U V : Set X} (hcover : U ∪ V = univ)
    {f g : X → Y} (hfg : EqOn f g (U ∩ V))
    {τ : X → X} {A : Y → Y}
    (hU : ∀ x ∈ U, τ x ∈ U) (hV : ∀ x ∈ V, τ x ∈ V)
    (hf : ∀ x ∈ U, f (τ x) = A (f x))
    (hg : ∀ x ∈ V, g (τ x) = A (g x)) :
    ∀ x, glue U f g (τ x) = A (glue U f g x) := by
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · rw [glue_eq_left (hU x hx), glue_eq_left hx, hf x hx]
  · rw [glue_eq_right hfg (hV x hx), glue_eq_right hfg hx, hg x hx]
section Topological
variable [TopologicalSpace X] [TopologicalSpace Y]
omit [TopologicalSpace Y] in
theorem glue_eventuallyEq_left {U : Set X} (hU : IsOpen U)
    {f g : X → Y} {x : X} (hx : x ∈ U) : glue U f g =ᶠ[𝓝 x] f := by
  filter_upwards [hU.mem_nhds hx] with y hy
  exact glue_eq_left hy
omit [TopologicalSpace Y] in
theorem glue_eventuallyEq_right {U V : Set X} (hV : IsOpen V)
    {f g : X → Y} (hfg : EqOn f g (U ∩ V)) {x : X} (hx : x ∈ V) :
    glue U f g =ᶠ[𝓝 x] g := by
  filter_upwards [hV.mem_nhds hx] with y hy
  exact glue_eq_right hfg hy
theorem isLocalHomeomorphOn_of_chart_composition
    {Z : Type*} [TopologicalSpace Z] (e : OpenPartialHomeomorph X Z)
    {f : X → Y} (hf : IsLocalHomeomorphOn (f ∘ e.symm) e.target) :
    IsLocalHomeomorphOn f e.source := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  obtain ⟨g, hgx, hg⟩ := hf (e x) (e.map_source hx)
  refine ⟨e.trans g, ⟨hx, hgx⟩, ?_⟩
  intro y hy
  change f y = g (e y)
  rw [← hg]
  change f y = f (e.symm (e y))
  rw [e.left_inv hy.1]
theorem isLocalHomeomorph_of_two_charts
    {Z : Type*} [TopologicalSpace Z]
    (e₁ e₂ : OpenPartialHomeomorph X Z) (hcover : e₁.source ∪ e₂.source = univ)
    {f : X → Y}
    (h₁ : IsLocalHomeomorph (f ∘ e₁.symm))
    (h₂ : IsLocalHomeomorph (f ∘ e₂.symm)) : IsLocalHomeomorph f := by
  have hf₁ := isLocalHomeomorphOn_of_chart_composition e₁ h₁.isLocalHomeomorphOn
  have hf₂ := isLocalHomeomorphOn_of_chart_composition e₂ h₂.isLocalHomeomorphOn
  intro x
  have hx : x ∈ e₁.source ∪ e₂.source := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact hf₁ x hx
  · exact hf₂ x hx
end Topological
section Smooth
variable {E E' H H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
  [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H X] [ChartedSpace H' Y]
theorem contMDiff_glue {n : WithTop ℕ∞} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
    {f g : X → Y} (hf : ContMDiffOn I I' n f U) (hg : ContMDiffOn I I' n g V)
    (hfg : EqOn f g (U ∩ V)) : ContMDiff I I' n (glue U f g) := by
  intro x
  have hx : x ∈ U ∪ V := by rw [hcover]; trivial
  rcases hx with hx | hx
  · exact ((hf x hx).contMDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
      (glue_eventuallyEq_left hU hx)
  · exact ((hg x hx).contMDiffAt (hV.mem_nhds hx)).congr_of_eventuallyEq
      (glue_eventuallyEq_right hV hfg hx)
end Smooth
end OMA.TwoChartGluing
end
noncomputable section
namespace OMA.FlatFrameAnalysis
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem developing_eq_of_frame_transition
    {P Q C D : V →L[ℝ] V} {ηP ηQ : V}
    (hP : IsUnit P) (hQ : IsUnit Q)
    (hframe : C * Q = P * D) (hη : C ηQ = ηP) :
    Ring.inverse P ηP = D (Ring.inverse Q ηQ) := by
  have hQcancel : Q (Ring.inverse Q ηQ) = ηQ := by
    change (Q * Ring.inverse Q) ηQ = ηQ
    rw [Ring.mul_inverse_cancel _ hQ]
    rfl
  have hPcancel (v : V) : Ring.inverse P (P v) = v := by
    change (Ring.inverse P * P) v = v
    rw [Ring.inverse_mul_cancel _ hP]
    rfl
  have hprod := congrArg (fun L : V →L[ℝ] V => L (Ring.inverse Q ηQ)) hframe
  change C (Q (Ring.inverse Q ηQ)) = P (D (Ring.inverse Q ηQ)) at hprod
  rw [hQcancel, hη] at hprod
  rw [hprod, hPcancel]
section Holonomy
variable {E F R : Type*} [Add E] [Add F] [Ring R]
theorem transition_conjugates_holonomy
    {U : Set E} {ψ : E → F} {P C : E → R} {Q : F → R}
    {a : E} {b : F} {D HP HQ : R} {x : E}
    (hx : x ∈ U) (hxa : x + a ∈ U) (hunitP : IsUnit (P x))
    (htransition : ∀ y ∈ U, C y * Q (ψ y) = P y * D)
    (hψ : ψ (x + a) = ψ x + b) (hC : C (x + a) = C x)
    (hP : P (x + a) = P x * HP)
    (hQ : Q (ψ x + b) = Q (ψ x) * HQ) :
    D * HQ = HP * D := by
  have ht := htransition (x + a) hxa
  rw [hC, hψ, hP, hQ, ← mul_assoc, htransition x hx] at ht
  have hcancel := congrArg (fun r : R => Ring.inverse (P x) * r) ht
  simpa only [mul_assoc, Ring.inverse_mul_cancel_left _ _ hunitP] using hcancel
end Holonomy
section InverseActions
variable {R : Type*} [Ring R]
theorem inverse_actions_of_conjugacy {D H₁ H₂ : R}
    (h₁ : IsUnit H₁) (h₂ : IsUnit H₂) (hconj : D * H₂ = H₁ * D) :
    Ring.inverse H₁ * D = D * Ring.inverse H₂ := by
  calc
    Ring.inverse H₁ * D =
        (Ring.inverse H₁ * D) * (H₂ * Ring.inverse H₂) := by
      rw [Ring.mul_inverse_cancel _ h₂, mul_one]
    _ = (Ring.inverse H₁ * (D * H₂)) * Ring.inverse H₂ := by
      simp only [mul_assoc]
    _ = (Ring.inverse H₁ * (H₁ * D)) * Ring.inverse H₂ := by rw [hconj]
    _ = D * Ring.inverse H₂ := by rw [Ring.inverse_mul_cancel_left _ _ h₁]
end InverseActions
end OMA.FlatFrameAnalysis
end
noncomputable section
namespace OMA.ProductGlobalDeveloping
open Set ContinuousLinearMap Bundle
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented
open scoped ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
def localMap {κ : ℝ} {pole : S2} (d : DevelopmentData κ pole) (x : Coordinates) : Augmented :=
  Ring.inverse (d.P x) (0, 1)
def glued {κ : ℝ} {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented) : Cover → Augmented :=
  OMA.TwoChartGluing.glue (patch pole)
    (fun p => localMap d₁ (chart pole p))
    (fun p => D (localMap d₂ (chart other p)))
variable {κ : ℝ} {pole other : S2}
  (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
include hmatch in
theorem local_maps_agree :
    EqOn (fun p : Cover => localMap d₁ (chart pole p))
      (fun p => D (localMap d₂ (chart other p))) (patch pole ∩ patch other) := by
  intro p hp
  have hp₁ : p ∈ (chart pole).source := by simpa only [chart_source] using hp.1
  have hx : chart pole p ∈ overlap pole other := by
    change (chart pole).symm (chart pole p) ∈ patch other
    rw [(chart pole).left_inv hp₁]
    exact hp.2
  have ht : transition pole other (chart pole p) = chart other p := by
    change chart other ((chart pole).symm (chart pole p)) = chart other p
    rw [(chart pole).left_inv hp₁]
  simpa only [ht] using hmatch (chart pole p) hx
theorem glued_eq_first {p : Cover} (hp : p ∈ patch pole) :
    glued d₁ d₂ D p = localMap d₁ (chart pole p) :=
  OMA.TwoChartGluing.glue_eq_left hp
include hmatch in
theorem glued_eq_second {p : Cover} (hp : p ∈ patch other) :
    glued d₁ d₂ D p = D (localMap d₂ (chart other p)) :=
  OMA.TwoChartGluing.glue_eq_right (local_maps_agree d₁ d₂ D hmatch) hp
theorem glued_comp_first_chart (x : Coordinates) :
    glued d₁ d₂ D ((chart pole).symm x) = localMap d₁ x := by
  have hx : x ∈ (chart pole).target := by rw [chart_target]; trivial
  rw [glued_eq_first d₁ d₂ D (by simpa only [chart_source] using (chart pole).map_target hx),
    (chart pole).right_inv hx]
include hmatch in
theorem glued_comp_second_chart (x : Coordinates) :
    glued d₁ d₂ D ((chart other).symm x) = D (localMap d₂ x) := by
  have hx : x ∈ (chart other).target := by rw [chart_target]; trivial
  rw [glued_eq_second d₁ d₂ D hmatch
    (by simpa only [chart_source] using (chart other).map_target hx),
    (chart other).right_inv hx]
include hmatch in
theorem contMDiff_glued (hne : pole ≠ other) :
    ContMDiff CoverModel 𝓘(ℝ, Augmented) ∞ (glued d₁ d₂ D) := by
  apply OMA.TwoChartGluing.contMDiff_glue CoverModel 𝓘(ℝ, Augmented)
    (isOpen_patch pole) (isOpen_patch other) (patch_union pole other hne)
  · exact d₁.smooth_developing.contMDiff.comp_contMDiffOn (contMDiffOn_chart pole)
  · exact (D.contDiff.contMDiff.comp d₂.smooth_developing.contMDiff).comp_contMDiffOn
      (contMDiffOn_chart other)
  · exact local_maps_agree d₁ d₂ D hmatch
include hmatch in
theorem glued_deck_equivariant (hne : pole ≠ other)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) (p : Cover) :
    glued d₁ d₂ D (p.1, p.2 + 2 * Real.pi) =
      Ring.inverse d₁.holonomy (glued d₁ d₂ D p) := by
  have hi := OMA.FlatFrameAnalysis.inverse_actions_of_conjugacy
    d₁.unit_holonomy d₂.unit_holonomy hconj
  apply OMA.TwoChartGluing.glue_equivariant (patch_union pole other hne)
    (local_maps_agree d₁ d₂ D hmatch)
    (τ := fun p : Cover => (p.1, p.2 + 2 * Real.pi))
    (A := fun z => Ring.inverse d₁.holonomy z)
    (fun _ hp => hp) (fun _ hp => hp) _ _ p
  · intro y _
    rw [chart_add_vertical]
    exact d₁.deck_developing (chart pole y)
  · intro y _
    rw [chart_add_vertical]
    change D (Ring.inverse (d₂.P (chart other y + deckVector)) (0, 1)) = _
    rw [d₂.deck_developing]
    exact congrArg (fun L : Augmented →L[ℝ] Augmented => L (localMap d₂ (chart other y)))
      hi.symm
include hmatch in
theorem glued_quadric (hne : pole ≠ other)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) (p : Cover) :
    coordinatePairing κ (metric pole) 0 (glued d₁ d₂ D p) (glued d₁ d₂ D p) = 1 := by
  have hp : p ∈ patch pole ∪ patch other := by rw [patch_union pole other hne]; trivial
  rcases hp with hp | hp
  · rw [glued_eq_first d₁ d₂ D hp]
    exact coordinatePairing_developing_quadric d₁.unit_P d₁.pairing_parallel (chart pole p)
  · rw [glued_eq_second d₁ d₂ D hmatch hp, hDpair]
    exact coordinatePairing_developing_quadric d₂.unit_P d₂.pairing_parallel (chart other p)
end OMA.ProductGlobalDeveloping
end
noncomputable section
namespace OMA.HeightKernelTransition
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem height_of_frame_relation
    {P₁ : (E × ℝ) →L[ℝ] (E × ℝ)} {P₂ : (F × ℝ) →L[ℝ] (F × ℝ)}
    {C D : (F × ℝ) →L[ℝ] (E × ℝ)}
    (hP₁ : ∀ z, (P₁ z).2 = z.2) (hP₂ : ∀ z, (P₂ z).2 = z.2)
    (hC : ∀ z, (C z).2 = z.2)
    (hrel : ∀ z, C (P₂ z) = P₁ (D z)) (z : F × ℝ) :
    (D z).2 = z.2 := by
  calc
    _ = (P₁ (D z)).2 := (hP₁ _).symm
    _ = (C (P₂ z)).2 := congrArg Prod.snd (hrel z).symm
    _ = (P₂ z).2 := hC _
    _ = _ := hP₂ _
theorem kernel_metric_of_frame_relation
    {P₁ : (E × ℝ) →L[ℝ] (E × ℝ)} {P₂ : (F × ℝ) →L[ℝ] (F × ℝ)}
    {C D : (F × ℝ) →L[ℝ] (E × ℝ)}
    {G₁ H₁ : E → E → ℝ} {G₂ H₂ : F → F → ℝ}
    (hP₁ : ∀ z w, z.2 = 0 → w.2 = 0 → G₁ (P₁ z).1 (P₁ w).1 = H₁ z.1 w.1)
    (hP₂ : ∀ z w, z.2 = 0 → w.2 = 0 → G₂ (P₂ z).1 (P₂ w).1 = H₂ z.1 w.1)
    (hC : ∀ z w, G₁ (C z).1 (C w).1 = G₂ z.1 w.1)
    (hDheight : ∀ z, (D z).2 = z.2)
    (hrel : ∀ z, C (P₂ z) = P₁ (D z))
    (z w : F × ℝ) (hz : z.2 = 0) (hw : w.2 = 0) :
    H₁ (D z).1 (D w).1 = H₂ z.1 w.1 := by
  calc
    _ = G₁ (P₁ (D z)).1 (P₁ (D w)).1 :=
      (hP₁ _ _ ((hDheight z).trans hz) ((hDheight w).trans hw)).symm
    _ = G₁ (C (P₂ z)).1 (C (P₂ w)).1 := by rw [hrel, hrel]
    _ = G₂ (P₂ z).1 (P₂ w).1 := hC _ _
    _ = _ := hP₂ z w hz hw
end OMA.HeightKernelTransition
end
noncomputable section
namespace OMA.ProductCoordinateData
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.S_mo_473763 OMA.ProductCoordinateGap
open scoped BigOperators Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem DevelopmentData.height_P_zero {pole : S2} (d : DevelopmentData 0 pole)
    (x : Coordinates) (z : Augmented) : (d.P x z).2 = z.2 :=
  CoordinateAugmented.height_parallelFrame_zero
    (d.smooth_P.differentiable (by simp)) d.parallel d.normalized_P x z
theorem DevelopmentData.metric_P_zero_kernel {pole : S2} (d : DevelopmentData 0 pole)
    (x : Coordinates) (z w : Augmented) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole x (d.P x z).1 (d.P x w).1 = metric pole 0 z.1 w.1 :=
  CoordinateAugmented.metric_parallelFrame_zero_kernel
    (d.smooth_metric.differentiable (by simp)) (d.smooth_P.differentiable (by simp))
    d.metric_compatible d.parallel d.normalized_P x z w hz hw
theorem DevelopmentData.height_comparison_zero {pole other : S2}
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (x y : Coordinates) {C D : Augmented →L[ℝ] Augmented}
    (hC : ∀ z, (C z).2 = z.2)
    (hrel : C * d₂.P y = d₁.P x * D) (z : Augmented) :
    (D z).2 = z.2 :=
  HeightKernelTransition.height_of_frame_relation
    (d₁.height_P_zero x) (d₂.height_P_zero y) hC
    (fun w => congrArg (fun L : Augmented →L[ℝ] Augmented => L w) hrel) z
theorem DevelopmentData.metric_comparison_zero_kernel {pole other : S2}
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (x y : Coordinates) {C D : Augmented →L[ℝ] Augmented}
    (hCheight : ∀ z, (C z).2 = z.2)
    (hCmetric : ∀ z w, metric pole x (C z).1 (C w).1 = metric other y z.1 w.1)
    (hrel : C * d₂.P y = d₁.P x * D)
    (z w : Augmented) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 :=
  HeightKernelTransition.kernel_metric_of_frame_relation
    (G₁ := fun a b => metric pole x a b) (H₁ := fun a b => metric pole 0 a b)
    (G₂ := fun a b => metric other y a b) (H₂ := fun a b => metric other 0 a b)
    (d₁.metric_P_zero_kernel x) (d₂.metric_P_zero_kernel y) hCmetric
    (d₁.height_comparison_zero d₂ x y hCheight hrel)
    (fun v => congrArg (fun L : Augmented →L[ℝ] Augmented => L v) hrel) z w hz hw
end OMA.ProductCoordinateData
end
noncomputable section
namespace OMA.CoordinateTransition
open Set ContinuousLinearMap Module
open scoped BigOperators ContDiff
variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [FiniteDimensional ℝ C] {ι : Type*} [Fintype ι]
  (b : Basis ι ℝ C)
def matrix (c : C → ι → ι → ℝ) (x : C) : C →L[ℝ] C :=
  b.constrL fun j => ∑ i, c x i j • b i
@[simp] theorem matrix_basis (c : C → ι → ι → ℝ) (x : C) (j : ι) :
    matrix b c x (b j) = ∑ i, c x i j • b i := by
  simp only [matrix, CoordinateAssembly.constrL_basis]
@[simp] theorem coord_matrix_basis (c : C → ι → ι → ℝ) (x : C) (a j : ι) :
    CoordinateAssembly.coord b a (matrix b c x (b j)) = c x a j := by
  classical
  simp only [matrix_basis, map_sum, map_smul, smul_eq_mul, CoordinateAssembly.coord_basis]
  simp
theorem coord_matrix_apply (c : C → ι → ι → ℝ) (x v : C) (a : ι) :
    CoordinateAssembly.coord b a (matrix b c x v) =
      ∑ j, c x a j * CoordinateAssembly.coord b j v := by
  have h := congrArg ((CoordinateAssembly.coord b a).comp (matrix b c x)) (b.sum_repr v)
  have h' : CoordinateAssembly.coord b a (matrix b c x v) =
      ∑ j, b.repr v j * CoordinateAssembly.coord b a (matrix b c x (b j)) := by
    simpa only [comp_apply, map_sum, map_smul, smul_eq_mul] using h.symm
  simp only [coord_matrix_basis] at h'
  simpa only [CoordinateAssembly.coord_apply, mul_comm] using h'
theorem coord_comp_matrix_basis (c : C → ι → ι → ℝ)
    (A : C →L[ℝ] C) (x : C) (a j : ι) :
    CoordinateAssembly.coord b a (A (matrix b c x (b j))) =
      ∑ m, CoordinateAssembly.coord b a (A (b m)) * c x m j := by
  simp only [matrix_basis, map_sum, map_smul, smul_eq_mul, mul_comm]
theorem contDiffOn_matrix {n : WithTop ℕ∞} {W : Set C}
    {c : C → ι → ι → ℝ} (hc : ∀ i j, ContDiffOn ℝ n (fun x => c x i j) W) :
    ContDiffOn ℝ n (matrix b c) W := by
  rw [contDiffOn_clm_apply]
  intro v
  simp only [matrix, Module.Basis.constrL_apply]
  exact ContDiffOn.sum fun j _ => contDiffOn_const.smul
    (ContDiffOn.sum fun i _ => (hc i j).smul contDiffOn_const)
theorem coord_fderiv_matrix_basis {c : C → ι → ι → ℝ} {x : C}
    (hc : DifferentiableAt ℝ (matrix b c) x) (u : C) (a j : ι) :
    CoordinateAssembly.coord b a (fderiv ℝ (matrix b c) x u (b j)) =
      fderiv ℝ (fun y => c y a j) x u := by
  have hd := hc.hasFDerivAt.clm_apply (hasFDerivAt_const (b j) x)
  have hcoord := (CoordinateAssembly.coord b a).hasFDerivAt.comp x hd
  simp only [Function.comp_def] at hcoord
  have he : (fun y => CoordinateAssembly.coord b a (matrix b c y (b j))) =
      (fun y => c y a j) := funext fun y => coord_matrix_basis b c y a j
  rw [he] at hcoord
  have h := congrArg (fun L : C →L[ℝ] ℝ => L u) hcoord.fderiv
  simpa only [comp_apply, add_apply, zero_apply, map_zero, add_zero, zero_add, flip_apply]
    using h.symm
theorem gauge_of_scalar_identities
    {c : C → ι → ι → ℝ} {x : C}
    {A B : C →L[ℝ] (C →L[ℝ] C)}
    (hc : DifferentiableAt ℝ (matrix b c) x)
    (hscalar : ∀ u a j,
      fderiv ℝ (fun y => c y a j) x u +
        (∑ m, CoordinateAssembly.coord b a (A u (b m)) * c x m j) =
      ∑ m, c x a m * CoordinateAssembly.coord b m (B u (b j))) (u : C) :
    fderiv ℝ (matrix b c) x u =
      (matrix b c x).comp (B u) - (A u).comp (matrix b c x) := by
  apply CoordinateAssembly.clm_ext_basis b
  intro j
  apply CoordinateAssembly.ext_coord b
  intro a
  simp only [sub_apply, comp_apply, map_sub, coord_fderiv_matrix_basis b hc,
    coord_matrix_apply, coord_comp_matrix_basis]
  exact eq_sub_of_add_eq (hscalar u a j)
end OMA.CoordinateTransition
end
noncomputable section
open Bundle Metric Set Manifold Function VectorField
open scoped ContDiff Manifold Bundle Topology BigOperators
namespace OMA.ProductFiberTransition
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
def frameMap (pole : S2) (p : S2S1) : Coordinates →L[ℝ] ProductVector :=
  (stereoDerivative pole ((stereographic' 2 pole) p.1)).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (angularSphere p.2))
@[simp] theorem frameMap_apply (pole : S2) (p : S2S1) (v : Coordinates) :
    frameMap pole p v = productField pole v p := rfl
theorem frameMap_chartMap (pole : S2) (x : Coordinates) :
    frameMap pole (chartMap pole x) = chartDerivative pole x := by
  apply ContinuousLinearMap.ext
  intro v
  exact (chartDerivative_apply pole x v).symm
def transitionCoeff (pole other : S2) (x : Coordinates) (i j : Fin 3) : ℝ :=
  (isLocalFrameOn_productFrame pole).coeff i (chartMap pole x)
    (productFrame other j (chartMap pole x))
def fiberTransition (pole other : S2) : Coordinates → Coordinates →L[ℝ] Coordinates :=
  CoordinateTransition.matrix coordinateBasis (transitionCoeff pole other)
@[simp] theorem fiberTransition_basis (pole other : S2) (x : Coordinates) (j : Fin 3) :
    fiberTransition pole other x (coordinateBasis j) =
      ∑ i, transitionCoeff pole other x i j • coordinateBasis i :=
  CoordinateTransition.matrix_basis _ _ _ _
theorem transitionCoeff_periodic (pole other : S2) (x : Coordinates) (i j : Fin 3) :
    transitionCoeff pole other (x + (0, 2 * Real.pi)) i j =
      transitionCoeff pole other x i j := by
  unfold transitionCoeff
  rw [chartMap_periodic]
theorem fiberTransition_periodic (pole other : S2) (x : Coordinates) :
    fiberTransition pole other (x + (0, 2 * Real.pi)) = fiberTransition pole other x := by
  apply CoordinateAssembly.clm_ext_basis coordinateBasis
  intro j
  simp only [fiberTransition_basis, transitionCoeff_periodic]
theorem chartDerivative_comp_fiberTransition (pole other : S2) (x : Coordinates) :
    (chartDerivative pole x).comp (fiberTransition pole other x) =
      frameMap other (chartMap pole x) := by
  apply CoordinateAssembly.clm_ext_basis coordinateBasis
  intro j
  simp only [ContinuousLinearMap.comp_apply, fiberTransition_basis, map_sum, map_smul]
  have h : @Eq ProductVector (productFrame other j (chartMap pole x))
      (∑ i, transitionCoeff pole other x i j •
        (productFrame pole i (chartMap pole x) : ProductVector)) :=
    (isLocalFrameOn_productFrame pole).coeff_sum_eq
      (productFrame other j) (chartMap_mem_chartOpen pole x)
  change (∑ i, transitionCoeff pole other x i j •
    chartDerivative pole x (coordinateBasis i)) = productFrame other j (chartMap pole x)
  calc
    _ = ∑ i, transitionCoeff pole other x i j •
        (productFrame pole i (chartMap pole x) : ProductVector) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun w : ProductVector => transitionCoeff pole other x i j • w)
        (chartDerivative_apply pole x (coordinateBasis i))
    _ = _ := h.symm
theorem fiberTransition_eq_inverse_comp (pole other : S2) (x : Coordinates) :
    fiberTransition pole other x =
      (chartDerivative pole x).inverse.comp (frameMap other (chartMap pole x)) := by
  apply ContinuousLinearMap.ext
  intro v
  apply (chartDerivative_isInvertible pole x).injective
  have h := congrArg (fun L : Coordinates →L[ℝ] ProductVector => L v)
    (chartDerivative_comp_fiberTransition pole other x)
  simpa only [ContinuousLinearMap.comp_apply,
    (chartDerivative_isInvertible pole x).self_apply_inverse] using h
theorem fiberTransition_eq_inverse_comp_on_overlap (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    fiberTransition pole other x = (chartDerivative pole x).inverse.comp
      (chartDerivative other (transition pole other x)) := by
  rw [fiberTransition_eq_inverse_comp, ← chartMap_transition pole other hx,
    frameMap_chartMap]
theorem fiberTransition_isInvertible (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) : (fiberTransition pole other x).IsInvertible := by
  rw [fiberTransition_eq_inverse_comp_on_overlap pole other hx]
  exact (chartDerivative_isInvertible pole x).inverse.comp
    (chartDerivative_isInvertible other (transition pole other x))
theorem isOpen_overlap_all (pole other : S2) : IsOpen (overlap pole other) := by
  rw [← transition_source]
  exact (transition pole other).open_source
theorem chartDerivative_comp_fderiv_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    (chartDerivative other (transition pole other x)).comp
      (fderiv ℝ (transition pole other) x) = chartDerivative pole x := by
  have hψ := (contDiffOn_transition pole other).contDiffAt
    ((isOpen_overlap_all pole other).mem_nhds hx)
  have hq : MDifferentiableAt 𝓘(ℝ, Coordinates) ProductModel (chartMap other)
      (transition pole other x) := (contMDiff_chartMap other).mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘(ℝ, Coordinates) ProductModel
      (chartMap other ∘ transition pole other) x =
        (chartDerivative other (transition pole other x)).comp
          (mfderiv 𝓘(ℝ, Coordinates) 𝓘(ℝ, Coordinates) (transition pole other) x) :=
    mfderiv_comp x hq (hψ.contMDiffAt.mdifferentiableAt (by simp))
  have he : (chartMap other ∘ transition pole other) =ᶠ[𝓝 x] chartMap pole := by
    filter_upwards [(isOpen_overlap_all pole other).mem_nhds hx] with y hy
    exact chartMap_transition pole other hy
  have heD : mfderiv 𝓘(ℝ, Coordinates) ProductModel
      (chartMap other ∘ transition pole other) x = chartDerivative pole x :=
    he.mfderiv_eq
  rw [mfderiv_eq_fderiv] at hc
  exact hc.symm.trans heD
theorem fiberTransition_fderiv_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fiberTransition pole other x (fderiv ℝ (transition pole other) x u) = u := by
  rw [fiberTransition_eq_inverse_comp_on_overlap pole other hx]
  change (chartDerivative pole x).inverse
    ((chartDerivative other (transition pole other x))
      (fderiv ℝ (transition pole other) x u)) = u
  apply (chartDerivative_isInvertible pole x).inverse_apply_eq.mpr
  exact congrArg (fun L : Coordinates →L[ℝ] ProductVector => L u)
    (chartDerivative_comp_fderiv_transition pole other hx)
abbrev Augmented := Coordinates × ℝ
def augmentedTransition (pole other : S2) (x : Coordinates) : Augmented →L[ℝ] Augmented :=
  (fiberTransition pole other x).prodMap (ContinuousLinearMap.id ℝ ℝ)
@[simp] theorem augmentedTransition_apply (pole other : S2) (x : Coordinates)
    (v : Coordinates) (a : ℝ) :
    augmentedTransition pole other x (v, a) = (fiberTransition pole other x v, a) := rfl
@[simp] theorem augmentedTransition_heightOne (pole other : S2) (x : Coordinates) :
    augmentedTransition pole other x (0, 1) = (0, 1) := by
  simp only [augmentedTransition_apply, map_zero]
theorem augmentedTransition_isUnit (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) : IsUnit (augmentedTransition pole other x) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  exact (fiberTransition_isInvertible pole other hx).bijective.prodMap bijective_id
theorem augmentedTransition_periodic (pole other : S2) (x : Coordinates) :
    augmentedTransition pole other (x + (0, 2 * Real.pi)) =
      augmentedTransition pole other x := by
  unfold augmentedTransition
  rw [fiberTransition_periodic]
section Regularity
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem contDiffOn_transitionCoeff (pole other : S2) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => transitionCoeff pole other x i j) (overlap pole other) := by
  intro x hx
  have hp : chartMap pole x ∈ chartOpen other := hx
  have hc := OMA.S_mo_473763.contMDiffAt_localFrame_transition ProductModel
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other)
    (isOpen_chartOpen pole) (isOpen_chartOpen other)
    (chartMap_mem_chartOpen pole x) hp i j
  exact ((contMDiffAt_iff_contDiffAt.mp
    (hc.comp x (contMDiff_chartMap pole).contMDiffAt))).contDiffWithinAt
theorem contDiffOn_fiberTransition (pole other : S2) :
    ContDiffOn ℝ ∞ (fiberTransition pole other) (overlap pole other) :=
  CoordinateTransition.contDiffOn_matrix coordinateBasis
    (contDiffOn_transitionCoeff pole other)
theorem contDiffOn_augmentedTransition (pole other : S2) :
    ContDiffOn ℝ ∞ (augmentedTransition pole other) (overlap pole other) := by
  rw [contDiffOn_clm_apply]
  intro v
  exact ((contDiffOn_fiberTransition pole other).clm_apply contDiffOn_const).prodMk
    contDiffOn_const
end Regularity
end OMA.ProductFiberTransition
end
noncomputable section
namespace OMA.FrameGaugeCoordinates
open Bundle FiberBundle Set VectorField Filter Topology Module ContinuousLinearMap
open OMA.S_mo_473763 OMA.CoordinateFromFrame
open scoped BigOperators Bundle ContDiff Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun p : M => TangentSpace I p)]
  [IsContMDiffRiemannianBundle I ∞ E (fun p : M => TangentSpace I p)]
  {ι : Type*} [Fintype ι]
  {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  (b : Basis ι ℝ C) {S T : ι → Vector I M} {U V : Set M}
  (hS : IsLocalFrameOn I E ∞ S U) (hT : IsLocalFrameOn I E ∞ T V)
  (q : C → M)
def changeMatrix : C → C →L[ℝ] C :=
  CoordinateTransition.matrix b (fun x i j => hS.coeff i (q x) (T j (q x)))
theorem changeMatrix_basis (x : C) (j : ι) :
    changeMatrix I b hS (T := T) q x (b j) =
      ∑ i, hS.coeff i (q x) (T j (q x)) • b i :=
  CoordinateTransition.matrix_basis b _ x j
theorem frameEquiv_changeMatrix (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) (v : C) :
    frameEquiv I b hS q x hxS (changeMatrix I b hS (T := T) q x v) =
      frameEquiv I b hT q x hxT v := by
  have he : (frameEquiv I b hS q x hxS).toContinuousLinearMap.comp
      (changeMatrix I b hS (T := T) q x) =
        (frameEquiv I b hT q x hxT).toContinuousLinearMap := by
    apply CoordinateAssembly.clm_ext_basis b
    intro j
    change frameEquiv I b hS q x hxS (changeMatrix I b hS (T := T) q x (b j)) =
      frameEquiv I b hT q x hxT (b j)
    rw [changeMatrix_basis, frameEquiv_basis]
    simp only [map_sum, map_smul, frameEquiv_basis]
    exact (hS.coeff_sum_eq (T j) hxS).symm
  exact congrArg (fun L : C →L[ℝ] TangentSpace I (q x) => L v) he
theorem metric_changeMatrix (x : C) (hxS : q x ∈ U) (hxT : q x ∈ V) (v w : C) :
    metric I b hT q x v w = metric I b hS q x
      (changeMatrix I b hS (T := T) q x v) (changeMatrix I b hS (T := T) q x w) := by
  rw [metric_eq_inner_frameEquiv I b hT q x hxT,
    metric_eq_inner_frameEquiv I b hS q x hxS,
    frameEquiv_changeMatrix I b hS hT q x hxS hxT,
    frameEquiv_changeMatrix I b hS hT q x hxS hxT]
include hT in
theorem contDiffOn_changeMatrix {W : Set C}
    (hU : IsOpen U) (hV : IsOpen V) (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himageS : ∀ x ∈ W, q x ∈ U) (himageT : ∀ x ∈ W, q x ∈ V) :
    ContDiffOn ℝ ∞ (changeMatrix I b hS (T := T) q) W := by
  apply CoordinateTransition.contDiffOn_matrix b
  intro i j x hx
  exact (((contMDiffAt_localFrame_transition I hS hT hU hV
    (himageS x hx) (himageT x hx) i j).comp x (hq x)).contDiffAt).contDiffWithinAt
theorem coord_christoffel_direction
    (hU : IsOpen U) {x : C} (hx : q x ∈ U) {X : Vector I M}
    (hX : MDiffAt (T% X) (q x)) (u : C)
    (hXu : ∀ i, hS.coeff i (q x) (X (q x)) = b.repr u i) (j a : ι) :
    CoordinateAssembly.coord b a (christoffel I b hS q x u (b j)) =
      hS.coeff a (q x) (connection I X (S j) (q x)) := by
  have hb (i : ι) : CoordinateAssembly.coord b a
      (christoffel I b hS q x (b i) (b j)) =
        hS.coeff a (q x) (connection I (S i) (S j) (q x)) :=
    CoordinateAssembly.coord_christoffel_basis b _ x i j a
  have hu := congrArg ((CoordinateAssembly.coord b a).comp
    ((christoffel I b hS q x).flip (b j))) (b.sum_repr u)
  have hu' : CoordinateAssembly.coord b a (christoffel I b hS q x u (b j)) =
      ∑ i, b.repr u i * CoordinateAssembly.coord b a
        (christoffel I b hS q x (b i) (b j)) := by
    simpa only [comp_apply, flip_apply, map_sum, map_smul, smul_eq_mul] using hu.symm
  rw [hu', connection_coeff_direction_expansion I hS hU hx hX
    ((hS.contMDiffAt hU hx j).mdifferentiableAt (by simp))]
  simp only [hb, hXu]
theorem gauge_changeMatrix {W : Set C}
    (hU : IsOpen U) (hV : IsOpen V) (hW : IsOpen W)
    (hq : ContMDiff 𝓘(ℝ, C) I ∞ q)
    (himageS : ∀ y ∈ W, q y ∈ U) (himageT : ∀ y ∈ W, q y ∈ V)
    {x : C} (hx : x ∈ W)
    (hdir : ∀ i, mfderiv 𝓘(ℝ, C) I q x (b i) = S i (q x))
    (J : C →L[ℝ] C)
    (hKJ : ∀ u, changeMatrix I b hS (T := T) q x (J u) = u) (u : C) :
    fderiv ℝ (changeMatrix I b hS (T := T) q) x u =
      (changeMatrix I b hS (T := T) q x).comp (christoffel I b hT q x (J u)) -
      (christoffel I b hS q x u).comp (changeMatrix I b hS (T := T) q x) := by
  have hK := ((contDiffOn_changeMatrix I b hS hT q hU hV hq himageS himageT) x hx).contDiffAt
    (hW.mem_nhds hx)
  apply CoordinateTransition.gauge_of_scalar_identities b
    (A := christoffel I b hS q x) (B := (christoffel I b hT q x).comp J)
    (hK.differentiableAt (by simp)) _ u
  intro v a j
  let z := frameEquiv I b hS q x (himageS x hx) v
  let X : Vector I M := extend E z
  have hX : MDiffAt (T% X) (q x) := mdifferentiableAt_extend I E z
  have hXS : X (q x) = frameEquiv I b hS q x (himageS x hx) v :=
    extend_apply_self E z
  have hXT : X (q x) = frameEquiv I b hT q x (himageT x hx) (J v) := by
    calc
      X (q x) = frameEquiv I b hS q x (himageS x hx) v := hXS
      _ = frameEquiv I b hS q x (himageS x hx)
          (changeMatrix I b hS (T := T) q x (J v)) :=
        congrArg (frameEquiv I b hS q x (himageS x hx)) (hKJ v).symm
      _ = frameEquiv I b hT q x (himageT x hx) (J v) :=
        frameEquiv_changeMatrix I b hS hT q x (himageS x hx) (himageT x hx) (J v)
  have hcs (i : ι) : hS.coeff i (q x) (X (q x)) = b.repr v i := by
    rw [hXS, frameEquiv_coeff]
  have hct (i : ι) : hT.coeff i (q x) (X (q x)) = b.repr (J v) i := by
    rw [hXT, frameEquiv_coeff]
  have hdf : fderiv ℝ (fun y => hS.coeff a (q y) (T j (q y))) x v =
      mvfderiv I (fun p => hS.coeff a p (T j p)) (q x) (X (q x)) := by
    apply OMA.LocalFrameRegularity.fderiv_scalar_comp_of_mfderiv_eq I
      ((contMDiffAt_localFrame_transition I hS hT hU hV
        (himageS x hx) (himageT x hx) a j).mdifferentiableAt (by simp))
      ((hq x).mdifferentiableAt (by simp)) v (X (q x))
    rw [mfderiv_eq_frameEquiv I b hS q x (himageS x hx) hdir]
    exact hXS.symm
  simp only [comp_apply]
  rw [hdf]
  simp_rw [coord_christoffel_direction I b hS q hU (himageS x hx) hX v hcs,
    coord_christoffel_direction I b hT q hV (himageT x hx) hX (J v) hct]
  exact connection_coeff_change_of_localFrame I hS hT hU hV
    (himageS x hx) (himageT x hx) hX a j
end OMA.FrameGaugeCoordinates
end
noncomputable section
namespace OMA.CoordinateAugmented
open ContinuousLinearMap
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def gaugeLift (K : E → E →L[ℝ] E) (x : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (K x).prodMap (ContinuousLinearMap.id ℝ ℝ)
@[simp] theorem gaugeLift_apply (K : E → E →L[ℝ] E) (x : E) (z : E × ℝ) :
    gaugeLift K x z = (K x z.1, z.2) := rfl
theorem hasFDerivAt_gaugeLift {K : E → E →L[ℝ] E} {x : E}
    (hK : DifferentiableAt ℝ K x) :
    HasFDerivAt (gaugeLift K)
      ((prodMapL ℝ E E ℝ ℝ).comp ((fderiv ℝ K x).prod 0)) x := by
  exact (prodMapL ℝ E E ℝ ℝ).hasFDerivAt.comp x
    (hK.hasFDerivAt.prodMk (hasFDerivAt_const (ContinuousLinearMap.id ℝ ℝ) x))
theorem fderiv_gaugeLift_apply {K : E → E →L[ℝ] E} {x : E}
    (hK : DifferentiableAt ℝ K x) (u : E) (z : E × ℝ) :
    fderiv ℝ (gaugeLift K) x u z = (fderiv ℝ K x u z.1, 0) := by
  rw [(hasFDerivAt_gaugeLift hK).fderiv]
  rfl
variable [FiniteDimensional ℝ E]
theorem gaugeLift_augmentedForm {κ : ℝ}
    {Γ₁ Γ₂ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G₁ G₂ : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {K : E → E →L[ℝ] E} {x : E} (J : E →L[ℝ] E)
    (hK : DifferentiableAt ℝ K x)
    (hΓ : ∀ u, fderiv ℝ K x u =
      (K x).comp (Γ₂ x (J u)) - (Γ₁ x u).comp (K x))
    (hG : ∀ v w, G₂ x v w = G₁ x (K x v) (K x w))
    (hJ : ∀ u, K x (J u) = u) (u : E) :
    fderiv ℝ (gaugeLift K) x u =
      (gaugeLift K x).comp (augmentedForm κ Γ₂ G₂ x (J u)) -
      (augmentedForm κ Γ₁ G₁ x u).comp (gaugeLift K x) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [sub_apply, comp_apply, fderiv_gaugeLift_apply hK,
    augmentedForm_apply, gaugeLift_apply]
  apply Prod.ext
  · change fderiv ℝ K x u z.1 =
      K x (Γ₂ x (J u) z.1 + z.2 • J u) - (Γ₁ x u (K x z.1) + z.2 • u)
    have h := congrArg (fun L : E →L[ℝ] E => L z.1) (hΓ u)
    change fderiv ℝ K x u z.1 = K x (Γ₂ x (J u) z.1) - Γ₁ x u (K x z.1) at h
    simp only [map_add, map_smul, hJ]
    rw [h]
    abel
  · change 0 = -κ * G₂ x (J u) z.1 - (-κ * G₁ x u (K x z.1))
    simp only [hG, hJ]
    ring
end OMA.CoordinateAugmented
end
noncomputable section
open Set Filter
open scoped Topology
namespace OMA.FlatFrameAnalysis
variable {E F R : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
omit [CompleteSpace R] in
theorem gauge_comp_parallel_on
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {A : E → E →L[ℝ] R} {B : F → F →L[ℝ] R}
    {ψ : E → F} {C : E → R} {Q : F → R}
    (hψ : DifferentiableOn ℝ ψ U) (hψV : MapsTo ψ U V)
    (hC : DifferentiableOn ℝ C U) (hQ : DifferentiableOn ℝ Q V)
    (hgauge : ∀ x ∈ U, ∀ u, fderiv ℝ C x u =
      C x * B (ψ x) (fderiv ℝ ψ x u) - A x u * C x)
    (hparallel : ∀ y ∈ V, ∀ v, fderiv ℝ Q y v = -(B y v) * Q y) :
    DifferentiableOn ℝ (fun x => C x * Q (ψ x)) U ∧
      ∀ x ∈ U, ∀ u, fderiv ℝ (fun y => C y * Q (ψ y)) x u =
        -(A x u) * (C x * Q (ψ x)) := by
  refine ⟨hC.mul (hQ.comp hψ hψV), ?_⟩
  intro x hx u
  have hc := (hC x hx).differentiableAt (hU.mem_nhds hx)
  have hψx := (hψ x hx).differentiableAt (hU.mem_nhds hx)
  have hq := (hQ (ψ x) (hψV hx)).differentiableAt (hV.mem_nhds (hψV hx))
  have hcomp := hq.hasFDerivAt.comp x hψx.hasFDerivAt
  have hmul := hc.hasFDerivAt.mul' hcomp
  have hd := congrArg (fun L : E →L[ℝ] R => L u) hmul.fderiv
  change fderiv ℝ (fun y => C y * Q (ψ y)) x u =
    C x * fderiv ℝ Q (ψ x) (fderiv ℝ ψ x u) +
      fderiv ℝ C x u * Q (ψ x) at hd
  rw [hd, hgauge x hx u, hparallel (ψ x) (hψV hx)]
  simp only [mul_neg, sub_mul, mul_assoc, neg_mul]
  abel
theorem exists_const_transition_of_gauge_comp
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hconn : IsConnected U)
    {A : E → E →L[ℝ] R} {B : F → F →L[ℝ] R}
    {ψ : E → F} {C P : E → R} {Q : F → R}
    (hψ : DifferentiableOn ℝ ψ U) (hψV : MapsTo ψ U V)
    (hC : DifferentiableOn ℝ C U) (hP : DifferentiableOn ℝ P U)
    (hQ : DifferentiableOn ℝ Q V)
    (hunitC : ∀ x ∈ U, IsUnit (C x))
    (hunitP : ∀ x ∈ U, IsUnit (P x))
    (hunitQ : ∀ y ∈ V, IsUnit (Q y))
    (hgauge : ∀ x ∈ U, ∀ u, fderiv ℝ C x u =
      C x * B (ψ x) (fderiv ℝ ψ x u) - A x u * C x)
    (hparallelP : ∀ x ∈ U, ∀ u, fderiv ℝ P x u = -(A x u) * P x)
    (hparallelQ : ∀ y ∈ V, ∀ v, fderiv ℝ Q y v = -(B y v) * Q y) :
    ∃ D : R, IsUnit D ∧ ∀ x ∈ U, C x * Q (ψ x) = P x * D := by
  obtain ⟨hCQ, hparallelCQ⟩ := gauge_comp_parallel_on hU hV hψ hψV hC hQ
    hgauge hparallelQ
  obtain ⟨D, hD⟩ := exists_const_transition_of_parallel hU hconn.2 hP hCQ
    hunitP hparallelP hparallelCQ
  obtain ⟨x₀, hx₀⟩ := hconn.1
  have heq : D = Ring.inverse (P x₀) * (C x₀ * Q (ψ x₀)) := by
    rw [hD x₀ hx₀, Ring.inverse_mul_cancel_left _ _ (hunitP x₀ hx₀)]
  refine ⟨D, ?_, hD⟩
  rw [heq]
  exact (hunitP x₀ hx₀).ringInverse.mul
    ((hunitC x₀ hx₀).mul (hunitQ (ψ x₀) (hψV hx₀)))
end OMA.FlatFrameAnalysis
end
noncomputable section
open Bundle Set Manifold Function
open scoped ContDiff Manifold Bundle Topology
namespace OMA.ProductAugmentedGauge
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductFiberTransition OMA.ProductCoordinateData
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Extended := Coordinates × ℝ
abbrev End := Extended →L[ℝ] Extended
theorem christoffel_other_at_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    CoordinateFromFrame.christoffel ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x =
        christoffel other (transition pole other x) := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] Coordinates) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      ∑ k, (isLocalFrameOn_productFrame other).coeff k p
        (OMA.S_mo_473763.connection ProductModel (productFrame other i) (productFrame other j) p) •
          coordinateBasis k
  change F (chartMap pole x) = F (chartMap other (transition pole other x))
  exact congrArg F (chartMap_transition pole other hx).symm
theorem metric_other_at_transition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) :
    CoordinateFromFrame.metric ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x =
        metric other (transition pole other x) := by
  let F : S2S1 → Coordinates →L[ℝ] (Coordinates →L[ℝ] ℝ) := fun p =>
    coordinateBasis.constrL fun i => coordinateBasis.constrL fun j =>
      inner ℝ (productFrame other i p) (productFrame other j p)
  change F (chartMap pole x) = F (chartMap other (transition pole other x))
  exact congrArg F (chartMap_transition pole other hx).symm
theorem gauge_fiberTransition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fderiv ℝ (fiberTransition pole other) x u =
      (fiberTransition pole other x).comp
        (christoffel other (transition pole other x) (fderiv ℝ (transition pole other) x u)) -
      (christoffel pole x u).comp (fiberTransition pole other x) := by
  have h := FrameGaugeCoordinates.gauge_changeMatrix ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other) (chartMap pole)
    (isOpen_chartOpen pole) (isOpen_chartOpen other) (isOpen_overlap_all pole other)
    (contMDiff_chartMap pole) (fun y _ => chartMap_mem_chartOpen pole y)
    (fun _ hy => hy) hx (frame_direction pole x) (fderiv ℝ (transition pole other) x)
    (fiberTransition_fderiv_transition pole other hx) u
  change fderiv ℝ (fiberTransition pole other) x u =
    (fiberTransition pole other x).comp
      (CoordinateFromFrame.christoffel ProductModel coordinateBasis
        (isLocalFrameOn_productFrame other) (chartMap pole) x
          (fderiv ℝ (transition pole other) x u)) -
    (christoffel pole x u).comp (fiberTransition pole other x) at h
  rw [christoffel_other_at_transition pole other hx] at h
  exact h
theorem metric_fiberTransition (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (v w : Coordinates) :
    metric other (transition pole other x) v w =
      metric pole x (fiberTransition pole other x v) (fiberTransition pole other x w) := by
  have h := FrameGaugeCoordinates.metric_changeMatrix ProductModel coordinateBasis
    (isLocalFrameOn_productFrame pole) (isLocalFrameOn_productFrame other) (chartMap pole)
    x (chartMap_mem_chartOpen pole x) hx v w
  change CoordinateFromFrame.metric ProductModel coordinateBasis
      (isLocalFrameOn_productFrame other) (chartMap pole) x v w =
    metric pole x (fiberTransition pole other x v) (fiberTransition pole other x w) at h
  rw [metric_other_at_transition pole other hx] at h
  exact h
theorem gauge_augmentedTransition (κ : ℝ) (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (u : Coordinates) :
    fderiv ℝ (augmentedTransition pole other) x u =
      augmentedTransition pole other x *
        augmented κ other (transition pole other x) (fderiv ℝ (transition pole other) x u) -
      augmented κ pole x u * augmentedTransition pole other x := by
  have hK := ((contDiffOn_fiberTransition pole other).contDiffAt
    ((isOpen_overlap_all pole other).mem_nhds hx)).differentiableAt (by simp)
  exact CoordinateAugmented.gaugeLift_augmentedForm (κ := κ)
    (Γ₁ := christoffel pole) (Γ₂ := fun y => christoffel other (transition pole other y))
    (G₁ := metric pole) (G₂ := fun y => metric other (transition pole other y))
    (K := fiberTransition pole other) (fderiv ℝ (transition pole other) x) hK
    (gauge_fiberTransition pole other hx) (metric_fiberTransition pole other hx)
    (fiberTransition_fderiv_transition pole other hx) u
theorem pairing_augmentedTransition (κ : ℝ) (pole other : S2) {x : Coordinates}
    (hx : x ∈ overlap pole other) (z w : Extended) :
    CoordinateAugmented.coordinatePairing κ (metric pole) x
      (augmentedTransition pole other x z) (augmentedTransition pole other x w) =
    CoordinateAugmented.coordinatePairing κ (metric other) (transition pole other x) z w := by
  change κ * metric pole x (fiberTransition pole other x z.1)
      (fiberTransition pole other x w.1) + z.2 * w.2 =
    κ * metric other (transition pole other x) z.1 w.1 + z.2 * w.2
  rw [metric_fiberTransition pole other hx]
theorem exists_const_frame_transition {κ : ℝ} (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) :
    ∃ D : End, IsUnit D ∧ ∀ x ∈ overlap pole other,
      augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D := by
  apply FlatFrameAnalysis.exists_const_transition_of_gauge_comp
    (U := overlap pole other) (V := Set.univ)
    (A := augmented κ pole) (B := augmented κ other)
    (ψ := transition pole other) (C := augmentedTransition pole other)
    (P := d₁.P) (Q := d₂.P)
    (isOpen_overlap_all pole other) isOpen_univ (isConnected_overlap pole other hne)
  · exact (contDiffOn_transition pole other).differentiableOn (by simp)
  · exact fun _ _ => Set.mem_univ _
  · exact (contDiffOn_augmentedTransition pole other).differentiableOn (by simp)
  · exact (d₁.smooth_P.differentiable (by simp)).differentiableOn
  · exact (d₂.smooth_P.differentiable (by simp)).differentiableOn
  · exact fun _ hx => augmentedTransition_isUnit pole other hx
  · exact fun x _ => d₁.unit_P x
  · exact fun x _ => d₂.unit_P x
  · exact fun _ hx => gauge_augmentedTransition κ pole other hx
  · intro x _ u
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp] using d₁.parallel x u
  · intro x _ u
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.neg_comp] using d₂.parallel x u
theorem exists_const_developing_transition {κ : ℝ} (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) :
    ∃ D : End, IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z w, CoordinateAugmented.coordinatePairing κ (metric pole) 0 (D z) (D w) =
        CoordinateAugmented.coordinatePairing κ (metric other) 0 z w) := by
  obtain ⟨D, hD, hframe⟩ := exists_const_frame_transition pole other hne d₁ d₂
  obtain ⟨x₀, hx₀⟩ := (isConnected_overlap pole other hne).1
  refine ⟨D, hD, hframe, ?_, ?_, ?_⟩
  · intro x hx
    exact FlatFrameAnalysis.developing_eq_of_frame_transition
      (d₁.unit_P x) (d₂.unit_P (transition pole other x)) (hframe x hx)
      (augmentedTransition_heightOne pole other x)
  · exact FlatFrameAnalysis.transition_conjugates_holonomy
      hx₀ ((overlap_add_vertical_iff pole other x₀ (2 * Real.pi)).mpr hx₀)
      (d₁.unit_P x₀) hframe (transition_add_vertical pole other x₀ (2 * Real.pi))
      (augmentedTransition_periodic pole other x₀)
      (d₁.deck_frame x₀) (d₂.deck_frame (transition pole other x₀))
  · intro z w
    have he (v : Extended) :
        augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) v) =
          d₁.P x₀ (D v) :=
      congrArg (fun L : End => L v) (hframe x₀ hx₀)
    calc
      _ = CoordinateAugmented.coordinatePairing κ (metric pole) x₀
          (d₁.P x₀ (D z)) (d₁.P x₀ (D w)) := (d₁.pairing_parallel x₀ (D z) (D w)).symm
      _ = CoordinateAugmented.coordinatePairing κ (metric pole) x₀
          (augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) z))
          (augmentedTransition pole other x₀ (d₂.P (transition pole other x₀) w)) := by
        rw [he, he]
      _ = CoordinateAugmented.coordinatePairing κ (metric other) (transition pole other x₀)
          (d₂.P (transition pole other x₀) z) (d₂.P (transition pole other x₀) w) :=
        pairing_augmentedTransition κ pole other hx₀ _ _
      _ = _ := d₂.pairing_parallel (transition pole other x₀) z w
theorem exists_compatible_developmentData {κ : ℝ}
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ)
    (pole other : S2) (hne : other ≠ pole) :
    ∃ (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other) (D : End),
      IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z w, CoordinateAugmented.coordinatePairing κ (metric pole) 0 (D z) (D w) =
        CoordinateAugmented.coordinatePairing κ (metric other) 0 z w) := by
  obtain ⟨d₁⟩ := exists_developmentData hκ pole
  obtain ⟨d₂⟩ := exists_developmentData hκ other
  obtain ⟨D, hD⟩ := exists_const_developing_transition pole other hne d₁ d₂
  exact ⟨d₁, d₂, D, hD⟩
end OMA.ProductAugmentedGauge
end
noncomputable section
namespace OMA.ProductFlatGaugeConservation
open Bundle Set Manifold Function
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductFiberTransition OMA.ProductCoordinateData OMA.ProductAugmentedGauge
open scoped ContDiff Manifold Bundle Topology
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
abbrev Full := Coordinates × ℝ
theorem height_const_frame_transition (pole other : S2)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    {x : Coordinates} (hx : x ∈ overlap pole other)
    {D : Full →L[ℝ] Full}
    (hframe : augmentedTransition pole other x * d₂.P (transition pole other x) =
      d₁.P x * D) (z : Full) : (D z).2 = z.2 :=
  d₁.height_comparison_zero d₂ x (transition pole other x) (fun _ => rfl) hframe z
theorem metric_const_frame_transition_kernel (pole other : S2)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    {x : Coordinates} (hx : x ∈ overlap pole other)
    {D : Full →L[ℝ] Full}
    (hframe : augmentedTransition pole other x * d₂.P (transition pole other x) =
      d₁.P x * D) (z w : Full) (hz : z.2 = 0) (hw : w.2 = 0) :
    metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 := by
  apply d₁.metric_comparison_zero_kernel d₂ x (transition pole other x)
    (fun _ => rfl) ?_ hframe z w hz hw
  intro a b
  change metric pole x (fiberTransition pole other x a.1) (fiberTransition pole other x b.1) =
    metric other (transition pole other x) a.1 b.1
  exact (metric_fiberTransition pole other hx a.1 b.1).symm
theorem exists_const_flat_developing_transition (pole other : S2) (hne : other ≠ pole)
    (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other) :
    ∃ D : Full →L[ℝ] Full, IsUnit D ∧
      (∀ x ∈ overlap pole other,
        augmentedTransition pole other x * d₂.P (transition pole other x) = d₁.P x * D) ∧
      (∀ x ∈ overlap pole other,
        Ring.inverse (d₁.P x) (0, 1) = D (Ring.inverse (d₂.P (transition pole other x)) (0, 1))) ∧
      D * d₂.holonomy = d₁.holonomy * D ∧
      (∀ z, (D z).2 = z.2) ∧
      ∀ z w, z.2 = 0 → w.2 = 0 →
        metric pole 0 (D z).1 (D w).1 = metric other 0 z.1 w.1 := by
  obtain ⟨D, hD, hframe, hdev, hhol, _⟩ :=
    exists_const_developing_transition pole other hne d₁ d₂
  obtain ⟨x, hx⟩ := (isConnected_overlap pole other hne).1
  exact ⟨D, hD, hframe, hdev, hhol,
    height_const_frame_transition pole other d₁ d₂ hx (hframe x hx),
    metric_const_frame_transition_kernel pole other d₁ d₂ hx (hframe x hx)⟩
end OMA.ProductFlatGaugeConservation
end
noncomputable section
namespace OMA.CoordinateAugmented
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X]
theorem isLocalHomeomorph_fst_of_height_preserving
    {f : X → E × ℝ}
    (hf : IsLocalHomeomorph (fun x => (f x).1))
    (hfheight : ∀ x, (f x).2 = 1)
    {D : (E × ℝ) →L[ℝ] (E × ℝ)} (hD : IsUnit D)
    (hDheight : ∀ z, (D z).2 = z.2) :
    IsLocalHomeomorph (fun x => (D (f x)).1) := by
  have hLunit := isUnit_heightKernelMap D hD hDheight
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hLunit.unit
  have hL (u : E) : L u = heightKernelMap D u := by
    change (hLunit.unit : E →L[ℝ] E) u = _
    rw [hLunit.unit_spec]
  let e : E ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight (heightTranslation D))
  have he : (fun x => (D (f x)).1) = e ∘ (fun x => (f x).1) := by
    funext x
    change (D (f x)).1 = L (f x).1 + heightTranslation D
    rw [hL]
    have h := congrArg Prod.fst (height_preserving_block D hDheight (f x))
    simpa only [hfheight, one_smul] using h
  rw [he]
  exact e.isLocalHomeomorph.comp hf
end OMA.CoordinateAugmented
end
noncomputable section
namespace OMA.ProductGlobalDeveloping
open Bundle Set ContinuousLinearMap
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented
open scoped Bundle ContDiff Manifold
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem height_localMap_zero {pole : S2} (d : DevelopmentData 0 pole) (x : Coordinates) :
    (localMap d x).2 = 1 :=
  height_flat_developing d.unit_P d.height_P_zero x
def flatMap {pole other : S2} (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
    (D : Augmented →L[ℝ] Augmented) (p : Cover) : EuclideanSpace ℝ (Fin 3) :=
  d₁.e0 (glued d₁ d₂ D p).1
variable {pole other : S2}
  (d₁ : DevelopmentData 0 pole) (d₂ : DevelopmentData 0 other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
include hmatch in
theorem height_glued_zero (hne : pole ≠ other)
    (hDheight : ∀ z, (D z).2 = z.2) (p : Cover) :
    (glued d₁ d₂ D p).2 = 1 := by
  have hp : p ∈ patch pole ∪ patch other := by rw [patch_union pole other hne]; trivial
  rcases hp with hp | hp
  · rw [glued_eq_first d₁ d₂ D hp]
    exact height_localMap_zero d₁ _
  · rw [glued_eq_second d₁ d₂ D hmatch hp, hDheight]
    exact height_localMap_zero d₂ _
include hmatch in
theorem isLocalHomeomorph_flatMap (hne : pole ≠ other) (hD : IsUnit D)
    (hDheight : ∀ z, (D z).2 = z.2) :
    IsLocalHomeomorph (flatMap d₁ d₂ D) := by
  apply OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts (chart pole) (chart other)
    (by simpa only [chart_source] using patch_union pole other hne)
  · have he : flatMap d₁ d₂ D ∘ (chart pole).symm =
        fun x => d₁.e0 (localMap d₁ x).1 := by
      funext x
      simp only [Function.comp_apply, flatMap, glued_comp_first_chart]
    rw [he]
    exact d₁.e0.toHomeomorph.isLocalHomeomorph.comp
      (isLocalHomeomorph_flatDeveloping (contDiff_infty.mp d₁.smooth_P 1)
        d₁.unit_P d₁.normalized_P d₁.parallel)
  · have he : flatMap d₁ d₂ D ∘ (chart other).symm =
        fun x => d₁.e0 (D (localMap d₂ x)).1 := by
      funext x
      simp only [Function.comp_apply, flatMap, glued_comp_second_chart d₁ d₂ D hmatch]
    rw [he]
    exact d₁.e0.toHomeomorph.isLocalHomeomorph.comp
      (isLocalHomeomorph_fst_of_height_preserving
        (isLocalHomeomorph_flatDeveloping (contDiff_infty.mp d₂.smooth_P 1)
          d₂.unit_P d₂.normalized_P d₂.parallel)
        (height_localMap_zero d₂) hD hDheight)
include hmatch in
theorem exists_affine_holonomy_flatMap (hne : pole ≠ other)
    (hDheight : ∀ z, (D z).2 = z.2)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)), ∀ p : Cover,
      flatMap d₁ d₂ D (p.1, p.2 + 2 * Real.pi) = A (flatMap d₁ d₂ D p) + b := by
  have hHheight := height_holonomy_zero d₁.normalized_P d₁.deck_frame d₁.height_P_zero
  have hHkernel := metric_holonomy_zero_kernel d₁.normalized_P d₁.deck_frame
    (by simpa using d₁.periodic_metric 0) d₁.metric_P_zero_kernel
  obtain ⟨A, hA⟩ := exists_affine_isometry_of_height_kernel (metric pole 0)
    d₁.e0 d₁.normalized_metric d₁.unit_holonomy.ringInverse
    (height_inverse_of_preserving d₁.unit_holonomy hHheight)
    (metric_kernel_inverse_of_preserving d₁.unit_holonomy hHheight hHkernel)
  refine ⟨A, d₁.e0 (heightTranslation (Ring.inverse d₁.holonomy)), fun p => ?_⟩
  unfold flatMap
  rw [glued_deck_equivariant d₁ d₂ D hmatch hne hconj]
  simpa only [height_glued_zero d₁ d₂ D hmatch hne hDheight, one_smul] using
    hA (glued d₁ d₂ D p)
end OMA.ProductGlobalDeveloping
namespace OMA.ModelDevelopingBridges
open Bundle Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductCoordinateData
open OMA.ProductGlobalDeveloping OMA.ProductFlatGaugeConservation
open scoped Bundle Manifold ContDiff
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem euclideanDevelopingData_of_constantCurvatureZero
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel 0) :
    EuclideanDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁⟩ := exists_developmentData hκ pole
  obtain ⟨d₂⟩ := exists_developmentData hκ (-pole)
  obtain ⟨D, hD, _, hmatch, hconj, hDheight, _⟩ :=
    exists_const_flat_developing_transition pole (-pole) hne.symm d₁ d₂
  refine ⟨2 * Real.pi, mul_pos (by norm_num) Real.pi_pos,
    flatMap d₁ d₂ D, isLocalHomeomorph_flatMap d₁ d₂ D hmatch hne hD hDheight, ?_⟩
  obtain ⟨A, b, hdeck⟩ := exists_affine_holonomy_flatMap d₁ d₂ D hmatch hne hDheight hconj
  exact ⟨A, b, fun s t => hdeck (s, t)⟩
end OMA.ModelDevelopingBridges
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
abbrev ModelSpatial := EuclideanSpace ℝ (Fin 3)
def scaledSpatialEquiv (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) :
    E ≃L[ℝ] ModelSpatial :=
  e.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
@[simp] theorem scaledSpatialEquiv_apply
    (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) (u : E) :
    scaledSpatialEquiv e c hc u = c • e u := rfl
def scaledAmbientEquiv (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) :
    (E × ℝ) ≃L[ℝ] (ModelSpatial × ℝ) :=
  (scaledSpatialEquiv e c hc).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
@[simp] theorem scaledAmbientEquiv_apply
    (e : E ≃L[ℝ] ModelSpatial) (c : ℝ) (hc : c ≠ 0) (z : E × ℝ) :
    scaledAmbientEquiv e c hc z = (c • e z.1, z.2) := rfl
def positiveModelPairing (z w : ModelSpatial × ℝ) : ℝ := ⟪z.1, w.1⟫ + z.2 * w.2
def negativeModelPairing (z w : ModelSpatial × ℝ) : ℝ := z.2 * w.2 - ⟪z.1, w.1⟫
theorem positiveModelPairing_scaled
    {κ : ℝ} (hκ : 0 < κ) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    positiveModelPairing
      (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne' z)
      (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne' w) =
      coordinatePairing κ G 0 z w := by
  simp only [positiveModelPairing, scaledAmbientEquiv_apply, real_inner_smul_left,
    real_inner_smul_right, he, coordinatePairing]
  rw [← mul_assoc, Real.mul_self_sqrt hκ.le]
theorem negativeModelPairing_scaled
    {κ : ℝ} (hκ : κ < 0) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    negativeModelPairing
      (scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne' z)
      (scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne' w) =
      coordinatePairing κ G 0 z w := by
  simp only [negativeModelPairing, scaledAmbientEquiv_apply, real_inner_smul_left,
    real_inner_smul_right, he, coordinatePairing]
  rw [← mul_assoc, Real.mul_self_sqrt (neg_nonneg.mpr hκ.le)]
  ring
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OMA.CoordinateAugmented
def ambientToEuclidean : (ModelSpatial × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearEquiv.prodComm ℝ ModelSpatial ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3))).trans
        ((Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)).toContinuousLinearEquiv.trans
          (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 4)).symm))
@[simp] theorem ambientToEuclidean_zero (z : ModelSpatial × ℝ) :
    ambientToEuclidean z 0 = z.2 := rfl
@[simp] theorem ambientToEuclidean_succ (z : ModelSpatial × ℝ) (i : Fin 3) :
    ambientToEuclidean z i.succ = z.1 i := rfl
theorem inner_ambientToEuclidean (z w : ModelSpatial × ℝ) :
    ⟪ambientToEuclidean z, ambientToEuclidean w⟫ = positiveModelPairing z w := by
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [ambientToEuclidean_zero, ambientToEuclidean_succ, positiveModelPairing,
    PiLp.inner_apply, Real.inner_apply]
  ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def positiveAmbientEquiv {κ : ℝ} (hκ : 0 < κ) (e : E ≃L[ℝ] ModelSpatial) :
    (E × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (scaledAmbientEquiv e (Real.sqrt κ) (Real.sqrt_pos.mpr hκ).ne').trans ambientToEuclidean
theorem inner_positiveAmbientEquiv
    {κ : ℝ} (hκ : 0 < κ) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    ⟪positiveAmbientEquiv hκ e z, positiveAmbientEquiv hκ e w⟫ =
      coordinatePairing κ G 0 z w := by
  exact (inner_ambientToEuclidean _ _).trans (positiveModelPairing_scaled hκ G e he z w)
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem isLocalHomeomorph_of_contDiff_injective_fderiv_equiv
    (e : E ≃L[ℝ] V) {f : E → V} (hf : ContDiff ℝ 1 f)
    (hinj : ∀ x, Function.Injective (fderiv ℝ f x)) : IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  let L : E ≃L[ℝ] V :=
    ((fderiv ℝ f x).toLinearMap.linearEquivOfInjective (hinj x)
      e.toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hd : HasFDerivAt f (L : E →L[ℝ] V) x := by
    exact ((hf.differentiable (by decide)) x).hasFDerivAt
  exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hd (by decide),
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by decide), rfl⟩
end OMA.CoordinateAugmented
namespace OMA.HyperbolicDeveloping
def spatialHomeomorph : Hyperboloid ≃ₜ Spatial where
  toFun x := x.val.1
  invFun v := ⟨(v, Real.sqrt (1 + ‖v‖ ^ 2)), by
    constructor
    · rw [H_self, Real.sq_sqrt (by positivity)]
      ring
    · exact Real.sqrt_pos.mpr (by positivity)⟩
  left_inv x := by
    apply Subtype.ext
    change (x.val.1, Real.sqrt (1 + ‖x.val.1‖ ^ 2)) = x.val
    apply Prod.ext
    · rfl
    · change Real.sqrt (1 + ‖x.val.1‖ ^ 2) = x.val.2
      have h := x.property.1
      rw [H_self] at h
      have heq : 1 + ‖x.val.1‖ ^ 2 = x.val.2 ^ 2 := by linarith
      rw [heq, Real.sqrt_sq (le_of_lt x.property.2)]
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_id.prodMk ((continuous_const.add (continuous_norm.pow 2)).sqrt)
@[simp] theorem spatialHomeomorph_apply (x : Hyperboloid) :
    spatialHomeomorph x = x.val.1 := rfl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem injective_fderiv_spatial_of_hyperboloid_tangent
    {F : E → Ambient} (hF : Differentiable ℝ F)
    (hfuture : ∀ x, 0 < (F x).2)
    (htangent : ∀ x u, H (F x) (fderiv ℝ F x u) = 0)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) (x : E) :
    Function.Injective (fderiv ℝ (fun y => (F y).1) x) := by
  intro u v huv
  rw [fderiv.fst (hF x)] at huv
  change (fderiv ℝ F x u).1 = (fderiv ℝ F x v).1 at huv
  have hz : (fderiv ℝ F x u - fderiv ℝ F x v).1 = 0 := by
    simp only [Prod.fst_sub, huv, sub_self]
  have ht : H (F x) (fderiv ℝ F x u - fderiv ℝ F x v) = 0 := by
    rw [map_sub, htangent, htangent, sub_self]
  rw [H_apply, hz, inner_zero_right, sub_zero] at ht
  have hz' : (fderiv ℝ F x u - fderiv ℝ F x v).2 = 0 :=
    (mul_eq_zero.mp ht).resolve_left (ne_of_gt (hfuture x))
  exact hinj x (sub_eq_zero.mp (Prod.ext hz hz'))
theorem isLocalHomeomorph_hyperboloidLift
    (e : E ≃L[ℝ] Spatial) {F : E → Ambient}
    (hF : ContDiff ℝ 1 F) (hunit : ∀ x, H (F x) (F x) = 1)
    (hfuture : ∀ x, 0 < (F x).2)
    (htangent : ∀ x u, H (F x) (fderiv ℝ F x u) = 0)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) :
    IsLocalHomeomorph (fun x => (⟨F x, hunit x, hfuture x⟩ : Hyperboloid)) := by
  have hs := OMA.CoordinateAugmented.isLocalHomeomorph_of_contDiff_injective_fderiv_equiv
    e hF.fst (injective_fderiv_spatial_of_hyperboloid_tangent
      (hF.differentiable (by decide)) hfuture htangent hinj)
  have h := spatialHomeomorph.symm.isLocalHomeomorph.comp hs
  have heq : (fun x => spatialHomeomorph.symm ((F x).1)) =
      (fun x => (⟨F x, hunit x, hfuture x⟩ : Hyperboloid)) := by
    funext x
    exact spatialHomeomorph.symm_apply_apply ⟨F x, hunit x, hfuture x⟩
  simpa only [Function.comp_def, heq] using h
end OMA.HyperbolicDeveloping
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff
namespace OMA.CoordinateAugmented
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
def normalizedDeveloping (L : (E × ℝ) ≃L[ℝ] V)
    (P : E → (E × ℝ) →L[ℝ] (E × ℝ)) (x : E) : V :=
  L (Ring.inverse (P x) (0, 1))
theorem contDiff_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V) {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    {n : WithTop ℕ∞} (hP : ContDiff ℝ n P) (hunit : ∀ x, IsUnit (P x)) :
    ContDiff ℝ n (normalizedDeveloping L P) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact L.contDiff.comp
    (OMA.FlatFrameAnalysis.contDiff_inverse_frame_apply hP contDiff_const hunit
      (η := fun _ => (0, 1)))
theorem normalizedDeveloping_zero
    (L : (E × ℝ) ≃L[ℝ] V) {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hzero : P 0 = ContinuousLinearMap.id ℝ (E × ℝ)) :
    normalizedDeveloping L P 0 = L (0, 1) := by
  simp only [normalizedDeveloping, hzero]
  change L (Ring.inverse (1 : (E × ℝ) →L[ℝ] (E × ℝ)) (0, 1)) = L (0, 1)
  rw [Ring.inverse_one]
  rfl
theorem fderiv_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x))
    (x u : E) :
    fderiv ℝ (normalizedDeveloping L P) x u = L (Ring.inverse (P x) (u, 0)) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hF : Differentiable ℝ (fun y => Ring.inverse (P y) (0, 1)) :=
    (hP.inverse hunit).clm_apply (differentiable_const (0, 1))
  have hd := L.hasFDerivAt.comp x (hF x).hasFDerivAt
  have hsolder : ∀ y w, augmentedForm κ Γ G y w (0, 1) = (inl ℝ E ℝ) w :=
    augmentedForm_heightOne κ Γ G
  rw [show fderiv ℝ (normalizedDeveloping L P) x =
    L.toContinuousLinearMap.comp (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x)
    from hd.fderiv]
  change L (fderiv ℝ (fun y => Ring.inverse (P y) (0, 1)) x u) = _
  rw [OMA.FlatFrameAnalysis.fderiv_developing_of_solder (0, 1) (inl ℝ E ℝ)
    hP hunit hparallel hsolder]
  rfl
theorem injective_fderiv_normalizedDeveloping
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {Γ : E → E →L[ℝ] (E →L[ℝ] E)}
    {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    {P : E → (E × ℝ) →L[ℝ] (E × ℝ)}
    (hP : Differentiable ℝ P) (hunit : ∀ x, IsUnit (P x))
    (hparallel : ∀ x u,
      fderiv ℝ P x u = -(augmentedForm κ Γ G x u).comp (P x)) (x : E) :
    Function.Injective (fderiv ℝ (normalizedDeveloping L P) x) := by
  intro u v huv
  rw [fderiv_normalizedDeveloping L hP hunit hparallel,
    fderiv_normalizedDeveloping L hP hunit hparallel] at huv
  have h := congrArg (P x) (L.injective huv)
  rw [frame_mul_inverse_apply _ (hunit x), frame_mul_inverse_apply _ (hunit x)] at h
  exact congrArg Prod.fst h
def normalizedHolonomy (L : (E × ℝ) ≃L[ℝ] V)
    (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C) : V ≃L[ℝ] V :=
  L.symm.trans ((ContinuousLinearEquiv.ofUnit hC.ringInverse.unit).trans L)
theorem normalizedHolonomy_apply
    (L : (E × ℝ) ≃L[ℝ] V) (C : (E × ℝ) →L[ℝ] (E × ℝ)) (hC : IsUnit C)
    (z : V) : normalizedHolonomy L C hC z = L (Ring.inverse C (L.symm z)) := by
  change L ((hC.ringInverse.unit : (E × ℝ) →L[ℝ] (E × ℝ)) (L.symm z)) = _
  rw [hC.ringInverse.unit_spec]
theorem normalizedHolonomy_preserves_pairing
    (L : (E × ℝ) ≃L[ℝ] V)
    {κ : ℝ} {G : E → E →L[ℝ] (E →L[ℝ] ℝ)}
    (B : V → V → ℝ)
    (hL : ∀ z w, B (L z) (L w) = coordinatePairing κ G 0 z w)
    {C : (E × ℝ) →L[ℝ] (E × ℝ)} (hC : IsUnit C)
    (hpair : ∀ z w,
      coordinatePairing κ G 0 (C z) (C w) = coordinatePairing κ G 0 z w)
    (v w : V) :
    B (normalizedHolonomy L C hC v) (normalizedHolonomy L C hC w) = B v w := by
  rw [normalizedHolonomy_apply, normalizedHolonomy_apply, hL,
    coordinatePairing_inverse_holonomy hC hpair, ← hL,
    L.apply_symm_apply, L.apply_symm_apply]
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.CoordinateAugmented
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
def negativeAmbientEquiv {κ : ℝ} (hκ : κ < 0) (e : E ≃L[ℝ] ModelSpatial) :
    (E × ℝ) ≃L[ℝ] OMA.HyperbolicDeveloping.Ambient :=
  scaledAmbientEquiv e (Real.sqrt (-κ)) (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
theorem H_negativeAmbientEquiv
    {κ : ℝ} (hκ : κ < 0) (G : E → E →L[ℝ] (E →L[ℝ] ℝ))
    (e : E ≃L[ℝ] ModelSpatial) (he : ∀ u v, ⟪e u, e v⟫ = G 0 u v)
    (z w : E × ℝ) :
    OMA.HyperbolicDeveloping.H (negativeAmbientEquiv hκ e z) (negativeAmbientEquiv hκ e w) =
      coordinatePairing κ G 0 z w :=
  negativeModelPairing_scaled hκ G e he z w
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Set
open scoped ContDiff Manifold
namespace OMA.CoordinateAugmented
variable {E V M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) 1 M]
theorem isLocalHomeomorph_of_contMDiff_injective_mfderiv
    (e : E ≃L[ℝ] V) {f : E → M}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x)) :
    IsLocalHomeomorph f := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro x
  let c := chartAt V (f x)
  have hxc : f x ∈ c.source := mem_chart_source V (f x)
  have hc : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) 1 c (f x) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, V)) (n := 1) (x := f x)).contMDiffAt
      (c.open_source.mem_nhds hxc)
  have hfd := (hf x).mdifferentiableAt (by decide)
  have hcd := hc.mdifferentiableAt (by decide)
  have hfc : ContDiffAt ℝ 1 (c ∘ f) x := (hc.comp x (hf x)).contDiffAt
  have hdf : fderiv ℝ (c ∘ f) x =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f x)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp x hcd hfd
  have hic : Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (f x)) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, V)) (f x)).mfderiv_injective hxc
  have hifc : Function.Injective (fderiv ℝ (c ∘ f) x) := by
    rw [hdf]
    exact hic.comp (hinj x)
  let L : E ≃L[ℝ] V :=
    ((fderiv ℝ (c ∘ f) x).toLinearMap.linearEquivOfInjective hifc
      e.toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have hd : HasFDerivAt (c ∘ f) (L : E →L[ℝ] V) x :=
    (hfc.differentiableAt (by decide)).hasFDerivAt
  let φ := hfc.toOpenPartialHomeomorph (c ∘ f) hd (by decide)
  have hxφ : x ∈ φ.source := hfc.mem_toOpenPartialHomeomorph_source hd (by decide)
  have hcomp : IsLocalHomeomorphOn (c ∘ f) {x} := by
    intro y hy
    have hyx : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨φ, hxφ, rfl⟩
  have hclocal : IsLocalHomeomorphOn c (f '' {x}) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyx : y = x := mem_singleton_iff.mp hy
    subst y
    exact ⟨c, hxc, rfl⟩
  exact (hcomp.of_comp_left hclocal (fun y _ => hf.continuous.continuousAt)) x (mem_singleton x)
end OMA.CoordinateAugmented
end
noncomputable section
open ContinuousLinearMap Metric Set
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.CoordinateAugmented
abbrev ModelSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem isLocalHomeomorph_sphereLift
    (e : E ≃L[ℝ] ModelSpatial) {F : E → EuclideanSpace ℝ (Fin 4)}
    (hF : ContDiff ℝ 1 F) (hmem : ∀ x, F x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hinj : ∀ x, Function.Injective (fderiv ℝ F x)) :
    IsLocalHomeomorph (fun x => (⟨F x, hmem x⟩ : ModelSphere)) := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let f : E → ModelSphere := fun x => ⟨F x, hmem x⟩
  have hf : ContMDiff 𝓘(ℝ, E) (𝓡 3) 1 f := hF.contMDiff.codRestrict_sphere hmem
  apply isLocalHomeomorph_of_contMDiff_injective_mfderiv e hf
  intro x u v huv
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : ModelSphere → EuclideanSpace ℝ (Fin 4)) (f x) :=
    (contMDiff_coe_sphere (m := 1) (n := 3)).contMDiffAt.mdifferentiableAt (by decide)
  have hfd := (hf x).mdifferentiableAt (by decide)
  have hu := mfderiv_comp_apply x hcoe hfd u
  have hv := mfderiv_comp_apply x hcoe hfd v
  have hmid := congrArg
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : ModelSphere → EuclideanSpace ℝ (Fin 4)) (f x)) huv
  have hpoint := hu.trans (hmid.trans hv.symm)
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x) u =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x) v at hpoint
  have hm (w : E) : NormedSpace.fromTangentSpace (F x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F x w) =
        fderiv ℝ F x w := by
    rw [mfderiv_eq_fderiv]
    rfl
  apply hinj x
  exact (hm u).symm.trans
    ((congrArg (NormedSpace.fromTangentSpace (F x)) hpoint).trans (hm v))
def sphereIsometry (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ModelSphere ≃ᵢ ModelSphere where
  toFun x := ⟨A x.val, by simpa only [mem_sphere_zero_iff_norm, A.norm_map] using x.property⟩
  invFun x := ⟨A.symm x.val, by simpa only [mem_sphere_zero_iff_norm, A.symm.norm_map] using x.property⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x.val)
  right_inv x := Subtype.ext (A.apply_symm_apply x.val)
  isometry_toFun := fun x y => A.isometry x.val y.val
@[simp] theorem sphereIsometry_apply_val
    (A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) (x : ModelSphere) :
    (sphereIsometry A x).val = A x.val := rfl
end OMA.CoordinateAugmented
end
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
def normalizedGlobal (L : Augmented ≃L[ℝ] V) {κ : ℝ} {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented) (p : Cover) : V :=
  L (glued d₁ d₂ D p)
variable (L : Augmented ≃L[ℝ] V) {κ : ℝ} {pole other : S2}
  (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
  (D : Augmented →L[ℝ] Augmented)
  (hmatch : ∀ x ∈ overlap pole other,
    localMap d₁ x = D (localMap d₂ (transition pole other x)))
theorem normalizedGlobal_comp_first_chart (x : Coordinates) :
    normalizedGlobal L d₁ d₂ D ((chart pole).symm x) =
      normalizedDeveloping L d₁.P x := by
  change L (glued d₁ d₂ D ((chart pole).symm x)) = L (localMap d₁ x)
  rw [glued_comp_first_chart]
include hmatch in
theorem normalizedGlobal_comp_second_chart (x : Coordinates) :
    normalizedGlobal L d₁ d₂ D ((chart other).symm x) = L (D (localMap d₂ x)) := by
  change L (glued d₁ d₂ D ((chart other).symm x)) = _
  rw [glued_comp_second_chart d₁ d₂ D hmatch]
theorem contDiff_normalizedGlobal_first_chart :
    ContDiff ℝ ∞ (fun x => normalizedGlobal L d₁ d₂ D ((chart pole).symm x)) := by
  have he : (fun x => normalizedGlobal L d₁ d₂ D ((chart pole).symm x)) =
      normalizedDeveloping L d₁.P := funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
  rw [he]
  exact contDiff_normalizedDeveloping L d₁.smooth_P d₁.unit_P
include hmatch in
theorem contDiff_normalizedGlobal_second_chart :
    ContDiff ℝ ∞ (fun x => normalizedGlobal L d₁ d₂ D ((chart other).symm x)) := by
  have he : (fun x => normalizedGlobal L d₁ d₂ D ((chart other).symm x)) =
      (fun x => L (D (localMap d₂ x))) :=
    funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
  rw [he]
  exact L.contDiff.comp (D.contDiff.comp d₂.smooth_developing)
theorem injective_fderiv_normalizedGlobal_first_chart (x : Coordinates) :
    Function.Injective
      (fderiv ℝ (fun y => normalizedGlobal L d₁ d₂ D ((chart pole).symm y)) x) := by
  have he : (fun y => normalizedGlobal L d₁ d₂ D ((chart pole).symm y)) =
      normalizedDeveloping L d₁.P := funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
  rw [he]
  exact injective_fderiv_normalizedDeveloping L
    (d₁.smooth_P.differentiable (by simp)) d₁.unit_P d₁.parallel x
include hmatch in
theorem injective_fderiv_normalizedGlobal_second_chart (hD : IsUnit D) (x : Coordinates) :
    Function.Injective
      (fderiv ℝ (fun y => normalizedGlobal L d₁ d₂ D ((chart other).symm y)) x) := by
  have he : (fun y => normalizedGlobal L d₁ d₂ D ((chart other).symm y)) =
      (fun y => L (D (localMap d₂ y))) :=
    funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
  rw [he]
  have hd := L.hasFDerivAt.comp x
    (D.hasFDerivAt.comp x
      (((d₂.smooth_developing.differentiable (by simp)) x).hasFDerivAt))
  rw [show fderiv ℝ (fun y => L (D (localMap d₂ y))) x =
    L.toContinuousLinearMap.comp (D.comp (fderiv ℝ (localMap d₂) x)) from hd.fderiv]
  exact L.injective.comp ((ContinuousLinearMap.isUnit_iff_bijective.mp hD).1.comp
    (d₂.injective_derivative x))
include hmatch in
theorem contMDiff_normalizedGlobal (hne : pole ≠ other) :
    ContMDiff CoverModel 𝓘(ℝ, V) ∞ (normalizedGlobal L d₁ d₂ D) :=
  L.contDiff.contMDiff.comp (contMDiff_glued d₁ d₂ D hmatch hne)
theorem normalizedGlobal_first_origin :
    normalizedGlobal L d₁ d₂ D ((chart pole).symm 0) = L (0, 1) := by
  rw [normalizedGlobal_comp_first_chart, normalizedDeveloping_zero L d₁.normalized_P]
include hmatch in
theorem normalizedGlobal_equivariant (hne : pole ≠ other)
    (hconj : D * d₂.holonomy = d₁.holonomy * D) (p : Cover) :
    normalizedGlobal L d₁ d₂ D (p.1, p.2 + 2 * Real.pi) =
      normalizedHolonomy L d₁.holonomy d₁.unit_holonomy (normalizedGlobal L d₁ d₂ D p) := by
  rw [normalizedHolonomy_apply]
  change L (glued d₁ d₂ D (p.1, p.2 + 2 * Real.pi)) =
    L (Ring.inverse d₁.holonomy (L.symm (L (glued d₁ d₂ D p))))
  rw [L.symm_apply_apply, glued_deck_equivariant d₁ d₂ D hmatch hne hconj]
end OMA.ProductGlobalModels
end
noncomputable section
open Set ContinuousLinearMap Bundle Metric
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem sphericalDevelopingData_of_compatible
    {κ : ℝ} (hpos : 0 < κ) {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented)
    (hmatch : ∀ x ∈ overlap pole other,
      localMap d₁ x = D (localMap d₂ (transition pole other x)))
    (hne : pole ≠ other) (hD : IsUnit D)
    (hconj : D * d₂.holonomy = d₁.holonomy * D)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) :
    OMA.ModelDevelopingBridges.SphericalDevelopingData := by
  let L := positiveAmbientEquiv hpos d₁.e0
  let F := normalizedGlobal L d₁ d₂ D
  have hL := inner_positiveAmbientEquiv hpos (metric pole) d₁.e0 d₁.normalized_metric
  have hFunit (p : Cover) : ⟪F p, F p⟫ = 1 := by
    change ⟪L (glued d₁ d₂ D p), L (glued d₁ d₂ D p)⟫ = 1
    rw [hL, glued_quadric d₁ d₂ D hmatch hne hDpair]
  have hmem (p : Cover) : F p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_eq_sqrt_real_inner, hFunit, Real.sqrt_one]
  let dev : Cover → ModelSphere := fun p => ⟨F p, hmem p⟩
  have hfirst : IsLocalHomeomorph (dev ∘ (chart pole).symm) :=
    isLocalHomeomorph_sphereLift d₁.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_first_chart L d₁ d₂ D) 1)
      (fun x => hmem ((chart pole).symm x))
      (injective_fderiv_normalizedGlobal_first_chart L d₁ d₂ D)
  have hsecond : IsLocalHomeomorph (dev ∘ (chart other).symm) :=
    isLocalHomeomorph_sphereLift d₂.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_second_chart L d₁ d₂ D hmatch) 1)
      (fun x => hmem ((chart other).symm x))
      (injective_fderiv_normalizedGlobal_second_chart L d₁ d₂ D hmatch hD)
  have hcover : (chart pole).source ∪ (chart other).source = univ := by
    simpa only [chart_source] using patch_union pole other hne
  have hlocal : IsLocalHomeomorph dev :=
    OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts
      (chart pole) (chart other) hcover hfirst hsecond
  let B := normalizedHolonomy L d₁.holonomy d₁.unit_holonomy
  have hBinner (z w : EuclideanSpace ℝ (Fin 4)) : ⟪B z, B w⟫ = ⟪z, w⟫ :=
    normalizedHolonomy_preserves_pairing L (fun z w => ⟪z, w⟫) hL
      d₁.unit_holonomy d₁.pairing_holonomy z w
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    { B.toLinearEquiv with
      norm_map' := fun z => by
        change ‖B z‖ = ‖z‖
        rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hBinner] }
  refine ⟨2 * Real.pi, by positivity, dev, hlocal, sphereIsometry A, ?_⟩
  intro s t
  apply Subtype.ext
  exact normalizedGlobal_equivariant L d₁ d₂ D hmatch hne hconj (s, t)
theorem sphericalDevelopingData_of_constantCurvature
    {κ : ℝ} (hpos : 0 < κ)
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ) :
    OMA.ModelDevelopingBridges.SphericalDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁, d₂, D, hD, _, hmatch, hconj, hDpair⟩ :=
    OMA.ProductAugmentedGauge.exists_compatible_developmentData hκ pole (-pole) hne.symm
  exact sphericalDevelopingData_of_compatible hpos d₁ d₂ D hmatch hne hD hconj hDpair
end OMA.ProductGlobalModels
end
noncomputable section
namespace OMA.HyperbolicDeveloping
theorem future_of_continuous_unit_positive_at
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) {F : X → Ambient} (hF : Continuous F)
    (hunit : ∀ x, H (F x) (F x) = 1) (hbase : 0 < (F x₀).2) :
    ∀ x, 0 < (F x).2 := by
  intro x
  by_contra hx
  have hxle : (F x).2 ≤ 0 := le_of_not_gt hx
  obtain ⟨y, hy⟩ := intermediate_value_univ x x₀ hF.snd ⟨hxle, hbase.le⟩
  change (F y).2 = 0 at hy
  have hu := hunit y
  rw [H_self, hy] at hu
  nlinarith [sq_nonneg ‖(F y).1‖]
theorem future_of_continuous_unit_at
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) {F : X → Ambient} (hF : Continuous F)
    (hunit : ∀ x, H (F x) (F x) = 1) (hbase : F x₀ = (0, 1)) :
    ∀ x, 0 < (F x).2 :=
  future_of_continuous_unit_positive_at x₀ hF hunit (by rw [hbase]; norm_num)
end OMA.HyperbolicDeveloping
end
noncomputable section
open Set ContinuousLinearMap Bundle
open scoped ContDiff Manifold RealInnerProductSpace
namespace OMA.ProductGlobalModels
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap OMA.ProductDevelopingAtlas
open OMA.ProductCoordinateData OMA.CoordinateAugmented OMA.ProductGlobalDeveloping
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem hyperbolicDevelopingData_of_compatible
    {κ : ℝ} (hneg : κ < 0) {pole other : S2}
    (d₁ : DevelopmentData κ pole) (d₂ : DevelopmentData κ other)
    (D : Augmented →L[ℝ] Augmented)
    (hmatch : ∀ x ∈ overlap pole other,
      localMap d₁ x = D (localMap d₂ (transition pole other x)))
    (hne : pole ≠ other) (hD : IsUnit D)
    (hconj : D * d₂.holonomy = d₁.holonomy * D)
    (hDpair : ∀ z w,
      coordinatePairing κ (metric pole) 0 (D z) (D w) =
        coordinatePairing κ (metric other) 0 z w) :
    OMA.ModelDevelopingBridges.HyperbolicDevelopingData := by
  let L := negativeAmbientEquiv hneg d₁.e0
  let F := normalizedGlobal L d₁ d₂ D
  have hL := H_negativeAmbientEquiv hneg (metric pole) d₁.e0 d₁.normalized_metric
  have hunit (p : Cover) : OMA.HyperbolicDeveloping.H (F p) (F p) = 1 := by
    change OMA.HyperbolicDeveloping.H (L (glued d₁ d₂ D p))
      (L (glued d₁ d₂ D p)) = 1
    rw [hL, glued_quadric d₁ d₂ D hmatch hne hDpair]
  have hbase : F ((chart pole).symm 0) = (0, 1) := by
    rw [show F ((chart pole).symm 0) = L (0, 1) from
      normalizedGlobal_first_origin L d₁ d₂ D]
    simp [L, negativeAmbientEquiv]
  have hfuture := OMA.HyperbolicDeveloping.future_of_continuous_unit_at
    ((chart pole).symm 0)
    (contMDiff_normalizedGlobal L d₁ d₂ D hmatch hne).continuous hunit hbase
  have htangent₁ (x u : Coordinates) :
      OMA.HyperbolicDeveloping.H (F ((chart pole).symm x))
        (fderiv ℝ (fun y => F ((chart pole).symm y)) x u) = 0 := by
    have he : (fun y => F ((chart pole).symm y)) = normalizedDeveloping L d₁.P :=
      funext (normalizedGlobal_comp_first_chart L d₁ d₂ D)
    change OMA.HyperbolicDeveloping.H ((fun y => F ((chart pole).symm y)) x)
      (fderiv ℝ (fun y => F ((chart pole).symm y)) x u) = 0
    rw [he, fderiv_normalizedDeveloping L
      (d₁.smooth_P.differentiable (by simp)) d₁.unit_P d₁.parallel]
    change OMA.HyperbolicDeveloping.H (L (Ring.inverse (d₁.P x) (0, 1)))
      (L (Ring.inverse (d₁.P x) (u, 0))) = 0
    rw [hL, coordinatePairing_inverseFrame d₁.unit_P d₁.pairing_parallel]
    simp [coordinatePairing]
  have htangent₂ (x u : Coordinates) :
      OMA.HyperbolicDeveloping.H (F ((chart other).symm x))
        (fderiv ℝ (fun y => F ((chart other).symm y)) x u) = 0 := by
    have he : (fun y => F ((chart other).symm y)) =
        (fun y => L (D (localMap d₂ y))) :=
      funext (normalizedGlobal_comp_second_chart L d₁ d₂ D hmatch)
    have hd := L.hasFDerivAt.comp x
      (D.hasFDerivAt.comp x
        (((d₂.smooth_developing.differentiable (by simp)) x).hasFDerivAt))
    have hdf : fderiv ℝ (fun y => L (D (localMap d₂ y))) x u =
        L (D (Ring.inverse (d₂.P x) (u, 0))) := by
      rw [show fderiv ℝ (fun y => L (D (localMap d₂ y))) x =
        L.toContinuousLinearMap.comp (D.comp (fderiv ℝ (localMap d₂) x)) from hd.fderiv]
      change L (D (fderiv ℝ (fun y => Ring.inverse (d₂.P y) (0, 1)) x u)) = _
      rw [d₂.derivative_developing]
    change OMA.HyperbolicDeveloping.H ((fun y => F ((chart other).symm y)) x)
      (fderiv ℝ (fun y => F ((chart other).symm y)) x u) = 0
    rw [he, hdf]
    change OMA.HyperbolicDeveloping.H (L (D (Ring.inverse (d₂.P x) (0, 1))))
      (L (D (Ring.inverse (d₂.P x) (u, 0)))) = 0
    rw [hL, hDpair, coordinatePairing_inverseFrame d₂.unit_P d₂.pairing_parallel]
    simp [coordinatePairing]
  let dev : Cover → OMA.HyperbolicDeveloping.Hyperboloid :=
    fun p => ⟨F p, hunit p, hfuture p⟩
  have hfirst : IsLocalHomeomorph (dev ∘ (chart pole).symm) :=
    OMA.HyperbolicDeveloping.isLocalHomeomorph_hyperboloidLift d₁.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_first_chart L d₁ d₂ D) 1)
      (fun x => hunit ((chart pole).symm x))
      (fun x => hfuture ((chart pole).symm x)) htangent₁
      (injective_fderiv_normalizedGlobal_first_chart L d₁ d₂ D)
  have hsecond : IsLocalHomeomorph (dev ∘ (chart other).symm) :=
    OMA.HyperbolicDeveloping.isLocalHomeomorph_hyperboloidLift d₂.e0
      (contDiff_infty.mp (contDiff_normalizedGlobal_second_chart L d₁ d₂ D hmatch) 1)
      (fun x => hunit ((chart other).symm x))
      (fun x => hfuture ((chart other).symm x)) htangent₂
      (injective_fderiv_normalizedGlobal_second_chart L d₁ d₂ D hmatch hD)
  have hcover : (chart pole).source ∪ (chart other).source = univ := by
    simpa only [chart_source] using patch_union pole other hne
  have hlocal : IsLocalHomeomorph dev :=
    OMA.TwoChartGluing.isLocalHomeomorph_of_two_charts
      (chart pole) (chart other) hcover hfirst hsecond
  let A := normalizedHolonomy L d₁.holonomy d₁.unit_holonomy
  have hAH (z w : OMA.HyperbolicDeveloping.Ambient) :
      OMA.HyperbolicDeveloping.H (A z) (A w) = OMA.HyperbolicDeveloping.H z w :=
    normalizedHolonomy_preserves_pairing L (fun z w => OMA.HyperbolicDeveloping.H z w)
      hL d₁.unit_holonomy d₁.pairing_holonomy z w
  refine ⟨2 * Real.pi, by positivity, dev, hlocal, A, hAH, ?_⟩
  intro s t
  exact normalizedGlobal_equivariant L d₁ d₂ D hmatch hne hconj (s, t)
theorem hyperbolicDevelopingData_of_constantCurvature
    {κ : ℝ} (hneg : κ < 0)
    (hκ : OMA.S_mo_473763.HasConstantCurvatureTensor (M := S2S1) ProductModel κ) :
    OMA.ModelDevelopingBridges.HyperbolicDevelopingData := by
  let pole : S2 := Classical.arbitrary S2
  have hne : pole ≠ -pole := ne_neg_of_mem_unit_sphere ℝ pole
  obtain ⟨d₁, d₂, D, hD, _, hmatch, hconj, hDpair⟩ :=
    OMA.ProductAugmentedGauge.exists_compatible_developmentData hκ pole (-pole) hne.symm
  exact hyperbolicDevelopingData_of_compatible hneg d₁ d₂ D hmatch hne hD hconj hDpair
end OMA.ProductGlobalModels
end
noncomputable section
open Bundle
open scoped ContDiff Manifold Bundle
namespace OMA.NoEinsteinSphereCircle
open Taghavi.NoEinsteinRoute OMA.ProductCoordinateGap
theorem product_finrank_three : Module.finrank ℝ ProductVector = 3 := by
  simp [ProductVector, E2, E1]
section FixedMetric
variable [RiemannianBundle (fun p : S2S1 => TangentSpace ProductModel p)]
  [IsContMDiffRiemannianBundle ProductModel ∞ ProductVector
    (fun p : S2S1 => TangentSpace ProductModel p)]
theorem modelDevelopingClaim_proved :
    ModelDevelopingBridges.ModelDevelopingClaim ProductModel product_finrank_three := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ hpos hκ
    exact ProductGlobalModels.sphericalDevelopingData_of_constantCurvature hpos hκ
  · exact ModelDevelopingBridges.euclideanDevelopingData_of_constantCurvatureZero
  · intro κ hneg hκ
    exact ProductGlobalModels.hyperbolicDevelopingData_of_constantCurvature hneg hκ
end FixedMetric
theorem modelDevelopingBridges_proved :
    ModelDevelopingBridges.ModelDevelopingBridges ProductModel product_finrank_three := by
  intro g
  letI := g
  intro hg
  letI := hg
  exact modelDevelopingClaim_proved
theorem not_admitsEinsteinMetric :
    ¬ S_mo_473763.admitsEinsteinMetric (M := S2S1) ((𝓡 2).prod (𝓡 1)) :=
  ModelDevelopingBridges.not_admitsEinsteinMetric_of_model_developing_bridges
    ProductModel product_finrank_three modelDevelopingBridges_proved
end OMA.NoEinsteinSphereCircle
end

theorem mo473763_sol_h2 : OMA.R_mo_473763_R1.H2 :=
  OMA.NoEinsteinSphereCircle.not_admitsEinsteinMetric

end OMAWrap_H2

theorem OMA.solution : type_of% @OMA.S_mo_473763.main :=
  OMA.R_mo_473763_R1.main mo473763_sol_h1 mo473763_sol_h2 mo473763_sol_h3
