import OMAStatements.S_mo_331913
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open OMA.S_mo_331913
open scoped ContDiff

private lemma not_deformable_of_nonempty (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin n → ℂ) M] [Nonempty M] :
    ¬ DeformableToProjective n M := by
  rintro ⟨fam, t, ht0, _, _, h, _, _⟩
  let S : Set ℂ := Set.range fam.π \ {0}
  have htS : t ∈ S := by
    refine ⟨?_, ht0⟩
    let m : M := Classical.arbitrary M
    exact ⟨(h m).1, (h m).2⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨⟨x, rfl⟩, hw0⟩
    obtain ⟨i, hx, _, W, hW_open, hz₀W, hF, G, hG_diff, hG_eq, hdG⟩ := fam.submersion x hw0
    set z₀ : Fin (fam.Y.N i) → ℂ := (fam.Y.e i ⟨x, hx⟩).1
    have hz₀V : z₀ ∈ fam.Y.V i := (fam.Y.e i ⟨x, hx⟩).2.1
    have hU₀_open : IsOpen (W ∩ fam.Y.V i) := hW_open.inter (fam.Y.openV i)
    have hz₀U₀ : z₀ ∈ W ∩ fam.Y.V i := ⟨hz₀W, hz₀V⟩
    have hG_sub : G '' (W ∩ fam.Y.V i) ⊆ Set.range fam.π := by
      rintro _ ⟨z, ⟨hzW, hzV⟩, rfl⟩
      let y : fam.Y.U i := (fam.Y.e i).symm ⟨z, hzV, hF z hzW hzV⟩
      refine ⟨y.1, ?_⟩
      have hey : (fam.Y.e i y).1 = z := by
        simp [y]
      rw [hG_eq y.1 y.2 (by simpa [hey] using hzW), hey]
    have hex_v : ∃ v : Fin (fam.Y.N i) → ℂ, fderiv ℂ G z₀ v ≠ 0 := by
      by_contra h
      push Not at h
      exact hdG (ContinuousLinearMap.ext h)
    obtain ⟨v, hv⟩ := hex_v
    let φ : ℂ → (Fin (fam.Y.N i) → ℂ) := fun c => z₀ + c • v
    let g : ℂ → ℂ := G ∘ φ
    have hφ_cont : Continuous φ :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hφ0 : φ 0 = z₀ := by simp [φ]
    have hpre_open : IsOpen (φ ⁻¹' (W ∩ fam.Y.V i)) := hU₀_open.preimage hφ_cont
    have h0_mem : (0 : ℂ) ∈ φ ⁻¹' (W ∩ fam.Y.V i) := by simpa [hφ0] using hz₀U₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_mem
    have hφ_diff : ∀ c : ℂ, HasDerivAt φ v c := fun c => by
      simpa [φ] using ((hasDerivAt_id c).smul_const v).const_add z₀
    have hg_diffOn : DifferentiableOn ℂ g (Metric.ball 0 r) := by
      intro c hc
      have hcW : φ c ∈ W := (hball hc).1
      have hGc : DifferentiableAt ℂ G (φ c) := hG_diff.differentiableAt (hW_open.mem_nhds hcW)
      exact (hGc.comp c (hφ_diff c).differentiableAt).differentiableWithinAt
    have hg_anal : AnalyticAt ℂ g 0 :=
      hg_diffOn.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    have hG_at : HasFDerivAt G (fderiv ℂ G z₀) (φ 0) := by
      rw [hφ0]
      exact (hG_diff.differentiableAt (hW_open.mem_nhds hz₀W)).hasFDerivAt
    have hg_deriv : HasDerivAt g (fderiv ℂ G z₀ v) 0 :=
      hG_at.comp_hasDerivAt 0 (hφ_diff 0)
    have hg_strict : HasStrictDerivAt g (fderiv ℂ G z₀ v) 0 := by
      simpa [hg_deriv.deriv] using hg_anal.hasStrictDerivAt
    have hnhds : Filter.map g (nhds 0) = nhds (g 0) :=
      hg_strict.map_nhds_eq hv
    have hg0 : g 0 = fam.π x := by
      dsimp [g]
      rw [hφ0, ← hG_eq x hx hz₀W]
    have hmem_range : Set.range fam.π ∈ nhds (fam.π x) := by
      rw [← hg0, ← hnhds]
      refine Filter.mem_of_superset (Filter.image_mem_map (Metric.ball_mem_nhds 0 hr)) ?_
      rintro _ ⟨c, hc, rfl⟩
      exact hG_sub ⟨φ c, hball hc, rfl⟩
    have hne0_nhds : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ nhds (fam.π x) :=
      isOpen_compl_singleton.mem_nhds hw0
    exact Filter.inter_mem hmem_range hne0_nhds
  have hClosed : IsClosed (Set.range fam.π) := fam.properπ.isClosedMap.isClosed_range
  let γ : ℝ → ℂ := fun s => (s : ℂ) * t
  have hγ_cont : Continuous γ := Complex.continuous_ofReal.mul continuous_const
  let A : Set ℝ := γ ⁻¹' S
  let B : Set ℝ := γ ⁻¹' (Set.range fam.π)ᶜ
  have hA_open : IsOpen A := hS_open.preimage hγ_cont
  have hB_open : IsOpen B := hClosed.isOpen_compl.preimage hγ_cont
  have hsub : Set.Ici (1 : ℝ) ⊆ A ∪ B := by
    intro s hs
    by_cases hmem : γ s ∈ Set.range fam.π
    · left
      refine ⟨hmem, ?_⟩
      have hs0 : (s : ℂ) ≠ 0 := by
        exact_mod_cast (show s ≠ 0 by linarith [Set.mem_Ici.mp hs])
      exact mul_ne_zero hs0 ht0
    · right
      exact hmem
  have hdisj : Set.Ici (1 : ℝ) ∩ (A ∩ B) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hA, hB⟩
    exact hB hA.1
  have h1A : (Set.Ici (1 : ℝ) ∩ A).Nonempty := by
    refine ⟨1, Set.mem_Ici.mpr le_rfl, ?_⟩
    simpa [A, γ] using htS
  let s : ℝ := 1 / ‖t‖ + 1
  have hs1 : s ∈ Set.Ici (1 : ℝ) := by
    simp only [Set.mem_Ici, s]
    have : 0 ≤ 1 / ‖t‖ := by positivity
    linarith
  have hsB : s ∈ B := by
    intro hmem
    obtain ⟨x, hx⟩ := hmem
    have hlt : ‖fam.π x‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using fam.disk x
    have htnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    have hs_pos : 0 < s := by linarith [Set.mem_Ici.mp hs1]
    have hnorm : ‖γ s‖ = 1 + ‖t‖ := by
      dsimp [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      dsimp [s]
      field_simp [htnorm.ne']
    rw [hx, hnorm] at hlt
    linarith
  have hcontra := isPreconnected_Ici A B hA_open hB_open hsub h1A ⟨s, hs1, hsB⟩
  rw [hdisj] at hcontra
  exact hcontra.ne_empty rfl

private lemma zero_manifold_closed : IsClosedComplexManifold 0 (Fin 0 → ℂ) :=
  ⟨inferInstance, ⟨0⟩, inferInstance⟩

private lemma zero_manifold_kahler : IsKahler 0 (Fin 0 → ℂ) := by
  refine ⟨Unit, fun _ => Set.univ, fun _ => OpenPartialHomeomorph.refl (Fin 0 → ℂ),
    fun _ _ => (0 : ℝ), fun _ => isOpen_univ, fun _ => ⟨(), trivial⟩,
    fun _ => ?_, fun _ => by simp, fun _ => ?_, fun _ _ _ _ _ => ?_⟩
  · exact chart_mem_atlas (Fin 0 → ℂ) (0 : Fin 0 → ℂ)
  · refine ⟨contDiffOn_const, ?_⟩
    intro z _ v hv
    exact False.elim (hv (Subsingleton.elim v 0))
  · intro v
    simp [hess]

theorem OMA.solution : type_of% @OMA.S_mo_331913.main := by
  refine ⟨?_, ?_⟩
  · intro sys
    refine ⟨0, Fin 0 → ℂ, inferInstance, inferInstance,
      zero_manifold_closed,
      ⟨sys.kahlerSymmetry 0 (Fin 0 → ℂ) zero_manifold_closed zero_manifold_kahler,
       sys.kahlerDegeneration 0 (Fin 0 → ℂ) zero_manifold_closed zero_manifold_kahler⟩,
      not_deformable_of_nonempty 0 (Fin 0 → ℂ)⟩
  · exact ⟨0, Fin 0 → ℂ, inferInstance, inferInstance,
      zero_manifold_closed, zero_manifold_kahler,
      not_deformable_of_nonempty 0 (Fin 0 → ℂ)⟩
