import OMAStatements.S_mo_2460

namespace OMA.P_mo_2460

open SimpleGraph Finset

private lemma sum_routes {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ x : Fin n, ∑ y : Fin n, OMA.S_mo_2460.routes G x y =
      ∑ z : Fin n, ((G.degree z : ℤ) ^ 2) := by
  have h1 : ∀ x y : Fin n, OMA.S_mo_2460.routes G x y =
      (if x = y then (0 : ℤ) else (Fintype.card (G.commonNeighbors x y) : ℤ)) +
      (if G.Adj x y then (1 : ℤ) else 0) := by
    intro x y
    unfold OMA.S_mo_2460.routes
    split_ifs with hxy hadj
    · subst hxy; exact absurd hadj (G.loopless.irrefl x)
    · simp
    · rfl
    · rfl
  simp_rw [h1, Finset.sum_add_distrib]
  have h_adj : ∑ x : Fin n, ∑ y : Fin n, (if G.Adj x y then (1 : ℤ) else 0) =
      ∑ z : Fin n, (G.degree z : ℤ) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← G.card_neighborFinset_eq_degree]
    simp [SimpleGraph.neighborFinset, Finset.sum_boole]
  have h_cn : ∑ x : Fin n, ∑ y : Fin n,
      (if x = y then (0 : ℤ) else (Fintype.card (G.commonNeighbors x y) : ℤ)) =
      ∑ z : Fin n, ((G.degree z : ℤ) * ((G.degree z : ℤ) - 1)) := by
    have hcard : ∀ x y : Fin n, (Fintype.card (G.commonNeighbors x y) : ℤ) =
        ∑ z : Fin n, (if G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) := by
      intro x y
      rw [Fintype.card_subtype, Finset.sum_boole]
      norm_cast
      congr 1
      ext z
      simp [SimpleGraph.commonNeighbors, G.adj_comm]
    have hstep : ∑ x : Fin n, ∑ y : Fin n,
        (if x = y then (0 : ℤ) else (Fintype.card (G.commonNeighbors x y) : ℤ)) =
        ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n,
          (if x ≠ y ∧ G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) := by
      calc ∑ x : Fin n, ∑ y : Fin n,
              (if x = y then (0 : ℤ) else (Fintype.card (G.commonNeighbors x y) : ℤ))
          = ∑ x : Fin n, ∑ y : Fin n, ∑ z : Fin n,
              (if x ≠ y ∧ G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hxy : x = y
            · simp [hxy]
            · rw [if_neg hxy, hcard x y]
              refine Finset.sum_congr rfl fun z _ => by simp [hxy]
        _ = ∑ x : Fin n, ∑ z : Fin n, ∑ y : Fin n,
              (if x ≠ y ∧ G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ z : Fin n, ∑ x : Fin n, ∑ y : Fin n,
              (if x ≠ y ∧ G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) := Finset.sum_comm
    rw [hstep]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : ∑ x : Fin n, ∑ y : Fin n,
        (if x ≠ y ∧ G.Adj z x ∧ G.Adj z y then (1 : ℤ) else 0) =
        (∑ x : Fin n, if G.Adj z x then (1 : ℤ) else 0) *
        (∑ y : Fin n, if G.Adj z y then (1 : ℤ) else 0) -
        (∑ x : Fin n, if G.Adj z x then (1 : ℤ) else 0) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hzx : G.Adj z x
      · simp only [hzx, true_and, ↓reduceIte, one_mul]
        have hsplit : ∑ y : Fin n, (if G.Adj z y then (1 : ℤ) else 0) =
            (if G.Adj z x then (1 : ℤ) else 0) +
            ∑ y ∈ Finset.univ.erase x, (if G.Adj z y then (1 : ℤ) else 0) :=
          (Finset.add_sum_erase Finset.univ (fun y => if G.Adj z y then (1 : ℤ) else 0)
            (Finset.mem_univ x)).symm
        have h2 : ∑ y : Fin n, (if x ≠ y ∧ G.Adj z y then (1 : ℤ) else 0) =
            ∑ y ∈ Finset.univ.erase x, (if G.Adj z y then (1 : ℤ) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : x ≠ y := Ne.symm (Finset.mem_erase.mp hy).1
          simp [hne]
        rw [h2, hsplit, if_pos hzx]
        ring
      · simp [hzx]
    rw [hz]
    have hdeg : (∑ x : Fin n, if G.Adj z x then (1 : ℤ) else 0) = (G.degree z : ℤ) := by
      rw [← G.card_neighborFinset_eq_degree]
      simp [SimpleGraph.neighborFinset, Finset.sum_boole]
    rw [hdeg]
    ring
  rw [h_adj, h_cn, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => by ring

private lemma challenge_of_params {n k l μ : ℕ} {b : ℤ}
    (hn : 1 ≤ n) (hμ : 0 < μ) (hl : l + 1 = μ)
    (hk2 : (k : ℤ) ^ 2 = ((n : ℤ) - 1) * (μ : ℤ))
    (hb : b = (n : ℤ) * (k : ℤ) ^ 2 * (μ : ℤ)) :
    OMA.S_mo_2460.challenge n k l μ b := by
  intro G _ hsum
  have hsumZ : (∑ x : Fin n, (G.degree x : ℤ)) = (n : ℤ) * (k : ℤ) := by
    exact_mod_cast hsum
  have hdiag : ∑ x : Fin n, ∑ y : Fin n, (if x = y then (0 : ℤ) else 1) =
      (n : ℤ) * ((n : ℤ) - 1) := by
    have : ∀ x : Fin n, ∑ y : Fin n, (if x = y then (0 : ℤ) else (1 : ℤ)) = (n : ℤ) - 1 := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      simp only [↓reduceIte, zero_add]
      have h1 : ∑ y ∈ Finset.univ.erase x, (if x = y then (0 : ℤ) else (1 : ℤ)) =
          ∑ _y ∈ Finset.univ.erase x, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [if_neg (Ne.symm (Finset.mem_erase.mp hy).1)]
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin]
      simp only [nsmul_eq_mul, mul_one]
      omega
    simp_rw [this, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hid : OMA.S_mo_2460.collisions G - b =
      (∑ x : Fin n, ∑ y : Fin n, if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) +
      2 * (μ : ℤ) * (∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2) := by
    have hs1 : ∑ x : Fin n, ∑ y : Fin n,
        (if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) =
        OMA.S_mo_2460.collisions G - 2 * (μ : ℤ) * (∑ z : Fin n, (G.degree z : ℤ) ^ 2) +
        (μ : ℤ) ^ 2 * ((n : ℤ) * ((n : ℤ) - 1)) := by
      have hexp : ∀ x y : Fin n,
          (if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) =
          (OMA.S_mo_2460.routes G x y) ^ 2 - 2 * (μ : ℤ) * OMA.S_mo_2460.routes G x y +
          (μ : ℤ) ^ 2 * (if x = y then (0 : ℤ) else 1) := by
        intro x y
        by_cases hxy : x = y
        · simp [hxy, OMA.S_mo_2460.routes]
        · simp only [if_neg hxy]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [sum_routes, hdiag]
      rfl
    have hs2 : ∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2 =
        (∑ z : Fin n, (G.degree z : ℤ) ^ 2) - (n : ℤ) * (k : ℤ) ^ 2 := by
      have hexp : ∀ z : Fin n, ((G.degree z : ℤ) - k) ^ 2 =
          (G.degree z : ℤ) ^ 2 - 2 * (k : ℤ) * (G.degree z : ℤ) + (k : ℤ) ^ 2 := fun z => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsumZ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      ring
    rw [hs1, hs2, hb]
    have hmul : (μ : ℤ) ^ 2 * ((n : ℤ) * ((n : ℤ) - 1)) = (n : ℤ) * (k : ℤ) ^ 2 * (μ : ℤ) := by
      calc (μ : ℤ) ^ 2 * ((n : ℤ) * ((n : ℤ) - 1))
          = (n : ℤ) * (((n : ℤ) - 1) * (μ : ℤ)) * (μ : ℤ) := by ring
        _ = (n : ℤ) * (k : ℤ) ^ 2 * (μ : ℤ) := by rw [← hk2]
    rw [hmul]
    ring
  have hnn1 : 0 ≤ ∑ x : Fin n, ∑ y : Fin n,
      if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2 := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs
    · exact le_refl 0
    · exact sq_nonneg _
  have hnn2 : 0 ≤ ∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2 :=
    Finset.sum_nonneg fun z _ => sq_nonneg _
  have hμZ : (0 : ℤ) < (μ : ℤ) := by exact_mod_cast hμ
  have hnn2' : 0 ≤ 2 * (μ : ℤ) * (∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2) :=
    mul_nonneg (by omega) hnn2
  constructor
  · omega
  · constructor
    · intro heq
      have hz1 : (∑ x : Fin n, ∑ y : Fin n,
          if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) = 0 := by omega
      have hz2' : 2 * (μ : ℤ) * (∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2) = 0 := by omega
      have hz2 : ∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2 = 0 :=
        (mul_eq_zero.mp hz2').resolve_left (by omega)
      have hdeg : ∀ z : Fin n, G.degree z = k := by
        intro z
        have hterm : ((G.degree z : ℤ) - k) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg _)).mp hz2 z (Finset.mem_univ z)
        have : (G.degree z : ℤ) = k := sub_eq_zero.mp (sq_eq_zero_iff.mp hterm)
        exact_mod_cast this
      have hrt : ∀ x y : Fin n, x ≠ y → OMA.S_mo_2460.routes G x y = μ := by
        intro x y hxy
        have hx0 : ∑ y' : Fin n,
            (if x = y' then (0 : ℤ) else (OMA.S_mo_2460.routes G x y' - μ) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ =>
            Finset.sum_nonneg fun y' _ => by split_ifs; exact le_refl 0; exact sq_nonneg _)).mp hz1 x (Finset.mem_univ x)
        have hxy0 : (if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => by
            split_ifs; exact le_refl 0; exact sq_nonneg _)).mp hx0 y (Finset.mem_univ y)
        rw [if_neg hxy] at hxy0
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hxy0)
      refine ⟨Fintype.card_fin n, hdeg, ?_, ?_⟩
      · intro v w hvw
        have hr := hrt v w (G.ne_of_adj hvw)
        unfold OMA.S_mo_2460.routes at hr
        rw [if_neg (G.ne_of_adj hvw), if_pos hvw] at hr
        omega
      · intro v w hne hnot
        have hr := hrt v w hne
        unfold OMA.S_mo_2460.routes at hr
        rw [if_neg hne, if_neg hnot] at hr
        omega
    · intro hsrg
      have hz2 : ∑ z : Fin n, ((G.degree z : ℤ) - k) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [hsrg.regular z]
        simp
      have hz1 : (∑ x : Fin n, ∑ y : Fin n,
          if x = y then (0 : ℤ) else (OMA.S_mo_2460.routes G x y - μ) ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hxy
        · rfl
        · unfold OMA.S_mo_2460.routes
          rw [if_neg hxy]
          by_cases hadj : G.Adj x y
          · rw [if_pos hadj, hsrg.of_adj x y hadj]
            have : ((l : ℤ) + 1 - (μ : ℤ)) = 0 := by omega
            rw [this]; simp
          · rw [if_neg hadj, hsrg.of_not_adj hxy hadj]
            simp
      rw [hz1, hz2] at hid
      omega

end OMA.P_mo_2460

theorem OMA.solution : type_of% @OMA.S_mo_2460.main := by
  exact ⟨
    OMA.P_mo_2460.challenge_of_params (by omega) (by omega) (by omega) (by norm_num) (by norm_num),
    OMA.P_mo_2460.challenge_of_params (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  ⟩
