import OMAStatements.S_mo_309944
import Mathlib

open OMA.S_mo_309944 unitInterval Filter Topology

private lemma rat_odd_den_dense (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ q.den % 2 = 1 ∧ |(q : ℝ) - x| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let N : ℕ := 2 * k + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNgt : 1 / ε < (N : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < 2 * k + 1)
    linarith
  let a : ℕ := Nat.floor (x * N)
  have ha_le : a ≤ N := by
    apply Nat.floor_le_of_le
    nlinarith
  let q : ℚ := (a : ℚ) / (N : ℚ)
  have hq_real : (q : ℝ) = (a : ℝ) / (N : ℝ) := by push_cast [q]; rfl
  have hq0 : 0 ≤ (q : ℝ) := by rw [hq_real]; positivity
  have hq1 : (q : ℝ) ≤ 1 := by
    rw [hq_real, div_le_one hNpos]
    exact_mod_cast ha_le
  have hden_dvd : q.den ∣ N := by
    have hqeq : q = Rat.divInt a N := by
      simp [q, Rat.divInt_eq_div]
    rw [hqeq]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a N)
  have hden_odd : q.den % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ q.den := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨m, hm⟩ := dvd_trans h2 hden_dvd
    omega
  have hdiff : |(q : ℝ) - x| < ε := by
    rw [hq_real]
    have h1 : (a : ℝ) ≤ x * (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : x * (N : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : |(a : ℝ) / (N : ℝ) - x| < 1 / (N : ℝ) := by
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
        nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hNpos)]
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
        nlinarith [div_mul_cancel₀ (1 : ℝ) (ne_of_gt hNpos)]
    have h4 : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hε).mp hNgt
      linarith
    exact h3.trans h4
  exact ⟨q, hq0, hq1, hden_odd, hdiff⟩

private lemma rat_even_den_dense (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 ∧ q.den % 2 = 0 ∧ |(q : ℝ) - x| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := 2 ^ (k + 1)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h2k : (k + 1 : ℝ) < (M : ℝ) := by
    have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    exact_mod_cast this
  have hMgt : 1 / ε < (M : ℝ) := by linarith
  let b : ℕ := min (M - 1) (Nat.floor (x * M))
  let a : ℕ := 2 * b + 1
  let q : ℚ := (a : ℚ) / ((2 * M : ℕ) : ℚ)
  have h2Mpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by positivity
  have hq_real : (q : ℝ) = (a : ℝ) / ((2 * M : ℕ) : ℝ) := by push_cast [q]; rfl
  have ha_le : a ≤ 2 * M := by
    have hb : b ≤ M - 1 := Nat.min_le_left _ _
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    omega
  have hq0 : 0 ≤ (q : ℝ) := by rw [hq_real]; positivity
  have hq1 : (q : ℝ) ≤ 1 := by
    rw [hq_real, div_le_one h2Mpos]
    exact_mod_cast ha_le
  have hden_even : q.den % 2 = 0 := by
    have h2M_ne : ((2 * M : ℕ) : ℚ) ≠ 0 := by positivity
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / ((2 * M : ℕ) : ℚ) := by
      rw [Rat.num_div_den]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul : (q.num : ℚ) * ((2 * M : ℕ) : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp at hq_eq
      linarith
    have hmulZ : q.num * (2 * M : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast hmul
    have h2dvd : (2 : ℤ) ∣ (a : ℤ) * (q.den : ℤ) := by
      refine ⟨q.num * (M : ℤ), ?_⟩
      linarith
    have hcop : IsCoprime (2 : ℤ) (a : ℤ) := by
      refine ⟨-(b : ℤ), 1, ?_⟩
      have : (a : ℤ) = 2 * (b : ℤ) + 1 := by push_cast [a]; ring
      linarith
    have h2q : (2 : ℤ) ∣ (q.den : ℤ) := hcop.dvd_of_dvd_mul_left h2dvd
    have h2qN : 2 ∣ q.den := Int.natCast_dvd_natCast.mp h2q
    exact Nat.mod_eq_zero_of_dvd h2qN
  have hdiff : |(q : ℝ) - x| < ε := by
    rw [hq_real]
    have hb_le : (b : ℝ) ≤ x * (M : ℝ) := by
      by_cases h : M - 1 ≤ Nat.floor (x * M)
      · have : (b : ℝ) ≤ (Nat.floor (x * M) : ℝ) := by exact_mod_cast (Nat.min_le_right _ _)
        exact this.trans (Nat.floor_le (by positivity))
      · have : b = Nat.floor (x * M) := Nat.min_eq_right (by omega)
        rw [this]
        exact Nat.floor_le (by positivity)
    have hb_gt : x * (M : ℝ) ≤ (b : ℝ) + 1 := by
      by_cases h : M - 1 ≤ Nat.floor (x * M)
      · have hb_eq : b = M - 1 := Nat.min_eq_left h
        have hM1 : 1 ≤ M := Nat.one_le_two_pow
        have : (b : ℝ) + 1 = (M : ℝ) := by
          rw [hb_eq]
          have : (M - 1) + 1 = M := Nat.sub_add_cancel hM1
          exact_mod_cast this
        rw [this]
        nlinarith
      · have hb_eq : b = Nat.floor (x * M) := Nat.min_eq_right (by omega)
        rw [hb_eq]
        exact le_of_lt (Nat.lt_floor_add_one _)
    have ha_real : (a : ℝ) = 2 * (b : ℝ) + 1 := by push_cast [a]; rfl
    have h2M_real : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; rfl
    have h3 : |(a : ℝ) / ((2 * M : ℕ) : ℝ) - x| ≤ 1 / (2 * (M : ℝ)) := by
      rw [ha_real, h2M_real, abs_le]
      constructor
      · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : 2 * (M : ℝ) ≠ 0)]
      · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : 2 * (M : ℝ) ≠ 0)]
    have h4 : 1 / (2 * (M : ℝ)) < ε := by
      have : 1 / (2 * (M : ℝ)) < 1 / (M : ℝ) := by
        apply one_div_lt_one_div_of_lt hMpos
        linarith
      have h5 : 1 / (M : ℝ) < ε := by
        rw [div_lt_iff₀ hMpos]
        have := (div_lt_iff₀ hε).mp hMgt
        linarith
      exact this.trans h5
    exact lt_of_le_of_lt h3 h4
  exact ⟨q, hq0, hq1, hden_even, hdiff⟩

theorem OMA.solution : type_of% @OMA.S_mo_309944.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨lim, -, φ, hφ, hlim⟩ :=
      isCompact_univ.isSeqCompact (fun n => Set.mem_univ (g n))
    refine ⟨φ, hφ, lim, fun k => ?_⟩
    exact (tendsto_pi_nhds.mp hlim) k
  · let f : ℕ → ℕ → I := fun n k =>
      ⟨1 / (((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)),
        ⟨by positivity, div_le_one_of_le₀ (by
          have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          nlinarith) (by positivity)⟩⟩
    refine ⟨fun n k => (f n k, 0), ?_, (0, 0), ?_⟩
    · intro n k1 k2 h
      have h1 : ((f n k1 : I) : ℝ) = ((f n k2 : I) : ℝ) :=
        congr_arg (fun p : Square => (p.1 : ℝ)) h
      simp only [f] at h1
      have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((n + 1 : ℕ) : ℝ) * ((k1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * ((k2 + 1 : ℕ) : ℝ) := by
        have := congr_arg Inv.inv h1
        simpa using this
      have hk : ((k1 + 1 : ℕ) : ℝ) = ((k2 + 1 : ℕ) : ℝ) := mul_left_cancel₀ (ne_of_gt hpos1) hmul
      have hk' : k1 + 1 = k2 + 1 := by exact_mod_cast hk
      omega
    · intro k
      rw [nhds_prod_eq]
      refine Filter.Tendsto.prodMk ?_ tendsto_const_nhds
      rw [tendsto_subtype_rng]
      change Tendsto (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0)
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      have h2 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        h1.atTop_mul_const (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
      have h3 := tendsto_inv_atTop_zero.comp h2
      simpa only [Function.comp_def, one_div] using h3
  · intro m C hC hconn ⟨a, haC, b, hbC, ha0, hb1⟩
    let proj : Square → ℝ := fun p => (p.1 : ℝ)
    have hcont : Continuous proj := continuous_subtype_val.comp continuous_fst
    have himg_conn : IsPreconnected (proj '' C) := hconn.image proj hcont.continuousOn
    have h0 : (0 : ℝ) ∈ proj '' C := ⟨a, haC, by simp [proj, ha0]⟩
    have h1 : (1 : ℝ) ∈ proj '' C := ⟨b, hbC, by simp [proj, hb1]⟩
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ proj '' C := himg_conn.Icc_subset h0 h1
    have hC_count : C.Countable := (Set.countable_range m).mono hC
    have hIcc_count : (Set.Icc (0 : ℝ) 1).Countable := (hC_count.image proj).mono hIcc
    have hcard : Cardinal.mk (Set.Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.mpr hIcc_count
    rw [Cardinal.mk_Icc_real (by norm_num : (0 : ℝ) < 1)] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  · let D1 : Set Square := {p | ∃ q1 q2 : ℚ, (q1 : ℝ) = (p.1 : ℝ) ∧ (q2 : ℝ) = (p.2 : ℝ) ∧ q1.den % 2 = 1}
    let D2 : Set Square := {p | ∃ q1 q2 : ℚ, (q1 : ℝ) = (p.1 : ℝ) ∧ (q2 : ℝ) = (p.2 : ℝ) ∧ q1.den % 2 = 0}
    have hdisj : Disjoint D1 D2 := by
      rw [Set.disjoint_left]
      rintro p ⟨q1, _, hq1, _, hodd⟩ ⟨q1', _, hq1', _, heven⟩
      have : q1 = q1' := by exact_mod_cast (hq1.trans hq1'.symm)
      subst this
      omega
    have hD1_dense : Dense D1 := by
      rw [Metric.dense_iff]
      intro p ε hε
      obtain ⟨q1, hq10, hq11, hodd, hd1⟩ := rat_odd_den_dense p.1 p.1.2.1 p.1.2.2 ε hε
      obtain ⟨q2, hq20, hq21, _, hd2⟩ := rat_odd_den_dense p.2 p.2.2.1 p.2.2.2 ε hε
      let pt : Square := (⟨q1, hq10, hq11⟩, ⟨q2, hq20, hq21⟩)
      refine ⟨pt, ?_, ⟨q1, q2, rfl, rfl, hodd⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hd1 hd2
    have hD2_dense : Dense D2 := by
      rw [Metric.dense_iff]
      intro p ε hε
      obtain ⟨q1, hq10, hq11, heven, hd1⟩ := rat_even_den_dense p.1 p.1.2.1 p.1.2.2 ε hε
      obtain ⟨q2, hq20, hq21, _, hd2⟩ := rat_odd_den_dense p.2 p.2.2.1 p.2.2.2 ε hε
      let pt : Square := (⟨q1, hq10, hq11⟩, ⟨q2, hq20, hq21⟩)
      refine ⟨pt, ?_, ⟨q1, q2, rfl, rfl, heven⟩⟩
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hd1 hd2
    let clamp : ℚ × ℚ → Square := fun q =>
      (⟨max 0 (min 1 (q.1 : ℝ)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩,
       ⟨max 0 (min 1 (q.2 : ℝ)), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩)
    have hD1_count : D1.Countable := by
      refine (Set.countable_range clamp).mono ?_
      rintro p ⟨q1, q2, h1, h2, _⟩
      refine ⟨(q1, q2), ?_⟩
      ext
      · change max 0 (min 1 (q1 : ℝ)) = (p.1 : ℝ)
        rw [h1, min_eq_right p.1.2.2, max_eq_right p.1.2.1]
      · change max 0 (min 1 (q2 : ℝ)) = (p.2 : ℝ)
        rw [h2, min_eq_right p.2.2.2, max_eq_right p.2.2.1]
    have hD2_count : D2.Countable := by
      refine (Set.countable_range clamp).mono ?_
      rintro p ⟨q1, q2, h1, h2, _⟩
      refine ⟨(q1, q2), ?_⟩
      ext
      · change max 0 (min 1 (q1 : ℝ)) = (p.1 : ℝ)
        rw [h1, min_eq_right p.1.2.2, max_eq_right p.1.2.1]
      · change max 0 (min 1 (q2 : ℝ)) = (p.2 : ℝ)
        rw [h2, min_eq_right p.2.2.2, max_eq_right p.2.2.1]
    have hD1_inf : D1.Infinite := by
      intro hfin
      have hcl : closure D1 = D1 := hfin.isClosed.closure_eq
      rw [hD1_dense.closure_eq] at hcl
      have huniv : (Set.univ : Set Square).Finite := hcl ▸ hfin
      have h01 : Set.Icc (0 : ℝ) 1 ⊆ (fun p : Square => (p.1 : ℝ)) '' Set.univ := by
        intro x hx
        exact ⟨(⟨x, hx⟩, 0), Set.mem_univ _, rfl⟩
      have hfin01 : (Set.Icc (0 : ℝ) 1).Finite := (huniv.image _).subset h01
      exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 1) hfin01
    have hD2_inf : D2.Infinite := by
      intro hfin
      have hcl : closure D2 = D2 := hfin.isClosed.closure_eq
      rw [hD2_dense.closure_eq] at hcl
      have huniv : (Set.univ : Set Square).Finite := hcl ▸ hfin
      have h01 : Set.Icc (0 : ℝ) 1 ⊆ (fun p : Square => (p.1 : ℝ)) '' Set.univ := by
        intro x hx
        exact ⟨(⟨x, hx⟩, 0), Set.mem_univ _, rfl⟩
      have hfin01 : (Set.Icc (0 : ℝ) 1).Finite := (huniv.image _).subset h01
      exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 1) hfin01
    have : Countable D1 := hD1_count.to_subtype
    have : Infinite D1 := hD1_inf.to_subtype
    have : Countable D2 := hD2_count.to_subtype
    have : Infinite D2 := hD2_inf.to_subtype
    have he1 : Nonempty (ℕ ≃ D1) := Cardinal.eq.mp (by rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0])
    have he2 : Nonempty (ℕ ≃ D2) := Cardinal.eq.mp (by rw [Cardinal.mk_nat, Cardinal.mk_eq_aleph0])
    let e1 : ℕ ≃ D1 := Classical.choice he1
    let e2 : ℕ ≃ D2 := Classical.choice he2
    let m : ℕ → Square := fun n => if n % 2 = 0 then (e1 (n / 2)).1 else (e2 (n / 2)).1
    refine ⟨m, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
      · simp only [m, if_pos ha, if_pos hb] at hab
        have h1 : a / 2 = b / 2 := e1.injective (Subtype.ext hab)
        omega
      · simp only [m, if_pos ha, if_neg hb] at hab
        exact absurd (hab ▸ (e1 (a / 2)).2) (Set.disjoint_right.mp hdisj (e2 (b / 2)).2)
      · simp only [m, if_neg ha, if_pos hb] at hab
        exact absurd (hab ▸ (e2 (a / 2)).2) (Set.disjoint_left.mp hdisj (e1 (b / 2)).2)
      · simp only [m, if_neg ha, if_neg hb] at hab
        have h1 : a / 2 = b / 2 := e2.injective (Subtype.ext hab)
        omega
    · have hr : Set.range (fun k => m (2 * k)) = D1 := by
        ext p
        constructor
        · rintro ⟨k, rfl⟩
          have : (2 * k) % 2 = 0 := by omega
          simp only [m, if_pos this]
          exact (e1 _).2
        · intro hp
          refine ⟨e1.symm ⟨p, hp⟩, ?_⟩
          have : (2 * e1.symm ⟨p, hp⟩) % 2 = 0 := by omega
          simp only [m, if_pos this, Nat.mul_div_right _ (by norm_num : 0 < 2), Equiv.apply_symm_apply]
      rw [hr]
      exact hD1_dense.closure_eq
    · have hr : Set.range (fun k => m (2 * k + 1)) = D2 := by
        ext p
        constructor
        · rintro ⟨k, rfl⟩
          have : (2 * k + 1) % 2 ≠ 0 := by omega
          simp only [m, if_neg this]
          exact (e2 _).2
        · intro hp
          refine ⟨e2.symm ⟨p, hp⟩, ?_⟩
          have : (2 * e2.symm ⟨p, hp⟩ + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * e2.symm ⟨p, hp⟩ + 1) / 2 = e2.symm ⟨p, hp⟩ := by omega
          simp only [m, if_neg this, hdiv, Equiv.apply_symm_apply]
      rw [hr]
      exact hD2_dense.closure_eq
