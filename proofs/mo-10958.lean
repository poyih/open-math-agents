import OMAStatements.S_mo_10958

open scoped Classical
open Finset OMA.S_mo_10958

namespace Proof_mo_10958

private lemma sum_option_eq {α : Type} [Fintype α] (f : Option α → ℝ) :
    ∑ x : Option α, f x = f none + ∑ x : α, f (some x) := by
  have huniv : (Finset.univ : Finset (Option α)) =
      insert none (Finset.univ.image Option.some) := by
    ext x
    cases x <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

private lemma bernoulli_sub (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n
  | 0 => by simp
  | n + 1 => by
      have ih := bernoulli_sub ε h0 h1 n
      rw [pow_succ]
      have h1ε : 0 ≤ 1 - ε := by linarith
      have hmul : (1 - (n : ℝ) * ε) * (1 - ε) ≤ (1 - ε) ^ n * (1 - ε) :=
        mul_le_mul_of_nonneg_right ih h1ε
      push_cast
      nlinarith [sq_nonneg ε]

private lemma part1 :
    ∀ (n : ℕ) (test : (Fin n → Times) → ℝ) (α : ℝ), 0 ≤ α →
      (∀ s, 0 ≤ test s ∧ test s ≤ 1) →
      (∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) →
        (∀ i j, ∑ x, w x * t x i = ∑ x, w x * t x j) → power test w t ≤ α) →
      ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (t : Ω → Times),
        Law w → (∀ x i, 0 ≤ t x i) → power test w t ≤ α := by
  intro n test α hα htest hnull Ω _ w t hw ht
  have hpow_nonneg : 0 ≤ power test w t := by
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hw.1 (s i)) (htest _).1
  by_contra hlt
  replace hlt : α < power test w t := lt_of_not_ge hlt
  set m : Fin 3 → ℝ := fun i => ∑ x : Ω, w x * t x i
  set M : ℝ := max (m 0) (max (m 1) (m 2))
  have hm_le : ∀ i : Fin 3, m i ≤ M := by
    intro i
    rcases i with ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact le_max_left _ _
    | 1, _ => exact le_trans (le_max_left _ _) (le_max_right _ _)
    | 2, _ => exact le_trans (le_max_right _ _) (le_max_right _ _)
  set P : ℝ := power test w t
  set D : ℝ := 2 * ((n : ℝ) + 1) * (P + 1)
  have hD_pos : 0 < D := by positivity
  set ε : ℝ := min (1 / 2 : ℝ) ((P - α) / D)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) hD_pos)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_lt1 : ε < 1 := by linarith
  have hε_le_frac : ε ≤ (P - α) / D := min_le_right _ _
  let w' : Option Ω → ℝ := fun x =>
    match x with
    | none => ε
    | some y => (1 - ε) * w y
  let t' : Option Ω → Times := fun x =>
    match x with
    | none => fun i => (1 - ε) / ε * (M - m i)
    | some y => t y
  have hw' : Law w' := by
    constructor
    · intro x
      cases x with
      | none => exact hε_pos.le
      | some y => exact mul_nonneg (by linarith) (hw.1 y)
    · rw [sum_option_eq]
      dsimp [w']
      rw [← Finset.mul_sum, hw.2]
      ring
  have ht' : ∀ x i, 0 ≤ t' x i := by
    intro x i
    cases x with
    | none =>
        dsimp [t']
        exact mul_nonneg (div_nonneg (by linarith) hε_pos.le) (sub_nonneg.mpr (hm_le i))
    | some y => exact ht y i
  have hmean : ∀ i : Fin 3, ∑ x : Option Ω, w' x * t' x i = (1 - ε) * M := by
    intro i
    rw [sum_option_eq]
    dsimp [w', t']
    have hsum : ∑ x : Ω, (1 - ε) * w x * t x i = (1 - ε) * m i := by
      simp_rw [mul_assoc, ← Finset.mul_sum, m]
    rw [hsum]
    have hε0 : ε ≠ 0 := hε_pos.ne'
    field_simp [hε0]
    ring
  have heq : ∀ i j, ∑ x : Option Ω, w' x * t' x i = ∑ x : Option Ω, w' x * t' x j := by
    intro i j
    rw [hmean i, hmean j]
  have hpow' : power test w' t' ≤ α := hnull (Option Ω) w' t' hw' ht' heq
  let emb : (Fin n → Ω) → (Fin n → Option Ω) := fun s i => some (s i)
  have hemb_inj : Function.Injective emb := by
    intro s₁ s₂ h
    funext i
    exact Option.some.inj (congr_fun h i)
  have hpow_ge : (1 - ε) ^ n * P ≤ power test w' t' := by
    unfold power
    have hsub :
        ∑ s ∈ Finset.univ.image emb, (∏ i, w' (s i)) * test (fun i => t' (s i)) ≤
          ∑ s : Fin n → Option Ω, (∏ i, w' (s i)) * test (fun i => t' (s i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s _ _
      exact mul_nonneg (Finset.prod_nonneg fun i _ => hw'.1 (s i)) (htest _).1
    rw [Finset.sum_image (fun a _ b _ h => hemb_inj h)] at hsub
    have hrew :
        ∑ s : Fin n → Ω, (∏ i, w' (emb s i)) * test (fun i => t' (emb s i)) =
          (1 - ε) ^ n * P := by
      change ∑ s : Fin n → Ω, (∏ i, (1 - ε) * w (s i)) * test (fun i => t (s i)) =
        (1 - ε) ^ n * ∑ s : Fin n → Ω, (∏ i, w (s i)) * test (fun i => t (s i))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
    linarith
  have hbern : 1 - (n : ℝ) * ε ≤ (1 - ε) ^ n := bernoulli_sub ε hε_pos.le hε_lt1.le n
  have hbound : (1 - (n : ℝ) * ε) * P ≤ α := by
    have h1 : (1 - (n : ℝ) * ε) * P ≤ (1 - ε) ^ n * P :=
      mul_le_mul_of_nonneg_right hbern hpow_nonneg
    linarith
  have hεD : ε * D ≤ P - α := (le_div_iff₀ hD_pos).mp hε_le_frac
  have hlt2 : (n : ℝ) * ε * P < P - α := by
    have hP0 : 0 ≤ P := hpow_nonneg
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hε_pos, hεD]
  nlinarith

private lemma reject_card_le {S : Type} [Fintype S] (block : S → S) (score : S → ℝ)
    (β : ℝ) (hβ : 0 ≤ β) (c : S) :
    let B := univ.filter (fun y => block y = c)
    ((B.filter (fun x => Reject block score β x)).card : ℝ) ≤ β * B.card := by
  intro B
  set R := B.filter (fun x => Reject block score β x)
  by_cases hR : R.Nonempty
  · obtain ⟨x₀, hx₀R, hx₀min⟩ := Finset.exists_min_image R score hR
    have hx₀B : x₀ ∈ B := (Finset.mem_filter.mp hx₀R).1
    have hx₀c : block x₀ = c := (Finset.mem_filter.mp hx₀B).2
    have hx₀Rej : Reject block score β x₀ := (Finset.mem_filter.mp hx₀R).2
    have hsub : R ⊆ B.filter (fun y => score x₀ ≤ score y) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hx₀min y hy⟩
    have hcard : (R.card : ℝ) ≤ ((B.filter (fun y => score x₀ ≤ score y)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hRej : ((B.filter (fun y => score x₀ ≤ score y)).card : ℝ) ≤ β * B.card := by
      simpa [Reject, B, hx₀c] using hx₀Rej
    exact le_trans hcard hRej
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    simp
    positivity

private lemma mass_comp {Ω S : Type} [Fintype Ω] [Fintype S]
    (w : Ω → ℝ) (obs : Ω → S) (P : S → Prop) :
    mass w (fun a => P (obs a)) = ∑ x : S, if P x then mass w (fun a => obs a = x) else 0 := by
  unfold mass
  trans (∑ a : Ω, ∑ x : S, if obs a = x then (if P x then w a else 0) else 0)
  · apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_ite_eq]
    simp
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hPx : P x
    · simp [hPx]
    · simp [hPx]

private lemma single_test_le {Ω S : Type} [Fintype Ω] [Fintype S]
    (w : Ω → ℝ) (obs : Ω → S) (block : S → S) (score : S → ℝ) (β : ℝ)
    (hw : Law w) (hβ : 0 ≤ β)
    (heq : ∀ x y, block x = block y →
      mass w (fun a => obs a = x) = mass w (fun a => obs a = y)) :
    mass w (fun a => Reject block score β (obs a)) ≤ β := by
  rw [mass_comp]
  let p : S → ℝ := fun x => mass w (fun a => obs a = x)
  have hp_nonneg : ∀ x : S, 0 ≤ p x := by
    intro x
    apply Finset.sum_nonneg
    intro a _
    split_ifs
    · exact hw.1 a
    · exact le_rfl
  have hpart1 :
      ∑ x : S, (if Reject block score β x then p x else 0) =
        ∑ c ∈ univ.image block,
          ∑ x ∈ univ.filter (fun y => block y = c),
            if Reject block score β x then p x else 0 := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem block (Finset.mem_univ x)) _
  have hpart2 :
      ∑ x : S, p x =
        ∑ c ∈ univ.image block, ∑ x ∈ univ.filter (fun y => block y = c), p x := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun x _ => Finset.mem_image_of_mem block (Finset.mem_univ x)) _
  have hblock : ∀ c ∈ univ.image block,
      (∑ x ∈ univ.filter (fun y => block y = c), if Reject block score β x then p x else 0) ≤
        β * ∑ x ∈ univ.filter (fun y => block y = c), p x := by
    intro c hc
    obtain ⟨x₀, _, hx₀c⟩ := Finset.mem_image.mp hc
    set B := univ.filter (fun y => block y = c)
    have hconst : ∀ x ∈ B, p x = p x₀ := by
      intro x hx
      have hxc : block x = c := (Finset.mem_filter.mp hx).2
      exact heq x x₀ (hxc.trans hx₀c.symm)
    have hlhs :
        (∑ x ∈ B, if Reject block score β x then p x else 0) =
          ((B.filter (fun x => Reject block score β x)).card : ℝ) * p x₀ := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl (fun x hx => hconst x (Finset.mem_filter.mp hx).1)]
      rw [Finset.sum_const, nsmul_eq_mul]
    have hrhs : ∑ x ∈ B, p x = (B.card : ℝ) * p x₀ := by
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (reject_card_le block score β hβ c) (hp_nonneg x₀)
  have hsum_le :
      (∑ x : S, if Reject block score β x then p x else 0) ≤ β * ∑ x : S, p x := by
    rw [hpart1, hpart2, Finset.mul_sum]
    exact Finset.sum_le_sum hblock
  have htotal : ∑ x : S, p x = 1 := by
    have h1 := mass_comp w obs (fun _ => True)
    simp only [if_true] at h1
    have h2 : mass w (fun _ => True) = 1 := by
      unfold mass
      simp [hw.2]
    linarith
  rw [htotal, mul_one] at hsum_le
  exact hsum_le

private lemma part2 :
    ∀ (Ω S ι : Type) [Fintype Ω] [Fintype S] [Fintype ι]
      (w : Ω → ℝ) (obs : ι → Ω → S) (block : ι → S → S) (score : ι → S → ℝ)
      (I : Finset ι) (β : ℝ), Law w → 0 ≤ β →
      (∀ i ∈ I, ∀ x y, block i x = block i y →
        mass w (fun a => obs i a = x) = mass w (fun a => obs i a = y)) →
      mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a)) ≤
        I.card * β := by
  intro Ω S ι _ _ _ w obs block score I β hw hβ heq
  have hunion :
      mass w (fun a => ∃ i ∈ I, Reject (block i) (score i) β (obs i a)) ≤
        ∑ i ∈ I, mass w (fun a => Reject (block i) (score i) β (obs i a)) := by
    unfold mass
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    by_cases h : ∃ i ∈ I, Reject (block i) (score i) β (obs i a)
    · rw [if_pos h]
      obtain ⟨i₀, hi₀, hRej⟩ := h
      calc w a = (if Reject (block i₀) (score i₀) β (obs i₀ a) then w a else 0) := (if_pos hRej).symm
        _ ≤ ∑ i ∈ I, (if Reject (block i) (score i) β (obs i a) then w a else 0) :=
            Finset.single_le_sum (f := fun i => if Reject (block i) (score i) β (obs i a) then w a else 0)
              (fun i _ => by split_ifs <;> [exact hw.1 a; exact le_rfl]) hi₀
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hw.1 a; exact le_rfl])
  have hbound :
      (∑ i ∈ I, mass w (fun a => Reject (block i) (score i) β (obs i a))) ≤ ∑ _i ∈ I, β := by
    apply Finset.sum_le_sum
    intro i hi
    exact single_test_le w (obs i) (block i) (score i) β hw hβ (heq i hi)
  rw [Finset.sum_const, nsmul_eq_mul] at hbound
  exact le_trans hunion hbound

end Proof_mo_10958

theorem OMA.solution : type_of% @OMA.S_mo_10958.main :=
  ⟨Proof_mo_10958.part1, Proof_mo_10958.part2⟩
