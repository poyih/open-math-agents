import OMAStatements.S_mse_107395
import Mathlib.Tactic.Linarith

namespace OMA.P_mse_107395

open OMA.S_mse_107395 Finset

private lemma card_label : Fintype.card Label = 64 := by
  simp [Label, ZMod.card]

private lemma card_position : Fintype.card Position = 63 := by
  rw [Fintype.card_subtype_compl, card_label]
  simp

private lemma syndrome_add (x y : Word) : syndrome (x + y) = syndrome x + syndrome y := by
  unfold syndrome
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext k
  exact add_mul (x j) (y j) (j.val k)

private lemma syndrome_sub (x y : Word) : syndrome (x - y) = syndrome x - syndrome y := by
  unfold syndrome
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext k
  exact sub_mul (x j) (y j) (j.val k)

private lemma flipAt_zero : flipAt 0 = 0 := by
  funext j
  unfold flipAt
  simp [j.property]

private lemma zero_smul_label (v : Label) : (0 : ZMod 2) • v = 0 := by
  funext k
  change (0 : ZMod 2) * v k = 0
  simp

private lemma syndrome_flipAt (i : Label) : syndrome (flipAt i) = i := by
  unfold syndrome flipAt
  by_cases hi : i = 0
  · subst hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg j.property, zero_smul_label]
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      have hne : j.val ≠ i := fun h => hj (Subtype.ext h)
      rw [if_neg hne, zero_smul_label]
    · intro h
      exact absurd (Finset.mem_univ _) h

private lemma syndrome_correct (y : Word) : syndrome (correct y) = 0 := by
  unfold correct
  rw [syndrome_sub, syndrome_flipAt, sub_self]

private def decode (y : Word) : Message := ⟨correct y, syndrome_correct y⟩

private lemma decode_encode (m : Message) (i : Label) :
    decode (m.val + flipAt i) = m := by
  apply Subtype.ext
  change correct (m.val + flipAt i) = m.val
  unfold correct
  rw [syndrome_add, m.property, zero_add, syndrome_flipAt, add_sub_cancel_right]

private def wordEquiv : Message × Label ≃ Word where
  toFun p := p.1.val + flipAt p.2
  invFun y := (decode y, syndrome y)
  left_inv p := by
    rcases p with ⟨m, i⟩
    ext1
    · exact decode_encode m i
    · dsimp
      rw [syndrome_add, m.property, zero_add, syndrome_flipAt]
  right_inv y := by
    change correct y + flipAt (syndrome y) = y
    unfold correct
    exact sub_add_cancel y (flipAt (syndrome y))

private lemma card_message : Fintype.card Message = 2 ^ 57 := by
  have h := Fintype.card_congr wordEquiv
  rw [Fintype.card_prod, card_label] at h
  have hW : Fintype.card Word = 2 ^ 63 := by
    simp [Word, ZMod.card]
  rw [hW] at h
  omega

private lemma nonempty_payload_equiv : Nonempty (Payload ≃ Message) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [card_message]
  simp [Payload, ZMod.card]

private lemma success_decode (w : Word → ℝ) (q : ℝ)
    (hflip : ∀ i, i ≠ 0 → w (flipAt i) = q) :
    success w Subtype.val decode = w 0 + 63 * q := by
  unfold success
  have hsum : ∑ y : Word, w (y - (decode y).val) =
      ∑ p : Message × Label, w (flipAt p.2) := by
    rw [← Equiv.sum_comp wordEquiv]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨m, i⟩
    change w ((m.val + flipAt i) - (decode (m.val + flipAt i)).val) = w (flipAt i)
    rw [decode_encode, add_sub_cancel_left]
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, card_message, nsmul_eq_mul]
  have hlabel : ∑ i : Label, w (flipAt i) = w 0 + 63 * q := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Label)), flipAt_zero]
    have herase : ∑ i ∈ Finset.univ.erase (0 : Label), w (flipAt i) =
        ∑ _i ∈ Finset.univ.erase (0 : Label), q := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hflip i (Finset.mem_erase.mp hi).1
    rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Label)),
      Finset.card_univ, card_label]
    norm_num
  rw [hlabel]
  have hcast : ((2 ^ 57 : ℕ) : ℝ) = (2 ^ 57 : ℝ) := by norm_cast
  rw [hcast, mul_div_cancel_left₀ _ (by norm_num)]

private lemma sum_bound_abstract {α β : Type} [AddGroup α] [Fintype α] [Fintype β]
    [DecidableEq α]
    (w : α → ℝ) (q : ℝ) (hq0 : q ≤ w 0) (hle : ∀ e, e ≠ 0 → w e ≤ q)
    (E' : β → α) (D' : α → β) :
    ∑ y : α, w (y - E' (D' y)) ≤
      (Fintype.card α : ℝ) * q + (Fintype.card β : ℝ) * (w 0 - q) := by
  let T : Finset α := Finset.univ.image E'
  have hpt : ∀ y : α, w (y - E' (D' y)) ≤ q + (if y ∈ T then w 0 - q else 0) := by
    intro y
    by_cases hy : y ∈ T
    · rw [if_pos hy]
      by_cases heq : y = E' (D' y)
      · rw [← heq, sub_self]; linarith
      · have := hle _ (sub_ne_zero.mpr heq); linarith
    · rw [if_neg hy]
      have hne : y ≠ E' (D' y) := by
        intro h
        exact hy (Finset.mem_image.mpr ⟨D' y, Finset.mem_univ _, h.symm⟩)
      have := hle _ (sub_ne_zero.mpr hne)
      linarith
  calc ∑ y : α, w (y - E' (D' y))
      ≤ ∑ y : α, (q + if y ∈ T then w 0 - q else 0) := Finset.sum_le_sum fun y _ => hpt y
    _ = (∑ _y : α, q) + ∑ y : α, (if y ∈ T then w 0 - q else 0) := Finset.sum_add_distrib
    _ = (Fintype.card α : ℝ) * q + (T.card : ℝ) * (w 0 - q) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card α : ℝ) * q + (Fintype.card β : ℝ) * (w 0 - q) := by
        have hcard : (T.card : ℝ) ≤ (Fintype.card β : ℝ) := by
          exact_mod_cast (Finset.card_image_le (f := E') (s := (Finset.univ : Finset β)))
        have hdiff : 0 ≤ w 0 - q := sub_nonneg.mpr hq0
        nlinarith

private lemma success_le (w : Word → ℝ) (q : ℝ)
    (hq0 : q ≤ w 0) (hle : ∀ e, e ≠ 0 → w e ≤ q)
    (E' : Message → Word) (D' : Word → Message) :
    success w E' D' ≤ w 0 + 63 * q := by
  unfold success
  have hsum := @sum_bound_abstract Word Message _ _ _ (Classical.decEq Word) w q hq0 hle E' D'
  have hW : Fintype.card Word = 2 ^ 63 := by simp [Word, ZMod.card]
  rw [hW, card_message] at hsum
  have hfinal : ∑ y : Word, w (y - E' (D' y)) ≤ (2 ^ 57 : ℝ) * (w 0 + 63 * q) := by
    push_cast at hsum
    linarith
  rw [div_le_iff₀ (by norm_num)]
  linarith

end OMA.P_mse_107395

theorem OMA.solution : type_of% @OMA.S_mse_107395.main := by
  refine ⟨OMA.P_mse_107395.card_position, OMA.P_mse_107395.nonempty_payload_equiv,
    OMA.P_mse_107395.decode, fun _ => rfl, OMA.P_mse_107395.decode_encode, ?_⟩
  intro w q _ _ hq0 hle hflip
  have heq := OMA.P_mse_107395.success_decode w q hflip
  refine ⟨heq, fun E' D' => ?_⟩
  rw [heq]
  exact OMA.P_mse_107395.success_le w q hq0 hle E' D'
