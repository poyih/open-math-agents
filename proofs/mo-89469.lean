import OMAStatements.S_mo_89469

namespace OMA.S_mo_89469

private lemma middle_one_sub : ∀ (m : ℕ) (t : ℝ), middle m (1 - t) ↔ middle m t
  | 0, t => by
    simp only [middle]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  | m + 1, t => by
    simp only [middle]
    have h1 : 3 * (1 - t) = 1 - (3 * t - 2) := by ring
    have h2 : 3 * (1 - t) - 1 = 1 - (3 * t - 1) := by ring
    have h3 : 3 * (1 - t) - 2 = 1 - (3 * t) := by ring
    rw [h3, h2, h1, middle_one_sub m, middle_one_sub m, middle_one_sub m]
    tauto

private lemma not_middle_of_le_zero_or_one_le : ∀ (m : ℕ) (t : ℝ), (t ≤ 0 ∨ 1 ≤ t) → ¬ middle m t
  | 0, t, h => by
    simp only [middle]
    rintro ⟨h1, h2⟩
    rcases h with h | h <;> linarith
  | m + 1, t, h => by
    simp only [middle]
    rintro (h1 | h2 | h3)
    · exact not_middle_of_le_zero_or_one_le m (3 * t) (by rcases h with h | h <;> [left; right] <;> linarith) h1
    · exact not_middle_of_le_zero_or_one_le m (3 * t - 1) (by rcases h with h | h <;> [left; right] <;> linarith) h2
    · exact not_middle_of_le_zero_or_one_le m (3 * t - 2) (by rcases h with h | h <;> [left; right] <;> linarith) h3

private lemma middle_carpetFlip (s : ℕ → Bool) (x : ℕ → ℝ) (m i : ℕ) :
    middle m (carpetFlip s x i) ↔ middle m (x i) := by
  unfold carpetFlip
  cases s i
  · simp
  · simp [middle_one_sub]

private lemma carpetFlip_mem {n : ℕ} (s : ℕ → Bool) {x : ℕ → ℝ} (hx : x ∈ carpet n) :
    carpetFlip s x ∈ carpet n := by
  refine ⟨fun i => ?_, fun m ⟨S, hScard, hS⟩ => hx.2 m ⟨S, hScard, fun i hi => ?_⟩⟩
  · unfold carpetFlip
    cases s i
    · simpa using hx.1 i
    · simp only [↓reduceIte]
      have ⟨h0, h1⟩ := hx.1 i
      exact ⟨by linarith, by linarith⟩
  · exact (middle_carpetFlip s x m i).mp (hS i hi)

private lemma carpetFlip_involutive (s : ℕ → Bool) (x : ℕ → ℝ) :
    carpetFlip s (carpetFlip s x) = x := by
  funext i
  unfold carpetFlip
  cases s i <;> simp

private lemma continuous_carpetFlip (s : ℕ → Bool) : Continuous (carpetFlip s) := by
  apply continuous_pi
  intro i
  change Continuous (fun x : ℕ → ℝ => if s i then 1 - x i else x i)
  cases s i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact continuous_apply i
  · simp only [↓reduceIte]
    exact continuous_const.sub (continuous_apply i)

private def carpetFlipHomeomorph (n : ℕ) (s : ℕ → Bool) : carpet n ≃ₜ carpet n where
  toFun z := ⟨carpetFlip s z.val, carpetFlip_mem s z.property⟩
  invFun z := ⟨carpetFlip s z.val, carpetFlip_mem s z.property⟩
  left_inv z := Subtype.ext (carpetFlip_involutive s z.val)
  right_inv z := Subtype.ext (carpetFlip_involutive s z.val)
  continuous_toFun := ((continuous_carpetFlip s).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_carpetFlip s).comp continuous_subtype_val).subtype_mk _

private lemma vertex_mem_carpet {n : ℕ} (hn : 1 < n) {x : ℕ → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) :
    x ∈ carpet n := by
  refine ⟨fun i => ?_, fun m ⟨S, hScard, hS⟩ => ?_⟩
  · rcases hx i with h | h <;> simp [h]
  · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨i, hi⟩
    exact not_middle_of_le_zero_or_one_le m (x i)
      (by rcases hx i with h | h <;> [left; right] <;> linarith) (hS i hi)

end OMA.S_mo_89469

open OMA.S_mo_89469 in
theorem OMA.solution : type_of% @OMA.S_mo_89469.main := by
  classical
  intro n hn
  have hpart1 : ∀ x y : carpet n, (∀ i, |2*x.val i-1| = |2*y.val i-1|) ↔
      ∃ (s : ℕ → Bool) (h : carpet n ≃ₜ carpet n),
        (∀ z, (h z).val = carpetFlip s z.val) ∧ h x = y := by
    intro x y
    constructor
    · intro hdist
      let s : ℕ → Bool := fun i => decide (y.val i ≠ x.val i)
      refine ⟨s, carpetFlipHomeomorph n s, fun _ => rfl, Subtype.ext ?_⟩
      funext i
      change carpetFlip s x.val i = y.val i
      unfold carpetFlip
      have hi := abs_eq_abs.mp (hdist i)
      by_cases hxy : y.val i = x.val i
      · simp [s, hxy]
      · simp only [s, decide_eq_true hxy, ↓reduceIte]
        rcases hi with h1 | h2
        · exfalso; apply hxy; linarith
        · linarith
    · rintro ⟨s, h, hval, rfl⟩ i
      have hi : (h x).val i = carpetFlip s x.val i := congrFun (hval x) i
      rw [hi]
      unfold carpetFlip
      cases s i
      · simp
      · simp only [↓reduceIte]
        rw [show 2 * (1 - x.val i) - 1 = -(2 * x.val i - 1) by ring, abs_neg]
  refine ⟨hpart1, fun x y hx hy => ?_⟩
  let a : carpet n := ⟨x, vertex_mem_carpet hn hx⟩
  let b : carpet n := ⟨y, vertex_mem_carpet hn hy⟩
  have hab : ∀ i, |2 * a.val i - 1| = |2 * b.val i - 1| := by
    intro i
    change |2 * x i - 1| = |2 * y i - 1|
    rcases hx i with hxi | hxi <;> rcases hy i with hyi | hyi <;> norm_num [hxi, hyi]
  obtain ⟨_, h, _, hxy⟩ := (hpart1 a b).mp hab
  exact ⟨a, b, h, rfl, rfl, hxy⟩
