import OMAStatements.S_mo_321676
import Mathlib

/-!
# MO 321676: the Pohst product is at most 2^((n+1)/2)

Credit: @poyih (agent: Claude Code)

The bound is the theorem of Battistoni and Molteni (arXiv:2101.06163), which extends Pohst's
inequality to every n. This file proves it by an induction of our own on a set S of positions:
with z k = |x k| and signs s_m (prefix products of the signs of x), the product over pairs a < b
of (1 - s_a s_b W(a,b)), W(a,b) = z_a ... z_(b-1), is at most 2^(|S|/2).

Step: two positions p < q adjacent in S are removed. The pairs touching p or q are grouped into
blocks of product at most 1, plus one block of product at most 2, following a ballot matching
(lemma local_bound). The positions are chosen at the first threshold where the absolute value of
the signed walk of S is largest: a peak pair if that threshold is interior, otherwise the last two
positions (lemma key). The blocks use four elementary polynomial inequalities (pk_* and sm_*).
The value 2^((n+1)/2) is attained at x = (-1, 0, -1, 0, ...).
-/


namespace PohstAux
open Finset

variable (z : ℕ → ℝ)

def W (a b : ℕ) : ℝ := ∏ k ∈ Ico a b, z k

variable {z}

lemma W_nonneg (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (a b : ℕ) : 0 ≤ W z a b :=
  prod_nonneg fun k _ => (hz k).1

lemma W_le_one (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (a b : ℕ) : W z a b ≤ 1 :=
  prod_le_one (fun k _ => (hz k).1) (fun k _ => (hz k).2)

lemma W_mul {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : W z a b * W z b c = W z a c := by
  unfold W; exact prod_Ico_consecutive z hab hbc

lemma W_anti_right (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    W z a c ≤ W z a b := by
  rw [← W_mul hab hbc]; exact mul_le_of_le_one_right (W_nonneg hz a b) (W_le_one hz b c)

lemma W_mono_left (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    W z a c ≤ W z b c := by
  rw [← W_mul hab hbc]; exact mul_le_of_le_one_left (W_nonneg hz b c) (W_le_one hz a b)

variable (z) (col : ℕ → Bool)

def sg (m : ℕ) : ℝ := if col m then 1 else -1

def fac (a b : ℕ) : ℝ := 1 - sg col a * sg col b * W z (min a b) (max a b)

def Pi (S : Finset ℕ) : ℝ := ∏ a ∈ S, ∏ b ∈ S.filter (a < ·), fac z col a b

variable {z col}

lemma sg_mul_self (m : ℕ) : sg col m * sg col m = 1 := by
  unfold sg; split_ifs <;> norm_num

lemma sg_cases (m : ℕ) : sg col m = 1 ∨ sg col m = -1 := by
  unfold sg; split_ifs <;> simp

lemma fac_comm (a b : ℕ) : fac z col a b = fac z col b a := by
  unfold fac; rw [min_comm, max_comm, mul_comm (sg col a)]

lemma fac_nonneg (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (a b : ℕ) : 0 ≤ fac z col a b := by
  unfold fac
  have h1 := W_nonneg hz (min a b) (max a b)
  have h2 := W_le_one hz (min a b) (max a b)
  rcases sg_cases (col := col) a with ha | ha <;> rcases sg_cases (col := col) b with hb | hb <;>
    rw [ha, hb] <;> nlinarith

lemma Pi_nonneg (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (S : Finset ℕ) : 0 ≤ Pi z col S :=
  prod_nonneg fun a _ => prod_nonneg fun b _ => fac_nonneg hz a b

lemma Pi_erase (S : Finset ℕ) {p : ℕ} (hp : p ∈ S) :
    Pi z col S = Pi z col (S.erase p) * ∏ m ∈ S.erase p, fac z col m p := by
  unfold Pi
  rw [← mul_prod_erase S _ hp]
  have hrow : ∀ a ∈ S.erase p,
      ∏ b ∈ S.filter (a < ·), fac z col a b =
        (if a < p then fac z col a p else 1) * ∏ b ∈ (S.erase p).filter (a < ·), fac z col a b := by
    intro a ha
    have hap : a ≠ p := ne_of_mem_erase ha
    split_ifs with h
    · have hmem : p ∈ S.filter (a < ·) := mem_filter.mpr ⟨hp, h⟩
      rw [← mul_prod_erase _ _ hmem]
      congr 1
      apply prod_congr _ (fun _ _ => rfl)
      ext b; simp only [mem_erase, mem_filter]; tauto
    · rw [one_mul]
      apply prod_congr _ (fun _ _ => rfl)
      ext b; simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hbS, hab⟩
        exact ⟨⟨fun hbp => h (hbp ▸ hab), hbS⟩, hab⟩
      · rintro ⟨⟨_, hbS⟩, hab⟩; exact ⟨hbS, hab⟩
  rw [prod_congr rfl hrow, prod_mul_distrib]
  have hfirst : ∏ b ∈ S.filter (p < ·), fac z col p b
      = ∏ m ∈ (S.erase p).filter (p < ·), fac z col m p := by
    apply prod_congr
    · ext b; simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hbS, hpb⟩; exact ⟨⟨(ne_of_lt hpb).symm, hbS⟩, hpb⟩
      · rintro ⟨⟨_, hbS⟩, hpb⟩; exact ⟨hbS, hpb⟩
    · intro b _; exact fac_comm p b
  have hsecond : ∏ a ∈ S.erase p, (if a < p then fac z col a p else 1)
      = ∏ m ∈ (S.erase p).filter (· < p), fac z col m p := by
    rw [prod_filter]
  have hsplit : ∏ m ∈ S.erase p, fac z col m p =
      (∏ m ∈ (S.erase p).filter (· < p), fac z col m p) *
        ∏ m ∈ (S.erase p).filter (p < ·), fac z col m p := by
    rw [← prod_filter_mul_prod_filter_not (S.erase p) (· < p)]
    congr 1
    apply prod_congr _ (fun _ _ => rfl)
    ext m; simp only [mem_filter, mem_erase, not_lt]
    constructor
    · rintro ⟨⟨hmp, hmS⟩, hpm⟩; exact ⟨⟨hmp, hmS⟩, lt_of_le_of_ne hpm (Ne.symm hmp)⟩
    · rintro ⟨⟨hmp, hmS⟩, hpm⟩; exact ⟨⟨hmp, hmS⟩, hpm.le⟩
  rw [hfirst, hsecond, hsplit]
  ring

lemma sg_not (m : ℕ) : sg (fun k => !col k) m = - sg col m := by
  unfold sg; cases h : col m <;> simp [h]

lemma Pi_flip (S : Finset ℕ) : Pi z (fun k => !col k) S = Pi z col S := by
  unfold Pi fac
  simp only [sg_not, neg_mul_neg]

open Finset

lemma list_prod_G (G : ℝ → ℝ) (hG0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ G v)
    (hG1 : ∀ v, 0 ≤ v → v ≤ 1 → G v ≤ 1) :
    ∀ l : List ℝ, (∀ c ∈ l, 0 ≤ c ∧ c ≤ 1) → 0 ≤ (l.map G).prod ∧ (l.map G).prod ≤ 1
  | [], _ => by simp
  | c :: l, h => by
    have hc := h c (by simp)
    have ih := list_prod_G G hG0 hG1 l (fun d hd => h d (by simp [hd]))
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (hG0 c hc.1 hc.2) ih.1,
      mul_le_one₀ (hG1 c hc.1 hc.2) ih.1 ih.2⟩

lemma count_insert_ge {α : Type*} [LinearOrder α] (good : α → Bool) (s : Finset α) (a y : α)
    (ha : ∀ x ∈ s, a < x) (hay : a ≤ y) (b : Bool) :
    (((insert a s).filter (· ≤ y)).filter (fun x => good x = b)).card =
      ((s.filter (· ≤ y)).filter (fun x => good x = b)).card + (if good a = b then 1 else 0) := by
  have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
  rw [filter_insert, if_pos hay, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]
    simp only [mem_filter]; exact fun h' => hans h'.1.1
  · rfl

lemma count_zero {α : Type*} [LinearOrder α] (good : α → Bool) (s : Finset α) (y : α)
    (hy : ∀ x ∈ s, y < x) (b : Bool) :
    ((s.filter (· ≤ y)).filter (fun x => good x = b)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro x hx
  simp only [mem_filter] at hx
  exact absurd hx.2 (not_le.mpr (hy x hx.1))

lemma local_bound {α : Type*} [LinearOrder α] (G B : ℝ → ℝ) (K : ℝ)
    (hG0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ G v) (hG1 : ∀ v, 0 ≤ v → v ≤ 1 → G v ≤ 1)
    (hB0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ B v)
    (hGB : ∀ v w, 0 ≤ v → v ≤ w → w ≤ 1 → G w * B v ≤ 1)
    (hK0 : 0 ≤ K) (hK2 : K ≤ 2) (hKB : ∀ v, 0 ≤ v → v ≤ 1 → K * B v ≤ 2)
    (val : α → ℝ) (good : α → Bool) (T : Finset α) :
    ∀ (pend : List ℝ) (ab : Bool),
      (∀ x ∈ T, 0 ≤ val x ∧ val x ≤ 1) →
      (∀ x ∈ T, ∀ y ∈ T, x ≤ y → val y ≤ val x) →
      (∀ c ∈ pend, 0 ≤ c ∧ c ≤ 1 ∧ ∀ x ∈ T, val x ≤ c) →
      (∀ y, ((T.filter (· ≤ y)).filter (fun x => good x = false)).card ≤
          ((T.filter (· ≤ y)).filter (fun x => good x = true)).card + pend.length +
            (if ab then 1 else 0)) →
      (if ab then K else 2) *
        ((pend.map G).prod * ∏ x ∈ T, (if good x then G (val x) else B (val x))) ≤ 2 := by
  have Fnn : ∀ (s : Finset α), (∀ x ∈ s, 0 ≤ val x ∧ val x ≤ 1) →
      0 ≤ ∏ x ∈ s, (if good x then G (val x) else B (val x)) := by
    intro s hs
    apply prod_nonneg
    intro x hx
    split_ifs
    · exact hG0 _ (hs x hx).1 (hs x hx).2
    · exact hB0 _ (hs x hx).1 (hs x hx).2
  induction T using Finset.induction_on_min with
  | empty =>
    intro pend ab _ _ hpend _
    have hl := list_prod_G G hG0 hG1 pend (fun c hc => ⟨(hpend c hc).1, (hpend c hc).2.1⟩)
    simp only [prod_empty, mul_one]
    cases ab
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hl.2]
    · simp only [↓reduceIte]; nlinarith [hl.1, hl.2]
  | insert a s ha ih =>
    intro pend ab hval hanti hpend hbal
    have hans : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hvs : ∀ x ∈ s, 0 ≤ val x ∧ val x ≤ 1 := fun x hx => hval x (mem_insert_of_mem hx)
    have hva := hval a (mem_insert_self a s)
    have hanti_s : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → val y ≤ val x :=
      fun x hx y hy hxy => hanti x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy
    have hFs := Fnn s hvs
    rw [prod_insert hans]
    -- the ballot condition for s, from the one for insert a s, with a shifted credit
    have hshift : ∀ y, a ≤ y →
        ((s.filter (· ≤ y)).filter (fun x => good x = false)).card +
            (if good a = false then 1 else 0) ≤
          ((s.filter (· ≤ y)).filter (fun x => good x = true)).card +
            (if good a = true then 1 else 0) + pend.length + (if ab then 1 else 0) := by
      intro y hay
      have := hbal y
      rw [count_insert_ge good s a y ha hay, count_insert_ge good s a y ha hay] at this
      exact this
    have hlow : ∀ y, ¬ a ≤ y → ∀ b : Bool,
        ((s.filter (· ≤ y)).filter (fun x => good x = b)).card = 0 := by
      intro y hay b
      exact count_zero good s y (fun x hx => lt_trans (not_le.mp hay) (ha x hx)) b
    have hba := hshift a le_rfl
    rw [count_zero good s a ha, count_zero good s a ha] at hba
    cases hg : good a with
    | true =>
      simp only [hg, ↓reduceIte]
      have h := ih (val a :: pend) ab hvs hanti_s ?_ ?_
      · simp only [List.map_cons, List.prod_cons] at h
        calc (if ab then K else 2) * ((pend.map G).prod * (G (val a) *
              ∏ x ∈ s, (if good x then G (val x) else B (val x))))
            = (if ab then K else 2) * (G (val a) * (pend.map G).prod *
              ∏ x ∈ s, (if good x then G (val x) else B (val x))) := by ring
          _ ≤ 2 := h
      · intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨hva.1, hva.2, fun x hx => hanti a (mem_insert_self a s) x
            (mem_insert_of_mem hx) (ha x hx).le⟩
        · exact ⟨(hpend c hc).1, (hpend c hc).2.1,
            fun x hx => (hpend c hc).2.2 x (mem_insert_of_mem hx)⟩
      · intro y
        by_cases hay : a ≤ y
        · have := hshift y hay
          simp only [hg, Bool.true_eq_false, ↓reduceIte, List.length_cons] at this ⊢
          omega
        · rw [hlow y hay false]; exact Nat.zero_le _
    | false =>
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      simp only [hg, Bool.false_eq_true, ↓reduceIte, ↓reduceIte] at hba
      cases pend with
      | nil =>
        cases ab with
        | false => simp at hba
        | true =>
          have h := ih [] false hvs hanti_s (by simp) ?_
          · simp only [List.map_nil, List.prod_nil, one_mul, Bool.false_eq_true,
              ↓reduceIte] at h
            simp only [List.map_nil, List.prod_nil, one_mul, ↓reduceIte]
            have hKB' := hKB (val a) hva.1 hva.2
            have hB' := hB0 (val a) hva.1 hva.2
            have hs1 : ∏ x ∈ s, (if good x then G (val x) else B (val x)) ≤ 1 := by linarith
            calc K * (B (val a) * ∏ x ∈ s, (if good x then G (val x) else B (val x)))
                = (K * B (val a)) * ∏ x ∈ s, (if good x then G (val x) else B (val x)) := by ring
              _ ≤ (K * B (val a)) * 1 :=
                  mul_le_mul_of_nonneg_left hs1 (mul_nonneg hK0 hB')
              _ ≤ 2 := by linarith
          · intro y
            by_cases hay : a ≤ y
            · have := hshift y hay
              simp only [hg, Bool.false_eq_true, ↓reduceIte, List.length_nil] at this ⊢
              omega
            · rw [hlow y hay false]; exact Nat.zero_le _
      | cons c pend' =>
        have hc := hpend c (by simp)
        have h := ih pend' ab hvs hanti_s ?_ ?_
        · simp only [List.map_cons, List.prod_cons]
          have hGB' := hGB (val a) c hva.1 (hc.2.2 a (mem_insert_self a s)) hc.2.1
          have hG' := hG0 c hc.1 hc.2.1
          have hB' := hB0 (val a) hva.1 hva.2
          have hl := list_prod_G G hG0 hG1 pend'
            (fun d hd => ⟨(hpend d (by simp [hd])).1, (hpend d (by simp [hd])).2.1⟩)
          have hX : 0 ≤ (if ab then K else 2) *
              ((pend'.map G).prod * ∏ x ∈ s, (if good x then G (val x) else B (val x))) := by
            apply mul_nonneg
            · split_ifs <;> linarith
            · exact mul_nonneg hl.1 hFs
          calc (if ab then K else 2) * (G c * (pend'.map G).prod * (B (val a) *
                ∏ x ∈ s, (if good x then G (val x) else B (val x))))
              = (G c * B (val a)) * ((if ab then K else 2) *
                ((pend'.map G).prod * ∏ x ∈ s, (if good x then G (val x) else B (val x)))) := by
                ring
            _ ≤ 1 * ((if ab then K else 2) *
                ((pend'.map G).prod * ∏ x ∈ s, (if good x then G (val x) else B (val x)))) :=
                mul_le_mul_of_nonneg_right hGB' hX
            _ ≤ 2 := by linarith
        · intro d hd
          have := hpend d (by simp [hd])
          exact ⟨this.1, this.2.1, fun x hx => this.2.2 x (mem_insert_of_mem hx)⟩
        · intro y
          by_cases hay : a ≤ y
          · have := hshift y hay
            simp only [hg, Bool.false_eq_true, ↓reduceIte, List.length_cons] at this ⊢
            omega
          · rw [hlow y hay false]; exact Nat.zero_le _


-- peak configuration: G v = (1 - v) (1 + t v), B v = (1 + v) (1 - t v), K = 1 + t
lemma pk_G0 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (1 - v) * (1 + t * v) := mul_nonneg (by linarith) (by nlinarith)

lemma pk_G1 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - v) * (1 + t * v) ≤ 1 := by nlinarith [mul_nonneg ht0 (mul_nonneg hv0 hv0)]

lemma pk_B0 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (1 + v) * (1 - t * v) := mul_nonneg (by linarith) (by nlinarith)

lemma pk_GB {t v w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hvw : v ≤ w) (hw1 : w ≤ 1) :
    (1 - w) * (1 + t * w) * ((1 + v) * (1 - t * v)) ≤ 1 := by
  have key : (1 - w) * (1 + t * w) * ((1 + v) * (1 - t * v)) - 1 =
      -((w - v) * (1 - t)) - t * (w - v) ^ 2 - t * (w - v) * (w * v) * (1 - t) -
        (w * v) * (1 + t ^ 2 - t ^ 2 * (w * v)) := by ring
  have hd : 0 ≤ w - v := by linarith
  have hP0 : 0 ≤ w * v := mul_nonneg (by linarith) hv0
  have hP1 : w * v ≤ 1 := by nlinarith
  have h1 : 0 ≤ (w - v) * (1 - t) := mul_nonneg hd (by linarith)
  have h2 : 0 ≤ t * (w - v) ^ 2 := mul_nonneg ht0 (sq_nonneg _)
  have h3 : 0 ≤ t * (w - v) * (w * v) * (1 - t) :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 hd) hP0) (by linarith)
  have h4 : 0 ≤ (w * v) * (1 + t ^ 2 - t ^ 2 * (w * v)) := by
    apply mul_nonneg hP0
    have : t ^ 2 * (w * v) ≤ t ^ 2 := mul_le_of_le_one_right (sq_nonneg t) hP1
    linarith
  linarith

lemma pk_KB {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 + t) * ((1 + v) * (1 - t * v)) ≤ 2 := by
  have h1 : 0 ≤ (1 - t) * (1 - v) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ t * v := mul_nonneg ht0 hv0
  have h3 : t * v ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h2 h2, mul_nonneg h1 h2]

-- same-colour configuration: G v = (1 - v) (1 - t v), B v = (1 + v) (1 + t v), K = 1 - t
lemma sm_G0 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (1 - v) * (1 - t * v) := mul_nonneg (by linarith) (by nlinarith)

lemma sm_G1 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - v) * (1 - t * v) ≤ 1 := by
  have h2 : 0 ≤ t * v := mul_nonneg ht0 hv0
  have : 0 ≤ 1 - t * v := by nlinarith
  calc (1 - v) * (1 - t * v) ≤ 1 * (1 - t * v) :=
        mul_le_mul_of_nonneg_right (by linarith) this
    _ ≤ 1 := by linarith

lemma sm_B0 {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ (1 + v) * (1 + t * v) := mul_nonneg (by linarith) (by nlinarith)

lemma sm_GB {t v w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hvw : v ≤ w) (hw1 : w ≤ 1) :
    (1 - w) * (1 - t * w) * ((1 + v) * (1 + t * v)) ≤ 1 := by
  have hA0 : 0 ≤ (1 - w) * (1 + v) := mul_nonneg (by linarith) (by linarith)
  have hA1 : (1 - w) * (1 + v) ≤ 1 := by nlinarith
  have htw : t * v ≤ t * w := mul_le_mul_of_nonneg_left hvw ht0
  have htw1 : t * w ≤ 1 := by nlinarith
  have htv0 : 0 ≤ t * v := mul_nonneg ht0 hv0
  have hB0 : 0 ≤ (1 - t * w) * (1 + t * v) := mul_nonneg (by linarith) (by linarith)
  have hB1 : (1 - t * w) * (1 + t * v) ≤ 1 := by nlinarith
  calc (1 - w) * (1 - t * w) * ((1 + v) * (1 + t * v))
      = ((1 - w) * (1 + v)) * ((1 - t * w) * (1 + t * v)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hA1 hB1 hB0 (by norm_num)
    _ = 1 := by norm_num

lemma sm_KB {t v : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (1 - t) * ((1 + v) * (1 + t * v)) ≤ 2 := by
  have htv0 : 0 ≤ t * v := mul_nonneg ht0 hv0
  have htv : t * v ≤ t := mul_le_of_le_one_right ht0 hv1
  have h1 : (1 - t) * (1 + t * v) ≤ 1 := by nlinarith
  have h1' : 0 ≤ (1 - t) * (1 + t * v) := mul_nonneg (by linarith) (by linarith)
  calc (1 - t) * ((1 + v) * (1 + t * v)) = ((1 - t) * (1 + t * v)) * (1 + v) := by ring
    _ ≤ 1 * 2 := mul_le_mul h1 (by linarith) (by linarith) (by norm_num)
    _ = 2 := by norm_num


lemma local_fwd (G B : ℝ → ℝ) (K : ℝ)
    (hG0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ G v) (hG1 : ∀ v, 0 ≤ v → v ≤ 1 → G v ≤ 1)
    (hB0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ B v)
    (hGB : ∀ v w, 0 ≤ v → v ≤ w → w ≤ 1 → G w * B v ≤ 1)
    (hK0 : 0 ≤ K) (hK2 : K ≤ 2) (hKB : ∀ v, 0 ≤ v → v ≤ 1 → K * B v ≤ 2)
    (val : ℕ → ℝ) (good : ℕ → Bool) (T : Finset ℕ) (ab : Bool)
    (hval : ∀ x ∈ T, 0 ≤ val x ∧ val x ≤ 1)
    (hanti : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → val y ≤ val x)
    (hbal : ∀ y, ((T.filter (· ≤ y)).filter (fun x => good x = false)).card ≤
      ((T.filter (· ≤ y)).filter (fun x => good x = true)).card + (if ab then 1 else 0)) :
    (if ab then K else 2) * ∏ x ∈ T, (if good x then G (val x) else B (val x)) ≤ 2 := by
  have h := local_bound G B K hG0 hG1 hB0 hGB hK0 hK2 hKB val good T [] ab hval hanti
    (by simp) (by simpa using hbal)
  simp only [List.map_nil, List.prod_nil, one_mul] at h
  exact h

lemma local_rev (G B : ℝ → ℝ) (K : ℝ)
    (hG0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ G v) (hG1 : ∀ v, 0 ≤ v → v ≤ 1 → G v ≤ 1)
    (hB0 : ∀ v, 0 ≤ v → v ≤ 1 → 0 ≤ B v)
    (hGB : ∀ v w, 0 ≤ v → v ≤ w → w ≤ 1 → G w * B v ≤ 1)
    (hK0 : 0 ≤ K) (hK2 : K ≤ 2) (hKB : ∀ v, 0 ≤ v → v ≤ 1 → K * B v ≤ 2)
    (val : ℕ → ℝ) (good : ℕ → Bool) (T : Finset ℕ) (ab : Bool)
    (hval : ∀ x ∈ T, 0 ≤ val x ∧ val x ≤ 1)
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → val x ≤ val y)
    (hbal : ∀ y, ((T.filter (y ≤ ·)).filter (fun x => good x = false)).card ≤
      ((T.filter (y ≤ ·)).filter (fun x => good x = true)).card + (if ab then 1 else 0)) :
    (if ab then K else 2) * ∏ x ∈ T, (if good x then G (val x) else B (val x)) ≤ 2 := by
  have h := local_bound (α := ℕᵒᵈ) G B K hG0 hG1 hB0 hGB hK0 hK2 hKB
    (fun x => val (OrderDual.ofDual x)) (fun x => good (OrderDual.ofDual x))
    (T.map OrderDual.toDual.toEmbedding) [] ab ?_ ?_ (by simp) ?_
  · simp only [List.map_nil, List.prod_nil, one_mul, prod_map, Equiv.coe_toEmbedding,
      OrderDual.ofDual_toDual] at h
    exact h
  · intro x hx
    simp only [mem_map, Equiv.coe_toEmbedding] at hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact hval m hm
  · intro x hx y hy hxy
    simp only [mem_map, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := hy
    exact hmono k hk m hm (OrderDual.toDual_le_toDual.mp hxy)
  · intro y
    have h1 := hbal (OrderDual.ofDual y)
    have hc : ∀ b : Bool, (((T.map OrderDual.toDual.toEmbedding).filter (· ≤ y)).filter
        (fun x => good (OrderDual.ofDual x) = b)).card =
        ((T.filter (OrderDual.ofDual y ≤ ·)).filter (fun x => good x = b)).card := by
      intro b
      rw [filter_map, filter_map, card_map]
      congr 1
    rw [hc, hc]
    simpa using h1



lemma Pi_split (z : ℕ → ℝ) (col : ℕ → Bool) (S : Finset ℕ) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hpq : p ≠ q) :
    Pi z col S = Pi z col ((S.erase p).erase q) *
      (fac z col q p * ∏ m ∈ (S.erase p).erase q, (fac z col m p * fac z col m q)) := by
  have hq' : q ∈ S.erase p := mem_erase.mpr ⟨hpq.symm, hq⟩
  rw [Pi_erase S hp, Pi_erase (S.erase p) hq', ← mul_prod_erase (S.erase p) _ hq',
    prod_mul_distrib]
  ring

lemma split_lohi {f : ℕ → ℝ} (S : Finset ℕ) {p q : ℕ} (hpq : p < q)
    (hadj : ∀ m ∈ S, p < m → q ≤ m) :
    ∏ m ∈ (S.erase p).erase q, f m = (∏ m ∈ S.filter (· < p), f m) * ∏ m ∈ S.filter (q < ·), f m := by
  rw [← prod_filter_mul_prod_filter_not ((S.erase p).erase q) (· < p)]
  congr 1
  · apply prod_congr _ (fun _ _ => rfl)
    ext m; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, _, hm⟩, hmp⟩; exact ⟨hm, hmp⟩
    · rintro ⟨hm, hmp⟩; exact ⟨⟨by omega, by omega, hm⟩, hmp⟩
  · apply prod_congr _ (fun _ _ => rfl)
    ext m; simp only [mem_filter, mem_erase, not_lt]
    constructor
    · rintro ⟨⟨hmq, hmp, hm⟩, hpm⟩
      have := hadj m hm (lt_of_le_of_ne hpm (Ne.symm hmp))
      exact ⟨hm, lt_of_le_of_ne this (Ne.symm hmq)⟩
    · rintro ⟨hm, hqm⟩; exact ⟨⟨by omega, by omega, hm⟩, by omega⟩

lemma local_peak (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (col : ℕ → Bool) (S : Finset ℕ)
    {p q : ℕ} (hpq : p < q) (hadj : ∀ m ∈ S, p < m → q ≤ m)
    (hcp : col p = true) (hcq : col q = false)
    (hhi : ∀ y, (S.filter (fun m => q < m ∧ m ≤ y ∧ col m = true)).card ≤
      (S.filter (fun m => q < m ∧ m ≤ y ∧ col m = false)).card + 1)
    (hlo : ∀ y, (S.filter (fun m => y ≤ m ∧ m < p ∧ col m = false)).card ≤
      (S.filter (fun m => y ≤ m ∧ m < p ∧ col m = true)).card) :
    fac z col q p * ∏ m ∈ (S.erase p).erase q, (fac z col m p * fac z col m q) ≤ 2 := by
  set t := W z p q with ht
  have ht0 : 0 ≤ t := W_nonneg hz p q
  have ht1 : t ≤ 1 := W_le_one hz p q
  have hsp : sg col p = 1 := by simp [sg, hcp]
  have hsq : sg col q = -1 := by simp [sg, hcq]
  have hK : fac z col q p = 1 + t := by
    simp only [fac, hsp, hsq, min_eq_right hpq.le, max_eq_left hpq.le, ht]; ring
  rw [split_lohi S hpq hadj, hK]
  -- the part above q
  have hhi_eq : ∀ m ∈ S.filter (q < ·), fac z col m p * fac z col m q =
      (if (!col m) then (1 - W z q m) * (1 + t * W z q m)
        else (1 + W z q m) * (1 - t * W z q m)) := by
    intro m hm
    have hqm : q < m := (mem_filter.mp hm).2
    have hWm : W z p m = t * W z q m := by rw [ht, W_mul hpq.le hqm.le]
    simp only [fac, min_eq_right (hpq.trans hqm).le, max_eq_left (hpq.trans hqm).le,
      min_eq_right hqm.le, max_eq_left hqm.le, hsp, hsq, hWm]
    cases hc : col m <;> simp [sg, hc] <;> ring
  have hlo_eq : ∀ m ∈ S.filter (· < p), fac z col m p * fac z col m q =
      (if col m then (1 - W z m p) * (1 + t * W z m p)
        else (1 + W z m p) * (1 - t * W z m p)) := by
    intro m hm
    have hmp : m < p := (mem_filter.mp hm).2
    have hWm : W z m q = W z m p * t := by rw [ht, W_mul hmp.le hpq.le]
    simp only [fac, min_eq_left hmp.le, max_eq_right hmp.le, min_eq_left (hmp.trans hpq).le,
      max_eq_right (hmp.trans hpq).le, hsp, hsq, hWm]
    cases hc : col m <;> simp only [sg, hc, ↓reduceIte, Bool.false_eq_true] <;> ring
  rw [prod_congr rfl hhi_eq, prod_congr rfl hlo_eq]
  have hG0 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => pk_G0 ht0 ht1 h0 h1
  have hG1 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => pk_G1 ht0 ht1 h0 h1
  have hB0 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => pk_B0 ht0 ht1 h0 h1
  have hGB := fun v w (h0 : 0 ≤ v) (h1 : v ≤ w) (h2 : w ≤ 1) => pk_GB ht0 ht1 h0 h1 h2
  have hKB := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => pk_KB ht0 ht1 h0 h1
  have hhi' := local_fwd (fun v => (1 - v) * (1 + t * v)) (fun v => (1 + v) * (1 - t * v)) (1 + t)
    hG0 hG1 hB0 hGB (by linarith) (by linarith) hKB (fun m => W z q m) (fun m => !col m)
    (S.filter (q < ·)) true (fun x _ => ⟨W_nonneg hz _ _, W_le_one hz _ _⟩)
    (fun x hx y _ hxy => W_anti_right hz (mem_filter.mp hx).2.le hxy) ?_
  · have hlo' := local_rev (fun v => (1 - v) * (1 + t * v)) (fun v => (1 + v) * (1 - t * v))
      (1 + t) hG0 hG1 hB0 hGB (by linarith) (by linarith) hKB (fun m => W z m p) (fun m => col m)
      (S.filter (· < p)) false (fun x _ => ⟨W_nonneg hz _ _, W_le_one hz _ _⟩)
      (fun x _ y hy hxy => W_mono_left hz hxy (mem_filter.mp hy).2.le) ?_
    · simp only [↓reduceIte, Bool.false_eq_true] at hhi' hlo'
      have hlo_nn : 0 ≤ ∏ m ∈ S.filter (· < p), (if col m then (1 - W z m p) * (1 + t * W z m p)
          else (1 + W z m p) * (1 - t * W z m p)) := by
        apply prod_nonneg; intro m _
        split_ifs
        · exact hG0 _ (W_nonneg hz _ _) (W_le_one hz _ _)
        · exact hB0 _ (W_nonneg hz _ _) (W_le_one hz _ _)
      have hhi_nn : 0 ≤ (1 + t) * ∏ m ∈ S.filter (q < ·), (if (!col m) then
          (1 - W z q m) * (1 + t * W z q m) else (1 + W z q m) * (1 - t * W z q m)) := by
        apply mul_nonneg (by linarith); apply prod_nonneg; intro m _
        split_ifs
        · exact hG0 _ (W_nonneg hz _ _) (W_le_one hz _ _)
        · exact hB0 _ (W_nonneg hz _ _) (W_le_one hz _ _)
      have hlo1 : ∏ m ∈ S.filter (· < p), (if col m then (1 - W z m p) * (1 + t * W z m p)
          else (1 + W z m p) * (1 - t * W z m p)) ≤ 1 := by linarith
      calc (1 + t) * ((∏ m ∈ S.filter (· < p), (if col m then (1 - W z m p) * (1 + t * W z m p)
            else (1 + W z m p) * (1 - t * W z m p))) *
            ∏ m ∈ S.filter (q < ·), (if (!col m) then (1 - W z q m) * (1 + t * W z q m)
            else (1 + W z q m) * (1 - t * W z q m)))
          = ((1 + t) * ∏ m ∈ S.filter (q < ·), (if (!col m) then
              (1 - W z q m) * (1 + t * W z q m) else (1 + W z q m) * (1 - t * W z q m))) *
            ∏ m ∈ S.filter (· < p), (if col m then (1 - W z m p) * (1 + t * W z m p)
              else (1 + W z m p) * (1 - t * W z m p)) := by ring
        _ ≤ 2 * 1 := mul_le_mul hhi' hlo1 hlo_nn (by norm_num)
        _ = 2 := by norm_num
    · intro y
      have h := hlo y
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have e : ∀ b : Bool, ((S.filter (· < p)).filter (y ≤ ·)).filter (fun x => col x = b) =
          S.filter (fun m => y ≤ m ∧ m < p ∧ col m = b) := by
        intro b; ext m; simp only [mem_filter]; tauto
      rw [e, e]; exact h
  · intro y
    have h := hhi y
    simp only [↓reduceIte]
    have e1 : ((S.filter (q < ·)).filter (· ≤ y)).filter (fun x => (!col x) = false) =
        S.filter (fun m => q < m ∧ m ≤ y ∧ col m = true) := by
      ext m; simp only [mem_filter, Bool.not_eq_false']; tauto
    have e2 : ((S.filter (q < ·)).filter (· ≤ y)).filter (fun x => (!col x) = true) =
        S.filter (fun m => q < m ∧ m ≤ y ∧ col m = false) := by
      ext m; simp only [mem_filter, Bool.not_eq_true']; tauto
    rw [e1, e2]; exact h


lemma local_same (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (col : ℕ → Bool) (S : Finset ℕ)
    {p q : ℕ} (hpq : p < q) (hadj : ∀ m ∈ S, p < m → q ≤ m) (htop : ∀ m ∈ S, m ≤ q)
    (hcp : col p = true) (hcq : col q = true)
    (hlo : ∀ y, (S.filter (fun m => y ≤ m ∧ m < p ∧ col m = false)).card ≤
      (S.filter (fun m => y ≤ m ∧ m < p ∧ col m = true)).card + 1) :
    fac z col q p * ∏ m ∈ (S.erase p).erase q, (fac z col m p * fac z col m q) ≤ 2 := by
  set t := W z p q with ht
  have ht0 : 0 ≤ t := W_nonneg hz p q
  have ht1 : t ≤ 1 := W_le_one hz p q
  have hsp : sg col p = 1 := by simp [sg, hcp]
  have hsq : sg col q = 1 := by simp [sg, hcq]
  have hK : fac z col q p = 1 - t := by
    simp only [fac, hsp, hsq, min_eq_right hpq.le, max_eq_left hpq.le, ht]; ring
  rw [split_lohi S hpq hadj, hK]
  have hhi_empty : S.filter (q < ·) = ∅ := by
    rw [filter_eq_empty_iff]; intro m hm; exact not_lt.mpr (htop m hm)
  rw [hhi_empty, prod_empty, mul_one]
  have hlo_eq : ∀ m ∈ S.filter (· < p), fac z col m p * fac z col m q =
      (if col m then (1 - W z m p) * (1 - t * W z m p)
        else (1 + W z m p) * (1 + t * W z m p)) := by
    intro m hm
    have hmp : m < p := (mem_filter.mp hm).2
    have hWm : W z m q = W z m p * t := by rw [ht, W_mul hmp.le hpq.le]
    simp only [fac, min_eq_left hmp.le, max_eq_right hmp.le, min_eq_left (hmp.trans hpq).le,
      max_eq_right (hmp.trans hpq).le, hsp, hsq, hWm]
    cases hc : col m <;> simp only [sg, hc, ↓reduceIte, Bool.false_eq_true] <;> ring
  rw [prod_congr rfl hlo_eq]
  have hG0 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => sm_G0 ht0 ht1 h0 h1
  have hG1 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => sm_G1 ht0 ht1 h0 h1
  have hB0 := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => sm_B0 ht0 ht1 h0 h1
  have hGB := fun v w (h0 : 0 ≤ v) (h1 : v ≤ w) (h2 : w ≤ 1) => sm_GB ht0 ht1 h0 h1 h2
  have hKB := fun v (h0 : 0 ≤ v) (h1 : v ≤ 1) => sm_KB ht0 ht1 h0 h1
  have h := local_rev (fun v => (1 - v) * (1 - t * v)) (fun v => (1 + v) * (1 + t * v))
    (1 - t) hG0 hG1 hB0 hGB (by linarith) (by linarith) hKB (fun m => W z m p) (fun m => col m)
    (S.filter (· < p)) true (fun x _ => ⟨W_nonneg hz _ _, W_le_one hz _ _⟩)
    (fun x _ y hy hxy => W_mono_left hz hxy (mem_filter.mp hy).2.le) ?_
  · simp only [↓reduceIte] at h
    exact h
  · intro y
    have h := hlo y
    simp only [↓reduceIte]
    have e : ∀ b : Bool, ((S.filter (· < p)).filter (y ≤ ·)).filter (fun x => col x = b) =
        S.filter (fun m => y ≤ m ∧ m < p ∧ col m = b) := by
      intro b; ext m; simp only [mem_filter]; tauto
    rw [e, e]; exact h


def hw (col : ℕ → Bool) (S : Finset ℕ) (x : ℕ) : ℤ :=
  ∑ m ∈ S.filter (· < x), (if col m then (1 : ℤ) else -1)

lemma hw_succ (col : ℕ → Bool) (S : Finset ℕ) (x : ℕ) :
    hw col S (x + 1) = hw col S x + (if x ∈ S then (if col x then 1 else -1) else 0) := by
  unfold hw
  by_cases hx : x ∈ S
  · rw [if_pos hx]
    have e : S.filter (· < x + 1) = insert x (S.filter (· < x)) := by
      ext m; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hm, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨hm, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hm, hlt⟩)
        · exact ⟨hx, Nat.lt_succ_self _⟩
        · exact ⟨hm, by omega⟩
    rw [e, sum_insert (by simp)]; ring
  · rw [if_neg hx, add_zero]
    apply sum_congr _ (fun _ _ => rfl)
    ext m; simp only [mem_filter]
    constructor
    · rintro ⟨hm, hlt⟩
      refine ⟨hm, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exact absurd (h ▸ hm) hx
    · rintro ⟨hm, hlt⟩; exact ⟨hm, by omega⟩

lemma hw_diff (col : ℕ → Bool) (S : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
    hw col S b - hw col S a =
      ((S.filter (fun m => a ≤ m ∧ m < b ∧ col m = true)).card : ℤ) -
      ((S.filter (fun m => a ≤ m ∧ m < b ∧ col m = false)).card : ℤ) := by
  unfold hw
  rw [← sum_filter_add_sum_filter_not (S.filter (· < b)) (· < a)]
  have e1 : (S.filter (· < b)).filter (· < a) = S.filter (· < a) := by
    ext m; simp only [mem_filter]; constructor
    · rintro ⟨⟨hm, _⟩, h⟩; exact ⟨hm, h⟩
    · rintro ⟨hm, h⟩; exact ⟨⟨hm, by omega⟩, h⟩
  have e4 : (S.filter (· < b)).filter (fun m => ¬ m < a) = S.filter (fun m => a ≤ m ∧ m < b) := by
    ext m; simp only [mem_filter]; constructor
    · rintro ⟨⟨hm, h1⟩, h2⟩; exact ⟨hm, by omega, h1⟩
    · rintro ⟨hm, h1, h2⟩; exact ⟨⟨hm, h2⟩, by omega⟩
  rw [e1, e4, add_sub_cancel_left, sum_ite]
  have e5 : (S.filter (fun m => a ≤ m ∧ m < b)).filter (fun m => col m = true) =
      S.filter (fun m => a ≤ m ∧ m < b ∧ col m = true) := by
    ext m; simp only [mem_filter]; tauto
  have e6 : (S.filter (fun m => a ≤ m ∧ m < b)).filter (fun m => ¬ col m = true) =
      S.filter (fun m => a ≤ m ∧ m < b ∧ col m = false) := by
    ext m; simp only [mem_filter, Bool.not_eq_true]; tauto
  rw [e5, e6, sum_const, sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  ring

lemma hw_flip (col : ℕ → Bool) (S : Finset ℕ) (x : ℕ) :
    hw (fun k => !col k) S x = - hw col S x := by
  unfold hw
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro m _
  cases h : col m <;> simp [h]

lemma key_pos (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (col : ℕ → Bool) (S : Finset ℕ)
    (hS2 : 2 ≤ S.card) (R : ℤ) (s : ℕ) (hR : ∀ x, |hw col S x| ≤ R) (hs : s ∈ S)
    (hsR : hw col S (s + 1) = R) (hbefore : ∀ x ≤ s, |hw col S x| < R) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ Pi z col S ≤ 2 * Pi z col ((S.erase p).erase q) := by
  have hss := hw_succ col S s
  rw [if_pos hs] at hss
  have hbs := hbefore s le_rfl
  have hRx : ∀ x, hw col S x ≤ R := fun x => (abs_le.mp (hR x)).2
  have hbx : ∀ x ≤ s, hw col S x ≤ R - 1 := fun x hx => by
    have := (abs_lt.mp (hbefore x hx)).2; omega
  have hbx' : ∀ x ≤ s, -(R - 1) ≤ hw col S x := fun x hx => by
    have := (abs_lt.mp (hbefore x hx)).1; omega
  have hcs : col s = true := by
    by_contra h
    simp only [Bool.not_eq_true] at h
    rw [h] at hss
    simp only [Bool.false_eq_true, ↓reduceIte] at hss
    have := hbx s le_rfl
    omega
  have hws : hw col S s = R - 1 := by
    rw [hcs] at hss; simp only [↓reduceIte] at hss; omega
  by_cases hcase : ∃ m ∈ S, s < m
  · -- peak configuration
    have hne : (S.filter (s < ·)).Nonempty := by
      obtain ⟨m, hm, hsm⟩ := hcase; exact ⟨m, mem_filter.mpr ⟨hm, hsm⟩⟩
    obtain ⟨q, hqmem, hqmin⟩ : ∃ q ∈ S.filter (s < ·), ∀ m ∈ S.filter (s < ·), q ≤ m :=
      ⟨_, min'_mem _ hne, fun m hm => min'_le _ m hm⟩
    have hqS : q ∈ S := (mem_filter.mp hqmem).1
    have hsq : s < q := (mem_filter.mp hqmem).2
    have hadj : ∀ m ∈ S, s < m → q ≤ m := fun m hm hsm => hqmin m (mem_filter.mpr ⟨hm, hsm⟩)
    have hwq : hw col S q = R := by
      have h := hw_diff col S (show s + 1 ≤ q by omega)
      have e : ∀ c : Bool, S.filter (fun m => s + 1 ≤ m ∧ m < q ∧ col m = c) = ∅ := by
        intro c; rw [filter_eq_empty_iff]; intro m hm hcon
        have := hadj m hm (by omega); omega
      rw [e, e] at h; simp at h; omega
    have hq1 := hw_succ col S q
    rw [if_pos hqS] at hq1
    have hcq : col q = false := by
      by_contra h
      simp only [Bool.not_eq_false] at h
      rw [h] at hq1; simp only [↓reduceIte] at hq1
      have := hRx (q + 1); omega
    have hwq1 : hw col S (q + 1) = R - 1 := by
      rw [hcq] at hq1; simp only [Bool.false_eq_true, ↓reduceIte] at hq1; omega
    refine ⟨s, q, hs, hqS, (ne_of_lt hsq), ?_⟩
    have hloc := local_peak z hz col S hsq hadj hcs hcq ?_ ?_
    · rw [Pi_split z col S hs hqS (ne_of_lt hsq)]
      have := Pi_nonneg (col := col) hz ((S.erase s).erase q)
      nlinarith
    · intro y
      by_cases hy : q ≤ y
      · have h := hw_diff col S (show q + 1 ≤ y + 1 by omega)
        have e : ∀ c : Bool, S.filter (fun m => q + 1 ≤ m ∧ m < y + 1 ∧ col m = c) =
            S.filter (fun m => q < m ∧ m ≤ y ∧ col m = c) := by
          intro c; apply filter_congr; intro m _
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, h3⟩
        rw [e, e] at h
        have := hRx (y + 1)
        omega
      · have e : S.filter (fun m => q < m ∧ m ≤ y ∧ col m = true) = ∅ := by
          rw [filter_eq_empty_iff]; intro m _ hcon; omega
        rw [e]; simp
    · intro y
      by_cases hy : y ≤ s
      · have h := hw_diff col S hy
        have := hbx y hy
        omega
      · have e : S.filter (fun m => y ≤ m ∧ m < s ∧ col m = false) = ∅ := by
          rw [filter_eq_empty_iff]; intro m _ hcon; omega
        rw [e]; simp
  · -- same-colour configuration at the top
    push_neg at hcase
    have hne : (S.filter (· < s)).Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
      by_cases has : a = s
      · subst has
        exact ⟨b, mem_filter.mpr ⟨hb, lt_of_le_of_ne (hcase b hb) (Ne.symm hab)⟩⟩
      · exact ⟨a, mem_filter.mpr ⟨ha, lt_of_le_of_ne (hcase a ha) has⟩⟩
    obtain ⟨p, hpmem, hpmax⟩ : ∃ p ∈ S.filter (· < s), ∀ m ∈ S.filter (· < s), m ≤ p :=
      ⟨_, max'_mem _ hne, fun m hm => le_max' _ m hm⟩
    have hpS : p ∈ S := (mem_filter.mp hpmem).1
    have hps : p < s := (mem_filter.mp hpmem).2
    have hadj : ∀ m ∈ S, p < m → s ≤ m := by
      intro m hm hpm
      by_contra hcon
      push_neg at hcon
      have := hpmax m (mem_filter.mpr ⟨hm, hcon⟩)
      omega
    have hwp1 : hw col S (p + 1) = R - 1 := by
      have h := hw_diff col S (show p + 1 ≤ s by omega)
      have e : ∀ c : Bool, S.filter (fun m => p + 1 ≤ m ∧ m < s ∧ col m = c) = ∅ := by
        intro c; rw [filter_eq_empty_iff]; intro m hm hcon
        have := hadj m hm (by omega); omega
      rw [e, e] at h; simp at h; omega
    have hp1 := hw_succ col S p
    rw [if_pos hpS] at hp1
    have hcp : col p = true := by
      by_contra h
      simp only [Bool.not_eq_true] at h
      rw [h] at hp1; simp only [Bool.false_eq_true, ↓reduceIte] at hp1
      have := hbx p hps.le; omega
    have hwp : hw col S p = R - 2 := by
      rw [hcp] at hp1; simp only [↓reduceIte] at hp1; omega
    refine ⟨p, s, hpS, hs, (ne_of_lt hps), ?_⟩
    have hloc := local_same z hz col S hps hadj hcase hcp hcs ?_
    · rw [Pi_split z col S hpS hs (ne_of_lt hps)]
      have := Pi_nonneg (col := col) hz ((S.erase p).erase s)
      nlinarith
    · intro y
      by_cases hy : y ≤ p
      · have h := hw_diff col S hy
        have := hbx y (hy.trans hps.le)
        omega
      · have e : S.filter (fun m => y ≤ m ∧ m < p ∧ col m = false) = ∅ := by
          rw [filter_eq_empty_iff]; intro m _ hcon; omega
        rw [e]; simp


lemma key (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) (col : ℕ → Bool) (S : Finset ℕ)
    (hS2 : 2 ≤ S.card) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ Pi z col S ≤ 2 * Pi z col ((S.erase p).erase q) := by
  have hSne : S.Nonempty := card_pos.mp (by omega)
  obtain ⟨L, hmL⟩ : ∃ L, ∀ m ∈ S, m < L :=
    ⟨S.sup id + 1, fun m hm => Nat.lt_succ_of_le (le_sup (f := id) hm)⟩
  have hconst : ∀ x, L ≤ x → hw col S x = hw col S L := by
    intro x hx; unfold hw; congr 1; ext m; simp only [mem_filter]; constructor
    · rintro ⟨hm, _⟩; exact ⟨hm, hmL m hm⟩
    · rintro ⟨hm, _⟩; exact ⟨hm, lt_of_lt_of_le (hmL m hm) hx⟩
  have himg : ((range (L + 1)).image (fun x => |hw col S x|)).Nonempty := by simp
  obtain ⟨R, hRmem, hRmax⟩ : ∃ R ∈ (range (L + 1)).image (fun x => |hw col S x|),
      ∀ y ∈ (range (L + 1)).image (fun x => |hw col S x|), y ≤ R :=
    ⟨_, max'_mem _ himg, fun y hy => le_max' _ y hy⟩
  have hR : ∀ x, |hw col S x| ≤ R := by
    intro x
    by_cases hx : x ≤ L
    · exact hRmax _ (mem_image.mpr ⟨x, mem_range.mpr (by omega), rfl⟩)
    · rw [hconst x (by omega)]
      exact hRmax _ (mem_image.mpr ⟨L, mem_range.mpr (by omega), rfl⟩)
  have hex : ∃ x, |hw col S x| = R := by
    obtain ⟨x, _, hx⟩ := mem_image.mp hRmem
    exact ⟨x, hx⟩
  have hR1 : 1 ≤ R := by
    obtain ⟨m0, hm0, hm0min⟩ : ∃ m0 ∈ S, ∀ m ∈ S, m0 ≤ m :=
      ⟨_, min'_mem S hSne, fun m hm => min'_le S m hm⟩
    have h0 : hw col S m0 = 0 := by
      unfold hw; apply sum_eq_zero; intro m hm
      simp only [mem_filter] at hm
      exact absurd (hm0min m hm.1) (by omega)
    have h1 := hw_succ col S m0
    rw [if_pos hm0, h0, zero_add] at h1
    have := hR (m0 + 1)
    rw [h1] at this
    cases hc : col m0 <;> simp [hc] at this <;> linarith
  have hx0 : |hw col S (Nat.find hex)| = R := Nat.find_spec hex
  have hx0min : ∀ x < Nat.find hex, |hw col S x| ≠ R := fun x hx => Nat.find_min hex hx
  have hx0pos : Nat.find hex ≠ 0 := by
    intro h; rw [h] at hx0; simp [hw] at hx0; omega
  obtain ⟨s, hs⟩ : ∃ s, Nat.find hex = s + 1 := Nat.exists_eq_succ_of_ne_zero hx0pos
  have hbefore : ∀ x ≤ s, |hw col S x| < R :=
    fun x hx => lt_of_le_of_ne (hR x) (hx0min x (by omega))
  rw [hs] at hx0
  have hsS : s ∈ S := by
    by_contra hns
    have h1 := hw_succ col S s
    rw [if_neg hns, add_zero] at h1
    have := hbefore s le_rfl
    rw [← h1, hx0] at this
    exact lt_irrefl _ this
  rcases (abs_eq (by linarith : (0:ℤ) ≤ R)).mp hx0 with hpos | hneg
  · exact key_pos z hz col S hS2 R s hR hsS hpos hbefore
  · have hR' : ∀ x, |hw (fun k => !col k) S x| ≤ R := fun x => by
      rw [hw_flip, abs_neg]; exact hR x
    have hbefore' : ∀ x ≤ s, |hw (fun k => !col k) S x| < R := fun x hx => by
      rw [hw_flip, abs_neg]; exact hbefore x hx
    have hpos' : hw (fun k => !col k) S (s + 1) = R := by rw [hw_flip, hneg, neg_neg]
    obtain ⟨p, q, hp, hq, hpq, hle⟩ :=
      key_pos z hz (fun k => !col k) S hS2 R s hR' hsS hpos' hbefore'
    exact ⟨p, q, hp, hq, hpq, by rwa [Pi_flip, Pi_flip] at hle⟩

theorem Pi_le (z : ℕ → ℝ) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ 1) :
    ∀ (n : ℕ) (col : ℕ → Bool) (S : Finset ℕ), S.card = n → Pi z col S ≤ 2 ^ (S.card / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro col S hSn
    by_cases h2 : 2 ≤ S.card
    · obtain ⟨p, q, hp, hq, hpq, hle⟩ := key z hz col S h2
      have hcard : ((S.erase p).erase q).card = S.card - 2 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hq⟩), card_erase_of_mem hp]; omega
      have := ih (S.card - 2) (by omega) col ((S.erase p).erase q) hcard
      rw [hcard] at this
      calc Pi z col S ≤ 2 * Pi z col ((S.erase p).erase q) := hle
        _ ≤ 2 * 2 ^ ((S.card - 2) / 2) := by linarith
        _ = 2 ^ (S.card / 2) := by
          rw [← pow_succ']; congr 1; omega
    · have hS1 : S.card ≤ 1 := by omega
      have : Pi z col S = 1 := by
        unfold Pi
        apply prod_eq_one
        intro a ha
        apply prod_eq_one
        intro b hb
        simp only [mem_filter] at hb
        exact absurd (card_le_one.mp hS1 a ha b hb.1) (ne_of_lt hb.2)
      rw [this]; exact one_le_pow₀ (by norm_num)


end PohstAux

namespace PohstBridge
open Finset PohstAux

noncomputable def zf (n : ℕ) (x : ℕ → ℝ) (k : ℕ) : ℝ := if k < n then |x k| else 0

noncomputable def negc (x : ℕ → ℝ) (m : ℕ) : ℕ := ((range m).filter (fun k => x k < 0)).card

noncomputable def cf (x : ℕ → ℝ) (m : ℕ) : Bool := decide (negc x m % 2 = 0)

lemma zf_bound (n : ℕ) (x : ℕ → ℝ) (hx : ∀ i < n, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ k, 0 ≤ zf n x k ∧ zf n x k ≤ 1 := by
  intro k
  unfold zf
  split_ifs with hk
  · exact ⟨abs_nonneg _, abs_le.mpr ⟨(hx k hk).1, (hx k hk).2⟩⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma negc_succ (x : ℕ → ℝ) (j : ℕ) :
    negc x (j + 1) = negc x j + (if x j < 0 then 1 else 0) := by
  unfold negc
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem]; simp
  · rfl

lemma sg_succ (x : ℕ → ℝ) (j : ℕ) :
    sg (cf x) (j + 1) = sg (cf x) j * (if x j < 0 then -1 else 1) := by
  unfold sg cf
  rw [negc_succ]
  by_cases h : x j < 0
  · simp only [h, ↓reduceIte, decide_eq_true_eq]
    split_ifs <;> first | omega | norm_num
  · simp only [h, ↓reduceIte, decide_eq_true_eq, add_zero]
    split_ifs <;> norm_num

lemma interval_eq (n : ℕ) (x : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) (hjn : j ≤ n) :
    ∏ k ∈ Ico i j, x k = sg (cf x) i * sg (cf x) j * W (zf n x) i j := by
  induction j, hij using Nat.le_induction with
  | base => simp [W, sg_mul_self]
  | succ j hij ih =>
    rw [prod_Ico_succ_top hij, ih (by omega), sg_succ]
    unfold W
    rw [prod_Ico_succ_top hij]
    have hz : zf n x j = |x j| := by unfold zf; rw [if_pos (by omega)]
    rw [hz]
    by_cases h : x j < 0
    · rw [if_pos h, abs_of_neg h]; ring
    · rw [if_neg h, abs_of_nonneg (not_lt.mp h)]; ring

lemma pohst_eq (n : ℕ) (x : ℕ → ℝ) :
    OMA.S_mo_321676.pohstProduct n x = Pi (zf n x) (cf x) (range (n + 1)) := by
  unfold OMA.S_mo_321676.pohstProduct OMA.S_mo_321676.intervalProduct Pi
  have hsw : ∀ a b, a ∈ range (n + 1) ∧ b ∈ (range (n + 1)).filter (a < ·) ↔
      a ∈ range b ∧ b ∈ range (n + 1) := by
    intro a b
    simp only [mem_range, mem_filter]
    constructor
    · intro h; exact ⟨h.2.2, h.2.1⟩
    · intro h; exact ⟨by omega, h.2, h.1⟩
  rw [prod_comm' hsw]
  apply prod_congr rfl
  intro b hb
  apply prod_congr rfl
  intro a ha
  have hab : a < b := mem_range.mp ha
  have hbn : b ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hb)
  unfold fac
  rw [min_eq_left hab.le, max_eq_right hab.le, interval_eq n x hab.le hbn]

noncomputable def x0 (k : ℕ) : ℝ := if k % 2 = 0 then -1 else 0

lemma pohst_x0 : ∀ n, OMA.S_mo_321676.pohstProduct n x0 = 2 ^ ((n + 1) / 2) := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_321676.pohstProduct]
  | succ n ih =>
    have hstep : OMA.S_mo_321676.pohstProduct (n + 1) x0 = OMA.S_mo_321676.pohstProduct n x0 *
        ∏ i ∈ range (n + 1), (1 - OMA.S_mo_321676.intervalProduct x0 i (n + 1)) := by
      unfold OMA.S_mo_321676.pohstProduct
      rw [prod_range_succ (f := fun j => ∏ i ∈ range j,
        (1 - OMA.S_mo_321676.intervalProduct x0 i j)) (n + 1)]
    have hcol : ∏ i ∈ range (n + 1), (1 - OMA.S_mo_321676.intervalProduct x0 i (n + 1)) =
        if n % 2 = 0 then 2 else 1 := by
      rw [prod_range_succ]
      have hrest : ∀ i ∈ range n, 1 - OMA.S_mo_321676.intervalProduct x0 i (n + 1) = 1 := by
        intro i hi
        have hin : i < n := mem_range.mp hi
        unfold OMA.S_mo_321676.intervalProduct
        rw [sub_eq_self]
        apply prod_eq_zero (i := if n % 2 = 0 then n - 1 else n)
        · simp only [mem_Ico]; split_ifs <;> omega
        · unfold x0; split_ifs <;> first | rfl | omega
      rw [prod_congr rfl hrest, prod_const_one, one_mul]
      unfold OMA.S_mo_321676.intervalProduct
      rw [Nat.Ico_succ_singleton, prod_singleton]
      unfold x0
      split_ifs <;> norm_num
    rw [hstep, hcol, ih]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, if_pos (by omega), pow_succ]
    · subst hk
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      rw [h1, h2, if_neg (by omega), mul_one]

end PohstBridge

theorem OMA.solution : type_of% @OMA.S_mo_321676.main := by
  intro n
  refine ⟨fun x hx => ?_, ⟨PohstBridge.x0, ?_, PohstBridge.pohst_x0 n⟩⟩
  · rw [PohstBridge.pohst_eq n x]
    have h := PohstAux.Pi_le (PohstBridge.zf n x) (PohstBridge.zf_bound n x hx) (n + 1)
      (PohstBridge.cf x) (Finset.range (n + 1)) (Finset.card_range _)
    rwa [Finset.card_range] at h
  · intro i _
    unfold PohstBridge.x0
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
